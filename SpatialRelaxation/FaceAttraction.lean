module

public import SpatialRelaxation.FaceShift
public import SpatialRelaxation.ActiveNetwork
public import SpatialRelaxation.StrongAttraction
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

open MeasureTheory Filter Set Real Topology
namespace SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {r : S → ℝ} {lo hi : ℝ} {f : SpatialFlow S n}
    {P : Set S} {v : S → ℝ → Lp ℝ 1 (domainMeasure U)}

noncomputable def translated (f : SpatialFlow S n) (c : S → ℝ) : SpatialFlow S n :=
  {f with initial := fun x => f.initial x + c, u := fun t x => f.u t x + c}

omit [Fintype S] in
theorem Represents.translated_rep [IsProbabilityMeasure (domainMeasure U)]
    (h : f.Represents U v) (c : S → ℝ) :
    (f.translated c).Represents U (fun i t => v i t + Lp.const 1 (domainMeasure U) (c i)) := by
  intro i
  obtain ⟨ct,z,all⟩ := h i
  refine ⟨ct.add continuous_const,?_,?_⟩
  · exact (Lp.coeFn_add _ _).trans (z.add (Lp.coeFn_const _ _ _))
  filter_upwards [all] with t ht
  intro tp
  exact (Lp.coeFn_add _ _).trans ((ht tp).add (Lp.coeFn_const _ _ _))

/-- Compatibility is computed using only enabled arrows. -/
def FaceEquilibrium (N : Network S E) (P : Set S) (m q : S → ℝ) : Prop :=
  (∀ i ∈ P, 0 < q i) ∧ (∀ i ∉ P, q i = 0) ∧
  (N.active P).SameClass q m ∧ N.field q = 0

/-- Once the face has stabilized, adding one on every inactive coordinate
reduces the convergence problem to the positive case. -/
theorem face_attraction (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hr : N.Balanced r) (hl : 0 < lo) (hh : 0 < hi)
    (data : AverageData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi)
    (mi : Measurable f.initial) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.initial x i)
    (fin : Integrable (fun x => entropy r (f.initial x)) (domainMeasure U))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.u t x i)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) f.u f.p)
    (dr : f.DriftBound U) (rep : f.Represents U v)
    (hp : N.ClosedSupport P)
    (pos : ∀ i ∈ P, 0 < ∫ x, f.initial x i ∂domainMeasure U)
    (z : ∀ᵐ x ∂domainMeasure U, ∀ i ∉ P, f.initial x i = 0)
    (absent : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ᵐ x ∂domainMeasure U, ∀ i ∉ P, f.u t x i = 0) :
    ∃ q, FaceEquilibrium N P (fun i => ∫ x, f.initial x i ∂domainMeasure U) q ∧
      (∀ y, FaceEquilibrium N P (fun i => ∫ x, f.initial x i ∂domainMeasure U) y → y = q) ∧
      Tendsto (fun t => ∑ i, ∫ x, |v i t x - q i| ∂domainMeasure U) atTop (𝓝 0) := by
  classical
  let _ := domainProbability op bd conn.nonempty
  let μ := domainMeasure U
  let c := fun i => if i ∈ P then (0:ℝ) else 1
  let m := fun i => ∫ x, f.initial x i ∂μ
  let g := f.translated c
  have cn (i) : 0 ≤ c i := by unfold c; split <;> norm_num
  have shift (w : S → ℝ) (hw : ∀ i ∉ P, w i = 0) :
      (N.active P).field (w+c) = N.field w :=
    (N.active_field_congr P (u := w+c) (v := w) (fun i hi => by simp [c,hi])).trans
      (N.active_field_eq P hw)
  obtain ⟨gd,gg⟩ := face_translate (R := N.active P) op bd conn.nonempty data grad c (by
    filter_upwards [absent] with t ht
    filter_upwards [ht] with x hx
    exact ⟨shift _ hx,fun i hi => hx i (fun h => hi (ite_eq_left h))⟩)
  have gi : Integrable (fun x => entropy r (g.initial x)) μ := by
    let D := ∑ i, (rel (r i) (c i) - rel (r i) 0)
    apply (fin.add (integrable_const D)).congr
    filter_upwards [z] with x hx
    simp only [Pi.add_apply,entropy,D,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases e : i ∈ P
    · simp [g,translated,c,e]
    simp [g,translated,hx i e]
  have mz (i) (hi : i ∉ P) : m i = 0 :=
    integral_eq_zero_of_ae (z.mono fun _ hx => hx i hi)
  have gm : (fun i => ∫ x, g.initial x i ∂μ) = m+c := by
    funext i
    have int := entropy_integrable_coord hr.1 mi.aemeasurable ini fin i
    change (∫ x, f.initial x i + c i ∂domainMeasure U) = m i + c i
    rw [integral_add int (integrable_const _),integral_const,probReal_univ,one_smul]
  have gp (i) : 0 < (m+c) i := by
    by_cases e : i ∈ P
    · exact add_pos_of_pos_of_nonneg (pos i e) (cn i)
    simp [Pi.add_apply,mz i e,c,e]
  have seed : (N.active P).Seeded (fun i => ∫ x, g.initial x i ∂μ) := by
    rw [gm]
    exact fun Z hz => Finset.sum_pos (fun i _ => gp i) hz.1
  obtain ⟨a,ha,cl,zero,uniq,⟨w,hw,_,_,lim⟩,_⟩ := seeded_attraction (f := g)
    op bd conn lip (N.active_balanced hp hr) hl hh gd (mi.add measurable_const)
    (ini.mono fun _ hx i => add_nonneg (hx i) (cn i)) gi
    (nn.mono fun _ ht tp => (ht tp).mono fun _ hx i => add_nonneg (hx i) (cn i))
    gg dr seed
  change (N.active P).SameClass a (fun i => ∫ x, g.initial x i ∂μ) at cl
  rw [gm] at cl
  let q := a-c
  have aq : q+c = a := sub_add_cancel _ _
  have qz (i) (hi : i ∉ P) : q i = 0 := by
    simp [q,N.active_sameClass hp cl hi,mz i hi]
  refine ⟨q,⟨fun i h => by simpa [q,c,h] using ha.1 i,qz,?_,?_⟩,?_,?_⟩
  · intro l hl'
    convert cl l hl' using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [q,Pi.sub_apply,Pi.add_apply]
    ring
  · rw [← shift q qz,aq,zero]
  · rintro y ⟨yp,yz,yc,ye⟩
    have e : y+c = a := by
      apply uniq
      · intro i
        by_cases h : i ∈ P
        · exact add_pos_of_pos_of_nonneg (yp i h) (cn i)
        simp [yz i h,c,h]
      · change (N.active P).SameClass (y+c) (fun i => ∫ x, g.initial x i ∂μ)
        rw [gm]
        intro l hl'
        simpa only [Pi.add_apply,add_sub_add_right_eq_sub] using yc l hl'
      rw [shift y yz,ye]
    exact add_right_cancel (e.trans aq.symm)
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  apply Finset.sum_congr rfl
  intro i _
  rw [strong_unique hw (rep.translated_rep c) i t ht]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (v i t) (Lp.const 1 (domainMeasure U) (c i)),Lp.coeFn_const 1 (domainMeasure U) (c i)] with x e e'
  simp only [e,Pi.add_apply,e',Function.const_apply,q,Pi.sub_apply]
  congr 1
  ring

end SpatialRDAttractor.Entry.SpatialFlow

