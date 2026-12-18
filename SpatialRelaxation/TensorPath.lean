module

public import SpatialRelaxation.EulerIncrement
public import SpatialRelaxation.EulerJump
public import SpatialRelaxation.TensorBudget

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {φ : (S → ℝ) → ℝ} {M τ H : ℝ} {q : S → ℝ} {lo hi : ℝ}

structure TensorPath (U : Set (Fin n → ℝ)) (N : Network S E) (q : S → ℝ) (lo hi M : ℝ)
    (τ H : ℝ) where
  tp : 0 < τ
  Φ : (S → ℝ) → ℝ → S → ℝ
  ct : ∀ t : ℝ, 0 ≤ t → Continuous (fun m => Φ m t)
  flow : ∀ m : S → ℝ, (∀ i, 0 ≤ m i) → Φ m 0 = m ∧ Continuous (Φ m) ∧
    (∀ t ≥ (0:ℝ), ∀ i, 0 ≤ Φ m t i) ∧
    (∀ t ≥ (0:ℝ), HasDerivAt (Φ m) (N.field (Φ m t)) t) ∧
    ∀ t ≥ (0:ℝ), entropy q (Φ m t) ≤ entropy q m
  w : ℕ → EulerProfile U S
  g : ℕ → S → neumannForm U
  C : ℕ → TensorSlab U S lo hi M
  pair : ∀ j : ℕ, TensorPair (C j) τ Φ (w j) (w (j+1)) (g j)
  budget : ∀ r : ℝ, 0 < r → ∀ k : ℕ, (w k).energy q +
    ∑ j ∈ Finset.range k, eulerLoss (fun _ => lo) τ r Φ (w j) (w (j+1)) (g j) ≤ H

theorem tensor_paths (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hq : N.Balanced q) (lp : 0 < lo) (C : ℕ → TensorSlab U S lo hi M) {u : (Fin n → ℝ) → S → ℝ}
    (mu : Measurable u) (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (fin : Integrable (fun x => entropy q (u x)) (domainMeasure U)) (tp : 0 < τ) (m : ℕ) :
    ∃ p : TensorPath U N q lo hi M τ (∫ x, entropy q (u x) ∂domainMeasure U),
      p.C = C ∧ p.w 0 = euler_truncate hq.1 mu nn m := by
  obtain ⟨Φ,c,law,steps⟩ := tensor_budget (hi := hi) (M := M) op bd ne hq lp mu nn fin
  obtain ⟨w,g,i,p,b⟩ := steps τ tp C m
  exact ⟨⟨tp,Φ,c,law,w,g,C,p,b⟩,rfl,i⟩

theorem TensorPath.spent (p : TensorPath U N q lo hi M τ H) (hq : N.Balanced q) (k : ℕ) :
    (∑ j ∈ Finset.range k, eulerLoss (fun _ => lo) τ 1 p.Φ (p.w j) (p.w (j+1)) (p.g j)) ≤ H :=
  (le_add_of_nonneg_left ((p.w k).energy_nonneg hq.1)).trans (p.budget 1 one_pos k)

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]
    {q : S → ℝ} {lo hi M : ℝ} {C : TensorSlab U S lo hi M} {τ : ℝ} {v w : EulerProfile U S}
    {Φ : (S → ℝ) → ℝ → S → ℝ} {g : S → neumannForm U}

theorem TensorPair.bregman [IsFiniteMeasure (domainMeasure U)]
    (pair : TensorPair C τ Φ v w g) (hq : ∀ i, 0 < q i)
    (lp : 0 < lo) (tp : 0 < τ)
    (ct : Continuous (fun m => Φ m τ))
    (law : ∀ z, (∀ i, 0 ≤ z i) → (∀ i, 0 ≤ Φ z τ i) ∧ entropy q (Φ z τ) ≤ entropy q z) :
    w.energy q + eulerJump τ Φ v w ≤ v.energy q := by
  obtain ⟨p,hp,le⟩ := v.react hq ct law
  refine le_trans ?_ le
  rw [(w.parts hq).2,(p.parts hq).2,eulerJump,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨f,eq,e⟩ := pair.2 i
  have ef : f =ᵐ[domainMeasure U] fun x => p.val x i := by rw [hp]; exact eq
  obtain ⟨B,b⟩ := w.box
  let K := max p.box.choose B
  have bf : ∀ᵐ x ∂domainMeasure U, f x ∈ Icc (0:ℝ) K := by
    filter_upwards [ef,p.box.choose_spec] with x hx h
    rw [hx]
    exact ⟨(h i).1,(h i).2.trans (le_max_left _ _)⟩
  have bu : ∀ᵐ x ∂domainMeasure U, formInclusion U (g i) x ∈ Icc (0:ℝ) K := by
    rw [pair.1] at b
    exact b.mono fun _ h => ⟨(h i).1,(h i).2.trans (le_max_right _ _)⟩
  have diss := C.bregman e tp.le lp (hq i) bf bu
  have er : (∫ x, rel (q i) (f x) ∂domainMeasure U) =
      ∫ x, rel (q i) (p.val x i) ∂domainMeasure U := by
    apply integral_congr_ae
    filter_upwards [ef] with x hx
    rw [hx]
  have ej : (∫ x, rel (formInclusion U (g i) x+1) (f x+1) ∂domainMeasure U) =
      ∫ x, rel (formInclusion U (g i) x+1) (Φ (v.val x) τ i+1) ∂domainMeasure U := by
    apply integral_congr_ae
    filter_upwards [eq] with x hx
    rw [hx]
  rw [er,ej] at diss
  rw [pair.1]
  exact diss

theorem TensorPath.jump_budget [IsFiniteMeasure (domainMeasure U)] {E : Type*} [Fintype E] {N : Network S E}
    {H : ℝ} (p : TensorPath U N q lo hi M τ H) (hq : N.Balanced q) (lp : 0 < lo)
    (m : ℕ) : (∑ j ∈ Finset.range m, eulerJump τ p.Φ (p.w j) (p.w (j+1))) ≤ H := by
  refine (le_add_of_nonneg_left ((p.w m).energy_nonneg hq.1)).trans ?_
  induction m with
  | zero =>
    simpa using p.budget 1 one_pos 0
  | succ m ih =>
    have step := (p.pair m).bregman hq.1 lp p.tp (p.ct τ p.tp.le) fun z hz =>
      ⟨(p.flow z hz).2.2.1 τ p.tp.le,(p.flow z hz).2.2.2.2 τ p.tp.le⟩
    rw [Finset.sum_range_succ,add_comm (∑ j ∈ Finset.range m, _),← add_assoc]
    exact (add_le_add step le_rfl).trans ih

end SpatialRDAttractor.Entry

