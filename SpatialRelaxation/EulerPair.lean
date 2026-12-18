module

public import SpatialRelaxation.EulerOrder
public import SpatialRelaxation.EulerReaction

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q d : S → ℝ} {τ : ℝ}

structure EulerProfile (U : Set (Fin n → ℝ)) (S : Type*) [Fintype S] where
  val : (Fin n → ℝ) → S → ℝ
  meas : Measurable val
  box : ∃ K : ℝ, ∀ᵐ x ∂domainMeasure U, ∀ i, val x i ∈ Icc (0:ℝ) K

def EulerPair (U : Set (Fin n → ℝ)) (d : S → ℝ) (τ : ℝ)
    (Φ : (S → ℝ) → ℝ → S → ℝ) (v w : EulerProfile U S)
    (g : S → neumannForm U) : Prop :=
  w.val = (fun x j => formInclusion U (g j) x) ∧
    ∀ i, ∃ f : DomainL2 U, (f =ᵐ[domainMeasure U] fun x => Φ (v.val x) τ i) ∧
      EulerStep (τ*d i) f (g i)

theorem euler_pair (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (tp : 0 < τ) (hd : ∀ i, 0 < d i) {Φ : (S → ℝ) → ℝ → S → ℝ}
    (ct : Continuous (fun m => Φ m τ))
    (nn : ∀ m, (∀ i, 0 ≤ m i) → ∀ i, 0 ≤ Φ m τ i) (v : EulerProfile U S) :
    ∃ w g, EulerPair U d τ Φ v w g := by
  let _ := domainProbability op bd ne
  obtain ⟨K,vb⟩ := v.box
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := (0 : S → ℝ)) (b := fun _ => K)).exists_bound_of_continuousOn
    ct.continuousOn
  have ub (i : S) : ∀ᵐ x ∂domainMeasure U, Φ (v.val x) τ i ∈ Icc (0:ℝ) L := by
    filter_upwards [vb] with x hx
    refine ⟨nn _ (fun j => (hx j).1) i,?_⟩
    exact (le_abs_self _).trans ((norm_le_pi_norm (Φ (v.val x) τ) i).trans
      (hL _ ⟨fun j => (hx j).1,fun j => (hx j).2⟩))
  have m (i : S) : MemLp (fun x => Φ (v.val x) τ i) 2 (domainMeasure U) := by
    refine MemLp.of_bound (((measurable_pi_apply i).comp
      (ct.measurable.comp v.meas)).aestronglyMeasurable) L ?_
    filter_upwards [ub i] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2
  let f : S → DomainL2 U := fun i => (m i).toLp _
  choose g eq using fun i => euler_solve (mul_pos tp (hd i)) (f i)
  let w := fun x i => formInclusion U (g i) x
  have wb (i : S) : ∀ᵐ x ∂domainMeasure U, w x i ∈ Icc (0:ℝ) L := by
    have h : ∀ᵐ x ∂domainMeasure U, f i x ∈ Icc (0:ℝ) L := by
      filter_upwards [(m i).coeFn_toLp,ub i] with x e b
      unfold f
      rw [e]
      exact b
    have p := (mul_pos tp (hd i)).le
    exact ((eq i).nonneg p op bd ne (h.mono fun _ r => r.1)).and
      ((eq i).upper p (h.mono fun _ r => r.2))
  have wm : Measurable w := Measurable.of_eval fun i =>
    (Lp.stronglyMeasurable (formInclusion U (g i))).measurable
  exact ⟨⟨w,wm,L,ae_all_iff.mpr wb⟩,g,rfl,fun i => ⟨f i,(m i).coeFn_toLp,eq i⟩⟩

end SpatialRDAttractor.Entry
