module

public import SpatialRelaxation.EulerPair
public import SpatialRelaxation.EntropyEndpoint

@[expose] public section
open MeasureTheory Set Filter Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]
    {q : S → ℝ} {u : (Fin n → ℝ) → S → ℝ}

noncomputable def euler_truncate (hq : ∀ i, 0 < q i) (mu : Measurable u)
    (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i) (m : ℕ) : EulerProfile U S where
  val x i := min (u x i) (q i + m)
  meas := Measurable.of_eval fun i =>
    ((measurable_pi_apply i).comp mu).min measurable_const
  box := by
    refine ⟨‖q‖+m,?_⟩
    filter_upwards [nn] with x hx i
    have h : q i ≤ ‖q‖ := (le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm q i))
    exact ⟨le_min (hx i) (add_nonneg (hq i).le (Nat.cast_nonneg m)),
      (min_le_right _ _).trans (add_le_add h le_rfl)⟩

theorem euler_truncate_eq (hq : ∀ i, 0 < q i) (mu : Measurable u)
    (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i) (x : Fin n → ℝ) :
    ∀ᶠ m : ℕ in atTop, (euler_truncate hq mu nn m).val x = u x := by
  obtain ⟨M,hm⟩ := exists_nat_gt ‖u x‖
  filter_upwards [eventually_ge_atTop M] with m h
  funext i
  have a : u x i ≤ ‖u x‖ := (le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm (u x) i))
  exact min_eq_left (a.trans ((hm.le.trans (Nat.cast_le.mpr h)).trans
    (le_add_of_nonneg_left (hq i).le)))

/-- A cap at or above the reference cannot increase relative entropy.
Test the dual inequality at the logarithm of the cap. -/
private theorem rel_cap {x q b : ℝ} (hq : 0 < q) (hb : q ≤ b) :
    rel q (min x b) ≤ rel q x := by
  rcases le_total x b with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  have bp := hq.trans_le hb
  have l := log_nonneg ((one_le_div hq).mpr hb)
  have a := rel_dual (bp.le.trans h) hq (log (b/q))
  rw [exp_log (div_pos bp hq),mul_sub,mul_div_cancel₀ _ hq.ne'] at a
  unfold rel at *
  linarith only [a,mul_le_mul_of_nonneg_left h l]

theorem euler_truncate_entropy (hq : ∀ i, 0 < q i) (mu : Measurable u)
    (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (fin : Integrable (fun x => entropy q (u x)) (domainMeasure U)) (m : ℕ) :
    let v := euler_truncate hq mu nn m
    (∀ᵐ x ∂domainMeasure U, entropy q (v.val x) ≤ entropy q (u x)) ∧
    Integrable (fun x => entropy q (v.val x)) (domainMeasure U) ∧
    (∫ x, entropy q (v.val x) ∂domainMeasure U) ≤
      ∫ x, entropy q (u x) ∂domainMeasure U := by
  intro v
  have b : ∀ᵐ x ∂domainMeasure U, entropy q (v.val x) ≤ entropy q (u x) :=
    Eventually.of_forall fun _ => Finset.sum_le_sum fun i _ =>
      rel_cap (hq i) (le_add_of_nonneg_right (Nat.cast_nonneg m))
  have ie : Integrable (fun x => entropy q (v.val x)) (domainMeasure U) := by
    refine fin.mono' ((continuous_entropy hq).measurable.comp v.meas).aestronglyMeasurable ?_
    filter_upwards [v.box.choose_spec,b] with x hx bound
    have hn : 0 ≤ entropy q (v.val x) :=
      Finset.sum_nonneg fun i _ => rel_nonneg (hx i).1 (hq i)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact bound
  exact ⟨b,ie,integral_mono_ae ie fin b⟩

end SpatialRDAttractor.Entry

