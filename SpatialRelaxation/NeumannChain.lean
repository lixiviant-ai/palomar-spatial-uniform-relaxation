module

public import SpatialRelaxation.NeumannChainBase

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {n : ℕ} {U : Set (Fin n → ℝ)}
    {u : (Fin n → ℝ) → S → ℝ} {p : (Fin n → ℝ) → Fin n → S → ℝ}
    {f : (S → ℝ) → ℝ}

private theorem square_compact (kf : HasCompactSupport f) :
    HasCompactSupport (fun z : S → ℝ => f (fun i => z i ^ 2)) := by
  obtain ⟨R, hR⟩ := kf.isBounded.subset_closedBall 0
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (√R))
  intro z hz
  have hh : ‖(fun i => z i ^ 2)‖ ≤ R :=
    mem_closedBall_zero_iff.mp (hR (subset_tsupport f hz))
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
  intro i
  apply le_sqrt_of_sq_le
  rw [Real.norm_eq_abs, sq_abs]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    ((norm_le_pi_norm (fun i => z i ^ 2) i).trans hh))

private theorem square_chain (hf : ContDiff ℝ 1 f) (x a : S → ℝ) :
    fderiv ℝ (fun z : S → ℝ => f (fun i => z i ^ 2)) x a =
      fderiv ℝ f (fun i => x i ^ 2) (fun i => 2*x i*a i) := by
  let F := fun z : S → ℝ => fun i => z i ^ 2
  have hF : ContDiff ℝ 1 F := contDiff_pi.mpr fun i =>
    (contDiff_apply ℝ (fun _ : S => ℝ) i).pow 2
  have hline : HasDerivAt (fun t : ℝ => x + t • a) a 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x)
  have hs : HasDerivAt (fun t : ℝ => F (x + t • a)) (fun i => 2*x i*a i) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    simpa [F] using ((hasDerivAt_pi.mp hline i).fun_pow 2)
  have he := ((hf.comp hF).differentiable one_ne_zero x).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hline (by simp)
  exact he.unique ((hf.differentiable one_ne_zero (F x)).hasFDerivAt.comp_hasDerivAt_of_eq 0
    hs (by simp))

/-- Compose the square-root jets with a cutoff in concentrations.
The square map is smooth at zero and requires no division there. -/
theorem concentration_chain [IsFiniteMeasure (domainMeasure U)]
    (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (h : ∀ i, SobolevGradient (domainMeasure U) (fun x => √(u x i)) (fun x k => p x k i))
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    SobolevGradient (domainMeasure U) (fun x => φ (u x))
      (fun x k => fderiv ℝ φ (u x) (gradient (u x) (p x) k)) := by
  have hf : ContDiff ℝ 1 φ := sm.of_le (by simp)
  let F := fun z : S → ℝ => φ (fun i => z i ^ 2)
  have sf : ContDiff ℝ 1 F := hf.comp
    (contDiff_pi.mpr fun i => (contDiff_apply ℝ (fun _ : S => ℝ) i).pow 2)
  obtain ⟨v,hv,ha⟩ := (form_vector_chain (v := fun x i => √(u x i)) (p := p) h sf
    (square_compact kg)).exists_form
  apply (mem_neumannForm_iff (v := v.val) (f := fun x => φ (u x))
    (a := fun x k => fderiv ℝ φ (u x) (gradient (u x) (p x) k)) ?_ ?_).mp v.property
  · refine hv.trans ?_
    filter_upwards [nn] with x hx
    unfold F
    rw [show (fun i => √(u x i) ^ 2) = u x from funext fun i => sq_sqrt (hx i)]
  · intro k
    refine (ha k).trans ?_
    filter_upwards [nn] with x hx
    unfold F
    rw [square_chain hf,show (fun i => √(u x i) ^ 2) = u x from funext fun i => sq_sqrt (hx i)]
    rfl

end SpatialRDAttractor.Entry
