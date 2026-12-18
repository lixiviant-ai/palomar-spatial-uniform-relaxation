module

public import SpatialRelaxation.JordanConvolution
public import SpatialRelaxation.JordanScale

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry

variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {q d : S → ℝ}
  {μ ρ C M K : ℝ} {k : ℕ}

/-- The modal convolution retains the perturbation scale ε. -/
theorem discrete_mode (rp : 0 ≤ ρ) (cp : 0 < C) (mp : 0 < M) (kp : 0 < K)
    (flow : ∀ t : ℝ, 0 ≤ t → ∀ x : N.modeSpace q μ,
      ‖jordanFlow (N.modeEnd q d μ) t x‖ ≤ C*((1+t)^k*exp (-ρ*t))*‖x‖) :
    ∃ D : ℝ, 0 < D ∧ ∀ (y : ModePath S) (a ε : ℝ) (H : ℕ → ℝ), 0 < a → 0 < ε → ε ≤ 1 →
    (∀ i, 0 ≤ H i) → (∀ t, 0 ≤ t → μ = 0 → N.meanMode q (y.value t)) →
    ‖y.value a‖ ≤ M*ε →
    (∀ i : ℕ, (∫ t in Ioc (a+i) (a+i+1), ‖y.liftedForce N q d μ t‖) ≤ K*H i) →
    ∀ (m : ℕ) (b : ℝ), b ∈ Ioc (a+m) (a+m+1) →
      ‖y.value b‖ ≤ ε*scaledMajorant ρ D k (fun i => H i/ε^2) m := by
  let P := C*(2^k*exp ρ)
  have pp : 0 < P := by unfold P; positivity
  refine ⟨P*(M+K),by positivity,?_⟩
  intro y a ε H ap ep eu hp mem init budget m b hb
  let G := fun i => H i/ε^2
  have gp (i) : 0 ≤ G i := div_nonneg (hp i) (sq_nonneg _)
  have bu (i : ℕ) : (∫ t in Ioc (a+i) (a+i+1), ‖y.liftedForce N q d μ t‖) ≤ (K*ε)*G i := by
    refine (budget i).trans ?_
    unfold G
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < ε^2)]
    nlinarith only [mul_le_mul_of_nonneg_left (show ε^2 ≤ ε by nlinarith) (mul_nonneg kp.le (hp i))]
  have ab := lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg m)) hb.1
  have bp := ap.trans ab
  have conv := jordan_convolution rp cp flow hb
    (fun T hT => y.lifted_integrable N q d μ ap.le (ap.trans hT)) bu
  have h0 := kernel_unit (i := 0) rp k hb (le_refl a) ab.le (by simp)
  simp only [Nat.cast_zero,sub_zero] at h0
  have ia : ‖modeLift N q μ (y.value a)‖ ≤ M*ε := (modeLift_norm N q μ (mem a ap.le)).le.trans init
  rw [← modeLift_norm N q μ (mem b bp.le),y.lifted_variation N q d μ ap.le ab.le bp mem]
  have first : ‖jordanOperator (N.modeEnd q d μ) (b-a) (modeLift N q μ (y.value a))‖ ≤
      C*(2^k * exp ρ * (1+(m:ℝ))^k * exp (-ρ*m))*(M*ε) := by
    rw [jordanOperator_apply]
    exact (flow _ (sub_nonneg.mpr ab.le) _).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left h0 cp.le) ia (norm_nonneg _) (by positivity))
  refine (norm_add_le _ _).trans ((add_le_add first conv).trans ?_)
  change _ ≤ ε*(P*(M+K)*(1+(m:ℝ))^k*(exp (-ρ*m)+blockSum ρ m G))
  have extra : 0 ≤ ε*P*(1+(m:ℝ))^k*(M*blockSum ρ m G + K*exp (-ρ*m)) := by
    have := blockSum_nonneg gp ρ m
    positivity
  unfold P at extra ⊢
  linarith only [extra]

end SpatialRDAttractor.Entry

