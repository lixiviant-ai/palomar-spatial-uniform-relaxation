module

public import SpatialRelaxation.NeumannHessian
public import SpatialRelaxation.NeumannResidual
public import SpatialRelaxation.NeumannTaylor
public import SpatialRelaxation.NeumannReaction

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {q : S → ℝ}
    {χ : (S → ℝ) → ℝ}

theorem smooth_coordinate (q : S → ℝ) (sc : ContDiff ℝ ∞ χ)
    (kc : HasCompactSupport χ) (i : S) :
    ContDiff ℝ ∞ (cutCoordinate q χ i) ∧ HasCompactSupport (cutCoordinate q χ i) := by
  refine ⟨sc.mul ?_,kc.mul_right⟩
  fun_prop

theorem cut_rate_cost (hq : N.Balanced q) (sc : ContDiff ℝ ∞ χ)
    (kc : HasCompactSupport χ) (hc : χ =ᶠ[𝓝 q] 1) (i : S) (n : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : S → Fin n → Fin n → ℝ), ‖A‖ ≤ M →
      ∀ (z : S → ℝ) (p : Fin n → S → ℝ), (∀ k, 0 ≤ z k) →
      |rate N (cutCoordinate q χ i) z p A -
        N.reactionOp q (fun k => cutCoordinate q χ k z) i| ≤ C*(entropy q z + ‖p‖^2) := by
  obtain ⟨sm,kg⟩ := smooth_coordinate q sc kc i
  obtain ⟨H,hp,hs⟩ := rate_hessian_bound N n M sm kg
  obtain ⟨s,k,z,f⟩ := cut_residual_flat hq sc kc hc i
  obtain ⟨C,cp,t⟩ := entropy_taylor hq.1 s k z f
  refine ⟨H+C,by positivity,?_⟩
  intro A ha u p hu
  have ep : 0 ≤ entropy q u := (sq_nonneg _).trans (entropy_root_coordinate hq.1 hu i)
  refine (abs_sub_le _ (fderiv ℝ (cutCoordinate q χ i) u (N.field u)) _).trans ?_
  exact (add_le_add (hs u p A ha) (t u hu)).trans (by
    linarith only [mul_nonneg hp ep,mul_nonneg cp.le (sq_nonneg ‖p‖)])

noncomputable def modeVector (b : NeumannBasis U) (j : b.ι)
    (q : S → ℝ) (χ : (S → ℝ) → ℝ) (u : (Fin n → ℝ) → S → ℝ) (i : S) :=
  ∫ x, b.e j x * cutCoordinate q χ i (u x) ∂domainMeasure U

theorem projected_cost [IsFiniteMeasure (domainMeasure U)]
    (b : NeumannBasis U) (j : b.ι) {L : ℝ} (lp : 0 < L)
    (he : ∀ᵐ x ∂domainMeasure U, |b.e j x| ≤ L)
    (hq : N.Balanced q) (sc : ContDiff ℝ ∞ χ)
    (kc : HasCompactSupport χ) (hc : χ =ᶠ[𝓝 q] 1) (i : S) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : S → Fin n → Fin n → ℝ), ‖A‖ ≤ M →
      ∀ (u : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ),
      (∀ᵐ x ∂domainMeasure U, ∀ k, 0 ≤ u x k) →
      (∀ k, SobolevGradient (domainMeasure U) (fun x => Real.sqrt (u x k)) (fun x l => p x l k)) →
      Integrable (fun x => entropy q (u x)) (domainMeasure U) →
      Integrable (fun x => ‖p x‖^2) (domainMeasure U) →
      Integrable (fun x => rate N (cutCoordinate q χ i) (u x) (p x) A) (domainMeasure U) →
      |(∫ x, b.e j x * rate N (cutCoordinate q χ i) (u x) (p x) A ∂domainMeasure U) -
        N.reactionOp q (modeVector b j q χ u) i| ≤
      C*((∫ x, entropy q (u x) ∂domainMeasure U) + ∫ x, ‖p x‖^2 ∂domainMeasure U) := by
  obtain ⟨C,cp,t⟩ := cut_rate_cost hq sc kc hc i n M
  refine ⟨L*C,by positivity,?_⟩
  intro A ha u p nn grad ie ip ir
  let v := fun x k => cutCoordinate q χ k (u x)
  have iv (k) : Integrable (fun x => b.e j x * v x k) (domainMeasure U) := by
    obtain ⟨sm,kg⟩ := smooth_coordinate q sc kc k
    exact (Lp.memLp _).integrable_mul (concentration_chain nn grad sm kg).1
  rw [← integral_add ie ip]
  exact reaction_residual N q v (b.e j) iv i (ie.add ip) ir (Lp.memLp _).aestronglyMeasurable
    lp.le he (nn.mono fun x hx => t A ha (u x) (p x) hx)

end SpatialRDAttractor.Entry

