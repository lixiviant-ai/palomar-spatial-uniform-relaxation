module

public import SpatialRelaxation.WindowPoincare
public import SpatialRelaxation.WindowStar
public import Mathlib.MeasureTheory.Function.L2Space

/-! Transfer of Poincaré to the Sobolev completion. The two comparison
estimates and approximation argument are adapted from Spatial.Part08
of the Apache-2.0 conservative companion. -/

@[expose] public section

open MeasureTheory Set Real Filter Topology
namespace SpatialRDAttractor.Entry

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem meanTransfer {v f : Ω → ℝ} (iv : MemLp v 2 μ) (ig : MemLp f 2 μ) (a : ℝ) :
    (∫ x, (v x - (∫ y, v y ∂μ))^2 ∂μ) ≤
    2*(∫ x, (v x-f x)^2 ∂μ) + 2*(∫ x, (f x-a)^2 ∂μ) := by
  have p := shiftVariance (iv.integrable (by norm_num)) iv.integrable_sq
  have n : (∫ x, (v x - (∫ y, v y ∂μ))^2 ∂μ) ≤ (∫ x, (v x-a)^2 ∂μ) := by
    rw [(p _).2,(p a).2]
    nlinarith only [sq_nonneg ((∫ x, v x ∂μ)-a)]
  refine n.trans ?_
  have d : Integrable (fun x => (v x-f x)^2) μ := (iv.sub ig).integrable_sq
  have g := (shiftVariance (ig.integrable (by norm_num)) ig.integrable_sq a).1
  rw [← integral_const_mul,← integral_const_mul,← integral_add (d.const_mul _) (g.const_mul _)]
  refine integral_mono (p _).1 ((d.const_mul _).add (g.const_mul _)) ?_
  intro x
  change (v x-a)^2 ≤ 2*(v x-f x)^2 + 2*(f x-a)^2
  nlinarith only [sq_nonneg (v x - 2*f x + a)]

variable {K : Type*} [Fintype K]

omit [IsProbabilityMeasure μ] in
theorem gradientTransfer {v f : Ω → K → ℝ}
    (iv : ∀ i, MemLp (fun x => v x i) 2 μ) (ig : ∀ i, MemLp (fun x => f x i) 2 μ)
    (b : Integrable (fun x => ∑ i, (v x i)^2) μ) :
    (∫ x, ∑ i, (f x i)^2 ∂μ) ≤
    2*(∫ x, ∑ i, (f x i - v x i)^2 ∂μ) + 2*(∫ x, ∑ i, (v x i)^2 ∂μ) := by
  have a : Integrable (fun x => ∑ i, (f x i)^2) μ :=
    integrable_finsetSum _ fun i _ => (ig i).integrable_sq
  have d : Integrable (fun x => ∑ i, (f x i-v x i)^2) μ :=
    integrable_finsetSum _ fun i _ => ((ig i).sub (iv i)).integrable_sq
  rw [← integral_const_mul,← integral_const_mul,← integral_add (d.const_mul _) (b.const_mul _)]
  refine integral_mono a ((d.const_mul _).add (b.const_mul _)) ?_
  intro x
  change (∑ i, (f x i)^2) ≤ 2*(∑ i, (f x i-v x i)^2)+2*(∑ i, (v x i)^2)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith only [sq_nonneg (f x i - 2*v x i)]

end

/-- Poincaré estimate for strong Sobolev gradients on Lipschitz domains,
including the zero-gradient case. -/
theorem rootPoincare {n : ℕ} {U : Set (Fin n → ℝ)}
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ v w, SobolevGradient (domainMeasure U) v w →
      (∫ x, (v x - ∫ y, v y ∂domainMeasure U)^2 ∂domainMeasure U) ≤
        P * ∫ x, ∑ k, (w x k)^2 ∂domainMeasure U := by
  let μ := domainMeasure U
  let _ := domainProbability op bd conn.1
  obtain ⟨C, cp, smooth⟩ := window_poincare op bd conn (lip.starCover op bd)
  refine ⟨4 * C, by positivity, ?_⟩
  rintro v w ⟨iv,iw,f,c,b,d,p,q⟩
  have t : Integrable (fun x => ∑ k, (w x k)^2) μ :=
    integrable_finsetSum _ fun i _ => (iw i).integrable_sq
  let W := ∫ x, ∑ i, (w x i)^2 ∂μ
  let D := fun j => ∫ x, ∑ i, (coordGradient (f j) x i - w x i)^2 ∂μ
  let F := fun j => ∫ x, (v x-f j x)^2 ∂μ
  have j : Tendsto (fun k => 2*F k + 2*(C*(2*D k+2*W))) atTop (𝓝 (4*C*W)) := by
    rw [show 4*C*W = 2*0+2*(C*(2*0+2*W)) by ring]
    exact (p.const_mul 2).add ((((q.const_mul 2).add_const (2*W)).const_mul C).const_mul 2)
  refine ge_of_tendsto j (Eventually.of_forall fun k => ?_)
  have r := (smooth (f k) (c k)).trans (mul_le_mul_of_nonneg_left
    (gradientTransfer (v := w) (f := coordGradient (f k)) iw (d k) t) cp)
  exact (meanTransfer iv (b k) (∫ x, f k x ∂μ)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left r (by norm_num)))

end SpatialRDAttractor.Entry
