module

public import SpatialRelaxation.Spectral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

open MeasureTheory Filter
namespace SpatialRDAttractor.Entry

variable {S E X : Type*} [Fintype S] [Fintype E] [MeasurableSpace X] {μ : Measure X}

/-- The reaction linearization commutes with a weighted spatial projection.
Only the products with the spatial weight need to be integrable. -/
theorem reaction_projection (N : Network S E) (q : S → ℝ) (v : X → S → ℝ) (f : X → ℝ)
    (hv : ∀ i, Integrable (fun x => f x * v x i) μ) (i : S) :
    Integrable (fun x => f x * N.reactionOp q (v x) i) μ ∧
      (∫ x, f x * N.reactionOp q (v x) i ∂μ) =
        N.reactionOp q (fun k => ∫ x, f x * v x k ∂μ) i := by
  let a := fun e k => (N.src e k : ℝ) / Real.sqrt (q k)
  let b := fun e x => ∑ k, a e k * (f x * v x k)
  let c := fun e x => N.flux q e * b e x * N.scaledChange q e i
  have ib (e) : Integrable (b e) μ :=
    integrable_finsetSum _ fun k _ => (hv k).const_mul (a e k)
  have ic (e) : Integrable (c e) μ := ((ib e).const_mul _).mul_const _
  have eq (x) : f x * N.reactionOp q (v x) i = ∑ e, c e x := by
    rw [Network.reactionOp,Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold c b a Network.complexPair
    rw [← mul_assoc,mul_left_comm (f x) (N.flux q e),Finset.mul_sum]
    simp only [mul_left_comm (f x)]
  simp_rw [eq]
  refine ⟨integrable_finsetSum _ (fun e _ => ic e),?_⟩
  rw [integral_finsetSum _ (fun e _ => ic e),Network.reactionOp]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold c b
  rw [integral_mul_const,integral_const_mul,integral_finsetSum _
    (fun k _ => (hv k).const_mul (a e k))]
  simp only [integral_const_mul,a,Network.complexPair]

/-- A pointwise remainder controlled by an integrable cost remains
controlled after projection against any bounded mode. -/
theorem reaction_residual (N : Network S E) (q : S → ℝ) (v : X → S → ℝ) (f : X → ℝ)
    (hv : ∀ i, Integrable (fun x => f x * v x i) μ) (i : S)
    {r R : X → ℝ} {C L : ℝ} (ir : Integrable r μ) (iR : Integrable R μ)
    (mf : AEStronglyMeasurable f μ) (lp : 0 ≤ L) (bf : ∀ᵐ x ∂μ, |f x| ≤ L)
    (err : ∀ᵐ x ∂μ, |R x - N.reactionOp q (v x) i| ≤ C * r x) :
    |(∫ x, f x * R x ∂μ) - N.reactionOp q (fun k => ∫ x, f x * v x k ∂μ) i| ≤
      L*C*(∫ x, r x ∂μ) := by
  obtain ⟨ia,eq⟩ := reaction_projection N q v f hv i
  have ib := iR.bdd_mul mf (c := L) (by simpa only [Real.norm_eq_abs] using bf)
  rw [← eq,← integral_sub ib ia,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae (ib.sub ia).abs
    (ir.const_mul _) ?_)
  filter_upwards [bf,err] with x hx he
  change |f x * R x - f x * N.reactionOp q (v x) i| ≤ L*C*r x
  rw [← mul_sub,abs_mul,mul_assoc]
  exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left he lp)

end SpatialRDAttractor.Entry
