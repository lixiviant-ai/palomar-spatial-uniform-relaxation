module

public import SpatialRelaxation.NeumannQuadratic
public import SpatialRelaxation.NeumannFirst
public import SpatialRelaxation.NeumannSobolev

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry.NeumannBasis
variable {n : ℕ} {U : Set (Fin n → ℝ)} (b : NeumannBasis U)

theorem affine_gradient (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (j : b.ι) (c t : ℝ) :
    SobolevGradient (domainMeasure U) (fun z => c+t*b.e j z)
      (fun z k => t*(b.w j).val.snd k z) := by
  let _ := domainProbability op bd ne
  simpa only [sub_neg_eq_add,add_comm c] using ((b.gradient j).scale t).sub_const (-c)

/-- Constant shifts leave the diffusion energy of a single mode unchanged. -/
theorem affine_energy {S : Type*} [Fintype S] (j : b.ι) (d x : S → ℝ) (a : ℝ) :
    gradEnergy U d (fun z k i => a*x i*(b.w j).val.snd k z) =
      a^2*b.μ j*(∑ i, d i*x i^2) := by
  have e := neumann_mode_energy b.e b.μ b.w b.value b.weak j
  unfold gradEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_pow,← Finset.mul_sum,integral_const_mul,e]
  ring

end SpatialRDAttractor.Entry.NeumannBasis

