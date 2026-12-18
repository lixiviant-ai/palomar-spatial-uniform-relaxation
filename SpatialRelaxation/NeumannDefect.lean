module

public import SpatialRelaxation.NeumannMode

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry.NeumannBasis

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    (b : NeumannBasis U) (i : b.ι)

/-- Separate the principal diffusion term and charge the remainder to
the shell volume and two gradient energies. -/
theorem diffusion_defect {v R z : (Fin n → ℝ) → ℝ} {a F p : (Fin n → ℝ) → Fin n → ℝ}
    (hv : SobolevGradient (domainMeasure U) v a)
    (hz : SobolevGradient (domainMeasure U) z p)
    (ir : Integrable R (domainMeasure U))
    (mf : ∀ k, MemLp (fun x => F x k) 2 (domainMeasure U))
    {K L : ℝ} (he : ∀ᵐ x ∂domainMeasure U, |b.e i x| ≤ L)
    (bz : ∀ᵐ x ∂domainMeasure U, |z x| ≤ K) (d : ℝ)
    (shell : ∀ᵐ x ∂domainMeasure U, z x ≠ 1 → ∀ k, F x k = d*a x k) :
    |(∫ x, b.e i x * R x - ∑ k, (b.w i).val.snd k x * F x k ∂domainMeasure U) -
      ((∫ x, b.e i x * R x ∂domainMeasure U) -
        b.μ i*d*(∫ x, b.e i x * v x ∂domainMeasure U))| ≤
      (∫ x, ∑ k, (F x k - d*a x k)^2 ∂domainMeasure U) +
        (2*b.μ i*L^2*(∫ x, z x^2 ∂domainMeasure U) +
          4*L^2*(∫ x, ∑ k, p x k^2 ∂domainMeasure U)) := by
  let r := fun x k => F x k - d*a x k
  have mr (k) : MemLp (fun x => r x k) 2 (domainMeasure U) :=
    (mf k).sub ((hv.2.1 k).const_mul d)
  have hs : ∀ᵐ x ∂domainMeasure U, z x ≠ 1 → ∀ k, r x k = 0 := by
    filter_upwards [shell] with x hx h k
    exact sub_eq_zero.mpr (hx h k)
  have aux {x A B : ℝ} (h : x^2 ≤ A*B) (ha : 0 ≤ A) (hb : 0 ≤ B) : |x| ≤ A+B := by
    exact le_of_sq_le_sq (by rw [sq_abs];nlinarith [mul_nonneg ha hb]) (add_nonneg ha hb)
  rw [b.flux_split i hv ir mf he d,sub_right_comm,sub_self,zero_sub,abs_neg]
  refine aux (b.shell_error i hz bz he mr hs)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
  have mp := b.nonneg i
  exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
    (mul_nonneg (by positivity) (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))

end SpatialRDAttractor.Entry.NeumannBasis

