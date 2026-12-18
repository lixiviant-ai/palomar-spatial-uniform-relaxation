module

public import SpatialRelaxation.NeumannLoss

@[expose] public section
open MeasureTheory
open scoped ENNReal
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {X S E : Type*} [Fintype S] [Fintype E]
    [MeasurableSpace X] {ν : Measure X}

/-- With nonnegative reaction majorant and positive diagonal diffusion,
the extended-valued loss is bounded by an ordinary integral. -/
theorem diagonal_loss_upper (N : Network S E) (q : S → ℝ) (u : X → S → ℝ)
    (p : X → Fin n → S → ℝ) (d : S → ℝ) (mp : ∀ i k, MemLp (fun x => p x k i) 2 ν)
    (hd : ∀ i, 0 < d i) {R : X → ℝ} (ir : Integrable R ν)
    (hn : ∀ᵐ x ∂ν, 0 ≤ R x)
    (hr : ∀ᵐ x ∂ν, N.extendedDissipation q (u x) ≤ ENNReal.ofReal (R x)) :
    (∫⁻ x, totalLoss N q (u x) (p x) (spatialDiagonal n d) ∂ν) ≤
      ENNReal.ofReal ((∫ x, R x ∂ν) + 4*(∑ i, d i * (∫ x, ∑ k, (p x k i)^2 ∂ν))) := by
  let G (i : S) (x : X) := ∑ k, (p x k i)^2
  let F (x : X) := ∑ i, d i * G i x
  have ig (i) : Integrable (G i) ν :=
    integrable_finsetSum _ fun k _ => (mp i k).integrable_sq
  have fi : Integrable F ν := integrable_finsetSum _ fun i _ => (ig i).const_mul _
  have fn (x) : 0 ≤ 4 * F x := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => mul_nonneg (hd i).le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have eq : (∫ x, F x ∂ν) = ∑ i, d i * (∫ x, ∑ k, (p x k i)^2 ∂ν) := by
    unfold F
    rw [integral_finsetSum _ (fun i _ => (ig i).const_mul _)]
    simp only [integral_const_mul,G]
  have ni : ∀ᵐ x ∂ν, 0 ≤ R x + 4*F x := hn.mono fun x h => add_nonneg h (fn x)
  have it : Integrable (fun x => R x + 4*F x) ν := ir.add (fi.const_mul _)
  rw [← eq,← integral_const_mul,← integral_add ir (fi.const_mul _),
    ofReal_integral_eq_lintegral_ofReal it ni]
  apply lintegral_mono_ae
  filter_upwards [hr,hn] with x hx nx
  have b : F x = ∑ k, ∑ i, p x k i * diffusion (spatialDiagonal n d) (p x) k i := by
    unfold F G
    rw [Finset.sum_comm (f := fun k i =>
      p x k i * diffusion (spatialDiagonal n d) (p x) k i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [diffusion,spatialDiagonal,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
    ring
  change _ ≤ ENNReal.ofReal (R x + 4*F x)
  rw [ENNReal.ofReal_add nx (fn x),b]
  exact add_le_add hx le_rfl

end SpatialRDAttractor.Entry

