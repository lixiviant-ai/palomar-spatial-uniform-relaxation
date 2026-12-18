module

public import SpatialRelaxation.NeumannEvolution

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {X S E : Type*} [Fintype S] [Fintype E]
    [MeasurableSpace X] {ν : Measure X}

private theorem integral_ofReal_lower {F : X → ℝ} {G : X → ℝ≥0∞}
    (i : Integrable F ν) (h : ∀ᵐ x ∂ν, ENNReal.ofReal (F x) ≤ G x) :
    ENNReal.ofReal (∫ x, F x ∂ν) ≤ ∫⁻ x, G x ∂ν := by
  have ip : Integrable (fun x => max (F x) 0) ν := i.pos_part
  refine (ENNReal.ofReal_le_ofReal (integral_mono i ip (fun x => le_max_left _ _))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal ip (Eventually.of_forall fun _ => le_max_right _ _)]
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  rcases le_total (F x) 0 with p | p
  · simp [max_eq_right p]
  rw [max_eq_left p]
  exact hx

/-- A signed lower bound on the reaction cost can be combined with
the exact diffusion energy before passing to extended nonnegative reals. -/
theorem diagonal_loss (N : Network S E) (q : S → ℝ) (u : X → S → ℝ)
    (p : X → Fin n → S → ℝ) (d : S → ℝ) (mp : ∀ i k, MemLp (fun x => p x k i) 2 ν)
    {R : X → ℝ} (ir : Integrable R ν)
    (hr : ∀ᵐ x ∂ν, ENNReal.ofReal (R x) ≤ N.extendedDissipation q (u x)) :
    ENNReal.ofReal ((∫ x, R x ∂ν) + 4*(∑ i, d i * (∫ x, ∑ k, (p x k i)^2 ∂ν))) ≤
      ∫⁻ x, totalLoss N q (u x) (p x) (spatialDiagonal n d) ∂ν := by
  let G (i : S) (x : X) := ∑ k, (p x k i)^2
  let F (x : X) := ∑ i, d i * G i x
  have ig (i) : Integrable (G i) ν :=
    integrable_finsetSum _ fun k _ => (mp i k).integrable_sq
  have fi : Integrable F ν := integrable_finsetSum _ fun i _ => (ig i).const_mul _
  have eq : (∫ x, F x ∂ν) = ∑ i, d i * (∫ x, ∑ k, (p x k i)^2 ∂ν) := by
    unfold F
    rw [integral_finsetSum _ (fun i _ => (ig i).const_mul _)]
    simp only [integral_const_mul,G]
  rw [← eq,← integral_const_mul,← integral_add ir (fi.const_mul _)]
  apply integral_ofReal_lower (ir.add (fi.const_mul _))
  filter_upwards [hr] with x hx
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
  change ENNReal.ofReal (R x + 4 * F x) ≤ _
  rw [b]
  exact ENNReal.ofReal_add_le.trans (add_le_add hx le_rfl)

theorem diagonal_loss_diffusion (N : Network S E) (q : S → ℝ) (u : X → S → ℝ)
    (p : X → Fin n → S → ℝ) (d : S → ℝ) (mp : ∀ i k, MemLp (fun x => p x k i) 2 ν) :
    ENNReal.ofReal (4*(∑ i, d i * (∫ x, ∑ k, (p x k i)^2 ∂ν))) ≤
      ∫⁻ x, totalLoss N q (u x) (p x) (spatialDiagonal n d) ∂ν := by
  simpa using diagonal_loss N q u p d mp (R := fun _ => 0) (integrable_zero _ _ _)
    (by simp)

end SpatialRDAttractor.Entry
