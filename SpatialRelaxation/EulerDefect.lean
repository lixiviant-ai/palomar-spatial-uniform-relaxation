module

public import SpatialRelaxation.EulerDensity
public import SpatialRelaxation.EulerJump

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {lo τ H B C : ℝ} {q d : S → ℝ}

theorem EulerPath.defect (p : EulerPath U N q d τ H)
    (hq : N.Balanced q) (lp : 0 < lo) (hd : ∀ i, lo ≤ d i)
    (bp : 0 ≤ B) (cp : 0 ≤ C)
    (u : ℕ → ℝ) (v : ℕ → (Fin n → ℝ) → ℝ)
    (jump : ∀ j, |u j| ≤ B * eulerJump τ p.Φ (p.w j) (p.w (j+1)))
    (space : ∀ j, ∀ᵐ x ∂domainMeasure U, |v j x| ≤ C * eulerDensity (p.g j) x)
    (m : ℕ) :
    (∑ j ∈ Finset.range m, (|u j| + τ * ∫ x, |v j x| ∂domainMeasure U)) ≤
      (B+C/lo)*H := by
  rw [Finset.sum_add_distrib,add_mul]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (p.jump_budget hq (fun i => lp.trans_le (hd i)) m) bp)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => jump j
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.spent hq m) (div_nonneg cp lp.le))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ formInclusion U (p.g j i) x := by
    obtain ⟨_,b⟩ := (p.w (j+1)).box
    rw [(p.pair j).1] at b
    exact b.mono fun _ h i => (h i).1
  obtain ⟨ig,eq⟩ := euler_density (p.g j) nn
  have est := integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg (v j x))
    (ig.const_mul C) (space j)
  rw [integral_const_mul,eq] at est
  refine (mul_le_mul_of_nonneg_left est p.tp.le).trans ?_
  have b : τ*lo*(∑ i, eulerCost (p.g j i) 1) ≤
      eulerLoss d τ 1 p.Φ (p.w j) (p.w (j+1)) (p.g j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have gn := eulerCost_nonneg (p.g j i) zero_lt_one ((nn.mono fun _ h => h i))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hd i) p.tp.le) gn).trans
      (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _))
  apply le_trans _ (mul_le_mul_of_nonneg_left b (div_nonneg cp lp.le))
  exact le_of_eq (by field_simp)

end SpatialRDAttractor.Entry
