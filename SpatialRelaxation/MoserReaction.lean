module

public import SpatialRelaxation.NeumannTaylor
public import SpatialRelaxation.Equilibrium

@[expose] public section
open Real Set Metric
namespace SpatialRDAttractor.Entry
variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {R : ℝ}

/-- The reaction contribution in the even-power test grows at most
linearly in the exponent, with a coefficient fixed on the bounded range. -/
theorem moser_reaction (hq : N.Balanced q) (rp : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : S → ℝ, ‖z‖ ≤ R → ∀ m : ℕ, 1 ≤ m →
      (∑ i, (2*(m:ℝ))*(z i-q i)^(2*m-1)*N.field z i) ≤
        C*m*(∑ i, (z i-q i)^(2*m)) := by
  let T := R + ‖q‖
  have smooth : ContDiff ℝ 1 N.field := by
    apply contDiff_pi.mpr
    intro i
    unfold Network.field Network.flux Network.monomial
    fun_prop
  obtain ⟨M,hm⟩ := (isCompact_closedBall (0 : S → ℝ) T).exists_bound_of_continuousOn
    (smooth.continuous_fderiv one_ne_zero).continuousOn
  let L := |M|+1
  have lp : 0 < L := by unfold L; positivity
  refine ⟨2*L*((Fintype.card S : ℝ)+1),by positivity,?_⟩
  intro z hz m mp
  have qt : q ∈ closedBall (0 : S → ℝ) T := by
    rw [mem_closedBall,dist_zero_right]
    exact le_add_of_nonneg_left rp.le
  have zt : z ∈ closedBall (0 : S → ℝ) T := by
    rw [mem_closedBall,dist_zero_right]
    exact hz.trans (le_add_of_nonneg_right (norm_nonneg _))
  have bound := (convex_closedBall (0 : S → ℝ) T).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => smooth.differentiable one_ne_zero y) hm qt zt
  rw [N.balancedZero hq,sub_zero] at bound
  let H := ∑ i, (z i-q i)^(2*m)
  have nn (i : S) : 0 ≤ (z i-q i)^(2*m) := by
    rw [mul_comm 2 m,pow_mul]
    exact sq_nonneg _
  have hn : 0 ≤ H := Finset.sum_nonneg fun i _ => nn i
  have term (i : S) (_ : i ∈ Finset.univ) :
      (2*(m:ℝ))*(z i-q i)^(2*m-1)*N.field z i ≤ 2*L*m*H := by
    obtain ⟨j,hj,top⟩ := Finset.exists_max_image Finset.univ (fun k => |z k-q k|)
      ⟨i,Finset.mem_univ _⟩
    have diff : ‖z-q‖ ≤ |z j-q j| := by
      refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun k => ?_
      rw [Real.norm_eq_abs,Pi.sub_apply]
      exact top k (Finset.mem_univ _)
    have f : |N.field z i| ≤ L*|z j-q j| := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans (bound.trans
        (mul_le_mul ((le_abs_self M).trans (lt_add_one _).le) diff (norm_nonneg _) lp.le))
    have p : |z j-q j|^(2*m) ≤ H := by
      rw [mul_comm 2 m,pow_mul,← abs_pow,sq_abs,← pow_mul,mul_comm m 2]
      exact Finset.single_le_sum (f := fun i => (z i-q i)^(2*m)) (fun k _ => nn k) hj
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ 2*(m:ℝ))]
    calc
      _ ≤ (2*(m:ℝ))*|z j-q j|^(2*m-1)*(L*|z j-q j|) :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (top i (Finset.mem_univ _)) _) (by positivity))
          f (abs_nonneg _) (by positivity)
      _ = 2*L*m*|z j-q j|^(2*m) := by
        have eq : |z j-q j|^(2*m) = |z j-q j|^(2*m-1)*|z j-q j| := by
          rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ 2*m)]
        rw [eq]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left p (by positivity)
  refine (Finset.sum_le_sum term).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change _ ≤ 2*L*((Fintype.card S : ℝ)+1)*m*H
  linarith only [show 0 ≤ L*m*H by positivity]

end SpatialRDAttractor.Entry

