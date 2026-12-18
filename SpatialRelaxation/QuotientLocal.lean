module

public import SpatialRelaxation.QuotientEntropy
public import SpatialRelaxation.QuotientChange
public import SpatialRelaxation.QuotientEdge

@[expose] public section
open Real Filter Topology Metric
namespace SpatialRDAttractor.Entry
variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {q : S → ℝ}

/-- Uniform local estimates along an eigenmode, allowing a quadratic
constant correction in the square root. -/
theorem quotient_local (hq : N.Balanced q) {x : S → ℝ} (unit : ∑ i, x i^2 = 1)
    {C L : ℝ} (cp : 0 < C) (lp : 0 < L) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ (a t : ℝ) (r : S → ℝ),
      0 < a → a ≤ δ → |t| ≤ L → ‖r‖ ≤ C*a^2 →
      let z := r + (a*t) • x
      let u := fun i => (√(q i)+z i)^2
      (∀ i, 0 < √(q i)+z i) ∧
      2*(a*t)^2-K*a^3 ≤ entropy q u ∧ entropy q u ≤ 9*(a*t)^2+K*a^3 ∧
      N.extendedDissipation q u ≤
        ENNReal.ofReal (2*(a*t)^2*(∑ i, x i*N.gramOp q x i)+K*a^3) := by
  obtain ⟨A,ap,ent⟩ := quotient_entropy hq.1
  obtain ⟨B,bp,loss⟩ := dissipation_cubic_upper hq
  obtain ⟨M,mp,mass⟩ := quotient_mass x cp lp
  obtain ⟨G,gp,gram⟩ := quotient_gram N q x cp lp
  obtain ⟨d,dp,reach⟩ := Metric.mem_nhds_iff.mp (ent.and loss)
  let R := C+L*‖x‖
  have rp : 0 < R := by unfold R; positivity
  let K := 9*M + 2*G + (A+B)*R^3
  refine ⟨K,min 1 (d/2/R),by unfold K; positivity,by positivity,?_⟩
  intro a t r pa ha ht hr z u
  obtain ⟨au,ad⟩ := le_min_iff.mp ha
  have sz : ‖z‖ ≤ a*R := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos pa]
    have p : a^2 ≤ a := by rw [sq]; exact mul_le_of_le_one_right pa.le au
    unfold R
    rw [mul_add,← mul_assoc a L,mul_comm a C]
    exact add_le_add (hr.trans (mul_le_mul_of_nonneg_left p cp.le))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht pa.le) (norm_nonneg _))
  have near : z ∈ ball (0 : S → ℝ) d := by
    rw [mem_ball,dist_zero_right]
    exact lt_of_le_of_lt (sz.trans ((le_div_iff₀ rp).mp ad)) (by linarith)
  obtain ⟨⟨pos,e,h⟩,b⟩ := reach near
  have m := mass a t r pa au ht hr
  rw [unit,mul_one] at m
  have g := gram a t r pa au ht hr
  have cube := pow_le_pow_left₀ (norm_nonneg _) sz 3
  rw [mul_pow] at cube
  have ka : 2*M+A*R^3 ≤ K := by
    unfold K
    linarith only [mp,gp,show 0 ≤ B*R^3 by positivity]
  have kb : 2*G+B*R^3 ≤ K := by
    unfold K
    linarith only [mp,show 0 ≤ A*R^3 by positivity]
  have km : 9*M ≤ K := by
    unfold K
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  refine ⟨pos,?_,?_,b.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · linarith only [e,(abs_le.mp m).1,mul_le_mul_of_nonneg_left cube ap.le,
      mul_le_mul_of_nonneg_right ka (pow_nonneg pa.le 3)]
  · linarith only [h,(abs_le.mp m).2,mul_le_mul_of_nonneg_right km (pow_nonneg pa.le 3)]
  linarith only [(abs_le.mp g).2,mul_le_mul_of_nonneg_left cube bp.le,
    mul_le_mul_of_nonneg_right kb (pow_nonneg pa.le 3)]

end SpatialRDAttractor.Entry

