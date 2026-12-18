module

public import SpatialRelaxation.EulerFlux

@[expose] public section
open Set Metric
namespace SpatialRDAttractor.Entry

/-- The flux may pair two different spatial directions. The drift uses
the same estimate with the concentration in place of a gradient, which
costs one constant term on the compact support of the test. -/
theorem tensor_flux {S : Type*} [Fintype S] {F : (S → ℝ) → ℝ} (sm : ContDiff ℝ 1 F)
    (kg : HasCompactSupport F) {M : ℝ} (mp : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z p r : S → ℝ) (i : S) (a b : ℝ),
      (∀ j, 0 ≤ z j) → |b| ≤ M →
      |r i * (a * F z + b * fderiv ℝ F z p)| ≤ C * (a^2 + floorSum z p + floorSum z r) ∧
      |z i * (a * F z + b * fderiv ℝ F z p)| ≤ C * (1 + a^2 + floorSum z p) := by
  obtain ⟨R,hr⟩ := kg.isBounded.subset_closedBall 0
  obtain ⟨A,ha⟩ := kg.exists_bound_of_continuous sm.continuous
  obtain ⟨B,hb⟩ := (kg.fderiv ℝ).exists_bound_of_continuous (sm.continuous_fderiv one_ne_zero)
  let D := |A| + M * |B| + 1
  let L := |R| + 1 + R^2
  have dp : 0 < D := by unfold D; positivity
  have lp : 0 < L := by unfold L; positivity
  refine ⟨D*L,mul_pos dp lp,?_⟩
  intro z p r i a b nn mb
  have pp := floorSum_nonneg nn p
  have rp := floorSum_nonneg nn r
  by_cases hz : z ∈ tsupport F
  · have zr : ‖z‖ ≤ |R| := (mem_closedBall_zero_iff.mp (hr hz)).trans (le_abs_self _)
    have zl : ‖z‖+1 ≤ L := (add_le_add_left zr 1).trans (le_add_of_nonneg_right (sq_nonneg _))
    have cost (v : S → ℝ) : ‖v‖^2 ≤ L*floorSum z v :=
      (floorSum_bound nn v).trans (mul_le_mul_of_nonneg_right zl (floorSum_nonneg nn v))
    have aa : |F z| ≤ |A| := (ha z).trans (le_abs_self _)
    have bb : |fderiv ℝ F z p| ≤ |B| * ‖p‖ :=
      ((fderiv ℝ F z).le_opNorm p).trans
        (mul_le_mul_of_nonneg_right ((hb z).trans (le_abs_self _)) (norm_nonneg _))
    have test : |a * F z + b * fderiv ℝ F z p| ≤ |a| * |A| + M*(|B| * ‖p‖) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      gcongr
    have aux (x E : ℝ) (hx : x^2 ≤ L*E) :
        |x * (a * F z + b * fderiv ℝ F z p)| ≤ D*L*(a^2 + floorSum z p + E) := by
      let Y := a^2 + ‖p‖^2 + x^2
      have yn : 0 ≤ Y := by unfold Y; positivity
      have qa : |x| * |a| ≤ Y := by
        unfold Y
        linarith only [sq_nonneg (|x|-|a|),sq_abs x,sq_abs a,yn,sq_nonneg ‖p‖,
          sq_nonneg x,sq_nonneg a]
      have qp : |x| * ‖p‖ ≤ Y := by
        unfold Y
        linarith only [sq_nonneg (|x|-‖p‖),sq_abs x,sq_nonneg a,sq_nonneg x,sq_nonneg ‖p‖]
      have yb : Y ≤ L*(a^2 + floorSum z p + E) := by
        have al : a^2 ≤ L*a^2 := le_mul_of_one_le_left (sq_nonneg _) (by
          exact (le_add_of_nonneg_left (norm_nonneg z)).trans zl)
        rw [mul_add,mul_add]
        exact add_le_add (add_le_add al (cost p)) hx
      rw [abs_mul,mul_assoc D]
      calc
        _ ≤ |x| * (|a| * |A| + M*(|B| * ‖p‖)) := mul_le_mul_of_nonneg_left test (abs_nonneg _)
        _ = |A| * (|x| * |a|) + M * |B| * (|x| * ‖p‖) := by ring
        _ ≤ |A| * Y + M * |B| * Y := add_le_add
          (mul_le_mul_of_nonneg_left qa (abs_nonneg _))
          (mul_le_mul_of_nonneg_left qp (by positivity))
        _ ≤ D*Y := by unfold D; linarith only [yn]
        _ ≤ _ := mul_le_mul_of_nonneg_left yb dp.le
    have sq (v : S → ℝ) : (v i)^2 ≤ ‖v‖^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
    refine ⟨aux _ _ ((sq r).trans (cost r)),?_⟩
    rw [add_assoc,add_comm 1]
    apply aux
    rw [mul_one]
    refine ((sq z).trans (pow_le_pow_left₀ (norm_nonneg _) zr 2)).trans ?_
    rw [sq_abs]
    exact le_add_of_nonneg_left (by positivity)
  have zero := image_eq_zero_of_notMem_tsupport hz
  have der := fderiv_of_notMem_tsupport ℝ hz
  rw [zero,der]
  simp only [zero_apply,mul_zero,add_zero,abs_zero]
  constructor <;> positivity

end SpatialRDAttractor.Entry
