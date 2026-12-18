module

public import SpatialRelaxation.EulerLoss

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S]

noncomputable def floorSum (z p : S → ℝ) :=
  ∑ j, (p j)^2 / (z j+1)

theorem floorSum_nonneg {z : S → ℝ} (nn : ∀ j, 0 ≤ z j) (p : S → ℝ) :
    0 ≤ floorSum z p :=
  Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (add_nonneg (nn j) one_pos.le)

theorem floorSum_bound {z : S → ℝ} (nn : ∀ j, 0 ≤ z j) (p : S → ℝ) :
    ‖p‖^2 ≤ (‖z‖+1)*floorSum z p := by
  have pos := floorSum_nonneg nn p
  apply (le_sqrt (norm_nonneg _) (by positivity)).mp
  refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => ?_
  apply (le_sqrt (norm_nonneg _) (by positivity)).mpr
  rw [Real.norm_eq_abs,sq_abs]
  have e : (p i)^2 / (z i+1) ≤ floorSum z p :=
    Finset.single_le_sum (f := fun j => (p j)^2 / (z j+1))
      (fun j _ => div_nonneg (sq_nonneg _) (add_nonneg (nn j) one_pos.le)) (Finset.mem_univ i)
  have b : z i ≤ ‖z‖ := (le_abs_self _).trans (norm_le_pi_norm z i)
  rw [mul_comm]
  exact ((div_le_iff₀ (add_pos_of_nonneg_of_pos (nn i) one_pos)).mp e).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left b _) pos)

theorem euler_flux {F : (S → ℝ) → ℝ} (sm : ContDiff ℝ 1 F)
    (kg : HasCompactSupport F) {M : ℝ} (mp : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z p : S → ℝ) (i : S) (a b : ℝ),
      (∀ j, 0 ≤ z j) → |b| ≤ M →
      |p i * (a * F z + b * fderiv ℝ F z p)| ≤ C * (a^2 + floorSum z p) := by
  obtain ⟨R,hr⟩ := kg.isBounded.subset_closedBall 0
  obtain ⟨A,ha⟩ := kg.exists_bound_of_continuous sm.continuous
  obtain ⟨B,hb⟩ := (kg.fderiv ℝ).exists_bound_of_continuous (sm.continuous_fderiv one_ne_zero)
  let D := |A| + M*|B| + 1
  have dp : 0 < D := by unfold D; positivity
  refine ⟨D*(|R|+1),by positivity,?_⟩
  intro z p i a b nn mb
  have pos := floorSum_nonneg nn p
  by_cases hz : z ∈ tsupport F
  · have zr : ‖z‖ ≤ |R| :=
      (mem_closedBall_zero_iff.mp (hr hz)).trans (le_abs_self _)
    have p2 := (floorSum_bound nn p).trans
      (mul_le_mul_of_nonneg_right (add_le_add_left zr 1) pos)
    have aa : |F z| ≤ |A| := (ha z).trans (le_abs_self _)
    have bb : |fderiv ℝ F z p| ≤ |B| *‖p‖ :=
      ((fderiv ℝ F z).le_opNorm p).trans
        (mul_le_mul_of_nonneg_right ((hb z).trans (le_abs_self _)) (norm_nonneg _))
    have qa : ‖p‖ * |a| ≤ a^2 + ‖p‖^2 := by
      nlinarith [sq_nonneg (‖p‖-|a|),sq_abs a,sq_nonneg ‖p‖,sq_nonneg a]
    have scale : a^2 + ‖p‖^2 ≤ (|R|+1)*(a^2 + floorSum z p) := by
      nlinarith [mul_nonneg (abs_nonneg R) (sq_nonneg a)]
    rw [abs_mul]
    calc
      _ ≤ ‖p‖ * (|a| *|A| + M*(|B| *‖p‖)) := by
        refine mul_le_mul (norm_le_pi_norm p i) ((abs_add_le _ _).trans ?_)
          (abs_nonneg _) (norm_nonneg _)
        rw [abs_mul,abs_mul]
        gcongr
      _ = |A| *(‖p‖*|a|) + M*|B| *‖p‖^2 := by ring
      _ ≤ |A| *(a^2+‖p‖^2) + M*|B| *(a^2+‖p‖^2) := by
        exact add_le_add (mul_le_mul_of_nonneg_left qa (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity))
      _ ≤ D*(a^2+‖p‖^2) := by unfold D; nlinarith [sq_nonneg a,sq_nonneg ‖p‖]
      _ ≤ _ := by rw [mul_assoc D]; exact mul_le_mul_of_nonneg_left scale dp.le
  · have eq := notMem_tsupport_iff_eventuallyEq.mp hz
    have zero : F z = 0 := eq.self_of_nhds
    have der : fderiv ℝ F z = 0 := by rw [eq.fderiv_eq]; simp
    rw [zero,der]
    simp only [zero_apply,mul_zero,add_zero,abs_zero]
    positivity

end SpatialRDAttractor.Entry
