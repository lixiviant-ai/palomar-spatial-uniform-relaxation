module

public import SpatialRelaxation.NeumannCutCost
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open Real Set Filter Topology Metric

namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {q : S → ℝ} {f : (S → ℝ) → ℝ}

/-- Apply the mean value estimate twice on concentric balls. -/
theorem local_quadratic (q : S → ℝ) (sm : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 q, |f z - f q - fderiv ℝ f q (z-q)| ≤ C*‖z-q‖^2 := by
  have s : ContDiff ℝ 1 (fderiv ℝ f) := sm.fderiv_right (by norm_num)
  obtain ⟨M,hM⟩ := (isCompact_closedBall q 1).exists_bound_of_continuousOn
    (s.continuous_fderiv one_ne_zero).continuousOn
  let C := |M|+1
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  filter_upwards [closedBall_mem_nhds q zero_lt_one] with z hz
  have hz' : ‖z - q‖ ≤ 1 := by rwa [← dist_eq_norm,← mem_closedBall]
  have bound (x) (hx : x ∈ closedBall q ‖z-q‖) :
      ‖fderiv ℝ f x - fderiv ℝ f q‖ ≤ C*‖z-q‖ := by
    have lx : ‖x-q‖ ≤ ‖z-q‖ := by rwa [← dist_eq_norm,← mem_closedBall]
    have a := (convex_closedBall q 1).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => s.differentiable one_ne_zero y) hM (mem_closedBall_self zero_le_one)
      (closedBall_subset_closedBall hz' hx)
    exact a.trans (mul_le_mul ((le_abs_self M).trans (lt_add_one _).le)
      lx (norm_nonneg _) cp.le)
  rw [← Real.norm_eq_abs,sq,← mul_assoc]
  exact (convex_closedBall q ‖z-q‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun y _ => sm.differentiable (by norm_num) y) bound
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall,dist_eq_norm])

/-- Apply the local estimate to the square map. In these coordinates the
entropy directly controls the squared norm of the increment. -/
theorem entropy_taylor (hq : ∀ i, 0 < q i) (sm : ContDiff ℝ 2 f) (kf : HasCompactSupport f)
    (zero : f q = 0) (flat : fderiv ℝ f q = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, (∀ i, 0 ≤ z i) → |f z| ≤ C * entropy q z := by
  let F := fun y : S → ℝ => fun i => (y i)^2
  let R := fun y : S → ℝ => fun i => √(y i)
  have e (z) (nz : ∀ i, 0 ≤ z i) : F (R z) = z := funext fun i => sq_sqrt (nz i)
  have eq := e q (fun i => (hq i).le)
  have sf : ContDiff ℝ 2 F := contDiff_pi.mpr fun i =>
    (contDiff_apply ℝ (fun _ : S => ℝ) i).pow 2
  have dz : fderiv ℝ (f ∘ F) (R q) = 0 := by
    rw [fderiv_comp _ (sm.differentiable (by norm_num) _) (sf.differentiable (by norm_num) _),
      eq,flat]
    rfl
  obtain ⟨A,ap,t⟩ := local_quadratic (R q) (sm.comp sf)
  have cr : Continuous R := by unfold R; fun_prop
  have near : ∀ᶠ z in 𝓝 q, |f (F (R z))| ≤ A*‖R z-R q‖^2 := by
    filter_upwards [(cr.tendsto q).eventually t] with z hz
    simpa only [Function.comp_apply,eq,zero,dz,zero_apply,sub_zero] using hz
  obtain ⟨r,rp,sub⟩ := entropy_near hq (A := {z | |f (F (R z))| ≤ A*‖R z-R q‖^2}) near
  obtain ⟨B,hB⟩ := kf.exists_bound_of_continuous sm.continuous
  refine ⟨A+|B|/r^2,by positivity,?_⟩
  intro z nz
  have hp : 0 ≤ entropy q z := Finset.sum_nonneg fun i _ => rel_nonneg (nz i) (hq i)
  rw [add_mul]
  rcases lt_or_ge (entropy q z) (r^2) with small|large
  · have bound : ‖R z-R q‖ ≤ √(entropy q z) := by
      refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => ?_
      rw [Pi.sub_apply,Real.norm_eq_abs]
      apply le_sqrt_of_sq_le
      rw [sq_abs]
      exact entropy_root_coordinate hq nz i
    have b := pow_le_pow_left₀ (norm_nonneg _) bound 2
    rw [sq_sqrt hp] at b
    have hh : |f (F (R z))| ≤ A*‖R z-R q‖^2 := sub z nz small
    rw [e z nz] at hh
    exact (hh.trans (mul_le_mul_of_nonneg_left b ap.le)).trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le (by positivity)
  calc
    _ ≤ |B| := (Real.norm_eq_abs _).symm.le.trans ((hB z).trans (le_abs_self _))
    _ = |B|/r^2 * r^2 := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left large (by positivity)

end SpatialRDAttractor.Entry
