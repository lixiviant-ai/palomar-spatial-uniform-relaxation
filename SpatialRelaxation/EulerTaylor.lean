module

public import SpatialRelaxation.NeumannTaylor
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section
open Real Set Metric
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {φ : (S → ℝ) → ℝ}

private theorem compact_lip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (S → ℝ) → E} (sm : ContDiff ℝ 1 f) (kg : HasCompactSupport f) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖f x - f y‖ ≤ C*‖x-y‖ := by
  obtain ⟨M,hM⟩ := (kg.fderiv ℝ).exists_bound_of_continuous
    (sm.continuous_fderiv one_ne_zero)
  refine ⟨|M|+1,by positivity,?_⟩
  intro x y
  have hb (t : S → ℝ) (_ : t ∈ Set.univ) : ‖fderiv ℝ f t‖ ≤ |M|+1 :=
    (hM t).trans ((le_abs_self _).trans (lt_add_one _).le)
  exact (convex_univ : Convex ℝ (Set.univ : Set (S → ℝ))).norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => sm.differentiable one_ne_zero t) hb (mem_univ y) (mem_univ x)

/-- A uniform version of the double mean value estimate for compactly
supported tests, with the base point allowed to move. -/
private theorem uniform_quadratic (sm : ContDiff ℝ 2 φ) (kg : HasCompactSupport φ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x y, |φ x - φ y - fderiv ℝ φ y (x-y)| ≤ A*‖x-y‖^2 := by
  have s : ContDiff ℝ 1 (fderiv ℝ φ) := sm.fderiv_right (by norm_num)
  obtain ⟨C,cp,hC⟩ := compact_lip s (kg.fderiv ℝ)
  refine ⟨C, cp, ?_⟩
  intro x y
  have bound (z) (hz : z ∈ closedBall y ‖x-y‖) :
      ‖fderiv ℝ φ z - fderiv ℝ φ y‖ ≤ C*‖x-y‖ := by
    rw [mem_closedBall,dist_eq_norm] at hz
    exact (hC z y).trans (mul_le_mul_of_nonneg_left hz cp.le)
  rw [← Real.norm_eq_abs,sq,← mul_assoc]
  exact (convex_closedBall y ‖x-y‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun t _ => sm.differentiable (by norm_num) t) bound
    (mem_closedBall_self (norm_nonneg _)) (by rw [mem_closedBall,dist_eq_norm])

set_option maxHeartbeats 700000 in
/-- The square map contributes one extra quadratic term to the Taylor
remainder in root coordinates. Its coefficient is the first derivative
of the original test, which is uniformly bounded as well. -/
theorem euler_taylor (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : S → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      |φ x - φ y - fderiv ℝ φ y (x-y)| ≤ C * ∑ i, (√(x i)-√(y i))^2 := by
  let F := fun z : S → ℝ => fun i => z i ^ 2
  have sf : ContDiff ℝ 2 F := contDiff_pi.mpr fun i =>
    (contDiff_apply ℝ (fun _ : S => ℝ) i).pow 2
  have k : HasCompactSupport (φ ∘ F) := by
    obtain ⟨R,hR⟩ := kg.isBounded.subset_closedBall 0
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (√R))
    intro z hz
    have hh : ‖F z‖ ≤ R :=
      mem_closedBall_zero_iff.mp (hR (subset_tsupport φ (show F z ∈ Function.support φ from hz)))
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
    intro i
    apply le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
      ((norm_le_pi_norm (F z) i).trans hh))
  obtain ⟨A,ap,a⟩ := uniform_quadratic ((sm.of_le (by simp)).comp sf) k
  obtain ⟨B,b⟩ := (kg.fderiv ℝ).exists_bound_of_continuous (sm.continuous_fderiv (by simp))
  refine ⟨A+|B|,by positivity,?_⟩
  intro x y nx ny
  let u := fun i => √(x i)
  let v := fun i => √(y i)
  let h := u-v
  have ex : F u = x := funext fun i => sq_sqrt (nx i)
  have ey : F v = y := funext fun i => sq_sqrt (ny i)
  have deriv : fderiv ℝ (φ ∘ F) v h = fderiv ℝ φ y (x-y-F h) := by
    have line : HasDerivAt (fun t : ℝ => v + t • h) h 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const h).const_add v)
    have ds : HasDerivAt (fun t : ℝ => F (v + t • h)) (x-y-F h) 0 := by
      apply hasDerivAt_pi.mpr
      intro i
      have e : (x-y-F h) i = 2*v i*h i := by
        change x i-y i-(u i-v i)^2 = 2*v i*(u i-v i)
        have eu : u i ^ 2 = x i := congrFun ex i
        have ev : v i ^ 2 = y i := congrFun ey i
        rw [← eu, ← ev]
        ring
      rw [e]
      simpa [F] using ((hasDerivAt_pi.mp line i).fun_pow 2)
    have d := (((sm.of_le (by simp)).comp sf).differentiable (by norm_num) v).hasFDerivAt.comp_hasDerivAt_of_eq 0
      line (by simp)
    exact d.unique ((sm.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq 0 ds (by simp [ey]))
  have t : |φ x - φ y - fderiv ℝ φ y (x-y-F h)| ≤ A*‖h‖^2 := by
    rw [← deriv]
    simpa only [Function.comp_apply,ex,ey] using a u v
  let D := ∑ i, h i ^ 2
  have dp : 0 ≤ D := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hi (i : S) : h i ^ 2 ≤ D :=
    Finset.single_le_sum (f := fun i => h i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  have hh : ‖h‖^2 ≤ D := by
    have r : ‖h‖ ≤ √D := by
      refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => ?_
      apply le_sqrt_of_sq_le
      rw [Real.norm_eq_abs,sq_abs]
      exact hi i
    exact (pow_le_pow_left₀ (norm_nonneg _) r 2).trans_eq (sq_sqrt dp)
  have fh : ‖F h‖ ≤ D := by
    refine (pi_norm_le_iff_of_nonneg dp).mpr fun i => ?_
    simp only [F,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (h i))]
    exact hi i
  have e := ((fderiv ℝ φ y).le_opNorm (F h)).trans
    (mul_le_mul ((b y).trans (le_abs_self B)) fh (norm_nonneg _) (abs_nonneg _))
  rw [Real.norm_eq_abs] at e
  rw [map_sub] at t
  change _ ≤ (A+|B|)*D
  rw [add_mul]
  rw [show φ x - φ y - fderiv ℝ φ y (x-y) =
    φ x - φ y - (fderiv ℝ φ y (x-y)-fderiv ℝ φ y (F h)) - fderiv ℝ φ y (F h) by ring]
  exact (abs_sub _ _).trans (add_le_add (t.trans (mul_le_mul_of_nonneg_left hh ap.le)) e)

end SpatialRDAttractor.Entry
