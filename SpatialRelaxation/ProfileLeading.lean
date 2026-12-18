module

public import SpatialRelaxation.SlowFamily

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]

/-- The slow solution in real mode coordinates, extended by zero off the band. -/
noncomputable def slowValue (N : Network S E) (q d : S → ℝ) (b : NeumannBasis U)
    (s : Finset b.ι) (w : ∀ j : s, N.modeSpace q (b.μ j)) (t : ℝ) (j : b.ι) (i : S) : ℝ := by
  classical
  exact if hj : j ∈ s then
    ((jordanOperator (N.modeEnd q d (b.μ j)) t (w ⟨j,hj⟩)).val i).re else 0

theorem profile_leading (N : Network S E) (q d : S → ℝ) (b : NeumannBasis U)
    (s : Finset b.ι) (M : b.ι → ℝ) (mp : ∀ j, 0 < M j) (lo hi B ρ α : ℝ)
    {L : ℝ} (lp : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : SpatialFlow S n) (y : b.ι → ModePath S)
      (w : ∀ j : s, N.modeSpace q (b.μ j)) (ε : ℝ), 0 < ε → ε ≤ 1 →
      f.Admitted U N q lo hi B →
      (∀ j, CoefficientControl N b j q (M j) f.initial (y j).start) →
      (∀ j, ∀ t, 0 ≤ t → j = b.zero → N.meanMode q ((y j).value t)) →
      LeadingModes N q d b s ρ α L ε y w →
      ∀ j ∈ s, ∀ t, 0 < t → ∀ i,
        |(y j).value t i - slowValue N q d b s w t j i| ≤ C*exp (-α*t) := by
  classical
  let K := ∑ j ∈ s, M j * √B
  have pos (j) (_ : j ∈ s) := mul_nonneg (mp j).le (sqrt_nonneg B)
  have kn : 0 ≤ K := Finset.sum_nonneg pos
  refine ⟨L*(K+1),by positivity,?_⟩
  intro f y w ε ep eu ad init mean slow j hj t tp i
  have start : ‖(y j).start‖ ≤ K := by
    refine (pi_norm_le_iff_of_nonneg kn).mpr fun a => ?_
    rw [Real.norm_eq_abs]
    exact ((init j a).1.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ad.initial_bound)
      (mp j).le)).trans (Finset.single_le_sum pos hj)
  have mem (h : b.μ j = 0) :=
    mean j t tp.le (Classical.byContradiction fun hn => (b.others j hn).1 h)
  let r := modeLift N q (b.μ j) ((y j).value t) -
    jordanOperator (N.modeEnd q d (b.μ j)) t (w ⟨j,hj⟩)
  have est : |(r.val i).re| ≤ ‖r‖ :=
    (Complex.abs_re_le_norm _).trans (norm_le_pi_norm r.val i)
  have eq : (r.val i).re = (y j).value t i - slowValue N q d b s w t j i := by
    change ((modeLift N q (b.μ j) ((y j).value t)).val i -
      (jordanOperator (N.modeEnd q d (b.μ j)) t (w ⟨j,hj⟩)).val i).re = _
    rw [Complex.sub_re,modeLift_apply N q _ mem,Complex.ofReal_re,slowValue,dite_eq_left hj]
  rw [← eq]
  refine (est.trans ((slow ⟨j,hj⟩).2.2.2 t tp)).trans ?_
  rw [mul_right_comm L]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add start (pow_le_one₀ ep.le eu)) lp.le) (exp_pos _).le

end SpatialRDAttractor.Entry

