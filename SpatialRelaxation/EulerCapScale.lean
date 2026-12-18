module

public import SpatialRelaxation.EntropyPhi

@[expose] public section
open Real Set Filter Topology SpatialRDAttractor.EntropyCutoff
open scoped ContDiff
namespace SpatialRDAttractor.Entry

noncomputable def logCap (R s : ℝ) := chi (log s / R)

private theorem chi_second_bound : ∃ C : ℝ, 0 < C ∧ ∀ x, |deriv (deriv chi) x| ≤ C := by
  have hc := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp chi_smooth).2).2.continuous
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨|C|+1,by positivity,fun x => ?_⟩
  by_cases hx : x ∈ Icc (1:ℝ) 2
  · exact (hC x hx).trans ((le_abs_self C).trans (lt_add_one _).le)
  have e : ∃ c : ℝ, chi =ᶠ[𝓝 x] fun _ => c := by
    by_cases h : x < 1
    · exact ⟨1,(show ∀ᶠ y in 𝓝 x, y < 1 from Iio_mem_nhds h).mono fun _ hy => chi_one (le_of_lt hy)⟩
    have h2 : 2 < x := lt_of_not_ge fun h2 => hx ⟨le_of_not_gt h,h2⟩
    exact ⟨0,(show ∀ᶠ y in 𝓝 x, 2 < y from Ioi_mem_nhds h2).mono fun _ hy => chi_zero (le_of_lt hy)⟩
  obtain ⟨c,eq⟩ := e
  rw [eq.deriv.deriv_eq]
  simp
  positivity

variable {R s : ℝ}

theorem logCap_smooth (R : ℝ) (sp : 0 < s) : ContDiffAt ℝ ∞ (logCap R) s :=
  chi_smooth.contDiffAt.comp s ((Real.contDiffAt_log.mpr sp.ne').div_const R)

private theorem logCap_d (R : ℝ) (sp : 0 < s) :
    deriv (logCap R) s = deriv chi (log s/R) / (s*R) := by
  have h := ((contDiff_infty_iff_deriv.mp chi_smooth).1 _).hasDerivAt.comp s
    ((Real.hasDerivAt_log sp.ne').div_const R)
  unfold logCap
  change deriv (chi ∘ fun x => log x / R) s = _
  rw [h.deriv]
  simp only [div_eq_mul_inv,mul_inv]

private theorem logCap_dd (rp : 0 < R) (sp : 0 < s) :
    deriv (deriv (logCap R)) s =
      (deriv (deriv chi) (log s/R) / R - deriv chi (log s/R)) / (s^2*R) := by
  have h := ((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp chi_smooth).2).1
    (log s/R)).hasDerivAt.comp s ((Real.hasDerivAt_log sp.ne').div_const R)
  have e : deriv (logCap R) =ᶠ[𝓝 s] fun x => deriv chi (log x/R) / (x*R) := by
    filter_upwards [Ioi_mem_nhds sp] with x hx
    exact logCap_d R hx
  rw [e.deriv_eq]
  have a := h.div ((hasDerivAt_id' s).mul_const R) (mul_pos sp rp).ne'
  refine a.deriv.trans ?_
  simp only [Function.comp_apply]
  field_simp

theorem logCap_bounds : ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ s : ℝ, 0 < s →
    |deriv (logCap R) s| ≤ C/(s*R) ∧ |deriv (deriv (logCap R)) s| ≤ C/(s^2*R) := by
  obtain ⟨A,ap,a⟩ := chi_deriv_bound
  obtain ⟨B,bp,b⟩ := chi_second_bound
  refine ⟨B+A,by positivity,?_⟩
  intro R hr s sp
  have rp := zero_lt_one.trans_le hr
  rw [logCap_dd rp sp,logCap_d R sp,abs_div,abs_div,
    abs_of_pos (mul_pos sp rp),abs_of_pos (mul_pos (sq_pos_of_pos sp) rp)]
  refine ⟨div_le_div_of_nonneg_right ((a _).trans (le_add_of_nonneg_left bp.le)) (by positivity),
    div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ (a _))) (by positivity)⟩
  rw [abs_div,abs_of_pos rp]
  exact (div_le_self (abs_nonneg _) hr).trans (b _)

end SpatialRDAttractor.Entry
