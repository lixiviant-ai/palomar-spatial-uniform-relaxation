module

public import SpatialRelaxation.StrongCountable

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {K : Set (Fin n → ℝ)} {μ : Measure (Fin n → ℝ)}
  [IsProbabilityMeasure μ]

private theorem square_error {a b r : ℝ} (h : |a - b| ≤ r) :
    a^2 ≤ 2*b^2 + 2*r^2 := by
  have sq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at sq
  nlinarith only [sq,sq_nonneg (a - 2*b)]

private theorem error_int {y g : (Fin n → ℝ) → ℝ} (hy : MemLp y 2 μ)
    (sm : ContDiff ℝ ∞ g) {M : ℝ} (bd : ∀ x, |g x| ≤ M) :
    Integrable (fun x => (y x - g x)^2) μ := by
  have mg : MemLp g 2 μ := MemLp.of_bound sm.continuous.aestronglyMeasurable M
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (bd x))
  have ms : MemLp (y - g) ((2:ℕ) : ENNReal) μ := by simpa using hy.sub mg
  simpa only [Pi.sub_apply,Real.norm_eq_abs,sq_abs] using
    (MemLp.integrable_norm_pow' (p := 2) ms)

private theorem grad_int (ck : IsCompact K) (hk : ∀ᵐ x ∂μ, x ∈ K)
    {g : (Fin n → ℝ) → ℝ} (sm : ContDiff ℝ ∞ g) :
    Integrable (fun x => ∑ k, (coordGradient g x k)^2) μ := by
  have c : Continuous (fun x => ∑ k, (coordGradient g x k)^2) :=
    continuous_finsetSum _ fun k _ =>
      (show Continuous (fun x => coordGradient g x k) from
        (sm.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  obtain ⟨C,hC⟩ := ck.exists_bound_of_continuousOn c.continuousOn
  exact (integrable_const C).mono' c.aestronglyMeasurable (hk.mono hC)

/-- Uniform approximation of a single late smooth test preserves both
the global amplitude bound and a fixed spatial gradient budget. -/
theorem strong_approx (ck : IsCompact K) (hk : ∀ᵐ x ∂μ, x ∈ K) (M : ℝ) :
    ∃ J : Set ((Fin n → ℝ) → ℝ), J.Countable ∧
      (∀ ψ ∈ J, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ x, |ψ x| ≤ M) ∧
      ∀ y : (Fin n → ℝ) → ℝ, MemLp y 2 μ →
      ∀ g : ℕ → (Fin n → ℝ) → ℝ, (∀ j, ContDiff ℝ ∞ (g j)) →
        (∀ j, HasCompactSupport (g j)) → (∀ j x, |g j x| ≤ M) →
        Tendsto (fun j => ∫ x, (y x - g j x)^2 ∂μ) atTop (𝓝 0) →
        ∀ P : ℝ, (∀ᶠ j in atTop, (∫ x, ∑ k, (coordGradient (g j) x k)^2 ∂μ) ≤ P) →
        ∀ ε > (0:ℝ), ∃ ψ ∈ J, (∫ x, (y x - ψ x)^2 ∂μ) ≤ ε ∧
          (∫ x, ∑ k, (coordGradient ψ x k)^2 ∂μ) ≤ 2*P+2*n := by
  obtain ⟨J,ct,mem,app⟩ := strong_countable ck M
  refine ⟨J,ct,mem,?_⟩
  intro y hy g sm kg bd lim P en ε ep
  obtain ⟨j,ej,pj⟩ := ((lim.eventually (gt_mem_nhds
    (show 0 < ε/4 by positivity))).and en).exists
  obtain ⟨θ,sub,close⟩ := app (g j) (sm j) (kg j) (bd j)
  let r (l : ℕ) := 1/((l:ℝ)+1)
  have lr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lr2 : Tendsto (fun l => (r l)^2) atTop (𝓝 0) := by simpa using lr.pow 2
  obtain ⟨l,hl⟩ := (lr2.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  obtain ⟨c,_,b⟩ := mem _ (sub l)
  refine ⟨θ l,sub l,?_,?_⟩
  · have h : (∫ x, (y x - θ l x)^2 ∂μ) ≤ ∫ x, 2*(y x - g j x)^2 + 2*(r l)^2 ∂μ := by
      refine integral_mono_ae (error_int hy c b)
        (((error_int hy (sm j) (bd j)).const_mul 2).add (integrable_const _)) ?_
      filter_upwards [hk] with x hx
      apply square_error
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
      exact (close l x hx).1
    rw [integral_add ((error_int hy (sm j) (bd j)).const_mul 2) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul] at h
    change (∫ x, (y x - g j x)^2 ∂μ) < ε/4 at ej
    change (r l)^2 < ε/4 at hl
    linarith only [h,ej,hl]
  · have h : (∫ x, ∑ k, (coordGradient (θ l) x k)^2 ∂μ) ≤
        ∫ x, 2*(∑ k, (coordGradient (g j) x k)^2) + 2*n ∂μ := by
      refine integral_mono_ae (grad_int ck hk c)
        (((grad_int ck hk (sm j)).const_mul 2).add (integrable_const _)) ?_
      filter_upwards [hk] with x hx
      have small : r l ≤ 1 := div_le_self zero_le_one (by simp)
      have kbound (k) := square_error ((close l x hx).2 k |>.trans small)
      have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ => kbound k
      simpa only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,one_pow,mul_one,mul_comm (n:ℝ)] using hs
    rw [integral_add ((grad_int ck hk (sm j)).const_mul 2) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul] at h
    exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left pj (by norm_num)) _)

end SpatialRDAttractor.Entry
