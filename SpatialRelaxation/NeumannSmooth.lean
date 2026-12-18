module

public import SpatialRelaxation.NeumannApprox
public import SpatialRelaxation.StrongSmooth

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

/-- Smooth the bounded C¹ approximations at a scale chosen for each
approximant. The cutoff and mollification preserve a common global bound,
and the errors on the domain go to zero uniformly in each derivative. -/
theorem SobolevGradient.bounded_smooth_approx {n : ℕ} {U : Set (Fin n → ℝ)}
    {v : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (h : SobolevGradient (domainMeasure U) v a)
    {K : ℝ} (hk : ∀ᵐ x ∂domainMeasure U, |v x| ≤ K) :
    ∃ (L : ℝ) (f : ℕ → (Fin n → ℝ) → ℝ), 0 < L ∧ (∀ j, ContDiff ℝ ∞ (f j)) ∧
      (∀ j, HasCompactSupport (f j)) ∧
      (∀ j x, |f j x| ≤ L) ∧ (∀ᵐ x ∂domainMeasure U, Tendsto (fun j => f j x) atTop (𝓝 (v x))) ∧
      (∀ j i, MemLp (fun x => coordGradient (f j) x i) 2 (domainMeasure U)) ∧
      (∀ i, Tendsto (fun j => ∫ x, (coordGradient (f j) x i - a x i)^2 ∂domainMeasure U)
        atTop (𝓝 0)) := by
  let _ := domainProbability op bd ne
  obtain ⟨M,f,p,s,b,l,m,t⟩ := h.bounded_approx hk
  let ε := fun j : ℕ => 1 / ((j:ℝ)+1)
  have te : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose g sg kg bg near using fun j => strongSmooth bd (s j) (b j)
    (show 0 < ε j by unfold ε; positivity)
  have mg (j i) : MemLp (fun x => coordGradient (g j) x i) 2 (domainMeasure U) :=
    (((sg j).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((kg j).fderiv_apply ℝ (Pi.single i 1))
  refine ⟨3*M,g,by positivity,sg,kg,bg,?_,mg,?_⟩
  · filter_upwards [domainSupport op,l] with x hx lx
    have d : Tendsto (fun j => g j x - f j x) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
        (fun j => (Real.norm_eq_abs _).le.trans (near j x hx).1) te)
    simpa only [zero_add,sub_add_cancel] using d.add lx
  intro i
  have dev : Tendsto (fun j => ∫ x, (coordGradient (g j) x i - coordGradient (f j) x i)^2
      ∂domainMeasure U) atTop (𝓝 0) := by
    have z := te.pow 2
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at z
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) z
    have q : Integrable (fun _ => (ε j)^2) (domainMeasure U) := integrable_const _
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) q ?_).trans_eq ?_
    · filter_upwards [domainSupport op] with x hx
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((near j x hx).2 i) 2
    rw [integral_const,probReal_univ,one_smul]
  exact Truncation.sq_limit
    (a := fun j x => coordGradient (g j) x i - coordGradient (f j) x i)
    (b := fun j x => coordGradient (f j) x i - a x i)
    (fun j => (mg j i).sub (m j i)) (fun j => (m j i).sub (h.2.1 i))
    (fun j => (mg j i).sub (h.2.1 i)) dev (t i) (fun _ _ => abs_sub_le _ _ _)

end SpatialRDAttractor.Entry
