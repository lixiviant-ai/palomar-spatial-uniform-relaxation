module

public import SpatialRelaxation.PresenceTime
public import SpatialRelaxation.SobolevDefs

/-! The distributional derivative of the presence indicator vanishes on a regular slice. -/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {hi : ℝ} {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    {v : (Fin n → ℝ) → S → ℝ} {p : (Fin n → ℝ) → Fin n → S → ℝ}
    {ψ : (Fin n → ℝ) → ℝ}

omit [IsFiniteMeasure μ] in
/-- An integrable upper bound on the squared derivative suffices. In particular,
we do not need to pick measurable representatives for the derivatives here. -/
private theorem weighted_test {g d : (Fin n → ℝ) → ℝ}
    (hg : Integrable g μ) (hd : ∀ᵐ x ∂μ, (d x)^2 ≤ g x)
    (hp : Integrable (fun x => (ψ x)^2) μ) {a : ℝ} (ha : 0 < a) :
    ‖∫ x, ψ x * d x ∂μ‖ ≤ a * (∫ x, (ψ x)^2 ∂μ) + (∫ x, g x ∂μ) / a := by
  have hm : Integrable (fun x => a * (ψ x)^2 + g x / a) μ :=
    (hp.const_mul a).add (hg.div_const a)
  refine (norm_integral_le_of_norm_le hm ?_).trans_eq ?_
  · filter_upwards [hd] with x hx
    rw [Real.norm_eq_abs, abs_mul, ← sub_le_iff_le_add', le_div_iff₀ ha]
    have hs := sq_nonneg (a * |ψ x| - |d x|)
    rw [sub_sq, mul_pow, sq_abs, sq_abs] at hs
    nlinarith only [hs,
      hx, mul_nonneg ha.le (mul_nonneg (abs_nonneg (ψ x)) (abs_nonneg (d x)))]
  · rw [integral_add (hp.const_mul a) (hg.div_const a), integral_const_mul, integral_div]

/-- Testing the slice gradient and taking the vanishing-energy subsequence proves
that the indicator has zero distributional derivative. No Poincaré constant is needed. -/
theorem presenceIndicator (w : PresenceFamily N n hi i) (mv : Measurable v)
    (nn : ∀ᵐ x ∂μ, ∀ k, 0 ≤ v x k) (van : VanishingGradients μ w.f v p)
    (hs : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (k : Fin n)
    (parts : ∀ j, (∫ x, ψ x * fderiv ℝ (w.f j) (v x) (gradient (v x) (p x) k) ∂μ) =
      -(∫ x, coordGradient ψ x k * w.f j (v x) ∂μ)) :
    (∫ x, coordGradient ψ x k * (if 0 < v x i then (1:ℝ) else 0) ∂μ) = 0 := by
  obtain ⟨s,g,hmono,hg,hb,ht⟩ := van
  have dc : Continuous (fun x => coordGradient ψ x k) :=
    (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have di : Integrable (fun x => coordGradient ψ x k) μ :=
    dc.integrable_of_hasCompactSupport (hk.fderiv_apply ℝ (Pi.single k 1))
  have ip : Integrable (fun x => (ψ x)^2) μ := by
    simp only [sq]
    exact (hs.continuous.mul hs.continuous).integrable_of_hasCompactSupport hk.mul_right
  let T := ∫ x, coordGradient ψ x k * (if 0 < v x i then (1:ℝ) else 0) ∂μ
  have hl : Tendsto (fun j => ∫ x, coordGradient ψ x k * w.f (s j) (v x) ∂μ)
      atTop (𝓝 T) := by
    unfold T
    refine tendsto_integral_of_dominated_convergence (fun x => ‖coordGradient ψ x k‖)
      (fun j => (dc.measurable.mul ((w.sf (s j)).continuous.measurable.comp mv)).aestronglyMeasurable)
      di.norm ?_ ?_
    · intro j
      filter_upwards [nn] with x hx
      have h := (w.agree (s j) (v x) hx).2.2.1
      rw [norm_mul, Real.norm_eq_abs (w.f _ _), abs_of_nonneg h.1]
      exact mul_le_of_le_one_right (norm_nonneg _) h.2
    · filter_upwards [nn] with x hx
      exact ((w.limits (v x) hx).1.comp hmono.tendsto_atTop).const_mul _
  have hsmall (a : ℝ) (ha : 0 < a) : ‖T‖ ≤ a * (∫ x, (ψ x)^2 ∂μ) := by
    have hu := (tendsto_const_nhds (x := a * (∫ x, (ψ x)^2 ∂μ))).add (ht.div_const a)
    have h := le_of_tendsto_of_tendsto hl.norm hu (Eventually.of_forall fun j => by
      dsimp only
      rw [← norm_neg, ← parts (s j)]
      apply weighted_test (hg j) _ ip ha
      filter_upwards [hb j] with x hx
      exact (Finset.single_le_sum
        (f := fun l => (fderiv ℝ (w.f (s j)) (v x) (gradient (v x) (p x) l))^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans hx)
    simpa using h
  have hh : Tendsto (fun a : ℝ => a * (∫ x, (ψ x)^2 ∂μ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const (∫ x, (ψ x)^2 ∂μ)
  exact norm_le_zero_iff.mp (ge_of_tendsto hh
    (Filter.Eventually.mono (show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin)
      fun a ha => hsmall a ha))

end SpatialRDAttractor.Entry

