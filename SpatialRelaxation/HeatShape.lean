module

public import SpatialRelaxation.HeatActivation
public import SpatialRelaxation.HeatSeriesMono

@[expose] public section

open Real Filter Topology Set

namespace SpatialRDAttractor.Cycle

noncomputable def activationTime (g ε s : ℝ) := g⁻¹ * log (1/ε) + s

/-- The logistic upper comparison evaluated at the upper heat envelope. -/
noncomputable def activationUpper (l g ε t : ℝ) :=
  let x := ε * (1+2*heatSum l t)
  x * exp (g*t) / (1+x*(exp (g*t)-1))

variable {l g ε : ℝ}

theorem activationTime_top (hg : 0 < g) (s : ℝ) :
    Tendsto (fun ε => activationTime g ε s) (𝓝[>] 0) atTop := by
  have a := tendsto_neg_atTop_iff.mpr tendsto_log_nhdsGT_zero
  simpa only [activationTime,one_div,log_inv] using
    tendsto_atTop_add_const_right _ s (a.const_mul_atTop (inv_pos.mpr hg))

private theorem activation_exp (hg : 0 < g) (hp : 0 < ε) (s : ℝ) :
    exp (g*activationTime g ε s) = ε⁻¹ * exp (g*s) := by
  rw [activationTime,mul_add,← mul_assoc,mul_inv_cancel₀ hg.ne',one_mul,exp_add,
    exp_log (by positivity),one_div]

theorem activationLower_limit (hl : 0 < l) (hg : 0 < g) (s : ℝ) :
    Tendsto (fun ε => activationLower l g ε (activationTime g ε s)) (𝓝[>] 0)
      (𝓝 ((1+exp (-g*s))⁻¹)) := by
  have z : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have conv := (convSum_limit hl hg).comp (activationTime_top hg s)
  have heat := (heatSum_limit hl).comp (activationTime_top hg s)
  have num := ((heat.const_mul 2).const_sub 1).max (tendsto_const_nhds (x := (0:ℝ)))
  have den := (((z.const_sub 1).mul_const (exp (-g*s))).const_add 1).add
    (conv.const_mul (2*g))
  simp only [mul_zero,sub_zero,max_eq_left zero_le_one,one_mul,add_zero] at num den
  have lim := num.div den (by positivity)
  rw [one_div] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hp
  have pos : 0 < ε := hp
  have e : (ε⁻¹-1)*exp (-g*activationTime g ε s) = (1-ε)*exp (-g*s) := by
    rw [neg_mul,exp_neg,activation_exp hg pos,neg_mul,exp_neg]
    field_simp
  unfold activationLower activationDenom
  rw [e]
  rfl

theorem activationUpper_limit (hl : 0 < l) (hg : 0 < g) (s : ℝ) :
    Tendsto (fun ε => activationUpper l g ε (activationTime g ε s)) (𝓝[>] 0)
      (𝓝 ((1+exp (-g*s))⁻¹)) := by
  have z : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have heat := (heatSum_limit hl).comp (activationTime_top hg s)
  have a := (heat.const_mul 2).const_add 1
  have num := a.mul_const (exp (g*s))
  have den := (a.mul (z.const_sub (exp (g*s)))).const_add 1
  norm_num at num den
  have lim := num.div den (by positivity)
  rw [show exp (g*s) / (1+exp (g*s)) = (1+exp (-g*s))⁻¹ by
    rw [neg_mul,exp_neg]; field_simp; ring] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hp
  have pos : 0 < ε := hp
  unfold activationUpper
  dsimp only [Pi.div_apply]
  rw [activation_exp hg pos]
  congr 1
  · field_simp
  congr 1
  field_simp

/-- The threshold in the seed size works simultaneously for every
spatial point of every profile satisfying the two comparison bounds. -/
theorem activation_shape (hl : 0 < l) (hg : 0 < g) (s η : ℝ) (ep : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < activationTime g ε s ∧
      ∀ y : ℝ, activationLower l g ε (activationTime g ε s) ≤ y →
      y ≤ activationUpper l g ε (activationTime g ε s) →
      |y - (1+exp (-g*s))⁻¹| < η := by
  filter_upwards [(activationTime_top hg s).eventually (eventually_gt_atTop 0),
    (Metric.tendsto_nhds.mp (activationLower_limit hl hg s)) η ep,
    (Metric.tendsto_nhds.mp (activationUpper_limit hl hg s)) η ep] with ε tp h₁ h₂
  rw [Real.dist_eq,abs_lt] at h₁ h₂
  refine ⟨tp,?_⟩
  intro y l₁ u₁
  rw [abs_lt]
  constructor <;> linarith only [h₁.1,h₂.2,l₁,u₁]

/-- Fixed geometry gives an arbitrarily short window around the
logarithmic time containing every half crossing of every admissible
monotone minimum. Continuity is used only to obtain a crossing. -/
theorem activation_half (hl : 0 < l) (hg : 0 < g) (η : ℝ) (ep : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ c : ℝ → ℝ, ContinuousOn c (Ioi 0) → MonotoneOn c (Ioi 0) →
      (∀ t > (0:ℝ), activationLower l g ε t ≤ c t ∧ c t ≤ activationUpper l g ε t) →
      (∃ t > (0:ℝ), c t = 1/2) ∧
      ∀ t > (0:ℝ), c t = 1/2 → |t-g⁻¹*log (1/ε)| < η := by
  have first : (1+exp (-g*(-η)))⁻¹ < 1/2 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    have h := one_lt_exp_iff.mpr (show 0 < -g*(-η) by rw [neg_mul_neg]; positivity)
    norm_num
    rw [neg_mul_neg] at h
    linarith
  have second : 1/2 < (1+exp (-g*η))⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]
    have h := exp_lt_one_iff.mpr (show -g*η < 0 by rw [neg_mul]; exact neg_neg_of_pos (by positivity))
    norm_num
    rw [neg_mul] at h
    linarith
  filter_upwards [(activationTime_top hg (-η)).eventually (eventually_gt_atTop 0),
    (activationUpper_limit hl hg (-η)).eventually (gt_mem_nhds first),
    (activationLower_limit hl hg η).eventually (lt_mem_nhds second)] with ε hp hu hd c cc mono b
  let a := activationTime g ε (-η)
  let d := activationTime g ε η
  have ad : a ≤ d := by unfold a d activationTime; linarith
  have dp : 0 < d := hp.trans_le ad
  have low : c a < 1/2 := (b a hp).2.trans_lt hu
  have high : 1/2 < c d := lt_of_lt_of_le hd (b d dp).1
  constructor
  · have sub : Icc a d ⊆ Ioi (0:ℝ) := fun _ h => hp.trans_le h.1
    obtain ⟨t,ht,e⟩ := intermediate_value_Icc ad (cc.mono sub) ⟨low.le,high.le⟩
    exact ⟨t,sub ht,e⟩
  intro t tp eq
  have at' : a < t := lt_of_not_ge fun h => low.not_ge (eq.ge.trans (mono tp hp h))
  have td : t < d := lt_of_not_ge fun h => high.not_ge ((mono dp tp h).trans eq.le)
  unfold a activationTime at at'
  unfold d activationTime at td
  rw [abs_lt]
  constructor <;> linarith only [at',td]

end SpatialRDAttractor.Cycle
