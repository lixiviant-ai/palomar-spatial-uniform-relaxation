module

public import SpatialRelaxation.EulerTail
public import SpatialRelaxation.NeumannProduct
public import SpatialRelaxation.NeumannTrunc

@[expose] public section
open MeasureTheory Filter Topology Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {b : (Fin n → ℝ) → Fin n → ℝ} {Z : ℝ}

private theorem clip_square_gradient {u : (Fin n → ℝ) → ℝ}
    {p : (Fin n → ℝ) → Fin n → ℝ} (h : SobolevGradient (domainMeasure U) u p)
    {K : ℝ} (hp : 0 ≤ K) :
    ∃ w : neumannForm U, ∀ k, w.val.snd k =ᵐ[domainMeasure U] fun x =>
      if -K < u x ∧ u x ≤ K then 2 * (u x * p x k) else 0 := by
  have hc : SobolevGradient (domainMeasure U) (fun _ => K) (fun _ _ => 0) := by
    refine ⟨memLp_const _,fun _ => memLp_const _,fun _ _ => K,fun _ => contDiff_const,
      fun _ => memLp_const _,?_,?_,?_⟩
    · intro j k
      simp [coordGradient]
    · simp
    simp [coordGradient]
  let f := fun x => max (u x- -K) 0 - max (u x-K) 0 - K
  let r := fun x k => (if -K < u x then p x k else 0) - (if K < u x then p x k else 0)
  have hf : SobolevGradient (domainMeasure U) f r := by
    simpa only [f,r,sub_zero] using ((h.trunc (-K)).difference (h.trunc K)).difference hc
  have bf : ∀ᵐ x ∂domainMeasure U, |f x| ≤ K := by
    filter_upwards with x
    unfold f
    rw [abs_le]
    rcases le_total (u x) (-K) with l|l
    · rw [max_eq_right (sub_nonpos.mpr l),max_eq_right (by linarith : u x-K ≤ 0)]
      constructor <;> linarith
    rw [max_eq_left (sub_nonneg.mpr l)]
    rcases le_total (u x) K with a|a
    · rw [max_eq_right (sub_nonpos.mpr a)]
      constructor <;> linarith
    rw [max_eq_left (sub_nonneg.mpr a)]
    constructor <;> linarith
  obtain ⟨w,_,gw⟩ := (hf.product hf bf bf).exists_form
  refine ⟨w,fun k => (gw k).trans (ae_of_all _ fun x => ?_)⟩
  by_cases l : -K < u x
  · by_cases a : u x ≤ K
    · simp only [r,l,not_lt.mpr a,ite_true,ite_false,sub_zero,true_and,a,
        f,max_eq_left (sub_nonneg.mpr l.le),max_eq_right (sub_nonpos.mpr a)]
      ring
    simp [r,l,a,lt_of_not_ge a]
  simp [r,l,show ¬K < u x by linarith]

theorem tensor_div_square (mb : Measurable b)
    (hb : ∀ᵐ x ∂domainMeasure U, ∀ k, |b x k| ≤ Z)
    (div : ∀ v : neumannForm U,
      (∑ k, ∫ x, b x k * v.val.snd k x ∂domainMeasure U) = 0)
    (v : neumannForm U) :
    (∑ k, ∫ x, b x k * formInclusion U v x * v.val.snd k x ∂domainMeasure U) = 0 := by
  let u := formInclusion U v
  let F := fun k x => b x k * u x * v.val.snd k x
  let D := fun (j : ℕ) => {x | -(j:ℝ) < u x ∧ u x ≤ j}
  have ms (j) : MeasurableSet (D j) :=
    (measurableSet_lt measurable_const (Lp.stronglyMeasurable u).measurable).inter
      (measurableSet_le (Lp.stronglyMeasurable u).measurable measurable_const)
  have fi (k) : Integrable (F k) (domainMeasure U) := by
    unfold F
    simp_rw [mul_assoc]
    exact ((Lp.memLp u).integrable_mul (Lp.memLp (v.val.snd k))).bdd_mul (c := Z)
      ((measurable_pi_apply k).comp mb).aestronglyMeasurable (hb.mono fun _ h => h k)
  have step (j : ℕ) : (∑ k, ∫ x, (D j).indicator (F k) x ∂domainMeasure U) = 0 := by
    obtain ⟨w,gw⟩ := clip_square_gradient (form_gradient v) (Nat.cast_nonneg j)
    have e (k) : (∫ x, b x k * w.val.snd k x ∂domainMeasure U) =
        2 * ∫ x, (D j).indicator (F k) x ∂domainMeasure U := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [gw k] with x hx
      rw [hx]
      by_cases h : x ∈ D j
      · rw [indicator_of_mem h]
        change -(j:ℝ) < formInclusion U v x ∧ formInclusion U v x ≤ j at h
        rw [ite_eq_left h]
        unfold F u
        ring
      rw [indicator_of_notMem h]
      change ¬(-(j:ℝ) < formInclusion U v x ∧ formInclusion U v x ≤ j) at h
      rw [ite_eq_right h,mul_zero,mul_zero]
    have val := div w
    simp_rw [e] at val
    rw [← Finset.mul_sum] at val
    exact (mul_eq_zero.mp val).resolve_left (by norm_num)
  have lim (k) (_ : k ∈ Finset.univ) :
      Tendsto (fun j => ∫ x, (D j).indicator (F k) x ∂domainMeasure U)
        atTop (𝓝 (∫ x, F k x ∂domainMeasure U)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖F k x‖)
      (fun j => ((fi k).indicator (ms j)).aestronglyMeasurable) (fi k).norm ?_ ?_
    · exact fun j => ae_of_all _ fun x => norm_indicator_le_norm_self _ _
    filter_upwards with x
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |u x|)] with j hj
    exact (indicator_of_mem (show x ∈ D j from
      ⟨(abs_lt.mp hj).1,(abs_lt.mp hj).2.le⟩) (F k)).symm
  exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ lim)
    (tendsto_const_nhds.congr fun j => (step j).symm)

end SpatialRDAttractor.Entry
