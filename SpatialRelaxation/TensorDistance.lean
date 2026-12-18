module

public import SpatialRelaxation.TensorFisherLoss
public import SpatialRelaxation.RootVarianceCore

@[expose] public section

open MeasureTheory Set Real Filter
open SpatialBarrier (fisherSum)
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {U : Set (Fin n → ℝ)} {N : Network S E} {q : S → ℝ}
    {lo hi B : ℝ}

/-- The root of the mean may replace the mean of the root at cost two.
This estimate includes the case of zero mass. -/
private theorem shiftRoot {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {u : X → ℝ} (nn : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hv : MemLp (fun x => √(u x)) 2 μ) :
    Integrable (fun x => (√(u x) - √(∫ y, u y ∂μ))^2) μ ∧
    (∫ x, (√(u x) - √(∫ y, u y ∂μ))^2 ∂μ) ≤
      2 * ∫ x, (√(u x) - ∫ y, √(u y) ∂μ)^2 ∂μ := by
  let m := ∫ y, u y ∂μ
  let c := ∫ y, √(u y) ∂μ
  have sq : (∫ x, (√(u x))^2 ∂μ) = m := integral_congr_ae (nn.mono fun _ h => sq_sqrt h)
  have shift := shiftVariance (hv.integrable (by norm_num)) hv.integrable_sq
  refine ⟨(shift √m).1,?_⟩
  have pos : 0 ≤ c := integral_nonneg fun x => sqrt_nonneg _
  have low : 0 ≤ (∫ x, (√(u x)-c)^2 ∂μ) := integral_nonneg fun _ => sq_nonneg _
  rw [(shift c).2,sq] at low
  have mc : c ≤ √m := by
    rw [← sqrt_sq pos]
    exact sqrt_le_sqrt (by change 0 ≤ m - 2*c*c + c^2 at low; linarith)
  rw [(shift √m).2,(shift c).2,sq]
  change m - 2*√m*c + (√m)^2 ≤ 2*(m - 2*c*c + c^2)
  nlinarith only [mul_le_mul_of_nonneg_left mc pos, sq_sqrt (show 0 ≤ m from integral_nonneg_of_ae nn)]

private theorem distanceSlice [IsProbabilityMeasure (domainMeasure U)]
    {P : ℝ} (pc : ∀ v w, SobolevGradient (domainMeasure U) v w →
      (∫ x, (v x - ∫ y, v y ∂domainMeasure U)^2 ∂domainMeasure U) ≤
        P * ∫ x, ∑ k, (w x k)^2 ∂domainMeasure U)
    {u : (Fin n → ℝ) → S → ℝ} {p : (Fin n → ℝ) → Fin n → S → ℝ}
    (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (hg : ∀ i, SobolevGradient (domainMeasure U) (fun x => √(u x i)) (fun x k => p x k i)) :
    let μ := domainMeasure U
    let F := fun x => ∑ i, (√(u x i) - √(∫ y, u y i ∂μ))^2
    Integrable F μ ∧ (∫ x, F x ∂μ) ≤ 2*P * ∫ x, fisherSum (p x) ∂μ := by
  intro μ F
  have d (i) := shiftRoot (u := fun x => u x i) (nn.mono fun _ h => h i) (hg i).1
  have ip (i) : Integrable (fun x => ∑ k, (p x k i)^2) μ :=
    integrable_finsetSum _ fun k _ => ((hg i).2.1 k).integrable_sq
  refine ⟨integrable_finsetSum _ fun i _ => (d i).1,?_⟩
  have e : (fun x => fisherSum (p x)) = (fun x => ∑ i, ∑ k, (p x k i)^2) :=
    funext fun _ => Finset.sum_comm
  unfold F
  rw [e,integral_finsetSum _ (fun i _ => (d i).1),integral_finsetSum _ (fun i _ => ip i),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_assoc]
  exact (d i).2.trans (mul_le_mul_of_nonneg_left (pc _ _ (hg i)) (by norm_num))

/-- Spacetime control of the distance from the spatial mean in square-root
coordinates. The same constant works for all trajectories and intervals. -/
theorem tensor_distance (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hl : 0 < lo) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B : ℝ} {f : SpatialFlow S n} {D : Set ℝ} {a b : ℝ},
      f.Admitted U N q lo hi B → f.EnergyTimes U N q B D → 0 ≤ a → a ≤ b →
      let m := (volume.restrict (Ioc a b)).prod (domainMeasure U)
      let F := fun y : ℝ × (Fin n → ℝ) =>
        ∑ i, (√(f.u y.1 y.2 i) - √(∫ x, f.u y.1 x i ∂domainMeasure U))^2
      Integrable F m ∧ (∫ y, F y ∂m) ≤ C * (f.loss U N q a b).toReal := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨P,hp,pc⟩ := rootPoincare op bd conn lip
  refine ⟨2*P*(1/(4*lo)),by positivity,?_⟩
  intro B f D a b h r ha ab m F
  let μ := domainMeasure U
  let τ := volume.restrict (Ioc a b)
  let G := fun y : ℝ × (Fin n → ℝ) => fisherSum (f.p y.1 y.2)
  obtain ⟨ig,bg⟩ := tensor_fisher_loss h r hl ha ab
  have sub : τ ≤ volume.restrict (Ioi 0) :=
    Measure.restrict_mono (fun _ ht => ha.trans_lt ht.1) le_rfl
  have slice : ∀ᵐ t ∂τ, Integrable (fun x => F (t,x)) μ ∧
      (∫ x, F (t,x) ∂μ) ≤ 2*P * ∫ x, G (t,x) ∂μ := by
    filter_upwards [ae_restrict_of_ae h.nn,ae_restrict_mem measurableSet_Ioc,
      ae_mono sub h.grad] with t nn ht hg
    exact distanceSlice pc (nn (ha.trans ht.1.le)) hg
  have fm : Measurable F := by
    refine Finset.measurable_fun_sum _ fun i _ => ?_
    have mi := (measurable_pi_apply i).comp h.data.mu
    have mm := (mi.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    exact (mi.sqrt.sub (mm.comp measurable_fst).sqrt).pow_const 2
  have fn (y) : 0 ≤ F y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have major : Integrable (fun t => 2*P * ∫ x, G (t,x) ∂μ) τ :=
    ig.integral_prod_left.const_mul _
  have fi : Integrable F m := by
    refine (integrable_prod_iff (f := F) fm.aestronglyMeasurable).mpr
      ⟨slice.mono fun _ e => e.1,?_⟩
    refine major.mono' fm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [slice] with t ht
    simp only [Real.norm_of_nonneg (fn _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun x => fn (t,x))]
    exact ht.2
  refine ⟨fi,?_⟩
  rw [integral_prod _ fi]
  refine (integral_mono_ae fi.integral_prod_left major (slice.mono fun _ e => e.2)).trans ?_
  rw [integral_const_mul,← integral_prod G ig,mul_assoc (2*P)]
  exact mul_le_mul_of_nonneg_left bg (by positivity)

end SpatialRDAttractor.Entry
