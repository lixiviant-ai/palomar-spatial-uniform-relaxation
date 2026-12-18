module

public import SpatialRelaxation.NeumannTruncLimit

@[expose] public section

open MeasureTheory Set Filter Topology

namespace SpatialRDAttractor.Entry

open Truncation

noncomputable section

private def cap (M x : ℝ) := x - primitive 1 M x + primitive 1 M (-x)
private def capSlope (M x : ℝ) := 1 - Truncation.slope 1 M x - Truncation.slope 1 M (-x)

private theorem cap_smooth (M : ℝ) : ContDiff ℝ 1 (cap M) :=
  (contDiff_id.sub (smooth 1 M)).add ((smooth 1 M).comp contDiff_id.neg)

private theorem cap_deriv (M x : ℝ) : HasDerivAt (cap M) (capSlope M x) x := by
  have h := ((hasDerivAt_id' x).sub (dp 1 M x)).add
    ((dp 1 M (-x)).comp x (hasDerivAt_id' x).neg)
  simp only [mul_neg,mul_one,← sub_eq_add_neg] at h
  exact h

private theorem cap_bound {M : ℝ} (p : 0 < M) (x : ℝ) : |cap M x| ≤ M+2 := by
  obtain ⟨a,b⟩ := abs_le.mp (Truncation.approx one_pos M x)
  obtain ⟨c,d⟩ := abs_le.mp (Truncation.approx one_pos M (-x))
  unfold cap
  rw [abs_le]
  rcases le_total 0 (x-M) with hx|hx
  · rw [max_eq_left hx] at a b
    rw [max_eq_right (by linarith : -x-M ≤ 0)] at c d
    constructor <;> linarith
  rw [max_eq_right hx] at a b
  rcases le_total 0 (-x-M) with hy|hy
  · rw [max_eq_left hy] at c d
    constructor <;> linarith
  rw [max_eq_right hy] at c d
  constructor <;> linarith

private theorem cap_identity {M x : ℝ} (h : |x| ≤ M) : cap M x = x ∧ capSlope M x = 1 := by
  have z (y : ℝ) (hy : y ≤ M) : Truncation.slope 1 M y = 0 := by
    simp [Truncation.slope,max_eq_right (sub_nonpos.mpr hy)]
  have a (y : ℝ) (hy : y ≤ M) : primitive 1 M y = 0 := by
    have e : EqOn (Truncation.slope 1 M) (fun _ => 0) (uIcc M y) := by
      rw [uIcc_comm,uIcc_of_le hy]
      exact fun _ ht => z _ ht.2
    unfold primitive
    rw [intervalIntegral.integral_congr e]
    simp
  obtain ⟨l,r⟩ := abs_le.mp h
  have n : -x ≤ M := by linarith
  simp [cap,capSlope,z x r,z (-x) n,a x r,a (-x) n]

private theorem cap_range {M : ℝ} (p : 0 < M) (x : ℝ) : capSlope M x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨a,b⟩ := slope_bounds 1 M x
  obtain ⟨c,d⟩ := slope_bounds 1 M (-x)
  unfold capSlope
  constructor
  · rcases le_total 0 x with h|h
    · have z : Truncation.slope 1 M (-x) = 0 := by simp [Truncation.slope,max_eq_right (by linarith : -x-M ≤ 0)]
      linarith
    have z : Truncation.slope 1 M x = 0 := by simp [Truncation.slope,max_eq_right (by linarith : x-M ≤ 0)]
    linarith
  linarith

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {v : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}

/-- A fixed C¹ saturation preserves the values and derivatives on the
essential range. Its derivative is a bounded multiplier on L². -/
theorem SobolevGradient.bounded_approx (h : SobolevGradient (domainMeasure U) v a)
    {K : ℝ} (hk : ∀ᵐ x ∂domainMeasure U, |v x| ≤ K) :
    ∃ (L : ℝ) (f : ℕ → (Fin n → ℝ) → ℝ), 0 < L ∧ (∀ j, ContDiff ℝ 1 (f j)) ∧
      (∀ j x, |f j x| ≤ L) ∧ (∀ᵐ x ∂domainMeasure U, Tendsto (fun j => f j x) atTop (𝓝 (v x))) ∧
      (∀ j i, MemLp (fun x => coordGradient (f j) x i) 2 (domainMeasure U)) ∧
      (∀ i, Tendsto (fun j => ∫ x, (coordGradient (f j) x i - a x i)^2 ∂domainMeasure U)
        atTop (𝓝 0)) := by
  obtain ⟨mv,ma,f,sm,mf,mg,lv,lg⟩ := h
  obtain ⟨σ,r,st,rp,rt,lim⟩ := fast mf mv lv
  let M := |K|+1
  have p : 0 < M := by unfold M; positivity
  have eq : ∀ᵐ x ∂domainMeasure U, cap M (v x) = v x ∧ capSlope M (v x) = 1 :=
    hk.mono fun x hx => cap_identity (hx.trans ((le_abs_self _).trans (lt_add_one _).le))
  have val : ∀ᵐ x ∂domainMeasure U, Tendsto (fun j => f (σ j) x) atTop (𝓝 (v x)) := by
    filter_upwards [lim] with x hx
    have t := (hx.mul rt.inv_tendsto_atTop).add_const (v x)
    rw [mul_zero,zero_add] at t
    refine t.congr' (Eventually.of_forall fun j => ?_)
    have pr := rp j
    rw [Pi.inv_apply,mul_comm (r j),mul_assoc,mul_inv_cancel₀ pr.ne',mul_one,sub_add_cancel]
  let b (j : ℕ) (x) := capSlope M (f (σ j) x)
  let g (j : ℕ) := cap M ∘ f (σ j)
  have cb : Continuous (capSlope M) :=
    (continuous_const.sub (cs 1 M)).sub ((cs 1 M).comp continuous_id.neg)
  have bl : ∀ᵐ x ∂domainMeasure U, Tendsto (fun j => b j x) atTop (𝓝 1) := by
    filter_upwards [val,eq] with x hx ex
    rw [← ex.2]
    exact (cb.tendsto _).comp hx
  have mb (j) : AEStronglyMeasurable (b j) (domainMeasure U) :=
    (cb.comp (sm (σ j)).continuous).aestronglyMeasurable
  have bb (j x) : b j x ∈ Icc (0:ℝ) 1 := cap_range p _
  have cg (j x i) : coordGradient (g j) x i = b j x * coordGradient (f (σ j)) x i := by
    unfold coordGradient g
    rw [((cap_deriv M (f (σ j) x)).comp_hasFDerivAt x
      ((sm (σ j)).differentiable one_ne_zero x).hasFDerivAt).fderiv]
    rfl
  refine ⟨M+2,g,by linarith,fun j => (cap_smooth M).comp (sm (σ j)),
    fun j x => cap_bound p _,?_,?_,?_⟩
  · filter_upwards [val,eq] with x hx ex
    exact (ex.1 ▸ ((cap_smooth M).continuous.tendsto _).comp hx :
      Tendsto (fun j => cap M (f (σ j) x)) atTop (𝓝 (v x)))
  · intro j i
    simp only [cg]
    exact Truncation.prod (mb j) (bb j) (mg (σ j) i)
  intro i
  have step : Tendsto (fun j => ∫ x, (coordGradient (f (σ j)) x i - a x i)^2 ∂domainMeasure U)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) (lg.comp st)
    have d (l) := ((mg (σ j) l).sub (ma l)).integrable_sq
    refine integral_mono (d i) (integrable_finsetSum _ fun l _ => d l) ?_
    intro x
    exact Finset.single_le_sum (f := fun l => (coordGradient (f (σ j)) x l - a x l)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  simpa only [cg,one_mul] using multiplier (w := fun _ => 1) (fun j => mg (σ j) i)
    (ma i) mb aestronglyMeasurable_const bb (fun _ => ⟨zero_le_one,le_rfl⟩) step bl

end

end SpatialRDAttractor.Entry
