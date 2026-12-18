module

public import SpatialRelaxation.NeumannDamped
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
open MeasureTheory Set Filter Real
namespace SpatialRDAttractor.Entry

private theorem static_tail_integral {a t l p k C : ℝ}
    (at' : a ≤ t) (cp : 0 < C) (gap : l < k*p) :
    (∫ v in Ioc a t, exp (l*v)*(C*exp ((k*a-k*v)*p))) ≤
      C/(k*p-l)*exp (l*a) := by
  have eq : (fun v => exp (l*v)*(C*exp ((k*a-k*v)*p))) =
      fun v => (C*exp (k*a*p))*exp ((l-k*p)*v) := by
    ext v
    rw [mul_left_comm,← exp_add,mul_assoc,← exp_add]
    ring_nf
  rw [eq,integral_const_mul,← intervalIntegral.integral_of_le at',
    intervalIntegral.integral_comp_mul_left exp (sub_neg.mpr gap).ne,
    integral_exp,smul_eq_mul]
  have gp := sub_pos.mpr gap
  calc
    _ ≤ (C*exp (k*a*p))*((l-k*p)⁻¹*(0-exp ((l-k*p)*a))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonpos_left (sub_le_sub (exp_pos _).le le_rfl)
        (inv_nonpos.mpr (sub_neg.mpr gap).le)
    _ = _ := by
      rw [show l*a = k*a*p + (l-k*p)*a by ring, exp_add,← neg_sub (k*p) l, inv_neg]
      ring

/-- Take a first rate strictly above l/p, then integrate the superlinear
remainder with the full exponential weight. Only regular times are used. -/
theorem static_tail_compare {n : ℕ} {l C : ℝ} (lp : 0 < l) (cp : 0 < C) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ δ ≤ 1 ∧
    ∀ (H : ℝ → ℝ) (R : Set ℝ), Measurable H →
    (∀ᵐ v : ℝ, 0 < v → v ∈ R) → (∀ v ∈ R, 0 < v) → (∀ v ∈ R, 0 ≤ H v) →
    AntitoneOn H R →
    (∀ a ∈ R, ∀ t ∈ R, a ≤ t → H a ≤ 1 →
      H t + (∫ s in Ioc a t, l*H s-C*H s^rootOrder n) ≤ H a) →
    ∀ a ∈ R, ∀ t ∈ R, a ≤ t → H a ≤ δ → exp (l*t)*H t ≤ M*exp (l*a) := by
  let p := rootOrder n
  have po : 1 < p := (rootOrder_bounds n).1
  have pp : 0 < p := zero_lt_one.trans po
  obtain ⟨k,lk,kl⟩ := exists_between ((div_lt_iff₀ pp).mpr (lt_mul_of_one_lt_right lp po))
  have kp := (div_pos lp pp).trans lk
  have gap := (div_lt_iff₀ pp).mp lk
  obtain ⟨δ,dp,du,ab⟩ := absorb_order (n := n) cp (show k/2 < l/2 by linarith)
  refine ⟨δ,1+C/(k*p-l),dp,add_pos one_pos (div_pos cp (sub_pos.mpr gap)),du,?_⟩
  intro H R hm full pos nn anti step a ar t tr at' small
  let V := fun s => l*H s-C*H s^p
  have iv (u : ℝ) : IntegrableOn V (Ioc a u) volume := by
    have i : IntegrableOn (fun _ => (1:ℝ)) (Ioc a u) volume := integrable_const _
    have bd : ∀ᵐ s ∂volume.restrict (Ioc a u), 0 ≤ H s ∧ H s ≤ 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae full] with s hs rs
      have sr := rs ((pos a ar).trans hs.1)
      exact ⟨nn s sr,(anti ar sr hs.1.le).trans (small.trans du)⟩
    have ih : IntegrableOn H (Ioc a u) volume := i.mono' hm.aestronglyMeasurable
      (bd.mono fun _ h => by simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2)
    have ip : IntegrableOn (fun s => H s^p) (Ioc a u) volume := by
      refine i.mono' (hm.pow_const _).aestronglyMeasurable ?_
      filter_upwards [bd] with s hs
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hs.1 _)]
      exact Real.rpow_le_one hs.1 hs.2 pp.le
    exact (ih.const_mul l).sub (ip.const_mul C)
  have sub (u : ℝ) (ur : u ∈ R) (au : a ≤ u) : H u ≤ exp (k*a-k*u) := by
    have z : IntegrableOn (fun _ => (0:ℝ)) (Ioc a u) volume := integrable_const _
    have m : exp (k*u)*H u ≤ exp (k*a)*H a + ∫ v in Ioc a u, exp (k*v)*(0:ℝ) := by
      refine backward_compare au (iv u) z (step a ar u ur au (small.trans du)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae full] with s hs rs
      have sr := rs ((pos a ar).trans hs.1)
      have su := (anti ar sr hs.1.le).trans small
      have b := mul_le_mul_of_nonneg_left (step s sr u ur hs.2 (su.trans du)) kp.le
      unfold V p
      linarith only [b,ab _ (nn s sr) su]
    simp only [mul_zero,integral_zero,add_zero] at m
    rw [exp_sub,le_div_iff₀ (exp_pos _),mul_comm]
    exact m.trans (mul_le_of_le_one_right (exp_pos _).le (small.trans du))
  let g := fun s => C*exp ((k*a-k*s)*p)
  have cg : Continuous g := by unfold g; fun_prop
  have e : exp (l*t)*H t ≤ exp (l*a)*H a + ∫ v in Ioc a t, exp (l*v)*g v := by
    refine backward_compare at' (iv t) (cg.continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self) (step a ar t tr at' (small.trans du)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae full] with s hs rs
    have sr := rs ((pos a ar).trans hs.1)
    have su := (anti ar sr hs.1.le).trans small
    have b := mul_le_mul_of_nonneg_left (step s sr t tr hs.2 (su.trans du)) lp.le
    have w := Real.rpow_le_rpow (nn s sr) (sub s sr hs.1.le) pp.le
    rw [Real.rpow_def_of_pos (exp_pos _),log_exp] at w
    unfold V g
    exact b.trans (by linarith only [mul_le_mul_of_nonneg_left w cp.le])
  refine e.trans ((add_le_add (mul_le_of_le_one_right (exp_pos _).le (small.trans du))
    (static_tail_integral at' cp gap)).trans ?_)
  rw [add_mul,one_mul]

end SpatialRDAttractor.Entry
