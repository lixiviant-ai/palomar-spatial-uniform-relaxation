module

public import SpatialRelaxation.NeumannStatic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open MeasureTheory Real Filter Set
namespace SpatialRDAttractor.Entry

theorem faster_powers {ρ : ℝ} (rp : 0 < ρ) (n : ℕ) :
    ∃ β γ : ℝ, 0 < β ∧ β < 2*ρ ∧ 2*ρ < γ ∧ γ < 2*(ρ+1) ∧
      γ < β*rootOrder n ∧ γ < β+β/2 := by
  obtain ⟨lo,hi⟩ := rootOrder_bounds n
  have p := zero_lt_one.trans lo
  have a : 2*ρ/rootOrder n < 2*ρ :=
    (div_lt_iff₀ p).mpr (lt_mul_of_one_lt_right (by positivity) lo)
  obtain ⟨β,low,up⟩ := exists_between a
  have bp : 0 < β := lt_trans (by positivity) low
  have b := (div_lt_iff₀ p).mp low
  obtain ⟨γ,g,h⟩ := exists_between (lt_min (show 2*ρ < 2*(ρ+1) by linarith) b)
  obtain ⟨c,d⟩ := lt_min_iff.mp h
  exact ⟨β,γ,bp,up,g,c,d,by linarith only [d,mul_le_mul_of_nonneg_left hi bp.le]⟩

/-- The gain above first order leaves a positive exponential margin
for the nonlinear entropy error. -/
theorem weighted_powers (n : ℕ) {β γ M : ℝ} (gap : γ < β*rootOrder n) (mp : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ H : ℝ → ℝ, Measurable H →
      (∀ᵐ t : ℝ, 0 < t → 0 ≤ H t ∧ H t ≤ M*exp (-β*t)) →
      IntegrableOn (fun t => exp (γ*t)*H t^rootOrder n) (Ioi 0) ∧
      (∫ t in Ioi 0, exp (γ*t)*H t^rootOrder n) ≤ K := by
  let g := fun t => M^rootOrder n * exp ((γ-β*rootOrder n)*t)
  have i : IntegrableOn g (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (sub_neg.mpr gap) 0).const_mul _
  have p : 0 ≤ ∫ t in Ioi 0, g t := integral_nonneg fun t => by unfold g; positivity
  refine ⟨(∫ t in Ioi 0, g t)+1,by positivity,?_⟩
  intro H mh b
  have e : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖exp (γ*t)*H t^rootOrder n‖ ≤ g t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae b] with t ht hb
    obtain ⟨hp,hu⟩ := hb ht
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp hu
      (zero_le_one.trans (rootOrder_bounds n).1.le)) (exp_pos _).le).trans_eq ?_
    unfold g
    rw [Real.mul_rpow mp.le (exp_pos _).le,← Real.exp_mul,mul_left_comm,← exp_add,
      show γ*t + -β*t*rootOrder n = (γ-β*rootOrder n)*t by ring]
  have j : IntegrableOn (fun t => exp (γ*t)*H t^rootOrder n) (Ioi 0) := by
    refine i.mono' ?_ e
    exact ((show Measurable (fun t : ℝ => exp (γ*t)) by fun_prop).mul
      (mh.pow_const (rootOrder n))).aestronglyMeasurable
  exact ⟨j,(integral_mono_ae j i (e.mono fun _ he =>
    (le_abs_self _).trans he)).trans (lt_add_one _).le⟩

end SpatialRDAttractor.Entry
