module

public import SpatialRelaxation.TiltIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic.FieldSimp

/-! Initial spatial marks for the finite-window argument, Lemma 4.1. -/

@[expose] public section

open MeasureTheory Real Set

namespace SpatialRDAttractor.Entry

variable {Y S E : Type*} [MeasurableSpace Y] [Fintype S]

/-- The dual entropy inequality on the superlevel set alone yields a uniform
lower bound on its volume. Neither the threshold nor the volume depends on
the particular profile or the marked species. -/
theorem windowSeed (μ : Measure Y) [IsProbabilityMeasure μ]
    {q : S → ℝ} {B a : ℝ} (hq : ∀ i, 0 < q i) (hB : 0 ≤ B) (ha : 0 < a) :
    ∃ b p : ℝ, 0 < b ∧ 0 < p ∧ ∀ v : Y → S → ℝ, Measurable v →
      (∀ᵐ x ∂μ, ∀ i, 0 ≤ v x i) → Integrable (fun x => entropy q (v x)) μ →
      (∫ x, entropy q (v x) ∂μ) ≤ B → ∀ i, a ≤ (∫ x, v x i ∂μ) →
        p ≤ μ.real {x | b < v x i} := by
  let L := 2*(B+1)/a
  have hl : 0 < L := by unfold L; positivity
  have la : L*a = 2*(B+1) := div_mul_cancel₀ _ ha.ne'
  let C := (1 + ∑ i, q i) * exp L
  have hc : 0 < C := mul_pos (add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun i _ => (hq i).le)) (exp_pos L)
  refine ⟨a/2, 1/C, half_pos ha, one_div_pos.mpr hc, ?_⟩
  intro v mv hn he heB i hm
  let A := {x | a/2 < v x i}
  have ma : MeasurableSet A :=
    measurableSet_lt measurable_const ((measurable_pi_apply i).comp mv)
  have hcoord := entropy_integrable_coord hq mv.aemeasurable hn he i
  have hC : q i * (exp L - 1) ≤ C := by
    have hqsum : q i ≤ ∑ j, q j := Finset.single_le_sum (fun j _ => (hq j).le) (Finset.mem_univ i)
    exact (mul_le_mul_of_nonneg_left (sub_le_self (exp L) zero_le_one) (hq i).le).trans
      (mul_le_mul_of_nonneg_right (hqsum.trans (le_add_of_nonneg_left zero_le_one)) (exp_pos L).le)
  have point : ∀ᵐ x ∂μ, L * v x i ≤ entropy q (v x) + (B+1) + A.indicator (fun _ => C) x := by
    filter_upwards [hn] with x hx
    have hrel : rel (q i) (v x i) ≤ entropy q (v x) :=
      Finset.single_le_sum (f := fun j => rel (q j) (v x j))
        (fun j _ => rel_nonneg (hx j) (hq j)) (Finset.mem_univ i)
    by_cases ht : x ∈ A
    · rw [indicator_of_mem ht]
      linarith only [rel_dual (hx i) (hq i) L, hrel, hC, hB]
    · rw [indicator_of_notMem ht]
      have hs := mul_le_mul_of_nonneg_left (le_of_not_gt (show ¬ a/2 < v x i from ht)) hl.le
      linarith only [hs, la, hrel, rel_nonneg (hx i) (hq i)]
  have hplus : Integrable (fun x => entropy q (v x) + (B+1)) μ := he.add (integrable_const _)
  have hA := (integrable_const (μ := μ) C).indicator ma
  have hi := integral_mono_ae (hcoord.const_mul L) (hplus.add hA) point
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_add hplus hA, integral_add he (integrable_const _),
    integral_indicator ma, setIntegral_const, integral_const, probReal_univ,
    one_smul, smul_eq_mul] at hi
  change 1/C ≤ μ.real A
  rw [div_le_iff₀ hc]
  linarith only [hi, la, heB, mul_le_mul_of_nonneg_left hm hl.le]

/-- Under the common positive siphon margin, the initial spatial marks
generate every species. The empty species set is included. -/
theorem windowSeedClosure (μ : Measure Y) [IsProbabilityMeasure μ] (N : Network S E)
    {q : S → ℝ} {B γ : ℝ} (hq : ∀ i, 0 < q i) (hB : 0 ≤ B) (hγ : 0 < γ) :
    ∃ b p : ℝ, 0 < b ∧ 0 < p ∧ ∀ v : Y → S → ℝ, Measurable v →
      (∀ᵐ x ∂μ, ∀ i, 0 ≤ v x i) → Integrable (fun x => entropy q (v x)) μ →
      (∫ x, entropy q (v x) ∂μ) ≤ B →
      (∀ Z, N.Siphon Z → γ ≤ ∑ i ∈ Z, ∫ x, v x i ∂μ) →
      N.closure {i | p ≤ μ.real {x | b < v x i}} = univ := by
  cases isEmpty_or_nonempty S with
  | inl h =>
    exact ⟨1,1,one_pos,one_pos,fun _ _ _ _ _ _ => Set.eq_univ_of_forall fun i => isEmptyElim i⟩
  | inr h =>
    have ha : 0 < γ / Fintype.card S := div_pos hγ (by exact_mod_cast Fintype.card_pos)
    obtain ⟨b,p,hb,hp,hs⟩ := windowSeed μ hq hB ha
    refine ⟨b,p,hb,hp,fun v mv hn he hv hm => ?_⟩
    let P := {i | p ≤ μ.real {x | b < v x i}}
    apply Set.eq_univ_of_forall
    intro i
    have hi : i ∈ N.closure {j | γ / Fintype.card S ≤ ∫ x, v x j ∂μ} := by
      rw [N.margin_closure (m := fun j => ∫ x, v x j ∂μ) hγ hm]
      exact Set.mem_univ i
    exact hi _ (fun j hj => N.subset_closure P (hs v mv hn he hv j hj)) (N.closed_closure P)

end SpatialRDAttractor.Entry

