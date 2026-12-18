module

public import SpatialRelaxation.EntropyEndpoint
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal
namespace SpatialRDAttractor.Entry

theorem euler_frequent {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : Type*} [Fintype S] {u : ℕ → X → S → ℝ} {q : S → ℝ} {B : ℝ}
    (hq : ∀ i, 0 < q i) (mu : ∀ j, Measurable (u j))
    (nn : ∀ j, ∀ᵐ x ∂μ, ∀ i, 0 ≤ u j x i)
    (fin : ∀ j, Integrable (fun x => entropy q (u j x)) μ)
    (bd : ∀ j, (∫ x, entropy q (u j x) ∂μ) ≤ B) :
    ∀ᵐ x ∂μ, ∃ K : ℝ, ∃ᶠ j in atTop, ‖u j x‖ ≤ K := by
  let g := fun j x => ENNReal.ofReal (entropy q (u j x))
  have mg : ∀ j, Measurable (g j) :=
    fun j => ((continuous_entropy hq).measurable.comp (mu j)).ennreal_ofReal
  have pos (j : ℕ) (x : X) (hx : ∀ i, 0 ≤ u j x i) : 0 ≤ entropy q (u j x) :=
    Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq i)
  have bound : (∫⁻ x, liminf (fun j => g j x) atTop ∂μ) ≤ ENNReal.ofReal B := by
    refine (lintegral_liminf_le (u := atTop) mg).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) ?_
    intro a ha
    obtain ⟨j,hj'⟩ := ha.exists
    have hj := ofReal_integral_eq_lintegral_ofReal (fin j) ((nn j).mono (pos j))
    exact hj'.trans (hj.ge.trans (ENNReal.ofReal_le_ofReal (bd j)))
  filter_upwards [ae_lt_top (Measurable.liminf mg) (bound.trans_lt ENNReal.ofReal_lt_top).ne,
    ae_all_iff.mpr nn] with x hx hn
  obtain ⟨M,hm,mt⟩ := exists_between hx
  obtain ⟨K,kp,box⟩ := entropy_box hq M.toReal
  refine ⟨K,(frequently_lt_of_liminf_lt (by isBoundedDefault) hm).mono ?_⟩
  intro j hj
  have he := ENNReal.toReal_mono mt.ne hj.le
  change (ENNReal.ofReal (entropy q (u j x))).toReal ≤ M.toReal at he
  rw [ENNReal.toReal_ofReal (pos j x (hn j))] at he
  apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans kp)).mpr
  intro i
  rw [Real.norm_eq_abs,abs_of_nonneg (hn j i)]
  exact box _ (hn j) he i

end SpatialRDAttractor.Entry
