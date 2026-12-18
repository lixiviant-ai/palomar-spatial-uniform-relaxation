module

public import SpatialRelaxation.SpatialEnergy

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {q : S → ℝ}
    {N : Network S E} {lo hi B : ℝ}

/-- Lower ellipticity controls the square of the product sup norm of p,
with no dimension factor and without an inhabited species assumption. -/
theorem gradient_le_loss {A : S → Fin n → Fin n → ℝ}
    (ha : Elliptic lo hi A) (p : Fin n → S → ℝ) (u : S → ℝ) :
    ENNReal.ofReal (4 * lo * ‖p‖^2) ≤ totalLoss N q u p A := by
  unfold totalLoss
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_add_of_nonneg_left bot_le)
  rw [mul_assoc, Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  let P (i : S) := ∑ k, p k i ^ 2
  have nn (i : S) : 0 ≤ P i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have nP : 0 ≤ ∑ i, P i := Finset.sum_nonneg fun i _ => nn i
  have hp : ‖p‖ ≤ √(∑ i, P i) := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun k =>
      (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => ?_
    apply le_sqrt_of_sq_le
    rw [Real.norm_eq_abs, sq_abs]
    exact (Finset.single_le_sum (f := fun l => p l i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := P) (fun j _ => nn j) (Finset.mem_univ i))
  have hs := pow_le_pow_left₀ (norm_nonneg _) hp 2
  rw [sq_sqrt nP] at hs
  refine (mul_le_mul_of_nonneg_left hs ha.positive.le).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => ha.lower i (fun k => p k i)

/-- Converting a total dissipation budget to a real-valued gradient bound. -/
theorem integral_gradient_le {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {u : Y → S → ℝ} {p : Y → Fin n → S → ℝ} {A : Y → S → Fin n → Fin n → ℝ}
    (hp : Integrable (fun y => ‖p y‖^2) ν) (ha : ∀ᵐ y ∂ν, Elliptic lo hi (A y))
    (hl : 0 < lo) (hb : 0 ≤ B)
    (loss : (∫⁻ y, totalLoss N q (u y) (p y) (A y) ∂ν) ≤ ENNReal.ofReal B) :
    (∫ y, ‖p y‖^2 ∂ν) ≤ B / (4 * lo) := by
  rw [le_div_iff₀ (by positivity), mul_comm, ← integral_const_mul]
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  rw [ofReal_integral_eq_lintegral_ofReal (hp.const_mul (4 * lo))
    (Eventually.of_forall fun _ => mul_nonneg (by positivity) (sq_nonneg _))]
  exact (lintegral_mono_ae (ha.mono fun y hy => gradient_le_loss hy (p y) (u y))).trans loss

variable {U : Set (Fin n → ℝ)}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ}

/-- The initial entropy controls all nonnegative time windows, whether
or not their endpoints are regular. It controls entropy on regular slices. -/
theorem windowEnergy (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (h : AverageData (domainMeasure U) N A b u₀ u p lo hi)
    (hq : N.Balanced q) (hh : 0 < hi)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u₀ x i)
    (fin : Integrable (fun x => entropy q (u₀ x)) (domainMeasure U))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u t x i)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) u p)
    (hl : 0 < lo) (hb : 0 ≤ B)
    (initial : (∫ x, entropy q (u₀ x) ∂domainMeasure U) ≤ B) :
    let μ := domainMeasure U
    (∀ a t : ℝ, 0 ≤ a → a ≤ t →
      (∫ z, ‖p z.1 z.2‖^2 ∂(volume.restrict (Ioc a t)).prod μ) ≤ B / (4 * lo)) ∧
    ∃ R : Set ℝ, 0 ∈ R ∧ (∀ᵐ t : ℝ, 0 ≤ t → t ∈ R) ∧ ∀ t ∈ R,
      Integrable (fun x => entropy q (traceAt u₀ u t x)) μ ∧
      (∫ x, entropy q (traceAt u₀ u t x) ∂μ) ≤ B := by
  let μ := domainMeasure U
  let _ := domainProbability op bd ne
  obtain ⟨R, base, full, integ, loss⟩ := spatialEnergy op bd ne h hq hh mi ini fin nn grad
  have start : ENNReal.ofReal (∫ x, entropy q (traceAt u₀ u 0 x) ∂μ) ≤ ENNReal.ofReal B :=
    ENNReal.ofReal_le_ofReal (by simpa [traceAt, μ] using initial)
  constructor
  · intro a t ha ht
    obtain ⟨T, hT, reg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      ((Measure.measure_Ioo_pos volume).mpr (lt_add_one t)).ne' (ae_restrict_of_ae full)
    have tp := (ha.trans ht).trans_lt hT.1
    have sub : (volume.restrict (Ioc a t)).prod μ ≤ (volume.restrict (Ioc 0 T)).prod μ :=
      Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc ha hT.1.le) le_rfl) le_rfl
    refine integral_gradient_le (p := Function.uncurry p) (u := Function.uncurry u)
      (A := Function.uncurry A) (N := N) (q := q)
      ((h.energy T tp).mono_measure sub) (ae_mono sub (h.ell T tp)) hl hb ?_
    exact (lintegral_mono' sub (le_refl _)).trans
      ((le_add_of_nonneg_left bot_le).trans ((loss 0 base T (reg tp.le) tp.le).trans start))
  · let Q := {t | t ∈ R ∧ 0 ≤ t ∧ ∀ᵐ x ∂μ, ∀ i, 0 ≤ traceAt u₀ u t x i}
    have initQ : 0 ∈ Q := ⟨base, le_rfl, by simpa [traceAt, μ] using ini⟩
    refine ⟨Q, initQ, ?_, ?_⟩
    · filter_upwards [full, nn] with t ht hn ht'
      by_cases e : t = 0
      · exact e.symm ▸ initQ
      exact ⟨ht ht', ht', by simpa [traceAt, e, μ] using hn ht'⟩
    intro t ht
    have htint := (integ t ht.1).1
    refine ⟨htint, (ENNReal.ofReal_le_ofReal_iff hb).mp ?_⟩
    have pos : ∀ᵐ x ∂μ, 0 ≤ entropy q (traceAt u₀ u t x) := ht.2.2.mono
      fun _ hx => Finset.sum_nonneg fun j _ => rel_nonneg (hx j) (hq.1 j)
    rw [ofReal_integral_eq_lintegral_ofReal htint pos]
    exact (le_add_of_nonneg_right bot_le).trans ((loss 0 base t ht.1 ht.2.1).trans start)

end SpatialRDAttractor.Entry
