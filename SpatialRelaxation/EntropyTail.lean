module

public import SpatialRelaxation.Entropy
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Tactic.FieldSimp

/-! Uniform integrability of relative entropy from a small-set mass estimate. -/

@[expose] public section

open MeasureTheory Real Set Filter Topology

namespace SpatialRDAttractor.Entry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private noncomputable def tailCoeff (n : ℕ) (q : ℝ) :=
  2 * ((n:ℝ) + 2) + |log q| + q

private theorem tail_rel_le {q x R : ℝ} {n : ℕ} (hq : 0 < q) (hr : 2 ≤ R)
    (hl : R^(n+2) < x) (hu : x ≤ (2*R)^(n+2)) :
    rel q x ≤ tailCoeff n q * R * x := by
  have h1 : 1 ≤ R := by linarith
  have hx : 1 ≤ x := (one_le_pow₀ h1).trans hl.le
  have hx' := zero_lt_one.trans_le hx
  have hr' := zero_lt_one.trans_le h1
  have lh := log_le_log hx' hu
  rw [log_pow, Nat.cast_add, Nat.cast_ofNat] at lh
  have ll : log (x/q) ≤ ((n:ℝ)+2)*(2*R) + |log q| * R := by
    rw [log_div hx'.ne' hq.ne']
    have hlog : log (2*R) ≤ 2*R :=
      (log_le_sub_one_of_pos (by positivity)).trans (sub_le_self _ zero_le_one)
    linarith only [lh, mul_le_mul_of_nonneg_left hlog (show 0 ≤ (n:ℝ)+2 by positivity),
      neg_le_abs (log q), le_mul_of_one_le_right (abs_nonneg (log q)) h1]
  have hq' : q ≤ q*R*x := le_trans (le_mul_of_one_le_right hq.le h1)
    (le_mul_of_one_le_right (by positivity) hx)
  unfold rel tailCoeff
  linarith only [mul_le_mul_of_nonneg_left ll hx'.le, hq', hx']

private theorem tail_shell {q C M R : ℝ} {n : ℕ} (hq : 0 < q) (hr : 2 ≤ R)
    (hc : 0 ≤ C) {u : X → ℝ} (hu : Measurable u) (hn : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hi : Integrable u μ) (hm : (∫ x, u x ∂μ) ≤ M)
    (he : Integrable (fun x => rel q (u x)) μ)
    (small : ∀ D, MeasurableSet D → ∀ t : ℝ, 0 < t → t ≤ 1/2 →
      (∫ x in D, u x ∂μ) ≤ C * (t^2 + μ.real D / t^n)) :
    (∫ x in u ⁻¹' Ioc (R^(n+2)) ((2*R)^(n+2)), rel q (u x) ∂μ) ≤
      tailCoeff n q * C * (1+M) / R := by
  let D := u ⁻¹' Ioc (R^(n+2)) ((2*R)^(n+2))
  have hd : MeasurableSet D := hu measurableSet_Ioc
  have hp : 0 < R := by linarith
  have hD : μ.real D ≤ M / R^(n+2) := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    have sub : D ⊆ {x | R^(n+2) ≤ u x} := fun _ hx => hx.1.le
    exact (mul_le_mul_of_nonneg_left (measureReal_mono sub) (by positivity)).trans
      ((mul_meas_ge_le_integral_of_nonneg hn hi _).trans hm)
  have hs := small D hd (1/R) (by positivity) (one_div_le_one_div_of_le (by norm_num) hr)
  have mass : (∫ x in D, u x ∂μ) ≤ C * ((1+M)/R^2) := by
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ hc)
    refine (add_le_add_right (div_le_div_of_nonneg_right hD (by positivity : 0 ≤ (1/R)^n)) _).trans_eq ?_
    rw [pow_add R n 2]
    simp only [div_pow, one_pow]
    field_simp
  have hp' : 0 ≤ tailCoeff n q * R := by unfold tailCoeff; positivity
  calc
    _ ≤ ∫ x in D, tailCoeff n q * R * u x ∂μ := by
      refine integral_mono_ae he.integrableOn (hi.integrableOn.const_mul _) ?_
      filter_upwards [ae_restrict_mem hd] with x hx
      exact tail_rel_le hq hr hx.1 hx.2
    _ = tailCoeff n q * R * ∫ x in D, u x ∂μ := integral_const_mul _ _
    _ ≤ tailCoeff n q * R * (C * ((1+M)/R^2)) := mul_le_mul_of_nonneg_left mass hp'
    _ = _ := by field_simp

/-- The cutoff depends only on the dimension, reference, mass and small-set
constants and requested tolerance. Dyadic radii R correspond to concentration
thresholds R^(n+2). Using t = 1/R leaves a summable entropy cost O(1/R). -/
theorem entropyTail (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ)
    {C M q ε : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hq : 0 < q) (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ u : X → ℝ, Measurable u → (∀ᵐ x ∂μ, 0 ≤ u x) →
      Integrable u μ → (∫ x, u x ∂μ) ≤ M → Integrable (fun x => rel q (u x)) μ →
      (∀ D, MeasurableSet D → ∀ t : ℝ, 0 < t → t ≤ 1/2 →
        (∫ x in D, u x ∂μ) ≤ C * (t^2 + μ.real D / t^n)) →
      (∫ x in {x | K < u x}, rel q (u x) ∂μ) ≤ ε := by
  let L := tailCoeff n q * C * (1+M)
  have hl : 0 ≤ L := by unfold L tailCoeff; positivity
  let A := 2 + 2*L/ε
  have ha : 2 ≤ A := le_add_of_nonneg_right (by positivity)
  have ha' : 0 < A := by linarith
  let R := fun j : ℕ => 2^j*A
  let K := fun j => (R j)^(n+2)
  have r (j) : 2 ≤ R j := ha.trans (le_mul_of_one_le_left ha'.le (one_le_pow₀ (by norm_num)))
  have mono : Monotone K := by
    intro i j hij
    exact pow_le_pow_left₀ (show 0 ≤ R i by unfold R; positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij) ha'.le) _
  have top : ¬ BddAbove (range K) := by
    rintro ⟨b,hb⟩
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (b/A) (by norm_num : (1:ℝ) < 2)
    have hr : 1 ≤ R j := by linarith [r j]
    have hb' : b < R j := (div_lt_iff₀ ha').mp hj
    exact hb'.not_ge ((le_self_pow₀ hr (by omega : n+2 ≠ 0)).trans (hb (mem_range_self j)))
  refine ⟨K 0,one_le_pow₀ (show 1 ≤ R 0 by linarith [r 0]),?_⟩
  intro u hu hn hi hm huE small
  let D := fun j : ℕ => u ⁻¹' Ioc (K j) (K (j+1))
  have covers : (⋃ j, D j) = {x | K 0 < u x} := by
    have h : (⋃ j : ℕ, Ioc (K j) (K (j+1))) = Ioi (K 0) :=
      iUnion_Ioc_map_succ_eq_Ioi (fun j => mono (bot_le : ⊥ ≤ j)) top
    unfold D
    rw [← preimage_iUnion,h]
    rfl
  have hd : Pairwise (fun j k => Disjoint (D j) (D k)) := by
    intro j k hjk
    exact (mono.pairwise_disjoint_on_Ioc_succ hjk).preimage u
  have hs := hasSum_integral_iUnion (μ := μ) (f := fun x => rel q (u x))
    (s := D) (fun _ => hu measurableSet_Ioc) hd huE.integrableOn
  rw [covers] at hs
  have geom := (hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)).mul_left (L/A)
  refine le_trans (hasSum_le ?_ hs geom) ?_
  · intro j
    have eq : K (j+1) = (2*R j)^(n+2) := by
      unfold K R
      rw [pow_succ' (2:ℝ) j, mul_assoc]
    unfold D
    rw [eq]
    refine (tail_shell hq (r j) hC hu hn hi hm huE small).trans_eq ?_
    change L / (2^j*A) = L/A * (1/2:ℝ)^j
    rw [div_pow,one_pow]
    field_simp
  · norm_num
    rw [div_mul_eq_mul_div, div_le_iff₀ ha']
    unfold A
    rw [mul_add, mul_div_cancel₀ _ he.ne']
    linarith

end SpatialRDAttractor.Entry

