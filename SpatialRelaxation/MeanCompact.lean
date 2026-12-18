module

public import SpatialRelaxation.TiltIntegral
public import Mathlib.Topology.Sequences

@[expose] public section

open MeasureTheory Real Set Filter Topology

namespace SpatialRDAttractor.Entry

variable {S E X : Type*} [Fintype S] [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {q : S → ℝ} {B : ℝ}

/-- The dual estimate with multiplier one bounds a coordinate of the mean
using only the entropy budget and the corresponding reference value. -/
theorem mean_bound {v : X → S → ℝ} (hq : ∀ i, 0 < q i) (mv : Measurable v)
    (nn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ v x i) (fin : Integrable (fun x => entropy q (v x)) μ)
    (bound : (∫ x, entropy q (v x) ∂μ) ≤ B) (i : S) :
    (∫ x, v x i ∂μ) ≤ B + q i * (exp 1 - 1) := by
  have vi := entropy_integrable_coord hq mv.aemeasurable nn fin i
  have upper : (∫ x, v x i ∂μ) ≤ ∫ x, entropy q (v x) + q i * (exp 1 - 1) ∂μ := by
    refine integral_mono_ae vi (fin.add (integrable_const _)) ?_
    filter_upwards [nn] with x hx
    have h : rel (q i) (v x i) ≤ entropy q (v x) :=
      Finset.single_le_sum (f := fun j => rel (q j) (v x j))
        (fun j _ => rel_nonneg (hx j) (hq j)) (Finset.mem_univ i)
    have d := rel_dual (hx i) (hq i) 1
    rw [one_mul] at d
    exact d.trans (add_le_add_left h _)
  rw [integral_add fin (integrable_const _), integral_const, probReal_univ, one_smul] at upper
  exact upper.trans (add_le_add_left bound _)

/-- Extract a single subsequence for all species. Continuity of each
linear invariant keeps the limiting mean in the same class. -/
theorem mean_compact {N : Network S E} {u : ℕ → X → S → ℝ}
    (hq : ∀ i, 0 < q i) (mu : ∀ j, Measurable (u j))
    (nn : ∀ j, ∀ᵐ x ∂μ, ∀ i, 0 ≤ u j x i)
    (fin : ∀ j, Integrable (fun x => entropy q (u j x)) μ)
    (bound : ∀ j, (∫ x, entropy q (u j x) ∂μ) ≤ B)
    (cls : ∀ j, N.SameClass (fun i => ∫ x, u j x i ∂μ) q) :
    ∃ (s : ℕ → ℕ) (z : S → ℝ), StrictMono s ∧ (∀ i, 0 ≤ z i) ∧ N.SameClass z q ∧
      ∀ i, Tendsto (fun j => ∫ x, u (s j) x i ∂μ) atTop (𝓝 (z i)) := by
  let m (j : ℕ) (i : S) := ∫ x, u j x i ∂μ
  let K (i : S) := Icc 0 (B + q i * (exp 1 - 1))
  have compact : IsCompact {z : S → ℝ | ∀ i, z i ∈ K i} :=
    isCompact_pi_infinite (s := K) fun _ => isCompact_Icc
  have mem (j : ℕ) : ∀ i, m j i ∈ K i := fun i =>
    ⟨integral_nonneg_of_ae ((nn j).mono fun _ h => h i),
      mean_bound hq (mu j) (nn j) (fin j) (bound j) i⟩
  obtain ⟨z, hz, s, hs, lim⟩ := compact.tendsto_subseq (x := m) mem
  have coord (i : S) : Tendsto (fun j => m (s j) i) atTop (𝓝 (z i)) :=
    tendsto_pi_nhds.mp lim i
  refine ⟨s, z, hs, fun i => (hz i).1, ?_, coord⟩
  intro w hw
  have lin : Tendsto (fun j => ∑ i, w i * (m (s j) i - q i)) atTop
      (𝓝 (∑ i, w i * (z i - q i))) :=
    tendsto_finsetSum _ fun i _ => ((coord i).sub_const (q i)).const_mul (w i)
  exact tendsto_nhds_unique lin (tendsto_const_nhds.congr'
    (Eventually.of_forall fun j => (cls (s j) w hw).symm))

end SpatialRDAttractor.Entry
