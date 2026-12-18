module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section
open Set Filter Topology MeasureTheory
namespace SpatialRDAttractor.Entry

/-- A single extraction for a countable family of cumulative quantities.
The limiting upper envelope agrees with the rational limits, and only its
countably many jumps may escape the two-sided rational squeeze. -/
theorem euler_helly {I : Type*} [Countable I] (u : I → ℕ → ℝ → ℝ)
    (mono : ∀ i j, Monotone (u i j)) (bd : ∀ i t, ∃ B : ℝ, ∀ j, |u i j t| ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, ∀ᵐ t : ℝ, ∃ y : ℝ,
      Tendsto (fun j => u i (σ j) t) atTop (𝓝 y) := by
  choose B hb using bd
  let F := fun j (p : I × ℚ) => u p.1 j p.2
  let K := fun p : I × ℚ => Icc (-(B p.1 p.2)) (B p.1 p.2)
  have comp : IsCompact {z : I × ℚ → ℝ | ∀ p, z p ∈ K p} :=
    isCompact_pi_infinite (s := K) (fun _ => isCompact_Icc)
  have mem (j) : F j ∈ {z : I × ℚ → ℝ | ∀ p, z p ∈ K p} :=
    fun p => abs_le.mp (hb p.1 p.2 j)
  obtain ⟨w,_,σ,hσ,conv⟩ := comp.tendsto_subseq (x := F) mem
  refine ⟨σ,hσ,?_⟩
  intro i
  let g := fun t : ℝ => limsup (fun j => u i (σ j) t) atTop
  have gm : Monotone g := by
    intro a b ab
    exact limsup_le_limsup (Eventually.of_forall fun j => mono i (σ j) ab)
      (isCoboundedUnder_le_of_le atTop (fun j => (abs_le.mp (hb i a (σ j))).1))
      ⟨B i b,eventually_map.mpr (Eventually.of_forall fun j => (abs_le.mp (hb i b (σ j))).2)⟩
  have row (q : ℚ) : Tendsto (fun j => u i (σ j) q) atTop (𝓝 (g q)) := by
    have r : Tendsto (fun j => u i (σ j) q) atTop (𝓝 (w (i,q))) :=
      tendsto_pi_nhds.mp conv (i,q)
    exact (show g q = w (i,q) from r.limsup_eq).symm ▸ r
  filter_upwards [gm.countable_not_continuousAt.ae_notMem volume] with t ht
  have ct : ContinuousAt g t := not_not.mp ht
  refine ⟨g t,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    obtain ⟨l,r,⟨hl,hr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (ct.preimage_mem_nhds (Ioi_mem_nhds ha))
    obtain ⟨q,hq,hqt⟩ := exists_rat_btwn hl
    have aq : a < g q := sub ⟨hq,hqt.trans hr⟩
    filter_upwards [(row q).eventually (lt_mem_nhds aq)] with j hj
    exact lt_of_lt_of_le hj (mono i (σ j) hqt.le)
  intro b hb'
  obtain ⟨l,r,⟨hl,hr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (ct.preimage_mem_nhds (Iio_mem_nhds hb'))
  obtain ⟨q,htq,hq⟩ := exists_rat_btwn hr
  have qb : g q < b := sub ⟨hl.trans htq,hq⟩
  filter_upwards [(row q).eventually (gt_mem_nhds qb)] with j hj
  exact lt_of_le_of_lt (mono i (σ j) htq.le) hj

end SpatialRDAttractor.Entry
