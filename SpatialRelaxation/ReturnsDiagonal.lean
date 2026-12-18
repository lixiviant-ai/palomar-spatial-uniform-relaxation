module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

open Set Filter Topology

namespace SpatialRDAttractor

/-- Given a sequence of uniformly bounded cumulative dissipation functions,
keep a subsequence whose dissipation from any sufficiently large *fixed* A
up to the moving endpoint n is eventually arbitrarily small. Restrict the
functions to integer times, with constant extension past their final times. -/
theorem dissipationDiagonal {F : ℕ → ℕ → ℝ} {M : ℝ}
    (hm : ∀ i, Monotone (F i)) (hb : ∀ i j, F i j ∈ Icc 0 M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ A in atTop, ∀ᶠ n in atTop, F (φ n) n - F (φ n) A < ε := by
  have comp : IsCompact {u : ℕ → ℝ | ∀ j, u j ∈ Icc 0 M} :=
    isCompact_pi_infinite (s := fun _ : ℕ => Icc (0 : ℝ) M) (fun _ => isCompact_Icc)
  obtain ⟨b, hB, ψ, hψ, conv⟩ := comp.tendsto_subseq (x := F) hb
  have row (j : ℕ) : Tendsto (fun k => F (ψ k) j) atTop (𝓝 (b j)) :=
    tendsto_pi_nhds.mp conv j
  have mono : Monotone b := fun i j hij =>
    le_of_tendsto_of_tendsto' (row i) (row j) (fun k => hm _ hij)
  have bound : BddAbove (range b) := ⟨M, by rintro _ ⟨i, rfl⟩; exact (hB i).2⟩
  have picks (n : ℕ) : ∃ k, ∀ j ≥ k, F (ψ j) n < b n + 1 / ((n : ℝ) + 1) :=
    eventually_atTop.1 ((row n).eventually (gt_mem_nhds (lt_add_of_pos_right _ (by positivity))))
  choose k hk using picks
  let u : ℕ → ℕ := Nat.rec (k 0) (fun n prev => max (prev + 1) (k (n + 1)))
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun n =>
    lt_of_lt_of_le (Nat.lt_succ_self (u n)) (le_max_left _ _)
  have ku (n : ℕ) : k n ≤ u n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  refine ⟨ψ ∘ u, hψ.comp hu, ?_⟩
  intro ε hε
  have close := (tendsto_atTop_ciSup mono bound).eventually
    (lt_mem_nhds (show (⨆ j, b j) - ε / 3 < ⨆ j, b j by linarith))
  filter_upwards [close] with A hA
  have rowA : Tendsto (fun n => F (ψ (u n)) A) atTop (𝓝 (b A)) :=
    (row A).comp hu.tendsto_atTop
  have pos : (0 : ℝ) < ε / 3 := by positivity
  filter_upwards [rowA.eventually (lt_mem_nhds (sub_lt_self _ pos)),
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds pos)] with n hn he
  change F (ψ (u n)) n - F (ψ (u n)) A < ε
  change (⨆ j, b j) - ε / 3 < b A at hA
  change b A - ε / 3 < F (ψ (u n)) A at hn
  change 1 / ((n : ℝ) + 1) < ε / 3 at he
  linarith [hk n _ (ku n), le_ciSup bound n]

end SpatialRDAttractor
