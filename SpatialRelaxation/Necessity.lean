module

public import SpatialRelaxation.SiphonGrowth
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The finite-time obstruction and its uniform consequence. -/

@[expose] public section

open Real Set
namespace SpatialRDAttractor.Network

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

theorem mass_discrepancy (Z : Finset S) (u q : S → ℝ) :
    (∑ i ∈ Z, q i) - ∑ i ∈ Z, u i ≤ ∑ i, |u i - q i| := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.sum_le_sum fun i _ =>
    (le_abs_self (q i - u i)).trans_eq (abs_sub_comm _ _)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z)
      (fun _ _ _ => abs_nonneg _))

/-- Up to the logarithmic waiting time the homogeneous solution is still at
least half of the target siphon mass away from equilibrium in the sum norm. -/
theorem activation_delay {Z : Finset S} (hz : N.Siphon Z)
    {q : S → ℝ} (hq : ∀ i, 0 < q i) {B : ℝ} (hb : 1 ≤ B)
    (u : ℝ → S → ℝ) {T : ℝ} (ht : 0 ≤ T)
    (box : ∀ t ∈ Icc 0 T, ∀ i, u t i ∈ Icc 0 B)
    (ode : ∀ t ∈ Icc 0 T, ∀ i, HasDerivAt (fun s => u s i) (N.field (u t) i) t)
    (hm : 0 < ∑ i ∈ Z, u 0 i) (hc : 0 < N.gain Z B)
    (short : T ≤ (N.gain Z B)⁻¹ * log ((∑ i ∈ Z, q i) / (2 * ∑ i ∈ Z, u 0 i))) :
    (∑ i ∈ Z, q i) / 2 ≤ ∑ i, |u T i - q i| := by
  have h := N.siphon_growth hz hb u ht box ode
  have hp := Finset.sum_pos (fun i (_ : i ∈ Z) => hq i) hz.1
  rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm T, le_log_iff_exp_le
    (div_pos hp (mul_pos (by norm_num) hm)), le_div_iff₀ (mul_pos (by norm_num) hm)] at short
  linarith only [short, h, mass_discrepancy Z (u T) q]

/-- A common time at which all homogeneous trajectories are close enough
forces a uniform seed margin. We first prove this for each individual siphon,
allowing a separate observation time for each. -/
theorem uniform_margin {q : S → ℝ} (hq : ∀ i, 0 < q i)
    (M : Set (S → ℝ)) {B : ℝ} (hb : 1 ≤ B)
    (reach : ∀ Z : Finset S, N.Siphon Z → ∃ T : ℝ, 0 ≤ T ∧
      ∀ m ∈ M, ∃ u : ℝ → S → ℝ, u 0 = m ∧
        (∀ t ∈ Icc 0 T, ∀ i, u t i ∈ Icc 0 B) ∧
        (∀ t ∈ Icc 0 T, ∀ i, HasDerivAt (fun s => u s i) (N.field (u t) i) t) ∧
        (∑ i, |u T i - q i|) < (∑ i ∈ Z, q i) / 2) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ m ∈ M, ∀ Z : Finset S, N.Siphon Z → γ ≤ ∑ i ∈ Z, m i := by
  classical
  have each (Z : Finset S) : ∃ c : ℝ, 0 < c ∧
      ∀ m ∈ M, N.Siphon Z → c ≤ ∑ i ∈ Z, m i := by
    by_cases hz : N.Siphon Z
    · obtain ⟨T, ht, step⟩ := reach Z hz
      have hp := Finset.sum_pos (fun i (_ : i ∈ Z) => hq i) hz.1
      refine ⟨((∑ i ∈ Z, q i) / 2) / exp (N.gain Z B * T), by positivity, ?_⟩
      intro m hm _
      obtain ⟨u, rfl, box, ode, close⟩ := step m hm
      rw [div_le_iff₀ (exp_pos _)]
      exact le_trans (by linarith only [close, mass_discrepancy Z (u T) q] :
        (∑ i ∈ Z, q i) / 2 ≤ ∑ i ∈ Z, u T i) (N.siphon_growth hz hb u ht box ode)
    exact ⟨1, one_pos, fun _ _ h => (hz h).elim⟩
  choose c hc hh using each
  obtain ⟨Z, _, lo⟩ := Finset.exists_min_image Finset.univ c Finset.univ_nonempty
  exact ⟨c Z, hc Z, fun m hm W hw => (lo W (Finset.mem_univ W)).trans (hh W m hm hw)⟩

end SpatialRDAttractor.Network
