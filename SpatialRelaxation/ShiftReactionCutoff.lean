module

public import SpatialRelaxation.ShiftReaction
public import SpatialRelaxation.Entropy
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open Real

namespace SpatialRDAttractor.Network

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

private theorem shifted_rel_deriv {q x : ℝ} (hq : 0 < q) (hx : 0 < x) (v : ℝ) :
    HasDerivAt (fun t : ℝ => rel q (x + t*v)) (log (x/q) * v) 0 := by
  have ht : HasDerivAt (fun t : ℝ => x + t*v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const v).const_add x)
  have hlog := (ht.div_const q).log (by simpa using (div_pos hx hq).ne')
  unfold rel
  convert! (((ht.fun_mul hlog).sub ht).add_const q) using 1
  simp only [zero_mul, add_zero]
  field_simp
  ring

/-- Derivative of the shifted entropy along the *unshifted* reaction vector. -/
theorem shifted_entropy_deriv {q u : S → ℝ} (hq : ∀ i, 0 < q i) (hu : ∀ i, 0 ≤ u i)
    {ε : ℝ} (he : 0 < ε) :
    HasDerivAt (fun t : ℝ => entropy q (fun i => u i + ε + t * N.field u i))
      (N.shiftedReaction q u ε) 0 := by
  unfold entropy shiftedReaction
  apply HasDerivAt.fun_sum
  intro i _
  exact shifted_rel_deriv (hq i) (add_pos_of_nonneg_of_pos (hu i) he) _

/-- Section 2.2. For the cutoff X(u) = χ(h_q(u + ε)/H) a single shift
works simultaneously on the full nonnegative cone. The directional
derivative along R(u) is bounded below by −L/H even where species vanish. -/
theorem entropy_cutoff_reaction {q : S → ℝ} (hq : N.Balanced q)
    {H L : ℝ} (hH : 0 < H) (hL : 0 ≤ L) {χ χ' : ℝ → ℝ}
    (hχ : ∀ s, HasDerivAt χ (χ' s) s)
    (hb : ∀ s, -L ≤ χ' s ∧ χ' s ≤ 0) (hoff : ∀ s, 2 < s → χ' s = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ H⁻¹ ∧
      ∀ u : S → ℝ, (∀ i, 0 ≤ u i) → ∃ d : ℝ, -L/H ≤ d ∧
        HasDerivAt (fun t : ℝ => χ (entropy q (fun i => u i + ε + t * N.field u i) / H)) d 0 := by
  obtain ⟨B, _, hbox⟩ := entropy_box hq.1 (2*H)
  obtain ⟨ε, he, he1, heH, hcut⟩ := N.shiftedReaction_cutoff B hq hH
  refine ⟨ε, he, he1, heH, ?_⟩
  intro u hu
  let s := entropy q (fun i => u i + ε) / H
  refine ⟨χ' s * (N.shiftedReaction q u ε / H), ?_, ?_⟩
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hH.le
    by_cases hs : s ≤ 2
    · have hx := hbox (fun i => u i + ε) (fun i => add_nonneg (hu i) he.le)
        ((div_le_iff₀ hH).mp hs)
      exact hcut u hu (fun i => (le_add_of_nonneg_right he.le).trans (hx i))
        L (χ' s) (hb s).1 (hb s).2
    · rw [hoff s (lt_of_not_ge hs), zero_mul]
      exact neg_nonpos.mpr hL
  · have hf := (N.shifted_entropy_deriv hq.1 hu he).div_const H
    have hc := (hχ _).comp 0 hf
    simpa only [s, zero_mul, add_zero, Function.comp_def] using hc

end SpatialRDAttractor.Network

