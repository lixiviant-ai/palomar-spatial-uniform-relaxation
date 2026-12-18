module

public import SpatialRelaxation.SharpLower
public import SpatialRelaxation.SharpExcite
public import SpatialRelaxation.SharpReal

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {b : NeumannBasis U} {s : Finset b.ι}
    {ρ ξ T P Q L α : ℝ} {k : ℕ}

/-- A single real mode and direction suffice. The trace may have other
components provided its entropy has the specified quadratic scale. -/
theorem sharp_trace (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : ∀ i, 0 < q i)
    (band : SharpBand N q d b s ρ k) (M : b.ι → ℝ) (mp : ∀ j, 0 < M j)
    (lp : 0 < L) (xp : 0 < ξ) (pp : 0 < P) (qp : 0 < Q) (α T : ℝ) :
    ∃ (j : b.ι) (x : S → ℝ), j ∈ s ∧ x ≠ 0 ∧ (b.μ j = 0 → N.meanMode q x) ∧
    ∀ W : ℝ, 0 < W → ∃ δ : ℝ, 0 < δ ∧ ∀ (a : ℝ) (f : SpatialFlow S n),
      0 < a → a ≤ δ →
      (∫ z, entropy q (f.initial z) ∂domainMeasure U) ≤ (W*a)^2 →
      b.coordinateMap N q j (fun i =>
        ∫ z, b.e j z * ((f.initial z i-q i)/√(q i)) ∂domainMeasure U) = a • x →
      SlowExpansion U N q d b s ρ α L ξ T P Q M f (W*a) →
      AttainsRate f U q ρ k := by
  obtain ⟨j,hj,c,spec,hr,sz⟩ := band.2.2.2.2
  have ev := (N.modeEnd_hasEigenvalue _ _ _ _).mpr spec
  have hc := (jordan_mem _).mpr ev
  obtain ⟨x,compat,top⟩ := sharp_real N q d (b.μ j) ev sz
  have xn : x ≠ 0 := by
    intro eq
    apply top
    rw [eq,map_zero,map_zero,map_zero]
  refine ⟨j,x,hj,xn,compat,?_⟩
  intro W wp
  let F := (modeLift N q (b.μ j)).toContinuousLinearMap
  have kp : 0 < (‖F‖+1)*M j*W^2 := by have := mp j; positivity
  obtain ⟨δ,dp,hit⟩ := sharp_excite hc hr top (show 0 < L*W^2 by positivity) kp
  refine ⟨δ,dp,?_⟩
  rintro a f ap small en proj ⟨y,w,init,slow,est⟩
  have size : ‖(y j).start-a • x‖ ≤ M j*(W*a)^2 := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mp j).le (sq_nonneg _))).mpr fun i => ?_
    have h := (init j i).2.2
    rw [proj] at h
    rw [Real.norm_eq_abs,Pi.sub_apply]
    exact h.trans (mul_le_mul_of_nonneg_left en (mp j).le)
  have close : ‖F (y j).start-a • F x‖ ≤ (‖F‖+1)*M j*W^2*a^2 := by
    rw [← map_smul,← map_sub]
    refine (F.le_opNorm _).trans ?_
    refine (mul_le_mul (le_add_of_nonneg_right zero_le_one) size (norm_nonneg _)
      (by positivity : 0 ≤ ‖F‖+1)).trans_eq ?_
    ring
  let i : s := ⟨j,hj⟩
  have h := (slow i).2.2.1
  rw [mul_pow,← mul_assoc] at h
  have nz := hit a (F (y j).start) (w i) ap small close h
  have chain := sharp_coordinate (w := w) i hc sz (slow i).2.1 nz
  rw [hr] at chain
  exact sharp_lower op bd ne lip hq xp pp qp (slowValue N q d b s w) i chain est

end SpatialRDAttractor.Entry

