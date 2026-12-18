module

public import SpatialRelaxation.SharpPower
public import SpatialRelaxation.ProfileLeading

@[expose] public section
open Real Set
namespace SpatialRDAttractor.Entry

theorem sharp_chain {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {A : Module.End ℂ V} {c : ℂ} {k : ℕ} {w : V}
    (hc : c ∈ jordanSpectrum A) (sz : jordanSize A c = k+1)
    (hit : ((A-c • 1)^k) (jordanProj A c w) ≠ 0) :
    ∃ T D : ℝ, 1 ≤ T ∧ 0 < D ∧ ∀ t ≥ T,
      D*((1+t)^k*exp (c.re*t)) ≤ ‖jordanOperator A t w‖ := by
  let z := fun m : ℕ => ((A-c • 1)^m) (jordanProj A c w)
  obtain ⟨T,D,one,dp,low⟩ := sharp_power c k z hit
  let P := primary A c
  refine ⟨T,D/((‖P‖+1)*2^k),one,by positivity,?_⟩
  intro t late
  have tp := one.trans late
  have a : D*(t^k*exp (c.re*t)) ≤ ‖P (jordanOperator A t w)‖ := by
    unfold P
    rw [primary_left A hc,jordanPart,sz]
    exact low t late
  have h := a.trans ((P.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
  have p : (1+t)^k ≤ 2^k*t^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  calc
    _ ≤ D*(2^k*t^k*exp (c.re*t)) := by gcongr
    _ = 2^k*(D*(t^k*exp (c.re*t))) := by ring
    _ ≤ 2^k*((‖P‖+1)*‖jordanOperator A t w‖) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {b : NeumannBasis U} {s : Finset b.ι}

theorem sharp_coordinate {w : ∀ j : s, N.modeSpace q (b.μ j)}
    (j : s) {c : ℂ} {k : ℕ} (hc : c ∈ jordanSpectrum (N.modeEnd q d (b.μ j)))
    (sz : jordanSize (N.modeEnd q d (b.μ j)) c = k+1)
    (real : modeConj N q (b.μ j) (w j) = w j)
    (hit : ((N.modeEnd q d (b.μ j)-c • 1)^k)
      (jordanProj (N.modeEnd q d (b.μ j)) c (w j)) ≠ 0) :
    ∃ T D : ℝ, 1 ≤ T ∧ 0 < D ∧ ∀ t ≥ T,
      D*((1+t)^k*exp (c.re*t)) ≤ ‖slowValue N q d b s w t j‖ := by
  classical
  obtain ⟨T,D,one,dp,low⟩ := sharp_chain hc sz hit
  refine ⟨T,D,one,dp,fun t late => (low t late).trans ?_⟩
  let x := jordanOperator (N.modeEnd q d (b.μ j)) t (w j)
  have rx : modeConj N q (b.μ j) x = x := by
    unfold x
    rw [jordanOperator_conj,real]
  change ‖x.val‖ ≤ _
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have e : slowValue N q d b s w t j i = (x.val i).re := by
    unfold slowValue
    rw [dite_eq_left j.property]
  have h := norm_le_pi_norm (slowValue N q d b s w t j) i
  rw [e,← Complex.norm_real,real_mode_value rx] at h
  exact h

end SpatialRDAttractor.Entry

