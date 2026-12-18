module

public import SpatialRelaxation.ShiftReactionCutoff
public import SpatialRelaxation.Entropy
public import SpatialRelaxation.Weak

@[expose] public section

open Real Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {q z : S → ℝ} {ε : ℝ}
    {φ : (S → ℝ) → ℝ} {Φ Φ' Φ'' : ℝ → ℝ}

/-- Gradient of shifted relative entropy paired with a direction. -/
noncomputable def logPair (q z : S → ℝ) (ε : ℝ) (v : S → ℝ) :=
  ∑ i, log ((z i + ε) / q i) * v i

/-- Shifted entropy at a profile value. -/
noncomputable def shiftedH (q z : S → ℝ) (ε : ℝ) :=
  entropy q (fun i => z i + ε)

private theorem along (z v : S → ℝ) : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z)

private theorem shiftedH_line (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 < z i + ε) (v : S → ℝ) :
    HasDerivAt (fun t : ℝ => shiftedH q (z + t • v) ε) (logPair q z ε v) 0 := by
  unfold shiftedH entropy logPair
  apply HasDerivAt.fun_sum
  intro i _
  have ht : HasDerivAt (fun t : ℝ => z i + t*v i + ε) (v i) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (z i)).add_const ε)
  have hlog := (ht.div_const (q i)).log (by simpa using (div_pos (hz i) (hq i)).ne')
  simp only [rel, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  convert! (((ht.fun_mul hlog).sub ht).add_const (q i)) using 1
  simp only [zero_mul, add_zero]
  have ha := hz i
  have hb := hq i
  field_simp
  ring

private theorem logPair_line (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 < z i + ε) (v w : S → ℝ) :
    HasDerivAt (fun t : ℝ => logPair q (z + t • v) ε w)
      (∑ i, v i * w i / (z i + ε)) 0 := by
  unfold logPair
  apply HasDerivAt.fun_sum
  intro i _
  have ht : HasDerivAt (fun t : ℝ => z i + t*v i + ε) (v i) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (z i)).add_const ε)
  have hlog := (ht.div_const (q i)).log (by simpa using (div_pos (hz i) (hq i)).ne')
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  convert! hlog.mul_const (w i) using 1
  simp only [zero_mul, add_zero]
  have ha := hz i
  have hb := hq i
  field_simp

/-- First derivative at any point of local agreement with the shifted test. -/
theorem shifted_fderiv (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 < z i + ε)
    (smooth : ContDiff ℝ ∞ φ) (eq : φ =ᶠ[𝓝 z] fun u => Φ (shiftedH q u ε))
    (dΦ : ∀ s, HasDerivAt Φ (Φ' s) s) (v : S → ℝ) :
    fderiv ℝ φ z v = Φ' (shiftedH q z ε) * logPair q z ε v := by
  have df := (smooth.differentiable (by simp) z).hasFDerivAt
  have lin := df.comp_hasDerivAt_of_eq 0 (along z v) (by simp)
  have dh := (dΦ _).comp 0 (shiftedH_line hq hz v)
  have t : Tendsto (fun s : ℝ => z + s • v) (𝓝 0) (𝓝 z) := by
    simpa using (along z v).continuousAt.tendsto
  apply lin.unique
  have heq : φ ∘ (fun s : ℝ => z + s • v) =ᶠ[𝓝 0]
      Φ ∘ (fun s : ℝ => shiftedH q (z + s • v) ε) := eq.comp_tendsto t
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  simpa only [zero_smul, add_zero] using dh

/-- The Hessian is a rank-one form plus a diagonal form. -/
theorem shifted_hessian (hq : ∀ i, 0 < q i) (hz : ∀ i, 0 < z i + ε)
    (smooth : ContDiff ℝ ∞ φ) (eq : φ =ᶠ[𝓝 z] fun u => Φ (shiftedH q u ε))
    (dΦ : ∀ s, HasDerivAt Φ (Φ' s) s) (ddΦ : ∀ s, HasDerivAt Φ' (Φ'' s) s)
    (v w : S → ℝ) :
    fderiv ℝ (fderiv ℝ φ) z v w =
      Φ'' (shiftedH q z ε) * logPair q z ε v * logPair q z ε w +
      Φ' (shiftedH q z ε) * (∑ i, v i * w i / (z i + ε)) := by
  have df := ((smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have lin := df.comp_hasDerivAt_of_eq 0 (along z v) (by simp)
  have l := lin.clm_apply (hasDerivAt_const (0 : ℝ) w)
  rw [map_zero, add_zero] at l
  have dh := ((ddΦ _).comp 0 (shiftedH_line hq hz v)).fun_mul (logPair_line hq hz v w)
  have t : Tendsto (fun s : ℝ => z + s • v) (𝓝 0) (𝓝 z) := by
    simpa using (along z v).continuousAt.tendsto
  have pos : ∀ᶠ u in 𝓝 z, ∀ i, 0 < u i + ε := by
    rw [eventually_all]
    exact fun i => (((continuous_apply i).add continuous_const).tendsto z).eventually
      (lt_mem_nhds (hz i))
  apply l.unique
  have heq : (fun s : ℝ => fderiv ℝ φ (z + s • v) w) =ᶠ[𝓝 0]
      (fun s : ℝ => Φ' (shiftedH q (z + s • v) ε) * logPair q (z + s • v) ε w) := by
    filter_upwards [t.eventually pos, t.eventually eq.eventuallyEq_nhds] with s hs he
    exact shifted_fderiv hq hs smooth he dΦ w
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  simpa only [Function.comp_apply, zero_smul, add_zero] using dh

end SpatialRDAttractor.Entry
