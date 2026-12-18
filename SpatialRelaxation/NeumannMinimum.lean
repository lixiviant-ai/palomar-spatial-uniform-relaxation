module

public import SpatialRelaxation.SpectralMinimum
public import SpatialRelaxation.NeumannProjection

@[expose] public section

open Filter
namespace SpatialRDAttractor.Network
open Entry

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)
    {n : ℕ} {U : Set (Fin n → ℝ)}

/-- The zero block is the same for every frequency list. Compare it with
the positive minimum for the auxiliary list 0,1,2,… . -/
theorem meanSpectrum_strict [Nonempty S] {q d : S → ℝ} {δ : ℝ} (hq : N.Balanced q)
    (hδ : 0 < δ) (hd : ∀ i, δ ≤ d i) {z : ℂ} (hz : z ∈ N.modeSpectrum q d 0) :
    0 < -z.re := by
  obtain ⟨_,_,_,hp,hm,_⟩ := N.spectralMinimum hq hδ hd (fun j => (j : ℝ))
    (by simp) (fun _ hj => Nat.cast_pos.mpr hj) tendsto_natCast_atTop_atTop
  exact hp.trans_le (hm 0 z (by simpa using hz))

/-- The minimum is attained inside an actual finite band. The diffusion
threshold for the discarded modes exceeds the minimizing decay rate by one. -/
theorem band_minimum [Nonempty S] {q d : S → ℝ} {δ : ℝ} (hq : N.Balanced q)
    (hδ : 0 < δ) (hd : ∀ i, δ ≤ d i) (b : NeumannBasis U) (pos : ∃ i, 0 < b.μ i) :
    ∃ (s : Finset b.ι) (j : b.ι) (c : ℂ), b.zero ∈ s ∧ j ∈ s ∧
      c ∈ N.modeSpectrum q d (b.μ j) ∧ 0 < -c.re ∧
      (∀ i, ∀ z ∈ N.modeSpectrum q d (b.μ i), -c.re ≤ -z.re) ∧
      (∀ i, i ∈ s ↔ b.μ i * δ ≤ -c.re + 1) := by
  classical
  obtain ⟨k,hk⟩ := pos
  obtain ⟨a,ha⟩ := N.modeSpectrum_nonempty q d hk
  let A := {i | b.μ i ≤ -a.re / δ}
  let F := ⋃ i ∈ A, N.modeSpectrum q d (b.μ i)
  have af : A.Finite := b.finite _
  have ff : F.Finite := af.biUnion fun i _ => N.modeSpectrum_finite q d (b.μ i)
  have ma : a ∈ F := Set.mem_iUnion₂.mpr
    ⟨k,(le_div_iff₀ hδ).mpr (N.modeSpectrum_decay hq hk.le hd ha),ha⟩
  obtain ⟨c,hc,low⟩ := Set.exists_min_image F (fun z => -z.re) ff ⟨a,ma⟩
  obtain ⟨j,_,hj⟩ := Set.mem_iUnion₂.mp hc
  have cp : 0 < -c.re := by
    rcases (b.nonneg j).eq_or_lt with z|p
    · rw [← z] at hj
      exact N.meanSpectrum_strict hq hδ hd hj
    exact (mul_pos p hδ).trans_le (N.modeSpectrum_decay hq p.le hd hj)
  obtain ⟨s,hs⟩ := b.band ((-c.re+1)/δ)
  have mem (i) : i ∈ s ↔ b.μ i * δ ≤ -c.re+1 := (hs i).trans (le_div_iff₀ hδ)
  refine ⟨s,j,c,(mem _).mpr ?_,(mem _).mpr ?_,hj,cp,?_,mem⟩
  · rw [b.freq_zero,zero_mul];linarith
  · exact (N.modeSpectrum_decay hq (b.nonneg j) hd hj).trans (by linarith)
  intro i z hz
  by_cases p : b.μ i ≤ -a.re / δ
  · exact low z (Set.mem_iUnion₂.mpr ⟨i,p,hz⟩)
  exact (low a ma).trans (((div_lt_iff₀ hδ).mp (not_le.mp p)).le.trans
    (N.modeSpectrum_decay hq (b.nonneg i) hd hz))

end SpatialRDAttractor.Network

