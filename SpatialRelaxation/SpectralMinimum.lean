module

public import SpatialRelaxation.Spectral
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

@[expose] public section

namespace SpatialRDAttractor.Network

noncomputable section

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

/-- Complexification of the mode operator A − μD, before restricting the constant block. -/
def complexBlock (q d : S → ℝ) (μ : ℝ) : Module.End ℂ (S → ℂ) where
  toFun z i :=
    (∑ e, (N.flux q e : ℂ) *
      (∑ j, (((N.src e j : ℝ) / Real.sqrt (q j) : ℝ) : ℂ) * z j) *
      (N.scaledChange q e i : ℂ)) - ((μ * d i : ℝ) : ℂ) * z i
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_mul]
    ring
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro e _
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · ring

theorem complexBlock_real {q d : S → ℝ} {μ : ℝ} (z : S → ℂ) (i : S) :
    (N.complexBlock q d μ z i).re =
      N.reactionOp q (fun j => (z j).re) i - μ * d i * (z i).re := by
  simp [complexBlock, reactionOp, complexPair, Complex.re_sum, Complex.mul_re, Complex.mul_im]

theorem complexBlock_imaginary {q d : S → ℝ} {μ : ℝ} (z : S → ℂ) (i : S) :
    (N.complexBlock q d μ z i).im =
      N.reactionOp q (fun j => (z j).im) i - μ * d i * (z i).im := by
  simp [complexBlock, reactionOp, complexPair, Complex.im_sum, Complex.mul_re, Complex.mul_im]

/-- Eigenvalues with compatible vectors on the constant block, unrestricted otherwise. -/
def modeSpectrum (q d : S → ℝ) (μ : ℝ) : Set ℂ :=
  {c | ∃ z, (N.complexBlock q d μ).HasEigenvector c z ∧
    (μ = 0 → N.meanMode q (fun j => (z j).re) ∧ N.meanMode q (fun j => (z j).im))}

theorem modeSpectrum_finite (q d : S → ℝ) (μ : ℝ) :
    (N.modeSpectrum q d μ).Finite := by
  refine (N.complexBlock q d μ).finite_hasEigenvalue.subset ?_
  rintro c ⟨z, h, _⟩
  exact fun he => h.2 ((Submodule.mem_bot ℂ).mp (he ▸ h.1 : z ∈ (⊥ : Submodule ℂ (S → ℂ))))

theorem modeSpectrum_nonempty [Nonempty S] (q d : S → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    (N.modeSpectrum q d μ).Nonempty := by
  obtain ⟨c, hc⟩ := (N.complexBlock q d μ).exists_eigenvalue
  obtain ⟨z, hz⟩ := hc.exists_hasEigenvector
  exact ⟨c, z, hz, fun h => (hμ.ne' h).elim⟩

private theorem mode_pair {q d : S → ℝ} {μ : ℝ} {c : ℂ} {z : S → ℂ}
    (h : (N.complexBlock q d μ).HasEigenvector c z) :
    N.blockEigen q d μ c.re c.im (fun j => (z j).re) (fun j => (z j).im) := by
  have he := Module.End.mem_eigenspace_iff.mp h.1
  refine ⟨?_, ?_, ?_⟩
  · by_contra! hn
    apply h.2
    funext i
    exact Complex.ext (congrFun hn.1 i) (congrFun hn.2 i)
  · intro i
    rw [← N.complexBlock_real, he, Pi.smul_apply, smul_eq_mul, Complex.mul_re]
  · intro i
    rw [← N.complexBlock_imaginary, he, Pi.smul_apply, smul_eq_mul, Complex.mul_im, add_comm]

theorem modeSpectrum_decay {q d : S → ℝ} {μ δ : ℝ} {c : ℂ} (hq : N.Balanced q)
    (hμ : 0 ≤ μ) (hd : ∀ i, δ ≤ d i) (hc : c ∈ N.modeSpectrum q d μ) :
    μ * δ ≤ -c.re := by
  obtain ⟨_, hz, _⟩ := hc
  exact N.blockEigen_diffusion hq (N.mode_pair hz) hμ hd

open Filter

/-- The spectral minimum is attained, strictly positive and separated from all
sufficiently high spatial blocks by the diffusion lower bound. -/
theorem spectralMinimum [Nonempty S] {q d : S → ℝ} {δ : ℝ} (hq : N.Balanced q)
    (hδ : 0 < δ) (hd : ∀ i, δ ≤ d i) (μ : ℕ → ℝ)
    (h0 : μ 0 = 0) (hp : ∀ j, 0 < j → 0 < μ j) (ht : Tendsto μ atTop atTop) :
    ∃ (J : ℕ) (c : ℂ), c ∈ N.modeSpectrum q d (μ J) ∧
      0 < -c.re ∧ (∀ j, ∀ z ∈ N.modeSpectrum q d (μ j), -c.re ≤ -z.re) ∧
      (∃ M : ℕ, ∀ j ≥ M, -c.re < μ j * δ) := by
  obtain ⟨b, hb⟩ := N.modeSpectrum_nonempty q d (hp 1 Nat.one_pos)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_atTop (-b.re / δ)))
  let F := ⋃ j ∈ Finset.range (M + 2), N.modeSpectrum q d (μ j)
  have hf : F.Finite := (Finset.finite_toSet _).biUnion fun j _ =>
    N.modeSpectrum_finite q d (μ j)
  have hbF : b ∈ F := Set.mem_iUnion₂.mpr ⟨1, Finset.mem_range.mpr (by omega), hb⟩
  obtain ⟨c, hc, hmin⟩ := Set.exists_min_image F (fun z => -z.re) hf ⟨b, hbF⟩
  obtain ⟨J, _, hJ⟩ := Set.mem_iUnion₂.mp hc
  have htail : ∀ j ≥ M, -c.re < μ j * δ := fun j hj =>
    lt_of_le_of_lt (hmin b hbF) ((div_lt_iff₀ hδ).mp (hM j hj))
  refine ⟨J, c, hJ, ?_, ?_, M, htail⟩
  · by_cases hj : J = 0
    · rw [hj, h0] at hJ
      obtain ⟨_, hz, hK⟩ := hJ
      exact neg_pos.mpr (N.blockEigen_mean hq (N.mode_pair hz) (hK rfl).1 (hK rfl).2)
    · have hμ := hp J (Nat.pos_of_ne_zero hj)
      exact lt_of_lt_of_le (mul_pos hμ hδ) (N.modeSpectrum_decay hq hμ.le hd hJ)
  · intro j z hz
    by_cases hj : j < M + 2
    · exact hmin z (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, hz⟩)
    · exact (htail j (by omega)).le.trans (N.modeSpectrum_decay hq (hp j (by omega)).le hd hz)

end
end SpatialRDAttractor.Network

