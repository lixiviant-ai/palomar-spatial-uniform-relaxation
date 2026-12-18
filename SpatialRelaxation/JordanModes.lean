module

public import SpatialRelaxation.JordanBound
public import SpatialRelaxation.JordanBand

@[expose] public section
open Real
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]

theorem jordan_modes (b : NeumannBasis U) (s : Finset b.ι) (N : Network S E)
    (q d : S → ℝ) (ρ : ℝ)
    (ex : ∃ j ∈ s, ∃ c ∈ N.modeSpectrum q d (b.μ j), c.re = -ρ)
    (low : ∀ j ∈ s, ∀ c ∈ N.modeSpectrum q d (b.μ j), ρ ≤ -c.re) :
    ∃ (k : ℕ) (C : ℝ), 0 < C ∧
      (∀ i ∈ s, ∀ z ∈ jordanSpectrum (N.modeEnd q d (b.μ i)), z.re = -ρ →
        jordanSize (N.modeEnd q d (b.μ i)) z ≤ k+1) ∧
      (∃ i ∈ s, ∃ z ∈ jordanSpectrum (N.modeEnd q d (b.μ i)), z.re = -ρ ∧
        jordanSize (N.modeEnd q d (b.μ i)) z = k+1) ∧
      ∀ i ∈ s, ∀ t : ℝ, 0 ≤ t → ∀ x : N.modeSpace q (b.μ i),
        ‖jordanFlow (N.modeEnd q d (b.μ i)) t x‖ ≤ C*((1+t)^k*exp (-ρ*t))*‖x‖ := by
  obtain ⟨k,upper,attain⟩ := jordan_band b s N q d ρ ex
  have h (i : s) (c) (hc : c ∈ jordanSpectrum (N.modeEnd q d (b.μ i))) : c.re ≤ -ρ := by
    have l := low i i.property c ((N.modeEnd_hasEigenvalue q d _ c).mp ((jordan_mem _).mp hc))
    linarith
  choose D dp bound using fun i : s =>
    jordanFlow_bound (N.modeEnd q d (b.μ i)) ρ k (h i) (upper i i.property)
  let C := ∑ i, D i
  have cp : 0 < C := by
    obtain ⟨i,hi,_⟩ := ex
    exact Finset.sum_pos (fun j _ => dp j) ⟨⟨i,hi⟩,Finset.mem_univ _⟩
  refine ⟨k,C,cp,upper,attain,?_⟩
  intro i hi t ht x
  have dc : D ⟨i,hi⟩ ≤ C := Finset.single_le_sum (fun j _ => (dp j).le) (Finset.mem_univ _)
  exact (bound ⟨i,hi⟩ t ht x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right dc (by positivity)) (norm_nonneg _))

end SpatialRDAttractor.Entry

