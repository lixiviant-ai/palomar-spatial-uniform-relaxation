module

public import SpatialRelaxation.QuotientSharp
public import SpatialRelaxation.JordanBootstrap

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {μ l ρ : ℝ}
    {b : NeumannBasis U} {s : Finset b.ι} {k : ℕ}

/-- The first positive frequency does not depend on the basis used to
compute the spatial quotient or the spectral band. -/
theorem first_frequency_eq [IsProbabilityMeasure (domainMeasure U)]
    {b' : NeumannBasis U} {j : b.ι} {j' : b'.ι}
    (p : 0 < b.μ j) (h : ∀ i, i ≠ b.zero → b.μ j ≤ b.μ i)
    (p' : 0 < b'.μ j') (h' : ∀ i, i ≠ b'.zero → b'.μ j' ≤ b'.μ i) :
    b.μ j = b'.μ j' := by
  have a := b.sharp_poincare h (b'.gradient j')
  have c := b'.sharp_poincare h' (b.gradient j)
  rw [(b'.sharp_attained p').1,mul_one,(b'.sharp_attained p').2] at a
  rw [(b.sharp_attained p).1,mul_one,(b.sharp_attained p).2] at c
  exact le_antisymm a c

theorem rayleigh_block (hd : ∀ i, 0 < d i)
    (high : ∀ i, i ≠ b.zero → μ ≤ b.μ i)
    (mean : ∀ x, N.meanMode q x → l * (∑ i, x i^2) ≤ ∑ i, x i * N.gramOp q x i)
    (ray : ∀ x, l * (∑ i, x i^2) ≤ (∑ i, x i * N.gramOp q x i) + 2*μ*(∑ i, d i*x i^2))
    (j : b.ι) (x : S → ℝ) (hx : b.μ j = 0 → N.meanMode q x) :
    l * (∑ i, x i^2) ≤ (∑ i, x i * N.gramOp q x i) + 2*b.μ j*(∑ i, d i*x i^2) := by
  by_cases eq : j = b.zero
  · subst j
    rw [b.freq_zero,mul_zero,zero_mul,add_zero]
    exact mean x (hx b.freq_zero)
  exact (ray x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (high j eq) (by norm_num))
    (Finset.sum_nonneg fun i _ => mul_nonneg (hd i).le (sq_nonneg _))))

/-- Taking real and imaginary parts gives the static lower estimate
for every complex eigenvalue, without a reversibility hypothesis. -/
theorem rayleigh_spectrum (hq : N.Balanced q)
    (bound : ∀ x, (μ = 0 → N.meanMode q x) →
      l * (∑ i, x i^2) ≤ (∑ i, x i * N.gramOp q x i) + 2*μ*(∑ i, d i*x i^2))
    {c : ℂ} (hc : c ∈ N.modeSpectrum q d μ) : l ≤ 2*(-c.re) := by
  obtain ⟨z,ev,compat⟩ := hc
  let x := fun i => (z i).re
  let y := fun i => (z i).im
  have nz : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    apply ev.2
    funext i
    exact Complex.ext (congrFun h.1 i) (congrFun h.2 i)
  have pair : N.blockEigen q d μ c.re c.im x y := by
    have eq := Module.End.mem_eigenspace_iff.mp ev.1
    refine ⟨nz,?_,?_⟩
    · intro i
      unfold x y
      rw [← N.complexBlock_real,eq,Pi.smul_apply,smul_eq_mul,Complex.mul_re]
    intro i
    unfold x y
    rw [← N.complexBlock_imaginary,eq,Pi.smul_apply,smul_eq_mul,Complex.mul_im,add_comm]
  have pos : 0 < ∑ i, (x i^2+y i^2) := by
    apply Finset.sum_pos' (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    rcases nz with h|h
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact ⟨i,Finset.mem_univ _,add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi) (sq_nonneg _)⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨i,Finset.mem_univ _,add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)⟩
  apply le_of_mul_le_mul_right _ pos
  rw [N.blockEigen_energy hq pair]
  simp only [mul_add,Finset.sum_add_distrib]
  linarith only [bound x (fun h => (compat h).1),bound y (fun h => (compat h).2)]

end SpatialRDAttractor.Entry

