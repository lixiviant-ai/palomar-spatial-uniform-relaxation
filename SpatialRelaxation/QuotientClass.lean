module

public import SpatialRelaxation.SharpSeed

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry.NeumannBasis
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    (b : NeumannBasis U) {N : Network S E} {q : S → ℝ}

/-- Correcting the constant term of the square root restores the exact
class constraint for both the mean block and positive frequencies. -/
theorem offset_class (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hq : N.Balanced q) (j : b.ι) (x : S → ℝ)
    (compat : b.μ j = 0 → N.meanMode q x) (a : ℝ) (r : S → ℝ)
    (eq : ∀ i, (√(q i)+r i)^2+2*(√(q i)+r i)*a*x i*(∫ z, b.e j z ∂domainMeasure U)
      +(a*x i)^2 = q i+2*√(q i)*a*x i*(∫ z, b.e j z ∂domainMeasure U)) :
    N.SameClass (fun i => ∫ z, (√(q i)+(r+(a*b.e j z) • x) i)^2 ∂domainMeasure U) q := by
  let _ := domainProbability op bd ne
  let c := 2*a*(∫ z, b.e j z ∂domainMeasure U)
  have hm : N.meanMode q (c • x) := by
    by_cases h : j = b.zero
    · exact N.meanMode_smul (compat (h.symm ▸ b.freq_zero)) _
    intro w _
    simp [c,(b.others j h).2]
  have norm : (∫ z, (b.e j z)^2 ∂domainMeasure U) = 1 := by
    rw [← domainL2_norm_sq,b.e.orthonormal.norm_eq_one,one_pow]
  have avg : (fun i => ∫ z, (√(q i)+(r+(a*b.e j z) • x) i)^2 ∂domainMeasure U) =
      fun i => q i + √(q i)*(c • x) i := by
    funext i
    let A := (√(q i)+r i)^2
    let B := 2*(√(q i)+r i)*a*x i
    let C := (a*x i)^2
    have expand (z) : (√(q i)+(r+(a*b.e j z) • x) i)^2 =
        A+B*b.e j z+C*(b.e j z)^2 := by
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,A,B,C]
      ring
    have ie := (Lp.memLp (b.e j)).integrable (by norm_num)
    have iA : Integrable (fun _ => A) (domainMeasure U) := integrable_const _
    have iB := ie.const_mul B
    have iC := (Lp.memLp (b.e j)).integrable_sq.const_mul C
    simp_rw [expand]
    have iAB : Integrable (fun z => A+B*b.e j z) (domainMeasure U) := iA.add iB
    rw [integral_add iAB iC,integral_add iA iB,integral_const_mul,integral_const_mul,
      integral_const,probReal_univ,one_smul,norm,mul_one]
    unfold A B C c
    rw [eq i,Pi.smul_apply,smul_eq_mul]
    ring
  rw [avg]
  exact (N.meanMode_iff_sameClass hq _).mp hm

end SpatialRDAttractor.Entry.NeumannBasis

