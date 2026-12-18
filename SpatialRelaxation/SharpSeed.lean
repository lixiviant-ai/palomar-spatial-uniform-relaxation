module

public import SpatialRelaxation.ProfileSquare
public import SpatialRelaxation.NeumannBound
public import SpatialRelaxation.Spectral

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry.NeumannBasis
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    (b : NeumannBasis U) {N : Network S E} {q : S → ℝ}

/-- Single normalized Neumann perturbation in entropy coordinates. -/
noncomputable def seedData (q : S → ℝ) (j : b.ι) (x : S → ℝ) (a : ℝ)
    (z : Fin n → ℝ) (i : S) :=
  q i + √(q i)*(b.e j z * (b.shapeSign j * (a*x i)))

theorem seed_project (hq : N.Balanced q) (j : b.ι) (x : S → ℝ)
    (compat : b.μ j = 0 → N.meanMode q x) (a : ℝ) :
    b.coordinateMap N q j (fun i =>
      ∫ z, b.e j z * ((b.seedData q j x a z i-q i)/√(q i)) ∂domainMeasure U) = a • x := by
  classical
  have eq : (fun i =>
      ∫ z, b.e j z * ((b.seedData q j x a z i-q i)/√(q i)) ∂domainMeasure U) =
      b.shapeSign j • (a • x) := by
    funext i
    have sp := (sqrt_pos.mpr (hq.1 i)).ne'
    simpa only [seedData,add_sub_cancel_left,mul_div_cancel_left₀ _ sp,
      synthesis,Finset.sum_singleton,Pi.smul_apply,smul_eq_mul] using
      b.synthesis_projection {j} (fun _ => a • x) i j (Finset.mem_singleton_self _)
  rw [eq,map_smul]
  by_cases h : j = b.zero
  · subst j
    rw [b.coordinate_zero,N.meanProjection_eq (N.meanMode_smul (compat b.freq_zero) a)]
    rw [show b.shapeSign b.zero = b.orientation by simp [shapeSign],
      smul_smul,← sq,b.orientation_sq,one_smul]
  rw [b.coordinate_other N q h]
  simp [shapeSign,h]

theorem seed_class (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hq : N.Balanced q) (j : b.ι) (x : S → ℝ)
    (compat : b.μ j = 0 → N.meanMode q x) (a : ℝ) :
    N.SameClass (fun i => ∫ z, b.seedData q j x a z i ∂domainMeasure U) q := by
  let _ := domainProbability op bd ne
  let c := (∫ z, b.e j z ∂domainMeasure U) * b.shapeSign j * a
  have hm : N.meanMode q (c • x) := by
    by_cases h : j = b.zero
    · exact N.meanMode_smul (compat (h.symm ▸ b.freq_zero)) _
    intro w _
    simp [c,(b.others j h).2]
  have eq : (fun i => ∫ z, b.seedData q j x a z i ∂domainMeasure U) =
      fun i => q i + √(q i)*(c • x) i := by
    funext i
    have ie := (Lp.memLp (b.e j)).integrable (by norm_num)
    unfold seedData c
    rw [integral_add (integrable_const _) ((ie.mul_const _).const_mul _),
      integral_const_mul,integral_mul_const,integral_const,probReal_univ,one_smul,
      Pi.smul_apply,smul_eq_mul]
    ring
  rw [eq]
  exact (N.meanMode_iff_sameClass hq _).mp hm

end SpatialRDAttractor.Entry.NeumannBasis

