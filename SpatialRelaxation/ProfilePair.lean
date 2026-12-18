module

public import SpatialRelaxation.ProfileShape

@[expose] public section

open MeasureTheory Set
namespace SpatialRDAttractor.Entry.NeumannBasis

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] (b : NeumannBasis U)

/-- The constant mode uses the same orientation in the synthesis and in
the analysis map. Its normal component pairs to zero by compatibility. -/
theorem shape_pair (N : Network S E) (q : S → ℝ) (j : b.ι) (y v : S → ℝ)
    (compatible : j = b.zero → N.meanMode q y) :
    (∑ i, b.shapeSign j * y i * v i) = ∑ i, y i * b.coordinateMap N q j v i := by
  classical
  by_cases h : j = b.zero
  · subst j
    have eq := compatible rfl _ (N.meanProjection_normal q v)
    simp only [Pi.sub_apply,mul_comm _ (y _),mul_sub,Finset.sum_sub_distrib] at eq
    rw [b.coordinate_zero]
    simp only [shapeSign,ite_true,Pi.smul_apply,smul_eq_mul,mul_assoc,
      mul_left_comm _ b.orientation,← Finset.mul_sum]
    rw [sub_eq_zero.mp eq]
  rw [b.coordinate_other N q h]
  simp [shapeSign,h]

theorem synthesis_pair_compatible (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (N : Network S E) (q : S → ℝ)
    (s : Finset b.ι) (Y : b.ι → S → ℝ) (compatible : b.zero ∈ s → N.meanMode q (Y b.zero))
    (v : (Fin n → ℝ) → S → ℝ) (iv : ∀ i, Integrable (fun x => v x i) (domainMeasure U)) :
    (∀ i, Integrable (fun x => b.synthesis s Y x i * v x i) (domainMeasure U)) ∧
    (∑ i, ∫ x, b.synthesis s Y x i * v x i ∂domainMeasure U) =
      ∑ j ∈ s, ∑ i, Y j i * b.coordinateMap N q j
        (fun k => ∫ x, b.e j x * v x k ∂domainMeasure U) i := by
  have term (j i) : Integrable (fun x => b.e j x * v x i) (domainMeasure U) := by
    obtain ⟨L,_,he⟩ := b.bounded op bd ne lip j
    exact (iv i).bdd_mul (Lp.memLp (b.e j)).aestronglyMeasurable (c := L)
      (he.mono fun x hx => by rwa [Real.norm_eq_abs])
  have eq (x i) : b.synthesis s Y x i * v x i =
      ∑ j ∈ s, b.shapeSign j * Y j i * (b.e j x * v x i) := by
    rw [synthesis,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [eq]
  constructor
  · exact fun i => integrable_finsetSum _ fun j _ => (term j i).const_mul _
  have proj (i) : (∫ x, ∑ j ∈ s, b.shapeSign j * Y j i * (b.e j x * v x i) ∂domainMeasure U) =
      ∑ j ∈ s, b.shapeSign j * Y j i * (∫ x, b.e j x * v x i ∂domainMeasure U) := by
    rw [integral_finsetSum _ (fun j _ => (term j i).const_mul (b.shapeSign j * Y j i))]
    simp only [integral_const_mul]
  simp_rw [proj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => b.shape_pair N q j (Y j)
    (fun k => ∫ x, b.e j x * v x k ∂domainMeasure U) ?_
  rintro rfl
  exact compatible hj

end SpatialRDAttractor.Entry.NeumannBasis
