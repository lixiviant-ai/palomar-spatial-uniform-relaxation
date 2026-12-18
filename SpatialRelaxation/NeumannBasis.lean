module

public import SpatialRelaxation.RellichSmooth
public import SpatialRelaxation.NeumannAdditive
public import SpatialRelaxation.NeumannConstant
public import SpatialRelaxation.NeumannFormDense
public import SpatialRelaxation.NeumannFormInner

@[expose] public section
open MeasureTheory Set Filter
open scoped InnerProduct
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}

/-- The form representatives retain the gradients. Indexing by finite
sublevel sets avoids any choice of order within repeated eigenvalues. -/
structure NeumannBasis (U : Set (Fin n → ℝ)) where
  ι : Type
  e : HilbertBasis ι ℝ (DomainL2 U)
  μ : ι → ℝ
  w : ι → neumannForm U
  nonneg : ∀ i, 0 ≤ μ i
  value : ∀ i, formInclusion U (w i) = e i
  weak : ∀ i v, inner ℝ (w i) v = (1+μ i)*inner ℝ (e i) (formInclusion U v)
  finite : ∀ M : ℝ, {i | μ i ≤ M}.Finite
  zero : ι
  freq_zero : μ zero = 0
  constant : ∃ c : ℝ, |c| = 1 ∧ ⇑(e zero) =ᵐ[domainMeasure U] fun _ => c
  others : ∀ i, i ≠ zero → μ i ≠ 0 ∧ (∫ x, e i x ∂domainMeasure U) = 0

private theorem contract_form (v : neumannForm U) : ‖formInclusion U v‖ ≤ ‖v‖ := by
  have h : 0 ≤ ∫ x, ∑ i, (v.val.snd i x)^2 ∂domainMeasure U :=
    integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact le_of_sq_le_sq (by rw [form_norm_sq v]; exact le_add_of_nonneg_right h) (norm_nonneg v)

private theorem form_resolve (hc : IsCompactOperator (formInclusion U))
    (dense : DenseRange (formInclusion U)) :
    ∃ (ι : Type) (e : HilbertBasis ι ℝ (DomainL2 U)) (μ : ι → ℝ) (w : ι → neumannForm U),
      (∀ i, 0 ≤ μ i) ∧ (∀ i, formInclusion U (w i) = e i) ∧
      (∀ i v, inner ℝ (w i) v = (1+μ i)*inner ℝ (e i) (formInclusion U v)) ∧
      (∀ M : ℝ, {i | μ i ≤ M}.Finite) :=
  neumann_resolve_function (formInclusion U) (map_add (formInclusion U)) (map_zero (formInclusion U)) (formInclusion U).continuous
    hc dense contract_form

theorem neumann_basis (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U) : Nonempty (NeumannBasis U) := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨ι,e,μ,w,h,j,g,m⟩ := form_resolve (neumann_compact op bd conn.nonempty lip) (form_dense U)
  obtain ⟨z,hz,c,o⟩ := neumann_constant op bd conn lip e μ w j g
  exact ⟨⟨ι,e,μ,w,h,j,g,m,z,hz,c,o⟩⟩

namespace NeumannBasis
variable (b : NeumannBasis U)

theorem eigen (i : b.ι) {f : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (h : SobolevGradient (domainMeasure U) f a) :
    (∫ x, ∑ k, (b.w i).val.snd k x * a x k ∂domainMeasure U) =
      b.μ i * (∫ x, b.e i x * f x ∂domainMeasure U) :=
  form_eigen_weak (b.value i) (b.weak i) h

theorem gradient (i : b.ι) : SobolevGradient (domainMeasure U) (b.e i)
    (fun x k => (b.w i).val.snd k x) := by
  rw [← b.value i]
  exact form_gradient _

theorem high_modes (M : ℝ) (s : Finset b.ι) (high : ∀ i ∉ s, M ≤ b.μ i)
    (v : neumannForm U) :
    (∑ i ∈ s, b.μ i * inner ℝ (b.e i) (formInclusion U v)^2) +
      M*(‖formInclusion U v‖^2 - ∑ i ∈ s, inner ℝ (b.e i) (formInclusion U v)^2) ≤
      ∫ x, ∑ k, (v.val.snd k x)^2 ∂domainMeasure U := by
  have h := neumann_high_function (formInclusion U) (map_add (formInclusion U)) (map_zero (formInclusion U))
    (formInclusion U).continuous b.e b.μ b.w b.value b.weak M s high v
  exact h.trans_eq (by rw [form_norm_sq v,add_sub_cancel_left])

end NeumannBasis
end SpatialRDAttractor.Entry

