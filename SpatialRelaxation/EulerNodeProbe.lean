module

public import SpatialRelaxation.EulerNode
public import SpatialRelaxation.EulerSegmentChain

@[expose] public section
open MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {X S : Type*} [MeasurableSpace X] [Fintype S] [DecidableEq S]
    {μ : Measure X} {φ : (S → ℝ) → ℝ}

noncomputable def nodeProbe (φ : (S → ℝ) → ℝ) (v : ℕ → X → S → ℝ)
    (a : ℕ → X → ℝ) (i : S) (j : ℕ) (x : X) :=
  a j x * eulerSeg φ (v j x) (v (j+1) x) i

omit [MeasurableSpace X] in
theorem node_probe_bound (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ))
    {M : ℝ} (mp : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (v : ℕ → X → S → ℝ) (a : ℕ → X → ℝ),
      (∀ j x, |a j x| ≤ M) → ∀ i j x, |nodeProbe φ v a i j x| ≤ B := by
  obtain ⟨C,cp,hc⟩ := euler_seg_bound sm kg
  refine ⟨M*C,mul_nonneg mp cp.le,?_⟩
  intro v a ha i j x
  unfold nodeProbe
  rw [abs_mul]
  exact mul_le_mul (ha j x) (hc _ _ _) (abs_nonneg _) mp

theorem node_probe_error (sm : ContDiff ℝ ∞ φ)
    (v : ℕ → X → S → ℝ) (a : ℕ → X → ℝ) (m : ℕ) (off : ∀ x, a m x = 0)
    (F : S → ℝ) {B : ℝ} :
    let b := nodeProbe φ v a
    let L := fun i x => v 0 x i * b i 0 x +
      ∑ j ∈ Finset.range m, v (j+1) x i * (b i (j+1) x - b i j x)
    (∀ i, Integrable (L i) μ) →
    (∀ i, |(∫ x, L i x ∂μ) + F i| ≤ B) →
    |(∫ x, φ (v 0 x)*a 0 x + ∑ j ∈ Finset.range m,
      φ (v (j+1) x)*(a (j+1) x - a j x) ∂μ) + ∑ i, F i| ≤ Fintype.card S * B := by
  intro b L il err
  have h (x : X) : (∑ i, L i x) = φ (v 0 x)*a 0 x +
      ∑ j ∈ Finset.range m, φ (v (j+1) x)*(a (j+1) x - a j x) :=
    euler_node_chain (fun j => v j x) (fun j => a j x) φ (eulerSeg φ)
      (euler_seg_chain sm) m (off x)
  simp_rw [← h]
  rw [integral_finsetSum _ (fun i _ => il i),← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => err i)

end SpatialRDAttractor.Entry
