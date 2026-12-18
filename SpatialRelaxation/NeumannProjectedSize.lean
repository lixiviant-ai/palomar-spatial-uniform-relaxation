module

public import SpatialRelaxation.NeumannSize
public import SpatialRelaxation.NeumannOrient

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S]
    {q : S → ℝ} {χ : (S → ℝ) → ℝ}

/-- The oriented compatibility projection preserves the orders of all
three coefficient estimates, including the two approximation errors. -/
theorem projected_mode_size (N : Network S E) (op : IsOpen U) (bd : Bornology.IsBounded U)
    (ne : U.Nonempty) (lip : LipschitzBoundary U) (hq : ∀ i, 0 < q i) (sc : ContDiff ℝ ∞ χ)
    (kc : HasCompactSupport χ) (hc : χ =ᶠ[𝓝 q] 1) (bounds : ∀ z, χ z ∈ Icc (0:ℝ) 1)
    (b : NeumannBasis U) (j : b.ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : (Fin n → ℝ) → S → ℝ, AEMeasurable u (domainMeasure U) →
      (∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i) →
      Integrable (fun x => entropy q (u x)) (domainMeasure U) → ∀ i,
        let H := ∫ x, entropy q (u x) ∂domainMeasure U
        let y := b.coordinateMap N q j (modeVector b j q χ u) i
        |y| ≤ C*√H ∧
        |y - b.coordinateMap N q j (fun k =>
          2*(∫ x, b.e j x * (√(u x k)-√(q k)) ∂domainMeasure U)) i| ≤ C*H ∧
        |y - b.coordinateMap N q j (fun k =>
          ∫ x, b.e j x * ((u x k-q k)/√(q k)) ∂domainMeasure U) i| ≤ C*H := by
  obtain ⟨A,ap,size⟩ := mode_size op bd ne lip hq sc kc hc bounds b j
  let P := b.coordinateMap N q j
  obtain ⟨D,dp,cost⟩ := linear_cost P (fun _ => A) (fun _ => ap)
  let C := (∑ i, D i) + 1
  have cp : 0 < C := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => (dp i).le) one_pos
  have bound (v : S → ℝ) (r : ℝ) (rp : 0 ≤ r) (h : ∀ k, |v k| ≤ A*r) (i) :
      |P v i| ≤ C*r := by
    have d : D i ≤ ∑ k, D k :=
      Finset.single_le_sum (f := D) (fun k _ => (dp k).le) (Finset.mem_univ i)
    exact (cost v r h i).trans
      (mul_le_mul_of_nonneg_right (d.trans (le_add_of_nonneg_right zero_le_one)) rp)
  refine ⟨C,cp,?_⟩
  intro u mu nn ih i H y
  have hp : 0 ≤ H := integral_nonneg_of_ae (nn.mono fun x hx =>
    Finset.sum_nonneg fun k _ => rel_nonneg (hx k) (hq k))
  have raw := size u mu nn ih
  have err (w : S → ℝ) (h : ∀ k, |modeVector b j q χ u k - w k| ≤ A*H) :
      |y - P w i| ≤ C*H := by
    have e := bound (modeVector b j q χ u - w) H hp h i
    rwa [map_sub,Pi.sub_apply] at e
  exact ⟨bound _ _ (sqrt_nonneg _) (fun k => (raw k).1) i,
    err _ (fun k => (raw k).2.1),err _ (fun k => (raw k).2.2)⟩

end SpatialRDAttractor.Entry
