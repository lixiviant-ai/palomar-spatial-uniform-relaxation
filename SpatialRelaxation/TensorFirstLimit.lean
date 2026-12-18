module

public import SpatialRelaxation.TensorFirstProduct
public import SpatialRelaxation.TensorDriftProduct
public import SpatialRelaxation.TensorFirstRoot

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

private theorem tensor_sum_pair_limit {X I : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype I]
    (f : I → ℕ → X → ℝ) (g : I → X → ℝ)
    (h : ∀ i, (∀ j, Integrable (f i j) μ) ∧ Integrable (g i) μ ∧
      Tendsto (fun j => ∫ z, f i j z ∂μ) atTop (𝓝 (∫ z, g i z ∂μ))) :
    (∀ j, Integrable (fun z => ∑ i, f i j z) μ) ∧
      Integrable (fun z => ∑ i, g i z) μ ∧
      Tendsto (fun j => ∫ z, ∑ i, f i j z ∂μ) atTop (𝓝 (∫ z, ∑ i, g i z ∂μ)) := by
  have a (j) (i : I) (_ : i ∈ Finset.univ) := (h i).1 j
  have b (i : I) (_ : i ∈ Finset.univ) := (h i).2.1
  refine ⟨fun j => integrable_finsetSum _ (a j),integrable_finsetSum _ b,?_⟩
  rw [integral_finsetSum _ b]
  refine (tendsto_finsetSum Finset.univ (fun i _ => (h i).2.2)).congr'
    (Eventually.of_forall fun j => ?_)
  exact (integral_finsetSum _ (a j)).symm

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {h : ℕ → ℝ} {H T M : ℝ} {q : S → ℝ} {lo hi Z : ℝ}

theorem tensor_first_limit (hq : N.Balanced q) (lp : 0 < lo)
    (p : ∀ j, TensorPath U N q lo hi Z (h j) H) (ht : Tendsto h atTop (𝓝 0))
    (hh : ∀ j, h j ≤ 1) {v : ℝ × (Fin n → ℝ) → S → ℝ} (mv : Measurable v)
    (cv : ∀ᵐ z ∂cylMeasure U T, Tendsto (fun j => (p j).profile z) atTop (𝓝 (v z)))
    (A : ℝ × (Fin n → ℝ) → S → Fin n → Fin n → ℝ) (ma : Measurable A)
    (ell : ∀ᵐ z ∂cylMeasure U T, Elliptic lo hi (A z))
    (caA : ∀ᵐ z ∂cylMeasure U T,
      Tendsto (fun j => ((p j).C ⌊z.1/h j⌋₊).A z.2) atTop (𝓝 (A z)))
    (d : ℝ × (Fin n → ℝ) → Fin n → ℝ) (md : Measurable d)
    (cd : ∀ᵐ z ∂cylMeasure U T,
      Tendsto (fun j => ((p j).C ⌊z.1/h j⌋₊).b z.2) atTop (𝓝 (d z)))
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (a : ℝ → (Fin n → ℝ) → Fin n → ℝ) (ca : Continuous (Function.uncurry a))
    (b : ∀ t ≥ (0:ℝ), ∀ x k, |a t x k| ≤ M)
    (y : S → Fin n → Lp ℝ 2 (cylMeasure U T))
    (weak : ∀ i k (x : Lp ℝ 2 (cylMeasure U T)),
      Tendsto (fun j => ∫ z, (p j).rootField i z k * x z ∂cylMeasure U T)
        atTop (𝓝 (∫ z, y i k z * x z ∂cylMeasure U T))) :
    Tendsto (fun j => ∫ t in Ico (0:ℝ) T, ∫ x,
      tensorFirstPart ((p j).C ⌊t/h j⌋₊) φ ((p j).g ⌊t/h j⌋₊) (a ((⌊t/h j⌋₊:ℝ)*h j)) x
        ∂domainMeasure U) atTop
      (𝓝 (∫ z, (∑ k, ∑ i, ∑ l, y i l z * (A z i k l * 2 * √(v z i) * a z.1 z.2 k *
        fderiv ℝ φ (v z) (Pi.single i 1))) - ∑ k, d z k * a z.1 z.2 k * φ (v z)
          ∂cylMeasure U T)) := by
  let F := fun k i l j (z : ℝ × (Fin n → ℝ)) =>
    (p j).rootField i z l * (((p j).C ⌊z.1/h j⌋₊).A z.2 i k l * 2 * √((p j).profile z i+h j) *
      a ((⌊z.1/h j⌋₊:ℝ)*h j) z.2 k * fderiv ℝ φ ((p j).profile z) (Pi.single i 1))
  let G := fun k i l z => y i l z * (A z i k l * 2 * √(v z i) * a z.1 z.2 k *
    fderiv ℝ φ (v z) (Pi.single i 1))
  let L := fun k j (z : ℝ × (Fin n → ℝ)) =>
    ((p j).C ⌊z.1/h j⌋₊).b z.2 k * a ((⌊z.1/h j⌋₊:ℝ)*h j) z.2 k * φ ((p j).profile z)
  let D := fun k z => d z k * a z.1 z.2 k * φ (v z)
  have r := tensor_sum_pair_limit (μ := cylMeasure U T)
    (fun k j z => ∑ i, ∑ l, F k i l j z) (fun k z => ∑ i, ∑ l, G k i l z)
    (fun k => tensor_sum_pair_limit (fun i j z => ∑ l, F k i l j z)
      (fun i z => ∑ l, G k i l z) fun i =>
      tensor_sum_pair_limit (F k i) (G k i) fun l =>
        tensor_first_product hq lp p ht hh mv cv A ma ell caA sm kg k l i a ca b (y i l) (weak i l))
  have s := tensor_sum_pair_limit (μ := cylMeasure U T) L D fun k =>
    tensor_drift_product p ht mv cv d md cd sm kg k a ca b
  rw [integral_sub r.2.1 s.2.1]
  refine (r.2.2.sub s.2.2).congr' (Eventually.of_forall fun j => ?_)
  let f := fun z : ℝ × (Fin n → ℝ) =>
    tensorFirstPart ((p j).C ⌊z.1/h j⌋₊) φ ((p j).g ⌊z.1/h j⌋₊) (a ((⌊z.1/h j⌋₊:ℝ)*h j)) z.2
  have e : f =ᵐ[cylMeasure U T] fun z => (∑ k, ∑ i, ∑ l, F k i l j z) - ∑ k, L k j z :=
    tensor_first_root (p j) φ (fun m => a (m*h j)) T
  exact (integral_sub (r.1 j) (s.1 j)).symm.trans ((integral_congr_ae e.symm).trans
    (integral_prod f (((r.1 j).sub (s.1 j)).congr e.symm)))

end SpatialRDAttractor.Entry
