module

public import SpatialRelaxation.EulerFirstProduct

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

private theorem sum_pair_limit {X I : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype I]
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
    {h : ℕ → ℝ} {H T M : ℝ} {q d : S → ℝ}

theorem euler_first_limit (hq : N.Balanced q) (hd : ∀ i, 0 < d i)
    (p : ∀ j, EulerPath U N q d (h j) H) (ht : Tendsto h atTop (𝓝 0))
    (hh : ∀ j, h j ≤ 1) {v : ℝ × (Fin n → ℝ) → S → ℝ} (mv : Measurable v)
    (cv : ∀ᵐ z ∂cylMeasure U T, Tendsto (fun j => (p j).profile z) atTop (𝓝 (v z)))
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (a : ℝ → (Fin n → ℝ) → Fin n → ℝ) (ca : Continuous (Function.uncurry a))
    (b : ∀ t ≥ (0:ℝ), ∀ x k, |a t x k| ≤ M)
    (y : S → Fin n → Lp ℝ 2 (cylMeasure U T))
    (weak : ∀ i k (x : Lp ℝ 2 (cylMeasure U T)),
      Tendsto (fun j => ∫ z, (p j).rootField i z k * x z ∂cylMeasure U T)
        atTop (𝓝 (∫ z, y i k z * x z ∂cylMeasure U T))) :
    Tendsto (fun j => ∫ t in Ico (0:ℝ) T, ∫ x,
      eulerFirst d φ ((p j).g ⌊t/h j⌋₊) (a ((⌊t/h j⌋₊:ℝ)*h j)) x ∂domainMeasure U) atTop
      (𝓝 (∫ z, ∑ k, ∑ i, y i k z * (d i * 2 * √(v z i) * a z.1 z.2 k *
        fderiv ℝ φ (v z) (Pi.single i 1)) ∂cylMeasure U T)) := by
  let F := fun k i j (z : ℝ × (Fin n → ℝ)) =>
    (p j).rootField i z k * (d i * 2 * √((p j).profile z i+h j) *
      a ((⌊z.1/h j⌋₊:ℝ)*h j) z.2 k * fderiv ℝ φ ((p j).profile z) (Pi.single i 1))
  let G := fun k i z => y i k z * (d i * 2 * √(v z i) * a z.1 z.2 k *
    fderiv ℝ φ (v z) (Pi.single i 1))
  have r := sum_pair_limit (μ := cylMeasure U T)
    (fun k j z => ∑ i, F k i j z) (fun k z => ∑ i, G k i z)
    (fun k => sum_pair_limit (F k) (G k) fun i =>
      euler_first_product hq hd p ht hh mv cv sm kg k i a ca b (y i k) (weak i k))
  refine r.2.2.congr' (Eventually.of_forall fun j => ?_)
  let f := fun z : ℝ × (Fin n → ℝ) =>
    eulerFirst d φ ((p j).g ⌊z.1/h j⌋₊) (a ((⌊z.1/h j⌋₊:ℝ)*h j)) z.2
  have e : f =ᵐ[cylMeasure U T] fun z => ∑ k, ∑ i, F k i j z :=
    (p j).first_root φ (fun m => a (m*h j)) T
  exact (integral_congr_ae e.symm).trans (integral_prod f ((r.1 j).congr e.symm))

end SpatialRDAttractor.Entry
