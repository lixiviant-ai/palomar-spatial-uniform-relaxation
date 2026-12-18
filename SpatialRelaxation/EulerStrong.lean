module

public import SpatialRelaxation.EulerL1
public import SpatialRelaxation.EulerEntropyLimit
public import SpatialRelaxation.EulerRootLimit
public import SpatialRelaxation.EulerApproximation

@[expose] public section
open MeasureTheory Set Real Filter Topology
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {h : ℕ → ℝ} {H T : ℝ} {q d : S → ℝ}

theorem euler_strong (hq : N.Balanced q) (hd : ∀ i, 0 < d i)
    (p : ∀ j, EulerPath U N q d (h j) H) (ht : Tendsto h atTop (𝓝 0))
    {v : ℝ × (Fin n → ℝ) → S → ℝ}
    (mv : Measurable v) (nv : ∀ z i, 0 ≤ v z i)
    (cv : ∀ᵐ z ∂cylMeasure U T, Tendsto (fun j => (p j).profile z) atTop (𝓝 (v z))) :
    Integrable (fun z => entropy q (v z)) (cylMeasure U T) ∧
    (∫ z, entropy q (v z) ∂cylMeasure U T) ≤ (∫ _t in Ico (0:ℝ) T, H) ∧
    ∀ i, Tendsto (fun j => ∫ z, |(p j).profile z i-v z i| ∂cylMeasure U T) atTop (𝓝 0) ∧
      (∀ j, MemLp (fun z => √((p j).profile z i+h j)) 2 (cylMeasure U T)) ∧
      MemLp (fun z => √(v z i)) 2 (cylMeasure U T) ∧
      Tendsto (fun j => ∫ z, (√((p j).profile z i+h j)-√(v z i))^2 ∂cylMeasure U T)
        atTop (𝓝 0) := by
  have mu (j) : Measurable (p j).profile := (p j).slice_measurable
  have nn (j) := (p j).cyl_nn T
  have en (j) := (p j).cyl_energy hq hd T
  have pos := ae_of_all (cylMeasure U T) nv
  obtain ⟨iv,bv⟩ := euler_entropy_limit hq.1 mu nn (fun j => (en j).1)
    (fun j => (en j).2) mv pos cv
  refine ⟨iv,bv,fun i => ?_⟩
  have l := euler_l1 hq.1 mu nn (fun j => (en j).1) (fun j => (en j).2) mv pos iv bv cv i
  refine ⟨l,?_⟩
  exact euler_root_limit (u := fun j z => (p j).profile z i) (v := fun z => v z i)
    (fun j => (p j).tp.le) ht (fun j => (nn j).mono fun _ hx => hx i)
    (pos.mono fun _ hx => hx i)
    (fun j => entropy_integrable_coord hq.1 (mu j).aemeasurable (nn j) (en j).1 i)
    (entropy_integrable_coord hq.1 mv.aemeasurable pos iv i) l
end SpatialRDAttractor.Entry
