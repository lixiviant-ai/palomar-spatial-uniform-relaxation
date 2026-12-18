module

public import SpatialRelaxation.TensorRootField
public import SpatialRelaxation.EulerGradient

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {H lo hi R T : ℝ} {q : S → ℝ} {φ : (S → ℝ) → ℝ}
    {τ h : ℕ → ℝ} {u : (Fin n → ℝ) → S → ℝ}

variable [IsProbabilityMeasure (domainMeasure U)]
theorem tensor_strong (hq : N.Balanced q) (lp : 0 < lo)
    (p : ∀ j, TensorPath U N q lo hi R (h j) H) (ht : Tendsto h atTop (𝓝 0))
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
  have en (j) := (p j).cyl_energy hq lp T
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
theorem tensor_gradient (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hq : N.Balanced q) (lp : 0 < lo)
    (p : ∀ j, TensorPath U N q lo hi R (h j) H) (ht : Tendsto h atTop (𝓝 0))
    {v : ℝ × (Fin n → ℝ) → S → ℝ}
    (mv : Measurable v) (nv : ∀ z i, 0 ≤ v z i)
    (cv : ∀ᵐ z ∂cylMeasure U T, Tendsto (fun j => (p j).profile z) atTop (𝓝 (v z))) (i : S) :
    ∃ a : Fin n → Lp ℝ 2 (cylMeasure U T),
      (∀ᵐ t ∂volume.restrict (Ico (0:ℝ) T), SobolevGradient (domainMeasure U)
        (fun x => √(v (t,x) i)) (fun x k => a k (t,x))) ∧
      ∀ k (x : Lp ℝ 2 (cylMeasure U T)),
        Tendsto (fun j => ∫ z, (p j).rootField i z k * x z ∂cylMeasure U T)
          atTop (𝓝 (∫ z, a k z * x z ∂cylMeasure U T)) := by
  let f := fun j z => √((p j).profile z i + h j)
  let g := fun j => (p j).rootField i
  obtain ⟨_,mf,mr,lim⟩ := (tensor_strong hq lp p ht mv nv cv).2.2 i
  have ma (j k) := ((p j).rootField_mem hq lp i T k).1
  exact euler_field_limit (f := f) (g := g) (r := fun z => √(v z i)) op bd ne
    mf mr lim ma (fun j k => ((p j).rootField_mem hq lp i T k).2)
    (fun j t => (p j).rootJet_gradient i ⌊t/h j⌋₊)

end SpatialRDAttractor.Entry

