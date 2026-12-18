module

public import SpatialRelaxation.EulerLift
public import SpatialRelaxation.EulerPack
public import SpatialRelaxation.EulerGraphUnique
public import SpatialRelaxation.EulerRootField
public import SpatialRelaxation.EulerStrong
public import SpatialRelaxation.RellichWeak

@[expose] public section
open MeasureTheory Set Real Filter Topology
namespace SpatialRDAttractor.Entry

private theorem strong_toLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : ℕ → X → ℝ} {v : X → ℝ} (m : ∀ j, MemLp (u j) 2 μ) (mv : MemLp v 2 μ)
    (lim : Tendsto (fun j => ∫ x, (u j x-v x)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => (m j).toLp (u j)) atTop (𝓝 (mv.toLp v)) := by
  have h : Tendsto (fun j => ‖(m j).toLp (u j) - mv.toLp v‖^2) atTop (𝓝 0) := by
    refine lim.congr' (Eventually.of_forall fun j => ?_)
    change _ = ‖(m j).toLp (u j) - mv.toLp v‖^2
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    have e := (Lp.coeFn_sub ((m j).toLp (u j)) (mv.toLp v)).trans
      ((m j).coeFn_toLp.sub mv.coeFn_toLp)
    filter_upwards [e] with x hx
    simp only [Real.inner_apply,hx,Pi.sub_apply,sq]
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [dist_eq_norm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h.sqrt

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {h : ℕ → ℝ} {H T : ℝ} {q d : S → ℝ}

set_option maxHeartbeats 500000 in
theorem euler_field_limit (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    {f : ℕ → ℝ × (Fin n → ℝ) → ℝ} {r : ℝ × (Fin n → ℝ) → ℝ}
    {g : ℕ → ℝ × (Fin n → ℝ) → Fin n → ℝ} {B : ℝ}
    (mf : ∀ j, MemLp (f j) 2 (cylMeasure U T)) (mr : MemLp r 2 (cylMeasure U T))
    (lim : Tendsto (fun j => ∫ z, (f j z-r z)^2 ∂cylMeasure U T) atTop (𝓝 0))
    (ma : ∀ j k, MemLp (fun z => g j z k) 2 (cylMeasure U T))
    (bound : ∀ j k, (∫ z, (g j z k)^2 ∂cylMeasure U T) ≤ B)
    (grad : ∀ j t, SobolevGradient (domainMeasure U) (fun x => f j (t,x))
      (fun x k => g j (t,x) k)) :
    ∃ a : Fin n → Lp ℝ 2 (cylMeasure U T),
      (∀ᵐ t ∂volume.restrict (Ico (0:ℝ) T), SobolevGradient (domainMeasure U)
        (fun x => r (t,x)) (fun x k => a k (t,x))) ∧
      ∀ k (x : Lp ℝ 2 (cylMeasure U T)),
        Tendsto (fun j => ∫ z, g j z k * x z ∂cylMeasure U T)
          atTop (𝓝 (∫ z, a k z * x z ∂cylMeasure U T)) := by
  choose w mem val deriv using fun j => euler_pack (f := f j) (a := g j)
    (mf j) (ma j) (grad j)
  have b (j k) : ‖w j (some k)‖^2 ≤ B := by
    rw [deriv,rellich_norm_sq]
    exact bound j k
  have c : Tendsto (fun j => w j none) atTop (𝓝 (mr.toLp _)) := by
    simp_rw [val]
    exact strong_toLp mf mr lim
  obtain ⟨y,my,eq,weak⟩ := euler_jet_convergence w b c mem
    (fun _ _ r s => cylGraph_unique op bd ne r s)
  have e : y none =ᵐ[cylMeasure U T] r := by
    rw [eq]
    exact mr.coeFn_toLp
  refine ⟨fun k => y (some k),euler_unpack y my e,?_⟩
  intro k x
  have a := weak (some k) x
  simp only [L2.inner_def,Real.inner_apply] at a
  refine a.congr' (Eventually.of_forall fun j => ?_)
  change (∫ z, w j (some k) z * x z ∂cylMeasure U T) = _
  rw [deriv]
  apply integral_congr_ae
  filter_upwards [(ma j k).coeFn_toLp] with z hz
  rw [hz]

/-- Weak convergence of the gradients of the shifted square roots holds
along the same sequence as the concentrations, for every component. -/
theorem euler_gradient (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hq : N.Balanced q) (hd : ∀ i, 0 < d i)
    (p : ∀ j, EulerPath U N q d (h j) H) (ht : Tendsto h atTop (𝓝 0))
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
  obtain ⟨_,mf,mr,lim⟩ := (euler_strong hq hd p ht mv nv cv).2.2 i
  have ma (j k) := ((p j).rootField_mem hq hd i T k).1
  exact euler_field_limit (f := f) (g := g) (r := fun z => √(v z i)) op bd ne
    mf mr lim ma (fun j k => ((p j).rootField_mem hq hd i T k).2)
    (fun j t => (p j).rootJet_gradient i ⌊t/h j⌋₊)

end SpatialRDAttractor.Entry
