module

public import SpatialRelaxation.EulerGraphWeak
public import SpatialRelaxation.EulerGraphConvex
public import SpatialRelaxation.EulerGraphClosed
public import SpatialRelaxation.EulerJetBound

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)] {T : ℝ}

theorem euler_jet_extract (v : ℕ → CylJet U T) {B : ℝ}
    (bd : ∀ j i, ‖v j (some i)‖^2 ≤ B) {f : Lp ℝ 2 (cylMeasure U T)}
    (lim : Tendsto (fun j => v j none) atTop (𝓝 f)) (mem : ∀ j, v j ∈ cylGraph U T) :
    ∃ (w : CylJet U T) (σ : ℕ → ℕ), w ∈ cylGraph U T ∧ w none = f ∧ StrictMono σ ∧
      ∀ (i : Option (Fin n)) (x : Lp ℝ 2 (cylMeasure U T)),
        Tendsto (fun j => inner ℝ (v (σ j) i) x) atTop (𝓝 (inner ℝ (w i) x)) := by
  obtain ⟨_,b⟩ := euler_jet_bound v bd lim
  obtain ⟨w,σ,_,inc,weak,c⟩ := euler_jet_weak v b
  have m := euler_mazur (fun j => v (σ j)) w weak (cylGraph U T)
    (cylGraph_convex U T) (cylGraph_closed U T) (fun j => mem _)
  exact ⟨w,σ,m,euler_jet_unique (fun j => v (σ j)) w (lim.comp inc.tendsto_atTop)
    (c none),inc,c⟩

theorem euler_jet_convergence (v : ℕ → CylJet U T) {B : ℝ}
    (bd : ∀ j i, ‖v j (some i)‖^2 ≤ B) {f : Lp ℝ 2 (cylMeasure U T)}
    (lim : Tendsto (fun j => v j none) atTop (𝓝 f)) (mem : ∀ j, v j ∈ cylGraph U T)
    (unique : ∀ w y : CylJet U T, w ∈ cylGraph U T → y ∈ cylGraph U T → w none = y none → w = y) :
    ∃ w : CylJet U T, w ∈ cylGraph U T ∧ w none = f ∧
      ∀ (i : Option (Fin n)) (x : Lp ℝ 2 (cylMeasure U T)),
        Tendsto (fun j => inner ℝ (v j i) x) atTop (𝓝 (inner ℝ (w i) x)) := by
  obtain ⟨w,_,mw,ew,_⟩ := euler_jet_extract v bd lim mem
  refine ⟨w,mw,ew,?_⟩
  intro i x s hs
  by_contra bad
  have freq : ∃ᶠ j in atTop, inner ℝ (v j i) x ∉ s := by
    intro h
    exact bad (h.mono fun _ a => not_not.mp a)
  choose r ge out using frequently_atTop.mp freq
  have tr : Tendsto r atTop atTop := tendsto_atTop_mono ge tendsto_id
  obtain ⟨y,σ,my,ey,_,cy⟩ := euler_jet_extract (fun j => v (r j))
    (fun j => bd _) (lim.comp tr) (fun j => mem _)
  have e := unique y w my mw (ey.trans ew.symm)
  subst y
  have near : ∀ᶠ y in 𝓝 (inner ℝ (w i) x), y ∈ s := hs
  obtain ⟨j,hj⟩ := ((cy i x).eventually near).exists
  exact out (σ j) hj

end SpatialRDAttractor.Entry
