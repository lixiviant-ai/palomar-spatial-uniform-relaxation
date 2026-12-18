module

public import SpatialRelaxation.EulerStrongSq
public import SpatialRelaxation.EulerSegmentDerivative
public import SpatialRelaxation.EulerClmStrong

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {X S : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype S]

structure NodeLimit (μ : Measure X) (v : ℕ → X → S → ℝ) (w : X → S → ℝ) : Prop where
  meas : ∀ j, AEStronglyMeasurable (v j) μ
  target : AEStronglyMeasurable w μ
  bound : ∃ K : ℝ, (∀ j, ∀ᵐ z ∂μ, ‖v j z‖ ≤ K) ∧ ∀ᵐ z ∂μ, ‖w z‖ ≤ K
  limit : ∀ᵐ z ∂μ, Tendsto (fun j => v j z) atTop (𝓝 (w z))

theorem node_limit {v : ℕ → X → S → ℝ} {w : X → S → ℝ} {K : ℝ}
    (mv : ∀ j i, MemLp (fun z => v j z i) 2 μ) (mw : ∀ i, MemLp (fun z => w z i) 2 μ)
    (bv : ∀ j i, ∀ᵐ z ∂μ, |v j z i| ≤ K)
    (cv : ∀ᵐ z ∂μ, Tendsto (fun j => v j z) atTop (𝓝 (w z))) :
    NodeLimit μ v w := by
  have b (j) : ∀ᵐ z ∂μ, ‖v j z‖ ≤ |K| := by
    filter_upwards [ae_all_iff.mpr (bv j)] with z hz
    exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i =>
      (Real.norm_eq_abs _).le.trans ((hz i).trans (le_abs_self _))
  refine ⟨fun j => (aemeasurable_pi_iff.mpr fun i => (mv j i).aemeasurable).aestronglyMeasurable,
    (aemeasurable_pi_iff.mpr fun i => (mw i).aemeasurable).aestronglyMeasurable,
    ⟨|K|,b,?_⟩,cv⟩
  filter_upwards [cv,ae_all_iff.mpr b] with z hz h
  exact le_of_tendsto hz.norm (Eventually.of_forall h)

variable [DecidableEq S] {v w : ℕ → X → S → ℝ} {u : X → S → ℝ}
    {φ : (S → ℝ) → ℝ}

theorem euler_segment_limit (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ))
    (i : S) (hv : NodeLimit μ v u) (hw : NodeLimit μ w u) :
    BoundedPointwise μ (fun j z => eulerSeg φ (v j z) (w j z) i)
      (fun z => fderiv ℝ φ (u z) (Pi.single i 1)) := by
  let f := fun p : (S → ℝ) × (S → ℝ) => eulerSeg φ p.1 p.2 i
  have cf : Continuous f := (euler_seg_smooth sm i).continuous
  obtain ⟨C,_,h⟩ := euler_seg_bound sm kg
  have e : (fun z => fderiv ℝ φ (u z) (Pi.single i 1)) = fun z => f (u z,u z) := by
    funext z
    simp [f,eulerSeg]
  rw [e]
  refine ⟨fun j => cf.comp_aestronglyMeasurable ((hv.meas j).prodMk (hw.meas j)),
    cf.comp_aestronglyMeasurable (hv.target.prodMk hw.target),
    ⟨C,fun _ => ae_of_all _ fun _ => h _ _ i,ae_of_all _ fun _ => h _ _ i⟩,?_⟩
  filter_upwards [hv.limit,hw.limit] with z hz hy
  exact (cf.tendsto _).comp (hz.prodMk_nhds hy)

theorem euler_segment_deriv_limit (sm : ContDiff ℝ ∞ φ) (i : S)
    (hv : NodeLimit μ v u) (hw : NodeLimit μ w u)
    {p q : ℕ → X → S → ℝ} {r : X → S → ℝ}
    (hp : ∀ i, StrongSq μ (fun j z => p j z i) (fun z => r z i))
    (hq : ∀ i, StrongSq μ (fun j z => q j z i) (fun z => r z i)) :
    let D := fderiv ℝ (fun a : (S → ℝ) × (S → ℝ) => eulerSeg φ a.1 a.2 i)
    StrongSq μ (fun j z => D (v j z,w j z) (p j z,q j z))
      (fun z => fderiv ℝ (fderiv ℝ φ) (u z) (r z) (Pi.single i 1)) := by
  intro D
  have cd : Continuous D := (euler_seg_smooth sm i).continuous_fderiv one_ne_zero
  obtain ⟨K,bv,b₀⟩ := hv.bound
  obtain ⟨L,bw,b₁⟩ := hw.bound
  obtain ⟨C,h⟩ := ((isCompact_closedBall (0 : S → ℝ) K).prod
    (isCompact_closedBall (0 : S → ℝ) L)).exists_bound_of_continuousOn cd.continuousOn
  have b (x y : S → ℝ) (a : ‖x‖ ≤ K) (b : ‖y‖ ≤ L) : ‖D (x,y)‖ ≤ C :=
    h _ ⟨by simpa using a,by simpa using b⟩
  have lim : ∀ᵐ z ∂μ, Tendsto (fun j => D (v j z,w j z)) atTop (𝓝 (D (u z,u z))) := by
    filter_upwards [hv.limit,hw.limit] with z hz hy
    exact (cd.tendsto _).comp (hz.prodMk_nhds hy)
  obtain ⟨ma,mb,l⟩ := euler_clm_strong (P := p) (Q := q) (P₀ := r) (Q₀ := r)
    (L := fun j z => D (v j z,w j z)) (L₀ := fun z => D (u z,u z))
    (fun j => cd.comp_aestronglyMeasurable ((hv.meas j).prodMk (hw.meas j)))
    (cd.comp_aestronglyMeasurable (hv.target.prodMk hw.target))
    (fun j => ((bv j).and (bw j)).mono fun _ a => b _ _ a.1 a.2)
    ((b₀.and b₁).mono fun _ a => b _ _ a.1 a.2) lim
    (fun j i => (hp i).mem j) (fun i => (hp i).target) (fun i => (hp i).limit)
    (fun j i => (hq i).mem j) (fun i => (hq i).target) (fun i => (hq i).limit)
  have e (z) : D (u z,u z) (r z,r z) = fderiv ℝ (fderiv ℝ φ) (u z) (r z) (Pi.single i 1) :=
    euler_seg_diagonal sm i _ _
  simp only [e] at mb l
  exact ⟨ma,mb,l⟩

end SpatialRDAttractor.Entry
