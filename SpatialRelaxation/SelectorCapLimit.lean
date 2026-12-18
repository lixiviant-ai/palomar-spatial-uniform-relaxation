module

public import SpatialRelaxation.SelectorMain
public import SpatialRelaxation.SelectorSplit
public import SpatialRelaxation.SelectorConeLimit
public import SpatialRelaxation.CapWeighted

@[expose] public section

open MeasureTheory Filter Topology Real Set
open SpatialRDAttractor.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [∀ a, Fintype (ι a)]
    {D : Selection N A F e ι} {M : S → ℝ} {κ s δ : ℝ}

variable (reg : D.Regular (residentBox A M κ)) (cut : PhysicalCut A M κ s D.cut)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (env : ∀ l, ContinuousOn (fun u => (D.raw l u).mean D.T G I)
        (selectionDomain A (residentBox A M κ) s) ∧
      ∀ u ∈ selectionDomain A (residentBox A M κ) s, 0 ≤ (D.raw l u).mean D.T G I ∧
        (D.raw l u).mean D.T G I ≤ 1 ∧
        (0 < (D.raw l u).total → 0 < (D.raw l u).mean D.T G I))

omit [Fintype E] [Fintype β] [∀ a, Fintype (ι a)] in
include cut in
private theorem inDomain {v : Fin n → S → ℝ} (p : 0 ≤ v)
    (h : ∀ j, D.cut (v j) ≠ 0) : v ∈ selectionDomain A (residentBox A M κ) s :=
  fun j => ⟨(cut.cover _ (subset_tsupport _ (h j)) (p j)).1,p j,
    cut.total _ (subset_tsupport _ (h j))⟩

include reg cut env

/-- The entire product plateau has locally uniform convergence away from
zero species, with no restriction to a preselected sequence of caps. -/
theorem Regular.mainCap_uniform (k : Fin n) {K : Set (Fin n → S → ℝ)}
    (hk : IsCompact K) (hp : ∀ v ∈ K, ∀ j, D.cut (v j) = 1 ∧ ∀ i, 0 < v j i) :
    TendstoUniformlyOn (fun δ => D.mainCap G I δ) (fun _ => 1) (𝓝[>] 0) K := by
  have nn {v} (h : v ∈ K) : 0 ≤ v := fun j i => ((hp v h j).2 i).le
  have sub : K ⊆ selectionDomain A (residentBox A M κ) s :=
    fun v h => inDomain cut (nn h) (fun j => by rw [(hp v h j).1]; exact one_ne_zero)
  refine weighted_cap_uniform hk (fun l v => (D.raw l v).mean D.T G I)
    (fun l v => (D.raw l v).χ) (fun l => (env l).1.mono sub) ?_
    (fun l _ h => reg.label_nonneg cut (nn h) l) ?_
  · intro l v hv
    apply (env l).2 v (sub hv) |>.2.2
    exact Finset.sum_pos (fun j _ => div_pos ((hp v hv j).2 _)
      (reg.share j _ (sub hv j).1 (l j)).1) ⟨k,Finset.mem_univ k⟩
  intro v hv
  rw [reg.label_mass cut (nn hv)]
  exact Finset.prod_eq_one fun j _ => (hp v hv j).1

theorem Regular.mainCap_limit (k : Fin n) {v : Fin n → S → ℝ} (pos : ∀ j i, 0 < v j i) :
    Tendsto (fun δ => D.mainCap G I δ v) (𝓝[>] 0) (𝓝 (∏ j, D.cut (v j))) := by
  have nn : 0 ≤ v := fun j i => (pos j i).le
  rw [← reg.label_mass cut nn]
  unfold mainCap
  refine tendsto_finsetSum _ fun l _ => ?_
  by_cases h : (D.raw l v).χ = 0
  · simp [h]
  have on : ∀ j, D.cut (v j) ≠ 0 := fun j hj =>
    h (Finset.prod_eq_zero (f := fun i => D.cut (v i)*D.prob i (v i) (l i))
      (Finset.mem_univ j) (mul_eq_zero_of_left hj _))
  have mem := inDomain cut nn on
  have p := ((env l).2 v mem).2.2 (Finset.sum_pos (fun j _ => div_pos (pos j _)
    (reg.share j _ (mem j).1 (l j)).1) ⟨k,Finset.mem_univ k⟩)
  simpa only [mul_one] using (capValue_limit p).const_mul (D.raw l v).χ

theorem Regular.mainCap_integral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (k : Fin n) {u : X → S → ℝ}
    (mu : Measurable u) (pos : ∀ᵐ x ∂μ, ∀ i, 0 < u x i) :
    Tendsto (fun δ => ∫ y, D.mainCap G I δ (u ∘ y) ∂Measure.pi (fun _ : Fin n => μ))
      (𝓝[>] 0) (𝓝 ((∫ x, D.cut (u x) ∂μ)^n)) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  have pv : ∀ᵐ y ∂ν, ∀ j i, 0 < u (y j) i := eventually_all.mpr fun j =>
    (measurePreserving_eval (fun _ : Fin n => μ) j).quasiMeasurePreserving.ae pos
  have mv : Measurable (fun y : Fin n → X => u ∘ y) :=
    measurable_pi_iff.mpr fun j => mu.comp (measurable_pi_apply j)
  have eq : (∫ y, ∏ j, D.cut (u (y j)) ∂ν) = (∫ x, D.cut (u x) ∂μ)^n := by
    rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin n => μ) (fun _ x => D.cut (u x))]
    simp
  rw [← eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (5:ℝ)) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hd
    exact reg.mainCap_ae cut G I env hd mv.aestronglyMeasurable
      (pv.mono fun _ hx j i => (hx j i).le)
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with δ hd hu
    filter_upwards [pv] with y hy
    have b := reg.mainCap_bounds cut G I env hd (le_of_lt hu)
      (v := u ∘ y) (fun j i => (hy j i).le)
    rw [Real.norm_eq_abs,abs_of_nonneg b.1]
    exact b.2
  exact pv.mono fun y hy => reg.mainCap_limit cut G I env k (v := u ∘ y) hy

/-- Glue along the closed set where some physical weight is zero.
This includes boundary constants outside the barrier tube. -/
theorem Regular.mainCap_continuous (hd : 0 < δ) :
    ContinuousOn (D.mainCap G I δ) (Ici 0) := by
  let K := selectionDomain (n := n) A (residentBox A M κ) s
  let Z := ⋃ j : Fin n, {v : Fin n → S → ℝ | D.cut (v j) = 0}
  have c : Continuous D.cut :=
    continuous_iff_continuousAt.mpr fun x => (cut.smooth x).self_of_nhds.continuousAt
  have closed : IsClosed Z :=
    isClosed_iUnion_of_finite fun j =>
      isClosed_eq (c.comp (continuous_apply j)) continuous_const
  have cz : ContinuousOn (D.mainCap G I δ) Z := by
    refine (continuousOn_const (c := (0:ℝ))).congr ?_
    intro v hv
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    refine Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left ?_ _
    exact Finset.prod_eq_zero (f := fun i => D.cut (v i)*D.prob i (v i) (l i))
      (Finset.mem_univ j) (mul_eq_zero_of_left hj _)
  have ck : ContinuousOn (D.mainCap G I δ) K := by
    refine continuousOn_finsetSum _ fun l _ => (reg.screenCut l).mul ?_
    exact (capValue_continuousOn hd).comp (env l).1 (fun v h => ((env l).2 v h).1)
  apply (ck.union_of_isClosed cz (selectionDomainClosed A s isClosed_Icc) closed).mono
  intro v hv
  by_cases h : v ∈ Z
  · exact Or.inr h
  exact Or.inl (inDomain cut hv fun j hj => h (mem_iUnion.mpr ⟨j,hj⟩))

end SpatialBarrier.Network.Selection

