module

public import SpatialRelaxation.SelectorScreen

/-! The normalized sampled cost on the full nonnegative cone. Outside
the closed selector domain a physical cutoff factor vanishes. -/

@[expose] public section

open MeasureTheory Set Filter
open SpatialRDAttractor.Entry (capValue_nonneg capValue_bound capValue_continuousOn)

namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [∀ a, Fintype (ι a)]
    {D : Selection N A F e ι} {M : S → ℝ} {κ s δ : ℝ}

/-- The label average already includes the physical cutoff in each slot. -/
noncomputable def mainCap (D : Selection N A F e ι)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ) (v : Fin n → S → ℝ) :=
  ∑ l, (D.raw l v).χ * SpatialRDAttractor.Entry.capValue δ ((D.raw l v).mean D.T G I)

private theorem mainCap_off (cut : PhysicalCut A M κ s D.cut)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) {v : Fin n → S → ℝ} (hv : 0 ≤ v)
    (off : v ∉ selectionDomain A (residentBox A M κ) s) : D.mainCap G I δ v = 0 := by
  have z : ∃ j, D.cut (v j) = 0 := by
    by_contra! on
    apply off
    intro j
    obtain ⟨a,b⟩ := cut.cover _ (subset_tsupport _ (on j)) (hv j)
    exact ⟨a,hv j,b⟩
  obtain ⟨j,hj⟩ := z
  refine Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left ?_ _
  exact Finset.prod_eq_zero (f := fun i => D.cut (v i)*D.prob i (v i) (l i))
    (Finset.mem_univ j) (mul_eq_zero_of_left hj _)

variable (reg : D.Regular (residentBox A M κ)) (cut : PhysicalCut A M κ s D.cut)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (env : ∀ l, ContinuousOn (fun u => (D.raw l u).mean D.T G I)
        (selectionDomain A (residentBox A M κ) s) ∧
      ∀ u ∈ selectionDomain A (residentBox A M κ) s, 0 ≤ (D.raw l u).mean D.T G I ∧
        (D.raw l u).mean D.T G I ≤ 1 ∧
        (0 < (D.raw l u).total → 0 < (D.raw l u).mean D.T G I))
    (hd : 0 < δ)

include reg cut env hd

theorem Regular.mainCap_bounds (hu : δ ≤ 1) {v : Fin n → S → ℝ} (hv : 0 ≤ v) :
    0 ≤ D.mainCap G I δ v ∧ D.mainCap G I δ v ≤ 5 := by
  by_cases h : v ∈ selectionDomain A (residentBox A M κ) s
  · constructor
    · exact Finset.sum_nonneg fun l _ =>
        mul_nonneg (reg.label_nonneg cut hv l) (capValue_nonneg hd ((env l).2 v h).1)
    calc
      _ ≤ ∑ l, (D.raw l v).χ * 5 := by
        refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (reg.label_nonneg cut hv l)
        have b := (env l).2 v h
        exact (le_abs_self _).trans (capValue_bound hd hu b.1 b.2.1)
      _ ≤ 5 := by
        rw [← Finset.sum_mul,reg.label_mass cut hv]
        exact mul_le_of_le_one_left (by norm_num) (Finset.prod_le_one₀
          (fun _ _ => (cut.bound _).1) (fun _ _ => (cut.bound _).2))
  rw [mainCap_off cut G I hv h]
  norm_num

/-- A globally measurable representative that is zero off the cone. -/
theorem Regular.mainCap_measurable :
    Measurable ((Ici 0).indicator (D.mainCap G I δ)) := by
  classical
  let K := selectionDomain (n := n) A (residentBox A M κ) s
  have eq : (Ici 0).indicator (D.mainCap G I δ) = K.indicator (D.mainCap G I δ) := by
    funext v
    by_cases h : v ∈ K
    · have hv : v ∈ Ici 0 := fun j => (h j).2.1
      rw [indicator_of_mem hv,indicator_of_mem h]
    rw [indicator_of_notMem h]
    by_cases hv : v ∈ Ici 0
    · rw [indicator_of_mem hv,mainCap_off cut G I hv h]
    exact indicator_of_notMem hv _
  have c : ContinuousOn (D.mainCap G I δ) K := by
    refine continuousOn_finsetSum _ fun l _ => (reg.screenCut l).mul ?_
    exact (capValue_continuousOn hd).comp (env l).1 (fun v h => ((env l).2 v h).1)
  rw [eq]
  exact c.measurable_piecewise continuousOn_const
    (selectionDomainClosed A s isClosed_Icc).measurableSet

theorem Regular.mainCap_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : X → Fin n → S → ℝ} (mv : AEStronglyMeasurable v μ) (hv : ∀ᵐ x ∂μ, 0 ≤ v x) :
    AEStronglyMeasurable (fun x => D.mainCap G I δ (v x)) μ := by
  apply ((reg.mainCap_measurable cut G I env hd).comp_aemeasurable
    mv.aemeasurable).aestronglyMeasurable.congr
  exact hv.mono fun x hx => indicator_of_mem (show v x ∈ Ici 0 from hx) _

end SpatialBarrier.Network.Selection
