module

public import SpatialRelaxation.SelectorGeometry
public import SpatialRelaxation.CapWeighted

/-! Normalization of the member probabilities and a uniform positive
plateau estimate for the actual selector. -/

@[expose] public section

open Filter Topology Set
open SpatialRDAttractor.Entry (weighted_cap_uniform)

namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    {D : Selection N A F e ι} {M : S → ℝ} {κ s d : ℝ}

/-- Zero physical weight makes the label irrelevant, even outside the
resident box where stationarity is unavailable. -/
theorem Regular.label_mass (reg : D.Regular (residentBox A M κ))
    (cut : PhysicalCut A M κ s D.cut) {v : Fin n → S → ℝ} (hv : 0 ≤ v) :
    ∑ l, (D.raw l v).χ = ∏ j, D.cut (v j) := by
  let w := fun j (i : (e j).val) => D.cut (v j) * D.prob j (v j) i
  change ∑ l : ∀ j, (e j).val, ∏ j, w j (l j) = _
  rw [← Fintype.prod_sum w]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold w
  rw [← Finset.mul_sum]
  by_cases h : D.cut (v j) = 0
  · rw [h,zero_mul]
  rw [reg.stationary j _ (cut.cover _ (subset_tsupport D.cut h) (hv j)).1,mul_one]

theorem Regular.label_nonneg (reg : D.Regular (residentBox A M κ))
    (cut : PhysicalCut A M κ s D.cut) {v : Fin n → S → ℝ} (hv : 0 ≤ v)
    (l : ∀ j, (e j).val) : 0 ≤ (D.raw l v).χ := by
  change 0 ≤ ∏ j, D.cut (v j) * D.prob j (v j) (l j)
  refine Finset.prod_nonneg fun j _ => ?_
  by_cases h : D.cut (v j) = 0
  · rw [h,zero_mul]
  exact mul_nonneg (cut.bound _).1
    (reg.share j _ (cut.cover _ (subset_tsupport D.cut h) (hv j)).1 (l j)).1.le

/-- The compact set closes the strict lower cutoff to a weak one.
A single cap threshold works for all tuples and all their member choices. -/
theorem Regular.label_plateau [∀ a, Fintype (ι a)]
    (reg : D.Regular (residentBox A M κ)) (cut : PhysicalCut A M κ s D.cut)
    (k : Fin n) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (env : ∀ l, ContinuousOn (fun u => (D.raw l u).mean D.T G I)
        (selectionDomain A (residentBox A M κ) s) ∧
      ∀ u ∈ selectionDomain A (residentBox A M κ) s, 0 ≤ (D.raw l u).mean D.T G I ∧
        (D.raw l u).mean D.T G I ≤ 1 ∧
        (0 < (D.raw l u).total → 0 < (D.raw l u).mean D.T G I))
    (hd : 0 < d) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ v : Fin n → S → ℝ,
      (∀ j, D.cut (v j) = 1) → (∀ j i, d < v j i) →
        3/4 ≤ ∑ l, (D.raw l v).χ * SpatialRDAttractor.Entry.capValue δ ((D.raw l v).mean D.T G I) := by
  let K := {v : Fin n → S → ℝ | ∀ j, D.cut (v j) = 1 ∧ ∀ i, d ≤ v j i}
  have mem {v : Fin n → S → ℝ} (hv : v ∈ K) (j : Fin n) : v j ∈ tsupport D.cut :=
    subset_tsupport _ (show D.cut (v j) ≠ 0 from (hv j).1.symm ▸ one_ne_zero)
  have pos {v : Fin n → S → ℝ} (hv : v ∈ K) (j : Fin n) (i : S) : 0 < v j i :=
    hd.trans_le ((hv j).2 i)
  have nn {v : Fin n → S → ℝ} (hv : v ∈ K) : 0 ≤ v := fun j i => (pos hv j i).le
  have sub : K ⊆ selectionDomain A (residentBox A M κ) s :=
    fun v hv j => ⟨(cut.cover _ (mem hv j) (nn hv j)).1,nn hv j,cut.total _ (mem hv j)⟩
  have compact : IsCompact K := by
    refine (Entry.compactRegion n cut.compact).of_isClosed_subset ?_ fun _ hv => mem hv
    have c : Continuous D.cut :=
      continuous_iff_continuousAt.mpr fun x => (cut.smooth x).self_of_nhds.continuousAt
    unfold K
    rw [ofPred_forall]
    refine isClosed_iInter fun j => IsClosed.inter
      (isClosed_eq (c.comp (continuous_apply j)) continuous_const) ?_
    change IsClosed {v : Fin n → S → ℝ | ∀ i, d ≤ v j i}
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      ((continuous_apply i).comp (continuous_apply j))
  have hp (l) (v) (hv : v ∈ K) : 0 < (D.raw l v).mean D.T G I := by
    apply (env l).2 v (sub hv) |>.2.2
    exact Finset.sum_pos (fun j _ => div_pos (pos hv j _)
      (reg.share j _ (sub hv j).1 (l j)).1) ⟨k,Finset.mem_univ k⟩
  have mass (v) (hv : v ∈ K) : ∑ l, (D.raw l v).χ = 1 := by
    rw [reg.label_mass cut (nn hv)]
    exact Finset.prod_eq_one fun j _ => (hv j).1
  have u := weighted_cap_uniform compact
    (fun l v => (D.raw l v).mean D.T G I) (fun l v => (D.raw l v).χ)
    (fun l => (env l).1.mono sub) hp (fun l _ hv => reg.label_nonneg cut (nn hv) l) mass
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp u (1/4) (by norm_num)] with δ hδ v cv pv
  have step := hδ v (show v ∈ K from fun j => ⟨cv j,fun i => (pv j i).le⟩)
  rw [Real.dist_eq] at step
  linarith only [(abs_lt.mp step).2]

end SpatialBarrier.Network.Selection
