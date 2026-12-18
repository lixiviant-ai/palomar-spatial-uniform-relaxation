module

public import SpatialRelaxation.EulerSampleLimit
public import SpatialRelaxation.NeumannTruncLimit

@[expose] public section
open MeasureTheory Set Real Filter Topology
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {T τ : ℝ} {u : ℝ × (Fin n → ℝ) → ℝ} {w : (Fin n → ℝ) → ℝ}

noncomputable def nodeSample (τ : ℝ) (m l : ℕ) (A : ℝ)
    (w : (Fin n → ℝ) → ℝ) (u : ℝ × (Fin n → ℝ) → ℝ) (z : ℝ × (Fin n → ℝ)) :=
  gridNode τ m A w u (⌊z.1/τ⌋₊+l) z.2

theorem nodeSample_mem (tp : 0 < τ) (m : ℕ) (mt : (m:ℝ)*τ = T)
    (hu : MemLp u 2 (cylMeasure U T)) (hw : MemLp w 2 (domainMeasure U))
    (l : ℕ) (A : ℝ) : MemLp (nodeSample τ m l A w u) 2 (cylMeasure U T) := by
  have r (j) : MemLp (gridNode τ m A w u j) 2 (domainMeasure U) := by
    cases j with
    | zero => exact hw
    | succ j =>
      by_cases hj : j < m
      · have a := euler_sample_mem tp m mt hu (j+1)
        simp only [gridNode,ite_eq_left hj,zero_add] at a ⊢
        exact (memLp_const A).add a
      · simpa only [gridNode,ite_eq_right hj] using hw
  exact (euler_sample_lift tp m mt (w := fun j => gridNode τ m A w u (j+l))
    (fun j => r (j+l))).1

theorem nodeSample_limit {h : ℕ → ℝ} {m : ℕ → ℕ}
    (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0)) (mt : ∀ j, (m j:ℝ)*h j=T)
    (hu : MemLp u 2 (cylMeasure U T)) (hw : MemLp w 2 (domainMeasure U))
    (l : ℕ) (A : ℝ) :
    Tendsto (fun j => ∫ z, (nodeSample (h j) (m j) l A w u z-(A+u z))^2 ∂cylMeasure U T)
      atTop (𝓝 0) := by
  let μ := cylMeasure U T
  let a := fun j => nodeSample (h j) (m j) l A w u
  let b := fun j => cellSample (h j) (m j) l u
  let r := fun j z => a j z - (A + b j z)
  have ma (j) : MemLp (a j) 2 μ := nodeSample_mem (hp j) _ (mt j) hu hw l A
  have mb (j) : MemLp (b j) 2 μ := (cellSample_norm (hp j) _ (mt j) hu l).1
  have mr (j) : MemLp (r j) 2 μ := (ma j).sub ((memLp_const A).add (mb j))
  have lr : Tendsto (fun j => ∫ z, (r j z)^2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero (ℝ × (Fin n → ℝ)) ℝ (μ := μ)]
    have d : Integrable (fun z => (w z.2-A)^2) μ :=
      ((hw.comp_snd (volume.restrict (Ico (0:ℝ) T))).sub (memLp_const A)).integrable_sq
    refine tendsto_integral_of_dominated_convergence _ (fun j => (mr j).aestronglyMeasurable.pow 2)
      d ?_ ?_
    · intro j
      refine ae_of_all _ fun z => ?_
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      unfold r a b nodeSample cellSample
      cases ⌊z.1/h j⌋₊+l with
      | zero => simp [gridNode]
      | succ k =>
        by_cases hk : k < m j
        · simp only [gridNode,ite_eq_left hk,zero_add,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0)]
          exact sq_nonneg _
        · simp [gridNode,hk]
    · filter_upwards [cyl_interior U T] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [euler_sample_inside hp ht mt l hz.1 hz.2] with j hj
      unfold r a b nodeSample cellSample
      generalize ⌊z.1/h j⌋₊+l = q at hj ⊢
      cases q with
      | zero => exact (lt_irrefl _ hj.1).elim
      | succ k => simp [gridNode,show k < m j from hj.2]
  refine Truncation.sq_limit (a := r) (b := fun j z => b j z-u z)
    (c := fun j z => a j z-(A+u z)) mr (fun j => (mb j).sub hu)
    (fun j => (ma j).sub ((memLp_const A).add hu)) lr (cellSample_limit hp ht mt hu l) ?_
  intro j z
  have e : a j z-(A+u z) = r j z + (b j z-u z) := by unfold r; ring
  rw [e]
  exact abs_add_le _ _

end SpatialRDAttractor.Entry
