module

public import SpatialRelaxation.EulerCellVector
public import SpatialRelaxation.EulerCapGradientMem
public import SpatialRelaxation.NeumannChain
public import SpatialRelaxation.EulerTail

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] {T τ K : ℝ}

noncomputable def gridNode (τ : ℝ) (m : ℕ) (A : ℝ)
    (w : (Fin n → ℝ) → ℝ) (u : ℝ × (Fin n → ℝ) → ℝ) :
    ℕ → (Fin n → ℝ) → ℝ
  | 0 => w
  | j+1 => if j < m then fun x => A + eulerCell (gridCell τ j) u x else w

private theorem scalar_constant (a : ℝ) :
    SobolevGradient (domainMeasure U) (fun _ => a) (fun _ _ => 0) := by
  refine ⟨memLp_const _,fun _ => memLp_const _,fun _ _ => a,fun _ => contDiff_const,
    fun _ => memLp_const _,?_,?_,?_⟩
  · intro j k
    simp [coordGradient]
  · simp
  simp [coordGradient]

theorem gridNode_gradient (tp : 0 < τ) (m : ℕ) (mt : m*τ ≤ T) (A : ℝ)
    {w : (Fin n → ℝ) → ℝ} {p : (Fin n → ℝ) → Fin n → ℝ}
    {u : ℝ × (Fin n → ℝ) → ℝ} {g : Fin n → ℝ × (Fin n → ℝ) → ℝ}
    (hw : SobolevGradient (domainMeasure U) w p)
    (bw : ∀ᵐ x ∂domainMeasure U, |w x| ≤ K)
    (hu : MemLp u 2 (cylMeasure U T)) (hg : ∀ k, MemLp (g k) 2 (cylMeasure U T))
    (h : ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) T), SobolevGradient (domainMeasure U)
      (fun x => u (t,x)) (fun x k => g k (t,x)))
    (b : ∀ᵐ z ∂cylMeasure U T, |u z| ≤ K) (j : ℕ) :
    SobolevGradient (domainMeasure U) (gridNode τ m A w u j)
      (fun x k => gridNode τ m 0 (fun y => p y k) (g k) j x) ∧
    ∀ᵐ x ∂domainMeasure U, |gridNode τ m A w u j x| ≤ |A|+K := by
  have wb := bw.mono fun _ hx => hx.trans (le_add_of_nonneg_left (abs_nonneg A))
  cases j with
  | zero => exact ⟨hw,wb⟩
  | succ j =>
    by_cases hj : j < m
    · have tj : ((j:ℝ)+1)*τ ≤ T := (mul_le_mul_of_nonneg_right
        (show (j:ℝ)+1 ≤ m by exact_mod_cast (show j+1 ≤ m from hj)) tp.le).trans mt
      obtain ⟨a,c⟩ := euler_cell_vector tp j tj hu hg h b
      simp only [gridNode,ite_eq_left hj,zero_add]
      refine ⟨?_,c.mono fun _ hx => (abs_add_le _ _).trans (add_le_add le_rfl hx)⟩
      simpa only [sub_neg_eq_add,sub_zero,add_comm] using
        a.difference (scalar_constant (U := U) (-A))
    · simpa only [gridNode,ite_eq_right hj] using And.intro hw wb

theorem cap_spatial {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    {v : ℝ × (Fin n → ℝ) → S → ℝ} (nv : ∀ z i, 0 ≤ v z i)
    {g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ}
    (grad : ∀ i, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), SobolevGradient (domainMeasure U)
      (fun x => √(v (t,x) i)) (fun x k => g i (t,x) k)) (T : ℝ) :
    ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) T), SobolevGradient (domainMeasure U)
      (fun x => φ (v (t,x))) (fun x k =>
        fderiv ℝ φ (v (t,x)) (gradient (v (t,x)) (fun l i => g i (t,x) l) k)) := by
  have h := ae_all_iff.mpr grad
  filter_upwards [ae_mono (Measure.restrict_mono (show Ico (0:ℝ) T ⊆ Ici 0 from
    fun _ hx => hx.1) le_rfl) h] with t ht
  exact concentration_chain (u := fun x => v (t,x)) (p := fun x k i => g i (t,x) k)
    (ae_of_all _ fun _ => nv _) ht sm kg

end SpatialRDAttractor.Entry
