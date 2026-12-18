module

public import SpatialRelaxation.SelectorDiagonal
public import SpatialRelaxation.SelectorActual
public import SpatialRelaxation.CapKernel

/- Adapted from Spatial.Parts 15–17 of spatial-global-attractor (Apache-2.0).
The local correction is bounded and continuous on the closed positive cone. -/
@[expose] public section

/-! ### ChartBridgeFee (Part15) -/


section

open Real Filter Topology Set
namespace SpatialBarrier.Correction

variable {E G : Type*} [TopologicalSpace E] [Fintype G]
    {s : Set E} {z : E} {b m : E → ℝ} {X w : E → G → ℝ}

theorem scaledFeeContinuous (K : ℝ) (cb : ContinuousWithinAt b s z)
    (cm : ContinuousWithinAt m s z) (cx : ∀ g, ContinuousWithinAt (fun y => X y g) s z)
    (cw : ∀ g, ContinuousWithinAt (fun y => w y g) s z)
    (h : ∀ y ∈ s, 0 ≤ b y ∧ b y ≤ m y) (t : ∀ y ∈ s, ∀ g, 0 ≤ X y g) :
    ContinuousWithinAt
      (fun y => b y * fee (X y) (w y) (K*(-log (m y))) (b y)) s z := by
  apply scaledSwitchContinuous cb
  have d := scaledLogContinuous cb cb (fun y hy => ⟨(h y hy).1,le_rfl⟩)
  have e := scaledLogContinuous cb cm h
  have a (g) := scaledLogContinuous cb ((cx g).add cb)
    (fun y hy => ⟨(h y hy).1,le_add_of_nonneg_left (t y hy g)⟩)
  have u : ContinuousWithinAt
      (fun y => ∑ g, w y g*(b y*log (X y g + b y))) s z :=
    tendsto_finsetSum _ fun g _ => ((cw g).mul (a g)).tendsto
  have eq : (fun y => b y*score (X y) (w y) (K*(-log (m y))) (b y)) =
      (fun y => b y*log (b y) - (∑ g, w y g*(b y*log (X y g+b y))) +
        K*(b y*log (m y))) := by
    funext y
    have e (g) : b y * (w y g * log (X y g + b y)) = w y g * (b y * log (X y g + b y)) := mul_left_comm _ _ _
    simp only [score,mul_sub,Finset.mul_sum,e]
    ring
  rw [eq]
  exact (d.sub u).add (continuousWithinAt_const.mul e)

end SpatialBarrier.Correction

end


/-! ### ChartBridgeCorrection (Part15) -/


section

open Real Filter Topology Set
namespace SpatialBarrier.Correction

variable {S J G : Type*} [Fintype S] [Fintype J] [Fintype G]
    {U : Finset S} {B : G → Finset S} {o : J → S}
    {W : (S → ℝ) → J → G → ℝ} {N : (S → ℝ) → J → J → ℝ}
    {χ : (S → ℝ) → ℝ}

theorem correctionContinuousOn (K : ℝ)
    (n : ∀ j i, ∀ x ∈ tsupport χ, SmoothNear (fun y => N y j i) x)
    (a : ∀ j g, ∀ x ∈ tsupport χ, SmoothNear (fun y => W y j g) x)
    (h : ∀ x ∈ tsupport χ, SmoothNear χ x) (mem : ∀ i, o i ∈ U) :
    ContinuousOn (localCorrection χ N W K U B o) (Ici 0) := by
  intro z _
  by_cases hz : z ∈ tsupport χ
  · let m := fun y : S → ℝ => ∑ i ∈ U, y i
    let X := fun (y : S → ℝ) g => ∑ i ∈ B g, y i
    have c (A : Finset S) : ContinuousWithinAt (fun y : S → ℝ => ∑ i ∈ A, y i) (Ici 0) z :=
      (show Continuous (fun y : S → ℝ => ∑ i ∈ A, y i) by fun_prop).continuousWithinAt
    have f (i j : J) : ContinuousWithinAt
        (fun y : S → ℝ => y (o i) * fee (X y) (W y j) (K*(-log (m y))) (y (o i))) (Ici 0) z :=
      scaledFeeContinuous (b := fun y => y (o i)) (X := X) (w := fun y => W y j)
        (m := m) K (continuous_apply _).continuousWithinAt (c U) (fun g => c (B g))
        (fun g => (a j g z hz).diff.continuousAt.continuousWithinAt)
        (fun y hy => ⟨hy _,Finset.single_le_sum (fun r _ => hy r) (mem i)⟩)
        (fun y hy g => Finset.sum_nonneg fun r _ => hy r)
    have t (i : J) : ContinuousWithinAt
        (fun y : S → ℝ => y (o i)*price (N y) (X y) (W y) (K*(-log (m y))) i (y (o i))) (Ici 0) z := by
      have e (y : S → ℝ) (j : J) :
          y (o i) * (N y j i * fee (X y) (W y j) (K*(-log (m y))) (y (o i))) =
          N y j i * (y (o i) * fee (X y) (W y j) (K*(-log (m y))) (y (o i))) :=
        mul_left_comm _ _ _
      simp only [price,Finset.mul_sum,e]
      exact tendsto_finsetSum _ fun j _ =>
        ((n j i z hz).diff.continuousAt.continuousWithinAt.mul (f i j)).tendsto
    exact (h z hz).diff.continuousAt.continuousWithinAt.mul
      (show ContinuousWithinAt (physical N W K U B o) (Ici 0) z from
        tendsto_finsetSum _ fun i _ => (t i).tendsto)
  have e : localCorrection χ N W K U B o =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy
    have q : χ y = 0 := Classical.byContradiction fun u => hy (subset_tsupport χ u)
    simp [localCorrection,q]
  exact (continuousAt_const.congr_of_eventuallyEq e).continuousWithinAt

end SpatialBarrier.Correction

end


/-! ### ChartBridgeTail (Part15) -/


section

open Real Filter Topology Set MeasureTheory
namespace SpatialBarrier.Correction

variable {S J G : Type*} [Fintype J] [Fintype G]
    {U : Finset S} {B : G → Finset S} {o : J → S}
    {W : (S → ℝ) → J → G → ℝ} {N : (S → ℝ) → J → J → ℝ}
    {χ : (S → ℝ) → ℝ}

theorem correctionBound (K : ℝ) (c : HasCompactSupport χ)
    (h : ContinuousOn (localCorrection χ N W K U B o) (Ici 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : S → ℝ, 0 ≤ y → |localCorrection χ N W K U B o y| ≤ C := by
  have k : IsCompact (tsupport χ ∩ Ici 0) := c.inter_right isClosed_Ici
  obtain ⟨C,b⟩ := k.exists_bound_of_continuousOn (h.mono inter_subset_right)
  refine ⟨|C|,abs_nonneg C,?_⟩
  intro y hy
  by_cases p : χ y = 0
  · simpa only [localCorrection,p,zero_mul,abs_zero] using! abs_nonneg C
  simpa only [Real.norm_eq_abs] using!
    (b y ⟨subset_tsupport χ p,hy⟩).trans (le_abs_self C)

theorem coneMeasurable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Ω → S → ℝ} {g : (S → ℝ) → ℝ}
    (c : ContinuousOn g (Ici 0)) (m : AEStronglyMeasurable u μ) (p : ∀ᵐ x ∂μ, 0 ≤ u x) :
    AEStronglyMeasurable (fun x => g (u x)) μ := by
  let f := fun x : S → ℝ => fun i => max (x i) 0
  have e : Continuous f := by unfold f; fun_prop
  have d := c.comp_continuous e (fun x i => le_max_right _ _)
  apply (d.comp_aestronglyMeasurable m).congr
  filter_upwards [p] with x hx
  exact congrArg g (funext fun i => max_eq_left (hx i))

end SpatialBarrier.Correction

end


/-! ### ChartBridgeCone (Part17) -/


section

open Filter Topology Set Real
open scoped ContDiff
namespace SpatialBarrier.Network.Selection
open SpatialBarrier.Frame

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι)

variable [Fintype β] [∀ a, Fintype (ι a)] {D}
    {U : Set (S → ℝ)} {G : (Fin n → ℝ) → ℝ} {s : ℝ}

theorem Regular.screenGood (r : D.Regular U) (I : Finset (Fin n)) (k : Fin n)
    (env : ∀ l, ∀ u ∈ selectionDomain A U s, 0 ≤ (D.raw l u).mean D.T G I ∧
        (D.raw l u).mean D.T G I ≤ 1 ∧
        (0 < (D.raw l u).total → 0 < (D.raw l u).mean D.T G I))
    (l : ∀ j, (e j).val) (u : Fin n → S → ℝ) (p : ∀ j i, 0 < u j i) :
    |(D.screen U s l u).χ| ≤ 1 ∧ 0 ≤ (D.screen U s l u).mean D.T G I ∧
      (D.screen U s l u).mean D.T G I ≤ 1 ∧
      ((D.screen U s l u).χ ≠ 0 → 0 < (D.screen U s l u).mean D.T G I) := by
  classical
  by_cases h : u ∈ selectionDomain A U s
  · rw [D.screenOn l h]
    have b := env l u h
    have v := r.positive l (fun j => (h j).1) p
    have t : 0 < (D.raw l u).total := (v.xp k).trans_le
      (Finset.single_le_sum (fun i _ => (v.xp i).le) (Finset.mem_univ k))
    exact ⟨r.bound l (fun j => (h j).1),b.1,b.2.1,fun _ => b.2.2 t⟩
  simp [screen,h,Profile.mean]

theorem Regular.screenCut (r : D.Regular U)
    (l : ∀ j, (e j).val) :
    ContinuousOn (fun v => (D.raw l v).χ) (selectionDomain A U s) := by
  intro u h
  exact (r.continuous l (fun j => (h j).1) _).2

end SpatialBarrier.Network.Selection

end

