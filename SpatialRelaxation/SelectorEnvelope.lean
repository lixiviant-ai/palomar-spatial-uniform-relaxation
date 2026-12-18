module

public import SpatialRelaxation.SelectorLabels
public import SpatialRelaxation.SelectorPlan

/-! The selector on the closed physical box. Adapted from Spatial.Part15
of the Apache-2.0 companion spatial-global-attractor. The compactness and
continuity estimates are uniform in the member label. -/

@[expose] public section

/-! ### ChartBridgeRestriction -/

section

open Filter Topology Set Real
open scoped ContDiff
namespace SpatialBarrier.Network.Selection
open SpatialBarrier.Frame

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι)

noncomputable def screen (U : Set (S → ℝ)) (s : ℝ)
    (l : ∀ j, (e j).val) (u : Fin n → S → ℝ) : Profile n ι := by
  classical
  exact if u ∈ selectionDomain A U s then D.raw l u else ⟨0,0,0,0,0⟩

variable {U : Set (S → ℝ)} {s : ℝ}

theorem screenOn (l : ∀ j, (e j).val) {u : Fin n → S → ℝ} (h : u ∈ selectionDomain A U s) :
    D.screen U s l u = D.raw l u := by
  classical
  exact ite_eq_left h

theorem screenPay [Fintype β] [∀ a, Fintype (ι a)]
    (l : ∀ j, (e j).val) {u : Fin n → S → ℝ} (p : 0 ≤ u)
    (support : ∀ x ∈ tsupport D.cut, 0 ≤ x → x ∈ U ∧ missing A x ≤ s)
    (f : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ) :
    (D.screen U s l u).kernel D.T f I δ = (D.raw l u).kernel D.T f I δ := by
  classical
  by_cases h : u ∈ selectionDomain A U s
  · rw [D.screenOn l h]
  have off : ∃ j, D.cut (u j) = 0 := by
    by_contra! on
    apply h
    intro j
    have a := support _ (subset_tsupport _ (on j)) (p j)
    exact ⟨a.1,p j,a.2⟩
  obtain ⟨j,q⟩ := off
  have y : (D.raw l u).χ = 0 := Finset.prod_eq_zero
    (f := fun i => D.cut (u i) * D.prob i (u i) (l i)) (Finset.mem_univ j)
    (show D.cut (u j) * D.prob j (u j) (l j) = 0 by rw [q,zero_mul])
  simp only [Profile.kernel,screen,ite_eq_right h,y,zero_mul]

end SpatialBarrier.Network.Selection

end

/-! ### ChartBridgeUpper -/

section

open Filter Topology Set Real
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i)) {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ}

theorem unitEnvelope (g : ValidPrice G L D H M) (gz : G 0 = 0)
    (I : Finset (Fin n)) (k : Fin n) (hp : 0 ≤ H) (kp : ∀ i j, 0 < (S i).K j) :
    ∃ η > (0:ℝ), ∀ (P : Profile n ι), ClosedInputs S P → P.total < η →
      0 ≤ P.mean S G I ∧ P.mean S G I ≤ 1 ∧ (0 < P.total → 0 < P.mean S G I) := by
  obtain ⟨ε,ep,eu,r⟩ := meanClosedRange S g gz I k hp kp
  have h : Tendsto (fun x : ℝ => 11*negMulLog x) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_negMulLog.tendsto 0).const_mul 11
  obtain ⟨δ,dp,f⟩ := Metric.eventually_nhds_iff.mp (h.eventually (gt_mem_nhds one_pos))
  refine ⟨min ε δ,lt_min ep dp,?_⟩
  intro P d m
  have a := m.trans_le (min_le_left _ _)
  have t : 0 ≤ P.total := Finset.sum_nonneg fun i _ => d.xp i
  have b : dist P.total 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg t]
    exact m.trans_le (min_le_right _ _)
  have y := r P d a
  have u := a.trans_le eu
  refine ⟨(div_nonneg (mul_nonneg t (neg_nonneg.mpr (log_nonpos t u.le)))
      (by norm_num : (0:ℝ) ≤ 2)).trans y.1,y.2.trans ?_,fun v =>
    (div_pos (mul_pos v (neg_pos.mpr (log_neg v u))) (by norm_num : (0:ℝ) < 2)).trans_le y.1⟩
  simpa only [mul_assoc,mul_neg,negMulLog_eq_neg] using! (show 11*negMulLog P.total < 1 from f b).le

end SpatialBarrier.Frame.Profile

end

/-! ### ChartBridgeMeasurable -/

section

open Filter Topology Set Real
open scoped ContDiff
namespace SpatialBarrier.Network.Selection
open SpatialBarrier.Frame

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι)

variable {U : Set (S → ℝ)} {s : ℝ}

theorem screenMeasure [MeasurableSpace (∀ j, ↥(e j).val)]
    [MeasurableSingletonClass (∀ j, ↥(e j).val)]
    {X : Type*} [MeasurableSpace X] (l : X → ∀ j, (e j).val) (m : Measurable l)
    (f : Profile n ι → ℝ) (cu : IsClosed U)
    (h : ∀ i, ContinuousOn (fun v => f (D.raw i v)) (selectionDomain A U s)) :
    Measurable (fun y : X × (Fin n → S → ℝ) => f (D.screen U s (l y.1) y.2)) := by
  classical
  have a (i) : Measurable (fun v => f (D.screen U s i v)) := by
    let g := fun _ : Fin n → S → ℝ => f ⟨0,0,0,0,0⟩
    have eq : (fun v => f (D.screen U s i v)) =
        (selectionDomain A U s).piecewise (fun v => f (D.raw i v)) g := by
      funext v
      by_cases w : v ∈ selectionDomain A U s <;> simp [screen,w,g]
    rw [eq]
    exact (h i).measurable_piecewise continuousOn_const
      (selectionDomainClosed A s cu).measurableSet
  have b : Measurable (fun y : (∀ j, ↥(e j).val) × (Fin n → S → ℝ) =>
      f (D.screen U s y.1 y.2)) := measurable_from_prod_countable_right a
  exact b.comp ((m.comp measurable_fst).prodMk measurable_snd)

end SpatialBarrier.Network.Selection

end

/-! ### ChartBridgeLimit -/

section

open Filter Topology Set Real
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i)) {G : (Fin n → ℝ) → ℝ} {L D H M : ℝ}
    {E : Type*} [TopologicalSpace E]

theorem meanBoundary (g : ValidPrice G L D H M) (gz : G 0 = 0)
    (I : Finset (Fin n)) (k : Fin n) (hp : 0 ≤ H) (kp : ∀ i j, 0 < (S i).K j) :
    ∃ ε > (0:ℝ), ∀ (P : E → Profile n ι) (s : Set E) (x : E), x ∈ s →
      ContinuousFields P s x → (∀ᶠ y in 𝓝[s] x, ClosedInputs S (P y)) →
      (P x).total < ε →
      ContinuousWithinAt (fun y => (P y).mean S G I) s x ∧
      ((P x).total = 0 → (P x).mean S G I = 0) ∧
      (0 < (P x).total → 0 < (P x).mean S G I) := by
  obtain ⟨ε,ep,eu,r⟩ := meanClosedRange S g gz I k hp kp
  refine ⟨ε,ep,?_⟩
  intro P s x hx c ready small
  have d : ClosedInputs S (P x) := (eventually_nhdsWithin_iff.mp ready).self_of_nhds hx
  have z (e : (P x).total = 0) : (P x).mean S G I = 0 := by
    have u := r (P x) d small
    simp only [e,zero_mul,mul_zero,zero_div,mem_Icc] at u
    exact le_antisymm u.2 u.1
  refine ⟨?_,z,fun a => lt_of_lt_of_le (div_pos (mul_pos a
    (neg_pos.mpr (log_neg a (small.trans_le eu)))) (by norm_num)) (r (P x) d small).1⟩
  have p : 0 ≤ (P x).total := Finset.sum_nonneg fun i _ => d.xp i
  rcases p.eq_or_lt with e|e
  · have t : Tendsto (fun y => (P y).total) (𝓝[s] x) (𝓝 (P x).total) :=
      tendsto_finsetSum _ fun i _ => (continuous_apply i).continuousAt.tendsto.comp c.sel.tendsto
    have b := (continuous_mul_log.continuousAt.tendsto.comp t).neg
    have a : Tendsto (fun y => (P y).total * (-log (P y).total)) (𝓝[s] x) (𝓝 0) := by
      simpa only [Function.comp_def,mul_neg,← e,zero_mul,neg_zero] using! b
    have event := ready.and (t.eventually (gt_mem_nhds small))
    rw [ContinuousWithinAt, z e.symm]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa only [zero_div] using! a.div_const 2)
      (show Tendsto _ _ (𝓝 (0:ℝ)) by simpa only [mul_zero] using! a.const_mul 11)
      (event.mono fun y h => (r (P y) h.1 h.2).1)
      (event.mono fun y h => by simpa only [mul_assoc] using! (r (P y) h.1 h.2).2)
  exact meanAtPositiveTotal S g I c e

end SpatialBarrier.Frame.Profile

end

/-! ### ChartBridgeEnvelope -/

section

open Filter Topology Set Real
open scoped ContDiff
namespace SpatialBarrier.Network.Selection
open SpatialBarrier.Frame

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι)

variable [Fintype β] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)] {D}
    {U : Set (S → ℝ)} {G : (Fin n → ℝ) → ℝ} {L H M R : ℝ}

theorem Regular.envelope (r : D.Regular U)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pk : ∀ k : F, N.Picks A k.val (D.pick k)) (compact : IsCompact U)
    (p : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i)
    (g : ValidPrice G L R H M) (gz : G 0 = 0)
    (I : Finset (Fin n)) (k : Fin n) (hp : 0 ≤ H) (kp : ∀ a i, 0 < (D.T a).K i) :
    ∃ ε > (0:ℝ), ∀ l, ContinuousOn
      (fun u => (D.raw l u).mean D.T G I) (selectionDomain A U ε) ∧
      (∀ u ∈ selectionDomain A U ε, 0 ≤ (D.raw l u).mean D.T G I ∧
        (D.raw l u).mean D.T G I ≤ 1 ∧
        (0 < (D.raw l u).total → 0 < (D.raw l u).mean D.T G I)) := by
  obtain ⟨η,y,w⟩ := Profile.unitEnvelope D.T g gz I k hp kp
  obtain ⟨δ,d,a⟩ := Profile.meanBoundary (E := Fin n → S → ℝ) D.T g gz I k hp kp
  obtain ⟨ε,ep,t⟩ := D.smallTotal fam pk compact p (lt_min y d)
  have h (l) (u) (hu : u ∈ selectionDomain A U ε) :=
    r.closed l (fun j => (hu j).1) (fun j => (hu j).2.1)
  refine ⟨ε,ep,fun l => ⟨?_,fun u hu => w _ (h l _ hu)
    ((t l u hu).trans_le (min_le_left _ _))⟩⟩
  intro u hu
  have c := r.continuous l (fun j => (hu j).1) (selectionDomain A U ε)
  exact (a (D.raw l) _ _ hu c.1 (by
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact h l v hv) ((t l u hu).trans_le (min_le_right _ _))).1

end SpatialBarrier.Network.Selection

end
