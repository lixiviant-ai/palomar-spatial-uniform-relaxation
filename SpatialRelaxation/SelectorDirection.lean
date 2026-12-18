module

public import SpatialRelaxation.SelectorOrbit

/- Adapted from Spatial.Parts 15–16 of spatial-global-attractor (Apache-2.0). -/
@[expose] public section

/-! ### EntryDirection (Part16) -/


section

open Real Filter Topology Set
open scoped ContDiff
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (D : ∀ i, ScaleData n (ι i))
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M V : ℝ}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X → Profile n ι} {x : X}

theorem direction (g : ValidPrice G L D₀ H M) (I : Finset (Fin n))
    {α δ : ℝ} (pa : 0 < α) (pd : 0 < δ)
    {t : ℕ → ℝ} (t0 : Tendsto t atTop (𝓝 0)) (v : X)
    (ready : x ∈ tsupport (fun y => (P y).χ) →
      SmoothFields P x ∧ (P x).Positive ∧ 0 < (P x).total ∧ 2*(P x).total < 1 ∧
      1 < -log (P x).total ∧ 0 < (P x).mean D G I) :
    Tendsto (fun l => α*(translate (t l) α (P x)).kernel D G I δ) atTop (𝓝 ((P x).kernel D G I δ)) ∧
    Tendsto (fun l => fderiv ℝ (α • fun y => (translate (t l) α (P y)).kernel D G I δ) x v) atTop
      (𝓝 (fderiv ℝ (fun y => (P y).kernel D G I δ) x v)) := by
  let f := fun z : ℝ × X => (translate z.1 1 (P z.2)).kernel D G I δ
  have z : ContDiffAt ℝ 1 f (0,x) := by
    by_cases m : x ∈ tsupport (fun y => (P y).χ)
    · obtain ⟨sm,q,tp,tu,late,pos⟩ := ready m
      refine kernelContDiffAt D g I pd (translateJoint sm) ?_ ?_ ?_ ?_ ?_ <;>
        simp only [translateZero] <;> assumption
    have u : f =ᶠ[𝓝 (0,x)] fun _ => 0 := by
      have n := (isClosed_tsupport (fun y => (P y).χ)).isOpen_compl.mem_nhds m
      filter_upwards [(continuous_snd.tendsto (0,x)).eventually n] with y h
      have c : (P y.2).χ = 0 := Classical.byContradiction fun a => h (subset_tsupport _ a)
      simp [f,kernel,translate,c]
    exact contDiffAt_const.congr_of_eventuallyEq u
  have b (a : ℝ) : (α • fun y => (translate a α (P y)).kernel D G I δ) = fun y => f (a,y) :=
    funext fun _ => scaleKernel D G I δ a α _ pa
  have h := shiftPair z v t0
  have q : (fun y => f (0,y)) = fun y => (P y).kernel D G I δ :=
    funext fun y => by simp [f,translateZero]
  have qx : f (0,x) = (P x).kernel D G I δ := congrFun q x
  rw [qx,q] at h
  exact ⟨h.1.congr fun l => (scaleKernel D G I δ (t l) α _ pa).symm,
    h.2.congr fun l => by rw [b]⟩

end SpatialBarrier.Entry

end


/-! ### EntryRaw (Part16) -/


section

open Real Filter Topology Set
open scoped ContDiff
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    [Fintype β] [∀ a, Fintype (ι a)] [∀ a, DecidableEq (ι a)]
    (D : Selection N A F e ι) {U : Set (S → ℝ)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M V : ℝ}

theorem rawDirection (g : ValidPrice G L D₀ H M) (gz : G 0 = 0)
    (I : Finset (Fin n)) (k : Fin n) (hp : 0 ≤ H) (kp : ∀ i j, 0 < (D.T i).K j) :
    ∃ η > (0:ℝ), ∀ χ : (S → ℝ) → ℝ,
      let R : Selection N A F e ι := { D with cut := χ }
      ∀ (l : ∀ j, (e j).val) (x : Fin n → S → ℝ),
      (∀ j i, 0 < x j i) →
      (x ∈ tsupport (fun y => (R.raw l y).χ) →
        SmoothFields (R.raw l) x ∧ (R.raw l x).Positive ∧ ClosedInputs D.T (R.raw l x) ∧
        (R.raw l x).total < η) →
      ∀ {α δ : ℝ}, 0 < α → 0 < δ →
      ∀ {t : ℕ → ℝ}, Tendsto t atTop (𝓝 0) → ∀ v,
      Tendsto (fun m => α*(translate (t m) α (R.raw l x)).kernel D.T G I δ)
        atTop (𝓝 ((R.raw l x).kernel D.T G I δ)) ∧
      Tendsto (fun m => fderiv ℝ (α • fun y => (translate (t m) α (R.raw l y)).kernel D.T G I δ) x v)
        atTop (𝓝 (fderiv ℝ (fun y => (R.raw l y).kernel D.T G I δ) x v)) := by
  obtain ⟨ε,ep,_,small⟩ := meanClosedRange D.T g gz I k hp kp
  refine ⟨min ε (min (1/2) (exp (-1))),by positivity,?_⟩
  intro χ R l x _ s α δ ap dp t lim v
  apply direction D.T g I ap dp lim v
  intro h
  obtain ⟨sm,pos,c,b⟩ := s h
  have p : 0 < (R.raw l x).total :=
    Finset.sum_pos (fun j _ => pos.1 j) ⟨k,Finset.mem_univ k⟩
  obtain ⟨b₁,b₂⟩ := lt_min_iff.mp b
  obtain ⟨b₂,b₃⟩ := lt_min_iff.mp b₂
  have z : 1 < -log (R.raw l x).total := by
    have m := (log_lt_iff_lt_exp p).mpr b₃
    linarith
  exact ⟨sm,pos,p,by linarith,z,(div_pos (mul_pos p (lt_trans zero_lt_one z))
    (by norm_num : (0:ℝ)<2)).trans_le (small _ c b₁).1⟩

end SpatialBarrier.Entry

end


/-! ### EntryRescale (Part15) -/


section

open MeasureTheory Real
namespace SpatialBarrier.Entry

variable {X Y A : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {ν : Measure Y} {m : Measure X}

theorem scaledStep (W : A → ℝ) (l r : Y → A) (z V : X → A) (C : ℝ)
    (h : TestStep ν m (fun y => W (l y)) (fun y => W (r y))
      (fun x => fderiv ℝ W (z x) (V x)) C) {α : ℝ} (p : 0 ≤ α) :
    TestStep ν m (fun y => (α • W) (l y)) (fun y => (α • W) (r y))
      (fun x => fderiv ℝ (α • W) (z x) (V x)) (α*C) := by
  rw [fderiv_const_smul_field]
  refine ⟨h.left.const_mul α,h.right.const_mul α,h.rate.const_mul α,?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,smul_apply,integral_const_mul,
    ← mul_sub,← mul_add]
  exact mul_le_mul_of_nonneg_left h.bound p

end SpatialBarrier.Entry

end

