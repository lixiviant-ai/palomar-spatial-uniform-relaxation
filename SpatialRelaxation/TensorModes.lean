module

public import SpatialRelaxation.TensorPathProfile


@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {H lo hi R T : ℝ} {q : S → ℝ} {φ : (S → ℝ) → ℝ}
    {τ h : ℕ → ℝ} {u : (Fin n → ℝ) → S → ℝ}

theorem tensor_mode_bounds (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (lp : 0 < lo)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) (hn : 0 ≤ H)
    (b : NeumannBasis U) (i : b.ι) :
    ∃ B K : ℝ, 0 ≤ K ∧ ∀ (τ : ℝ) (p : TensorPath U N q lo hi R τ H),
      (∀ j, |eulerProbe φ (b.e i) (p.w j)| ≤ B) ∧
      ∀ k : ℕ, (∑ j ∈ Finset.range k, |eulerProbe φ (b.e i) (p.w j) -
        eulerProbe φ (b.e i) (p.w (j+1))|) ≤ K*((k:ℝ)*τ + H) := by
  let _ := domainProbability op bd ne
  obtain ⟨M,mp,mb⟩ := b.bounded op bd ne lip i
  obtain ⟨A,ha⟩ := kg.exists_bound_of_continuous sm.continuous
  obtain ⟨K,kp,var⟩ := tensor_variation (U := U) hi R sm kg mp.le hq lp
  let a := fun x k => (b.w i).val.snd k x
  have y : 0 ≤ probeCost U a := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨M*|A|,K*(1+probeCost U a),by positivity,?_⟩
  intro τ p
  constructor
  · intro j
    unfold eulerProbe
    refine (abs_integral_le_integral_abs).trans ?_
    have h : ∀ᵐ x ∂domainMeasure U, |b.e i x * φ ((p.w j).val x)| ≤ M*|A| := by
      filter_upwards [mb] with x hx
      rw [abs_mul]
      exact mul_le_mul hx ((ha _).trans (le_abs_self _)) (abs_nonneg _) mp.le
    simpa using integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (integrable_const _) h
  intro k
  refine (var τ H p _ a (Lp.stronglyMeasurable _).measurable (b.gradient i) mb k).trans ?_
  rw [mul_assoc K]
  apply mul_le_mul_of_nonneg_left _ kp.le
  nlinarith [mul_nonneg y hn]

theorem tensor_modes_select {I : Type*} [Countable I]
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (lp : 0 < lo)
    (φ : I → (S → ℝ) → ℝ) (sm : ∀ l, ContDiff ℝ ∞ (φ l))
    (kg : ∀ l, HasCompactSupport (φ l)) (hn : 0 ≤ H)
    (b : NeumannBasis U) (p : ∀ m, TensorPath U N q lo hi R (τ m) H) (tu : ∀ m, τ m ≤ 1) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ l i, ∀ᵐ t : ℝ, ∃ y : ℝ,
      Tendsto (fun j => eulerProbe (φ l) (b.e i) ((p (σ j)).sliceAt t)) atTop (𝓝 y) := by
  let _ := b.countable_modes
  let x := fun z : I × b.ι => fun m j => eulerProbe (φ z.1) (b.e z.2) ((p m).w j)
  have h (z : I × b.ι) := tensor_mode_bounds (hi := hi) (R := R) op bd ne lip hq lp (sm z.1) (kg z.1) hn b z.2
  obtain ⟨σ,inc,c⟩ := euler_select (H := H) x (fun m => (p m).tp) tu (fun z => by
    obtain ⟨B,K,kp,hz⟩ := h z
    exact ⟨B,K,kp,fun m => hz _ (p m)⟩)
  exact ⟨σ,inc,fun l i => c (l,i)⟩

end SpatialRDAttractor.Entry


