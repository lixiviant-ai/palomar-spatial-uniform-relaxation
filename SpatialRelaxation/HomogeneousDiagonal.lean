module

public import SpatialRelaxation.StrongAttraction
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Spatially constant trajectories with scalar diffusion for each species. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q d : S → ℝ} {lo hi B : ℝ} {u : ℝ → S → ℝ}

noncomputable def homogeneousFlow (d : S → ℝ) (u : ℝ → S → ℝ) : SpatialFlow S n where
  A _ _ i k l := if k = l then d i else 0
  b _ _ := 0
  initial _ := u 0
  u t _ := u t
  p _ _ := 0

omit [Fintype S] in
theorem homogeneous_drift (U : Set (Fin n → ℝ)) (d : S → ℝ) (u : ℝ → S → ℝ) :
    (homogeneousFlow d u).DriftBound U :=
  ⟨measurable_const, fun _ _ => ⟨0, Eventually.of_forall fun _ => (show ‖(0 : Fin n → ℝ)‖ = 0 from norm_zero).le⟩⟩

omit [Fintype S] in
theorem homogeneous_represents (U : Set (Fin n → ℝ)) [IsFiniteMeasure (domainMeasure U)]
    (d : S → ℝ) (ct : Continuous u) :
    (homogeneousFlow d u).Represents U
      (fun i t => Lp.const 1 (domainMeasure U) (u t i)) := by
  intro i
  refine ⟨?_,Lp.coeFn_const _ _ _,Eventually.of_forall fun _ _ => Lp.coeFn_const _ _ _⟩
  exact (Lp.constL 1 (domainMeasure U) ℝ : ℝ →L[ℝ] Lp ℝ 1 (domainMeasure U)).continuous.comp
    ((continuous_apply i).comp ct)

omit [Fintype S] in
theorem homogeneous_elliptic (hl : 0 < lo) (lh : lo ≤ hi)
    (hd : ∀ i, lo ≤ d i ∧ d i ≤ hi) :
    Elliptic (n := n) lo hi (fun i k l => if k = l then d i else 0) := by
  have eq (i : S) (v : Fin n → ℝ) :
      (∑ k, v k * (∑ l, (if k = l then d i else 0) * v l)) = d i * ∑ k, v k ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    ring
  refine ⟨hl,lh,fun i k l => by
    by_cases h : k = l
    · subst l; rfl
    rw [ite_eq_right h, ite_eq_right (Ne.symm h)],?_,?_⟩
  · intro i v
    rw [eq]
    exact mul_le_mul_of_nonneg_right (hd i).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro i v
  rw [eq]
  exact mul_le_mul_of_nonneg_right (hd i).2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem constant_gradient (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ] (c : ℝ) :
    SobolevGradient μ (fun _ => c) (fun _ _ => 0) := by
  refine ⟨memLp_const _,fun _ => memLp_const _,fun _ _ => c,fun _ => contDiff_const,
    fun _ => memLp_const _,?_,?_,?_⟩
  · intro j k
    simp [coordGradient]
  · simp
  simp [coordGradient]

theorem homogeneous_admitted_of_weak (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (hl : 0 < lo) (lh : lo ≤ hi)
    (hd : ∀ i, lo ≤ d i ∧ d i ≤ hi) (ct : Continuous u)
    (nn : ∀ t ≥ (0:ℝ), ∀ i, 0 ≤ u t i)
    (bound : entropy q (u 0) ≤ B) (cls : N.SameClass (u 0) q)
    (weak : WeakIdentity (domainMeasure U) N (homogeneousFlow d u).A
      (fun _ _ => 0) (fun _ => u 0) (fun t _ => u t) (fun _ _ => 0)) :
    (homogeneousFlow d u).Admitted U N q lo hi B := by
  let _ := domainProbability op bd conn.nonempty
  refine ⟨⟨weak,⟨U,bd,domainSupport op⟩,ct.measurable.comp measurable_fst,
      measurable_const,measurable_const,fun _ _ => Eventually.of_forall fun _ =>
      homogeneous_elliptic hl lh hd,fun _ _ => integrable_const (‖(0 : Fin n → S → ℝ)‖^2)⟩,
    measurable_const,Eventually.of_forall fun _ => nn 0 le_rfl,integrable_const (entropy q (u 0)),
    Eventually.of_forall fun t ht => Eventually.of_forall fun _ => nn t ht,
    Eventually.of_forall fun t i => constant_gradient _ √(u t i),?_,?_⟩
  · simpa [homogeneousFlow] using bound
  simpa [homogeneousFlow] using cls

end SpatialRDAttractor.Entry

