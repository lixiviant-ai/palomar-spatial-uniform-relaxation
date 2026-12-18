module

public import SpatialRelaxation.Cycle
public import SpatialRelaxation.HomogeneousGlobal
public import SpatialRelaxation.MeanCompact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory Real Set

namespace SpatialRDAttractor.Ray

/-- The reversible unit-rate pair A+B ⇌ 2A+2B. -/
noncomputable def network : Network (Fin 2) (Fin 2) where
  src := ![![1,1],![2,2]]
  dst := ![![2,2],![1,1]]
  k := fun _ => 1
  positive := fun _ => one_pos

theorem balanced : network.Balanced 1 := by
  refine ⟨fun _ => one_pos, fun f => ?_⟩
  simp [network, Network.flux, Network.monomial, Fin.sum_univ_succ, add_comm]

theorem field (u : Fin 2 → ℝ) (i : Fin 2) :
    network.field u i = u 0 * u 1 * (1-u 0 * u 1) := by
  fin_cases i <;>
    simp [network,Network.field,Network.flux,Network.monomial,Fin.sum_univ_succ,
      Fin.prod_univ_succ] <;> ring

theorem invariant_iff (w : Fin 2 → ℝ) : network.Invariant w ↔ w 1 = -w 0 := by
  constructor
  · intro h
    have a := h 0
    norm_num [network,Fin.sum_univ_succ] at a
    linarith
  intro h e
  fin_cases e <;> norm_num [network,Fin.sum_univ_succ,h]

theorem class_iff (u v : Fin 2 → ℝ) :
    network.SameClass u v ↔ u 0 - u 1 = v 0 - v 1 := by
  constructor
  · intro cls
    have a := cls ![1,-1] ((invariant_iff _).mpr rfl)
    simp [Fin.sum_univ_succ] at a
    linarith
  intro h w hw
  simp [Fin.sum_univ_succ]
  rw [(invariant_iff w).mp hw]
  linear_combination w 0 * h

theorem diagonal (u : Fin 2 → ℝ) :
    ((∀ i, 0 ≤ u i) ∧ network.SameClass u 1) ↔ ∃ x ≥ (0:ℝ), u = fun _ => x := by
  rw [class_iff]
  constructor
  · rintro ⟨nn,h⟩
    refine ⟨u 0, nn 0, ?_⟩
    funext i
    fin_cases i
    · rfl
    exact (sub_eq_zero.mp (h.trans (sub_self _))).symm
  rintro ⟨x,hx,rfl⟩
  exact ⟨fun _ => hx,by simp⟩

theorem equilibria (x : ℝ) (hx : 0 ≤ x) :
    network.field (fun _ => x) = 0 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    have eq := (field (fun _ => x) 0).symm.trans (congrFun h 0)
    change x*x*(1-x*x) = 0 at eq
    rcases mul_eq_zero.mp eq with h | h
    · exact .inl (by simpa using h)
    right
    nlinarith
  intro h
  funext i
  rw [field]
  rcases h with rfl | rfl <;> norm_num

theorem unbounded_class (R : ℝ) :
    ∃ u : Fin 2 → ℝ, network.SameClass u 1 ∧ ∀ i, 0 < u i ∧ R < u i := by
  let x := |R|+1
  have hp : 0 < x := by unfold x; positivity
  exact ⟨fun _ => x, ((diagonal _).mpr ⟨x,hp.le,rfl⟩).2,
    fun _ => ⟨hp, (le_abs_self R).trans_lt (lt_add_one _)⟩⟩

theorem bounded_means {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {v : X → Fin 2 → ℝ} {B : ℝ}
    (mv : Measurable v) (nn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ v x i)
    (fin : Integrable (fun x => entropy 1 (v x)) μ)
    (bound : (∫ x, entropy 1 (v x) ∂μ) ≤ B) (i : Fin 2) :
    (∫ x, v x i ∂μ) ≤ B + (exp 1 - 1) := by
  simpa using Entry.mean_bound balanced.1 mv nn fin bound i

theorem entropy_seed {x : ℝ} (hp : 0 < x) (hu : x ≤ 1) :
    entropy 1 (fun _ : Fin 2 => x) ≤ 2 := by
  simp [entropy,rel]
  linarith [mul_nonpos_of_nonneg_of_nonpos hp.le (log_nonpos hp.le hu)]

/-- Equal initial data produce a global homogeneous scalar trajectory,
with a common entropy ceiling even as the seed tends to zero. -/
theorem trajectory {x₀ : ℝ} (hp : 0 < x₀) (hu : x₀ ≤ 1) :
    ∃ x : ℝ → ℝ, x 0 = x₀ ∧ Continuous x ∧
      (∀ t ≥ (0:ℝ), HasDerivAt x (x t ^ 2 * (1 - x t ^ 2)) t) ∧
      (∀ t ≥ (0:ℝ), HasDerivAt (fun r _ => x r) (network.field (fun _ => x t)) t) ∧
      (∀ t ≥ (0:ℝ), 0 ≤ x t ∧ entropy 1 (fun _ : Fin 2 => x t) ≤ 2) := by
  obtain ⟨u,ini,ct,nn,ode,en⟩ := Network.global_reaction (m := fun _ => x₀)
    balanced (fun _ => hp.le)
  let x := fun t => u t 0
  have eq (t : ℝ) (ht : 0 ≤ t) : u t = fun _ => x t := by
    funext i
    have a : (∫ _ in (0:ℝ)..t, (0:ℝ)) = (u t i - u t 0) - (u 0 i - u 0 0) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => u s i - u s 0)
      · intro s hs
        rw [uIcc_of_le ht] at hs
        have d := ode s hs.1
        simpa only [field,sub_self] using! (hasDerivAt_pi.mp d i).sub (hasDerivAt_pi.mp d 0)
      exact intervalIntegrable_const
    simp [ini] at a
    exact (sub_eq_zero.mp a.symm)
  have dx (t) (ht : 0 ≤ t) : HasDerivAt x (x t ^ 2 * (1 - x t ^ 2)) t := by
    have d := hasDerivAt_pi.mp (ode t ht) 0
    rw [field, eq t ht] at d
    simpa only [sq] using d
  refine ⟨x,congrFun ini 0,(continuous_apply _).comp ct,dx,?_,?_⟩
  · intro t ht
    exact hasDerivAt_pi.mpr fun i => by rw [field]; simpa only [sq] using dx t ht
  intro t ht
  exact ⟨nn t ht 0,by rw [← eq t ht]; exact (en t ht).trans (entropy_seed hp hu)⟩

end SpatialRDAttractor.Ray
