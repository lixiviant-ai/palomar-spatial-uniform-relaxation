module

public import SpatialRelaxation.NeumannTail
public import SpatialRelaxation.NeumannDyadic

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

theorem integral_eventual_majorants {f : X → ℝ} (mf : AEStronglyMeasurable f ν)
    (nn : ∀ x, 0 ≤ f x) (g : ℕ → X → ℝ) (ig : ∀ m, Integrable (g m) ν)
    (ng : ∀ m x, 0 ≤ g m x) {B : ℝ} (bd : ∀ m, (∫ x, g m x ∂ν) ≤ B)
    (h : ∀ x, ∀ᶠ m in atTop, f x ≤ g m x) :
    Integrable f ν ∧ (∫ x, f x ∂ν) ≤ B := by
  have b : (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ≤ ENNReal.ofReal B := by
    refine (lintegral_mono (g := fun x => liminf (fun m => ENNReal.ofReal (g m x)) atTop)
      fun x => le_liminf_of_le (by isBoundedDefault) ((h x).mono fun _ hh => ENNReal.ofReal_le_ofReal hh)).trans ?_
    refine (lintegral_liminf_le' (f := fun m x => ENNReal.ofReal (g m x))
      fun m => (ig m).aestronglyMeasurable.aemeasurable.ennreal_ofReal).trans ?_
    refine liminf_le_of_frequently_le' (.of_forall fun m => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (ig m) (ae_of_all _ (ng m))]
    exact ENNReal.ofReal_le_ofReal (bd m)
  have i : Integrable f ν := by
    refine ⟨mf,?_⟩
    unfold HasFiniteIntegral
    simp only [Real.enorm_eq_ofReal (nn _)]
    exact b.trans_lt ENNReal.ofReal_lt_top
  have bp := (integral_nonneg (ng 0) (μ := ν)).trans (bd 0)
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ nn)] at b
  exact ⟨i,(ENNReal.ofReal_le_ofReal_iff bp).mp b⟩

theorem dyadic_gain [IsFiniteMeasure ν] (n : ℕ) {v : X → ℝ} (hv : MemLp v 2 ν)
    (mass : (∫ x, v x^2 ∂ν) ≤ 1) {C : ℝ} (cp : 0 < C)
    (tail : ∀ i : ℕ, (2:ℝ)^i * excessSq ν v (((2:ℝ)^i)^(n+1)) ≤ C * ((1/2:ℝ)^i)) :
    Integrable (fun x => max (v x) 0 ^ (2+1/((n:ℝ)+1) : ℝ)) ν ∧
    (∫ x, max (v x) 0 ^ (2+1/((n:ℝ)+1) : ℝ) ∂ν) ≤ 16*(1+2*C) := by
  let k (i : ℕ) := ((2:ℝ)^i)^(n+1)
  let g (i : ℕ) (x : X) := (2:ℝ)^i * max (v x - k i) 0 ^ 2
  have ig (i) : Integrable (g i) ν := (excess_mem hv (k i)).integrable_sq.const_mul _
  have is (m) := integrable_finsetSum (Finset.range m) (fun i _ => ig i)
  refine integral_eventual_majorants
    ((hv.aestronglyMeasurable.aemeasurable.max aemeasurable_const).pow_const _).aestronglyMeasurable
    (fun x => Real.rpow_nonneg (le_max_right _ _) _)
    (fun m x => 16*(v x^2 + ∑ i ∈ Finset.range m, g i x))
    (fun m => (hv.integrable_sq.add (is m)).const_mul _) ?_ ?_ ?_
  · intro m x
    unfold g
    positivity
  · intro m
    rw [integral_const_mul,integral_add hv.integrable_sq (is m),
      integral_finsetSum _ (fun i _ => ig i)]
    refine mul_le_mul_of_nonneg_left (add_le_add mass ?_) (by norm_num)
    have z : HasSum (fun i : ℕ => C * (1/2:ℝ)^i) (2*C) := by
      convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left C using 1
      ring
    refine (Finset.sum_le_sum fun i _ => ?_).trans ((z.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq z.tsum_eq)
    unfold g
    rw [integral_const_mul]
    exact tail i
  intro x
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually
    (eventually_ge_atTop (max (v x) 0))] with m hm
  have b : max (v x) 0 ≤ 2*k m := by
    have q := le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := m)) (Nat.succ_ne_zero n)
    exact hm.trans (q.trans (by exact le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2)))
  by_cases vx : 0 ≤ v x
  · rw [max_eq_left vx] at b ⊢
    exact neumann_dyadic n vx m b
  rw [max_eq_right (not_le.mp vx).le,Real.zero_rpow (by positivity)]
  unfold g
  positivity

end SpatialRDAttractor.Entry

