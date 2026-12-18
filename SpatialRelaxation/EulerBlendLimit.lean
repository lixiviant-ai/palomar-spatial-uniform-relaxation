module

public import SpatialRelaxation.EulerNodeBlend
public import SpatialRelaxation.EulerCylinder

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {τ T M : ℝ} {r : ℕ → ℕ → ℝ → ℝ} {b : ℕ → (Fin n → ℝ) → ℝ}

noncomputable def cellRamp (τ : ℝ) (j : ℕ) (t : ℝ) :=
  max 0 (min 1 ((t-j*τ)/τ))

noncomputable def cellSlope (τ : ℝ) (j : ℕ) :=
  (Ico ((j:ℝ)*τ) (((j:ℝ)+1)*τ)).indicator (fun _ => 1/τ)

noncomputable def cellBlend (τ : ℝ) (m : ℕ) (b : ℕ → (Fin n → ℝ) → ℝ)
    (z : ℝ × (Fin n → ℝ)) :=
  nodeBlend m (cellRamp τ) (fun j => b j z.2) z.1

theorem blend_pair_limit (m : ℕ) (tp : 0 < τ)
    (sm : ∀ l j, ContDiff ℝ 1 (r l j))
    (lo : ∀ l (j : ℕ) t, t ≤ j*τ → r l j t = 0)
    (hi : ∀ l (j : ℕ) t, ((j:ℝ)+1)*τ ≤ t → r l j t = 1)
    (hr : ∀ l j t, r l j t ∈ Icc (0:ℝ) 1)
    (lim : ∀ j t, Tendsto (fun l => r l j t) atTop (𝓝 (cellRamp τ j t)))
    (cb : ∀ j, Continuous (b j)) (bb : ∀ j x, |b j x| ≤ M)
    {u : ℝ × (Fin n → ℝ) → ℝ} (hu : Integrable u (cylMeasure U T)) :
    Tendsto (fun l => ∫ z, nodeBlend m (r l) (fun j => b j z.2) z.1 * u z ∂cylMeasure U T)
      atTop (𝓝 (∫ z, cellBlend τ m b z * u z ∂cylMeasure U T)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => M * ‖u z‖) ?_
    (hu.norm.const_mul M) ?_ ?_
  · intro l
    have cr (j) := (sm l j).continuous
    have c : Continuous (fun z : ℝ × (Fin n → ℝ) =>
        nodeBlend m (r l) (fun j => b j z.2) z.1) := by unfold nodeBlend; fun_prop
    exact c.aestronglyMeasurable.mul hu.aestronglyMeasurable
  · intro l
    refine ae_of_all _ fun z => ?_
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (nodeBlend_bound tp (lo l) (hi l) (hr l)
      (b := fun j => b j z.2) (fun j => bb j z.2) m z.1) (norm_nonneg _)
  · refine ae_of_all _ fun z => ?_
    exact (tendsto_const_nhds.add (tendsto_finsetSum (Finset.range m) fun j _ =>
      (lim j z.1).mul_const (b (j+1) z.2-b j z.2))).mul_const (u z)

theorem blend_deriv_bound (m : ℕ) (tp : 0 < τ)
    (sm : ∀ l j, ContDiff ℝ 1 (r l j))
    (dr : ∀ l j t, |deriv (r l j) t| ≤ 2/τ)
    (bb : ∀ j x, |b j x| ≤ M) (l : ℕ) (t : ℝ) (x : Fin n → ℝ) :
    |deriv (nodeBlend m (r l) (fun j => b j x)) t| ≤ m * (2/τ * (M+M)) := by
  rw [(nodeBlend_deriv (sm l) _ _ _).deriv]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hx (j : ℕ) : |deriv (r l j) t * (b (j+1) x-b j x)| ≤ 2/τ*(M+M) := by
    rw [abs_mul]
    exact mul_le_mul (dr l j t) ((abs_sub _ _).trans (add_le_add (bb _ x) (bb _ x)))
      (abs_nonneg _) (by positivity)
  simpa using Finset.sum_le_sum (s := Finset.range m) fun j _ => hx j

theorem blend_deriv_limit (m : ℕ) (tp : 0 < τ)
    (sm : ∀ l j, ContDiff ℝ 1 (r l j))
    (dr : ∀ l j t, |deriv (r l j) t| ≤ 2/τ)
    (dl : ∀ j, ∀ᵐ t ∂volume, Tendsto (fun l => deriv (r l j) t) atTop (𝓝 (cellSlope τ j t)))
    (cb : ∀ j, Continuous (b j)) (bb : ∀ j x, |b j x| ≤ M)
    {u : ℝ × (Fin n → ℝ) → ℝ} (hu : Integrable u (cylMeasure U T)) :
    Tendsto (fun l => ∫ z, deriv (nodeBlend m (r l) (fun j => b j z.2)) z.1 *
      u z ∂cylMeasure U T) atTop (𝓝 (∫ z, (∑ j ∈ Finset.range m,
        cellSlope τ j z.1 * (b (j+1) z.2-b j z.2)) * u z ∂cylMeasure U T)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => (m:ℝ)*(2/τ*(M+M))*‖u z‖)
    ?_ (hu.norm.const_mul _) ?_ ?_
  · intro l
    have cr (j) := (sm l j).continuous_deriv le_rfl
    have c : Continuous (fun z : ℝ × (Fin n → ℝ) =>
        deriv (nodeBlend m (r l) (fun j => b j z.2)) z.1) := by
      simp_rw [(nodeBlend_deriv (sm l) _ _ _).deriv]
      fun_prop
    exact c.aestronglyMeasurable.mul hu.aestronglyMeasurable
  · intro l
    refine ae_of_all _ fun z => ?_
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (blend_deriv_bound m tp sm dr bb l z.1 z.2) (norm_nonneg _)
  · have ae : ∀ᵐ z ∂cylMeasure U T, ∀ j, Tendsto (fun l => deriv (r l j) z.1) atTop
        (𝓝 (cellSlope τ j z.1)) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae (ae_all_iff.mpr dl))
    filter_upwards [ae] with z hz
    simp_rw [(nodeBlend_deriv (sm _) _ _ _).deriv]
    exact (tendsto_finsetSum (Finset.range m) fun j _ =>
      (hz j).mul_const (b (j+1) z.2-b j z.2)).mul_const (u z)

end SpatialRDAttractor.Entry
