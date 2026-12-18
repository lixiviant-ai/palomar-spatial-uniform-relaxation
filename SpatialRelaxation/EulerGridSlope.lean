module

public import SpatialRelaxation.EulerGrid
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section
open Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {f : ℝ → ℝ}

private theorem grid_mvt {h : ℝ} (hp : 0 < h) (t : ℝ) (sm : ContDiff ℝ 1 f) :
    ∃ x ∈ Ioo ((⌊t/h⌋₊ : ℝ)*h) (((⌊t/h⌋₊ : ℝ)+1)*h),
      deriv f x = (f (((⌊t/h⌋₊ : ℝ)+1)*h)-f ((⌊t/h⌋₊ : ℝ)*h))/h := by
  have lt := mul_lt_mul_of_pos_right (lt_add_one (⌊t/h⌋₊ : ℝ)) hp
  obtain ⟨x,hx,e⟩ := exists_deriv_eq_slope f lt sm.continuous.continuousOn
    (sm.differentiable one_ne_zero).differentiableOn
  have diff : ((⌊t/h⌋₊ : ℝ)+1)*h - (⌊t/h⌋₊ : ℝ)*h = h := by
    rw [add_mul,one_mul,add_sub_cancel_left]
  rw [diff] at e
  exact ⟨x,hx,e⟩

theorem euler_grid_slope_bound {h t M : ℝ} (hp : 0 < h) (_ht : 0 ≤ t)
    (sm : ContDiff ℝ 1 f) (b : ∀ x ∈ Ici (0:ℝ), |deriv f x| ≤ M) :
    |(f (((⌊t/h⌋₊ : ℝ)+1)*h)-f ((⌊t/h⌋₊ : ℝ)*h))/h| ≤ M := by
  obtain ⟨x,hx,e⟩ := grid_mvt hp t sm
  rw [← e]
  exact b x ((mul_nonneg (Nat.cast_nonneg _) hp.le).trans hx.1.le)

variable {h : ℕ → ℝ} {t : ℝ}

theorem euler_grid_left (hp : ∀ j, 0 < h j) (hl : Tendsto h atTop (𝓝 0)) (ht : 0 ≤ t) :
    Tendsto (fun j => (⌊t/h j⌋₊ : ℝ)*h j) atTop (𝓝 t) := by
  have lo := (tendsto_const_nhds (x := t)).sub hl
  rw [sub_zero] at lo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds ?_ ?_
  · intro j
    have a := (div_lt_iff₀ (hp j)).mp (Nat.lt_floor_add_one (t / h j))
    rw [add_mul,one_mul] at a
    exact sub_le_iff_le_add.mpr a.le
  · intro j
    exact (le_div_iff₀ (hp j)).mp (Nat.floor_le (div_nonneg ht (hp j).le))

theorem euler_grid_right (hp : ∀ j, 0 < h j) (hl : Tendsto h atTop (𝓝 0)) (ht : 0 ≤ t) :
    Tendsto (fun j => ((⌊t/h j⌋₊ : ℝ)+1)*h j) atTop (𝓝 t) := by
  simpa only [add_mul,one_mul,add_zero] using (euler_grid_left hp hl ht).add hl

theorem euler_grid_slope (hp : ∀ j, 0 < h j) (hl : Tendsto h atTop (𝓝 0)) (ht : 0 ≤ t)
    (sm : ContDiff ℝ 1 f) :
    Tendsto (fun j => (f (((⌊t/h j⌋₊ : ℝ)+1)*h j)-f ((⌊t/h j⌋₊ : ℝ)*h j))/h j)
      atTop (𝓝 (deriv f t)) := by
  choose x hx eq using fun j => grid_mvt (hp j) t sm
  have lim : Tendsto x atTop (𝓝 t) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (euler_grid_left hp hl ht) (euler_grid_right hp hl ht)
    (fun j => (hx j).1.le) (fun j => (hx j).2.le)
  exact (((contDiff_one_iff_deriv.mp sm).2.tendsto t).comp lim).congr eq

end SpatialRDAttractor.Entry
