module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Tactic.Linarith

@[expose] public section
open MeasureTheory Set Real Filter Topology

namespace SpatialRDAttractor.Entry

private theorem root_mem {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) (nf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    MemLp (fun x => Real.sqrt (f x)) 2 μ := by
  apply (memLp_two_iff_integrable_sq
    (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).mpr
  apply hf.congr
  filter_upwards [nf] with x hx
  exact (Real.sq_sqrt hx).symm

private theorem root_est {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (Real.sqrt (a + d) - Real.sqrt b)^2 ≤ |a-b| + d := by
  have h := Real.sq_sqrt (add_nonneg ha hd)
  have k := Real.sq_sqrt hb
  rcases le_total (Real.sqrt (a + d)) (Real.sqrt b) with e | e
  · nlinarith only [h,k,hd,neg_le_abs (a-b),mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg (a + d))]
  · nlinarith only [h,k,le_abs_self (a-b),mul_le_mul_of_nonneg_left e (Real.sqrt_nonneg b)]

/-- Strong L¹ convergence of concentrations gives strong L² convergence
of the square roots, even with a vanishing nonnegative regularization. -/
theorem euler_root_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {u : ℕ → X → ℝ} {v : X → ℝ} {δ : ℕ → ℝ}
    (dp : ∀ j, 0 ≤ δ j) (dt : Tendsto δ atTop (𝓝 0))
    (nn : ∀ j, ∀ᵐ x ∂μ, 0 ≤ u j x) (nv : ∀ᵐ x ∂μ, 0 ≤ v x)
    (iu : ∀ j, Integrable (u j) μ) (iv : Integrable v μ)
    (l : Tendsto (fun j => ∫ x, |u j x - v x| ∂μ) atTop (𝓝 0)) :
    (∀ j, MemLp (fun x => Real.sqrt (u j x + δ j)) 2 μ) ∧
      MemLp (fun x => Real.sqrt (v x)) 2 μ ∧
      Tendsto (fun j => ∫ x, (Real.sqrt (u j x + δ j) - Real.sqrt (v x))^2 ∂μ)
        atTop (𝓝 0) := by
  have hu (j) : MemLp (fun x => Real.sqrt (u j x + δ j)) 2 μ := by
    apply root_mem ((iu j).add (integrable_const (δ j)))
    filter_upwards [nn j] with x hx
    exact add_nonneg hx (dp j)
  have hv := root_mem iv nv
  refine ⟨hu,hv,?_⟩
  have lim := l.add (dt.const_mul (μ.real univ))
  rw [mul_zero,add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun j => integral_nonneg fun x => sq_nonneg _) (fun j => ?_)
  have ia : Integrable (fun x => |u j x - v x|) μ := ((iu j).sub iv).abs
  have ib : Integrable (fun _ : X => δ j) μ := integrable_const _
  calc
    _ ≤ ∫ x, |u j x - v x| + δ j ∂μ := by
      refine integral_mono_ae ((hu j).sub hv).integrable_sq (ia.add ib) ?_
      filter_upwards [nn j,nv] with x hx hy
      exact root_est hx hy (dp j)
    _ = _ := by rw [integral_add ia ib,integral_const,smul_eq_mul]

end SpatialRDAttractor.Entry
