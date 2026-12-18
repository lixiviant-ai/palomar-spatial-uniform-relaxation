module

public import SpatialRelaxation.NeumannFlux
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {n : ℕ} {T : ℝ} {g : ℝ × X → Fin n → ℝ}

theorem cylinder_integrable {r : X → Fin n → ℝ}
    (mr : ∀ k, MemLp (fun x => r x k) 2 μ)
    (mg : ∀ k, MemLp (fun z => g z k) 2 ((volume.restrict (Ioc 0 T)).prod μ)) :
    Integrable (fun y => ∑ k, r y.2 k * g y k) ((volume.restrict (Ioc 0 T)).prod μ) :=
  integrable_finsetSum _ fun k _ => ((mr k).comp_snd _).integrable_mul (mg k)

variable {r : ℕ → X → Fin n → ℝ}

theorem cylinder_pairing_signed (ht : 0 < T)
    (mr : ∀ j k, MemLp (fun x => r j x k) 2 μ)
    (mg : ∀ k, MemLp (fun z => g z k) 2 ((volume.restrict (Ioc 0 T)).prod μ))
    (lim : Tendsto (fun j => ∫ x, ∑ k, (r j x k)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ y, ∑ k, r j y.2 k * g y k ∂((volume.restrict (Ioc 0 T)).prod μ))
      atTop (𝓝 0) := by
  let τ := volume.restrict (Ioc (0:ℝ) T)
  let ν := τ.prod μ
  have i : Integrable (fun y => ∑ k, g y k ^ 2) ν :=
    integrable_finsetSum _ fun k _ => (mg k).integrable_sq
  have m (j k) : MemLp (fun y => r j y.2 k) 2 ν := (mr j k).comp_snd τ
  have e (j) : (∫ y, ∑ k, (r j y.2 k)^2 ∂ν) = T * (∫ x, ∑ k, (r j x k)^2 ∂μ) := by
    rw [integral_prod _ (integrable_finsetSum _ fun k _ => (m j k).integrable_sq)]
    simp only [τ,setIntegral_const,Real.volume_real_Ioc_of_le ht.le,sub_zero,smul_eq_mul]
  have b (j) : (∫ y, ∑ k, r j y.2 k * g y k ∂ν)^2 ≤
      (T * (∫ x, ∑ k, (r j x k)^2 ∂μ)) * (∫ y, ∑ k, g y k ^ 2 ∂ν) := by
    have h := shell_pairing (r := fun y => r j y.2) (z := fun _ => 1) (m j) mg
      (Eventually.of_forall fun _ h => (h rfl).elim) (by simpa using i)
    rw [← e j]
    simpa only [one_pow,one_mul] using h
  have a := (lim.const_mul T).mul_const (∫ y, ∑ k, g y k ^ 2 ∂ν)
  rw [mul_zero,zero_mul] at a
  have q := squeeze_zero (fun j => sq_nonneg _) b a
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.norm_eq_abs] using q.sqrt

theorem cylinder_pairing (ht : 0 < T)
    (mr : ∀ j k, MemLp (fun x => r j x k) 2 μ)
    (mg : ∀ k, MemLp (fun z => g z k) 2 ((volume.restrict (Ioc 0 T)).prod μ))
    (lim : Tendsto (fun j => ∫ x, ∑ k, (r j x k)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ t in (0:ℝ)..T, |∫ x, ∑ k, r j x k * g (t,x) k ∂μ|) atTop (𝓝 0) := by
  let a := fun j x k => |r j x k|
  let b := fun y k => |g y k|
  have ma (j k) : MemLp (fun x => a j x k) 2 μ := by
    simpa only [a,Real.norm_eq_abs] using (mr j k).norm
  have mb (k) : MemLp (fun y => b y k) 2 ((volume.restrict (Ioc 0 T)).prod μ) := by
    simpa only [b,Real.norm_eq_abs] using (mg k).norm
  have l := cylinder_pairing_signed (r := a) (g := b) ht ma mb (by simpa only [a,sq_abs] using lim)
  simp_rw [intervalIntegral.integral_of_le ht.le]
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun j => ?_) l
  have i := cylinder_integrable (r := a j) (g := b) (ma j) mb
  rw [integral_prod _ i]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    i.integral_prod_left ?_
  filter_upwards [i.prod_right_ae] with t it
  refine abs_integral_le_integral_abs.trans
    (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) it ?_)
  filter_upwards with x
  simpa only [abs_mul,a,b] using
    (Finset.abs_sum_le_sum_abs (fun k => r j x k * g (t,x) k) Finset.univ)

end SpatialRDAttractor.Entry
