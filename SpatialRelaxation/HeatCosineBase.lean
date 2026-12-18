module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Real MeasureTheory Set Filter Topology

namespace SpatialRDAttractor.Cycle

noncomputable section

def mode (L : ℝ) (n : ℕ) (x : ℝ) := cos ((n:ℝ)*(π/L)*x)

def cosineCoeff (L : ℝ) (c : ℝ → ℝ) (n : ℕ) :=
  (∫ x in Ioc 0 L, c x * mode L n x) / L

variable {L : ℝ} {c : ℝ → ℝ}

@[simp] theorem mode_zero (L x : ℝ) : mode L 0 x = 1 := by simp [mode]

theorem mode_cont (L : ℝ) (n : ℕ) : Continuous (mode L n) := by unfold mode; fun_prop

theorem mode_le (L : ℝ) (n : ℕ) (x : ℝ) : |mode L n x| ≤ 1 := abs_cos_le_one _

theorem mode_integrable (L : ℝ) (n : ℕ) : IntegrableOn (mode L n) (Ioc 0 L) :=
  (mode_cont L n).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem mode_mul_integrable (L : ℝ) (n m : ℕ) :
    IntegrableOn (fun x => mode L n x * mode L m x) (Ioc 0 L) :=
  ((mode_cont L n).mul (mode_cont L m)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem cosineCoeff_zero (L : ℝ) (c : ℝ → ℝ) :
    cosineCoeff L c 0 = (∫ x in Ioc 0 L, c x) / L := by simp [cosineCoeff]

theorem cosineCoeff_bound (hL : 0 < L) (ic : IntegrableOn c (Ioc 0 L))
    (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x) (n : ℕ) :
    |cosineCoeff L c n| ≤ cosineCoeff L c 0 := by
  rw [cosineCoeff_zero,cosineCoeff,abs_div,abs_of_pos hL]
  apply div_le_div_of_nonneg_right _ hL.le
  refine abs_integral_le_integral_abs.trans (integral_mono_ae ?_ ic ?_)
  · refine Integrable.abs (ic.mono' (ic.aestronglyMeasurable.mul
      (mode_cont L n).aestronglyMeasurable) ?_)
    filter_upwards [nc] with x hx
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hx]
    exact mul_le_of_le_one_right hx (mode_le _ _ _)
  · filter_upwards [nc] with x hx
    rw [abs_mul,abs_of_nonneg hx]
    exact mul_le_of_le_one_right hx (mode_le _ _ _)

private theorem mode_integral_int (hL : 0 < L) (k : ℤ) (hk : k ≠ 0) :
    (∫ x in Ioc 0 L, cos ((k:ℝ)*(π/L)*x)) = 0 := by
  have nz : (k:ℝ)*(π/L) ≠ 0 := mul_ne_zero (by exact_mod_cast hk) (by positivity)
  rw [← intervalIntegral.integral_of_le hL.le,intervalIntegral.integral_comp_mul_left _ nz,
    integral_cos,show (k:ℝ)*(π/L)*L = k*π by field_simp]
  simp

theorem mode_orthogonal (hL : 0 < L) (n m : ℕ) (ne : n ≠ m) :
    (∫ x in Ioc 0 L, mode L n x * mode L m x) = 0 := by
  let f := fun k : ℤ => fun x : ℝ => cos ((k:ℝ)*(π/L)*x)
  have i (k) : IntegrableOn (f k) (Ioc 0 L) :=
    (show Continuous (f k) by unfold f; fun_prop).continuousOn.integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have e (x) : mode L n x * mode L m x = (f (n+m) x + f (n-m) x)/2 := by
    unfold mode f
    rw [Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,add_mul,sub_mul,
      add_mul,sub_mul,cos_add,cos_sub]
    ring
  simp_rw [e]
  rw [integral_div,integral_add (i _) (i _),show (∫ x in Ioc 0 L, f (n+m) x) = 0 from
    mode_integral_int hL _ (by omega),show (∫ x in Ioc 0 L, f (n-m) x) = 0 from
    mode_integral_int hL _ (by omega)]
  norm_num

theorem mode_self (hL : 0 < L) (n : ℕ) (hn : n ≠ 0) :
    (∫ x in Ioc 0 L, mode L n x * mode L n x) = L/2 := by
  have nz : (n:ℝ)*(π/L) ≠ 0 := mul_ne_zero (by exact_mod_cast hn) (by positivity)
  simp_rw [mode,← sq]
  rw [← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) nz,
    integral_cos_sq,show (n:ℝ)*(π/L)*L = n*π by field_simp]
  simp
  field_simp

end
end SpatialRDAttractor.Cycle
