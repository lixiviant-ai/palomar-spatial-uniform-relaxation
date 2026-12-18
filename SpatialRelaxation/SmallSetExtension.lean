module

public import SpatialRelaxation.SobolevApprox
public import Mathlib.Tactic.Linarith

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry

private theorem square_compare {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v f : X → ℝ} (hv : MemLp v 2 μ) (hf : MemLp f 2 μ) :
    (∫ x, v x ^ 2 ∂μ) ≤ 2 * (∫ x, (v x - f x)^2 ∂μ) + 2 * (∫ x, f x ^ 2 ∂μ) := by
  have a : Integrable (fun x => (v x - f x)^2) μ := (hv.sub hf).integrable_sq
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (a.const_mul _) (hf.integrable_sq.const_mul _)]
  apply integral_mono hv.integrable_sq ((a.const_mul _).add (hf.integrable_sq.const_mul _))
  intro x
  change v x ^ 2 ≤ 2 * (v x - f x) ^ 2 + 2 * f x ^ 2
  nlinarith [sq_nonneg (v x - 2 * f x)]

variable {n : ℕ} {μ : Measure (Fin n → ℝ)}

private theorem grad_compare {v f : (Fin n → ℝ) → Fin n → ℝ}
    (hv : ∀ k, MemLp (fun x => v x k) 2 μ) (hf : ∀ k, MemLp (fun x => f x k) 2 μ) :
    (∫ x, ∑ k, v x k ^ 2 ∂μ) ≤ 2 * (∫ x, ∑ k, (v x k - f x k)^2 ∂μ) +
      2 * (∫ x, ∑ k, f x k ^ 2 ∂μ) := by
  rw [integral_finsetSum _ (fun k _ => (hv k).integrable_sq),
    integral_finsetSum _ (fun k _ => (show Integrable (fun x => (v x k - f x k)^2) μ from ((hv k).sub (hf k)).integrable_sq)),
    integral_finsetSum _ (fun k _ => (hf k).integrable_sq),Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => square_compare (hv k) (hf k)

/-- A small-set estimate for ambient smooth functions passes through the
strong Sobolev completion. A factor four avoids sharp norm continuity. -/
theorem SobolevGradient.small_set {v : (Fin n → ℝ) → ℝ} {p : (Fin n → ℝ) → Fin n → ℝ}
    (h : SobolevGradient μ v p) {C : ℝ} (hc : 0 ≤ C)
    (smooth : ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f →
      ∀ D, MeasurableSet D → ∀ t : ℝ, 0 < t → t ≤ 1/2 →
        (∫ x in D, f x ^ 2 ∂μ) ≤ C * (t^2 * (∫ x, ∑ k, coordGradient f x k ^ 2 ∂μ) +
          μ.real D / t^n * (∫ x, f x ^ 2 ∂μ)))
    (D : Set (Fin n → ℝ)) (hd : MeasurableSet D) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) :
    (∫ x in D, v x ^ 2 ∂μ) ≤ 4*C * (t^2 * (∫ x, ∑ k, p x k ^ 2 ∂μ) +
      μ.real D / t^n * (∫ x, v x ^ 2 ∂μ)) := by
  obtain ⟨hv,hp,f,sm,fv,fp,val,grad⟩ := h
  let M := ∫ x, v x ^ 2 ∂μ
  let G := ∫ x, ∑ k, p x k ^ 2 ∂μ
  let a := μ.real D / t^n
  have ha : 0 ≤ a := div_nonneg measureReal_nonneg (by positivity)
  have lim := (val.const_mul 2).add ((((grad.const_mul 2).add_const (2*G)).const_mul (t^2) |>.add
    (((val.const_mul 2).add_const (2*M)).const_mul a)).const_mul (2*C))
  have e : 2 * 0 + 2*C * (t^2 * (2*0 + 2*G) + a * (2*0 + 2*M)) =
      4*C * (t^2 * G + a * M) := by ring
  rw [e] at lim
  refine ge_of_tendsto lim (Eventually.of_forall fun j => ?_)
  have vj := square_compare (μ := μ.restrict D) (hv.restrict D) ((fv j).restrict D)
  have av : Integrable (fun x => (v x - f j x)^2) μ := (hv.sub (fv j)).integrable_sq
  have aj := integral_mono_measure (Measure.restrict_le_self (μ := μ) (s := D))
    (ae_of_all _ fun x => sq_nonneg (v x - f j x)) av
  have bj := square_compare (fv j) hv
  simp_rw [show ∀ x, (f j x - v x)^2 = (v x - f j x)^2 from fun x => by ring] at bj
  have cj := grad_compare (v := coordGradient (f j)) (f := p) (fp j) hp
  have up := (smooth _ (sm j) D hd t ht ht').trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left cj (sq_nonneg t)) (mul_le_mul_of_nonneg_left bj ha)) hc)
  refine vj.trans (add_le_add (mul_le_mul_of_nonneg_left aj (by norm_num)) ?_)
  rw [mul_assoc 2 C]
  exact mul_le_mul_of_nonneg_left up (by norm_num)

end SpatialRDAttractor.Entry

