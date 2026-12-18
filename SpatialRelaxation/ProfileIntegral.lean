module

public import SpatialRelaxation.ProfileDual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section
open MeasureTheory Real
namespace SpatialRDAttractor.Entry

variable {S X : Type*} [Fintype S] [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {q : S → ℝ} {z u : X → S → ℝ} {r a : ℝ}

/-- Integrated dual test in entropy coordinates. No logarithm of a
reconstructed spatial profile or positivity of u is required. -/
theorem profile_integral (hq : ∀ i, 0 < q i)
    (nn : ∀ᵐ x ∂ν, ∀ i, 0 ≤ u x i)
    (iu : ∀ i, Integrable (fun x => u x i) ν)
    (iz : ∀ i, Integrable (fun x => z x i) ν)
    (ie : Integrable (fun x => entropy q (u x)) ν)
    (ip : ∀ i, Integrable (fun x => z x i*((u x i-q i)/√(q i))) ν)
    (isq : ∀ i, Integrable (fun x => z x i^2) ν)
    (small : ∀ᵐ x ∂ν, ∀ i, |z x i / √(q i)| ≤ r)
    (ap : 0 ≤ a) (ar : a ≤ r) (hr : 2*r ≤ 1) :
    a*(∑ i, ∫ x, |u x i-q i-√(q i)*z x i| ∂ν) ≤
      (∫ x, entropy q (u x) ∂ν) -
      (∑ i, ∫ x, z x i*((u x i-q i)/√(q i)) ∂ν) +
      (∑ i, ∫ x, z x i^2 ∂ν)/2 + (∑ i, q i)*(a^2/2+8*r^3) := by
  let R := fun i x => |u x i-q i-√(q i)*z x i|
  let P := fun i x => z x i*((u x i-q i)/√(q i))
  let Q := fun i x => z x i^2
  let D := (∑ i, q i)*(a^2/2+8*r^3)
  have ir (i) : Integrable (R i) ν :=
    (((iu i).sub (integrable_const _)).sub ((iz i).const_mul _)).abs
  have point : ∀ᵐ x ∂ν, a*(∑ i, R i x) ≤
      entropy q (u x) - (∑ i, P i x) + (∑ i, Q i x)/2 + D := by
    filter_upwards [nn,small] with x hx h
    unfold D entropy
    rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_div,← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have sq := sq_sqrt (hq i).le
    have sp := sqrt_pos.mpr (hq i)
    have eq : q i*(z x i/√(q i)) = √(q i)*z x i := by
      field_simp
      nlinarith only [congrArg (fun v : ℝ => v*z x i) sq]
    have eq' : q i*(z x i/√(q i))^2 = z x i^2 := by
      rw [div_pow,sq,mul_div_cancel₀ _ (hq i).ne']
    have w := profile_dual (hq i) (hx i) (h i) ap ar hr
    rw [eq,eq',div_mul_eq_mul_div] at w
    unfold R P Q
    rwa [← mul_div_assoc]
  have iR := integrable_finsetSum Finset.univ (fun i _ => ir i)
  have iP : Integrable (fun x => ∑ i, P i x) ν := integrable_finsetSum _ (fun i _ => ip i)
  have iQ : Integrable (fun x => ∑ i, Q i x) ν := integrable_finsetSum _ (fun i _ => isq i)
  have iD : Integrable (fun _ => D) ν := integrable_const _
  have i1 : Integrable (fun x => entropy q (u x) - ∑ i, P i x) ν := ie.sub iP
  have i2 : Integrable (fun x => entropy q (u x) - (∑ i, P i x) + (∑ i, Q i x)/2) ν :=
    i1.add (iQ.div_const 2)
  have est := integral_mono_ae (iR.const_mul a) (((ie.sub iP).add (iQ.div_const 2)).add iD) point
  simp only [Pi.add_apply,Pi.sub_apply] at est
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => ir i),
    integral_add i2 iD,integral_add i1 (iQ.div_const 2),
    integral_sub ie iP,integral_div,integral_const] at est
  unfold P Q at est
  rw [integral_finsetSum _ (fun i _ => ip i),integral_finsetSum _ (fun i _ => isq i)] at est
  simpa [R,D] using est

end SpatialRDAttractor.Entry

