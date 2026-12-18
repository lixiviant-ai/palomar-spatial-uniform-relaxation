module

public import SpatialRelaxation.EulerFlux
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section
open Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry

private theorem rel_mono {u du : ℝ → ℝ}
    (d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (du t) t)
    (p : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ du t) :
    MonotoneOn u (Icc (0 : ℝ) 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun t ht => (d t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt
  intro t ht
  rw [(d t (interior_subset ht)).deriv]
  exact p t (interior_subset ht)

private theorem rel_comparison {u v du dv : ℝ → ℝ}
    (a : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (du t) t)
    (b : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt v (dv t) t)
    (z : u 0 = 0) (w : v 0 = 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, |du t| ≤ dv t) :
    ∀ t ∈ Icc (0 : ℝ) 1, |u t| ≤ v t := by
  intro t ht
  have m := rel_mono (u := fun t => v t - u t) (du := fun t => dv t - du t)
    (fun r hr => (b r hr).sub (a r hr)) (fun r hr => sub_nonneg.mpr (abs_le.mp (h r hr)).2)
  have p := rel_mono (u := fun t => v t + u t) (du := fun t => dv t + du t)
    (fun r hr => (b r hr).add (a r hr))
    (fun r hr => by linarith only [(abs_le.mp (h r hr)).1])
  have l := m (left_mem_Icc.mpr zero_le_one) ht ht.1
  have r := p (left_mem_Icc.mpr zero_le_one) ht ht.1
  simp only [z,w] at l r
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem rel_jet {z : ℝ → ℝ} {t q p : ℝ} (dz : HasDerivAt z p t)
    (hq : 0 < q) (hz : 0 < z t) :
    HasDerivAt (fun r => rel q (z r)) (log (z t/q)*p) t ∧
    HasDerivAt (fun r => log (z r/q)*p) (p^2 / z t) t := by
  have a := (dz.div_const q).log (div_pos hz hq).ne'
  constructor
  · unfold rel
    convert! (((dz.fun_mul a).sub dz).add_const q) using 1
    field_simp
    ring
  convert! a.mul_const p using 1
  field_simp

set_option maxHeartbeats 600000 in
/-- Compare both signs of the Taylor remainder with the shifted entropy
along the same segment, first at the slope level and then at the value level. -/
theorem euler_relative_taylor {S : Type*} [Fintype S] {φ : (S → ℝ) → ℝ} {C : ℝ}
    (sm : ContDiff ℝ ∞ φ) (bound : ∀ z p : S → ℝ, (∀ i, 0 ≤ z i) →
      |fderiv ℝ (fderiv ℝ φ) z p p| ≤ C * floorSum z p)
    (x y : S → ℝ) (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i) :
    |φ x - φ y - fderiv ℝ φ y (x-y)| ≤ C * ∑ i, rel (y i+1) (x i+1) := by
  let p := x-y
  let z := fun t : ℝ => y + t • p
  have z0 : z 0 = y := by simp [z]
  have z1 : z 1 = x := by simp [z,p]
  have nn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i : S) : 0 ≤ z t i := by
    change 0 ≤ y i + t * (x i-y i)
    nlinarith [mul_nonneg ht.1 (nx i),mul_nonneg (sub_nonneg.mpr ht.2) (ny i)]
  have dz (t : ℝ) : HasDerivAt z p t := by
    simpa [z] using (((hasDerivAt_id' t).smul_const p).const_add y)
  let a := fun t => fderiv ℝ φ (z t) p
  let b := fun t => C * ∑ i, log ((z t i+1)/(y i+1))*p i
  let F := fun t => φ (z t) - φ y - t * a 0
  let G := fun t => C * ∑ i, rel (y i+1) (z t i+1)
  have qp (i) : 0 < y i + 1 := add_pos_of_nonneg_of_pos (ny i) one_pos
  have jet (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (i : S) :=
    rel_jet (((hasDerivAt_pi.mp (dz t) i).add_const 1)) (qp i)
      (add_pos_of_nonneg_of_pos (nn t ht i) one_pos)
  have db (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt b (C * floorSum (z t) p) t :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (jet t ht i).2).const_mul C
  have dG (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt G (b t) t :=
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (jet t ht i).1).const_mul C
  have da (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s => a s - a 0) (fderiv ℝ (fderiv ℝ φ) (z t) p p) t := by
    have sd : ContDiff ℝ 1 (fderiv ℝ φ) := sm.fderiv_right (by simp)
    have e := (sd.differentiable one_ne_zero (z t)).hasFDerivAt.comp_hasDerivAt t (dz t)
    simpa [a,Function.comp_def] using
      ((e.clm_apply (hasDerivAt_const t p)).sub_const (a 0))
  have dF (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (a t-a 0) t := by
    have e := (sm.differentiable (by simp) (z t)).hasFDerivAt.comp_hasDerivAt t (dz t)
    simpa [F,a,Function.comp_def] using
      ((e.sub_const (φ y)).fun_sub ((hasDerivAt_id' t).mul_const (a 0)))
  have b0 : b 0 = 0 := by simp [b,z0,div_self (qp _).ne']
  have G0 : G 0 = 0 := by simp [G,z0,rel,div_self (qp _).ne']
  have slope := rel_comparison (u := fun t => a t-a 0) da db (sub_self _) b0
    (fun t ht => bound (z t) p (nn t ht))
  have val := rel_comparison dF dG (by simp [F,z0]) G0 slope 1 (right_mem_Icc.mpr zero_le_one)
  simpa only [F,G,a,z0,z1,p,one_mul] using val

end SpatialRDAttractor.Entry
