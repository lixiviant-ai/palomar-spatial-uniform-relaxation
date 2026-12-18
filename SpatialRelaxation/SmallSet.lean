module

public import SpatialRelaxation.SmallSetSegment

/-! Quantitative control of the squared mass of a smooth function on small sets. -/

@[expose] public section

open MeasureTheory Set Function
namespace SpatialRDAttractor.Entry
open StarPatch

variable {n : ℕ} {U E V : Set (Fin n → ℝ)} {t R : ℝ} {f : (Fin n → ℝ) → ℝ}

private theorem smallPair (ub : Bornology.IsBounded U) (eb : Bornology.IsBounded E)
    (em : MeasurableSet E) (vb : Bornology.IsBounded V) (vo : IsOpen V) (vn : V.Nonempty)
    (star : ∀ x ∈ E, ∀ y ∈ V, segment ℝ x y ⊆ U)
    (hd : ∀ y ∈ V, ∀ x ∈ E, dist y x ≤ R)
    (hf : ContDiff ℝ 1 f) (tp : 0 < t) (th : t ≤ 1/2) :
    (∫ x in E, f x ^ 2) ≤
      (4*(n:ℝ)*R^2*2^n)*(t^2 * ∫ x in U, energy f x) +
      (2 / volume.real V)*(volume.real E / t^n * ∫ x in U, f x^2) := by
  let a := fun (x y : Fin n → ℝ) => f ((1-t) • x + t • y)
  let q := fun (x _ : Fin n → ℝ) => f x ^ 2
  let l := fun x y => (f x - a x y)^2
  let r := fun x y => (a x y)^2
  have cf := hf.continuous
  have iq := prodIntegrable (g := q) eb vb (by unfold uncurry q; fun_prop)
  have il := prodIntegrable (g := l) eb vb (by unfold uncurry l a; fun_prop)
  have ir := prodIntegrable (g := r) eb vb (by unfold uncurry r a; fun_prop)
  have left : (∫ y in V, ∫ x in E, l x y) ≤
      volume.real V * ((2*(n:ℝ)*R^2*2^n)*(t^2 * ∫ x in U, energy f x)) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on il.integral_prod_right (integrableOn_const vb.measure_lt_top.ne)
      vo.measurableSet
    exact fun y hy => shortJump ub eb em y (fun x hx => star x hx y hy) (hd y hy) hf tp th
  have right : (∫ x in E, ∫ y in V, r x y) ≤
      volume.real E * ((t^n)⁻¹ * ∫ x in U, f x^2) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    apply setIntegral_mono_on ir.integral_prod_left (integrableOn_const eb.measure_lt_top.ne) em
    exact fun x hx => coreChange (boundedIntegrable ub (cf.pow 2))
      (fun _ => sq_nonneg _) x tp th (star x hx)
  have h (z) : uncurry q z ≤ 2 * uncurry l z + 2 * uncurry r z := by
    obtain ⟨x,y⟩ := z
    change (f x)^2 ≤ 2*(f x - a x y)^2 + 2*(a x y)^2
    nlinarith only [sq_nonneg (f x - 2*a x y)]
  have raw : (∫ z, uncurry q z ∂(volume.restrict E).prod (volume.restrict V)) ≤
      ∫ z, 2 * uncurry l z + 2 * uncurry r z ∂(volume.restrict E).prod (volume.restrict V) :=
    integral_mono iq ((il.const_mul _).add (ir.const_mul _)) h
  rw [integral_prod_symm _ iq, integral_add (il.const_mul _) (ir.const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_symm _ il, integral_prod _ ir] at raw
  simp only [uncurry,q,setIntegral_const,smul_eq_mul] at raw
  have vp := volumePos vb vo vn
  apply le_of_mul_le_mul_left _ vp
  refine raw.trans ((add_le_add (mul_le_mul_of_nonneg_left left (by norm_num))
    (mul_le_mul_of_nonneg_left right (by norm_num))).trans (le_of_eq ?_))
  field_simp
  ring

/-- Uniform concentration bound on any measurable subset of a bounded
Lipschitz domain, with both integrals and the subset volume normalized. -/
theorem smooth_small_set (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : (Fin n → ℝ) → ℝ), ContDiff ℝ 1 f →
      ∀ D, MeasurableSet D → ∀ t : ℝ, 0 < t → t ≤ 1/2 →
      (∫ x in D, f x ^ 2 ∂domainMeasure U) ≤
        C * (t^2 * (∫ x, ∑ k, coordGradient f x k ^ 2 ∂domainMeasure U) +
          (domainMeasure U).real D / t^n * (∫ x, f x ^ 2 ∂domainMeasure U)) := by
  obtain ⟨m,s,V,cov,patch⟩ := lip.starCover op bd
  obtain ⟨R,dist⟩ := Metric.isBounded_iff.mp bd
  have up := volumePos bd op conn.1
  let a := 4*(n:ℝ)*R^2*2^n
  let b := fun i => (2 / volume.real (V i))*volume.real U
  have ap : 0 ≤ a := by unfold a; positivity
  have bp (i) : 0 ≤ b i := by unfold b; positivity
  let C := ∑ i, (a+b i)
  have cp : 0 ≤ C := Finset.sum_nonneg fun i _ => add_nonneg ap (bp i)
  refine ⟨C+1, by positivity, ?_⟩
  intro f hf D hD t tp th
  let X := t^2 * (∫ x in U, energy f x)
  let Y := (domainMeasure U).real D / t^n * (∫ x in U, f x ^ 2)
  have ep : 0 ≤ ∫ x in U, energy f x := integral_nonneg (energy_nonneg f)
  have sp : 0 ≤ ∫ x in U, f x ^ 2 := integral_nonneg (fun x => sq_nonneg (f x))
  have xp : 0 ≤ X := by unfold X; positivity
  have yp : 0 ≤ Y := by unfold Y; positivity
  have vol : volume.real (U ∩ D) = volume.real U * (domainMeasure U).real D := by
    rw [domainMeasure,measureReal_def,measureReal_def,measureReal_def,
      Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hD,ENNReal.toReal_mul,
      ENNReal.toReal_inv,← mul_assoc,mul_inv_cancel₀ (show (volume U).toReal ≠ 0 from up.ne'),
      one_mul,inter_comm]
  have localB (i : Fin m) :
      (∫ x in s i ∩ D, f x ^ 2) ≤ (a+b i)*(X+Y) := by
    obtain ⟨so,su,vo,vn,vs,seg⟩ := patch i
    have eu : s i ∩ D ⊆ U := inter_subset_left.trans su
    have vu := vs.trans su
    have raw := smallPair bd (bd.subset eu) (so.measurableSet.inter hD) (bd.subset vu) vo vn
      (fun x hx y hy => (seg x hx.1 y hy).trans su)
      (fun _ hy _ hx => dist (vu hy) (eu hx)) hf tp th
    have v := measureReal_mono (μ := volume) (show s i ∩ D ⊆ U ∩ D from fun _ h => ⟨su h.1,h.2⟩)
      (bd.subset inter_subset_left).measure_lt_top.ne
    rw [vol] at v
    refine raw.trans (le_trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right v (by positivity)) sp) (by positivity))) ?_)
    have e : (2 / volume.real (V i))*(volume.real U * (domainMeasure U).real D / t^n *
        (∫ x in U, f x ^ 2)) = b i * Y := by unfold b Y; ring
    rw [e]
    change a*X + b i*Y ≤ _
    nlinarith only [mul_nonneg ap yp,mul_nonneg (bp i) xp]
  have int : IntegrableOn (fun x => f x ^ 2) U (volume.restrict D) := by
    rw [IntegrableOn,Measure.restrict_restrict op.measurableSet]
    exact boundedIntegrable (bd.subset inter_subset_left) (hf.continuous.pow 2)
  have raw := coverIntegral cov (fun i => (patch i).1) int (fun _ => sq_nonneg _)
  simp_rw [Measure.restrict_restrict' hD] at raw
  have total : (∫ x in U ∩ D, f x ^ 2) ≤ (C+1)*(X+Y) := by
    refine raw.trans ((Finset.sum_le_sum (fun i _ => localB i)).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (add_nonneg xp yp)
  have fin := mul_le_mul_of_nonneg_left total
    (show 0 ≤ ((volume U)⁻¹).toReal from ENNReal.toReal_nonneg)
  change (∫ x in D, f x ^ 2 ∂domainMeasure U) ≤
    (C+1)*(t^2 * (∫ x, energy f x ∂domainMeasure U) +
      (domainMeasure U).real D / t^n * (∫ x, f x ^ 2 ∂domainMeasure U))
  rw [domainMeasure, Measure.restrict_smul, Measure.restrict_restrict hD,inter_comm D,
    integral_smul_measure,integral_smul_measure,integral_smul_measure,
    smul_eq_mul,smul_eq_mul,smul_eq_mul]
  refine fin.trans (le_of_eq ?_)
  unfold X Y domainMeasure
  ring

end SpatialRDAttractor.Entry
