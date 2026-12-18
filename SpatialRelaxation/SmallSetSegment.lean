module

public import SpatialRelaxation.WindowPoincare
public import SpatialRelaxation.WindowStar

/-! Short segments on a star patch. The two changes of variables are adapted
from the Apache-2.0 companion Spatial.Part01, with a variable contraction ratio. -/

@[expose] public section

open MeasureTheory Set Function
open scoped Pointwise
namespace SpatialRDAttractor.StarPatch

variable {n : ℕ} {U E V : Set (Fin n → ℝ)} {t R : ℝ} {f : (Fin n → ℝ) → ℝ}

/-- Integrate over the core with the starting point fixed. -/
theorem coreChange {g : (Fin n → ℝ) → ℝ} (gi : IntegrableOn g U) (gn : ∀ x, 0 ≤ g x)
    (x : Fin n → ℝ) (tp : 0 < t) (th : t ≤ 1/2)
    (star : ∀ y ∈ V, segment ℝ x y ⊆ U) :
    (∫ y in V, g ((1-t) • x + t • y)) ≤ (t^n)⁻¹ * ∫ z in U, g z := by
  let w := (1-t) • x
  let W := t • V
  have inside : (fun z => w+z) '' W ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hz
    exact star y hy ⟨1-t,t,by linarith,tp.le,by ring,rfl⟩
  have tr : (∫ z in W, g (w+z)) = ∫ z in (fun z => w+z) '' W, g z :=
    ((measurePreserving_add_left volume w).setIntegral_image_emb
      (Homeomorph.addLeft w).measurableEmbedding g W).symm
  have img := setIntegral_mono_set gi (ae_of_all _ gn) (ae_of_all _ (fun _ h => inside h))
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun z => g (w+z)) V tp,
    smul_eq_mul, Module.finrank_pi, Fintype.card_fin, tr]
  exact mul_le_mul_of_nonneg_left img (by positivity)

/-- Double the step before applying the midpoint estimate. On the half
segment the coefficient of the starting point is still at least one half. -/
theorem shortJump (ub : Bornology.IsBounded U) (eb : Bornology.IsBounded E)
    (em : MeasurableSet E) (y : Fin n → ℝ) (star : ∀ x ∈ E, segment ℝ x y ⊆ U)
    (hd : ∀ x ∈ E, dist y x ≤ R) (hf : ContDiff ℝ 1 f) (tp : 0 < t) (th : t ≤ 1/2) :
    (∫ x in E, (f x - f ((1-t) • x + t • y))^2) ≤
      (2*(n:ℝ)*R^2*2^n)*(t^2 * ∫ x in U, energy f x) := by
  have cg := energy_continuous hf
  let h := fun (x : Fin n → ℝ) (r : ℝ) => energy f ((1-2*r*t) • x + (2*r*t) • y)
  let W := Ioc (0:ℝ) (1/2)
  have wb : Bornology.IsBounded W := isCompact_Icc.isBounded.subset Ioc_subset_Icc_self
  have ch : Continuous (uncurry h) := by
    unfold uncurry h
    apply cg.comp
    fun_prop
  have i := prodIntegrable eb wb ch
  have av : (∫ x in E, ∫ r in W, h x r) ≤ (1/2:ℝ)*2^n * ∫ x in U, energy f x := by
    rw [integral_integral_swap i]
    calc
      _ ≤ ∫ _ in W, (2:ℝ)^n * ∫ x in U, energy f x := by
        apply setIntegral_mono_on i.integral_prod_right
          (integrableOn_const wb.measure_lt_top.ne) measurableSet_Ioc
        intro r hr
        have rp := hr.1
        have re := hr.2
        have rt : 2*r*t ≤ 1/2 := by nlinarith only [mul_le_mul_of_nonneg_right re tp.le, th]
        refine change (Entry.boundedIntegrable ub cg) (energy_nonneg f)
          ((2*r*t) • y) (r := 1-2*r*t) (by linarith) ?_
        intro x hx
        exact star x hx ⟨1-2*r*t,2*r*t,by linarith,by positivity,by ring,rfl⟩
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num),
          sub_zero,mul_assoc]
  calc
    _ ≤ ∫ x in E, (n:ℝ)*(2*t*R)^2 * ∫ r in W, h x r := by
      have cf := hf.continuous
      apply setIntegral_mono_on (Entry.boundedIntegrable eb (by fun_prop))
        (i.integral_prod_left.const_mul _) em
      intro x hx
      let z := (1-2*t) • x + (2*t) • y
      have d : dist z x ≤ 2*t*R := by
        rw [dist_eq_norm, show z-x = (2*t) • (y-x) by unfold z; module, norm_smul,
          Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2*t), ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (hd x hx) (by positivity)
      have a := halfEnergy hf x z d
      have e (r : ℝ) : (1-r) • x + r • z = (1-2*r*t) • x + (2*r*t) • y := by
        unfold z
        module
      rw [show (1/2:ℝ) • x + (1/2:ℝ) • z = (1-t) • x + t • y by unfold z; module] at a
      simp_rw [e] at a
      exact a
    _ ≤ _ := by
      rw [integral_const_mul]
      refine le_trans (mul_le_mul_of_nonneg_left av (by positivity)) (le_of_eq ?_)
      ring

end SpatialRDAttractor.StarPatch
