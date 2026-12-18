module

public import SpatialRelaxation.SlowWeight
public import SpatialRelaxation.SlowWindows

@[expose] public section

open MeasureTheory Set Filter Real

namespace SpatialRDAttractor.Entry

/-- A forcing term with unit-window decay gains an extra half-exponent
when paired with a mode of square-root size. -/
theorem product_weight {β γ M F : ℝ} (bp : 0 < β) (gp : 0 < γ)
    (gap : γ < β+β/2) (mp : 0 < M) (fp : 0 < F) :
    ∃ K : ℝ, 0 < K ∧ ∀ y v : ℝ → ℝ, ContinuousOn y (Ici 0) →
      (∀ᵐ t : ℝ, 0 < t → |y t| ≤ M * √(exp (-β*t))) →
      (∀ T : ℝ, 0 < T → IntegrableOn v (Ioc 0 T)) →
      (∀ᵐ t : ℝ, 0 < t → (∫ s in Ioc t (t+1), |v s|) ≤ F*exp (-β*t)) →
      IntegrableOn (fun t => exp (γ*t)*|y t*v t|) (Ioi 0) ∧
      (∫ t in Ioi 0, exp (γ*t)*|y t*v t|) ≤ K := by
  obtain ⟨C,cp,weight⟩ := unit_weight gp gap
  refine ⟨C*(M*F),by positivity,?_⟩
  intro y v cy hy iv hv
  have bound (a T : ℝ) (ap : 0 ≤ a) :
      ∀ᵐ t ∂volume.restrict (Ioc a T), |y t*v t| ≤ (M * exp (-(β/2)*a))*|v t| := by
    filter_upwards [ae_restrict_of_ae hy,ae_restrict_mem measurableSet_Ioc] with t ht mem
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ((ht (ap.trans_lt mem.1)).trans
      (mul_le_mul_of_nonneg_left ?_ mp.le)) (abs_nonneg _)
    rw [Real.sqrt_le_iff]
    refine ⟨(exp_pos _).le,?_⟩
    rw [sq,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left mem.1.le bp.le]
  have loc (T : ℝ) (tp : 0 < T) : IntegrableOn (fun t => |y t*v t|) (Ioc 0 T) := by
    have m := (cy.mono (show Ioc 0 T ⊆ Ici 0 from fun _ h => h.1.le)).aestronglyMeasurable
      (μ := volume) measurableSet_Ioc
    have j := iv T tp
    refine (Integrable.mono' (j.abs.const_mul (M*exp (-(β/2)*0)))
      (continuous_abs.comp_aestronglyMeasurable (m.mul j.aestronglyMeasurable)) ?_)
    filter_upwards [bound 0 T le_rfl] with t ht
    simpa only [Real.norm_eq_abs,abs_abs] using ht
  have extend := unit_extend fp.le bp (fun T tp => (iv T tp).abs) hv
  refine weight (M*F) (by positivity) _ (ae_of_all _ fun _ _ => abs_nonneg _) loc ?_
  intro n
  have vn : IntegrableOn v (Ioc (n:ℝ) (n+1)) :=
    (iv _ (show 0 < (n:ℝ)+1 by positivity)).mono_set (Ioc_subset_Ioc (Nat.cast_nonneg _) le_rfl)
  have yn := (loc _ (show 0 < (n:ℝ)+1 by positivity)).mono_set
    (Ioc_subset_Ioc (Nat.cast_nonneg n) le_rfl)
  refine (integral_mono_ae yn (vn.abs.const_mul (M*exp (-(β/2)*n)))
    (bound _ _ (Nat.cast_nonneg n))).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (extend _ (Nat.cast_nonneg n)) (by positivity)).trans_eq ?_
  rw [mul_mul_mul_comm M _ F,← exp_add,show -(β/2)*n + -β*n = -(β+β/2)*(n:ℝ) by ring]

end SpatialRDAttractor.Entry

