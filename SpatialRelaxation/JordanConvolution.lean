module

public import SpatialRelaxation.JordanBudget
public import SpatialRelaxation.JordanSplit
public import SpatialRelaxation.JordanKernel

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry

noncomputable def blockWeight (ρ : ℝ) (m i : ℕ) := exp (-ρ*((m:ℝ)-i))

noncomputable def blockSum (ρ : ℝ) (m : ℕ) (H : ℕ → ℝ) :=
  ∑ i ∈ Finset.range (m+1), blockWeight ρ m i * H i

theorem blockSum_nonneg {H : ℕ → ℝ} (h : ∀ i, 0 ≤ H i) (ρ : ℝ) (m : ℕ) :
    0 ≤ blockSum ρ m H :=
  Finset.sum_nonneg fun i _ => mul_nonneg (exp_pos _).le (h i)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {A : Module.End ℂ V} {ρ a b C K : ℝ} {k m : ℕ}

theorem jordan_convolution (rp : 0 ≤ ρ) (cp : 0 < C)
    (flow : ∀ t : ℝ, 0 ≤ t → ∀ x : V, ‖jordanFlow A t x‖ ≤ C*((1+t)^k*exp (-ρ*t))*‖x‖)
    (hb : b ∈ Ioc (a+m) (a+m+1)) {v : ℝ → V} {H : ℕ → ℝ}
    (loc : ∀ T, a < T → IntegrableOn v (Ioc a T))
    (budget : ∀ i : ℕ, (∫ t in Ioc (a+i) (a+i+1), ‖v t‖) ≤ K*H i) :
    ‖∫ t in Ioc a b, jordanOperator A (b-t) (v t)‖ ≤
      C*(2^k*exp ρ)*(1+(m:ℝ))^k*K*blockSum ρ m H := by
  have ab := lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg m)) hb.1
  have integ := jordan_integrable A b (loc b ab)
  refine (norm_integral_le_integral_norm _).trans ?_
  unfold blockSum
  rw [Finset.mul_sum]
  refine split_bound hb integ.norm ?_
  intro i _
  let D := C*(2^k*exp ρ)*(1+(m:ℝ))^k*blockWeight ρ m i
  have dp : 0 ≤ D := by unfold D blockWeight; positivity
  have ia : a ≤ a+i := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have sub : Ioc (a+i) (min (a+i+1) b) ⊆ Ioc (a+i) (a+i+1) :=
    Ioc_subset_Ioc le_rfl (min_le_left _ _)
  have full : IntegrableOn (fun t => ‖v t‖) (Ioc (a+i) (a+i+1)) volume :=
    ((loc _ (ia.trans_lt (lt_add_one _))).mono_set (Ioc_subset_Ioc ia le_rfl)).norm
  have cap : (∫ t in Ioc (a+i) (min (a+i+1) b), ‖v t‖) ≤ K*H i :=
    (setIntegral_mono_set full (ae_of_all _ fun _ => norm_nonneg _) (ae_of_all _ fun _ h => sub h)).trans
      (budget i)
  have est : (∫ t in Ioc (a+i) (min (a+i+1) b), ‖jordanOperator A (b-t) (v t)‖) ≤
      ∫ t in Ioc (a+i) (min (a+i+1) b), D*‖v t‖ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((full.mono_set sub).const_mul D) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨tu,tb⟩ := le_min_iff.mp ht.2
    rw [jordanOperator_apply]
    refine (flow _ (sub_nonneg.mpr tb) (v t)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    unfold D blockWeight
    exact (mul_le_mul_of_nonneg_left (kernel_unit rp k hb (ia.trans ht.1.le) tb tu) cp.le).trans_eq
      (by ring)
  rw [integral_const_mul] at est
  exact (est.trans (mul_le_mul_of_nonneg_left cap dp)).trans_eq (by unfold D; ring)

end SpatialRDAttractor.Entry

