module

public import SpatialRelaxation.HeatCosine
public import SpatialRelaxation.HeatSeriesIntegral
public import SpatialRelaxation.HeatSeriesTails

@[expose] public section

open MeasureTheory Real Set Filter Topology

namespace SpatialRDAttractor.Cycle

variable {l g t ε : ℝ}

theorem heatSum_convolution (hl : 0 < l) (hg : 0 < g) (ht : 0 < t) :
    IntegrableOn (fun s => exp (-g*(t-s)) * heatSum l s) (Ioc 0 t) ∧
    (∫ s in Ioc 0 t, exp (-g*(t-s)) * heatSum l s) = convSum l g t := by
  let F (n : ℕ) (s : ℝ) := exp (-g*(t-s)) * heatTerm l s (n+1)
  have cf (n : ℕ) : Continuous (F n) := by unfold F heatTerm; fun_prop
  have pf (n : ℕ) (s : ℝ) : 0 < F n s := mul_pos (exp_pos _) (heatTerm_pos _ _ _)
  have fi (n : ℕ) : IntegrableOn (F n) (Ioc 0 t) :=
    (cf n).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have ev (n : ℕ) : (∫ s in Ioc 0 t, F n s) = convTerm l g t (n+1) := by
    rw [← intervalIntegral.integral_of_le ht.le]
    exact convTerm_integral _ _ _ _
  have cs := convTerm_summable hl hg ht.le
  have ns : Summable (fun n : ℕ => ∫ s in Ioc 0 t, ‖F n s‖) := by
    simpa only [Real.norm_of_nonneg (pf _ _).le,ev] using
      (show Summable (fun n : ℕ => ∫ s in Ioc 0 t, F n s) by simp_rw [ev]; exact cs)
  have eq := (integral_tsum_of_summable_integral_norm fi ns).symm
  simp_rw [ev] at eq
  have e : (∫ s in Ioc 0 t, exp (-g*(t-s)) * heatSum l s) = convSum l g t := by
    simpa only [F,tsum_mul_left,heatSum,convSum] using eq
  refine ⟨?_,e⟩
  by_contra h
  have p : 0 < convTerm l g t (0+1) := by
    rw [← ev 0, ← intervalIntegral.integral_of_le ht.le]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on ((cf 0).intervalIntegrable _ _)
      (fun s _ => pf 0 s) ht
  have sp : 0 < convSum l g t :=
    p.trans_le (cs.le_tsum 0 (fun n _ => convTerm_nonneg l g ht.le (n+1)))
  exact sp.ne (by rw [← e]; exact (integral_undef h).symm)

private theorem envelope_form (l g ε t : ℝ) :
    heatEnvelope l g ε = fun s => ε * (exp (g*s) +
      (2*exp (g*t))*(exp (-g*(t-s)) * heatSum l s)) := by
  funext s
  unfold heatEnvelope
  rw [← mul_assoc (2*_) _ _,mul_assoc 2,← exp_add,
    show g*t + -g*(t-s) = g*s by ring]
  ring

theorem heatEnvelope_integrable (hl : 0 < l) (hg : 0 < g) (ht : 0 < t) (ε : ℝ) :
    IntegrableOn (heatEnvelope l g ε) (Ioc 0 t) := by
  rw [envelope_form l g ε t]
  have ce : Continuous (fun s => exp (g*s)) := by fun_prop
  exact ((ce.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).add
    ((heatSum_convolution hl hg ht).1.const_mul _)).const_mul _

theorem heatEnvelope_integral (hl : 0 < l) (hg : 0 < g) (ht : 0 < t) (ε : ℝ) :
    (∫ s in Ioc 0 t, heatEnvelope l g ε s) =
      ε*((exp (g*t) - 1)/g + 2*exp (g*t)*convSum l g t) := by
  obtain ⟨ic,ec⟩ := heatSum_convolution hl hg ht
  have ce : Continuous (fun s => exp (g*s)) := by fun_prop
  rw [envelope_form l g ε t,integral_const_mul,integral_add
    (ce.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) (ic.const_mul _),
    integral_const_mul,ec,← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_comp_mul_left exp hg.ne',integral_exp,smul_eq_mul,
    mul_zero,exp_zero,div_eq_mul_inv,mul_comm (g⁻¹)]

end SpatialRDAttractor.Cycle
