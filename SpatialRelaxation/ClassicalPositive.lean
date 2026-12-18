module

public import SpatialRelaxation.ClassicalPositiveIntegral
public import SpatialRelaxation.ClassicalGreen
public import SpatialRelaxation.PresenceProduction
public import SpatialRelaxation.Equilibrium

@[expose] public section
open MeasureTheory Set Filter Topology Real
open SpatialRDAttractor.Cycle.Comparison
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {d : S → ℝ} {u V : ℝ → (Fin n → ℝ) → S → ℝ}

private theorem slope_smooth : ContDiff ℝ 1 slopeCost := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (slope_deriv x).differentiableAt,?_⟩
  rw [show deriv slopeCost = weight from funext fun x => (slope_deriv x).deriv]
  exact continuous_weight

private theorem slope_test (h : ClassicalGreen U N d u V)
    (hd : ∀ i, 0 < d i) {t : ℝ} (tp : 0 ≤ t) (a : ℝ) (i : S) :
    0 ≤ ∫ x, slopeCost (a-u t x i)*(V t x i-N.field (u t x) i) ∂domainMeasure U := by
  let ψ := fun x => slopeCost (a-u t x i)
  have sm : ContDiff ℝ 1 ψ := slope_smooth.comp
    (contDiff_const.sub ((contDiff_apply ℝ (fun _ : S => ℝ) i).comp (h.cx t)))
  rw [h.green t tp i ψ sm]
  apply neg_nonneg.mpr
  refine integral_nonpos fun x => Finset.sum_nonpos fun k _ => ?_
  let L : (S → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have du := L.hasFDerivAt.comp x (((h.cx t).differentiable one_ne_zero x).hasFDerivAt)
  have e : coordGradient ψ x k =
      weight (a-u t x i) * (0 - fderiv ℝ (u t) x (Pi.single k 1) i) := by
    have H := (slope_deriv (a-u t x i)).comp_hasFDerivAt x
      ((hasFDerivAt_const a x).sub du)
    exact congrArg (fun f : (Fin n → ℝ) →L[ℝ] ℝ => f (Pi.single k 1)) H.fderiv
  rw [e]
  let y := fderiv ℝ (u t) x (Pi.single k 1) i
  linarith only [mul_nonneg (mul_nonneg (weight_nn (a-u t x i)) (hd i).le) (sq_nonneg y)]

set_option maxHeartbeats 700000 in
/-- Compare one concentration to a spatial constant decaying at a
consumption rate valid throughout the finite time cylinder. -/
theorem classical_green_positive (h : ClassicalGreen U N d u V) (op : IsOpen U)
    (bd : Bornology.IsBounded U) (ne : U.Nonempty) (hd : ∀ i, 0 < d i)
    (init : ∀ x ∈ closure U, ∀ i, 0 < u 0 x i) :
    ∀ t ≥ (0:ℝ), ∀ x ∈ closure U, ∀ i, 0 < u t x i := by
  intro T tp x hx i
  let _ := domainProbability op bd ne
  obtain ⟨B,b⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := T)).prod
    bd.isCompact_closure).exists_bound_of_continuousOn h.cu.continuousOn
  obtain ⟨K,kp,ku⟩ := N.consumption_uniform (le_max_left 1 B)
  have ci (s : ℝ) : Continuous (fun y => u s y i) :=
    (continuous_apply i).comp (h.cx s).continuous
  obtain ⟨y,hy,miny⟩ := bd.isCompact_closure.exists_isMinOn ne.closure (ci 0).continuousOn
  let a := fun s : ℝ => u 0 y i * exp (-K*s)
  have ca : Continuous a := by unfold a; fun_prop
  have da (s : ℝ) : HasDerivAt a (-K*a s) s := by
    convert (((hasDerivAt_id' s).const_mul (-K)).exp.const_mul (u 0 y i)) using 1
    unfold a
    ring
  let F := fun s z => cost (a s-u s z i)
  let G := fun s z => slopeCost (a s-u s z i)*(-K*a s-V s z i)
  have diff : Continuous (fun z : ℝ × (Fin n → ℝ) => a z.1-u z.1 z.2 i) :=
    (ca.comp continuous_fst).sub ((continuous_apply i).comp h.cu)
  have cf : Continuous (Function.uncurry F) := continuous_cost.comp diff
  have cg : Continuous (Function.uncurry G) := (continuous_slope.comp diff).mul
    ((continuous_const.mul (ca.comp continuous_fst)).sub ((continuous_apply i).comp h.cv))
  have e : F T x = 0 := by
    refine classical_positive_zero op bd ne tp F G cf cg ?_ ?_ ?_ (fun _ => cost_nn _) x hx
    · intro s hs z hz
      exact (cost_deriv _).comp s ((da s).sub (hasDerivAt_pi.mp (h.dt s hs.1.le z hz) i))
    · intro s hs
      let J := fun z => slopeCost (a s-u s z i)*(V s z i-N.field (u s z) i)
      have cj : Continuous J := (continuous_slope.comp (continuous_const.sub (ci s))).mul
        (((continuous_apply i).comp (h.cv.comp (continuous_const.prodMk continuous_id'))).sub
          ((continuous_apply i).comp (N.continuousField.comp (h.cx s).continuous)))
      have cgs : Continuous (G s) := cg.comp ((continuous_const (y := s)).prodMk (show Continuous (fun x : Fin n → ℝ => x) from continuous_id'))
      refine le_trans (b := ∫ z, -J z ∂domainMeasure U) ?_ ?_
      · refine integral_mono_ae (classical_positive_int op bd cgs)
          (classical_positive_int op bd cj.neg) ?_
        filter_upwards [domainSupport op] with z hz
        by_cases w : a s ≤ u s z i
        · simp [G,J,slopeCost,max_eq_right (sub_nonpos.mpr w)]
        have nn := h.nn s hs.1.le z hz
        have ub (j) : u s z j ≤ max 1 B :=
          (le_abs_self _).trans ((norm_le_pi_norm (u s z) j).trans
            ((b (s,z) ⟨Ioo_subset_Icc_self hs,subset_closure hz⟩).trans (le_max_right _ _)))
        have field : -K*a s-V s z i ≤ -(V s z i-N.field (u s z) i) := by
          rw [N.field_split]
          linarith only [N.production_nonneg nn i,ku _ nn ub i,
            mul_le_mul_of_nonneg_left (not_le.mp w).le kp.le]
        unfold G J
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left field (slope_nn _)
      rw [integral_neg]
      exact neg_nonpos.mpr (slope_test h hd hs.1.le (a s) i)
    intro z hz
    have az : a 0 ≤ u 0 z i := by simpa [a] using miny (subset_closure hz)
    simp [F,cost,max_eq_right (sub_nonpos.mpr az)]
  have pa : 0 < a T := mul_pos (init _ hy _) (exp_pos _)
  exact pa.trans_le (le_of_not_gt fun bad => (cost_pos (sub_pos.mpr bad)).ne' e)

end SpatialRDAttractor.Entry
