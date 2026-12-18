module

public import SpatialRelaxation.HeatCosinePDE

@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace SpatialRDAttractor.Cycle

variable {L l t : ℝ} {c f : ℝ → ℝ}

theorem cosine_pair_integrable (i : IntegrableOn f (Ioc 0 L)) (n : ℕ) :
    IntegrableOn (fun x => f x * mode L n x) (Ioc 0 L) :=
  i.mul_bdd (mode_cont L n).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact mode_le _ _ _)

theorem cosine_pair (hL : 0 < L) (hl : 0 < l) (ht : 0 < t)
    (ic : IntegrableOn c (Ioc 0 L)) (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x)
    (i : IntegrableOn f (Ioc 0 L)) :
    (∫ x in Ioc 0 L, cosineHeat L l c t x * f x) =
    cosineCoeff L c 0 * (∫ x in Ioc 0 L, f x) +
      ∑' n : ℕ, 2 * cosineCoeff L c (n+1) * heatTerm l t (n+1) *
        (∫ x in Ioc 0 L, f x * mode L (n+1) x) := by
  let F (n : ℕ) (x : ℝ) := heatMode L l c t x (n+1) * f x
  let k (n : ℕ) := 2*cosineCoeff L c 0 * heatTerm l t (n+1)
  have a (n : ℕ) (x : ℝ) : ‖heatMode L l c t x (n+1)‖ ≤ k n :=
    heatMode_abs hL ic nc rfl _ _ _ _
  have iF (n : ℕ) : IntegrableOn (F n) (Ioc 0 L) := by
    have cf : Continuous (fun x => heatMode L l c t x (n+1)) := by
      unfold heatMode mode; fun_prop
    exact i.bdd_mul cf.aestronglyMeasurable (Eventually.of_forall (a n))
  have sk : Summable k := (heatTerm_summable hl ht).mul_left _
  have sf : Summable (fun n => ∫ x in Ioc 0 L, ‖F n x‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
      (sk.mul_right (∫ x in Ioc 0 L, ‖f x‖))
    intro n
    rw [← integral_const_mul]
    apply integral_mono (iF n).norm (i.norm.const_mul _)
    intro x
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (a n x) (norm_nonneg _)
  have it : IntegrableOn (fun x => ∑' n, F n x) (Ioc 0 L) := by
    have h := heatMode_family hL hl ic nc
    have ct : Continuous (fun x => ∑' n, heatMode L l c t x (n+1)) :=
      continuous_tsum (f := fun n x => heatMode L l c t x (n+1)) (fun n =>
        (h.1 n).comp (continuous_const.prodMk continuous_id)) sk a
    simp_rw [F,tsum_mul_right]
    exact i.bdd_mul ct.aestronglyMeasurable (Eventually.of_forall fun x =>
      (norm_tsum_le_tsum_norm (h.summable ht x).norm).trans
        ((h.summable ht x).norm.tsum_le_tsum (fun n => a n x) sk))
  have eq (x) : cosineHeat L l c t x * f x =
      cosineCoeff L c 0 * f x + ∑' n, F n x := by
    simp only [cosineHeat,F,tsum_mul_right,add_mul]
  simp_rw [eq]
  rw [integral_add (i.const_mul _) it,integral_const_mul,
    ← integral_tsum_of_summable_integral_norm iF sf]
  congr 1
  apply tsum_congr
  intro n
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  unfold F heatMode
  ring

theorem cosineHeat_mode (hL : 0 < L) (hl : 0 < l) (ht : 0 < t)
    (ic : IntegrableOn c (Ioc 0 L)) (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x)
    (m : ℕ) :
    (∫ x in Ioc 0 L, cosineHeat L l c t x * mode L m x) =
    heatTerm l t m * (∫ x in Ioc 0 L, c x * mode L m x) := by
  rw [cosine_pair hL hl ht ic nc (mode_integrable _ _)]
  cases m with
  | zero =>
    have eq (n : ℕ) : (∫ x in Ioc 0 L, mode L 0 x * mode L (n+1) x) = 0 :=
      mode_orthogonal hL 0 (n+1) (by omega)
    simp_rw [eq,mul_zero,tsum_zero,add_zero,mode_zero,mul_one,cosineCoeff_zero]
    simp [heatTerm,Real.volume_real_Ioc,hL.le]
    field_simp
  | succ m =>
    have eq : (∫ x in Ioc 0 L, mode L (m+1) x) = 0 := by
      simpa using mode_orthogonal hL (m+1) 0 (by omega)
    rw [eq,mul_zero,zero_add,tsum_eq_single m]
    · rw [mode_self hL _ (by omega),cosineCoeff]
      field_simp
    · intro n hn
      rw [mode_orthogonal hL _ _ (by omega),mul_zero]

end SpatialRDAttractor.Cycle
