module

public import SpatialRelaxation.HeatCosinePair
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace SpatialRDAttractor.Cycle

variable {L l t : ℝ} {c : ℝ → ℝ}

theorem cosineHeat_cont (hL : 0 < L) (hl : 0 < l) (ht : 0 < t)
    (ic : IntegrableOn c (Ioc 0 L)) (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x) :
    Continuous (cosineHeat L l c t) := by
  have h := heatMode_family hL hl ic nc
  obtain ⟨_,s,b⟩ := h.2 _ (half_pos ht)
  exact continuous_const.add (continuous_tsum (f := fun n x => heatMode L l c t x (n+1))
    (fun n => (h.1 n).comp (continuous_const.prodMk continuous_id)) s
    (fun n x => b n t x (half_lt_self ht)))

theorem cosineHeat_pair_diff (hL : 0 < L) (hl : 0 < l) (ht : 0 < t)
    (ic : IntegrableOn c (Ioc 0 L)) (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x) (m : ℕ) :
    (∫ x in Ioc 0 L, (cosineHeat L l c t x - c x) * mode L m x) =
      (heatTerm l t m - 1) * (∫ x in Ioc 0 L, c x * mode L m x) := by
  have i : IntegrableOn (cosineHeat L l c t) (Ioc 0 L) :=
    (cosineHeat_cont hL hl ht ic nc).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  simp_rw [sub_mul]
  rw [integral_sub (cosine_pair_integrable i _) (cosine_pair_integrable ic _),
    cosineHeat_mode hL hl ht ic nc,one_mul]

theorem cosineHeat_dissipative (hL : 0 < L) (hl : 0 < l) (ht : 0 < t)
    (ic : IntegrableOn c (Ioc 0 L)) (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x) :
    (∫ x in Ioc 0 L, cosineHeat L l c t x * (cosineHeat L l c t x - c x)) ≤ 0 := by
  have i : IntegrableOn (cosineHeat L l c t) (Ioc 0 L) :=
    (cosineHeat_cont hL hl ht ic nc).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have j : IntegrableOn (fun x => cosineHeat L l c t x - c x) (Ioc 0 L) := i.sub ic
  have d : (∫ x in Ioc 0 L, cosineHeat L l c t x - c x) = 0 := by
    simpa [heatTerm] using cosineHeat_pair_diff hL hl ht ic nc 0
  rw [cosine_pair hL hl ht ic nc j,d,mul_zero,zero_add]
  apply tsum_nonpos
  intro n
  rw [cosineHeat_pair_diff hL hl ht ic nc,cosineCoeff]
  let a := ∫ x in Ioc 0 L, c x * mode L (n+1) x
  let H := heatTerm l t (n+1)
  have p : 0 < H := heatTerm_pos _ _ _
  have b : H ≤ 1 := by
    apply exp_le_one_iff.mpr
    rw [neg_mul,neg_mul]
    exact neg_nonpos.mpr (by positivity)
  change 2 * (a/L) * H * ((H-1)*a) ≤ 0
  rw [show 2 * (a/L) * H * ((H-1)*a) = (2/L*H*a^2)*(H-1) by ring]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr b)

theorem cosineHeat_error_control (hL : 0 < L) (hl : 0 < l) (ht : 0 < t)
    (mc : MemLp c 2 (volume.restrict (Ioc 0 L)))
    (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x) {p : ℝ → ℝ} (cp : Continuous p) :
    (∫ x in Ioc 0 L, (cosineHeat L l c t x - c x)^2) ≤
      (∫ x in Ioc 0 L, (p x - c x)^2) -
        2*(∫ x in Ioc 0 L, (cosineHeat L l c t x - c x) * p x) := by
  have ic := mc.integrable (by norm_num)
  let h := cosineHeat L l c t
  have m {f : ℝ → ℝ} (cf : Continuous f) :
      MemLp f 2 (volume.restrict (Ioc 0 L)) :=
    (memLp_two_iff_integrable_sq cf.aestronglyMeasurable).mpr
      ((cf.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  have mh := m (cosineHeat_cont hL hl ht ic nc)
  have mp := m cp
  have b₁ := (mp.sub mc).integrable_sq
  have b₂ := ((mh.sub mc).integrable_mul mp).const_mul (2:ℝ)
  have b₃ := (mh.integrable_mul (mh.sub mc)).const_mul (2:ℝ)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    ((b₁.sub b₂).add b₃) ?_).trans ?_
  · filter_upwards with x
    change (h x - c x)^2 ≤ (p x - c x)^2 - 2*((h x - c x)*p x) + 2*(h x*(h x - c x))
    nlinarith only [sq_nonneg (p x - h x)]
  rw [integral_add' (b₁.sub b₂) b₃,integral_sub' b₁ b₂,integral_const_mul,integral_const_mul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (cosineHeat_dissipative hL hl ht ic nc))

end SpatialRDAttractor.Cycle
