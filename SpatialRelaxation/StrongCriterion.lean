module

public import SpatialRelaxation.StrongControl

@[expose] public section

open MeasureTheory Filter Topology Real Set
namespace SpatialRDAttractor.Entry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- All scalar identities are imposed only for a countable set of probes.
Their exceptional sets can therefore be removed before picking the
intermediate slice in anchor_modulus. -/
theorem strong_criterion (v : ℝ → X → ℝ) (mv : ∀ t, MemLp (v t) 2 μ)
    {J : Set (X → ℝ)} (cj : J.Countable) (mj : ∀ g ∈ J, MemLp g 2 μ)
    {R P L : ℝ → ℝ} (ir : LocalTimeIntegral R) (ip : LocalTimeIntegral P)
    (il : LocalTimeIntegral L) (pp : ∀ t, 0 ≤ P t) (pl : ∀ t, 0 ≤ L t)
    (sq : ∀ᵐ t : ℝ, 0 < t → (∫ x, (v t x)^2 ∂μ) =
      (∫ x, (v 0 x)^2 ∂μ) + primitive 0 R t)
    (cost : (X → ℝ) → ℝ)
    (approx : ∀ᵐ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ∃ g ∈ J,
      (∫ x, (v t x-g x)^2 ∂μ) ≤ ε ∧ cost g ≤ P t)
    (law : ∀ g ∈ J, ∃ V : ℝ → ℝ, LocalTimeIntegral V ∧
      (∀ T > (0:ℝ), ∀ᵐ t ∂volume.restrict (Ioc 0 T), |V t| ≤ L t+cost g) ∧
      ∀ᵐ t : ℝ, 0 < t → (∫ x, g x*v t x ∂μ) =
        (∫ x, g x*v 0 x ∂μ) + primitive 0 V t) :
    ∃ w : ℝ → Lp ℝ 1 μ, Continuous w ∧ ⇑(w 0) =ᵐ[μ] v 0 ∧
      ∀ᵐ t : ℝ, 0 < t → ⇑(w t) =ᵐ[μ] v t := by
  classical
  let G := fun t => |R t| + P t + L t
  have ig : LocalTimeIntegral G :=
    fun T tp => ((ir T tp).abs.add (ip T tp)).add (il T tp)
  have pg (t) : 0 ≤ G t := add_nonneg (add_nonneg (abs_nonneg _) (pp t)) (pl t)
  have : Countable J := cj.to_subtype
  choose V iv dom eq using fun g : J => law g g.property
  let D := {t : ℝ | ((∫ x, (v t x)^2 ∂μ) = (∫ x, (v 0 x)^2 ∂μ) + primitive 0 R t) ∧
    (∀ g : J, (∫ x, g.val x*v t x ∂μ) =
      (∫ x, g.val x*v 0 x ∂μ) + primitive 0 (V g) t) ∧
    (0 < t → ∀ ε : ℝ, 0 < ε → ∃ g ∈ J,
      (∫ x, (v t x-g x)^2 ∂μ) ≤ ε ∧ cost g ≤ P t)}
  have full : ∀ᵐ t : ℝ, 0 < t → t ∈ D := by
    filter_upwards [sq,approx,ae_all_iff.mpr eq] with t s a e
    exact fun h => ⟨s h,fun g => e g h,a⟩
  have zero : 0 ∈ D := by simp [D,primitive]
  refine strong_from_pairings full zero v (fun t _ => mv t) G ig pg ?_ ?_
  · intro s hs ps t ht pt
    rw [ht.1,hs.1,add_sub_add_left_eq_sub]
    have u := ig.osc ir (K := 0) (fun _ _ => Eventually.of_forall fun r =>
      show |R r| ≤ G r + 0 by unfold G; linarith only [pp r,pl r]) ps.le pt
    simpa only [mul_zero,add_zero] using u
  intro s hs ps t ht pt ε ep
  obtain ⟨g,j,err,c⟩ := hs.2.2 ps ε ep
  let i : J := ⟨g,j⟩
  refine ⟨g,mj g j,err,?_⟩
  rw [ht.2.1 i,hs.2.1 i,add_sub_add_left_eq_sub]
  have le (T : ℝ) (tp : 0 < T) :
      ∀ᵐ t ∂volume.restrict (Ioc 0 T), |V i t| ≤ G t + cost g := by
    filter_upwards [dom i T tp] with r hr
    exact hr.trans (add_le_add (le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (pp r))) le_rfl)
  refine (ig.osc (iv i) le ps.le pt).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (c.trans ?_) (abs_nonneg _)))
  unfold G
  linarith only [abs_nonneg (R s),pl s]

end SpatialRDAttractor.Entry
