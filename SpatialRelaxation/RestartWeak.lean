module

public import SpatialRelaxation.RestartTrace
public import SpatialRelaxation.StrongRepresentative

/-! Restart of the full spatially tested weak equation at positive time. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff

namespace SpatialRDAttractor.Entry

namespace SpatialFlow

open MovingTest

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {lo hi a : ℝ} {f : SpatialFlow S n} {v : S → ℝ → Lp ℝ 1 (domainMeasure U)}

/-- The trace of the restarted solution may be any representative of its
L¹ class at the new initial time. No compatibility assumption is needed. -/
theorem restart_weak_at
    (data : AverageData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi)
    (dr : f.DriftBound U) (rep : f.Represents U v) (pa : 0 < a)
    {g : (Fin n → ℝ) → S → ℝ}
    (slice : ∀ i, ⇑(v i a) =ᵐ[domainMeasure U] fun x => g x i) :
    WeakIdentity (domainMeasure U) N (fun t => f.A (a+t)) (fun t => f.b (a+t))
      g (fun t => f.u (a+t)) (fun t => f.p (a+t)) := by
  intro φ sm kg T tp η s k off
  let μ := domainMeasure U
  let ξ := fun z : ℝ × (Fin n → ℝ) => η ((-a,0) + z)
  have c : ContDiff ℝ ∞ ξ := s.comp (contDiff_const.add contDiff_id)
  have m : HasCompactSupport ξ := by
    have q : IsCompact ((fun z : ℝ × (Fin n → ℝ) => (a,0) + z) '' tsupport η) :=
      IsCompact.image k (continuous_const.add continuous_id)
    apply HasCompactSupport.of_support_subset_isCompact q
    intro z hz
    refine ⟨(-a,0) + z,subset_tsupport η hz,?_⟩
    change (a,(0 : Fin n → ℝ)) + ((-a,0) + z) = z
    ext <;> simp
  have shift (t : ℝ) (x : Fin n → ℝ) : ξ (a+t,x) = η (t,x) ∧
      fderiv ℝ ξ (a+t,x) = fderiv ℝ η (t,x) := by
    have h : (-a,(0 : Fin n → ℝ)) + (a+t,x) = (t,x) := by ext <;> simp
    unfold ξ
    rw [fderiv_comp_add_left,h]
    exact ⟨rfl,rfl⟩
  let R := avg μ (source N φ ξ f.u f.p f.A)
  let H := avg μ (transport φ ξ f.u f.b)
  let b := ∫ x, ξ (0,x) * φ (f.initial x) ∂μ
  have ep (t : ℝ) (ht : 0 < t) :
      (∫ x, ξ (t,x) * φ (fun i => v i t x) ∂μ) = primitive b (fun t => R t + H t) t :=
    endpoint data dr.1 dr.2 sm kg c m (v := v) (fun i => (rep i).1)
      (fun i => (rep i).2.2) t ht
  have e₀ : (∫ x, η (0,x) * φ (g x) ∂μ) = primitive b (fun t => R t + H t) a := by
    refine Eq.trans ?_ (ep a pa)
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr slice] with x hx
    have e := (shift 0 x).1
    rw [add_zero] at e
    rw [e,show (fun i => v i a x) = g x from funext hx]
  have e₁ : 0 = primitive b (fun t => R t + H t) (a+T) := by
    rw [← ep _ (add_pos pa tp)]
    simp only [(shift T _).1,off T le_rfl,zero_mul,integral_zero]
  have i (t : ℝ) (ht : 0 < t) :
      IntervalIntegrable R volume 0 t ∧ IntervalIntegrable H volume 0 t := by
    obtain ⟨_,ir,ih⟩ := MovingTest.integrable data dr.1 dr.2 sm kg c m t ht
    rw [intervalIntegrable_iff,intervalIntegrable_iff,uIoc_of_le ht.le]
    exact ⟨ir.integral_prod_left,ih.integral_prod_left⟩
  have sub : uIcc a (a+T) ⊆ uIcc 0 (a+T) := by
    rw [uIcc_of_le (le_add_of_nonneg_right tp.le),uIcc_of_le (add_pos pa tp).le]
    exact Icc_subset_Icc pa.le le_rfl
  have ir := (i (a+T) (add_pos pa tp)).1.mono_set sub
  have ih := (i (a+T) (add_pos pa tp)).2.mono_set sub
  have ia := (i a pa).1.add (i a pa).2
  have id : (∫ t in (0:ℝ)..T, R (a+t)) =
      -(∫ x, η (0,x) * φ (g x) ∂μ) - ∫ t in (0:ℝ)..T, H (a+t) := by
    rw [intervalIntegral.integral_comp_add_left,intervalIntegral.integral_comp_add_left,
      add_zero,e₀]
    unfold primitive at *
    rw [← intervalIntegral.integral_add_adjacent_intervals ia (ir.add ih),
      intervalIntegral.integral_add ir ih] at e₁
    linarith only [e₁]
  simpa only [R,H,avg,source,transport,fun t x => (shift t x).1,fun t x => (shift t x).2] using id

theorem restart_weak_rep
    (data : AverageData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi)
    (dr : f.DriftBound U) (rep : f.Represents U v) (pa : 0 < a) :
    WeakIdentity (domainMeasure U) N (fun t => f.A (a+t)) (fun t => f.b (a+t))
      (fun x i => v i a x) (fun t => f.u (a+t)) (fun t => f.p (a+t)) :=
  restart_weak_at data dr rep pa (fun _ => EventuallyEq.rfl)

theorem restart_weak
    (data : AverageData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi)
    (dr : f.DriftBound U) (rep : f.Represents U v) (pa : 0 < a)
    (slice : ∀ i, ⇑(v i a) =ᵐ[domainMeasure U] fun x => f.u a x i) :
    WeakIdentity (domainMeasure U) N (fun t => f.A (a+t)) (fun t => f.b (a+t))
      (f.u a) (fun t => f.u (a+t)) (fun t => f.p (a+t)) :=
  restart_weak_at data dr rep pa slice

end SpatialFlow
end SpatialRDAttractor.Entry

