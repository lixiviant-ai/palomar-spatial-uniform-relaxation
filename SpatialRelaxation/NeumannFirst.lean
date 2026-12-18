module

public import SpatialRelaxation.NeumannProjection

/-! Existence of the first positive Neumann frequency and sharp Poincaré. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace SpatialRDAttractor.Entry.NeumannBasis

variable {n : ℕ} {U : Set (Fin n → ℝ)} (b : NeumannBasis U)

/-- Distance from an interior point cannot be constant on an open domain
of positive dimension. This rules out a one-dimensional Hilbert space. -/
theorem exists_nonconstant (hn : 0 < n) (op : IsOpen U) (bd : Bornology.IsBounded U)
    (ne : U.Nonempty) : ∃ i, i ≠ b.zero := by
  classical
  let _ := domainProbability op bd ne
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨x,hx⟩ := ne
  let f := fun y => dist y x
  have c : Continuous f := continuous_id.dist continuous_const
  obtain ⟨R,r⟩ := (Metric.isBounded_iff_subset_closedBall x).mp bd
  have mem : MemLp f 2 (domainMeasure U) := by
    refine MemLp.of_bound c.aestronglyMeasurable R ?_
    filter_upwards [domainSupport op] with y hy
    rw [Real.norm_of_nonneg (show 0 ≤ f y from dist_nonneg)]
    exact Metric.mem_closedBall.mp (r hy)
  let v := mem.toLp f
  by_contra! one
  have e := (b.e.hasSum_repr v).tsum_eq
  rw [tsum_eq_single b.zero (fun i hi => (hi (one i)).elim)] at e
  let d := b.e.repr v b.zero
  obtain ⟨a,_,ha⟩ := b.constant
  have eq : f =ᵐ[domainMeasure U] fun _ => d*a := by
    have hv : ⇑(d • b.e b.zero) =ᵐ[domainMeasure U] f := by
      rw [show d • b.e b.zero = v from e]
      exact mem.coeFn_toLp
    exact hv.symm.trans ((Lp.coeFn_smul d (b.e b.zero)).trans (ha.const_smul d))
  have q : (volume U)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr bd.measure_lt_top.ne
  have eq' : f =ᵐ[volume.restrict U] fun _ => d*a :=
    (Measure.ae_ennreal_smul_measure_iff q).mp eq
  have same := Measure.eqOn_open_of_ae_eq eq' op c.continuousOn continuousOn_const
  have incl : U ⊆ {x} := by
    intro y hy
    have h : dist y x = dist x x := (same hy).trans (same hx).symm
    exact dist_eq_zero.mp (h.trans (dist_self x))
  exact (op.measure_pos volume ⟨x,hx⟩).ne' (measure_mono_null incl (measure_singleton x))

theorem first_positive (hn : 0 < n) (op : IsOpen U) (bd : Bornology.IsBounded U)
    (ne : U.Nonempty) :
    ∃ i, 0 < b.μ i ∧ ∀ j, j ≠ b.zero → b.μ i ≤ b.μ j := by
  obtain ⟨j,hj⟩ := b.exists_nonconstant hn op bd ne
  let S := {i | b.μ i ≤ b.μ j ∧ i ≠ b.zero}
  have fs : S.Finite := (b.finite (b.μ j)).subset fun _ h => h.1
  obtain ⟨i,hi,m⟩ := Set.exists_min_image S b.μ fs ⟨j,le_rfl,hj⟩
  refine ⟨i,lt_of_le_of_ne (b.nonneg i) (b.others i hi.2).1.symm,?_⟩
  intro k hk
  rcases le_total (b.μ k) (b.μ j) with p|p
  · exact m k ⟨p,hk⟩
  exact hi.1.trans p

theorem first_estimate {M : ℝ} (high : ∀ j, j ≠ b.zero → M ≤ b.μ j)
    {f : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (h : SobolevGradient (domainMeasure U) f a) :
    M*((∫ x, f x^2 ∂domainMeasure U) - (∫ x, f x ∂domainMeasure U)^2) ≤
      ∫ x, ∑ k, (a x k)^2 ∂domainMeasure U := by
  classical
  obtain ⟨c,hc,eq⟩ := b.constant
  have m : (∫ x, b.e b.zero x * f x ∂domainMeasure U) = c * ∫ x, f x ∂domainMeasure U := by
    rw [← integral_const_mul]
    exact integral_congr_ae (eq.mono fun x hx => congrArg (fun r => r * f x) hx)
  have cs : c^2 = 1 := by rw [← sq_abs,hc,one_pow]
  simpa only [Finset.sum_singleton,b.freq_zero,zero_mul,zero_add,m,mul_pow,cs,one_mul] using
    b.projection M {b.zero} (fun i hi => high i (by simpa using hi)) h

theorem sharp_poincare [IsProbabilityMeasure (domainMeasure U)]
    {M : ℝ} (high : ∀ j, j ≠ b.zero → M ≤ b.μ j)
    {f : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (h : SobolevGradient (domainMeasure U) f a) :
    M*(∫ x, (f x - ∫ y, f y ∂domainMeasure U)^2 ∂domainMeasure U) ≤
      ∫ x, ∑ k, (a x k)^2 ∂domainMeasure U := by
  let c := ∫ x, f x ∂domainMeasure U
  have e : (∫ x, (f x-c)^2 ∂domainMeasure U) = (∫ x, f x^2 ∂domainMeasure U) - c^2 := by
    have i := h.1.integrable_sq
    have j := ((h.1.integrable (by norm_num)).const_mul 2).mul_const c
    have ij : Integrable (fun x => f x^2 - 2*f x*c) (domainMeasure U) := i.sub j
    simp only [sub_sq]
    rw [integral_add ij (integrable_const _),integral_sub i j,
      integral_mul_const,integral_const_mul,integral_const,probReal_univ,one_smul]
    unfold c
    ring
  rw [e]
  exact b.first_estimate high h

/-- The first positive mode realizes equality in the Poincaré estimate. -/
theorem sharp_attained {i : b.ι} (hi : 0 < b.μ i) :
    (∫ x, (b.e i x - ∫ y, b.e i y ∂domainMeasure U)^2 ∂domainMeasure U) = 1 ∧
    (∫ x, ∑ k, ((b.w i).val.snd k x)^2 ∂domainMeasure U) = b.μ i := by
  have ne : i ≠ b.zero := by
    intro e
    rw [e,b.freq_zero] at hi
    exact lt_irrefl _ hi
  refine ⟨?_,neumann_mode_energy b.e b.μ b.w b.value b.weak i⟩
  simp only [(b.others i ne).2,sub_zero]
  rw [← domainL2_norm_sq,b.e.orthonormal.norm_eq_one,one_pow]

end SpatialRDAttractor.Entry.NeumannBasis

