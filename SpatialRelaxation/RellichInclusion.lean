module

public import SpatialRelaxation.NeumannForm
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

open MeasureTheory Set Filter Topology Metric

namespace SpatialRDAttractor.Entry

private theorem compact_closure_of_cauchy_subseq {X : Type*} [MetricSpace X] [CompleteSpace X]
    {s : Set X} (h : ∀ f : ℕ → X, (∀ j, f j ∈ s) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ CauchySeq (f ∘ σ)) : IsCompact (closure s) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro f hf
  choose g hg close using fun j => Metric.mem_closure_iff.mp (hf j) (1/((j:ℝ)+1)) (by positivity)
  obtain ⟨σ,hs,c⟩ := h g hg
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete c
  have d : Tendsto (fun j => dist (g j) (f j)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro j
    rw [dist_comm]
    exact (close j).le
  exact ⟨a,isClosed_closure.mem_of_tendsto ha (Eventually.of_forall fun j =>
    subset_closure (hg (σ j))),σ,hs,ha.congr_dist (d.comp hs.tendsto_atTop)⟩

variable {n : ℕ} {U : Set (Fin n → ℝ)}

theorem domainL2_norm_sq_volume {v : DomainL2 U} {f : (Fin n → ℝ) → ℝ}
    (eq : v =ᵐ[domainMeasure U] f) :
    ‖v‖^2 = (volume.real U)⁻¹ * (∫ x in U, (f x)^2) := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,
    show (∫ x, inner ℝ (v x) (v x) ∂domainMeasure U) =
      (∫ x, (f x)^2 ∂domainMeasure U) by
        apply integral_congr_ae
        filter_upwards [eq] with x hx
        simp [hx,sq],
    domainMeasure,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,Measure.real]

private theorem smoothJet_bounds (bU : Bornology.IsBounded U) (hp : 0 < volume.real U)
    {v : JetL2 U} (hv : v ∈ ball (0 : JetL2 U) 1) (h : v ∈ smoothJets U) :
    ∃ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f ∧ v.fst =ᵐ[domainMeasure U] f ∧
      (∫ x in U, (f x)^2) ≤ volume.real U ∧
      (∫ x in U, ∑ i, (coordGradient f x i)^2) ≤ volume.real U := by
  obtain ⟨f,hf,eq,e⟩ := h
  refine ⟨f,hf,eq,?_⟩
  have b : ‖v‖^2 ≤ 1 := by
    rw [mem_ball_zero_iff] at hv
    simpa using pow_le_pow_left₀ (norm_nonneg _) hv.le 2
  rw [WithLp.prod_norm_sq_eq_of_L2] at b
  have q : ‖v.fst‖^2 ≤ 1 := by linarith only [b,sq_nonneg ‖v.snd‖]
  have r : ‖v.snd‖^2 ≤ 1 := by linarith only [b,sq_nonneg ‖v.fst‖]
  rw [domainL2_norm_sq_volume eq,inv_mul_le_iff₀ hp,mul_one] at q
  refine ⟨q,?_⟩
  rw [PiLp.norm_sq_eq_of_L2] at r
  simp_rw [domainL2_norm_sq_volume (e _)] at r
  have ig (i : Fin n) : IntegrableOn (fun x => (coordGradient f x i)^2) U :=
    ((((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2).continuousOn.integrableOn_compact
      bU.isCompact_closure).mono_set subset_closure
  rw [← Finset.mul_sum, inv_mul_le_iff₀ hp,mul_one] at r
  rw [integral_finsetSum _ (fun i _ => ig i)]
  exact r

/-- Compact embedding of the form domain follows from the smooth
Rellich criterion, with no regularity hypothesis on limits of jets. -/
theorem formInclusion_compact (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (smoothRellich : ∀ f : ℕ → (Fin n → ℝ) → ℝ, (∀ j, ContDiff ℝ 1 (f j)) →
      ∀ B : ℝ, (∀ j, (∫ x in U, (f j x)^2) ≤ B) →
      (∀ j, (∫ x in U, ∑ i, (coordGradient (f j) x i)^2) ≤ B) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto
        (fun p : ℕ × ℕ => ∫ x in U, (f (σ p.1) x - f (σ p.2) x)^2) atTop (𝓝 0)) :
    IsCompactOperator (formInclusion U) := by
  let A := ball (0 : JetL2 U) 1 ∩ (smoothJets U : Set (JetL2 U))
  let P : JetL2 U →L[ℝ] DomainL2 U := WithLp.fstL 2 ℝ _ _
  have hp : 0 < volume.real U :=
    ENNReal.toReal_pos (op.measure_pos volume ne).ne' bd.measure_lt_top.ne
  refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact _).mpr
    ⟨ball 0 1,ball_mem_nhds _ zero_lt_one,closure (P '' A),?_,?_⟩
  · apply compact_closure_of_cauchy_subseq
    intro a h
    choose v hv av using h
    choose f hf eq b g using fun j => smoothJet_bounds bd hp (hv j).1 (hv j).2
    obtain ⟨σ,hs,lim⟩ := smoothRellich f hf _ b g
    refine ⟨σ,hs,cauchySeq_iff_tendsto_dist_atTop_0.mpr ?_⟩
    have t := (lim.const_mul (volume.real U)⁻¹).sqrt
    rw [mul_zero,Real.sqrt_zero] at t
    refine t.congr' (Eventually.of_forall ?_)
    intro p
    have e : (⇑(a (σ p.1) - a (σ p.2))) =ᵐ[domainMeasure U]
        fun x => f (σ p.1) x - f (σ p.2) x := by
      rw [← av,← av]
      exact (Lp.coeFn_sub _ _).trans ((eq _).sub (eq _))
    simp only [Function.comp_apply,dist_eq_norm,← domainL2_norm_sq_volume e,
      Real.sqrt_sq (norm_nonneg _)]
  · rintro _ ⟨v,hv,rfl⟩
    have b : v.val ∈ ball (0 : JetL2 U) 1 := by
      rw [mem_ball_zero_iff] at hv ⊢
      exact hv
    have a : v.val ∈ closure A := isOpen_ball.inter_closure ⟨b,v.property⟩
    exact image_closure_subset_closure_image P.continuous ⟨v.val,a,rfl⟩

end SpatialRDAttractor.Entry
