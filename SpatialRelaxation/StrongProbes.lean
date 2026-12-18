module

public import SpatialRelaxation.StrongSlice
public import SpatialRelaxation.StrongApprox
public import SpatialRelaxation.StrongTrace

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {U : Set (Fin n → ℝ)} {N : Network S E} {q : S → ℝ}
    {lo hi B : ℝ} {f : SpatialFlow S n} [IsProbabilityMeasure (domainMeasure U)]

/-- A countable set of spatial tests suffices at almost every time. The
gradient cost depends on the time slice, uniformly in the accuracy. -/
theorem raw_strong_probes (data : AverageData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi)
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ k, 0 ≤ f.u t x k)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) f.u f.p)
    (op : IsOpen U)
    (bd : Bornology.IsBounded U) (φ : (S → ℝ) → ℝ) (sm : ContDiff ℝ ∞ φ)
    (kg : HasCompactSupport φ) :
    ∃ M ≥ (0:ℝ), ∃ P : ℝ → ℝ, (∀ t, 0 ≤ P t) ∧
      (∀ T > (0:ℝ), IntegrableOn P (Ioc 0 T)) ∧
      ∃ J : Set ((Fin n → ℝ) → ℝ), J.Countable ∧
      (∀ ψ ∈ J, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ x, |ψ x| ≤ M) ∧
      ∀ᵐ t : ℝ, 0 < t → ∀ ε > (0:ℝ), ∃ ψ ∈ J,
        (∫ x, (φ (f.u t x) - ψ x)^2 ∂domainMeasure U) ≤ ε ∧
        (∫ x, ∑ k, (coordGradient ψ x k)^2 ∂domainMeasure U) ≤ P t := by
  obtain ⟨M,mp,C,cp,approx⟩ := strongSlice (n := n) φ sm kg
  let μ := domainMeasure U
  let P := fun t => 2*(C*(1+∫ x, ‖f.p t x‖^2 ∂μ))+2*n
  have support : ∀ᵐ x ∂μ, x ∈ closure U := (domainSupport op).mono fun _ hx => subset_closure hx
  obtain ⟨J,ct,tests,probe⟩ := strong_approx bd.isCompact_closure support M
  refine ⟨M,mp,P,?_,?_,J,ct,tests,?_⟩
  · intro t
    have ip : 0 ≤ ∫ x, ‖f.p t x‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    unfold P
    positivity
  · intro T tp
    have e := (data.energy T tp).integral_prod_left
    exact (((((integrable_const (1:ℝ)).add e).const_mul C).const_mul 2).add
      (integrable_const (2*(n:ℝ))))
  · have gd := (ae_restrict_iff' measurableSet_Ioi).mp grad
    filter_upwards [gd,nn] with t hg hn tp
    have mv : Measurable (f.u t) := data.mu.comp (measurable_const.prodMk measurable_id)
    obtain ⟨g,sg,cg,bg,lim,en⟩ := approx op bd mv (hn tp.le) (hg tp)
    obtain ⟨D,hD⟩ := kg.exists_bound_of_continuous sm.continuous
    have mem : MemLp (fun x => φ (f.u t x)) 2 μ :=
      MemLp.of_bound (sm.continuous.measurable.comp mv).aestronglyMeasurable D
        (Eventually.of_forall fun x => hD _)
    exact probe _ mem g sg cg bg lim _ en

theorem strong_probes (h : f.Admitted U N q lo hi B) (op : IsOpen U)
    (bd : Bornology.IsBounded U) (φ : (S → ℝ) → ℝ) (sm : ContDiff ℝ ∞ φ)
    (kg : HasCompactSupport φ) :
    ∃ M ≥ (0:ℝ), ∃ P : ℝ → ℝ, (∀ t, 0 ≤ P t) ∧
      (∀ T > (0:ℝ), IntegrableOn P (Ioc 0 T)) ∧
      ∃ J : Set ((Fin n → ℝ) → ℝ), J.Countable ∧
      (∀ ψ ∈ J, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ x, |ψ x| ≤ M) ∧
      ∀ᵐ t : ℝ, 0 < t → ∀ ε > (0:ℝ), ∃ ψ ∈ J,
        (∫ x, (φ (f.u t x) - ψ x)^2 ∂domainMeasure U) ≤ ε ∧
        (∫ x, ∑ k, (coordGradient ψ x k)^2 ∂domainMeasure U) ≤ P t :=
  raw_strong_probes (f := f) h.data h.nn h.grad op bd φ sm kg

end SpatialRDAttractor.Entry
