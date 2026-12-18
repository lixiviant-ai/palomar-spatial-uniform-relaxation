module

public import SpatialRelaxation.EntropyEndpoint

@[expose] public section
open MeasureTheory Set Real Filter Topology
namespace SpatialRDAttractor.Entry
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f u : X → ℝ} {K q : ℝ}

/-- Removal of a common shift in the entropy and square-root increment,
including vacuum in either endpoint. -/
theorem euler_limit (mf : Measurable f) (mu : Measurable u)
    (bf : ∀ᵐ x ∂μ, f x ∈ Icc (0:ℝ) K) (bu : ∀ᵐ x ∂μ, u x ∈ Icc (0:ℝ) K) (qp : 0 < q) :
    Tendsto (fun δ : ℝ => ∫ x, rel q (u x+δ) + (√(f x+δ)-√(u x+δ))^2 ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, rel q (u x) + (√(f x)-√(u x))^2 ∂μ)) := by
  let F := fun p : ℝ × ℝ => rel q p.2 + (√p.1-√p.2)^2
  have cf : Continuous F :=
    ((continuous_rel qp).comp continuous_snd).add
      (((continuous_sqrt.comp continuous_fst).sub (continuous_sqrt.comp continuous_snd)).pow 2)
  let I := Icc (0:ℝ) (K+1)
  have compact : IsCompact I := isCompact_Icc
  obtain ⟨B,hB⟩ := (compact.prod compact).exists_bound_of_continuousOn cf.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun δ =>
      (cf.measurable.comp ((mf.add_const δ).prodMk (mu.add_const δ))).aestronglyMeasurable
  · have small : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ 1 :=
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds zero_lt_one)
    have pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    filter_upwards [small,pos] with δ hδ hp
    filter_upwards [bf,bu] with x hx hy
    exact hB (f x+δ,u x+δ) ⟨⟨add_nonneg hx.1 hp.le,add_le_add hx.2 hδ⟩,
      ⟨add_nonneg hy.1 hp.le,add_le_add hy.2 hδ⟩⟩
  filter_upwards with x
  have c : Continuous (fun δ : ℝ => F (f x+δ,u x+δ)) :=
    cf.comp ((continuous_const.add continuous_id').prodMk (continuous_const.add continuous_id'))
  simpa only [F,add_zero] using (c.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

theorem euler_rel_limit (mf : Measurable f) (bf : ∀ᵐ x ∂μ, f x ∈ Icc (0:ℝ) K)
    (qp : 0 < q) :
    Tendsto (fun δ : ℝ => ∫ x, rel q (f x+δ) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ x, rel q (f x) ∂μ)) := by
  simpa using euler_limit mf mf bf bf qp

end SpatialRDAttractor.Entry

