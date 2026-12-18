module

public import SpatialRelaxation.EntropyEndpoint
public import SpatialRelaxation.EulerOrder

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry

theorem euler_gap {x y δ q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (dp : 0 < δ) (qp : 0 < q) :
    rel q (y+δ) + (√(x+δ)-√(y+δ))^2 + x*log ((y+δ)/q) ≤
      rel q (x+δ) + y*log ((y+δ)/q) := by
  have xp := add_pos_of_nonneg_of_pos hx dp
  have yp := add_pos_of_nonneg_of_pos hy dp
  have bound := root_rel xp.le yp
  unfold rel at *
  rw [log_div xp.ne' yp.ne'] at bound
  rw [log_div xp.ne' qp.ne',log_div yp.ne' qp.ne']
  linarith

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f u : X → ℝ} {K q : ℝ}

theorem euler_box_integrable (mf : Measurable f) (mu : Measurable u)
    (bf : ∀ᵐ x ∂μ, f x ∈ Icc (0:ℝ) K) (bu : ∀ᵐ x ∂μ, u x ∈ Icc (0:ℝ) K)
    {g : ℝ × ℝ → ℝ} (cg : Continuous g) :
    Integrable (fun x => g (f x,u x)) μ := by
  obtain ⟨C,hc⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := K)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := K))).exists_bound_of_continuousOn cg.continuousOn
  refine (integrable_const C).mono' (cg.measurable.comp (mf.prodMk mu)).aestronglyMeasurable ?_
  filter_upwards [bf,bu] with x h j
  exact hc _ ⟨h,j⟩

theorem euler_rel_int (mf : Measurable f)
    (bf : ∀ᵐ x ∂μ, f x ∈ Icc (0:ℝ) K) (qp : 0 < q) (δ : ℝ) :
    Integrable (fun x => rel q (f x+δ)) μ :=
  euler_box_integrable mf mf bf bf (g := fun p => rel q (p.1+δ))
    ((continuous_rel qp).comp (continuous_fst.add continuous_const))

theorem euler_jump_int (mf : Measurable f) (mu : Measurable u)
    (bf : ∀ᵐ x ∂μ, f x ∈ Icc (0:ℝ) K) (bu : ∀ᵐ x ∂μ, u x ∈ Icc (0:ℝ) K)
    (δ : ℝ) : Integrable (fun x => (√(f x+δ)-√(u x+δ))^2) μ :=
  euler_box_integrable mf mu bf bu (g := fun p => (√(p.1+δ)-√(p.2+δ))^2) (by fun_prop)

end SpatialRDAttractor.Entry
