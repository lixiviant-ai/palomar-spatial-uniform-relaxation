module

public import SpatialRelaxation.StrongTrace
public import SpatialRelaxation.StrongAnchor

@[expose] public section

open MeasureTheory Real Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- Approximate the earlier or later slice y by bounded spatial probes g.
Only the difference of the two pairings is needed. The error is quadratic. -/
private theorem pair_distance_aux {x y g : X → ℝ}
    (ix : MemLp x 2 μ) (iy : MemLp y 2 μ) (ig : MemLp g 2 μ) :
    (∫ z, |x z-y z| ∂μ)^2 ≤
      2*((∫ z, (x z)^2 ∂μ)-(∫ z, (y z)^2 ∂μ)) -
      4*((∫ z, g z*x z ∂μ)-(∫ z, g z*y z ∂μ)) + 4*∫ z, (y z-g z)^2 ∂μ := by
  let d := ∫ z, |x z-y z| ∂μ
  have i₁ : Integrable (fun z => |x z-y z|) μ :=
    ((ix.sub iy).integrable (by norm_num)).abs
  have i₂ : Integrable (fun z => (y z-g z)^2) μ := (iy.sub ig).integrable_sq
  have i₃ : Integrable (fun z => g z*x z) μ := ig.integrable_mul ix
  have i₄ : Integrable (fun z => g z*y z) μ := ig.integrable_mul iy
  have i₅ := (ix.integrable_sq.sub iy.integrable_sq).const_mul (2:ℝ)
  have i₆ := (i₃.sub i₄).const_mul (4:ℝ)
  have a := integral_mono ((i₁.const_mul (2*d)).sub (integrable_const (d^2)))
    ((i₅.sub i₆).add (i₂.const_mul 4)) (by
      intro z
      simp only [Pi.sub_apply,Pi.add_apply]
      linarith only [sq_nonneg (d-|x z-y z|),sq_abs (x z-y z),
        sq_nonneg (x z-y z+2*(y z-g z))])
  simp only [Pi.sub_apply,Pi.add_apply] at a
  erw [integral_sub (i₁.const_mul _) (integrable_const _),integral_const_mul,integral_const,
    probReal_univ,one_smul,integral_add (i₅.sub i₆) (i₂.const_mul 4),
    integral_sub i₅ i₆,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_sub ix.integrable_sq iy.integrable_sq,integral_sub i₃ i₄] at a
  unfold d at a
  linarith only [a]

theorem strong_pair_distance {x y : X → ℝ} {a b : Lp ℝ 1 μ} {R P : ℝ}
    (ix : MemLp x 2 μ) (iy : MemLp y 2 μ) (ha : ⇑a =ᵐ[μ] x) (hb : ⇑b =ᵐ[μ] y)
    (sq : |(∫ z, (x z)^2 ∂μ)-(∫ z, (y z)^2 ∂μ)| ≤ R)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ g : X → ℝ, MemLp g 2 μ ∧
      (∫ z, (y z-g z)^2 ∂μ) ≤ ε ∧
      |(∫ z, g z*x z ∂μ)-(∫ z, g z*y z ∂μ)| ≤ P) :
    dist a b ^ 2 ≤ 2*R+4*P := by
  have eq : dist a b = ∫ z, |x z-y z| ∂μ := by
    rw [L1.dist_eq_integral_dist]
    refine integral_congr_ae ?_
    filter_upwards [ha,hb] with z hz h
    rw [Real.dist_eq,hz,h]
  rw [eq]
  by_contra! lt
  obtain ⟨g,ig,e,p⟩ := approx _ (div_pos (sub_pos.mpr lt) (by norm_num : (0:ℝ)<8))
  linarith only [lt,e,(abs_le.mp p).1,(abs_le.mp sq).2,pair_distance_aux ix iy ig]

end SpatialRDAttractor.Entry
