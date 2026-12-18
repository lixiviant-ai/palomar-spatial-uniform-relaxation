module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import SpatialRelaxation.NeumannProductLimit
public import SpatialRelaxation.NeumannApprox

@[expose] public section

open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {v w : (Fin n → ℝ) → ℝ} {a c : (Fin n → ℝ) → Fin n → ℝ}

/-- Leibniz rule in the completion of ambient C¹ jets. The uniform
bounds apply only to the values, not to the weak derivatives. -/
theorem SobolevGradient.product [IsFiniteMeasure (domainMeasure U)]
    (h : SobolevGradient (domainMeasure U) v a)
    (g : SobolevGradient (domainMeasure U) w c) {K L : ℝ}
    (hv : ∀ᵐ x ∂domainMeasure U, |v x| ≤ K) (hw : ∀ᵐ x ∂domainMeasure U, |w x| ≤ L) :
    SobolevGradient (domainMeasure U) (fun x => v x * w x)
      (fun x i => v x * c x i + w x * a x i) := by
  let μ := domainMeasure U
  obtain ⟨A,f,_,sf,bf,lf,mf,df⟩ := h.bounded_approx hv
  obtain ⟨B,u,_,su,bu,lu,mu,du⟩ := g.bounded_approx hw
  have mv := h.1.aestronglyMeasurable
  have mw := g.1.aestronglyMeasurable
  have af (j) := (sf j).continuous.aestronglyMeasurable (μ := μ)
  have au (j) := (su j).continuous.aestronglyMeasurable (μ := μ)
  have im (j) : MemLp (u j) 2 μ := MemLp.of_bound (au j) B
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact bu j x)
  have m₁ (i) := bounded_mul_L2 mv hv (g.2.1 i)
  have m₂ (i) := bounded_mul_L2 mw hw (h.2.1 i)
  have b₁ (j i) := bounded_mul_L2 (af j) (Eventually.of_forall (bf j)) (mu j i)
  have b₂ (j i) := bounded_mul_L2 (au j) (Eventually.of_forall (bu j)) (mf j i)
  have eq (j x i) : coordGradient (f j * u j) x i =
      f j x * coordGradient (u j) x i + u j x * coordGradient (f j) x i := by
    simp [coordGradient,fderiv_mul ((sf j).differentiable one_ne_zero x)
      ((su j).differentiable one_ne_zero x)]
  have mg (j i) : MemLp (fun x => coordGradient (f j * u j) x i) 2 μ := by
    simp_rw [eq]
    exact (b₁ j i).add (b₂ j i)
  refine ⟨bounded_mul_L2 mv hv g.1,fun i => (m₁ i).add (m₂ i),
    fun j => f j * u j,fun j => (sf j).mul (su j),
    fun j => bounded_mul_L2 (af j) (Eventually.of_forall (bf j)) (im j),mg,?_,?_⟩
  · have l : Tendsto (fun j => ∫ x, (u j x - w x)^2 ∂μ) atTop (𝓝 0) := by
      rw [← integral_zero (Fin n → ℝ) ℝ (μ := μ)]
      apply tendsto_integral_of_dominated_convergence (fun _ => (B+L)^2)
      · exact fun j => ((au j).sub mw).pow 2
      · exact integrable_const _
      · intro j
        filter_upwards [hw] with x hx
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (bu j x) hx)) _
      filter_upwards [lu] with x hx
      simpa using ((hx.sub_const (w x)).pow 2)
    simp_rw [Pi.mul_apply,sub_sq_comm (v _ * w _) _]
    exact bounded_multiplier_limit im g.1 af mv bf l lf
  have m (j i) := (mg j i).sub ((m₁ i).add (m₂ i))
  have step (i) : Tendsto (fun j => ∫ x,
      (coordGradient (f j * u j) x i - (v x*c x i + w x*a x i))^2 ∂μ) atTop (𝓝 0) := by
    have d₁ := bounded_multiplier_limit (fun j => mu j i) (g.2.1 i) af mv bf (du i) lf
    have d₂ := bounded_multiplier_limit (fun j => mf j i) (h.2.1 i) au mw bu (df i) lu
    refine Truncation.sq_limit (a := fun j x => f j x * coordGradient (u j) x i - v x*c x i)
      (b := fun j x => u j x * coordGradient (f j) x i - w x*a x i)
      (fun j => (b₁ j i).sub (m₁ i)) (fun j => (b₂ j i).sub (m₂ i))
      (fun j => m j i) d₁ d₂ ?_
    intro j x
    rw [eq,add_sub_add_comm]
    exact abs_add_le _ _
  have sum := tendsto_finsetSum Finset.univ fun i _ => step i
  rw [Finset.sum_const_zero] at sum
  apply sum.congr'
  filter_upwards with j
  exact (integral_finsetSum _ fun i _ => (m j i).integrable_sq).symm

end SpatialRDAttractor.Entry
