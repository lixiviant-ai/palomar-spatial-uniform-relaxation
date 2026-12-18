module

public import SpatialRelaxation.EulerTimeWeak
public import SpatialRelaxation.EulerScalarAlgebra
public import SpatialRelaxation.EulerScalarIntegrals

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {T M L : ℝ} {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {φ : (S → ℝ) → ℝ} {v : ℝ × (Fin n → ℝ) → S → ℝ}
    {g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ}
    {η : ℝ × (Fin n → ℝ) → ℝ} {a : ℝ × (Fin n → ℝ) → Fin n → ℝ}

set_option maxHeartbeats 800000 in
theorem euler_forcing_weak (N : Network S E) (d : S → ℝ) (tp : 0 < T)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ)) (mv : Measurable v)
    (mg : ∀ i, Measurable (g i))
    (mem : ∀ i k, MemLp (fun z => g i z k) 2 (cylMeasure U T))
    (me : Measurable η) (ma : Measurable a)
    (be : ∀ z, 0 ≤ z.1 → |η z| ≤ M) (ba : ∀ z, 0 ≤ z.1 → ∀ k, |a z k| ≤ L) :
    let P := fun z k i => g i z k
    let r := fun z => gradient (v z) (P z)
    capForcing U T φ (fun t x => η (t,x)) (fun t x => a (t,x)) v r
      (fun i z => N.field (v z) i) (fun i k z => d i*r z k i) =
    ∫ t in (0:ℝ)..T, ∫ x, η (t,x)*rate N φ (v (t,x)) (P (t,x)) (spatialDiagonal n d) -
      ∑ k, a (t,x) k * fderiv ℝ φ (v (t,x)) (diffusion (spatialDiagonal n d) (r (t,x)) k)
        ∂domainMeasure U := by
  intro P r
  let μ := cylMeasure U T
  let A := fun i z => (η z*fderiv ℝ φ (v z) (Pi.single i 1))*N.field (v z) i
  let B := fun i k z => (η z*fderiv ℝ (fderiv ℝ φ) (v z) (r z k) (Pi.single i 1) +
    fderiv ℝ φ (v z) (Pi.single i 1)*a z k)*(d i*r z k i)
  let G := fun i z => A i z - ∑ k, B i k z
  have hi (i) : Integrable (A i) μ ∧ ∀ k, Integrable (B i k) μ :=
    euler_scalar_integrals N d sm kg mv mg mem me ma be ba i
  have ib (i) := integrable_finsetSum Finset.univ fun k _ => (hi i).2 k
  have ig (i : S) (_ : i ∈ Finset.univ) : Integrable (G i) μ := (hi i).1.sub (ib i)
  have e : capForcing U T φ (fun t x => η (t,x)) (fun t x => a (t,x)) v r
      (fun i z => N.field (v z) i) (fun i k z => d i*r z k i) = ∫ z, ∑ i, G i z ∂μ := by
    rw [integral_finsetSum _ ig]
    unfold capForcing
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold G
    rw [integral_sub (hi i).1 (ib i),integral_finsetSum _ (fun k _ => (hi i).2 k)]
  rw [e,euler_interval tp (integrable_finsetSum _ ig)]
  apply intervalIntegral.integral_congr
  intro t _
  apply integral_congr_ae
  exact ae_of_all _ fun x => euler_scalar_algebra N φ (v (t,x)) (P (t,x)) d (η (t,x)) (a (t,x))

end SpatialRDAttractor.Entry
