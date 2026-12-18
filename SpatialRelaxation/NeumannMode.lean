module

public import SpatialRelaxation.NeumannShell
public import SpatialRelaxation.NeumannPair
public import SpatialRelaxation.NeumannBound

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry.NeumannBasis

variable {n : ℕ} {U : Set (Fin n → ℝ)} (b : NeumannBasis U) (i : b.ι)

theorem flux_split {v R : (Fin n → ℝ) → ℝ} {a F : (Fin n → ℝ) → Fin n → ℝ}
    (hv : SobolevGradient (domainMeasure U) v a)
    (ir : Integrable R (domainMeasure U))
    (mf : ∀ k, MemLp (fun x => F x k) 2 (domainMeasure U))
    {L : ℝ} (he : ∀ᵐ x ∂domainMeasure U, |b.e i x| ≤ L) (d : ℝ) :
    (∫ x, b.e i x * R x - ∑ k, (b.w i).val.snd k x * F x k ∂domainMeasure U) =
      (∫ x, b.e i x * R x ∂domainMeasure U) -
        b.μ i*d*(∫ x, b.e i x * v x ∂domainMeasure U) -
        ∫ x, ∑ k, (F x k - d*a x k) * (b.w i).val.snd k x ∂domainMeasure U := by
  have ip := ir.bdd_mul (Lp.memLp (b.e i)).aestronglyMeasurable (c := L)
    (he.mono fun x h => by rwa [Real.norm_eq_abs])
  let g := fun x k => (b.w i).val.snd k x
  have ia : Integrable (fun x => ∑ k, g x k * a x k) (domainMeasure U) :=
    integrable_finsetSum _ fun k _ => ((b.gradient i).2.1 k).integrable_mul (hv.2.1 k)
  have ig : Integrable (fun x => ∑ k, g x k * F x k) (domainMeasure U) :=
    integrable_finsetSum _ fun k _ => ((b.gradient i).2.1 k).integrable_mul (mf k)
  have eq : (fun x => ∑ k, (F x k-d*a x k)*g x k) =
      fun x => (∑ k, g x k*F x k) - d*(∑ k, g x k*a x k) := by
    funext x
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  change (∫ x, b.e i x * R x - ∑ k, g x k * F x k ∂domainMeasure U) =
    _ - ∫ x, ∑ k, (F x k-d*a x k)*g x k ∂domainMeasure U
  rw [integral_sub ip ig,eq,integral_sub ig (ia.const_mul d),integral_const_mul]
  unfold g
  rw [b.eigen i hv]
  ring

variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ}
    {φ : (S → ℝ) → ℝ} {lo hi : ℝ}

/-- The modal coordinate has an absolutely continuous representative with
the prescribed trace, even when the uncut reaction need not be integrable. -/
theorem mode_law (h : AverageData (domainMeasure U) N A 0 u₀ u p lo hi)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (m₀ : Measurable u₀)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    let V := fun t => ∫ x, b.e i x * rate N φ (u t x) (p t x) (A t x) -
      ∑ k, (b.w i).val.snd k x * fderiv ℝ φ (u t x)
        (diffusion (A t x) (Entry.gradient (u t x) (p t x)) k) ∂domainMeasure U
    let B := ∫ x, b.e i x * φ (u₀ x) ∂domainMeasure U
    (∀ T > (0:ℝ), IntervalIntegrable V volume 0 T) ∧
    (∀ T > (0:ℝ), AbsolutelyContinuousOnInterval (primitive B V) 0 T) ∧
    ∀ᵐ t : ℝ, 0 < t → (∫ x, b.e i x * φ (u t x) ∂domainMeasure U) = primitive B V t := by
  intro V B
  obtain ⟨_,_,he⟩ := b.bounded op bd ne lip i
  have law := h.sobolev_pair op bd ne m₀ sm kg measurable_const
    (fun _ _ => ⟨0,Eventually.of_forall fun _ => by simp⟩) (b.gradient i) he
  simp only [flux,Pi.zero_apply,zero_mul,sub_zero] at law
  exact ⟨law.1,fun T ht => primitiveAC B (law.1 T ht),law.2⟩

end SpatialRDAttractor.Entry.NeumannBasis

