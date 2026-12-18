module

public import SpatialRelaxation.NeumannLimit
public import SpatialRelaxation.NeumannCylinder

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {n : ℕ} {T : ℝ} {r : ℝ × X → ℝ} {g : ℝ × X → Fin n → ℝ}
    {f : ℕ → X → ℝ} {v : X → ℝ} {a : X → Fin n → ℝ} {d : ℕ → X → Fin n → ℝ}
    {L K : ℝ}

theorem cylinder_passage (ht : 0 < T)
    (mf : ∀ j, Measurable (f j)) (bf : ∀ j x, |f j x| ≤ L)
    (l : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (v x)))
    (mv : AEStronglyMeasurable v μ) (bv : ∀ᵐ x ∂μ, |v x| ≤ K)
    (ma : ∀ k, MemLp (fun x => a x k) 2 μ)
    (md : ∀ j k, MemLp (fun x => d j x k) 2 μ)
    (ld : ∀ k, Tendsto (fun j => ∫ x, (d j x k - a x k)^2 ∂μ) atTop (𝓝 0))
    (ir : Integrable r ((volume.restrict (Ioc 0 T)).prod μ))
    (mg : ∀ k, MemLp (fun y => g y k) 2 ((volume.restrict (Ioc 0 T)).prod μ)) :
    Tendsto (fun j => ∫ t in (0:ℝ)..T,
      ∫ x, f j x * r (t,x) - ∑ k, d j x k * g (t,x) k ∂μ) atTop
      (𝓝 (∫ t in (0:ℝ)..T, ∫ x, v x * r (t,x) - ∑ k, a x k * g (t,x) k ∂μ)) := by
  let ν := (volume.restrict (Ioc (0:ℝ) T)).prod μ
  let diff := fun j x k => d j x k - a x k
  have mi (j k) : MemLp (fun x => diff j x k) 2 μ := (md j k).sub (ma k)
  have lim : Tendsto (fun j => ∫ x, ∑ k, (diff j x k)^2 ∂μ) atTop (𝓝 0) := by
    simp only [integral_finsetSum _ (fun k _ => (mi _ k).integrable_sq)]
    simpa only [Finset.sum_const_zero,diff] using tendsto_finsetSum Finset.univ (fun k _ => ld k)
  have flux := cylinder_pairing_signed ht mi mg lim
  have ig := cylinder_integrable ma mg
  have fg : Tendsto (fun j => ∫ y, ∑ k, d j y.2 k * g y k ∂ν) atTop
      (𝓝 (∫ y, ∑ k, a y.2 k * g y k ∂ν)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have eq (j) : (∫ y, ∑ k, d j y.2 k * g y k ∂ν) - (∫ y, ∑ k, a y.2 k * g y k ∂ν) =
        ∫ y, ∑ k, diff j y.2 k * g y k ∂ν := by
      rw [← integral_sub (cylinder_integrable (md j) mg) ig]
      simp only [ν,diff,sub_mul,Finset.sum_sub_distrib]
    simp only [eq]
    simpa only [norm_zero] using flux.norm
  have sep (w : X → ℝ) (c : X → Fin n → ℝ)
      (iw : Integrable (fun y => w y.2 * r y) ν)
      (ic : Integrable (fun y => ∑ k, c y.2 k * g y k) ν) :
      (∫ t in (0:ℝ)..T, ∫ x, w x * r (t,x) - ∑ k, c x k * g (t,x) k ∂μ) =
      (∫ y, w y.2 * r y ∂ν) - (∫ y, ∑ k, c y.2 k * g y k ∂ν) := by
    rw [intervalIntegral.integral_of_le ht.le,← integral_sub iw ic]
    exact (integral_prod _ (iw.sub ic)).symm
  rw [sep v a (cylinder_rate_integrable mv bv ir) ig]
  refine ((cylinder_rate_limit mf bf l ir).sub fg).congr' (Eventually.of_forall fun j => ?_)
  exact (sep (f j) (d j) (cylinder_rate_integrable (mf j).aestronglyMeasurable
    (ae_of_all _ (bf j)) ir) (cylinder_integrable (md j) mg)).symm

end SpatialRDAttractor.Entry

