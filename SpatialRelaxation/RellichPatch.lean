module

public import SpatialRelaxation.RellichAverage

@[expose] public section

open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U s V : Set (Fin n → ℝ)}

theorem rellich_patch_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (bd : Bornology.IsBounded U) (so : IsOpen s) (su : s ⊆ U)
    (vo : IsOpen V) (vn : V.Nonempty) (vs : V ⊆ s)
    (star : ∀ x ∈ s, ∀ y ∈ V, segment ℝ x y ⊆ s)
    (f : ι → (Fin n → ℝ) → ℝ) (cf : ∀ j, ContDiff ℝ 1 (f j))
    {B : ℝ} (b : ∀ j, (∫ x in U, f j x ^ 2) ≤ B)
    (grad : ∀ j, (∫ x in U, ∑ i, coordGradient (f j) x i ^ 2) ≤ B)
    (weak : ∀ W : Set (Fin n → ℝ), MeasurableSet W → W ⊆ U →
      Tendsto (fun j => ∫ x in W, f j x) l (𝓝 0)) :
    Tendsto (fun j => ∫ x in s, f j x ^ 2) l (𝓝 0) := by
  obtain ⟨C,cp,shift⟩ := rellich_shift bd so su vo vn vs star
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have small : Tendsto (fun t : ℝ => C*t^2*B) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun t : ℝ => C*t^2*B) := by fun_prop
    simpa using (c.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have up : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1/2 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  obtain ⟨t,ht,tu,ts⟩ := (pos.and (up.and
    (small.eventually (Iio_mem_nhds (by positivity : 0 < ε/4))))).exists
  obtain ⟨m,lim⟩ := starAverage_zero bd so su vo vn vs star ht tu f
    (fun j => (cf j).continuous) b weak
  filter_upwards [lim.eventually (Iio_mem_nhds (by positivity : 0 < ε/4))] with j hj
  let a := starAverage V t (f j)
  have mf : MemLp (f j) 2 (volume.restrict s) :=
    (memLp_two_iff_integrable_sq (cf j).continuous.aestronglyMeasurable).mpr
      (boundedIntegrable (bd.subset su) ((cf j).continuous.pow 2))
  have i : IntegrableOn (fun x => (f j x - a x)^2) s volume := (mf.sub (m j)).integrable_sq
  have k : IntegrableOn (fun x => a x^2) s volume := (m j).integrable_sq
  have est : (∫ x in s, f j x ^ 2) ≤ ∫ x in s, 2*(f j x-a x)^2 + 2*a x^2 := by
    refine integral_mono mf.integrable_sq ((i.const_mul 2).add (k.const_mul 2)) ?_
    intro x
    change f j x ^ 2 ≤ 2*(f j x-a x)^2 + 2*a x^2
    nlinarith [sq_nonneg (f j x-2*a x)]
  rw [integral_add (i.const_mul 2) (k.const_mul 2),integral_const_mul,integral_const_mul] at est
  have sh : (∫ x in s, (f j x-a x)^2) < ε/4 :=
    ((shift t ht tu _ (cf j)).trans (mul_le_mul_of_nonneg_left (grad j) (by positivity))).trans_lt ts
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  change (∫ x in s, a x^2) < ε/4 at hj
  linarith

end SpatialRDAttractor.Entry

