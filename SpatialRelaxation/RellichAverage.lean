module

public import SpatialRelaxation.RellichWeak
public import SpatialRelaxation.RellichShift

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Pointwise

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U s V : Set (Fin n → ℝ)} {t : ℝ}

noncomputable def starAverage (V : Set (Fin n → ℝ)) (t : ℝ)
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :=
  (∫ y in V, f ((1-t) • x + t • y)) / volume.real V

private theorem starAverage_eq (ht : 0 < t) (V : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    starAverage V t f x = (t^n)⁻¹ * (∫ z in (fun y => (1-t) • x + y) '' (t • V), f z)
      / volume.real V := by
  let w := (1-t) • x
  have tr : (∫ y in t • V, f (w+y)) = ∫ z in (fun y => w+y) '' (t • V), f z :=
    ((measurePreserving_add_left volume w).setIntegral_image_emb
      (Homeomorph.addLeft w).measurableEmbedding f (t • V)).symm
  unfold starAverage
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun y => f (w+y)) V ht,
    smul_eq_mul,Module.finrank_pi,Fintype.card_fin,tr]

private theorem region_abs (bd : Bornology.IsBounded U) {f : (Fin n → ℝ) → ℝ}
    (cf : Continuous f) {B : ℝ} (b : (∫ x in U, f x ^ 2) ≤ B) (sub : s ⊆ U) :
    |∫ x in s, f x| ≤ B + volume.real U := by
  have i := boundedIntegrable bd (cf.pow 2)
  have j : IntegrableOn (fun _ => (1:ℝ)) U volume := boundedIntegrable bd continuous_const
  refine abs_integral_le_integral_abs.trans ?_
  refine (setIntegral_mono_set (boundedIntegrable bd cf.abs) (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ h => sub h)).trans ?_
  refine (integral_mono (boundedIntegrable bd cf.abs) (i.add j) ?_).trans ?_
  · intro x
    change |f x| ≤ f x ^ 2 + 1
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (f x+1)],by nlinarith [sq_nonneg (f x-1)]⟩
  rw [integral_add' i j,setIntegral_const,smul_eq_mul,mul_one]
  exact add_le_add b le_rfl

/-- At a fixed contraction parameter, every center probes a fixed
measurable subregion, hence weak convergence suffices. -/
theorem starAverage_zero {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (bd : Bornology.IsBounded U) (so : IsOpen s) (su : s ⊆ U)
    (vo : IsOpen V) (vn : V.Nonempty) (vs : V ⊆ s)
    (star : ∀ x ∈ s, ∀ y ∈ V, segment ℝ x y ⊆ s)
    (ht : 0 < t) (tu : t ≤ 1/2)
    (f : ι → (Fin n → ℝ) → ℝ) (cf : ∀ j, Continuous (f j))
    {B : ℝ} (b : ∀ j, (∫ x in U, f j x ^ 2) ≤ B)
    (weak : ∀ W : Set (Fin n → ℝ), MeasurableSet W → W ⊆ U →
      Tendsto (fun j => ∫ x in W, f j x) l (𝓝 0)) :
    (∀ j, MemLp (starAverage V t (f j)) 2 (volume.restrict s)) ∧
    Tendsto (fun j => ∫ x in s, starAverage V t (f j) x ^ 2) l (𝓝 0) := by
  let W := fun x : Fin n → ℝ => (fun y => (1-t) • x + y) '' (t • V)
  have ws (x) (hx : x ∈ s) : W x ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hz
    exact su (star x hx y hy ⟨1-t,t,by linarith,ht.le,by ring,rfl⟩)
  have wm (x) : MeasurableSet (W x) :=
    (isOpenMap_add_left _ _ (isOpenMap_smul₀ ht.ne' _ vo)).measurableSet
  have vp := volumePos (bd.subset (vs.trans su)) vo vn
  let R := (t^n)⁻¹ * (B + volume.real U) / volume.real V
  have bound (j) : ∀ᵐ x ∂volume.restrict s, ‖starAverage V t (f j) x‖ ≤ R := by
    filter_upwards [ae_restrict_mem so.measurableSet] with x hx
    rw [Real.norm_eq_abs,starAverage_eq ht,abs_div,abs_of_pos vp,abs_mul,
      abs_of_pos (by positivity : 0 < (t^n)⁻¹)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (region_abs bd (cf j) (b j) (ws x hx)) (by positivity)) vp.le
  have m (j) : StronglyMeasurable (starAverage V t (f j)) := by
    have c : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) =>
        f j ((1-t) • p.1 + t • p.2)) := by fun_prop
    exact (c.stronglyMeasurable.integral_prod_right' (ν := volume.restrict V)).div stronglyMeasurable_const
  let _ : IsFiniteMeasure (volume.restrict s) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (bd.subset su).measure_lt_top⟩
  refine ⟨fun j => MemLp.of_bound (m j).aestronglyMeasurable R (bound j),?_⟩
  have step (x) (hx : x ∈ s) : Tendsto (fun j => starAverage V t (f j) x) l (𝓝 0) := by
    have a := ((weak _ (wm x) (ws x hx)).const_mul ((t^n)⁻¹)).div_const (volume.real V)
    simpa only [starAverage_eq ht,mul_zero,zero_div,W] using a
  have lim : Tendsto (fun j => ∫ x in s, starAverage V t (f j) x ^ 2) l
      (𝓝 (∫ _x in s, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => R^2)
      (Eventually.of_forall fun j => ((m j).pow 2).aestronglyMeasurable) ?_
      (integrable_const _) ?_
    · refine Eventually.of_forall fun j => ?_
      filter_upwards [bound j] with x hx
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hx 2
    filter_upwards [ae_restrict_mem so.measurableSet] with x hx
    simpa using (step x hx).pow 2
  simpa using lim

end SpatialRDAttractor.Entry

