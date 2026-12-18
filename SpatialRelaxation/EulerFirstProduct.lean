module

public import SpatialRelaxation.EulerFirstRoot
public import SpatialRelaxation.EulerWeakProduct
public import SpatialRelaxation.EulerGridSlope

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

set_option maxHeartbeats 700000 in
/-- Pair one weakly convergent root gradient with its coefficient.
The coefficient sees the post-step concentrations and the spatial test
sampled at the left endpoint of the same time cell. -/
theorem euler_first_product {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] {N : Network S E}
    {q d : S → ℝ} {h : ℕ → ℝ} {T H : ℝ}
    (hq : N.Balanced q) (hd : ∀ i, 0 < d i)
    (p : ∀ j, EulerPath U N q d (h j) H) (ht : Tendsto h atTop (𝓝 0)) (hh : ∀ j, h j ≤ 1)
    {v : ℝ × (Fin n → ℝ) → S → ℝ} (mv : Measurable v)
    (cv : ∀ᵐ z ∂cylMeasure U T, Tendsto (fun j => (p j).profile z) atTop (𝓝 (v z)))
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (k : Fin n) (i : S) (a : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (ca : Continuous (Function.uncurry a)) {M : ℝ} (b : ∀ t ≥ (0:ℝ), ∀ x k, |a t x k| ≤ M)
    (y : Lp ℝ 2 (cylMeasure U T))
    (weak : ∀ x : Lp ℝ 2 (cylMeasure U T),
      Tendsto (fun j => ∫ z, (p j).rootField i z k * x z ∂cylMeasure U T)
        atTop (𝓝 (∫ z, y z * x z ∂cylMeasure U T))) :
    let F := fun j (z : ℝ × (Fin n → ℝ)) => (p j).rootField i z k *
      (d i * 2 * √((p j).profile z i + h j) * a ((⌊z.1/h j⌋₊ : ℝ)*h j) z.2 k *
        fderiv ℝ φ ((p j).profile z) (Pi.single i 1))
    let G := fun z => y z * (d i * 2 * √(v z i) * a z.1 z.2 k * fderiv ℝ φ (v z) (Pi.single i 1))
    (∀ j, Integrable (F j) (cylMeasure U T)) ∧ Integrable G (cylMeasure U T) ∧
      Tendsto (fun j => ∫ z, F j z ∂cylMeasure U T) atTop (𝓝 (∫ z, G z ∂cylMeasure U T)) := by
  intro F G
  let L := fun r : (S → ℝ) × ℝ × ℝ => d i * 2 * √(r.1 i+r.2.1) * r.2.2 *
    fderiv ℝ φ r.1 (Pi.single i 1)
  have cd := (sm.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := (Pi.single i 1 : S → ℝ)))
  have cl : Continuous L := by unfold L; fun_prop
  let t := fun j (z : ℝ × (Fin n → ℝ)) => (⌊z.1/h j⌋₊ : ℝ)*h j
  let A := fun z : ℝ × (Fin n → ℝ) => a z.1 z.2 k
  have cA : Continuous A := (continuous_apply k).comp ca
  let B := fun j z => L ((p j).profile z,h j,A (t j z,z.2))
  let C := fun z => L (v z,0,A z)
  have mb (j) : Measurable (B j) := by
    have mt : Measurable (t j) :=
      (show Measurable (fun k : ℕ => (k : ℝ)*h j) from measurable_of_countable _).comp
        (Nat.floor_mono.measurable.comp (measurable_fst.div_const (h j)))
    exact cl.measurable.comp ((p j).slice_measurable.prodMk
      (measurable_const.prodMk (cA.measurable.comp (mt.prodMk measurable_snd))))
  have mc : Measurable C := cl.measurable.comp (mv.prodMk (measurable_const.prodMk cA.measurable))
  have az : ∀ᵐ z ∂cylMeasure U T, z.1 ∈ Ico (0:ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)
  obtain ⟨R,_,bound⟩ := euler_first_bound d sm kg i M
  have bb (j) : ∀ᵐ z ∂cylMeasure U T, |B j z| ≤ R := by
    exact Eventually.of_forall fun z => bound _ _ _ (p j).tp.le (hh j)
      (b (t j z) (mul_nonneg (Nat.cast_nonneg _) (p j).tp.le) z.2 k)
  have bc : ∀ᵐ z ∂cylMeasure U T, |C z| ≤ R := by
    filter_upwards [az] with z hz
    exact bound _ _ _ le_rfl zero_le_one (b _ hz.1 z.2 k)
  have lim : ∀ᵐ z ∂cylMeasure U T, Tendsto (fun j => B j z) atTop (𝓝 (C z)) := by
    filter_upwards [az,cv] with z hz hz'
    have tl := euler_grid_left (fun j => (p j).tp) ht hz.1
    have al : Tendsto (fun j => A (t j z,z.2)) atTop (𝓝 (A z)) :=
      (cA.tendsto z).comp (tl.prodMk_nhds tendsto_const_nhds)
    exact (cl.tendsto (v z,0,A z)).comp (hz'.prodMk_nhds (ht.prodMk_nhds al))
  have c0 (z) : C z = d i * 2 * √(v z i) * a z.1 z.2 k * fderiv ℝ φ (v z) (Pi.single i 1) := by
    simp only [C,L,A,add_zero]
  have g : G = fun z => y z * C z := by funext z; rw [c0]
  rw [g]
  have r (j) := (p j).rootField_mem hq hd i T k
  have lb (j) : MemLp (B j) 2 (cylMeasure U T) :=
    MemLp.of_bound (mb j).aestronglyMeasurable R (bb j)
  have lc : MemLp C 2 (cylMeasure U T) := MemLp.of_bound mc.aestronglyMeasurable R bc
  refine ⟨?_,?_,?_⟩
  · intro j
    exact (r j).1.integrable_mul (lb j)
  · exact (Lp.memLp y).integrable_mul lc
  exact euler_weak_product (u := fun j z => (p j).rootField i z k) (v := y)
    (b := B) (c := C) (fun j => (r j).1) (Lp.memLp y) (fun j => (r j).2) weak mb mc bb bc lim

end SpatialRDAttractor.Entry
