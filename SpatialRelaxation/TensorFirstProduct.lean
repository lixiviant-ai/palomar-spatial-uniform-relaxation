module

public import SpatialRelaxation.TensorGradient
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
theorem tensor_first_product {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi Z : ℝ} {h : ℕ → ℝ} {T H : ℝ}
    (hq : N.Balanced q) (lp : 0 < lo)
    (p : ∀ j, TensorPath U N q lo hi Z (h j) H) (ht : Tendsto h atTop (𝓝 0)) (hh : ∀ j, h j ≤ 1)
    {v : ℝ × (Fin n → ℝ) → S → ℝ} (mv : Measurable v)
    (cv : ∀ᵐ z ∂cylMeasure U T, Tendsto (fun j => (p j).profile z) atTop (𝓝 (v z)))
    (A : ℝ × (Fin n → ℝ) → S → Fin n → Fin n → ℝ) (ma : Measurable A)
    (ell : ∀ᵐ z ∂cylMeasure U T, Elliptic lo hi (A z))
    (caA : ∀ᵐ z ∂cylMeasure U T,
      Tendsto (fun j => ((p j).C ⌊z.1/h j⌋₊).A z.2) atTop (𝓝 (A z)))
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (k l : Fin n) (i : S) (a : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (ca : Continuous (Function.uncurry a)) {M : ℝ} (b : ∀ t ≥ (0:ℝ), ∀ x k, |a t x k| ≤ M)
    (y : Lp ℝ 2 (cylMeasure U T))
    (weak : ∀ x : Lp ℝ 2 (cylMeasure U T),
      Tendsto (fun j => ∫ z, (p j).rootField i z l * x z ∂cylMeasure U T)
        atTop (𝓝 (∫ z, y z * x z ∂cylMeasure U T))) :
    let F := fun j (z : ℝ × (Fin n → ℝ)) => (p j).rootField i z l *
      (((p j).C ⌊z.1/h j⌋₊).A z.2 i k l * 2 * √((p j).profile z i + h j) * a ((⌊z.1/h j⌋₊ : ℝ)*h j) z.2 k *
        fderiv ℝ φ ((p j).profile z) (Pi.single i 1))
    let G := fun z => y z * (A z i k l * 2 * √(v z i) * a z.1 z.2 k * fderiv ℝ φ (v z) (Pi.single i 1))
    (∀ j, Integrable (F j) (cylMeasure U T)) ∧ Integrable G (cylMeasure U T) ∧
      Tendsto (fun j => ∫ z, F j z ∂cylMeasure U T) atTop (𝓝 (∫ z, G z ∂cylMeasure U T)) := by
  intro F G
  let L := fun r : (S → ℝ) × ℝ × ℝ => 1 * 2 * √(r.1 i+r.2.1) * r.2.2 *
    fderiv ℝ φ r.1 (Pi.single i 1)
  have cd := (sm.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := (Pi.single i 1 : S → ℝ)))
  have cl : Continuous L := by unfold L; fun_prop
  let t := fun j (z : ℝ × (Fin n → ℝ)) => (⌊z.1/h j⌋₊ : ℝ)*h j
  let a₀ := fun z : ℝ × (Fin n → ℝ) => a z.1 z.2 k
  have cA : Continuous a₀ := (continuous_apply k).comp ca
  let B := fun j z => L ((p j).profile z,h j,a₀ (t j z,z.2))
  let C := fun z => L (v z,0,a₀ z)
  have mb (j) : Measurable (B j) := by
    have mt : Measurable (t j) :=
      (show Measurable (fun k : ℕ => (k : ℝ)*h j) from measurable_of_countable _).comp
        (Nat.floor_mono.measurable.comp (measurable_fst.div_const (h j)))
    exact cl.measurable.comp ((p j).slice_measurable.prodMk
      (measurable_const.prodMk (cA.measurable.comp (mt.prodMk measurable_snd))))
  have mc : Measurable C := cl.measurable.comp (mv.prodMk (measurable_const.prodMk cA.measurable))
  have az : ∀ᵐ z ∂cylMeasure U T, z.1 ∈ Ico (0:ℝ) T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)
  obtain ⟨R,_,bound⟩ := euler_first_bound (fun _ => 1) sm kg i M
  have bb (j) : ∀ᵐ z ∂cylMeasure U T, |B j z| ≤ R := by
    exact Eventually.of_forall fun z => bound _ _ _ (p j).tp.le (hh j)
      (b (t j z) (mul_nonneg (Nat.cast_nonneg _) (p j).tp.le) z.2 k)
  have bc : ∀ᵐ z ∂cylMeasure U T, |C z| ≤ R := by
    filter_upwards [az] with z hz
    exact bound _ _ _ le_rfl zero_le_one (b _ hz.1 z.2 k)
  have lim : ∀ᵐ z ∂cylMeasure U T, Tendsto (fun j => B j z) atTop (𝓝 (C z)) := by
    filter_upwards [az,cv] with z hz hz'
    have tl := euler_grid_left (fun j => (p j).tp) ht hz.1
    have al : Tendsto (fun j => a₀ (t j z,z.2)) atTop (𝓝 (a₀ z)) :=
      (cA.tendsto z).comp (tl.prodMk_nhds tendsto_const_nhds)
    exact (cl.tendsto (v z,0,a₀ z)).comp (hz'.prodMk_nhds (ht.prodMk_nhds al))
  let D := fun j (z : ℝ × (Fin n → ℝ)) => ((p j).C ⌊z.1/h j⌋₊).A z.2 i k l
  let E₀ := fun z => A z i k l
  have eval : Continuous (fun V : S → Fin n → Fin n → ℝ => V i k l) :=
    (continuous_apply l).comp ((continuous_apply k).comp (continuous_apply i))
  have md (j) : Measurable (D j) := by
    have m : Measurable (fun z : (Fin n → ℝ) × ℕ => ((p j).C z.2).A z.1) :=
      measurable_from_prod_countable_left fun r => ((p j).C r).ma
    exact eval.measurable.comp (m.comp (measurable_snd.prodMk
      (Nat.floor_mono.measurable.comp (measurable_fst.div_const (h j)))))
  have me : Measurable E₀ := eval.measurable.comp ma
  have b₁ (j) : ∀ᵐ z ∂cylMeasure U T, |D j z * B j z| ≤ hi*R := by
    have all : ∀ᵐ z ∂cylMeasure U T, ∀ r, Elliptic lo hi (((p j).C r).A z.2) :=
      Measure.quasiMeasurePreserving_snd.ae (ae_all_iff.mpr fun r => ((p j).C r).ha)
    filter_upwards [all,bb j] with z he hb
    have e := he ⌊z.1/h j⌋₊
    rw [abs_mul]
    exact mul_le_mul (e.coeff_le i k l) hb (abs_nonneg _) (lp.le.trans e.ordered)
  have b₀ : ∀ᵐ z ∂cylMeasure U T, |E₀ z * C z| ≤ hi*R := by
    filter_upwards [ell,bc] with z e hb
    rw [abs_mul]
    exact mul_le_mul (e.coeff_le i k l) hb (abs_nonneg _) (lp.le.trans e.ordered)
  have cv' : ∀ᵐ z ∂cylMeasure U T, Tendsto (fun j => D j z * B j z) atTop (𝓝 (E₀ z * C z)) := by
    filter_upwards [caA,lim] with z he hb
    exact ((eval.tendsto _).comp he).mul hb
  have f : F = fun j z => (p j).rootField i z l * (D j z * B j z) := by
    funext j z
    simp only [F,D,B,L,a₀,t,one_mul,mul_assoc]
  have g : G = fun z => y z * (E₀ z * C z) := by
    funext z
    simp only [G,E₀,C,L,a₀,add_zero,one_mul,mul_assoc]
  rw [f,g]
  have r (j) := (p j).rootField_mem hq lp i T l
  have m₁ (j) : Measurable (fun z => D j z * B j z) := (md j).mul (mb j)
  have m₀ : Measurable (fun z => E₀ z * C z) := me.mul mc
  refine ⟨?_,?_,?_⟩
  · exact fun j => (r j).1.integrable_mul
      (show MemLp (fun z => D j z * B j z) 2 (cylMeasure U T) from
        MemLp.of_bound (m₁ j).aestronglyMeasurable _ (b₁ j))
  · exact (Lp.memLp y).integrable_mul (show MemLp (fun z => E₀ z * C z) 2 (cylMeasure U T) from
      MemLp.of_bound m₀.aestronglyMeasurable _ b₀)
  exact euler_weak_product (u := fun j z => (p j).rootField i z l) (v := y)
    (fun j => (r j).1) (Lp.memLp y) (fun j => (r j).2) weak m₁ m₀ b₁ b₀ cv'

end SpatialRDAttractor.Entry
