module

public import SpatialRelaxation.TensorDivergence
public import SpatialRelaxation.TensorCorrectionChain

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] {lo hi Z M T L : ℝ}
    {φ : (S → ℝ) → ℝ} {v : ℝ × (Fin n → ℝ) → S → ℝ}
    {g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ}
    {η : ℝ × (Fin n → ℝ) → ℝ} {a : ℝ × (Fin n → ℝ) → Fin n → ℝ}

set_option maxHeartbeats 800000 in
theorem tensor_correction_integral (D : TensorCoefficients U S lo hi Z) (A : ℝ)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ))
    (mv : Measurable v) (nv : ∀ z i, 0 ≤ v z i)
    (grad : ∀ i, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), SobolevGradient (domainMeasure U)
      (fun x => √(v (t,x) i)) (fun x k => g i (t,x) k))
    (mem : ∀ i k, MemLp (fun z => g i z k) 2 (cylMeasure U T))
    (me : Measurable η) (ma : Measurable a)
    (be : ∀ z, 0 ≤ z.1 → |η z| ≤ M) (ba : ∀ z, 0 ≤ z.1 → ∀ k, |a z k| ≤ L)
    (ha : ∀ t ≥ 0, SobolevGradient (domainMeasure U) (fun x => η (t,x)) (fun x k => a (t,x) k)) :
    let p := fun z => gradient (v z) (fun l i => g i z l)
    let Q := fun z => ∑ k, D.b z k * (η z * fderiv ℝ (fderiv ℝ φ) (v z) (p z k)
      (fun i => v z i-A) + (fderiv ℝ φ (v z) (fun i => v z i-A) - φ (v z)) * a z k)
    Integrable Q (cylMeasure U T) ∧ (∫ z, Q z ∂cylMeasure U T) = 0 := by
  intro p Q
  obtain ⟨F,c,sf,kf,hf⟩ := tensor_correction_chain sm kg A
  obtain ⟨B,hB⟩ := kf.exists_bound_of_continuous sf.continuous
  let H := fun z k => η z * fderiv ℝ F (v z) (p z k) + F (v z) * a z k
  have pos : ∀ᵐ z ∂cylMeasure U T, 0 ≤ z.1 := by
    unfold cylMeasure
    exact Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ico).mono fun _ hx => hx.1)
  have ia (k) : Integrable (fun z => a z k) (cylMeasure U T) :=
    (integrable_const L).mono' ((measurable_pi_apply k).comp ma).aestronglyMeasurable
      (pos.mono fun z hz => ba z hz k)
  have it (k) : Integrable (fun z => H z k) (cylMeasure U T) := by
    have im := (euler_cap_gradient_mem sf kf mv mem k).integrable one_le_two
    exact (im.bdd_mul (c := M) me.aestronglyMeasurable (pos.mono fun z hz => be z hz)).add
      ((ia k).bdd_mul (c := B) (sf.continuous.measurable.comp mv).aestronglyMeasurable
        (ae_of_all _ fun z => hB _))
  have ht := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ico (a := 0) (b := T))
  obtain ⟨ib,hb⟩ := tensor_divergence D (u := η) ia (ht.mono fun t h => ha t h.1)
  obtain ⟨ij,hj⟩ := tensor_divergence D (u := fun z => η z * F (v z)) (a := H) it (by
    filter_upwards [ht,cap_spatial sf kf nv grad T] with t h r
    exact (ha t h.1).product r (K := M) (L := B) (ae_of_all _ fun x => be _ h.1)
      (ae_of_all _ fun x => by rw [← Real.norm_eq_abs]; exact hB _))
  have eq : Q = fun z => (∑ k, D.b z k * H z k) + c * (∑ k, D.b z k * a z k) := by
    funext z
    unfold Q
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold H
    rw [← (hf _ (nv z)).1,(hf _ (nv z)).2]
    ring
  rw [eq,integral_add ij (ib.const_mul c),integral_const_mul,hj,hb,mul_zero,add_zero]
  exact ⟨ij.add (ib.const_mul c),rfl⟩

end SpatialRDAttractor.Entry
