module

public import SpatialRelaxation.SlowPair
public import SpatialRelaxation.NeumannCompare

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {a t γ C : ℝ}

theorem band_cancel (b : NeumannBasis U) (s : Finset b.ι) (y : b.ι → ModePath S)
    (H : ℝ → ℝ) (ap : 0 ≤ a) (at' : a ≤ t) (tp : 0 < t)
    (ih : IntegrableOn H (Ioc a t)) (ip : IntegrableOn (fun u => H u^rootOrder n) (Ioc a t))
    (gp : 0 < γ) {R : Set ℝ} (ar : a ∈ R)
    (full : ∀ᵐ u ∂volume.restrict (Ioc a t), u ∈ R)
    (step : ∀ u ∈ R, u ∈ Icc a t →
      H t + (∫ v in Ioc u t, 2*(γ/2)*H v - modalPair N q d b s (γ/2) y v -
        C*H v^rootOrder n) ≤ H u) :
    exp (γ*t)*(H t-bandSq s y t/2) ≤ exp (γ*a)*(H a-bandSq s y a/2) +
      ∫ v in Ioc a t, exp (γ*v)*(C*H v^rootOrder n + |bandForce N q d b s y v|) := by
  let X := fun u => H u-bandSq s y u/2
  let P := fun u => (2*(γ/2)*H u - modalPair N q d b s (γ/2) y u - C*H u^rootOrder n)
  let Q := fun u => modalPair N q d b s 0 y u + bandForce N q d b s y u
  have im (r : ℝ) : IntegrableOn (modalPair N q d b s r y) (Ioc a t) :=
    (modalPair_continuous N q d b s r y tp).integrableOn_Icc.mono_set
      (fun _ hv => ⟨ap.trans hv.1.le,hv.2⟩)
  have ib := (band_balance N q d b s y ap at' tp).1
  have iP : IntegrableOn P (Ioc a t) :=
    (((ih.const_mul (2*(γ/2))).sub (im (γ/2))).sub (ip.const_mul C))
  have iQ : IntegrableOn Q (Ioc a t) := (im 0).add ib
  have estimate (u) (ur : u ∈ R) (hu : u ∈ Icc a t) :
      X t + (∫ v in Ioc u t, P v + Q v) ≤ X u := by
    have sub : Ioc u t ⊆ Ioc a t := Ioc_subset_Ioc hu.1 le_rfl
    rw [integral_add (iP.mono_set sub) (iQ.mono_set sub)]
    have balance : bandSq s y t/2 - bandSq s y u/2 = ∫ v in Ioc u t, Q v :=
      (band_balance N q d b s y (ap.trans hu.1) hu.2 tp).2
    rw [← balance]
    unfold X P
    linarith only [step u ur hu]
  refine backward_compare at' (iP.add iQ) ((ip.const_mul C).add ib.abs)
    (estimate a ar (left_mem_Icc.mpr at')) ?_
  filter_upwards [full,ae_restrict_mem measurableSet_Ioc] with u ur hu
  have e := mul_le_mul_of_nonneg_left (estimate u ur (Ioc_subset_Icc_self hu)) gp.le
  change γ*(X t + ∫ v in Ioc u t, P v + Q v) ≤ P u + Q u + (C*H u^rootOrder n + |bandForce N q d b s y u|)
  refine e.trans ?_
  unfold X P Q modalPair bandSq
  linarith only [neg_le_abs (bandForce N q d b s y u)]

end SpatialRDAttractor.Entry

