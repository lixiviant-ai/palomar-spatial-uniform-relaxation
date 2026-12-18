module

public import SpatialRelaxation.TensorCellTransport
public import SpatialRelaxation.TensorCellElliptic
public import SpatialRelaxation.TensorSlab

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]
    {lo hi Z : ℝ}

/-- Space-time coefficients with the two test identities for a
divergence-free velocity with vanishing normal component. -/
structure TensorCoefficients (U : Set (Fin n → ℝ)) (S : Type*) (lo hi Z : ℝ) where
  A : ℝ × (Fin n → ℝ) → S → Fin n → Fin n → ℝ
  b : ℝ × (Fin n → ℝ) → Fin n → ℝ
  ma : Measurable A
  mb : Measurable b
  ell : ∀ T, ∀ᵐ z ∂cylMeasure U T, Elliptic lo hi (A z)
  hb : ∀ T, ∀ᵐ z ∂cylMeasure U T, ∀ k, |b z k| ≤ Z
  cancel : ∀ v : neumannForm U, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
    (∑ k, ∫ x, b (t,x) k * formInclusion U v x * v.val.snd k x ∂domainMeasure U) = 0
  div : ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), ∀ v : neumannForm U,
    (∑ k, ∫ x, b (t,x) k * v.val.snd k x ∂domainMeasure U) = 0

variable [IsProbabilityMeasure (domainMeasure U)]

theorem TensorCoefficients.slabs (D : TensorCoefficients U S lo hi Z) :
    ∃ C : ℝ → ℕ → TensorSlab U S lo hi Z, ∀ τ > 0, ∀ j,
      (C τ j).A = (fun x i k l => eulerCell (gridCell τ j) (fun z => D.A z i k l) x) ∧
      (C τ j).b = (fun x k => eulerCell (gridCell τ j) (fun z => D.b z k) x) := by
  have cell (τ : ℝ) (tp : 0 < τ) (j : ℕ) :
      ∃ C : TensorSlab U S lo hi Z,
        C.A = (fun x i k l => eulerCell (gridCell τ j) (fun z => D.A z i k l) x) ∧
        C.b = (fun x k => eulerCell (gridCell τ j) (fun z => D.b z k) x) := by
    let s := gridCell τ j
    let T := ((j:ℝ)+1)*τ
    let _ : IsFiniteMeasure (volume.restrict s) := by unfold s gridCell; infer_instance
    have sub : s ⊆ Ico 0 T := Ico_subset_Ico (by positivity) le_rfl
    have time : volume.restrict s ≤ volume.restrict (Ici (0:ℝ)) :=
      Measure.restrict_mono (sub.trans Ico_subset_Ici_self) le_rfl
    have cut : (volume.restrict s).prod (domainMeasure U) ≤ cylMeasure U T :=
      Measure.prod_mono (Measure.restrict_mono sub le_rfl) le_rfl
    have hb := ae_mono cut (D.hb T)
    have meas {f : ℝ × (Fin n → ℝ) → ℝ} (h : Measurable f) : Measurable (eulerCell s f) :=
      (h.stronglyMeasurable.integral_prod_left' (μ := volume.restrict s)).measurable.const_mul _
    refine ⟨⟨_,_,?_,tensor_cell_elliptic D.ma tp j (Measure.ae_ae_of_ae_prod
      (ae_mono cut (D.ell T))),?_,?_,?_,?_⟩,rfl,rfl⟩
    · exact Measurable.of_eval fun i => Measurable.of_eval fun k => Measurable.of_eval fun l =>
        meas ((measurable_pi_apply l).comp ((measurable_pi_apply k).comp
          ((measurable_pi_apply i).comp D.ma)))
    · exact Measurable.of_eval fun k => meas ((measurable_pi_apply k).comp D.mb)
    · have swap : ∀ᵐ z ∂(domainMeasure U).prod (volume.restrict s), ∀ k, |D.b z.swap k| ≤ Z :=
        Measure.measurePreserving_swap.quasiMeasurePreserving.ae hb
      have size : volume.real s = τ := by
        unfold s gridCell
        rw [Real.volume_real_Ico_of_le (by rw [add_mul,one_mul]; exact le_add_of_nonneg_right tp.le)]
        ring
      have sp : 0 < volume.real s := size.symm ▸ tp
      filter_upwards [Measure.ae_ae_of_ae_prod swap] with x hx k
      change |(volume.real s)⁻¹ * ∫ t in s, D.b (t,x) k| ≤ Z
      rw [abs_mul,abs_of_pos (inv_pos.mpr sp),inv_mul_le_iff₀ sp]
      refine abs_integral_le_integral_abs.trans ?_
      rw [← smul_eq_mul,← setIntegral_const]
      exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _)
        (hx.mono fun _ e => e k)
    · intro v
      simpa only [eulerCell,mul_assoc] using tensor_cell_transport D.mb tp j hb (fun k x => formInclusion U v x * v.val.snd k x)
        (fun k => (Lp.memLp _).integrable_mul (Lp.memLp _))
        (by
          filter_upwards [ae_mono time (D.cancel v)] with t ht
          simpa only [mul_assoc] using ht)
    · intro v
      exact tensor_cell_transport D.mb tp j hb (fun k x => v.val.snd k x)
        (fun k => (Lp.memLp _).integrable one_le_two) (ae_mono time (D.div.mono fun _ h => h v))
  choose C h using cell
  refine ⟨fun τ => if t : 0 < τ then C τ t else C 1 one_pos,?_⟩
  intro τ tp j
  simp only [dite_eq_left tp]
  exact h τ tp j

end SpatialRDAttractor.Entry
