module

public import SpatialRelaxation.NeumannFormInner
public import SpatialRelaxation.TensorBoundCore

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

theorem tensor_form_lower {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} {lo hi : ℝ}
    {A : (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    (ma : Measurable A) (ha : ∀ᵐ x ∂domainMeasure U, Elliptic lo hi (A x))
    (i : S) (v : neumannForm U) :
    lo * (∫ x, ∑ k, (v.val.snd k x)^2 ∂domainMeasure U) ≤
      ∑ k, ∑ l, ∫ x, A x i k l * v.val.snd l x * v.val.snd k x ∂domainMeasure U := by
  let G := fun k l x => A x i k l * v.val.snd l x * v.val.snd k x
  have ig (k l) : Integrable (G k l) (domainMeasure U) := by
    have c : Measurable (fun x => A x i k l) :=
      (measurable_pi_apply l).comp ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp ma))
    have b : ∀ᵐ x ∂domainMeasure U, ‖A x i k l‖ ≤ hi := ha.mono fun _ h => h.coeff_le i k l
    unfold G
    simp_rw [mul_assoc]
    exact ((Lp.memLp (v.val.snd l)).integrable_mul (Lp.memLp (v.val.snd k))).bdd_mul
      c.aestronglyMeasurable b
  have ir (k) (_ : k ∈ Finset.univ) : Integrable (fun x => ∑ l, G k l x) (domainMeasure U) :=
    integrable_finsetSum _ fun l _ => ig k l
  have ie := integrable_finsetSum Finset.univ fun k _ => (Lp.memLp (v.val.snd k)).integrable_sq
  rw [← integral_const_mul]
  refine le_trans (integral_mono_ae (ie.const_mul lo) (integrable_finsetSum _ ir) ?_) ?_
  · filter_upwards [ha] with x hx
    refine (hx.lower i (fun k => v.val.snd k x)).trans_eq ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm,Finset.sum_mul]
  rw [integral_finsetSum _ ir]
  exact le_of_eq (Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun l _ => ig k l)

end SpatialRDAttractor.Entry
