module

public import SpatialRelaxation.TensorFormLower
public import SpatialRelaxation.TensorFormComponent
public import SpatialRelaxation.TensorWeightedPair
public import SpatialRelaxation.TensorVariational

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} {lo hi M τ : ℝ}
    {A : (Fin n → ℝ) → S → Fin n → Fin n → ℝ} {b : (Fin n → ℝ) → Fin n → ℝ}

noncomputable def tensorPair (A : (Fin n → ℝ) → S → Fin n → Fin n → ℝ)
    (b : (Fin n → ℝ) → Fin n → ℝ) (i : S) (u v : neumannForm U) : ℝ :=
  (∑ k, ∑ l, ∫ x, A x i k l * u.val.snd l x * v.val.snd k x ∂domainMeasure U) -
  ∑ k, ∫ x, b x k * formInclusion U u x * v.val.snd k x ∂domainMeasure U

def TensorStep (τ : ℝ) (A : (Fin n → ℝ) → S → Fin n → Fin n → ℝ)
    (b : (Fin n → ℝ) → Fin n → ℝ) (i : S) (f : DomainL2 U) (u : neumannForm U) : Prop :=
  ∀ v : neumannForm U,
    inner ℝ (formInclusion U u) (formInclusion U v) + τ * tensorPair A b i u v =
      inner ℝ f (formInclusion U v)

set_option maxHeartbeats 600000 in
theorem tensor_solve (tp : 0 < τ) (lp : 0 < lo)
    (ma : Measurable A) (ha : ∀ᵐ x ∂domainMeasure U, Elliptic lo hi (A x))
    (mb : Measurable b) (hb : ∀ᵐ x ∂domainMeasure U, ∀ k, |b x k| ≤ M)
    (cancel : ∀ v : neumannForm U,
      (∑ k, ∫ x, b x k * formInclusion U v x * v.val.snd k x ∂domainMeasure U) = 0)
    (i : S) (f : DomainL2 U) :
    ∃ u : neumannForm U, ∀ v : neumannForm U,
      inner ℝ (formInclusion U u) (formInclusion U v) + τ * tensorPair A b i u v =
        inner ℝ f (formInclusion U v) := by
  choose J hj using tensor_form_component U
  have diff (k l : Fin n) : ∃ B : (neumannForm U) →L[ℝ] (neumannForm U) →L[ℝ] ℝ,
      ∀ u v, B u v = ∫ x, A x i k l * u.val.snd l x * v.val.snd k x ∂domainMeasure U := by
    have c : Measurable (fun x => A x i k l) :=
      (measurable_pi_apply l).comp ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp ma))
    obtain ⟨W,hw⟩ := tensor_weighted_pair c (ha.mono fun _ h => h.coeff_le i k l)
    obtain ⟨B,h⟩ := tensor_pull_pair (J l) (J k) W
    refine ⟨B,fun u v => ?_⟩
    rw [h,hw,hj,hj]
  have drift (k : Fin n) : ∃ B : (neumannForm U) →L[ℝ] (neumannForm U) →L[ℝ] ℝ,
      ∀ u v, B u v = ∫ x, b x k * formInclusion U u x * v.val.snd k x ∂domainMeasure U := by
    have c : Measurable (fun x => b x k) := (measurable_pi_apply k).comp mb
    obtain ⟨W,hw⟩ := tensor_weighted_pair c (hb.mono fun _ h => h k)
    obtain ⟨B,h⟩ := tensor_pull_pair (formInclusion U) (J k) W
    refine ⟨B,fun u v => ?_⟩
    rw [h,hw,hj]
  choose D hd using diff
  choose R hr using drift
  let B := (∑ k, ∑ l, D k l) - ∑ k, R k
  have eq (u v : neumannForm U) : B u v = tensorPair A b i u v := by
    simp only [B,sub_apply,sum_apply,hd,hr,tensorPair]
  have low (v : neumannForm U) :
      lo * (∫ x, ∑ k, (v.val.snd k x)^2 ∂domainMeasure U) ≤ B v v := by
    rw [eq,tensorPair,cancel,sub_zero]
    exact tensor_form_lower ma ha i v
  obtain ⟨u,hu⟩ := tensor_variational tp lp B low f
  exact ⟨u,fun v => by rw [← eq]; exact hu v⟩

end SpatialRDAttractor.Entry
