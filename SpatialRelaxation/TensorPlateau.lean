module

public import SpatialRelaxation.EulerForcingPlateau
public import SpatialRelaxation.TensorCapFlux

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S] [DecidableEq S]
    {A R lo hi Z : ℝ} {φ : (S → ℝ) → ℝ} {ψ : S → (S → ℝ) → ℝ}

/-- Inside the plateau box the derivative of the inner test is a projection.
Outside it both outer jets vanish. The shift A survives only in the drift. -/
theorem tensorForcing_plateau (T : ℝ)
    (hr : max 0 (Real.log (1+(Fintype.card S:ℝ)*A)) < R)
    (out : ∀ (z : S → ℝ) (i : S), A ≤ z i →
      fderiv ℝ φ z = 0 ∧ fderiv ℝ (fderiv ℝ φ) z = 0)
    (he : ∀ i z, (∀ j, 0 ≤ z j) → ψ i z = (z i-A)*logCap R (1+∑ j,z j))
    (hd : ∀ i z, (∀ j, 0 ≤ z j) → ∀ r, fderiv ℝ (ψ i) z r =
      r i * logCap R (1+∑ j,z j) + (z i-A) * deriv (logCap R) (1+∑ j,z j) * (∑ j,r j))
    (η : ℝ → (Fin n → ℝ) → ℝ) (a : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (D : TensorCoefficients U S lo hi Z) (v : ℝ × (Fin n → ℝ) → S → ℝ) (g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ)
    (nn : ∀ z i, 0 ≤ v z i) (f : (S → ℝ) → S → ℝ) :
    let p := fun z => gradient (v z) (fun l j => g j z l)
    capForcing U T φ η a (fun z i => A+ψ i (v z))
      (fun z k i => fderiv ℝ (ψ i) (v z) (p z k))
      (fun i z => fderiv ℝ (ψ i) (v z) (f (v z))) (fun i => tensorCapFlux D (ψ i) v g) =
    capForcing U T φ η a v p (fun i z => f (v z) i) (fun i k z =>
      (∑ l, D.A z i k l * p z l i) - D.b z k * (v z i - A)) := by
  intro p
  let y := fun z i => A+ψ i (v z)
  have ey (z) : y z = eulerPlateau A R (v z) := by
    funext i
    unfold y eulerPlateau
    rw [he i _ (nn z)]
  have dich (z) : (y z = v z ∧ ∀ j, v z j ≤ A) ∨
      ((fderiv ℝ φ (y z) = 0 ∧ fderiv ℝ (fderiv ℝ φ) (y z) = 0) ∧
       (fderiv ℝ φ (v z) = 0 ∧ fderiv ℝ (fderiv ℝ φ) (v z) = 0)) := by
    rw [ey]
    by_cases h : ∀ j, v z j ≤ A
    · exact Or.inl ⟨(eulerPlateau_eq hr (nn z) h).self_of_nhds,h⟩
    push Not at h
    obtain ⟨j,hj⟩ := h
    exact Or.inr ⟨out _ j (eulerPlateau_ge R hj.le),out _ j hj.le⟩
  unfold capForcing
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· - ·) ?_ ?_
  · apply integral_congr_ae
    filter_upwards with z
    rcases dich z with ⟨e,b⟩|⟨⟨e,_⟩,h,_⟩
    · unfold y at e
      rw [e,euler_plateau_deriv hr hd (nn z) b i]
    · unfold y at e
      simp only [e,h,zero_apply,mul_zero,zero_mul]
  · refine Finset.sum_congr rfl fun k _ => ?_
    apply integral_congr_ae
    filter_upwards with z
    rcases dich z with ⟨e,b⟩|⟨⟨e,e'⟩,h,h'⟩
    · unfold y at e
      have dp : (fun i => fderiv ℝ (ψ i) (v z) (p z k)) = p z k :=
        funext fun i => euler_plateau_deriv hr hd (nn z) b i _
      have eq : ψ i (v z) = v z i - A := by
        have t : A + ψ i (v z) = v z i := congrFun e i
        exact eq_sub_of_add_eq (by rw [add_comm,t])
      have flux : tensorCapFlux D (ψ i) v g k z =
          (∑ l, D.A z i k l * p z l i) - D.b z k * (v z i - A) := by
        unfold tensorCapFlux
        simp only [euler_plateau_deriv hr hd (nn z) b,eq]
        rw [Finset.sum_eq_single i]
        · refine congrArg (· - D.b z k * (v z i - A)) (Finset.sum_congr rfl ?_)
          intro l _
          rw [Pi.single_eq_same]
          unfold p gradient
          ring
        · intro j _ h
          simp [h.symm]
        · simp
      rw [e,dp,flux]
    · unfold y at e e'
      simp only [e,h,e',h',zero_apply,mul_zero,zero_mul,add_zero]

end SpatialRDAttractor.Entry
