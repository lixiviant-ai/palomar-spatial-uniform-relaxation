module

public import SpatialRelaxation.EulerProfileEnergy
public import SpatialRelaxation.EulerDissipation

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]
    {q d : S → ℝ} {τ r : ℝ} {v w : EulerProfile U S}
    {Φ : (S → ℝ) → ℝ → S → ℝ} {g : S → neumannForm U}

noncomputable def eulerLoss (d : S → ℝ) (τ r : ℝ)
    (Φ : (S → ℝ) → ℝ → S → ℝ) (v w : EulerProfile U S) (g : S → neumannForm U) :=
  ∑ i, ((∫ x, (√(Φ (v.val x) τ i) - √(w.val x i))^2 ∂domainMeasure U) +
    τ*d i*eulerCost (g i) r)

theorem EulerPair.loss_nonneg (pair : EulerPair U d τ Φ v w g)
    (hd : ∀ i, 0 < d i) (tp : 0 < τ) (rp : 0 < r) :
    0 ≤ eulerLoss d τ r Φ v w g := by
  refine Finset.sum_nonneg fun i _ => add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (mul_pos tp (hd i)).le (eulerCost_nonneg _ rp ?_))
  obtain ⟨_,b⟩ := w.box
  rw [pair.1] at b
  exact b.mono fun _ h => (h i).1

theorem EulerPair.bound [IsFiniteMeasure (domainMeasure U)]
    (pair : EulerPair U d τ Φ v w g) (hq : ∀ i, 0 < q i)
    (hd : ∀ i, 0 < d i) (tp : 0 < τ) (rp : 0 < r)
    (ct : Continuous (fun m => Φ m τ))
    (law : ∀ z, (∀ i, 0 ≤ z i) → (∀ i, 0 ≤ Φ z τ i) ∧ entropy q (Φ z τ) ≤ entropy q z) :
    w.energy q + eulerLoss d τ r Φ v w g ≤ v.energy q := by
  obtain ⟨p,hp,le⟩ := v.react hq ct law
  refine le_trans ?_ le
  rw [(w.parts hq).2,(p.parts hq).2,eulerLoss,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨f,eq,e⟩ := pair.2 i
  have ef : f =ᵐ[domainMeasure U] fun x => p.val x i := by rw [hp]; exact eq
  obtain ⟨B,b⟩ := w.box
  let K := max p.box.choose B
  have bf : ∀ᵐ x ∂domainMeasure U, f x ∈ Icc (0:ℝ) K := by
    filter_upwards [ef,p.box.choose_spec] with x hx h
    rw [hx]
    exact ⟨(h i).1,(h i).2.trans (le_max_left _ _)⟩
  have bu : ∀ᵐ x ∂domainMeasure U, formInclusion U (g i) x ∈ Icc (0:ℝ) K := by
    rw [pair.1] at b
    exact b.mono fun _ h => ⟨(h i).1,(h i).2.trans (le_max_right _ _)⟩
  have diss := e.dissipation (mul_pos tp (hd i)).le rp (hq i) bf bu
  have er : (∫ x, rel (q i) (f x) ∂domainMeasure U) =
      ∫ x, rel (q i) (p.val x i) ∂domainMeasure U := by
    apply integral_congr_ae
    filter_upwards [ef] with x hx
    rw [hx]
  have ej : (∫ x, (√(f x)-√(formInclusion U (g i) x))^2 ∂domainMeasure U) =
      ∫ x, (√(Φ (v.val x) τ i)-√(formInclusion U (g i) x))^2 ∂domainMeasure U := by
    apply integral_congr_ae
    filter_upwards [eq] with x hx
    rw [hx]
  rw [er,ej,add_assoc] at diss
  rw [pair.1]
  exact diss

end SpatialRDAttractor.Entry
