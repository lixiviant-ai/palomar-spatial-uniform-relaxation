module

public import SpatialRelaxation.EulerVariation
public import SpatialRelaxation.EulerBregmanStep

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]
    {q d : S → ℝ} {τ : ℝ} {v w : EulerProfile U S}
    {Φ : (S → ℝ) → ℝ → S → ℝ} {g : S → neumannForm U}

noncomputable def eulerJump (τ : ℝ) (Φ : (S → ℝ) → ℝ → S → ℝ)
    (v w : EulerProfile U S) :=
  ∑ i, ∫ x, rel (w.val x i+1) (Φ (v.val x) τ i+1) ∂domainMeasure U

theorem EulerPair.bregman [IsFiniteMeasure (domainMeasure U)]
    (pair : EulerPair U d τ Φ v w g) (hq : ∀ i, 0 < q i)
    (hd : ∀ i, 0 < d i) (tp : 0 < τ)
    (ct : Continuous (fun m => Φ m τ))
    (law : ∀ z, (∀ i, 0 ≤ z i) → (∀ i, 0 ≤ Φ z τ i) ∧ entropy q (Φ z τ) ≤ entropy q z) :
    w.energy q + eulerJump τ Φ v w ≤ v.energy q := by
  obtain ⟨p,hp,le⟩ := v.react hq ct law
  refine le_trans ?_ le
  rw [(w.parts hq).2,(p.parts hq).2,eulerJump,← Finset.sum_add_distrib]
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
  have diss := e.bregman (mul_pos tp (hd i)).le (hq i) bf bu
  have er : (∫ x, rel (q i) (f x) ∂domainMeasure U) =
      ∫ x, rel (q i) (p.val x i) ∂domainMeasure U := by
    apply integral_congr_ae
    filter_upwards [ef] with x hx
    rw [hx]
  have ej : (∫ x, rel (formInclusion U (g i) x+1) (f x+1) ∂domainMeasure U) =
      ∫ x, rel (formInclusion U (g i) x+1) (Φ (v.val x) τ i+1) ∂domainMeasure U := by
    apply integral_congr_ae
    filter_upwards [eq] with x hx
    rw [hx]
  rw [er,ej] at diss
  rw [pair.1]
  exact diss

theorem EulerPath.jump_budget [IsFiniteMeasure (domainMeasure U)] {E : Type*} [Fintype E] {N : Network S E}
    {H : ℝ} (p : EulerPath U N q d τ H) (hq : N.Balanced q) (hd : ∀ i, 0 < d i)
    (m : ℕ) : (∑ j ∈ Finset.range m, eulerJump τ p.Φ (p.w j) (p.w (j+1))) ≤ H := by
  refine (le_add_of_nonneg_left ((p.w m).energy_nonneg hq.1)).trans ?_
  induction m with
  | zero =>
    simpa using p.budget 1 one_pos 0
  | succ m ih =>
    have step := (p.pair m).bregman hq.1 hd p.tp (p.ct τ p.tp.le) fun z hz =>
      ⟨(p.flow z hz).2.2.1 τ p.tp.le,(p.flow z hz).2.2.2.2 τ p.tp.le⟩
    rw [Finset.sum_range_succ,add_comm (∑ j ∈ Finset.range m, _),← add_assoc]
    exact (add_le_add step le_rfl).trans ih

end SpatialRDAttractor.Entry
