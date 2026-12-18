module

public import SpatialRelaxation.NeumannCost
public import SpatialRelaxation.SpatialFlow

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ} {f : SpatialFlow S n}

private theorem positive_slices {P : ℝ → Prop}
    (h : ∀ T > (0:ℝ), ∀ᵐ t ∂volume.restrict (Ioc 0 T), P t) :
    ∀ᵐ t : ℝ, 0 < t → P t := by
  have g (i : ℕ) : ∀ᵐ t : ℝ, t ∈ Ioc (0:ℝ) ((i:ℝ)+1) → P t :=
    (ae_restrict_iff' measurableSet_Ioc).mp (h _ (by positivity))
  filter_upwards [ae_all_iff.mpr g] with t ht tp
  obtain ⟨i,hi⟩ := exists_nat_gt t
  exact ht i ⟨tp,by linarith⟩

theorem SpatialFlow.Admitted.modal_slices (h : f.Admitted U N q lo hi B)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hq : N.Balanced q) (hh : 0 < hi) (hb : 0 ≤ B) (zero : f.b = 0)
    {φ : (S → ℝ) → ℝ} (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    ∀ᵐ t : ℝ, 0 < t →
      (∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.u t x i) ∧
      (∀ i, SobolevGradient (domainMeasure U) (fun x => Real.sqrt (f.u t x i))
        (fun x k => f.p t x k i)) ∧
      Integrable (fun x => entropy q (f.u t x)) (domainMeasure U) ∧
      Integrable (fun x => ‖f.p t x‖^2) (domainMeasure U) ∧
      Integrable (fun x => rate N φ (f.u t x) (f.p t x) (f.A t x)) (domainMeasure U) ∧
      (∀ k, MemLp (fun x => testFlux φ (f.A t x) (f.u t x) (f.p t x) k) 2 (domainMeasure U)) := by
  let _ := domainProbability op bd ne
  obtain ⟨R,r⟩ := h.energyTimes op bd ne hq hh hb
  have d := h.data
  rw [zero] at d
  have ep := positive_slices (fun T ht => (d.energy T ht).prod_right_ae)
  have er := positive_slices (fun T ht => (integrable_rate N d.mu d.mp d.ma (d.ell T ht)
    (d.energy T ht) sm (kg.fderiv ℝ)).prod_right_ae)
  have ef (k : Fin n) : ∀ᵐ t : ℝ, 0 < t →
      MemLp (fun x => testFlux φ (f.A t x) (f.u t x) (f.p t x) k) 2 (domainMeasure U) := by
    apply positive_slices
    intro T ht
    have m := d.flux_component sm kg measurable_const
      (fun _ _ => ⟨0,Eventually.of_forall fun _ => by simp⟩) T ht k
    simp only [flux,Pi.zero_apply,zero_mul,sub_zero] at m
    filter_upwards [m.1.prod_right_ae,m.2.prod_right_ae] with t mt st
    exact (memLp_two_iff_integrable_sq mt.aestronglyMeasurable).mpr st
  filter_upwards [r.full,(ae_restrict_iff' measurableSet_Ioi).mp h.grad,ep,er,ae_all_iff.mpr ef]
    with t ht gt pt rt ft tp
  exact ⟨r.nn _ (ht tp),gt tp,r.fin _ (ht tp),pt tp,rt tp,fun k => ft k tp⟩

end SpatialRDAttractor.Entry

