module

public import SpatialRelaxation.NeumannInterval

@[expose] public section
open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q : S → ℝ} {lo hi B : ℝ} {f : SpatialFlow S n}

/-- Uniform ellipticity permits replacing every species tensor by the scalar
floor in the dissipation, including intervals starting at the initial trace. -/
theorem Admitted.tensor_interval (h : f.Admitted U N q lo hi B) (op : IsOpen U)
    (bd : Bornology.IsBounded U) (ne : U.Nonempty) (hq : N.Balanced q)
    (hh : 0 < hi) (hb : 0 ≤ B) :
    ∃ R, f.EnergyTimes U N q B R ∧
      (∀ t ∈ R, ENNReal.ofReal (f.energy U q t) +
        (∫⁻ s in Ioc 0 t, sliceLoss U N q (fun _ => lo) (f.u s) (f.p s)) ≤
          ENNReal.ofReal (∫ x, entropy q (f.initial x) ∂domainMeasure U)) ∧
      ∀ a ∈ R, ∀ t ∈ R, a ≤ t → ENNReal.ofReal (f.energy U q t) +
        (∫⁻ s in Ioc a t, sliceLoss U N q (fun _ => lo) (f.u s) (f.p s)) ≤
          ENNReal.ofReal (f.energy U q a) := by
  let _ := domainProbability op bd ne
  obtain ⟨D,base,full,_,loss⟩ :=
    spatialEnergy op bd ne h.data hq hh h.mi h.ini h.fin h.nn h.grad
  obtain ⟨Q,r⟩ := h.energyTimes op bd ne hq hh hb
  let R := Q ∩ D
  have rr : f.EnergyTimes U N q B R := by
    refine ⟨?_,fun t ht => r.positive t ht.1,fun t ht => r.nn t ht.1,
      fun t ht => r.fin t ht.1,fun t ht => r.bound t ht.1,fun t ht => r.cls t ht.1,
      r.anti.mono inter_subset_left,r.budget⟩
    filter_upwards [r.full,full] with t ht hD tp
    exact ⟨ht tp,hD tp.le⟩
  have m : Measurable (fun y : ℝ × (Fin n → ℝ) => totalLoss N q (f.u y.1 y.2)
      (f.p y.1 y.2) (f.A y.1 y.2)) := totalLoss_measurable N hq.1 h.data.mu h.data.mp h.data.ma
  have step (a) (ap : 0 ≤ a) (ad : a ∈ D) (t) (ht : t ∈ R) (at' : a ≤ t) :
      ENNReal.ofReal (f.energy U q t) +
        (∫⁻ s in Ioc a t, sliceLoss U N q (fun _ => lo) (f.u s) (f.p s)) ≤
          ENNReal.ofReal (∫ x, entropy q (traceAt f.initial f.u a x) ∂domainMeasure U) := by
    have p : ∀ᵐ x ∂domainMeasure U, 0 ≤ entropy q (f.u t x) :=
      (rr.nn t ht).mono fun _ hx => Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i)
    have e := loss a ad t ht.2 at'
    rw [show traceAt f.initial f.u t = f.u t by simp [traceAt,(rr.positive t ht).ne'],
      lintegral_prod _ m.aemeasurable] at e
    rw [energy,ofReal_integral_eq_lintegral_ofReal (rr.fin t ht) p]
    refine le_trans (add_le_add le_rfl ?_) e
    have sub : (volume.restrict (Ioc a t)).prod (domainMeasure U) ≤
        (volume.restrict (Ioc 0 t)).prod (domainMeasure U) :=
      Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc ap le_rfl) le_rfl) le_rfl
    have ell := Measure.ae_ae_of_ae_prod (ae_mono sub (h.data.ell t (rr.positive t ht)))
    refine lintegral_mono_ae (ell.mono fun s hs => lintegral_mono_ae (hs.mono fun x hx => ?_))
    unfold totalLoss
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    rw [Finset.sum_comm,Finset.sum_comm (f := fun k i =>
      f.p s x k i * diffusion (f.A s x) (f.p s x) k i)]
    refine Finset.sum_le_sum fun i _ => le_trans (le_of_eq ?_) (hx.lower i (fun k => f.p s x k i))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [diffusion,spatialDiagonal,ite_mul]
    ring
  refine ⟨R,rr,?_,?_⟩
  · intro t ht
    simpa only [traceAt,ite_true] using step 0 le_rfl base t ht (rr.positive t ht).le
  intro a ad t ht at'
  simpa only [traceAt,ite_eq_right (rr.positive a ad).ne',energy] using step a (rr.positive a ad).le ad.2 t ht at'

end SpatialRDAttractor.Entry.SpatialFlow
