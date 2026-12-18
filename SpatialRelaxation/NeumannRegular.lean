module

public import SpatialRelaxation.NeumannWindow

@[expose] public section

open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q : S → ℝ} {lo hi B : ℝ} {f : SpatialFlow S n} {R : Set ℝ}

/-- A regular starting slice controls all later regular energies. At
zero, use the prescribed trace and the original entropy inequality. -/
theorem Admitted.trace_bounds (h : f.Admitted U N q lo hi B) (op : IsOpen U)
    (bd : Bornology.IsBounded U) (ne : U.Nonempty) (hq : N.Balanced q)
    (hh : 0 < hi) (reg : f.EnergyTimes U N q B R) :
    ∀ a ∈ insert (0:ℝ) R, ∀ᵐ s : ℝ, a < s →
      0 ≤ f.energy U q s ∧ f.energy U q s ≤ f.traceEnergy U q a := by
  obtain ⟨D,base,full,_,loss⟩ :=
    spatialEnergy op bd ne h.data hq hh h.mi h.ini h.fin h.nn h.grad
  intro a ar
  have ap : 0 ≤ a := by
    rcases ar with rfl|ar
    · exact le_rfl
    exact (reg.positive a ar).le
  filter_upwards [full,reg.full] with s hd hr hs
  have sp := ap.trans_lt hs
  have sr := hr sp
  have nn : ∀ᵐ x ∂domainMeasure U, 0 ≤ entropy q (f.u s x) :=
    (reg.nn s sr).mono fun _ hx => Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i)
  refine ⟨integral_nonneg_of_ae nn,?_⟩
  unfold traceEnergy
  split
  next e =>
      subst a
      have p : 0 ≤ ∫ x, entropy q (f.initial x) ∂domainMeasure U :=
        integral_nonneg_of_ae (h.ini.mono fun _ hx =>
          Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i))
      apply (ENNReal.ofReal_le_ofReal_iff p).mp
      rw [energy,ofReal_integral_eq_lintegral_ofReal (reg.fin s sr) nn]
      have b := loss 0 base s (hd sp.le) sp.le
      simp only [traceAt,ite_true,ite_eq_right sp.ne'] at b
      exact le_trans le_self_add b
  next e => exact reg.anti ((mem_insert_iff.mp ar).resolve_left e) sr hs.le

theorem Admitted.energy_interval (h : f.Admitted U N q lo hi B) (op : IsOpen U)
    (bd : Bornology.IsBounded U) (ne : U.Nonempty) (hq : N.Balanced q)
    (reg : f.EnergyTimes U N q B R) {a t : ℝ} (ap : 0 ≤ a) :
    IntegrableOn (f.energy U q) (Ioc a t) volume := by
  let _ := domainProbability op bd ne
  have c : IntegrableOn (fun _ => B) (Ioc a t) volume := integrable_const _
  refine c.mono' (h.energy_measurable hq).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae reg.full] with s hs hr
  have sr := hr (ap.trans_lt hs.1)
  have e : 0 ≤ f.energy U q s :=
    integral_nonneg_of_ae ((reg.nn s sr).mono fun _ hx =>
      Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i))
  rw [Real.norm_of_nonneg e]
  exact reg.bound s sr

end SpatialRDAttractor.Entry.SpatialFlow
