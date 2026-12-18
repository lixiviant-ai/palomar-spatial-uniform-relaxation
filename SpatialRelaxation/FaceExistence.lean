module

public import SpatialRelaxation.FaceShift
public import SpatialRelaxation.ActiveNetwork
public import SpatialRelaxation.SpatialEnergy

@[expose] public section

open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ} {lo hi : ℝ}
    {r : S → ℝ} {P : Set S}

/-- In a solution of the enabled subsystem, each inactive concentration
has conserved mean zero, so every discarded rate vanishes. This gives
the full weak equation for the original prescribed spatial profile. -/
theorem lift_active_solution [Fintype {e // N.Enabled P e}]
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hr : N.Balanced r) (hh : 0 < hi)
    (hp : N.ClosedSupport P)
    (support : {i | 0 < ∫ x, u₀ x i ∂domainMeasure U} ⊆ P)
    (h : AverageData (domainMeasure U) (N.active P) A b u₀ u p lo hi)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u₀ x i)
    (fin : Integrable (fun x => entropy r (u₀ x)) (domainMeasure U))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u t x i)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) u p) :
    AverageData (domainMeasure U) N A b u₀ u p lo hi ∧
    (∀ᵐ x ∂domainMeasure U, ∀ i ∉ P, u₀ x i = 0) ∧
    (∀ᵐ t ∂volume.restrict (Ioi 0), ∀ᵐ x ∂domainMeasure U, ∀ i ∉ P, u t x i = 0) := by
  let _ := domainProbability op bd ne
  have mz (i) (hi : i ∉ P) : (∫ x, u₀ x i ∂domainMeasure U) = 0 :=
    (le_of_not_gt fun pos => hi (support pos)).antisymm
      (integral_nonneg_of_ae (ini.mono fun _ hx => hx i))
  have z0 : ∀ᵐ x ∂domainMeasure U, ∀ i ∉ P, u₀ x i = 0 := by
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : i ∈ P
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    have eq := (integral_eq_zero_iff_of_nonneg_ae (f := fun x => u₀ x i)
      (ini.mono fun _ hx => hx i) (entropy_integrable_coord hr.1 mi.aemeasurable ini fin i)).mp
        (mz i hi)
    exact eq.mono fun _ hx _ => hx
  obtain ⟨D,_,full,energy,_⟩ := spatialEnergy op bd ne h (N.active_balanced hp hr) hh
    mi ini fin nn grad
  have z : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ᵐ x ∂domainMeasure U, ∀ i ∉ P, u t x i = 0 := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [nn,full] with t ht hd tp
    have pt : 0 < t := tp
    have e := energy t (hd pt.le)
    simp only [traceAt,ite_eq_right pt.ne'] at e
    refine ae_all_iff.mpr fun i => ?_
    by_cases hi : i ∈ P
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    have m : (∫ x, u t x i ∂domainMeasure U) = 0 :=
      (N.active_sameClass hp e.2.2 hi).trans (mz i hi)
    have eq := (integral_eq_zero_iff_of_nonneg_ae (f := fun x => u t x i)
      ((ht pt.le).mono fun _ hx => hx i) (e.2.1 i)).mp m
    exact eq.mono fun _ hx _ => hx
  refine ⟨⟨?_,h.bounded,h.mu,h.mp,h.ma,h.ell,h.energy⟩,z0,z⟩
  have weak := h.weak.translate (R := N) 0 (by
    filter_upwards [z] with t ht
    filter_upwards [ht] with x hx
    rw [add_zero]
    exact ⟨(N.active_field_eq P hx).symm,rfl⟩)
  simpa only [add_zero] using weak

/-- Existence on a proper face reduces to the global existence theorem
applied to the enabled reaction network, with no change of species type. -/
theorem proper_face_of_existence
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hr : N.Balanced r) (hh : 0 < hi)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u₀ x i)
    (fin : Integrable (fun x => entropy r (u₀ x)) (domainMeasure U))
    (fail : ¬ N.Seeded (fun i => ∫ x, u₀ x i ∂domainMeasure U))
    (existence : ∀ P : Set S, ∀ [Fintype {e // N.Enabled P e}],
      (N.active P).Balanced r → ∃ u p,
        AverageData (domainMeasure U) (N.active P) A b u₀ u p lo hi ∧
        (∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u t x i) ∧
        RootGradientLaw (SobolevGradient (domainMeasure U)) u p) :
    let P := N.closure {i | 0 < ∫ x, u₀ x i ∂domainMeasure U}
    P ≠ univ ∧ N.ClosedSupport P ∧ ∃ u p,
      AverageData (domainMeasure U) N A b u₀ u p lo hi ∧
      (∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u t x i) ∧
      RootGradientLaw (SobolevGradient (domainMeasure U)) u p ∧
      (∀ᵐ x ∂domainMeasure U, ∀ i ∉ P, u₀ x i = 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 0), ∀ᵐ x ∂domainMeasure U, ∀ i ∉ P, u t x i = 0) := by
  classical
  intro P
  have hp : N.ClosedSupport P := N.closed_closure _
  have nz : P ≠ univ := fun e => fail ((N.seeded_iff_closure
    (m := fun i => ∫ x, u₀ x i ∂domainMeasure U)
    (fun i => integral_nonneg_of_ae (ini.mono fun _ hx => hx i))).mpr e)
  obtain ⟨u,p,h,nn,g⟩ := existence P (N.active_balanced hp hr)
  obtain ⟨data,z⟩ := lift_active_solution op bd ne hr hh hp (N.subset_closure _) h mi ini fin nn g
  exact ⟨nz,hp,u,p,data,nn,g,z⟩

end SpatialRDAttractor.Entry

