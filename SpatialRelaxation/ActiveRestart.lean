module

public import SpatialRelaxation.FaceAttraction
public import SpatialRelaxation.SupportStability
public import SpatialRelaxation.TimeShiftData
public import SpatialRelaxation.RestartWeak

@[expose] public section

open MeasureTheory Filter Set Topology
namespace SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {r : S → ℝ} {lo hi : ℝ} {f : SpatialFlow S n}

omit [Fintype S] in
theorem Represents.restart_rep {v : S → ℝ → Lp ℝ 1 (domainMeasure U)}
    (h : f.Represents U v) {a : ℝ} (ha : 0 < a)
    (slice : ∀ i, ⇑(v i a) =ᵐ[domainMeasure U] fun x => f.u a x i) :
    (f.restart a).Represents U (fun i t => v i (a+t)) := by
  intro i
  refine ⟨(h i).1.comp (continuous_const.add continuous_id),by simpa [restart] using slice i,?_⟩
  filter_upwards [(measurePreserving_add_left volume a).quasiMeasurePreserving.ae (h i).2.2]
    with t ht tp
  exact ht (add_pos ha tp)

/-- The eventual support and the class are selected by the solution.
No positive equilibrium is required in the initial compatibility class. -/
theorem active_attraction (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hr : N.Balanced r) (hl : 0 < lo) (hh : 0 < hi)
    (data : AverageData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi)
    (mi : Measurable f.initial) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.initial x i)
    (fin : Integrable (fun x => entropy r (f.initial x)) (domainMeasure U))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.u t x i)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) f.u f.p)
    (dr : f.DriftBound U) :
    ∃ v, f.Represents U v ∧
      (∀ w, f.Represents U w → ∀ i, ∀ t ≥ (0:ℝ), v i t = w i t) ∧
      ∃ P : Set S, N.ClosedSupport P ∧
      N.closure {i | 0 < ∫ x, f.initial x i ∂domainMeasure U} ⊆ P ∧
      ∃ T a : ℝ, 0 < T ∧ T < a ∧
      (∀ᵐ t : ℝ, T ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 < f.u t x i ↔ i ∈ P) ∧
      (∀ i, ⇑(v i a) =ᵐ[domainMeasure U] fun x => f.u a x i) ∧
      (∀ᵐ x ∂domainMeasure U, ∀ i, 0 < f.u a x i ↔ i ∈ P) ∧
      ∃ q, FaceEquilibrium N P (fun i => ∫ x, f.u a x i ∂domainMeasure U) q ∧
        (∀ y, FaceEquilibrium N P (fun i => ∫ x, f.u a x i ∂domainMeasure U) y → y = q) ∧
        Tendsto (fun t => ∑ i, ∫ x, |v i t x - q i| ∂domainMeasure U) atTop (𝓝 0) := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨v,rep⟩ := raw_representative (f := f) data mi ini fin nn grad dr op bd conn hr hh
  obtain ⟨P,hp,cl,T,tp,stable⟩ := support_stability op bd conn data hr hl mi ini fin nn grad
  obtain ⟨D,_,full,energy,_⟩ := spatialEnergy op bd conn.nonempty data hr hh mi ini fin nn grad
  have regular := ((full.and nn).and stable).and (ae_all_iff.mpr fun i => (rep i).2.2)
  obtain ⟨a,ha,⟨⟨mem,na⟩,sa⟩,va⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    ((Measure.measure_Ioo_pos volume).mpr (lt_add_one T)).ne' (ae_restrict_of_ae regular)
  have ap := tp.trans ha.1
  have slice := fun i => va i ap
  have supp (t) (ht : T ≤ t) (x : Fin n → ℝ)
      (h : (∀ i ∉ P, f.u t x i = 0) ∧ (T ≤ t → ∀ i ∈ P, 0 < f.u t x i)) :
      ∀ i, 0 < f.u t x i ↔ i ∈ P :=
    fun i => ⟨fun h' => Classical.byContradiction fun hi => h'.ne' (h.1 i hi),h.2 ht i⟩
  refine ⟨v,rep,fun _ hw => strong_unique rep hw,P,hp,cl,T,a,tp,ha.1,?_,slice,
    (sa ap).mono (supp a ha.1.le),?_⟩
  · filter_upwards [stable] with t ht lt
    exact (ht (tp.trans_le lt)).mono (supp t lt)
  have e := energy a (mem ap.le)
  simp only [traceAt,ite_eq_right ap.ne'] at e
  have pos (i) (hi : i ∈ P) : 0 < ∫ x, f.u a x i ∂domainMeasure U := by
    have s : Function.support (fun x => f.u a x i) =ᵐ[domainMeasure U] univ := by
      filter_upwards [sa ap] with x hx
      exact propext (iff_of_true (hx.2 ha.1.le i hi).ne' (mem_univ x))
    rw [integral_pos_iff_support_of_nonneg_ae ((na ap.le).mono fun _ hx => hx i) (e.2.1 i),
      measure_congr s,measure_univ]
    exact zero_lt_one
  have h := restart_data (f := f) data ap (restart_weak data dr rep ap slice)
  obtain ⟨q,hq,uq,lim⟩ := face_attraction op bd conn lip hr hl hh h
    (data.mu.comp (measurable_const.prodMk measurable_id)) (na ap.le) e.1
    (restart_nn (f := f) nn ap) (restart_grad (f := f) grad ap) (restart_drift dr ap)
    (rep.restart_rep ap slice) hp pos ((sa ap).mono fun _ hx => hx.1) (by
      apply (ae_restrict_iff' measurableSet_Ioi).mpr
      filter_upwards [(measurePreserving_add_left volume a).quasiMeasurePreserving.ae stable]
        with t ht pt
      exact (ht (add_pos ap pt)).mono fun _ hx => hx.1)
  refine ⟨q,hq,uq,?_⟩
  have lt : Tendsto (fun t : ℝ => t-a) atTop atTop := tendsto_atTop.2 fun b =>
    (eventually_ge_atTop (b+a)).mono fun _ h' => le_sub_iff_add_le.mpr h'
  simpa only [Function.comp_def,add_sub_cancel] using lim.comp lt

end SpatialRDAttractor.Entry.SpatialFlow

