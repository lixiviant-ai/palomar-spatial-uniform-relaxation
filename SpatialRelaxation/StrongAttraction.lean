module

public import SpatialRelaxation.StrongRepresentative
public import SpatialRelaxation.StrongUpgrade

@[expose] public section

open MeasureTheory Filter Topology Real Set
namespace SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B γ : ℝ} {f : SpatialFlow S n}

def TailBound (U : Set (Fin n → ℝ)) (q : S → ℝ)
    (v : S → ℝ → Lp ℝ 1 (domainMeasure U)) (t ε : ℝ) : Prop :=
  let z := fun x i => v i t x
  Slice U z ∧ Integrable (fun x => entropy q (z x)) (domainMeasure U) ∧
    (∫ x, entropy q (z x) ∂domainMeasure U) < ε ∧
    (∑ i, ∫ x, |z x i - q i| ∂domainMeasure U) < ε

/-- Uniform sufficiency, in ordinary time. The time is chosen before
the coefficients, the solution or its continuous representative. -/
theorem uniform_attraction (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hq : N.Balanced q) (hl : 0 < lo) (hh : 0 < hi) (hb : 0 ≤ B) (hg : 0 < γ)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ w : SpatialFlow S n, w.Admitted U N q lo hi B → w.Margin U N γ →
      w.DriftBound U → (∃ v, w.Represents U v) ∧
      ∀ v, w.Represents U v → ∀ t ≥ T, TailBound U q v t ε := by
  obtain ⟨T,tp,tail⟩ := uniform_regular_both op bd conn lip hq hl hh hb hg (half_pos ep)
  refine ⟨T,tp,?_⟩
  intro w h hm dr
  refine ⟨h.representative op bd conn hq hh hb dr,?_⟩
  intro v hv t ht
  obtain ⟨s,i,e,d⟩ := h.strong_upgrade op bd conn hq hh hb hv tp (tail w h hm) t ht
  exact ⟨s,i,e.trans_lt (half_lt_self ep),d.trans_lt (half_lt_self ep)⟩

/-- The representative is unique on the entire physical half-line,
including the time-zero trace. -/
theorem Admitted.attraction (h : f.Admitted U N q lo hi B)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hl : 0 < lo) (hh : 0 < hi)
    (hb : 0 ≤ B) (dr : f.DriftBound U)
    (hs : N.Seeded (fun i => ∫ x, f.initial x i ∂domainMeasure U)) :
    ∃ v, f.Represents U v ∧
      (∀ w, f.Represents U w → ∀ i, ∀ t ≥ (0:ℝ), v i t = w i t) ∧
      Tendsto (fun t => ∫ x, entropy q (fun i => v i t x) ∂domainMeasure U) atTop (𝓝 0) ∧
      Tendsto (fun t => ∑ i, ∫ x, |v i t x - q i| ∂domainMeasure U) atTop (𝓝 0) := by
  obtain ⟨v,hv⟩ := h.representative op bd conn hq hh hb dr
  obtain ⟨γ,hg,m⟩ := seeded_margin (f := f) hs
  have tail (ε) (ep : 0 < ε) : ∀ᶠ t in atTop, TailBound U q v t ε := by
    obtain ⟨T,_,b⟩ := uniform_attraction op bd conn lip hq hl hh hb hg ep
    exact (eventually_ge_atTop T).mono fun _ ht => (b f h m dr).2 v hv _ ht
  refine ⟨v,hv,fun _ hw => strong_unique hv hw,Metric.tendsto_nhds.mpr ?_,
    Metric.tendsto_nhds.mpr ?_⟩
  · intro ε ep
    filter_upwards [tail ε ep] with t ht
    have nn : 0 ≤ ∫ x, entropy q (fun i => v i t x) ∂domainMeasure U :=
      integral_nonneg_of_ae (ht.1.2.1.mono fun _ hx =>
        Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i))
    rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
    exact ht.2.2.1
  · intro ε ep
    filter_upwards [tail ε ep] with t ht
    have nn : 0 ≤ ∑ i, ∫ x, |v i t x - q i| ∂domainMeasure U :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
    rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
    exact ht.2.2.2

/-- Select the equilibrium from the initial mean and an arbitrary
balance witness. No equilibrium in the initial class is assumed. -/
theorem seeded_attraction (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    {r : S → ℝ} (hr : N.Balanced r) (hl : 0 < lo) (hh : 0 < hi)
    (data : AverageData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi)
    (mi : Measurable f.initial) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.initial x i)
    (fin : Integrable (fun x => entropy r (f.initial x)) (domainMeasure U))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.u t x i)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) f.u f.p)
    (dr : f.DriftBound U)
    (hs : N.Seeded (fun i => ∫ x, f.initial x i ∂domainMeasure U)) :
    let m := fun i => ∫ x, f.initial x i ∂domainMeasure U
    ∃ q, N.Balanced q ∧ N.SameClass q m ∧ N.field q = 0 ∧
      (∀ u, (∀ i, 0 < u i) → N.SameClass u m → N.field u = 0 → u = q) ∧
      (∃ v, f.Represents U v ∧
        (∀ w, f.Represents U w → ∀ i, ∀ t ≥ (0:ℝ), v i t = w i t) ∧
        Tendsto (fun t => ∫ x, entropy q (fun i => v i t x) ∂domainMeasure U) atTop (𝓝 0) ∧
        Tendsto (fun t => ∑ i, ∫ x, |v i t x - q i| ∂domainMeasure U) atTop (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
        ∀ᵐ t : ℝ, T ≤ t → Slice U (f.u t) ∧ f.energy U q t < ε ∧ f.distanceTo U q t < ε := by
  intro m
  let _ := domainProbability op bd conn.nonempty
  have mp (i) : 0 ≤ m i := integral_nonneg_of_ae (ini.mono fun _ hx => hx i)
  obtain ⟨q,hq,cls,z,unique⟩ := N.seededEquilibrium hr mp hs
  let w := fun i => log (q i/r i)
  have eq : Network.tilt r w = q := by
    funext i
    unfold Network.tilt w
    rw [exp_log (div_pos (hq.1 i) (hr.1 i)),mul_div_cancel₀ _ (hr.1 i).ne']
  have fq := tilt_integrable hr.1 mi.aemeasurable ini fin w
  rw [eq] at fq
  let B := max 0 (∫ x, entropy q (f.initial x) ∂domainMeasure U)
  have hb : 0 ≤ B := le_max_left _ _
  have h : f.Admitted U N q lo hi B := by
    refine ⟨data,mi,ini,fq,nn,grad,le_max_right _ _,?_⟩
    intro v hv
    have e := congrArg Neg.neg (cls v hv)
    simpa only [← Finset.sum_neg_distrib,← mul_neg,neg_sub,neg_zero] using e
  exact ⟨q,hq,cls,z,unique,h.attraction op bd conn lip hq hl hh hb dr hs,
    seeded_essential op bd conn lip hq hl hh hb h hs⟩

end SpatialRDAttractor.Entry.SpatialFlow
