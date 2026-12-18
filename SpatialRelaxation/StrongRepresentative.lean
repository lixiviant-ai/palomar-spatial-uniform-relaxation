module

public import SpatialRelaxation.StrongCriterion
public import SpatialRelaxation.StrongPairBudget
public import SpatialRelaxation.StrongProbes

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff

namespace SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ} {f : SpatialFlow S n}

/-- Only local boundedness and measurability of the transport are used
to construct the continuous trace from the weak identity. -/
def DriftBound (f : SpatialFlow S n) (U : Set (Fin n → ℝ)) : Prop :=
  Measurable (Function.uncurry f.b) ∧
    ∀ T > (0:ℝ), ∃ L : ℝ, ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod (domainMeasure U),
      ‖f.b z.1 z.2‖ ≤ L

/-- A compact concentration test has an L¹-continuous representative,
obtained from its square and countably many spatial probes. -/
theorem raw_strong_compact [IsProbabilityMeasure (domainMeasure U)]
    (data : AverageData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi)
    (mi : Measurable f.initial)
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ k, 0 ≤ f.u t x k)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) f.u f.p)
    (op : IsOpen U) (bd : Bornology.IsBounded U)
    (dr : f.DriftBound U) (φ : (S → ℝ) → ℝ) (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    ∃ w : ℝ → Lp ℝ 1 (domainMeasure U), Continuous w ∧
      (⇑(w 0) =ᵐ[domainMeasure U] fun x => φ (f.initial x)) ∧
      ∀ᵐ t : ℝ, 0 < t → ⇑(w t) =ᵐ[domainMeasure U] fun x => φ (f.u t x) := by
  let μ := domainMeasure U
  let v := fun (t : ℝ) x => φ (traceAt f.initial f.u t x)
  have z : v 0 = fun x => φ (f.initial x) := by simp [v,traceAt]
  have e (t : ℝ) (p : 0 < t) : v t = fun x => φ (f.u t x) := by simp [v,traceAt,p.ne']
  obtain ⟨D,d⟩ := kg.exists_bound_of_continuous sm.continuous
  have mem (t) : MemLp (v t) 2 μ := by
    have m : Measurable (traceAt f.initial f.u t) := by
      unfold traceAt
      split
      · exact mi
      exact data.mu.comp (measurable_const.prodMk measurable_id)
    exact MemLp.of_bound (sm.continuous.measurable.comp m).aestronglyMeasurable D
      (Eventually.of_forall fun _ => d _)
  let Φ := fun y => φ y ^ 2
  have cs : ContDiff ℝ ∞ Φ := sm.pow 2
  have ks : HasCompactSupport Φ := by simp only [Φ,sq]; exact kg.mul_right (f' := φ)
  let R := fun t => ∫ x, rate N Φ (f.u t x) (f.p t x) (f.A t x) ∂μ
  have ir : LocalTimeIntegral R := fun T tp =>
    (integrable_rate N data.mu data.mp data.ma (data.ell T tp)
      (data.energy T tp) cs (ks.fderiv ℝ)).integral_prod_left
  obtain ⟨_,sqLaw⟩ := data.weak.endpoints bd (domainSupport op) data.mu data.mp
    data.ma data.ell data.energy cs ks
  obtain ⟨M,mp,P,pp,ip,J,cj,tests,app⟩ := raw_strong_probes (f := f) data nn grad op bd φ sm kg
  obtain ⟨L,lp,il,pair⟩ := data.pair_budget sm kg dr.1 dr.2 mp
  let cost := fun ψ => ∫ x, ∑ i, (coordGradient ψ x i)^2 ∂μ
  have mj (g) (j : g ∈ J) : MemLp g 2 μ := MemLp.of_bound
    (tests _ j).1.continuous.measurable.aestronglyMeasurable M
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).le.trans ((tests _ j).2.2 x))
  suffices ∃ w : ℝ → Lp ℝ 1 μ, Continuous w ∧ ⇑(w 0) =ᵐ[μ] v 0 ∧
      ∀ᵐ t : ℝ, 0 < t → ⇑(w t) =ᵐ[μ] v t by
    obtain ⟨w,cw,iw,ew⟩ := this
    refine ⟨w,cw,by rw [← z]; exact iw,?_⟩
    filter_upwards [ew] with t ht p
    rw [← e t p]
    exact ht p
  refine strong_criterion v mem cj mj ir ip il pp lp ?_ cost ?_ ?_
  · filter_upwards [sqLaw] with t ht p
    rw [e t p,z,primitive,zero_add]
    exact ht p.le
  · filter_upwards [app] with t ht p
    rw [e t p]
    exact ht p
  intro g j
  obtain ⟨V,iv,dom,eq⟩ := pair g (tests g j).1 (tests g j).2.1 (tests g j).2.2
  refine ⟨V,iv,dom,?_⟩
  filter_upwards [eq] with t ht p
  rw [e t p,z]
  exact ht p

theorem Admitted.strong_compact [IsProbabilityMeasure (domainMeasure U)]
    (h : f.Admitted U N q lo hi B) (op : IsOpen U) (bd : Bornology.IsBounded U)
    (dr : f.DriftBound U) (φ : (S → ℝ) → ℝ) (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    ∃ w : ℝ → Lp ℝ 1 (domainMeasure U), Continuous w ∧
      (⇑(w 0) =ᵐ[domainMeasure U] fun x => φ (f.initial x)) ∧
      ∀ᵐ t : ℝ, 0 < t → ⇑(w t) =ᵐ[domainMeasure U] fun x => φ (f.u t x) :=
  raw_strong_compact (f := f) h.data h.mi h.nn h.grad op bd dr φ sm kg

def Represents (f : SpatialFlow S n) (U : Set (Fin n → ℝ))
    (v : S → ℝ → Lp ℝ 1 (domainMeasure U)) : Prop :=
  ∀ i, Continuous (v i) ∧ (⇑(v i 0) =ᵐ[domainMeasure U] fun x => f.initial x i) ∧
    ∀ᵐ t : ℝ, 0 < t → ⇑(v i t) =ᵐ[domainMeasure U] fun x => f.u t x i

/-- The reference equilibrium need not belong to the class of the initial
mean. The initial entropy itself supplies the uniform truncation bound. -/
theorem raw_representative (data : AverageData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi)
    (mi : Measurable f.initial)
    (ini : ∀ᵐ x ∂domainMeasure U, ∀ k, 0 ≤ f.initial x k)
    (fin : Integrable (fun x => entropy q (f.initial x)) (domainMeasure U))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ k, 0 ≤ f.u t x k)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) f.u f.p)
    (dr : f.DriftBound U) (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (hq : N.Balanced q) (hh : 0 < hi) :
    ∃ v, f.Represents U v := by
  let _ := domainProbability op bd conn.nonempty
  have hb : 0 ≤ ∫ x, entropy q (f.initial x) ∂domainMeasure U :=
    integral_nonneg_of_ae (ini.mono fun _ hx =>
      Finset.sum_nonneg fun k _ => rel_nonneg (hx k) (hq.1 k))
  choose v hv using raw_continuous_species (f := f) data mi ini fin nn grad le_rfl
    op bd conn hq hh hb (raw_strong_compact (f := f) data mi nn grad op bd dr)
  exact ⟨v,hv⟩

theorem Admitted.representative (h : f.Admitted U N q lo hi B)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (hq : N.Balanced q) (hh : 0 < hi) (hb : 0 ≤ B) (dr : f.DriftBound U) :
    ∃ v, f.Represents U v := by
  let _ := domainProbability op bd conn.nonempty
  choose v hv using h.continuous_species op bd conn hq hh hb (h.strong_compact op bd dr)
  exact ⟨v,hv⟩

end SpatialRDAttractor.Entry.SpatialFlow
