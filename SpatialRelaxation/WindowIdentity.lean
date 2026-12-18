module

public import SpatialRelaxation.WindowTrack
public import SpatialRelaxation.WindowEnergy

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {lo hi : ℝ}

variable {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ]
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ}

variable {q : S → ℝ} {B F P T : ℝ}
    {w : ∀ i, PresenceFamily N n hi i}
    {v : ℝ → (Fin n → ℝ) → S → ℝ} {R : Set ℝ}

/-- A single regular set for all diagonal tests and energy bounds.
The trace is used at both endpoints and off the null time slice at zero. -/
structure WindowIdentity (μ : Measure (Fin n → ℝ)) (q : S → ℝ)
    (w : ∀ i, PresenceFamily N n hi i) (lo B F : ℝ)
    (A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ)
    (p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ)
    (v : ℝ → (Fin n → ℝ) → S → ℝ) (R : Set ℝ) : Prop where
  zero : 0 ∈ R
  full : ∀ᵐ t : ℝ, 0 ≤ t → t ∈ R
  nonneg : ∀ t ∈ R, 0 ≤ t
  meas : Measurable (Function.uncurry v)
  mp : Measurable (Function.uncurry p)
  ma : Measurable (Function.uncurry A)
  nn : ∀ t ∈ R, ∀ᵐ x ∂μ, ∀ i, 0 ≤ v t x i
  entropy_bound : ∀ t ∈ R, Integrable (fun x => entropy q (v t x)) μ ∧
    (∫ x, entropy q (v t x) ∂μ) ≤ B
  grad : RootGradientLaw (SobolevGradient μ) v p
  interval : ∀ a ∈ R, ∀ t ∈ R, a ≤ t →
    let ν := (volume.restrict (Ioc a t)).prod μ
    (∀ᵐ y ∂ν, Elliptic lo hi (A y.1 y.2)) ∧
    Integrable (fun y => ‖p y.1 y.2‖^2) ν ∧ (∫ y, ‖p y.1 y.2‖^2 ∂ν) ≤ F ∧
    ∀ i j, (∫ x, (w i).g j (v t x) ∂μ) = (∫ x, (w i).g j (v a x) ∂μ) +
      ∫ y, rate N ((w i).g j) (v y.1 y.2) (p y.1 y.2) (A y.1 y.2) ∂ν

theorem windowIdentity {U : Set (Fin n → ℝ)} (op : IsOpen U)
    (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (h : AverageData (domainMeasure U) N A b u₀ u p lo hi)
    (hq : N.Balanced q) (hh : 0 < hi)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u₀ x i)
    (fin : Integrable (fun x => entropy q (u₀ x)) (domainMeasure U))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u t x i)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) u p)
    (hl : 0 < lo) (hb : 0 ≤ B)
    (initial : (∫ x, entropy q (u₀ x) ∂domainMeasure U) ≤ B)
    (w : ∀ i, PresenceFamily N n hi i) :
    ∃ R, WindowIdentity (domainMeasure U) q w lo B (B/(4*lo)) A p (traceAt u₀ u) R := by
  let μ := domainMeasure U
  let _ := domainProbability op bd ne
  obtain ⟨energy,Q,q₀,qf,qb⟩ := windowEnergy op bd ne h hq hh mi ini fin nn grad hl hb initial
  obtain ⟨D,d₀,df,eq⟩ := h.restart (fun k : S × ℕ => (w k.1).g k.2)
    (fun k => (w k.1).sg k.2) (fun k => (w k.1).kg k.2)
  let v := traceAt u₀ u
  let R := {t : ℝ | t ∈ Q ∧ t ∈ D ∧ 0 ≤ t ∧ ∀ᵐ x ∂μ, ∀ i, 0 ≤ v t x i}
  have base : 0 ∈ R := ⟨q₀,d₀,le_rfl,by simpa [v,traceAt] using ini⟩
  refine ⟨R,base,?_,fun _ ht => ht.2.2.1,?_,h.mp,h.ma,fun _ ht => ht.2.2.2,
    fun t ht => qb t ht.1,?_,?_⟩
  · filter_upwards [qf,df,nn] with t ht hd hn tp
    by_cases e : t = 0
    · exact e.symm ▸ base
    exact ⟨ht tp,hd tp,tp,by simpa [v,traceAt,e] using hn tp⟩
  · have e : Function.uncurry v = fun y : ℝ × (Fin n → ℝ) =>
        if y.1 = 0 then u₀ y.2 else u y.1 y.2 := by
      funext y
      simp only [Function.uncurry,v,traceAt]
      split <;> rfl
    rw [e]
    exact (mi.comp measurable_snd).ite (measurableSet_eq_fun measurable_fst measurable_const) h.mu
  · filter_upwards [grad,ae_restrict_mem measurableSet_Ioi] with t ht hm
    simpa [traceAt,(show 0 < t from hm).ne'] using ht
  intro a ha t ht hat
  have hp : 0 < t+1 := ht.2.2.1.trans_lt (lt_add_one _)
  have sub : (volume.restrict (Ioc a t)).prod μ ≤ (volume.restrict (Ioc 0 (t+1))).prod μ :=
    Measure.prod_mono (Measure.restrict_mono
      (Ioc_subset_Ioc ha.2.2.1 (lt_add_one t).le) le_rfl) le_rfl
  refine ⟨ae_mono sub (h.ell _ hp),(h.energy _ hp).mono_measure sub,
    energy a t ha.2.2.1 hat,?_⟩
  intro i j
  refine (eq a ha.2.1 t ht.2.1 hat (i,j)).trans (congrArg (_ + ·) ?_)
  apply integral_congr_ae
  have hm : ∀ᵐ y ∂(volume.restrict (Ioc a t)).prod μ, y.1 ∈ Ioc a t :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hm] with y hy
  rw [traceAt,ite_eq_right (ha.2.2.1.trans_lt hy.1).ne']

end SpatialRDAttractor.Entry

