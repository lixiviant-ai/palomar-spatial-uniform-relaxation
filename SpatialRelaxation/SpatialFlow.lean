module

public import SpatialRelaxation.WindowEnergy
public import SpatialRelaxation.LossSelect
public import SpatialRelaxation.Selection

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ}

/-- Data of one trajectory, allowing the diffusion and drift to change
between members of a family. -/
structure SpatialFlow (S : Type*) (n : ℕ) where
  A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ
  b : ℝ → (Fin n → ℝ) → Fin n → ℝ
  initial : (Fin n → ℝ) → S → ℝ
  u : ℝ → (Fin n → ℝ) → S → ℝ
  p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ

namespace SpatialFlow

variable (f : SpatialFlow S n)

/-- Assumptions on one member of the uniform family, before imposing
any lower bound on the seed margin. -/
structure Admitted (U : Set (Fin n → ℝ)) (N : Network S E) (q : S → ℝ)
    (lo hi B : ℝ) : Prop where
  data : AverageData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi
  mi : Measurable f.initial
  ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.initial x i
  fin : Integrable (fun x => entropy q (f.initial x)) (domainMeasure U)
  nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.u t x i
  grad : RootGradientLaw (SobolevGradient (domainMeasure U)) f.u f.p
  initial_bound : (∫ x, entropy q (f.initial x) ∂domainMeasure U) ≤ B
  cls : N.SameClass (fun i => ∫ x, f.initial x i ∂domainMeasure U) q

noncomputable def energy (U : Set (Fin n → ℝ)) (q : S → ℝ) (t : ℝ) :=
  ∫ x, entropy q (f.u t x) ∂domainMeasure U

noncomputable def loss (U : Set (Fin n → ℝ)) (N : Network S E) (q : S → ℝ) (a t : ℝ) :=
  ∫⁻ y, totalLoss N q (f.u y.1 y.2) (f.p y.1 y.2) (f.A y.1 y.2)
    ∂(volume.restrict (Ioc a t)).prod (domainMeasure U)

structure EnergyTimes (U : Set (Fin n → ℝ)) (N : Network S E) (q : S → ℝ)
    (B : ℝ) (R : Set ℝ) : Prop where
  full : ∀ᵐ t : ℝ, 0 < t → t ∈ R
  positive : ∀ t ∈ R, 0 < t
  nn : ∀ t ∈ R, ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.u t x i
  fin : ∀ t ∈ R, Integrable (fun x => entropy q (f.u t x)) (domainMeasure U)
  bound : ∀ t ∈ R, f.energy U q t ≤ B
  cls : ∀ t ∈ R, N.SameClass (fun i => ∫ x, f.u t x i ∂domainMeasure U) q
  anti : AntitoneOn (f.energy U q) R
  budget : ∀ t : ℝ, 0 ≤ t → f.loss U N q 0 t ≤ ENNReal.ofReal B

variable {f}

theorem Admitted.energyTimes (h : f.Admitted U N q lo hi B)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hq : N.Balanced q) (hh : 0 < hi) (hb : 0 ≤ B) :
    ∃ R, f.EnergyTimes U N q B R := by
  let _ := domainProbability op bd ne
  obtain ⟨D,base,full,integ,loss⟩ :=
    spatialEnergy op bd ne h.data hq hh h.mi h.ini h.fin h.nn h.grad
  let μ := domainMeasure U
  let R := {t : ℝ | t ∈ D ∧ 0 < t ∧ ∀ᵐ x ∂μ, ∀ i, 0 ≤ f.u t x i}
  have start : ENNReal.ofReal (∫ x, entropy q (traceAt f.initial f.u 0 x) ∂μ) ≤
      ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (by simpa [traceAt,μ] using h.initial_bound)
  have fi (t) (ht : t ∈ R) : Integrable (fun x => entropy q (f.u t x)) μ := by
    simpa only [traceAt,ite_eq_right ht.2.1.ne'] using (integ t ht.1).1
  have pos (t) (ht : t ∈ R) : ∀ᵐ x ∂μ, 0 ≤ entropy q (f.u t x) :=
    ht.2.2.mono fun _ hx => Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i)
  have upper (t) (ht : t ∈ R) (a) (ha : a ∈ D) (hat : a ≤ t) :
      ENNReal.ofReal (f.energy U q t) ≤
        ENNReal.ofReal (∫ x, entropy q (traceAt f.initial f.u a x) ∂μ) := by
    unfold energy
    rw [ofReal_integral_eq_lintegral_ofReal (fi t ht) (pos t ht)]
    have h₁ := loss a ha t ht.1 hat
    rw [show traceAt f.initial f.u t = f.u t by simp [traceAt,ht.2.1.ne']] at h₁
    exact (le_add_of_nonneg_right bot_le).trans h₁
  refine ⟨R,?_,fun _ ht => ht.2.1,fun _ ht => ht.2.2,fi,
    fun t ht => (ENNReal.ofReal_le_ofReal_iff hb).mp
      ((upper t ht 0 base ht.2.1.le).trans start),?_,?_,?_⟩
  · filter_upwards [full,h.nn] with t ht hn hp
    exact ⟨ht hp.le,hp,hn hp.le⟩
  · intro t ht
    apply N.classChain _ h.cls
    simpa only [traceAt,ite_eq_right ht.2.1.ne'] using (integ t ht.1).2.2
  · intro a ha t ht hat
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae (pos a ha))).mp
    simpa only [traceAt,ite_eq_right ha.2.1.ne'] using upper t ht a ha.1 hat
  · intro t ht
    obtain ⟨T,hT,reg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      ((Measure.measure_Ioo_pos volume).mpr (lt_add_one t)).ne' (ae_restrict_of_ae full)
    have tp := ht.trans hT.1.le
    have sub : (volume.restrict (Ioc 0 t)).prod μ ≤ (volume.restrict (Ioc 0 T)).prod μ :=
      Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl hT.1.le) le_rfl) le_rfl
    exact (lintegral_mono' sub (le_refl _)).trans
      ((le_add_of_nonneg_left bot_le).trans ((loss 0 base T (reg tp) tp).trans start))

end SpatialFlow
end SpatialRDAttractor.Entry

