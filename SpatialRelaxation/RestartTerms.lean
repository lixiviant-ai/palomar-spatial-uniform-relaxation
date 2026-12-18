module

public import SpatialRelaxation.RestartBound

/-! Terms of a time-dependent spatial pairing on bounded time cylinders. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff

namespace SpatialRDAttractor.Entry

namespace MovingTest

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {N : Network S E}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ}
    {φ : (S → ℝ) → ℝ} {η : ℝ × (Fin n → ℝ) → ℝ} {lo hi : ℝ}

noncomputable def value (φ : (S → ℝ) → ℝ) (η : ℝ × (Fin n → ℝ) → ℝ)
    (u : ℝ → (Fin n → ℝ) → S → ℝ) (z : ℝ × (Fin n → ℝ)) :=
  η z * φ (u z.1 z.2)

noncomputable def source (N : Network S E) (φ : (S → ℝ) → ℝ) (η : ℝ × (Fin n → ℝ) → ℝ)
    (u : ℝ → (Fin n → ℝ) → S → ℝ) (p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ)
    (A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ) (z : ℝ × (Fin n → ℝ)) :=
  η z * rate N φ (u z.1 z.2) (p z.1 z.2) (A z.1 z.2) -
    ∑ k, fderiv ℝ η z (0, Pi.single k 1) * fderiv ℝ φ (u z.1 z.2)
      (diffusion (A z.1 z.2) (gradient (u z.1 z.2) (p z.1 z.2)) k)

noncomputable def transport (φ : (S → ℝ) → ℝ) (η : ℝ × (Fin n → ℝ) → ℝ)
    (u : ℝ → (Fin n → ℝ) → S → ℝ) (b : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (z : ℝ × (Fin n → ℝ)) :=
  (fderiv ℝ η z (1,0) + fderiv ℝ η z (0,b z.1 z.2)) * φ (u z.1 z.2)

noncomputable def avg (μ : Measure (Fin n → ℝ)) (F : ℝ × (Fin n → ℝ) → ℝ) (t : ℝ) :=
  ∫ x, F (t,x) ∂μ

theorem integrable (h : AverageData μ N A b u₀ u p lo hi)
    (mb : Measurable (Function.uncurry b))
    (bb : ∀ T > (0:ℝ), ∃ L : ℝ, ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod μ, ‖b z.1 z.2‖ ≤ L)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ))
    (s : ContDiff ℝ ∞ η) (k : HasCompactSupport η)
    (T : ℝ) (tp : 0 < T) :
    let m := (volume.restrict (Ioc 0 T)).prod μ
    Integrable (value φ η u) m ∧ Integrable (source N φ η u p A) m ∧
      Integrable (transport φ η u b) m := by
  intro m
  obtain ⟨C,hC⟩ := bound_compact_derivative sm kg
  have i : Integrable (fun z => φ (u z.1 z.2)) m :=
    (integrable_const C).mono' (sm.continuous.measurable.comp h.mu).aestronglyMeasurable
      (Eventually.of_forall fun _ => hC _)
  obtain ⟨D,hD⟩ := k.exists_bound_of_continuous s.continuous
  have dc := s.continuous_fderiv (by simp)
  obtain ⟨P,hP⟩ := (k.fderiv ℝ).exists_bound_of_continuous dc
  have bd : ∀ᵐ z ∂m, ‖η z‖ ≤ D := Eventually.of_forall hD
  have dv (v : ℝ × (Fin n → ℝ)) : ∀ᵐ z ∂m, ‖fderiv ℝ η z v‖ ≤ P * ‖v‖ :=
    Eventually.of_forall fun z => ((fderiv ℝ η z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hP z) (norm_nonneg _))
  have r := integrable_rate N h.mu h.mp h.ma (h.ell T tp) (h.energy T tp) sm kg
  refine ⟨i.bdd_mul s.continuous.aestronglyMeasurable bd,
    (r.bdd_mul s.continuous.aestronglyMeasurable bd).sub ?_,?_⟩
  · refine integrable_finsetSum _ fun j _ =>
      (h.integrable_diffusion sm kg T tp j).bdd_mul
        (dc.clm_apply continuous_const).aestronglyMeasurable (dv _)
  obtain ⟨L,hL⟩ := bb T tp
  have c : Continuous (fun z : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
      fderiv ℝ η z.1 (0,z.2)) :=
    (dc.comp continuous_fst).clm_apply (continuous_const.prodMk continuous_snd)
  refine i.bdd_mul (c := P * ‖((1,0) : ℝ × (Fin n → ℝ))‖ + |P| * |L|)
    (((dc.clm_apply continuous_const).measurable.add
      (c.measurable.comp (measurable_id.prodMk mb))).aestronglyMeasurable) ?_
  filter_upwards [hL,dv (1,0)] with z l h'
  refine (norm_add_le _ _).trans (add_le_add h' (((fderiv ℝ η z).le_opNorm _).trans
    (mul_le_mul ((hP z).trans (le_abs_self _)) ?_ (norm_nonneg _) (abs_nonneg _))))
  rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
  exact l.trans (le_abs_self _)

end MovingTest
end SpatialRDAttractor.Entry

