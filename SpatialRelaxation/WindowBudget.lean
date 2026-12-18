module

public import SpatialRelaxation.WindowErrors
public import SpatialRelaxation.Restart

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {lo hi : ℝ}

namespace PresenceFamily
variable (w : PresenceFamily N n hi i)

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν]

theorem test_integrals {v : X → S → ℝ} (mv : Measurable v)
    (hv : ∀ᵐ x ∂μ, ∀ k, 0 ≤ v x k) (j : ℕ) :
    Integrable (fun x => w.g j (v x)) μ ∧ Integrable (fun x => w.f j (v x)) μ ∧
    0 ≤ (∫ x, w.g j (v x) ∂μ) ∧ (∫ x, w.g j (v x) ∂μ) ≤ 1 ∧
    (∫ x, w.g j (v x) ∂μ) ≤ ∫ x, w.f j (v x) ∂μ := by
  have ig : Integrable (fun x => w.g j (v x)) μ :=
    (integrable_const (1:ℝ)).mono'
      ((w.sg j).continuous.measurable.comp mv).aestronglyMeasurable
      (hv.mono fun x hx => by
        have a := (w.agree j _ hx).2.2.2
        exact (Real.norm_of_nonneg a.1).le.trans a.2)
  have iF : Integrable (fun x => w.f j (v x)) μ :=
    (integrable_const (1:ℝ)).mono'
      ((w.sf j).continuous.measurable.comp mv).aestronglyMeasurable
      (hv.mono fun x hx => by
        have a := (w.agree j _ hx).2.2.1
        exact (Real.norm_of_nonneg a.1).le.trans a.2)
  refine ⟨ig,iF,integral_nonneg_of_ae (hv.mono fun x hx =>
    (w.agree j _ hx).2.2.2.1),?_,integral_mono_ae ig iF ?_⟩
  · simpa using integral_mono_ae ig (integrable_const (1:ℝ))
      (hv.mono fun x hx => (w.agree j _ hx).2.2.2.2)
  filter_upwards [hv] with x hx
  obtain ⟨ef,eg,bf,_⟩ := w.agree j (v x) hx
  have eq : w.g j (v x) = w.X j (v x) * w.f j (v x) := by
    rw [ef.eq_of_nhds,eg.eq_of_nhds,sq,mul_assoc]
  exact eq.le.trans (mul_le_of_le_one_left bf.1 (w.box j _ hx).1.2)

/-- Transfer of an occupied-volume lower bound and two simultaneous
space-time estimates over an arbitrary regular restart interval. -/
theorem window_budget {T F : ℝ} (hl : 0 < lo) (j : ℕ)
    {s t : X → S → ℝ} {z : Y → S → ℝ} {p : Y → Fin n → S → ℝ}
    {A : Y → S → Fin n → Fin n → ℝ}
    (ms : Measurable s) (mt : Measurable t)
    (ns : ∀ᵐ x ∂μ, ∀ k, 0 ≤ s x k) (nt : ∀ᵐ x ∂μ, ∀ k, 0 ≤ t x k)
    (mz : Measurable z) (mp : Measurable p) (ma : Measurable A)
    (ell : ∀ᵐ y ∂ν, Elliptic lo hi (A y)) (en : Integrable (fun y => ‖p y‖^2) ν)
    (nn : ∀ᵐ y ∂ν, ∀ k, 0 ≤ z y k) (len : ν.real univ ≤ T)
    (energy : (∫ y, ‖p y‖^2 ∂ν) ≤ F)
    (eq : (∫ x, w.g j (t x) ∂μ) = (∫ x, w.g j (s x) ∂μ) +
      ∫ y, rate N (w.g j) (z y) (p y) (A y) ∂ν) :
    let R := fun y => w.corrected lo j (z y) (p y) (A y)
    (∫ x, w.g j (s x) ∂μ) - w.driftCost lo T F j ≤ (∫ x, w.g j (t x) ∂μ) ∧
    Integrable R ν ∧ (∀ᵐ y ∂ν, 0 ≤ R y) ∧
    (∫ y, R y ∂ν) ≤ 1 + w.driftCost lo T F j ∧
    ∃ G : Y → ℝ, Integrable G ν ∧
      (∀ᵐ y ∂ν, shellFirst (w.f j) (z y) (gradient (z y) (p y)) ≤ G y) ∧
      (∫ y, G y ∂ν) ≤ w.gradientCost lo T F j := by
  have ir := integrable_rate N mz mp ma ell en (w.sg j) (HasCompactSupport.fderiv ℝ (w.kg j))
  have pos : ∀ᵐ y ∂ν, 0 ≤ w.corrected lo j (z y) (p y) (A y) := by
    filter_upwards [nn,ell] with y hy he
    exact (w.lower j hy (p y) he).1
  obtain ⟨gain,int,cost,gi,gb⟩ := w.window_costs hl j ir en (ae_of_all _ fun _ => sq_nonneg _)
    len energy (w.test_integrals ms ns j).2.2.1 (w.test_integrals mt nt j).2.2.2.1 eq pos
  refine ⟨gain,int,pos,cost,_,gi,?_,gb⟩
  filter_upwards [nn,ell] with y hy he
  exact (w.lower j hy (p y) he).2.2

end PresenceFamily
end SpatialRDAttractor.Entry
