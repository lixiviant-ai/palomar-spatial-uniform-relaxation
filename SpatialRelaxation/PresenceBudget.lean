module

public import SpatialRelaxation.PresenceCorrected
public import SpatialRelaxation.PresenceVanish
public import SpatialRelaxation.PresenceMean
public import SpatialRelaxation.Restart

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {lo hi : ℝ}

/-- The corrected rate integrates to the gain in occupied volume in the
limit. At a zero concentration its production part has a diverging weight. -/
theorem PresenceFamily.budget (w : PresenceFamily N n hi i)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {s t : X → S → ℝ} {z : Y → S → ℝ} {p : Y → Fin n → S → ℝ}
    {A : Y → S → Fin n → Fin n → ℝ}
    (ms : Measurable s) (mt : Measurable t)
    (ns : ∀ᵐ x ∂μ, ∀ k, 0 ≤ s x k) (nt : ∀ᵐ x ∂μ, ∀ k, 0 ≤ t x k)
    (mz : Measurable z) (mp : Measurable p) (ma : Measurable A)
    (ell : ∀ᵐ y ∂ν, Elliptic lo hi (A y)) (energy : Integrable (fun y => ‖p y‖^2) ν)
    (nn : ∀ᵐ y ∂ν, ∀ k, 0 ≤ z y k)
    (eq : ∀ j, (∫ x, w.g j (t x) ∂μ) = (∫ x, w.g j (s x) ∂μ) +
      ∫ y, rate N (w.g j) (z y) (p y) (A y) ∂ν) :
    presenceMean μ s i ≤ presenceMean μ t i ∧
    (∀ᵐ y ∂ν, z y i = 0 → N.production (z y) i = 0) ∧
    (∀ j, Integrable (fun y => w.corrected lo j (z y) (p y) (A y)) ν) ∧
    Tendsto (fun j => ∫ y, w.corrected lo j (z y) (p y) (A y) ∂ν) atTop
      (𝓝 (presenceMean μ t i - presenceMean μ s i)) := by
  have h (v : X → S → ℝ) (mv : Measurable v) (nv : ∀ᵐ x ∂μ, ∀ k, 0 ≤ v x k) :=
    presenceMean_limit i mv nv w.sg (fun j x hx => (w.agree j x hx).2.2.2)
      (fun x hx => (w.limits x hx).2)
  have lim : Tendsto (fun j => ∫ y, rate N (w.g j) (z y) (p y) (A y) ∂ν) atTop
      (𝓝 (presenceMean μ t i - presenceMean μ s i)) := by
    apply ((h t mt nt).sub (h s ms ns)).congr'
    filter_upwards with j
    rw [eq j,add_sub_cancel_left]
  have hr (j) := integrable_rate N mz mp ma ell energy (w.sg j)
    (HasCompactSupport.fderiv ℝ (w.kg j))
  obtain ⟨ha,hb⟩ := presence_coefficients (L := fun j => logLevel (w.K j) (w.δ j))
    w.top w.D lo hi w.C n w.mpos w.cost
  obtain ⟨int,conv⟩ := presence_integral hr energy ha hb lim
  have pos (j) : ∀ᵐ y ∂ν, 0 ≤ w.corrected lo j (z y) (p y) (A y) := by
    filter_upwards [nn,ell] with y hy he
    exact (w.lower j hy (p y) he).1
  refine ⟨sub_nonneg.mp (ge_of_tendsto conv (Eventually.of_forall fun j =>
    integral_nonneg_of_ae (pos j))),?_,int,conv⟩
  refine presence_vanish (y := fun y => z y i) (P := fun y => N.production (z y) i)
    int pos conv ?_
  filter_upwards [nn,ell] with y hy he hzero
  refine ⟨N.production_nonneg hy i,?_⟩
  filter_upwards [w.exhaust _ hy] with j hj
  exact (w.lower j hy (p y) he).2.1 hzero hj

end SpatialRDAttractor.Entry
