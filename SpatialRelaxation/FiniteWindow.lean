module

public import SpatialRelaxation.WindowTransfer
public import SpatialRelaxation.WindowClosure
public import SpatialRelaxation.WindowPoincare
public import SpatialRelaxation.WindowStar

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {lo hi : ℝ}

/-- Lemma 4.1. A uniform positive lower threshold outside a small set.
The threshold function is chosen before the coefficients and the solution.
One full set of regular times serves all tolerances and finite horizons. -/
theorem finiteWindow {U : Set (Fin n → ℝ)} {q : S → ℝ} {B γ : ℝ}
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi) (hb : 0 ≤ B) (hg : 0 < γ) :
    let μ := domainMeasure U
    ∃ d : ℝ → Ioi (0:ℝ) → ℝ, (∀ T η, 0 < d T η) ∧
    ∀ {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
      {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
      {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
      {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ},
    AverageData μ N A b u₀ u p lo hi →
    Measurable u₀ → (∀ᵐ x ∂μ, ∀ i, 0 ≤ u₀ x i) →
    Integrable (fun x => entropy q (u₀ x)) μ →
    (∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ i, 0 ≤ u t x i) →
    RootGradientLaw (SobolevGradient μ) u p →
    (∫ x, entropy q (u₀ x) ∂μ) ≤ B →
    (∀ Z, N.Siphon Z → γ ≤ ∑ i ∈ Z, ∫ x, u₀ x i ∂μ) →
    ∃ R : Set ℝ, 0 ∈ R ∧ (∀ᵐ t : ℝ, 0 ≤ t → t ∈ R) ∧
      ∀ T η, ∀ t ∈ R, (Fintype.card S:ℝ)+1 ≤ t → t ≤ T →
        ∀ i, μ.real {x | u t x i ≤ d T η} < (η:ℝ) := by
  intro μ
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨P,hP,pc⟩ := window_poincare op bd conn (lip.starCover op bd)
  choose w hw using fun i => presenceFamily_boxes hq n hi i
  choose d hd bound using fun (T : ℝ) (η : Ioi (0:ℝ)) =>
    window_tracks μ (B/(4*lo)) T hq.1 hw hb hl hP hg (show 0 < η.val from η.property)
  refine ⟨d,hd,?_⟩
  intro A b u₀ u p h mi ini fin nn grad initial margin
  obtain ⟨R,hr⟩ := windowIdentity op bd conn.nonempty h hq hh mi ini fin nn grad hl hb initial w
  refine ⟨R,hr.zero,hr.full,?_⟩
  intro T η t ht hnt htt i
  have tp : 0 < t := lt_of_lt_of_le (by positivity) hnt
  have m : ∀ Z, N.Siphon Z → γ ≤ ∑ k ∈ Z, ∫ x, traceAt u₀ u 0 x k ∂μ := by
    simpa only [traceAt,ite_true] using margin
  simpa only [traceAt,ite_eq_right tp.ne'] using
    bound T η (hr.track hl hP pc T) m t ht hnt htt i

end SpatialRDAttractor.Entry
