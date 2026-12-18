module

public import SpatialRelaxation.ClassicalGreenAdmitted

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {r d : S → ℝ} {lo hi : ℝ} {u V : ℝ → (Fin n → ℝ) → S → ℝ}

theorem ClassicalGreen.seeded (h : ClassicalGreen U N d u V)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (init : ∀ x ∈ closure U, ∀ i, 0 < u 0 x i) :
    N.Seeded (fun i => ∫ x, u 0 x i ∂domainMeasure U) := by
  let _ := domainProbability op bd ne
  intro Z hz
  refine Finset.sum_pos (fun i _ => ?_) hz.1
  have ci : Continuous (fun x => u 0 x i) := (continuous_apply i).comp (h.cx 0).continuous
  obtain ⟨y,hy,m⟩ := bd.isCompact_closure.exists_isMinOn ne.closure ci.continuousOn
  exact (init y hy i).trans_le (by
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono_ae (integrable_const (u 0 y i)) (green_integrable op bd ci)
        ((domainSupport op).mono fun _ hx => m (subset_closure hx)))

/-- Ordinary-time convergence for the original classical trajectory.
The balance witness may lie outside the initial compatibility class.
Only finite-cylinder regularity, with no global range bound, is needed. -/
theorem classical_green_attraction (h : ClassicalGreen U N d u V)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hr : N.Balanced r)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi)
    (init : ∀ x ∈ closure U, ∀ i, 0 < u 0 x i) :
    let m := fun i => ∫ x, u 0 x i ∂domainMeasure U
    ∃ q, N.Balanced q ∧ N.SameClass q m ∧ N.field q = 0 ∧
      (∀ y, (∀ i, 0 < y i) → N.SameClass y m → N.field y = 0 → y = q) ∧
      (∃ B : ℝ, 0 ≤ B ∧ (greenFlow d u).Admitted U N q lo hi B) ∧
      Tendsto (fun t => ∫ x, entropy q (u t x) ∂domainMeasure U) atTop (𝓝 0) ∧
      Tendsto (fun t => ∑ i, ∫ x, |u t x i - q i| ∂domainMeasure U) atTop (𝓝 0) := by
  intro m
  have hs := h.seeded op bd conn.nonempty init
  have nn (i) : 0 ≤ m i := integral_nonneg_of_ae
    ((domainSupport op).mono fun x hx => (init x (subset_closure hx) i).le)
  obtain ⟨q,hq,cls,eq,uniq⟩ := N.seededEquilibrium hr nn hs
  have cq : N.SameClass m q := by
    intro w hw
    have e := congrArg Neg.neg (cls w hw)
    simpa only [← Finset.sum_neg_distrib,← mul_neg,neg_sub,neg_zero] using e
  obtain ⟨B,hb,adm⟩ := h.admitted op bd conn.nonempty hq hl lh hd init cq
  have dr : (greenFlow d u).DriftBound U :=
    ⟨measurable_const,fun _ _ => ⟨0,ae_of_all _ fun _ => (norm_zero).le⟩⟩
  obtain ⟨v,_,unique,en,l1⟩ := adm.attraction op bd conn lip hq hl (hl.trans_le lh) hb dr hs
  obtain ⟨w,rep,hv⟩ := h.represents op bd conn.nonempty
  have val (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ x ∂domainMeasure U, ∀ i, v i t x = u t x i :=
    ae_all_iff.mpr fun i => by rw [unique w rep i t ht]; exact hv i t
  refine ⟨q,hq,cls,eq,uniq,⟨B,hb,adm⟩,en.congr' ?_,l1.congr' ?_⟩
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact integral_congr_ae ((val t ht).mono fun _ e => congrArg (entropy q) (funext e))
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [val t ht] with x hx
  rw [hx i]

end SpatialRDAttractor.Entry
