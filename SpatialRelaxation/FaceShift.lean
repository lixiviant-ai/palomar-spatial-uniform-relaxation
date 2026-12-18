module

public import SpatialRelaxation.Restart
public import SpatialRelaxation.SobolevZero

@[expose] public section

open MeasureTheory Filter Set Real Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E F : Type*} [Fintype S] [Fintype E] [Fintype F]
    {N : Network S E} {R : Network S F}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ} {lo hi : ℝ}

/-- Translation along dormant coordinates preserves the spatial test identity.
The derivative of a translated test still has compact support. -/
theorem WeakIdentity.translate {μ : Measure (Fin n → ℝ)}
    (h : WeakIdentity μ N A b u₀ u p) (c : S → ℝ)
    (eq : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ᵐ x ∂μ,
      R.field (u t x + c) = N.field (u t x) ∧
      gradient (u t x + c) (p t x) = gradient (u t x) (p t x)) :
    WeakIdentity μ R A b (fun x => u₀ x + c) (fun t x => u t x + c) p := by
  intro φ sm kg T tp η se ke off
  let ψ := fun z => φ (z+c)
  have ds : fderiv ℝ ψ = fun z => fderiv ℝ φ (z+c) :=
    funext fun _ => fderiv_comp_add_right c
  have sp : ContDiff ℝ ∞ ψ := sm.comp (contDiff_id.add contDiff_const)
  have kp : HasCompactSupport (fderiv ℝ ψ) := by
    rw [ds]
    exact kg.comp_homeomorph (Homeomorph.addRight c)
  refine Eq.trans ?_ (h ψ sp kp T tp η se ke off)
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le tp.le]
  filter_upwards [ae_mono (Measure.restrict_mono_set _ Ioc_subset_Ioi_self) eq] with t ht
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  simp only [rate,ds,fderiv_comp_add_right,hx.1,hx.2]

/-- A dormant component has zero weak gradient. Adding a constant there
preserves the same gradient witness even for the square root variables. -/
theorem face_translate (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (h : AverageData (domainMeasure U) N A b u₀ u p lo hi)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) u p)
    (c : S → ℝ)
    (eq : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ᵐ x ∂domainMeasure U,
      R.field (u t x + c) = N.field (u t x) ∧ ∀ i, c i ≠ 0 → u t x i = 0) :
    AverageData (domainMeasure U) R A b (fun x => u₀ x + c) (fun t x => u t x + c) p lo hi ∧
    RootGradientLaw (SobolevGradient (domainMeasure U)) (fun t x => u t x + c) p := by
  let _ := domainProbability op bd ne
  have zero (t) (g : ∀ i, SobolevGradient (domainMeasure U)
      (fun x => √(u t x i)) (fun x k => p t x k i)) :
      ∀ᵐ x ∂domainMeasure U, ∀ i k, u t x i = 0 → p t x k i = 0 := by
    have m : Measurable (u t) := h.mu.comp (measurable_const.prodMk measurable_id)
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => ?_
    filter_upwards [(g i).zeroSet op bd ne ((measurable_pi_iff.mp m i).sqrt) k] with x hx
    intro e
    exact hx (by simp [e])
  refine ⟨⟨h.weak.translate c ?_,h.bounded,h.mu.add measurable_const,h.mp,h.ma,h.ell,h.energy⟩,?_⟩
  · filter_upwards [grad,eq] with t g e
    filter_upwards [zero t g,e] with x z a
    refine ⟨a.1,funext fun k => funext fun i => ?_⟩
    by_cases hc : c i = 0
    · simp [gradient,hc]
    simp [gradient,z i k (a.2 i hc)]
  filter_upwards [grad,eq] with t g e
  intro i
  by_cases hc : c i = 0
  · simpa only [Pi.add_apply,hc,add_zero] using g i
  have val : (fun x => √((u t x + c) i)) =ᵐ[domainMeasure U] fun _ => √(c i) := by
    filter_upwards [e] with x a
    simp [a.2 i hc]
  refine ⟨(memLp_congr_ae val).mpr (memLp_const _),(g i).2.1,fun _ _ => √(c i),fun _ => contDiff_const,
    fun _ => memLp_const _,?_,?_,?_⟩
  · intro j k
    simp [coordGradient]
  · convert tendsto_const_nhds (x := (0:ℝ)) using 1
    funext j
    apply integral_eq_zero_of_ae
    filter_upwards [val] with x a
    exact show _ ^ (2:ℕ) = (0:ℝ) from by rw [a,sub_self]; norm_num
  convert tendsto_const_nhds (x := (0:ℝ)) using 1
  funext j
  apply integral_eq_zero_of_ae
  filter_upwards [zero t g,e] with x z a
  simp [coordGradient,fun k => z i k (a.2 i hc)]

end SpatialRDAttractor.Entry

