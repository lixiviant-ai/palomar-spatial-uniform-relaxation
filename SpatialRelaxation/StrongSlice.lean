module

public import SpatialRelaxation.StrongSmooth
public import SpatialRelaxation.RootVarianceCore
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S : Type*} [Fintype S]

private theorem squareTestCompact {φ : (S → ℝ) → ℝ} (kg : HasCompactSupport φ) :
    HasCompactSupport (fun z : S → ℝ => φ (fun i => z i ^ 2)) := by
  obtain ⟨R,hR⟩ := kg.isBounded.subset_closedBall 0
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (√R))
  intro z hz
  have hh : ‖(fun i => z i ^ 2)‖ ≤ R :=
    mem_closedBall_zero_iff.mp (hR (subset_tsupport φ hz))
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
  intro i
  apply le_sqrt_of_sq_le
  rw [Real.norm_eq_abs,sq_abs]
  exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
    ((norm_le_pi_norm (fun i => z i ^ 2) i).trans hh))

private theorem normSqSum (a : S → ℝ) : ‖a‖^2 ≤ ∑ i, (a i)^2 := by
  have pos : 0 ≤ ∑ i, (a i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : ‖a‖ ≤ √(∑ i, (a i)^2) := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).mpr fun i => ?_
    apply le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs]
    exact Finset.single_le_sum (f := fun j => (a j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (sq_sqrt pos)

private theorem shiftedSq {r s t : ℝ} (h : |r-s| ≤ t) :
    r^2 ≤ 2*t^2 + 2*s^2 := by
  have sq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at sq
  nlinarith only [sq,sq_nonneg (r-2*s)]

set_option maxHeartbeats 800000 in
/-- Compact smooth spatial approximations to a bounded concentration test.
The constants depend on the test and dimensions, uniformly in the profile
and its square-root gradient. -/
theorem strongSlice (φ : (S → ℝ) → ℝ) (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    ∃ M ≥ (0:ℝ), ∃ C ≥ (0:ℝ), ∀ {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
      {u : (Fin n → ℝ) → S → ℝ} {p : (Fin n → ℝ) → Fin n → S → ℝ},
      IsOpen U → Bornology.IsBounded U → Measurable u →
      (∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i) →
      (∀ i, SobolevGradient (domainMeasure U) (fun x => √(u x i)) (fun x k => p x k i)) →
      ∃ g : ℕ → (Fin n → ℝ) → ℝ, (∀ j, ContDiff ℝ ∞ (g j)) ∧
        (∀ j, HasCompactSupport (g j)) ∧ (∀ j x, |g j x| ≤ M) ∧
        Tendsto (fun j => ∫ x, (φ (u x) - g j x)^2 ∂domainMeasure U) atTop (𝓝 0) ∧
        ∀ᶠ j in atTop, (∫ x, ∑ k, (coordGradient (g j) x k)^2 ∂domainMeasure U) ≤
          C * (1 + ∫ x, ‖p x‖^2 ∂domainMeasure U) := by
  let F := fun z : S → ℝ => φ (fun i => z i ^ 2)
  have first : ContDiff ℝ 1 φ := sm.of_le (by simp)
  have sf : ContDiff ℝ 1 F := first.comp
    (contDiff_pi.mpr fun i => (contDiff_apply ℝ (fun _ : S => ℝ) i).pow 2)
  obtain ⟨M,bm⟩ := kg.exists_bound_of_continuous sm.continuous
  have mp : 0 ≤ M := (norm_nonneg _).trans (bm 0)
  obtain ⟨K,bk⟩ := ((squareTestCompact kg).fderiv ℝ).exists_bound_of_continuous
    (sf.continuous_fderiv one_ne_zero)
  let d := (n:ℝ) * Fintype.card S
  have dp : 0 ≤ d := by unfold d; positivity
  refine ⟨3*M,by positivity,2*n+4*K^2*(1+d),by positivity,?_⟩
  intro U prob u p op bd _ nn hg
  let μ := domainMeasure U
  let v := fun x i => √(u x i)
  choose w sw iw dw val der using fun i => (hg i).2.2
  let V := fun j x i => w i j x
  let P := fun j x k i => coordGradient (w i j) x k
  have sv (j) : ContDiff ℝ 1 (V j) := contDiff_pi.mpr fun i => sw i j
  let ε := fun j : ℕ => 1/((j:ℝ)+1)
  choose g smooth comp bound near using fun j =>
    strongSmooth bd (sf.comp (sv j)) (M := M)
      (fun x => (Real.norm_eq_abs _).symm.le.trans (bm _)) (show 0 < ε j by unfold ε; positivity)
  refine ⟨g,smooth,comp,bound,?_,?_⟩
  · let E := fun j x => ∑ i, (v x i - V j x i)^2
    have iv (j i) : Integrable (fun x => (v x i - V j x i)^2) μ :=
      ((hg i).1.sub (iw i j)).integrable_sq
    have ie (j) : Integrable (E j) μ := integrable_finsetSum _ (fun i _ => iv j i)
    have lim : Tendsto (fun j => ∫ x, E j x ∂μ) atTop (𝓝 0) := by
      have h := tendsto_finsetSum Finset.univ fun i _ => val i
      rw [Finset.sum_const_zero] at h
      apply h.congr'
      filter_upwards with j
      exact (integral_finsetSum Finset.univ (fun i _ => iv j i)).symm
    have te : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have tl := ((te.pow 2).const_mul 2).add (lim.const_mul (2*K^2))
    norm_num at tl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tl
      (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
    intro j
    have ic : Integrable (fun _ => 2*(ε j)^2) μ := integrable_const _
    have ib := (ie j).const_mul (2*K^2)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
      (ic.add ib) ?_).trans_eq ?_
    · filter_upwards [nn,domainSupport op] with x hx xu
      have eq : φ (u x) = F (v x) := congrArg φ (funext fun i => (sq_sqrt (hx i)).symm)
      have close : |(φ (u x)-g j x) - (F (v x)-F (V j x))| ≤ ε j := by
        rw [eq, sub_sub_sub_cancel_left, abs_sub_comm]
        exact (near j x xu).1
      have lip := (convex_univ (𝕜 := ℝ) (E := S → ℝ)).norm_image_sub_le_of_norm_fderiv_le
        (fun x _ => sf.differentiable one_ne_zero x) (fun x _ => bk x)
        (mem_univ (V j x)) (mem_univ (v x))
      have q := pow_le_pow_left₀ (norm_nonneg _) lip 2
      rw [Real.norm_eq_abs,sq_abs,mul_pow] at q
      have b : (F (v x) - F (V j x))^2 ≤ K^2 * E j x :=
        q.trans (mul_le_mul_of_nonneg_left (normSqSum _) (sq_nonneg _))
      change _ ≤ 2*(ε j)^2 + 2*K^2 * E j x
      exact (shiftedSq close).trans (by linarith only [b])
    · rw [integral_add' ic ib,integral_const,probReal_univ,one_smul,integral_const_mul]
  · let E := fun j x => ∑ i, ∑ k, (P j x k i - p x k i)^2
    have idiff (j i) : Integrable (fun x => ∑ k, (P j x k i - p x k i)^2) μ :=
      integrable_finsetSum _ fun k _ => ((dw i j k).sub ((hg i).2.1 k)).integrable_sq
    have ie (j) : Integrable (E j) μ := integrable_finsetSum _ fun i _ => idiff j i
    have lim : Tendsto (fun j => ∫ x, E j x ∂μ) atTop (𝓝 0) := by
      have h := tendsto_finsetSum Finset.univ fun i _ => der i
      rw [Finset.sum_const_zero] at h
      apply h.congr'
      filter_upwards with j
      exact (integral_finsetSum Finset.univ (fun i _ => idiff j i)).symm
    have pm : MemLp p 2 μ := MemLp.of_eval fun k => MemLp.of_eval fun i => (hg i).2.1 k
    have ip := (memLp_two_iff_integrable_sq_norm pm.aestronglyMeasurable).mp pm
    filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one)] with j small
    have ic : Integrable (fun _ => 2*(n:ℝ)) μ := integrable_const _
    have ib := (ie j).const_mul (4*K^2)
    have ia := ip.const_mul (4*K^2*d)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) ((ic.add ib).add ia) ?_).trans ?_
    · filter_upwards [domainSupport op] with x xu
      have chain (k) : coordGradient (F ∘ V j) x k = fderiv ℝ F (V j x) (P j x k) := by
        unfold coordGradient
        rw [fderiv_comp x (sf.differentiable one_ne_zero _) ((sv j).differentiable one_ne_zero _)]
        have hw : fderiv ℝ (V j) x (Pi.single k 1) = P j x k := by
          unfold V
          rw [fderiv_pi (fun i => (sw i j).differentiable one_ne_zero x)]
          rfl
        rw [ContinuousLinearMap.comp_apply,hw]
      have e1 : ε j ≤ 1 := div_le_self zero_le_one (by simp)
      have point (k) : (coordGradient (g j) x k)^2 ≤ 2 +
          4*K^2*(∑ i, (P j x k i-p x k i)^2) + 4*K^2*((Fintype.card S:ℝ)*‖p x‖^2) := by
        have a := shiftedSq (((near j x xu).2 k).trans e1)
        rw [chain] at a
        have b := (fderiv ℝ F (V j x)).le_opNorm (P j x k)
        have t := pow_le_pow_left₀ (norm_nonneg _) (b.trans
          (mul_le_mul_of_nonneg_right (bk _) (norm_nonneg _))) 2
        rw [Real.norm_eq_abs,sq_abs,mul_pow] at t
        have c := t.trans (mul_le_mul_of_nonneg_left (normSqSum _) (sq_nonneg _))
        have d₁ : (∑ i, (P j x k i)^2) ≤ 2*(∑ i, (P j x k i-p x k i)^2) +
            2*((Fintype.card S:ℝ)*‖p x‖^2) := by
          rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const,Finset.mul_sum,
            Finset.mul_sum,← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          have le := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm (p x k) i).trans
            (norm_le_pi_norm (p x) k)) 2
          rw [Real.norm_eq_abs,sq_abs] at le
          nlinarith only [le,sq_nonneg (P j x k i - 2*p x k i)]
        linarith only [a,c,mul_le_mul_of_nonneg_left d₁ (sq_nonneg K)]
      refine (Finset.sum_le_sum fun k _ => point k).trans_eq ?_
      change _ = 2*(n:ℝ) + 4*K^2*E j x + 4*K^2*d*‖p x‖^2
      unfold E d
      rw [Finset.sum_comm (f := fun i k => (P j x k i - p x k i)^2)]
      simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,← Finset.mul_sum]
      ring
    · rw [integral_add' (ic.add ib) ia,integral_add' ic ib,integral_const,probReal_univ,
        one_smul,integral_const_mul,integral_const_mul]
      have ipos : 0 ≤ ∫ x, ‖p x‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have sm' : (∫ x, E j x ∂μ) ≤ 1 := le_of_lt small
      linarith only [mul_le_mul_of_nonneg_left sm' (sq_nonneg K),
        mul_nonneg (sq_nonneg K) ipos,mul_nonneg (sq_nonneg K) dp,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) ipos]

end SpatialRDAttractor.Entry
