module

public import SpatialRelaxation.EulerPair
public import SpatialRelaxation.EulerReactionTest

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]
    [IsProbabilityMeasure (domainMeasure U)]

private theorem pair_integrable (y z : EulerProfile U S)
    {F : (S → ℝ) × (S → ℝ) → ℝ} (ct : Continuous F) :
    Integrable (fun s => F (y.val s,z.val s)) (domainMeasure U) := by
  obtain ⟨K,hy⟩ := y.box
  obtain ⟨L,hz⟩ := z.box
  obtain ⟨B,hB⟩ := ((isCompact_Icc (a := (0 : S → ℝ)) (b := fun _ => K)).prod
    (isCompact_Icc (a := (0 : S → ℝ)) (b := fun _ => L))).exists_bound_of_continuousOn
      ct.continuousOn
  refine (integrable_const B).mono' (ct.measurable.comp
    (y.meas.prodMk z.meas)).aestronglyMeasurable ?_
  filter_upwards [hy,hz] with s h k
  exact hB (y.val s,z.val s) ⟨⟨fun i => (h i).1,fun i => (h i).2⟩,
    ⟨fun i => (k i).1,fun i => (k i).2⟩⟩

private theorem weighted_split [DecidableEq S] (L : (S → ℝ) →L[ℝ] ℝ) (v : S → ℝ) (a : ℝ) :
    (∑ i, v i * (a * L (Pi.single i 1))) = a * L v := by
  have hv : v = ∑ i, v i • (Pi.single i (1:ℝ) : S → ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv => rhs; rw [hv,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,mul_left_comm]

/-- The reaction increment and the Taylor remainder are controlled
before taking absolute values of the integrated linear terms. -/
theorem euler_compare [DecidableEq S] (x y z : EulerProfile U S)
    {φ : (S → ℝ) → ℝ} {v : (Fin n → ℝ) → ℝ} {A τ M C : ℝ}
    (sm : ContDiff ℝ ∞ φ) (mv : Measurable v) (mp : 0 ≤ M)
    (vb : ∀ᵐ s ∂domainMeasure U, |v s| ≤ M) (_cp : 0 < C)
    (reaction : ∀ᵐ s ∂domainMeasure U, |φ (y.val s)-φ (x.val s)| ≤ A*τ)
    (tay : ∀ u w : S → ℝ, (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ w i) →
      |φ u-φ w-fderiv ℝ φ w (u-w)| ≤ C*∑ i, (√(u i)-√(w i))^2) :
    |(∫ s, v s * φ (x.val s) ∂domainMeasure U) - (∫ s, v s * φ (z.val s) ∂domainMeasure U)| ≤
      M*(A*τ) + M*C*(∑ i, ∫ s, (√(y.val s i)-√(z.val s i))^2 ∂domainMeasure U) +
      ∑ i, |∫ s, (y.val s i-z.val s i)*(v s*fderiv ℝ φ (z.val s) (Pi.single i 1))
        ∂domainMeasure U| := by
  let μ := domainMeasure U
  let D := fun i s => (√(y.val s i)-√(z.val s i))^2
  let T := fun i s => (y.val s i-z.val s i)*(v s*fderiv ℝ φ (z.val s) (Pi.single i 1))
  let X := fun s => v s * φ (x.val s)
  let Z := fun s => v s * φ (z.val s)
  have b : ∀ᵐ s ∂μ, ‖v s‖ ≤ M := by simpa only [Real.norm_eq_abs] using vb
  have ip (w : EulerProfile U S) : Integrable (fun s => v s * φ (w.val s)) μ :=
    (pair_integrable w w (F := fun p => φ p.1) (sm.continuous.comp continuous_fst)).bdd_mul
      mv.aestronglyMeasurable b
  have id (i) : Integrable (D i) μ := pair_integrable y z
    (F := fun p => (√(p.1 i)-√(p.2 i))^2) (by fun_prop)
  have it (i) : Integrable (T i) μ := by
    have ct := sm.continuous_fderiv (by simp)
    have h := pair_integrable y z (F := fun p =>
      (p.1 i-p.2 i)*fderiv ℝ φ p.2 (Pi.single i 1)) (by fun_prop)
    unfold T
    simp_rw [mul_left_comm (y.val _ i-z.val _ i)]
    exact h.bdd_mul mv.aestronglyMeasurable b
  have iD := integrable_finsetSum Finset.univ (fun i _ => id i)
  have iT := integrable_finsetSum Finset.univ (fun i _ => it i)
  have iXZ : Integrable (fun s => X s-Z s) μ := (ip x).sub (ip z)
  have rem : Integrable (fun s => X s-Z s-∑ i, T i s) μ := iXZ.sub iT
  have bd : ∀ᵐ s ∂μ, |X s-Z s-∑ i, T i s| ≤ M*(A*τ)+M*C*(∑ i, D i s) := by
    filter_upwards [vb,reaction,y.box.choose_spec,z.box.choose_spec] with s hs hr hy hz
    have h := tay (y.val s) (z.val s) (fun i => (hy i).1) (fun i => (hz i).1)
    have eq : (∑ i, T i s) = v s * fderiv ℝ φ (z.val s) (y.val s-z.val s) :=
      weighted_split _ (y.val s-z.val s) (v s)
    rw [eq]
    let a := φ (x.val s)-φ (y.val s)
    let c := φ (y.val s)-φ (z.val s)-fderiv ℝ φ (z.val s) (y.val s-z.val s)
    have ha : |a| ≤ A*τ := (abs_sub_comm _ _).le.trans hr
    rw [show X s-Z s-v s*fderiv ℝ φ (z.val s) (y.val s-z.val s) =
      v s*a+v s*c by unfold X Z a c; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,mul_assoc M C]
    exact add_le_add (mul_le_mul hs ha (abs_nonneg a) mp) (mul_le_mul hs h (abs_nonneg c) mp)
  have r := abs_integral_le_integral_abs.trans (integral_mono_ae rem.abs
    ((integrable_const _).add (iD.const_mul (M*C))) bd)
  simp only [Pi.add_apply] at r
  erw [integral_sub iXZ iT,integral_sub (ip x) (ip z),integral_finsetSum _ (fun i _ => it i),
    integral_add (integrable_const _) (iD.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,integral_finsetSum _ (fun i _ => id i)] at r
  have sum := Finset.abs_sum_le_sum_abs (fun i => ∫ s, T i s ∂μ) Finset.univ
  have p := add_le_add r sum
  refine le_trans ?_ p
  simpa only [sub_zero] using abs_sub_le
    ((∫ s, X s ∂μ) - (∫ s, Z s ∂μ)) (∑ i, ∫ s, T i s ∂μ) 0

end SpatialRDAttractor.Entry

