module

public import SpatialRelaxation.EulerLinear
public import SpatialRelaxation.EulerAbsorb
public import SpatialRelaxation.EulerReactionTest
public import SpatialRelaxation.EulerCompare

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {φ : (S → ℝ) → ℝ} {M : ℝ} {q d : S → ℝ}

noncomputable def eulerProbe (φ : (S → ℝ) → ℝ) (v : (Fin n → ℝ) → ℝ)
    (x : EulerProfile U S) := ∫ s, v s * φ (x.val s) ∂domainMeasure U

noncomputable def probeCost (U : Set (Fin n → ℝ)) (a : (Fin n → ℝ) → Fin n → ℝ) :=
  ∫ x, ∑ k, (a x k)^2 ∂domainMeasure U

theorem euler_increment (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (taylor : ∃ L : ℝ, 0 < L ∧ ∀ x y : S → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      |φ x - φ y - fderiv ℝ φ y (x-y)| ≤ L * ∑ i, (√(x i)-√(y i))^2)
    (mp : 0 ≤ M) (hq : N.Balanced q) (hd : ∀ i, 0 < d i) :
    ∃ K : ℝ, 0 < K ∧ ∀ (Φ : (S → ℝ) → ℝ → S → ℝ),
      (∀ t : ℝ, 0 ≤ t → Continuous (fun m => Φ m t)) →
      (∀ m : S → ℝ, (∀ i, 0 ≤ m i) → Φ m 0 = m ∧ Continuous (Φ m) ∧
        (∀ t ≥ (0:ℝ), ∀ i, 0 ≤ Φ m t i) ∧
        (∀ t ≥ (0:ℝ), HasDerivAt (Φ m) (N.field (Φ m t)) t) ∧
        ∀ t ≥ (0:ℝ), entropy q (Φ m t) ≤ entropy q m) →
      ∀ (τ : ℝ), 0 < τ → ∀ (x z : EulerProfile U S) (g : S → neumannForm U),
      EulerPair U d τ Φ x z g →
      ∀ (v : (Fin n → ℝ) → ℝ) (a : (Fin n → ℝ) → Fin n → ℝ),
      Measurable v → SobolevGradient (domainMeasure U) v a →
      (∀ᵐ s ∂domainMeasure U, |v s| ≤ M) →
      |eulerProbe φ v x - eulerProbe φ v z| ≤
        K*(τ*(1+probeCost U a) + eulerLoss d τ 1 Φ x z g) := by
  classical
  obtain ⟨A,ap,react⟩ := euler_reaction_test N sm kg
  obtain ⟨L,lp,tay⟩ := taylor
  choose C cp lin using euler_linear (U := U) sm kg mp
  obtain ⟨K,kp,absorb⟩ := euler_absorb hd cp (mul_nonneg mp ap.le) (mul_nonneg mp lp.le)
  refine ⟨K,kp,?_⟩
  intro Φ ct flow τ tp x z g pair v a mv hv vb
  obtain ⟨y,hy,_⟩ := x.react hq.1 (ct τ tp.le) (fun m hm =>
    ⟨(flow m hm).2.2.1 τ tp.le,(flow m hm).2.2.2.2 τ tp.le⟩)
  have r : ∀ᵐ s ∂domainMeasure U, |φ (y.val s)-φ (x.val s)| ≤ A*τ := by
    filter_upwards [x.box.choose_spec] with s hs
    have h := flow (x.val s) (fun i => (hs i).1)
    have t := react _ h.2.2.2.1 τ tp.le
    rw [h.1] at t
    rw [hy]
    exact t
  have comp := euler_compare x y z sm mv mp vb lp r tay
  rw [← mul_assoc M A] at comp
  let J := fun i => ∫ s, (√(y.val s i)-√(z.val s i))^2 ∂domainMeasure U
  let B := fun i => |∫ s, (y.val s i-z.val s i)*(v s*fderiv ℝ φ (z.val s) (Pi.single i 1))
    ∂domainMeasure U|
  have nn : ∀ᵐ s ∂domainMeasure U, ∀ j, 0 ≤ formInclusion U (g j) s := by
    obtain ⟨_,b⟩ := z.box
    rw [pair.1] at b
    exact b.mono fun _ h j => (h j).1
  have yn : 0 ≤ probeCost U a := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have jn (i) : 0 ≤ J i := integral_nonneg fun _ => sq_nonneg _
  have gn (i) := eulerCost_nonneg (g i) zero_lt_one (nn.mono fun _ h => h i)
  have bound (i) : B i ≤ τ*d i*(C i*(probeCost U a + ∑ j, eulerCost (g j) 1)) := by
    obtain ⟨f,eq,e⟩ := pair.2 i
    apply le_trans _ (lin i g f _ (mul_pos tp (hd i)) e nn v a hv vb)
    apply le_of_eq
    unfold B
    rw [hy,pair.1]
    congr 1
    apply integral_congr_ae
    filter_upwards [eq] with s hs
    rw [hs]
    rfl
  have ans := comp.trans (absorb τ (probeCost U a) J (fun i => eulerCost (g i) 1)
    B tp yn jn gn bound)
  unfold J at ans
  rw [hy] at ans
  exact ans

end SpatialRDAttractor.Entry
