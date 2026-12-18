module

public import SpatialRelaxation.EulerOuterChain
public import SpatialRelaxation.TensorPlateau
public import SpatialRelaxation.TensorGlobalLaw
public import SpatialRelaxation.EulerPlateauOuter

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {lo hi Z : ℝ} {q : S → ℝ} {u : (Fin n → ℝ) → S → ℝ}

def TensorBalance (D : TensorCoefficients U S lo hi Z) (N : Network S E) (A : ℝ)
    (u : (Fin n → ℝ) → S → ℝ) (v : ℝ × (Fin n → ℝ) → S → ℝ)
    (g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ) (φ : (S → ℝ) → ℝ) : Prop :=

    ∀ T > (0:ℝ), ∀ (η : ℝ → (Fin n → ℝ) → ℝ) (a : ℝ → (Fin n → ℝ) → Fin n → ℝ)
      (M L : ℝ), 0 ≤ M → Continuous (Function.uncurry η) →
    (∀ x, ContDiff ℝ 1 (fun t => η t x)) →
    (∀ t ≥ 0, ∀ x, |η t x| ≤ M) →
    (∀ t ≥ 0, ∀ x, |deriv (fun r => η r x) t| ≤ L) →
    Continuous (Function.uncurry a) → (∀ t ≥ 0, ∀ x k, |a t x k| ≤ L) →
    (∀ t ≥ 0, SobolevGradient (domainMeasure U) (η t) (a t)) →
    (∀ t ≥ T, η t = 0 ∧ a t = 0) →
    let p := fun z => gradient (v z) (fun l j => g j z l)
    (∫ x, φ (u x) * η 0 x ∂domainMeasure U) +
    (∫ z, deriv (fun t => η t z.2) z.1 * φ (v z) ∂cylMeasure U T) +
    capForcing U T φ η a v p (fun i z => N.field (v z) i) (fun i k z => (∑ l, D.A z i k l * p z l i) - D.b z k * (v z i - A)) = 0

set_option maxHeartbeats 1000000 in
theorem tensor_balance (D : TensorCoefficients U S lo hi Z) (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (lp : 0 < lo)
    (mu : Measurable u) (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (fin : Integrable (fun x => entropy q (u x)) (domainMeasure U)) :
    let H := ∫ x, entropy q (u x) ∂domainMeasure U
    ∃ (v : ℝ × (Fin n → ℝ) → S → ℝ)
      (g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ),
      Measurable v ∧ (∀ z i, 0 ≤ v z i) ∧ (∀ i, Measurable (g i)) ∧
      (∀ i, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), SobolevGradient (domainMeasure U)
        (fun x => √(v (t,x) i)) (fun x k => g i (t,x) k)) ∧
      (∀ m : ℕ, Integrable (fun z => entropy q (v z)) (cylMeasure U m) ∧
        (∫ z, entropy q (v z) ∂cylMeasure U m) ≤ (∫ _t in Ico (0:ℝ) m, H) ∧
        ∀ i, MemLp (fun z => √(v z i)) 2 (cylMeasure U m) ∧
          ∀ k, MemLp (fun z => g i z k) 2 (cylMeasure U m) ∧
            (∫ z, (g i z k)^2 ∂cylMeasure U m) ≤ H/(4*lo)) ∧
      ∀ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport (fderiv ℝ φ) →
        ∃ A : ℝ, TensorBalance D N A u v g φ := by
  intro H
  obtain ⟨v,g,mv,nv,mg,grad,est,law⟩ := tensor_global_law D op bd conn lip hq lp mu nn fin
  refine ⟨v,g,mv,nv,mg,grad,est,?_⟩
  intro φ sm kg
  obtain ⟨A,_,out,same⟩ := euler_plateau_outer sm kg
  refine ⟨A,?_⟩
  intro T tp η a M L mp ce se be de ca ba ha off p
  obtain ⟨m,hm⟩ := exists_nat_gt (T+1)
  have th : T ≤ (m:ℝ)-1 := by linarith
  obtain ⟨C,cp,cb⟩ := euler_seg_bound sm kg
  obtain ⟨B,_,hD⟩ := law m A (|M*C|+3) (by positivity)
  have dl : Tendsto (fun R : ℝ => B/R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have lim : Tendsto (fun R : ℝ => (Fintype.card S:ℝ)*(B/R*H)) atTop (𝓝 0) := by
    simpa using (dl.mul_const H).const_mul (Fintype.card S:ℝ)
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_gt_atTop (max 0 (Real.log (1+(Fintype.card S:ℝ)*A)))] with R hR hr
  choose ψ sψ kψ he hdψ eq using hD R hR
  have mg' (i k) := (((est m).2.2 i).2 k).1
  let G := fun i k z => fderiv ℝ (ψ i) (v z) (p z k)
  have mG (i k) : MemLp (G i k) 2 (cylMeasure U m) :=
    euler_cap_gradient_mem (sψ i) (kψ i) mv mg' k
  have sg (i) := cap_spatial (sψ i) (kψ i) nv grad m
  choose K bound using fun i => (kψ i).exists_bound_of_continuous (sψ i).continuous
  have b (i) : ∀ᵐ z ∂cylMeasure U m, |ψ i (v z)| ≤ ∑ j, |K j| := by
    refine ae_of_all _ fun z => ?_
    rw [← Real.norm_eq_abs]
    exact (bound i _).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |K j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  have r := euler_outer_chain (A := A) op bd conn.nonempty tp th sm kg cb mp cp.le
    eq mG sg b ce se be de ca ba ha off
  have e (z) (hz : ∀ i, 0 ≤ z i) : φ (fun i => A+ψ i z) = φ z := by
    rw [← same R hr z hz]
    exact congrArg φ (funext fun i => congrArg (A+·) (he i _ hz))
  have init : (∫ x, φ (fun i => A+ψ i (u x)) * η 0 x ∂domainMeasure U) =
      ∫ x, φ (u x) * η 0 x ∂domainMeasure U :=
    integral_congr_ae (nn.mono fun x hx => congrArg (· * η 0 x) (e _ hx))
  rw [init,tensorForcing_plateau (U := U) T hr out he hdψ η a D v g nv N.field] at r
  simp_rw [fun z => e _ (nv z)] at r
  exact r

end SpatialRDAttractor.Entry
