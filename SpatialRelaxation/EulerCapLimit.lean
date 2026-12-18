module

public import SpatialRelaxation.EulerInitialLimit
public import SpatialRelaxation.EulerSlopeLimit
public import SpatialRelaxation.EulerReactionLimit
public import SpatialRelaxation.EulerFirstLimit
public import SpatialRelaxation.EulerGradient

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {h : ℕ → ℝ} {H T M D lo : ℝ} {q d : S → ℝ}

set_option maxHeartbeats 800000 in
theorem euler_cap_limit (op : IsOpen U) (bd : Bornology.IsBounded U)
    (p : ∀ j, EulerPath U N q d (h j) H) (ht : Tendsto h atTop (𝓝 0))
    (hh : ∀ j, h j ≤ 1) {u : (Fin n → ℝ) → S → ℝ}
    (init : ∀ x, ∀ᶠ j in atTop, ((p j).w 0).val x = u x)
    {v : ℝ × (Fin n → ℝ) → S → ℝ} (mv : Measurable v)
    (cv : ∀ᵐ z ∂cylMeasure U T, Tendsto (fun j => (p j).profile z) atTop (𝓝 (v z)))
    (y : S → Fin n → Lp ℝ 2 (cylMeasure U T))
    (weak : ∀ i k (x : Lp ℝ 2 (cylMeasure U T)),
      Tendsto (fun j => ∫ z, (p j).rootField i z k * x z ∂cylMeasure U T)
        atTop (𝓝 (∫ z, y i k z * x z ∂cylMeasure U T)))
    (tp : 0 ≤ T) (A : ℝ) (hq : N.Balanced q) (lp : 0 < lo)
    (hd : ∀ i, lo ≤ d i) (db : ∀ i, d i ≤ D) (mp : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ i : S,
    ∃ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ z, (∀ j, 0 ≤ z j) → φ z = (z i-A)*logCap R (1+∑ j,z j)) ∧
      (∀ z, (∀ j, 0 ≤ z j) → ∀ r, fderiv ℝ φ z r =
        r i * logCap R (1+∑ j,z j) + (z i-A) * deriv (logCap R) (1+∑ j,z j) * (∑ j,r j)) ∧
      ∀ (η : ℝ → (Fin n → ℝ) → ℝ) (a : ℝ → (Fin n → ℝ) → Fin n → ℝ) (L : ℝ),
      Continuous (Function.uncurry η) → Continuous (Function.uncurry a) →
      (∀ x, ContDiff ℝ 1 (fun t => η t x)) →
      Continuous (fun z : ℝ × (Fin n → ℝ) => deriv (fun t => η t z.2) z.1) →
      (∀ t ≥ 0, SobolevGradient (domainMeasure U) (η t) (a t)) →
      (∀ t ≥ 0, ∀ x, |η t x| ≤ M) →
      (∀ t ≥ 0, ∀ x k, |a t x k| ≤ L) →
      (∀ t ≥ 0, ∀ x, |deriv (fun r => η r x) t| ≤ L) →
      (∀ t ≥ T-1, η t = 0 ∧ a t = 0) →
      |(∫ x, η 0 x * φ (u x) ∂domainMeasure U) +
        (∫ z, deriv (fun t => η t z.2) z.1 * φ (v z) ∂cylMeasure U T) +
        (∫ z, η z.1 z.2 * fderiv ℝ φ (v z) (N.field (v z)) ∂cylMeasure U T) -
        (∫ z, ∑ k, ∑ i, y i k z * (d i * 2 * √(v z i) * a z.1 z.2 k *
          fderiv ℝ φ (v z) (Pi.single i 1)) ∂cylMeasure U T)| ≤ C/R*H := by
  obtain ⟨C,cp,hc⟩ := euler_cap_sample (U := U) A hq lp hd db mp
  refine ⟨C,cp,?_⟩
  intro R hr i
  obtain ⟨φ,sm,kg,eq,eq1,B,_,hs⟩ := hc R hr i
  refine ⟨φ,sm,kg,eq,eq1,?_⟩
  intro η a L ce ca se cd hv vb ab tb stop
  have me (t : ℝ) : Measurable (η t) :=
    (show Continuous (η t) from ce.comp (continuous_const.prodMk continuous_id')).measurable
  have l0 := euler_initial_limit p ht init sm kg (me 0) (vb 0 le_rfl)
  have l1 := euler_slope_limit op bd p ht mv cv sm kg ce se cd tb
  have l2 := euler_reaction_limit p ht mv cv sm kg ce vb
  have l3 := euler_first_limit hq (fun i => lp.trans_le (hd i)) p ht hh mv cv sm kg a ca ab y weak
  have ub : Tendsto (fun j => C/R*H + T*B*h j) atTop (𝓝 (C/R*H)) := by
    simpa using (tendsto_const_nhds (x := C/R*H)).add (ht.const_mul (T*B))
  exact le_of_tendsto_of_tendsto' (((l0.add l1).add l2).sub l3).abs ub
    fun j => hs _ _ (p j) η a T tp (hh j) (fun t _ => me t) hv
      (fun t ht => ae_of_all _ (vb t ht)) stop

end SpatialRDAttractor.Entry
