module

public import SpatialRelaxation.EulerBlendLimit
public import SpatialRelaxation.EulerBlendTest
public import SpatialRelaxation.EulerBlendGrid

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {T M B τ L : ℝ}
    {u₀ : (Fin n → ℝ) → ℝ} {u f : ℝ × (Fin n → ℝ) → ℝ}
    {F : Fin n → ℝ × (Fin n → ℝ) → ℝ}

def CapLaw (U : Set (Fin n → ℝ)) (T M B : ℝ) (u₀ : (Fin n → ℝ) → ℝ)
    (u f : ℝ × (Fin n → ℝ) → ℝ) (F : Fin n → ℝ × (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (η : ℝ → (Fin n → ℝ) → ℝ) (a : ℝ → (Fin n → ℝ) → Fin n → ℝ) (L : ℝ),
    Continuous (Function.uncurry η) → Continuous (Function.uncurry a) →
    (∀ x, ContDiff ℝ 1 (fun t => η t x)) →
    Continuous (fun z : ℝ × (Fin n → ℝ) => deriv (fun t => η t z.2) z.1) →
    (∀ t ≥ 0, SobolevGradient (domainMeasure U) (η t) (a t)) →
    (∀ t ≥ 0, ∀ x, |η t x| ≤ M) →
    (∀ t ≥ 0, ∀ x k, |a t x k| ≤ L) →
    (∀ t ≥ 0, ∀ x, |deriv (fun r => η r x) t| ≤ L) →
    (∀ t ≥ T-1, η t = 0 ∧ a t = 0) →
    |(∫ x, η 0 x * u₀ x ∂domainMeasure U) +
      (∫ z, deriv (fun t => η t z.2) z.1 * u z ∂cylMeasure U T) +
      (∫ z, η z.1 z.2 * f z ∂cylMeasure U T) -
      (∑ k, ∫ z, a z.1 z.2 k * F k z ∂cylMeasure U T)| ≤ B

set_option maxHeartbeats 600000 in
theorem CapLaw.blend (law : CapLaw U T M B u₀ u f F)
    (hu : Integrable u (cylMeasure U T)) (hf : Integrable f (cylMeasure U T))
    (hF : ∀ k, Integrable (F k) (cylMeasure U T))
    (tp : 0 < τ) (m : ℕ) (mt : m*τ ≤ T-1)
    {b : ℕ → (Fin n → ℝ) → ℝ} {c : ℕ → (Fin n → ℝ) → Fin n → ℝ}
    (cb : ∀ j, Continuous (b j)) (cc : ∀ j, Continuous (c j))
    (grad : ∀ j, SobolevGradient (domainMeasure U) (b j) (c j))
    (bb : ∀ j x, |b j x| ≤ M) (bc : ∀ j x k, |c j x k| ≤ L)
    (be : b m = 0) (ce : c m = 0) :
    |(∫ x, b 0 x * u₀ x ∂domainMeasure U) +
      (∫ z, (∑ j ∈ Finset.range m, cellSlope τ j z.1 * (b (j+1) z.2-b j z.2)) *
        u z ∂cylMeasure U T) +
      (∫ z, cellBlend τ m b z * f z ∂cylMeasure U T) -
      (∑ k, ∫ z, cellBlend τ m (fun j x => c j x k) z * F k z ∂cylMeasure U T)| ≤ B := by
  obtain ⟨r,sm,lo,hi,hr,dr,lim,dl⟩ := euler_blend_grid tp
  have dt := blend_deriv_limit m tp sm dr dl cb bb hu
  have fr := blend_pair_limit m tp sm lo hi hr lim cb bb hf
  have fx (k : Fin n) := blend_pair_limit (b := fun j x => c j x k) m tp sm lo hi hr lim
    (fun j => (continuous_apply k).comp (cc j)) (fun j x => bc j x k) (hF k)
  have s := tendsto_finsetSum Finset.univ (fun k _ => fx k)
  have i := tendsto_const_nhds (f := (atTop : Filter ℕ))
    (x := ∫ x, b 0 x * u₀ x ∂domainMeasure U)
  refine le_of_tendsto (((i.add dt).add fr).sub s).abs (Eventually.of_forall fun l => ?_)
  obtain ⟨he,ha,hs,hc,hg⟩ := euler_blend_test m cb cc grad (sm l)
  have e : (fun x => nodeBlend m (r l) (fun j => b j x) 0) = b 0 := by
    funext x
    have rz (j : ℕ) := lo l j 0 (mul_nonneg (Nat.cast_nonneg j) tp.le)
    simp [nodeBlend,rz]
  have h := law _ _ (max L (m * (2/τ*(M+M)))) he ha hs hc (fun t _ => hg t)
    (fun t _ x => nodeBlend_bound tp (lo l) (hi l) (hr l)
      (b := fun j => b j x) (fun j => bb j x) m t)
    (fun t _ x k => le_max_of_le_left (nodeBlend_bound tp (lo l) (hi l) (hr l)
      (b := fun j => c j x k) (fun j => bc j x k) m t))
    (fun t _ x => le_max_of_le_right (blend_deriv_bound m tp sm dr bb l t x)) (by
      intro t ht
      constructor
      · funext x
        rw [nodeBlend_end tp (hi l) _ m (mt.trans ht),be]
      · funext x k
        rw [nodeBlend_end tp (hi l) _ m (mt.trans ht),ce])
  simp only [show ∀ x, nodeBlend m (r l) (fun j => b j x) 0 = b 0 x from congrFun e] at h
  exact h

end SpatialRDAttractor.Entry
