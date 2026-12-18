module

public import SpatialRelaxation.EulerIncrement
public import SpatialRelaxation.EulerTaylor
public import SpatialRelaxation.EulerBudget

@[expose] public section
open MeasureTheory Set Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {φ : (S → ℝ) → ℝ} {M τ H : ℝ} {q d : S → ℝ}

structure EulerPath (U : Set (Fin n → ℝ)) (N : Network S E) (q d : S → ℝ)
    (τ H : ℝ) where
  tp : 0 < τ
  Φ : (S → ℝ) → ℝ → S → ℝ
  ct : ∀ t : ℝ, 0 ≤ t → Continuous (fun m => Φ m t)
  flow : ∀ m : S → ℝ, (∀ i, 0 ≤ m i) → Φ m 0 = m ∧ Continuous (Φ m) ∧
    (∀ t ≥ (0:ℝ), ∀ i, 0 ≤ Φ m t i) ∧
    (∀ t ≥ (0:ℝ), HasDerivAt (Φ m) (N.field (Φ m t)) t) ∧
    ∀ t ≥ (0:ℝ), entropy q (Φ m t) ≤ entropy q m
  w : ℕ → EulerProfile U S
  g : ℕ → S → neumannForm U
  pair : ∀ j : ℕ, EulerPair U d τ Φ (w j) (w (j+1)) (g j)
  budget : ∀ r : ℝ, 0 < r → ∀ k : ℕ, (w k).energy q +
    ∑ j ∈ Finset.range k, eulerLoss d τ r Φ (w j) (w (j+1)) (g j) ≤ H

theorem euler_paths (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hq : N.Balanced q) (hd : ∀ i, 0 < d i) {u : (Fin n → ℝ) → S → ℝ}
    (mu : Measurable u) (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (fin : Integrable (fun x => entropy q (u x)) (domainMeasure U)) (tp : 0 < τ) (m : ℕ) :
    ∃ p : EulerPath U N q d τ (∫ x, entropy q (u x) ∂domainMeasure U),
      p.w 0 = euler_truncate hq.1 mu nn m := by
  obtain ⟨Φ,c,law,steps⟩ := euler_budget op bd ne hq hd mu nn fin
  obtain ⟨w,g,i,p,b⟩ := steps τ tp m
  exact ⟨⟨tp,Φ,c,law,w,g,p,b⟩,i⟩

theorem EulerPath.spent (p : EulerPath U N q d τ H) (hq : N.Balanced q) (k : ℕ) :
    (∑ j ∈ Finset.range k, eulerLoss d τ 1 p.Φ (p.w j) (p.w (j+1)) (p.g j)) ≤ H :=
  (le_add_of_nonneg_left ((p.w k).energy_nonneg hq.1)).trans (p.budget 1 one_pos k)

theorem euler_variation [IsProbabilityMeasure (domainMeasure U)]
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (mp : 0 ≤ M) (hq : N.Balanced q) (hd : ∀ i, 0 < d i) :
    ∃ K : ℝ, 0 < K ∧ ∀ (τ H : ℝ) (p : EulerPath U N q d τ H)
      (v : (Fin n → ℝ) → ℝ) (a : (Fin n → ℝ) → Fin n → ℝ),
      Measurable v → SobolevGradient (domainMeasure U) v a →
      (∀ᵐ s ∂domainMeasure U, |v s| ≤ M) → ∀ k : ℕ,
      (∑ j ∈ Finset.range k, |eulerProbe φ v (p.w j) - eulerProbe φ v (p.w (j+1))|) ≤
        K*((k:ℝ)*τ*(1+probeCost U a) + H) := by
  obtain ⟨K,kp,h⟩ := euler_increment (U := U) sm kg (euler_taylor sm kg) mp hq hd
  refine ⟨K,kp,?_⟩
  intro τ H p v a mv hv vb k
  have step (j) := h p.Φ p.ct p.flow τ p.tp _ _ _ (p.pair j) v a mv hv vb
  refine (Finset.sum_le_sum (s := Finset.range k) (fun j _ => step j)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (p.spent hq k)) kp.le

end SpatialRDAttractor.Entry
