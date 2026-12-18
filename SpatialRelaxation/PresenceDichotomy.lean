module

public import SpatialRelaxation.PresenceIndicator
public import SpatialRelaxation.PresenceParts
public import SpatialRelaxation.PresenceExtend
public import SpatialRelaxation.TranslationLocal
public import SpatialRelaxation.LocalConstancy

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {lo hi : ℝ}

/-- On a connected open domain the limiting presence indicator is constant
almost everywhere. No boundary regularity enters this local argument. -/
theorem presence_dichotomy {U : Set (Fin n → ℝ)}
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (w : PresenceFamily N n hi i) {v : (Fin n → ℝ) → S → ℝ}
    {p : (Fin n → ℝ) → Fin n → S → ℝ} (mv : Measurable v)
    (nn : ∀ᵐ x ∂domainMeasure U, ∀ k, 0 ≤ v x k)
    (grad : ∀ k, SobolevGradient (domainMeasure U) (fun x => √(v x k)) (fun x j => p x j k))
    (van : VanishingGradients (domainMeasure U) w.f v p) :
    (∀ᵐ x ∂domainMeasure U, v x i = 0) ∨ (∀ᵐ x ∂domainMeasure U, 0 < v x i) := by
  let _ := domainProbability op bd conn.nonempty
  let f := fun x => if 0 < v x i then (1:ℝ) else 0
  have ms : MeasurableSet {x | 0 < v x i} :=
    measurableSet_lt measurable_const ((measurable_pi_apply i).comp mv)
  have mf : Measurable f := measurable_const.ite ms measurable_const
  have fi : Integrable f (domainMeasure U) := (integrable_const (1:ℝ)).indicator ms
  have ht : ∀ ψ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → ∀ k, (∫ x, coordGradient ψ x k * f x ∂domainMeasure U) = 0 := by
    intro ψ hs hk sub k
    exact presenceIndicator w mv nn van hs hk k fun j =>
      presence_parts op bd conn.nonempty mv nn grad (w.sf j) (w.kf j) hs hk sub k
  obtain ⟨int,eq⟩ := presence_extend op bd conn.nonempty fi ht
  have weak : WeakConstant U (U.indicator f) := eq
  obtain ⟨c,hc⟩ := presence_restrict_constant op (local_constancy
    (mf.indicator op.measurableSet) conn (weak.translations int op))
  by_cases h : c = 0
  · left
    filter_upwards [hc,nn] with x hx hn
    exact le_antisymm (le_of_not_gt fun hp => by simp [f,hp,h] at hx) (hn i)
  right
  filter_upwards [hc] with x hx
  by_contra hp
  exact h (by simpa [f,hp] using hx.symm)

end SpatialRDAttractor.Entry
