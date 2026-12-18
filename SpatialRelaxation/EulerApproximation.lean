module

public import SpatialRelaxation.EulerCompact

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {lo : ℝ} {q d : S → ℝ} {u : (Fin n → ℝ) → S → ℝ}

/-- Approximation of the prescribed profile. The mesh tends to zero and
the initial slices recover the data pointwise. The space-time conclusion
does not yet identify the nonlinear terms in the weak formulation. -/
theorem euler_approximation (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (lp : 0 < lo) (hd : ∀ i, lo ≤ d i)
    (mu : Measurable u) (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (fin : Integrable (fun x => entropy q (u x)) (domainMeasure U)) :
    let H := ∫ x, entropy q (u x) ∂domainMeasure U
    ∃ (h : ℕ → ℝ) (p : ∀ j, EulerPath U N q d (h j) H)
      (v : ℝ × (Fin n → ℝ) → S → ℝ),
      Tendsto h atTop (𝓝 0) ∧ (∀ j, h j ≤ 1) ∧
      (∀ x, ∀ᶠ j in atTop, ((p j).w 0).val x = u x) ∧
      Measurable v ∧ (∀ x i, 0 ≤ v x i) ∧
      ∀ k : ℕ, ∀ᵐ x ∂cylMeasure U k,
        Tendsto (fun j => (p j).profile x) atTop (𝓝 (v x)) := by
  intro H
  let h := fun j : ℕ => 1 / ((j:ℝ)+1)
  have hp (j) : 0 < h j := by unfold h; positivity
  have hu (j) : h j ≤ 1 := one_div_le_one_div_of_le one_pos
    (show (1:ℝ) ≤ (j:ℝ)+1 from le_add_of_nonneg_left (Nat.cast_nonneg _)) |>.trans (by norm_num)
  have pos : 0 ≤ H := by
    apply integral_nonneg_of_ae
    filter_upwards [nn] with x hx
    exact Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i)
  choose p init using fun j => euler_paths op bd conn.nonempty hq
    (fun i => lp.trans_le (hd i)) mu nn fin (hp j) j
  obtain ⟨σ,v,inc,mv,nv,cv⟩ := euler_compact op bd conn lip hq lp hd pos p hu
  refine ⟨h ∘ σ,fun j => p (σ j),v,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop,fun j => hu (σ j),
    ?_,mv,nv,cv⟩
  intro x
  filter_upwards [inc.tendsto_atTop.eventually (euler_truncate_eq hq.1 mu nn x)] with j hj
  rw [init]
  exact hj

end SpatialRDAttractor.Entry
