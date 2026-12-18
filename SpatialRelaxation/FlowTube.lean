module

public import SpatialRelaxation.FlowFace

@[expose] public section

open MeasureTheory Real Set Filter

namespace SpatialRDAttractor.Entry.SpatialFlow.Failure

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B γ : ℝ} (h : Failure U N q lo hi B γ)

/-- Transfer a small face mass along an interval to simultaneous resident
and total mean bounds at almost every time on that interval. -/
theorem tube (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (hq : N.Balanced q) {Z : Finset S} {δ r c b : ℝ} {M j : ℕ} {x : ℝ → ℝ}
    (floor : ∀ j ≥ M, ∀ t, h.valid j t → (M:ℝ) ≤ t →
      (∑ i ∈ Z, h.mean j t i) ≤ δ → ∀ k ∉ Z, δ ≤ h.mean j t k)
    (hr : r ≤ δ) (hc : (M:ℝ) ≤ c) (hb : b+1 ≤ (j:ℝ))
    (hx : ∀ᵐ t : ℝ, 0 < t → x t = ∑ i ∈ Z, h.mean j t i)
    (hsmall : ∀ t ∈ Icc c b, x t < r) :
    ∀ᵐ t : ℝ, t ∈ Icc c b →
      (∀ i, 0 ≤ h.mean j t i ∧ h.mean j t i ≤ meanCeiling q B) ∧
      (∀ i ∉ Z, δ ≤ h.mean j t i) ∧ (∑ i ∈ Z, h.mean j t i) < r := by
  let _ := domainProbability op bd conn.nonempty
  have nz : ∀ᵐ t : ℝ, t ≠ 0 := by
    simp [ae_iff]
  filter_upwards [(h.reg j).full,hx,nz] with t reg eq ne ht
  have mt := hc.trans ht.1
  have tj : t+1 ≤ (j:ℝ) := (add_le_add_left ht.2 1).trans hb
  have mj : M ≤ j := by
    exact_mod_cast (show (M:ℝ) ≤ (j:ℝ) by linarith)
  have pos := lt_of_le_of_ne ((Nat.cast_nonneg M).trans mt) ne.symm
  have d := reg pos
  have sm : (∑ i ∈ Z, h.mean j t i) < r := (eq pos) ▸ hsmall t ht
  refine ⟨?_,floor j mj t ⟨d,tj⟩ mt (sm.le.trans hr),sm⟩
  have nn := (h.reg j).nn t d
  have m : Measurable ((h.g j).u t) :=
    (h.ad j).data.mu.comp (measurable_const.prodMk measurable_id)
  intro i
  refine ⟨integral_nonneg_of_ae (nn.mono fun _ hx => hx i),?_⟩
  exact (mean_bound hq.1 m nn ((h.reg j).fin t d) ((h.reg j).bound t d) i).trans
    ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun k => |B + q k * (exp 1 - 1)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))

end SpatialRDAttractor.Entry.SpatialFlow.Failure
