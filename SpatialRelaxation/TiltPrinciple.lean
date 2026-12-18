module

public import SpatialRelaxation.Energy

/-! Conservation from entropy comparisons over an unbounded family of references. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {q : S → ℝ}
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {N : Network S E}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ} {lo hi : ℝ}

theorem moment_rigidity {x y a b : ℝ}
    (h : ∀ j : ℤ, a - (j : ℝ)*x ≤ b - (j : ℝ)*y) : x = y := by
  rcases lt_trichotomy x y with lt|e|gt
  · obtain ⟨j,hj⟩ := exists_nat_gt ((b-a)/(y-x))
    rw [div_lt_iff₀ (sub_pos.mpr lt)] at hj
    have h' := h (j : ℤ)
    rw [Int.cast_natCast] at h'
    linarith only [h',hj]
  · exact e
  obtain ⟨j,hj⟩ := exists_nat_gt ((b-a)/(x-y))
  rw [div_lt_iff₀ (sub_pos.mpr gt)] at hj
  have h' := h (-(j : ℤ))
  rw [Int.cast_neg, Int.cast_natCast] at h'
  linarith only [h',hj]

theorem AverageData.entropyDecrease (h : AverageData μ N A b u₀ u p lo hi)
    (hq : N.Balanced q) (hh : 0 < hi)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u₀ x i)
    (fin : Integrable (fun x => entropy q (u₀ x)) μ)
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ i, 0 ≤ u t x i)
    (zero : ∀ T : ℝ, 0 < T → ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod μ,
      ∀ k i, u z.1 z.2 i = 0 → p z.1 z.2 k i = 0) :
    ∀ᵐ t, 0 ≤ t → Integrable (fun x => entropy q (u t x)) μ ∧
      (∫ x, entropy q (u t x) ∂μ) ≤ ∫ x, entropy q (u₀ x) ∂μ := by
  obtain ⟨R,hr,full,integ,budget⟩ := h.entropyInequality hq hh mi ini fin nn zero
  have nz : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  filter_upwards [full, nn, nz] with t ht hn ne tp
  have i : Integrable (fun x => entropy q (u t x)) μ := by
    simpa [traceAt,ne] using integ t (ht tp)
  refine ⟨i,?_⟩
  have bnd := budget 0 hr t (ht tp) tp
  simp only [traceAt,ne,ite_false,ite_true] at bnd
  have pos : 0 ≤ᵐ[μ] fun x => entropy q (u t x) :=
    (hn tp).mono fun _ hx => Finset.sum_nonneg fun j _ => rel_nonneg (hx j) (hq.1 j)
  have p₀ : 0 ≤ᵐ[μ] fun x => entropy q (u₀ x) :=
    ini.mono fun _ hx => Finset.sum_nonneg fun j _ => rel_nonneg (hx j) (hq.1 j)
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae p₀)).mp
  rw [ofReal_integral_eq_lintegral_ofReal i pos]
  exact le_self_add.trans bnd

end SpatialRDAttractor.Entry
