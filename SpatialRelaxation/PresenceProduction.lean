module

public import SpatialRelaxation.SiphonGrowth

/-! Production, consumption and support propagation in Sections 2.4 and 4.2. -/

@[expose] public section

namespace SpatialRDAttractor.Network

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

/-- Fluxes weighted by positive net increments. The natural subtraction
is the positive part of the product count minus the source count. -/
noncomputable def production (u : S → ℝ) (i : S) :=
  ∑ e, N.flux u e * ((N.dst e i - N.src e i : ℕ) : ℝ)

/-- Fluxes weighted by the size of each net decrease. -/
noncomputable def consumption (u : S → ℝ) (i : S) :=
  ∑ e, N.flux u e * ((N.src e i - N.dst e i : ℕ) : ℝ)

theorem field_split (u : S → ℝ) (i : S) :
    N.field u i = N.production u i - N.consumption u i := by
  unfold field production consumption
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rcases le_total (N.src e i) (N.dst e i) with h|h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]
    simp
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h, Nat.cast_zero]
    ring

variable {u : S → ℝ}

omit [Fintype I] in
private theorem flux_nn (hu : ∀ i, 0 ≤ u i) (e : I) :
    0 ≤ N.flux u e :=
  mul_nonneg (N.positive e).le (Finset.prod_nonneg fun i _ => pow_nonneg (hu i) _)

theorem production_nonneg (hu : ∀ i, 0 ≤ u i) (i : S) : 0 ≤ N.production u i :=
  Finset.sum_nonneg fun e _ => mul_nonneg (N.flux_nn hu e) (Nat.cast_nonneg _)

theorem consumption_nonneg (hu : ∀ i, 0 ≤ u i) (i : S) : 0 ≤ N.consumption u i :=
  Finset.sum_nonneg fun e _ => mul_nonneg (N.flux_nn hu e) (Nat.cast_nonneg _)

/-- A loss of species i consumes at least one copy of i. Extracting one
source factor controls the entire loss even at zero concentration. -/
theorem consumption_bound {B : ℝ} (hb : 1 ≤ B) (hu : ∀ i, 0 ≤ u i)
    (hub : ∀ i, u i ≤ B) (i : S) :
    N.consumption u i ≤ N.consumption (fun _ => B) i * u i := by
  unfold consumption
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e _
  by_cases h : 0 < N.src e i
  · have hf := mul_le_mul_of_nonneg_left
      (monomial_factor_bound (N.src e) i h hb hu hub) (N.positive e).le
    rw [mul_left_comm, mul_comm (u i)] at hf
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hf (Nat.cast_nonneg _)
  · simp [Nat.eq_zero_of_not_pos h]

/-- A single coefficient suffices for every species and every state in the box. -/
theorem consumption_uniform {B : ℝ} (hb : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : S → ℝ, (∀ i, 0 ≤ u i) → (∀ i, u i ≤ B) →
      ∀ i, N.consumption u i ≤ C * u i := by
  let f := N.consumption (fun _ => B)
  have hn (j) : 0 ≤ f j := N.consumption_nonneg (fun _ => zero_le_one.trans hb) j
  refine ⟨1 + ∑ j, f j, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun j _ => hn j)),
    fun z hz hzb i => ?_⟩
  exact (N.consumption_bound hb hz hzb i).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)) (hz i))

/-- An enabled arrow strictly increasing i makes the total production positive.
An empty source gives a unit monomial. -/
theorem enabled_production (hu : ∀ i, 0 ≤ u i) {e : I}
    (he : N.Enabled {j | 0 < u j} e) {i : S} (hi : N.src e i < N.dst e i) :
    0 < N.production u i := by
  have hm : 0 < monomial u (N.src e) := by
    apply Finset.prod_pos
    intro j _
    rcases Nat.eq_zero_or_pos (N.src e j) with h|h
    · rw [h,pow_zero]
      exact one_pos
    · exact pow_pos (he j h) _
  exact Finset.sum_pos' (fun a _ => mul_nonneg (N.flux_nn hu a) (Nat.cast_nonneg _))
    ⟨e,Finset.mem_univ e,mul_pos (mul_pos (N.positive e) hm)
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi))⟩

/-- Vanishing production at each missing species forces closure of the positive support. -/
theorem closed_of_production_zero (hu : ∀ i, 0 ≤ u i)
    (h : ∀ i, u i = 0 → N.production u i = 0) :
    N.ClosedSupport {i | 0 < u i} := by
  intro e he i hi
  change 0 < u i
  by_contra hn
  have hs : N.src e i = 0 := Nat.eq_zero_of_not_pos fun h' => hn (he i h')
  exact (N.enabled_production hu he (i := i) (by rw [hs]; exact hi)).ne' (h i (le_antisymm (le_of_not_gt hn) (hu i)))

/-- A common lower threshold on all required inputs gives the explicit positive
production floor needed for the finite-window argument. -/
theorem production_floor (hu : ∀ i, 0 ≤ u i) {e : I} {i : S} {b : ℝ}
    (hb : 0 < b) (he : ∀ j, 0 < N.src e j → b ≤ u j) (hi : N.src e i < N.dst e i) :
    0 < N.flux (fun _ => b) e ∧ N.flux (fun _ => b) e ≤ N.production u i := by
  have hf : N.flux (fun _ => b) e ≤ N.flux u e := by
    apply mul_le_mul_of_nonneg_left _ (N.positive e).le
    apply Finset.prod_le_prod₀ (fun _ _ => pow_nonneg hb.le _)
    intro j _
    rcases Nat.eq_zero_or_pos (N.src e j) with h|h
    · simp [h]
    · exact pow_le_pow_left₀ hb.le (he j h) _
  refine ⟨mul_pos (N.positive e) (Finset.prod_pos fun _ _ => pow_pos hb _),hf.trans ?_⟩
  have h1 : (1:ℝ) ≤ ((N.dst e i - N.src e i : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.sub_pos_of_lt hi)
  exact (le_mul_of_one_le_right (N.flux_nn hu e) h1).trans
    (Finset.single_le_sum (f := fun a => N.flux u a * ((N.dst a i - N.src a i : ℕ) : ℝ))
      (fun a _ => mul_nonneg (N.flux_nn hu a) (Nat.cast_nonneg _)) (Finset.mem_univ e))

end SpatialRDAttractor.Network

