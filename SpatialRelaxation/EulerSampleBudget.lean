module

public import SpatialRelaxation.EulerGridNode

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {τ T : ℝ} {u : ℝ × (Fin n → ℝ) → ℝ}

private theorem cell_restrict (tp : 0 < τ) (m : ℕ) (mt : m*τ = T)
    (hu : MemLp u 2 (cylMeasure U T)) (j : ℕ) (hj : j < m) :
    volume.real (gridCell τ j) = τ ∧
    MemLp u 2 ((volume.restrict (gridCell τ j)).prod (domainMeasure U)) := by
  have jt : ((j:ℝ)+1)*τ ≤ T := (mul_le_mul_of_nonneg_right
    (show (j:ℝ)+1 ≤ m by exact_mod_cast (show j+1 ≤ m from hj)) tp.le).trans mt.le
  have sub : gridCell τ j ⊆ Ico 0 T := Ico_subset_Ico (by positivity) jt
  refine ⟨?_,hu.mono_measure (Measure.prod_mono (Measure.restrict_mono sub le_rfl) le_rfl)⟩
  rw [gridCell,Real.volume_real_Ico_of_le (by rw [add_mul,one_mul]; exact le_add_of_nonneg_right tp.le)]
  ring

theorem euler_sample_mem (tp : 0 < τ) (m : ℕ) (mt : m*τ = T)
    (hu : MemLp u 2 (cylMeasure U T)) (j : ℕ) :
    MemLp (gridNode τ m 0 0 u j) 2 (domainMeasure U) := by
  cases j with
  | zero => exact memLp_const (0:ℝ)
  | succ j =>
    by_cases hj : j < m
    · obtain ⟨size,mem⟩ := cell_restrict tp m mt hu j hj
      simp only [gridNode,ite_eq_left hj,zero_add]
      exact (euler_cell_average measurableSet_Ico (size.symm ▸ tp) mem).1
    simp only [gridNode,ite_eq_right hj]
    exact memLp_const (0:ℝ)

private theorem shift_sum (m : ℕ) (F : ℕ → ℝ) (nn : ∀ i, 0 ≤ F i)
    (zero : ∀ i, m < i → F i = 0) (l : ℕ) :
    ∑ j ∈ Finset.range m, F (j+l) ≤ ∑ j ∈ Finset.range (m+1), F j := by
  have left : ∑ j ∈ Finset.range m, F (j+l) ≤ ∑ j ∈ Finset.range (l+m), F j := by
    rw [Finset.sum_range_add]
    simpa only [add_comm] using
      (le_add_of_nonneg_left (a := ∑ j ∈ Finset.range m, F (l+j))
        (Finset.sum_nonneg (s := Finset.range l) (f := F) fun i _ => nn i))
  cases l with
  | zero =>
    rw [zero_add] at left
    rw [Finset.sum_range_succ]
    exact left.trans (le_add_of_nonneg_right (nn m))
  | succ l =>
    rw [show l+1+m = m+1+l by omega,Finset.sum_range_add,
      Finset.sum_eq_zero (f := fun j => F (m+1+j)) (fun j _ => zero _ (by omega)),add_zero] at left
    exact left

theorem euler_sample_budget (tp : 0 < τ) (m : ℕ) (mt : m*τ = T)
    (hu : MemLp u 2 (cylMeasure U T)) (l : ℕ) :
    τ * ∑ j ∈ Finset.range m, ∫ x, (gridNode τ m 0 0 u (j+l) x)^2 ∂domainMeasure U ≤
      ∫ z, (u z)^2 ∂cylMeasure U T := by
  let F := fun j => ∫ x, (gridNode τ m 0 0 u j x)^2 ∂domainMeasure U
  let G := fun t => ∫ x, (u (t,x))^2 ∂domainMeasure U
  have hi := hu.integrable_sq
  unfold cylMeasure at hi ⊢
  have gi : IntegrableOn G (Ico 0 T) := hi.integral_prod_left
  have step (k : ℕ) (hk : k ≤ m) :
      τ * ∑ j ∈ Finset.range (k+1), F j ≤ ∫ t in Ico (0:ℝ) (k*τ), G t := by
    induction k with
    | zero => simp [F,gridNode]
    | succ k ih =>
      have a : 0 ≤ (k:ℝ)*τ := by positivity
      have b := mul_le_mul_of_nonneg_right (lt_add_one (k:ℝ)).le tp.le
      have c : ((k:ℝ)+1)*τ ≤ T := (mul_le_mul_of_nonneg_right
        (show (k:ℝ)+1 ≤ m by exact_mod_cast hk) tp.le).trans mt.le
      have il := gi.mono_set (Ico_subset_Ico le_rfl (b.trans c))
      have ir := gi.mono_set (Ico_subset_Ico a c)
      rw [Nat.cast_succ,← Ico_union_Ico_eq_Ico a b,
        setIntegral_union (Set.disjoint_left.mpr fun _ h t => not_lt_of_ge t.1 h.2)
          measurableSet_Ico il ir,Finset.sum_range_succ,mul_add]
      refine add_le_add (ih (by omega)) ?_
      obtain ⟨size,mem⟩ := cell_restrict tp m mt hu k hk
      have e := (euler_cell_average (s := gridCell τ k) measurableSet_Ico
        (by rw [size]; exact tp) mem).2
      rw [size,integral_prod _ mem.integrable_sq] at e
      simp only [F,gridNode,ite_eq_left (show k < m from hk),zero_add]
      exact e
  have zero (j : ℕ) (hj : m < j) : F j = 0 := by
    cases j with
    | zero => omega
    | succ i => simp [F,gridNode,show ¬i < m by omega]
  rw [integral_prod _ hi]
  have bound := step m le_rfl
  rw [mt] at bound
  exact (mul_le_mul_of_nonneg_left (shift_sum m F
    (fun _ => integral_nonneg fun _ => sq_nonneg _) zero l) tp.le).trans bound

end SpatialRDAttractor.Entry
