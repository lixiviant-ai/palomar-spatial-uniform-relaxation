module

public import SpatialRelaxation.Network
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.FunProp

/-! Support propagation for finite networks, including arrows with empty source. -/

@[expose] public section

open Filter Topology

namespace SpatialRDAttractor.Network

variable {S I : Type*} (N : Network S I)

/-- An arrow producing any member of a siphon must consume a member of that siphon. -/
def Siphon (Z : Finset S) : Prop :=
  Z.Nonempty ∧ ∀ e, (∃ i ∈ Z, 0 < N.dst e i) → ∃ i ∈ Z, 0 < N.src e i

/-- The initial means put strictly positive total mass in each siphon. -/
def Seeded (m : S → ℝ) : Prop :=
  ∀ Z : Finset S, N.Siphon Z → 0 < ∑ i ∈ Z, m i

/-- Every input of the arrow belongs to the given support. -/
def Enabled (P : Set S) (e : I) : Prop :=
  ∀ i, 0 < N.src e i → i ∈ P

/-- No enabled arrow can produce a species outside this set. -/
def ClosedSupport (P : Set S) : Prop :=
  ∀ e, N.Enabled P e → ∀ i, 0 < N.dst e i → i ∈ P

/-- Least closed support containing the initial set. -/
def closure (P : Set S) : Set S :=
  {i | ∀ Q : Set S, P ⊆ Q → N.ClosedSupport Q → i ∈ Q}

theorem subset_closure (P : Set S) : P ⊆ N.closure P :=
  fun _ hi _ h _ => h hi

theorem closed_closure (P : Set S) : N.ClosedSupport (N.closure P) :=
  fun e he i hi Q hs hc => hc e (fun j hj => he j hj Q hs hc) i hi

theorem Siphon.closed_compl {N : Network S I} {Z : Finset S} (h : N.Siphon Z) :
    N.ClosedSupport (↑Z : Set S)ᶜ := by
  intro e he i hi hmem
  obtain ⟨j,hj,hpos⟩ := h.2 e ⟨i,hmem,hi⟩
  exact he j hpos hj

variable [Fintype S]

theorem absent_siphon {P : Set S} (h : N.ClosedSupport P) (hp : P ≠ Set.univ) :
    ∃ Z : Finset S, N.Siphon Z ∧ ∀ i ∈ Z, i ∉ P := by
  classical
  let Z := Finset.univ.filter fun i => i ∉ P
  have hz (i : S) : i ∈ Z ↔ i ∉ P := by simp [Z]
  refine ⟨Z, ⟨?_, ?_⟩, fun i => (hz i).mp⟩
  · obtain ⟨i,hi⟩ := Set.nonempty_compl.mpr hp
    exact ⟨i,(hz i).mpr hi⟩
  · rintro e ⟨i,hi,hi'⟩
    by_contra! hno
    apply (hz i).mp hi
    apply h e _ i hi'
    intro j hj
    by_contra hj'
    exact (not_lt_of_ge (hno j ((hz j).mpr hj'))) hj

/-- Full propagation from the positive coordinates is equivalent to the siphon criterion. -/
theorem seeded_iff_closure {m : S → ℝ} (hm : ∀ i, 0 ≤ m i) :
    N.Seeded m ↔ N.closure {i | 0 < m i} = Set.univ := by
  constructor
  · intro h
    by_contra hp
    obtain ⟨Z,hZ,ha⟩ := N.absent_siphon (N.closed_closure _) hp
    exact (h Z hZ).not_ge (Finset.sum_nonpos fun i hi =>
      le_of_not_gt fun ht => ha i hi (N.subset_closure _ ht))
  · intro h Z hZ
    apply Finset.sum_pos' (fun i _ => hm i)
    by_contra! hn
    obtain ⟨i,hi⟩ := hZ.1
    have hh : i ∈ N.closure {j | 0 < m j} := h.symm ▸ Set.mem_univ i
    exact hh _ (fun j hj hj' => (not_lt_of_ge (hn j hj')) hj) hZ.closed_compl hi

/-- A common positive siphon margin already gives full propagation from the
coordinates at least the margin divided by the species count. -/
theorem margin_closure {m : S → ℝ} {γ : ℝ} (hg : 0 < γ)
    (h : ∀ Z, N.Siphon Z → γ ≤ ∑ i ∈ Z, m i) :
    N.closure {i | γ / Fintype.card S ≤ m i} = Set.univ := by
  by_contra hp
  obtain ⟨Z,hZ,ha⟩ := N.absent_siphon (N.closed_closure _) hp
  obtain ⟨i,hi⟩ := hZ.1
  let : Nonempty S := ⟨i⟩
  have hc : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb (j) (hj : j ∈ Z) : m j < γ / Fintype.card S :=
    lt_of_not_ge fun ht => ha j hj (N.subset_closure _ ht)
  apply (h Z hZ).not_gt
  calc
    _ < ∑ _j ∈ Z, γ / (Fintype.card S : ℝ) :=
      Finset.sum_lt_sum (fun j hj => (hb j hj).le) ⟨i,hi,hb i hi⟩
    _ = Z.card * (γ / (Fintype.card S : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card S : ℝ) * (γ / Fintype.card S) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ Z) (by positivity)
    _ = γ := by field_simp


/-- Simultaneous support expansion after a specified number of rounds. -/
def rounds (P : Set S) : ℕ → Set S
  | 0 => P
  | n + 1 => rounds P n ∪ {i | ∃ e, N.Enabled (rounds P n) e ∧ 0 < N.dst e i}

omit [Fintype S] in
theorem rounds_le_closure (P : Set S) (n : ℕ) : N.rounds P n ⊆ N.closure P := by
  induction n with
  | zero => exact N.subset_closure P
  | succ n ih =>
    rintro i (hi | ⟨e,he,hi⟩)
    · exact ih hi
    · exact N.closed_closure P e (fun j hj => ih (he j hj)) i hi

omit [Fintype S] in
theorem rounds_mono (P : Set S) : Monotone (N.rounds P) :=
  monotone_nat_of_le_succ fun _ _ h => Or.inl h

/-- The number of species bounds the number of simultaneous rounds needed. -/
theorem rounds_eq_closure (P : Set S) :
    N.rounds P (Fintype.card S) = N.closure P := by
  have step (n : ℕ) : N.rounds P n = N.closure P ∨ n ≤ (N.rounds P n).ncard := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      have hm := N.rounds_mono P (Nat.le_succ n)
      by_cases hr : N.rounds P (n+1) ⊆ N.rounds P n
      · have hclosed : N.ClosedSupport (N.rounds P n) :=
          fun e he i hi => hr (Or.inr ⟨e,he,hi⟩)
        have hsub : P ⊆ N.rounds P n := N.rounds_mono P (Nat.zero_le n)
        exact Or.inl (Set.Subset.antisymm (N.rounds_le_closure P _)
          (fun _ hi => hm (hi _ hsub hclosed)))
      · rcases ih with ih | ih
        · exact Or.inl (Set.Subset.antisymm (N.rounds_le_closure P _)
            (ih ▸ hm : N.closure P ⊆ N.rounds P (n+1)))
        · exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt ih (Set.ncard_lt_ncard (show N.rounds P n ⊂ N.rounds P (n+1) from ⟨hm,hr⟩))))
  rcases step (Fintype.card S) with h | h
  · exact h
  by_contra hn
  have hlt := Set.ncard_lt_ncard (show N.rounds P (Fintype.card S) ⊂ N.closure P from ⟨N.rounds_le_closure P _, fun hr => hn (Set.Subset.antisymm (N.rounds_le_closure P _) hr)⟩)
  have hb := (N.closure P).ncard_le_card
  rw [Nat.card_eq_fintype_card] at hb
  exact (not_lt_of_ge (hb.trans h)) hlt


/-- An enabled reaction can be run to a positive extent while preserving
positive coordinates and all linear conservation laws. -/
theorem positive_extent {m : S → ℝ} (hm : ∀ i, 0 ≤ m i)
    {e : I} (he : N.Enabled {i | 0 < m i} e) :
    ∃ t : ℝ, 0 < t ∧
      let v := fun i => m i + t * ((N.dst e i : ℝ) - (N.src e i : ℝ))
      (∀ i, 0 ≤ v i) ∧ (∀ i, 0 < m i ∨ 0 < N.dst e i → 0 < v i) ∧ N.SameClass v m := by
  let d := fun i => (N.dst e i : ℝ) - (N.src e i : ℝ)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < m i → 0 < m i + t * d i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases h : 0 < m i
    · have hc : Continuous (fun t : ℝ => m i + t * d i) := by fun_prop
      have hp : 0 < m i + 0 * d i := by simpa only [zero_mul, add_zero] using h
      exact ((hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually
        (Ioi_mem_nhds hp)).mono fun _ ht _ => ht
    · exact Eventually.of_forall fun _ hi => (h hi).elim
  obtain ⟨t,ht,h⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and hsmall).exists
  change 0 < t at ht
  have hzero (i) (hi : ¬ 0 < m i) : d i = N.dst e i := by
    have hs : N.src e i = 0 := Nat.eq_zero_of_not_pos fun hp => hi (he i hp)
    simp [d, hs]
  refine ⟨t,ht,?_,?_,?_⟩
  · intro i
    change 0 ≤ m i + t * d i
    by_cases hi : 0 < m i
    · exact (h i hi).le
    · rw [hzero i hi]
      exact add_nonneg (hm i) (by positivity)
  · intro i hp
    change 0 < m i + t * d i
    by_cases hi : 0 < m i
    · exact h i hi
    · rw [hzero i hi]
      exact add_pos_of_nonneg_of_pos (hm i) (mul_pos ht (by exact_mod_cast hp.resolve_left hi))
  · intro w hw
    change ∑ i, w i * (m i + t * d i - m i) = 0
    calc
      _ = t * ∑ i, w i * d i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [show ∑ i, w i * d i = 0 from hw e, mul_zero]

/-- With at most one step per initially missing species, enabled reactions
can yield a strictly positive point in the compatibility class. -/
theorem seeded_positive_compatible {m : S → ℝ} (hm : ∀ i, 0 ≤ m i) (hs : N.Seeded m) :
    ∃ v : S → ℝ, (∀ i, 0 < v i) ∧ N.SameClass v m := by
  classical
  have hc := (N.seeded_iff_closure hm).mp hs
  suffices aux : ∀ k : ℕ, ∀ u : S → ℝ, (∀ i, 0 ≤ u i) → N.SameClass u m →
      {i | 0 < m i} ⊆ {i | 0 < u i} → {i | ¬ 0 < u i}.ncard ≤ k →
      ∃ v : S → ℝ, (∀ i, 0 < v i) ∧ N.SameClass v m by
    exact aux _ m hm (fun w _ => by simp) (Set.Subset.refl _) le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hu hclass hsub hk
    by_cases hclosed : N.ClosedSupport {i | 0 < u i}
    · refine ⟨u, fun i => ?_, hclass⟩
      have hi : i ∈ N.closure {j | 0 < m j} := by rw [hc]; exact Set.mem_univ _
      exact hi _ hsub hclosed
    unfold ClosedSupport at hclosed
    push Not at hclosed
    obtain ⟨e,he,i,hi,hi'⟩ := hclosed
    obtain ⟨t,_,hv,hpos,hstep⟩ := N.positive_extent hu he
    let v := fun j => u j + t * ((N.dst e j : ℝ) - (N.src e j : ℝ))
    have hst : {j | ¬ 0 < v j} ⊂ {j | ¬ 0 < u j} :=
      ⟨fun j hj hj' => hj (hpos j (.inl hj')), fun hs' => @hs' i hi' (hpos i (.inr hi))⟩
    refine ih _ (lt_of_lt_of_le (Set.ncard_lt_ncard hst) hk) v hv ?_
      (fun j hj => hpos j (.inl (hsub hj))) le_rfl
    intro w hw
    calc
      _ = ∑ j, w j * (v j - u j) + ∑ j, w j * (u j - m j) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [hclass w hw, add_zero]; exact hstep w hw


variable {N : Network S I} {P : Set S}

/-- Sources involving a species outside the face have zero flux on the face. -/
theorem disabled_flux_zero {u : S → ℝ} (hu : ∀ i, i ∉ P → u i = 0)
    {e : I} (he : ¬ N.Enabled P e) : N.flux u e = 0 := by
  unfold Enabled at he
  push Not at he
  obtain ⟨i,hi,hi'⟩ := he
  unfold flux monomial
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hu i hi', zero_pow hi.ne']), mul_zero]

variable [Fintype I]

/-- The mass-action vector field is tangent to a closed face. -/
theorem ClosedSupport.field_eq_zero (hc : N.ClosedSupport P)
    {u : S → ℝ} (hu : ∀ i, i ∉ P → u i = 0) {i : S} (hi : i ∉ P) :
    N.field u i = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  by_cases he : N.Enabled P e
  · have hs : N.src e i = 0 := Nat.eq_zero_of_not_pos fun h => hi (he i h)
    have hd : N.dst e i = 0 := Nat.eq_zero_of_not_pos fun h => hi (hc e he i h)
    simp [hs, hd]
  · rw [disabled_flux_zero hu he, zero_mul]

/-- Balance forbids arrows entering a closed face from the outside.
Test the complex balance identity against the indicator of supported complexes. -/
theorem ClosedSupport.reverse {q : S → ℝ} (hc : N.ClosedSupport P) (hq : N.Balanced q) (e : I)
    (he : ∀ i, 0 < N.dst e i → i ∈ P) : N.Enabled P e := by
  classical
  let f := fun a : S → ℕ => if (∀ i, 0 < a i → i ∈ P) then (1 : ℝ) else 0
  have hp (j) : 0 < N.flux q j :=
    mul_pos (N.positive j) (Finset.prod_pos fun i _ => pow_pos (hq.1 i) _)
  by_contra hn
  refine (ne_of_lt (Finset.sum_lt_sum ?_ ⟨e,Finset.mem_univ e,?_⟩)) (hq.2 f)
  · intro j _
    apply mul_le_mul_of_nonneg_left _ (hp j).le
    by_cases hj : N.Enabled P j
    · unfold Enabled at hj
      simp only [f, ite_eq_left hj, ite_eq_left (hc j hj), le_refl]
    · unfold Enabled at hj
      simp only [f, ite_eq_right hj]
      split <;> norm_num
  · unfold Enabled at hn
    simpa only [f, ite_eq_right hn, ite_eq_left he, mul_zero, mul_one] using hp e

/-- The balance identity restricted to enabled reactions. -/
theorem ClosedSupport.balance_on_face {q : S → ℝ} (hc : N.ClosedSupport P) (hq : N.Balanced q)
    (f : (S → ℕ) → ℝ) [DecidablePred (N.Enabled P)] :
    ∑ e ∈ Finset.univ.filter (N.Enabled P), N.flux q e * f (N.src e) =
    ∑ e ∈ Finset.univ.filter (N.Enabled P), N.flux q e * f (N.dst e) := by
  classical
  let g := fun a : S → ℕ => if (∀ i, 0 < a i → i ∈ P) then f a else 0
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Eq.trans ?_ ((hq.2 g).trans ?_)
  · apply Finset.sum_congr rfl
    intro e _
    by_cases he : N.Enabled P e
    · rw [ite_eq_left he, show g (N.src e) = _ from ite_eq_left (show ∀ i, 0 < N.src e i → i ∈ P from he)]
    · rw [ite_eq_right he, show g (N.src e) = 0 from ite_eq_right (show ¬ ∀ i, 0 < N.src e i → i ∈ P from he),
        mul_zero]
  · apply Finset.sum_congr rfl
    intro e _
    by_cases he : N.Enabled P e
    · simp only [g, ite_eq_left he, ite_eq_left (hc e he)]
    · simp [g, he, mt (hc.reverse hq e) he]

end SpatialRDAttractor.Network


