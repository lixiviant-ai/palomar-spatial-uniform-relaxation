module

public import SpatialRelaxation.PresenceTest
public import SpatialRelaxation.TensorLimit

@[expose] public section
open Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
open EntropyCutoff

variable {S : Type*} [Fintype S] {q : S → ℝ}

/-- The same box and the same cutoff work for every logarithmic scale and species. -/
theorem presence_cutoff (hq : ∀ i, 0 < q i) {H ε : ℝ} (hh : 0 < H) (he : 0 < ε) :
    ∃ (K : ℝ) (X : (S → ℝ) → ℝ), 1 ≤ K ∧ ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      (∀ z : S → ℝ, (∀ i, 0 ≤ z i) →
        X =ᶠ[𝓝 z] (fun u => chi (shiftedH q u ε / H)) ∧ X z ∈ Icc (0:ℝ) 1 ∧
        ((∀ i, z i ≤ K) ∨ X =ᶠ[𝓝 z] fun _ => 0)) ∧
      ∀ i : S, ∀ δ : ℝ, 0 < δ → ∃ f g : (S → ℝ) → ℝ,
        ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
        ∀ z : S → ℝ, (∀ j, 0 ≤ z j) →
          f =ᶠ[𝓝 z] (fun u => X u * logPresence K δ (u i)) ∧
          g =ᶠ[𝓝 z] (fun u => X u ^ 2 * logPresence K δ (u i)) ∧
          f z ∈ Icc (0:ℝ) 1 ∧ g z ∈ Icc (0:ℝ) 1 := by
  obtain ⟨K,hK,box⟩ := entropy_box hq (2*H)
  obtain ⟨X,sm,kg,eq⟩ := compact_chi_test hq hh he
  have bounds (z : S → ℝ) (hz : ∀ i, 0 ≤ z i) :
      X z ∈ Icc (0:ℝ) 1 ∧ ((∀ i, z i ≤ K) ∨ X =ᶠ[𝓝 z] fun _ => 0) := by
    refine ⟨by rw [(eq z hz).eq_of_nhds]; exact chi_bound _, ?_⟩
    by_cases hc : shiftedH q z ε ≤ 2*H
    · have b := box (fun i => z i + ε) (fun i => add_nonneg (hz i) he.le) hc
      exact Or.inl fun i => (le_add_of_nonneg_right he.le).trans (b i)
    right
    have cont : ContinuousAt (fun u => shiftedH q u ε) z :=
      ((shiftedH_smooth hq).continuousOn.continuousAt
        (by
          have ev : ∀ᶠ u : S → ℝ in 𝓝 z, ∀ i, 0 < u i + ε := by
            rw [eventually_all]
            exact fun i => (((continuous_apply i).add continuous_const).tendsto z).eventually
              (lt_mem_nhds (add_pos_of_nonneg_of_pos (hz i) he))
          exact ev))
    filter_upwards [eq z hz, cont.eventually (lt_mem_nhds (lt_of_not_ge hc))] with u hu h
    exact hu.trans (chi_zero ((le_div_iff₀ hh).mpr h.le))
  refine ⟨K,X,hK,sm,kg,fun z hz => ⟨eq z hz,bounds z hz⟩,?_⟩
  intro i δ hd
  obtain ⟨f,sf,kf,ef⟩ := compact_log_test sm kg i K hd
  have ks : HasCompactSupport (fun u => X u ^ 2) := by
    simp only [sq]
    exact kg.mul_right
  obtain ⟨g,sg,kg',eg⟩ := compact_log_test (sm.pow 2) ks i K hd
  refine ⟨f,g,sf,kf,sg,kg',fun z hz => ⟨ef z hz,eg z hz,?_⟩⟩
  rw [(ef z hz).eq_of_nhds,(eg z hz).eq_of_nhds]
  obtain ⟨hx,b|b⟩ := bounds z hz
  · have hg := logPresence_bounds (zero_lt_one.trans_le hK) hd (hz i) (b i)
    exact ⟨⟨mul_nonneg hx.1 hg.1,(mul_le_of_le_one_left hg.1 hx.2).trans hg.2⟩,
      ⟨mul_nonneg (sq_nonneg _) hg.1,(mul_le_of_le_one_left hg.1 (pow_le_one₀ hx.1 hx.2)).trans hg.2⟩⟩
  · simp [b.eq_of_nhds]

/-- The cutoff eventually equals one at each fixed finite state. -/
theorem presence_exhaust (hq : ∀ i, 0 < q i) {H ε : ℕ → ℝ}
    (hh : Tendsto H atTop atTop) (he : Tendsto ε atTop (𝓝 0)) (z : S → ℝ) :
    ∀ᶠ j in atTop, chi (shiftedH q z (ε j) / H j) = 1 := by
  have ht := (tendsto_shiftedH hq z he).div_atTop hh
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with j hj
  exact chi_one hj.le

end SpatialRDAttractor.Entry

