module

public import SpatialRelaxation.Seed
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! The catalytic cycle and reversible branch of Section 6. -/

@[expose] public section

namespace SpatialRDAttractor.Cycle

variable {k γ : ℝ} (hk : 0 < k) (hg : 0 < γ)

/-- Species are ordered A, B, C. The first three arrows run around the cycle
C → A+C → B+C → C. The last two implement C ⇌ 2C. -/
noncomputable def network (hk : 0 < k) (hg : 0 < γ) : Network (Fin 3) (Fin 5) where
  src := ![![0,0,1], ![1,0,1], ![0,1,1], ![0,0,1], ![0,0,2]]
  dst := ![![1,0,1], ![0,1,1], ![0,0,1], ![0,0,2], ![0,0,1]]
  k := ![k,k,k,γ,γ]
  positive := by intro e; fin_cases e <;> first | exact hk | exact hg

/-- Equation (6.1), reaction terms obtained by summing the five mass-action fluxes. -/
theorem field (u : Fin 3 → ℝ) :
    (network hk hg).field u =
      ![k * u 2 * (1 - u 0), k * u 2 * (u 0 - u 1), γ * u 2 * (1 - u 2)] := by
  funext i
  fin_cases i <;>
    simp [Network.field, Network.flux, Network.monomial, Fin.sum_univ_succ,
      Fin.prod_univ_succ, network] <;> ring

/-- The unit concentration vector balances each complex. -/
theorem balanced : (network hk hg).Balanced 1 := by
  refine ⟨fun _ => one_pos, fun f => ?_⟩
  simp [Network.flux, Network.monomial, Fin.sum_univ_succ, network]
  ring

/-- There is no nonzero invariant, so all means have the same class. -/
theorem full_class (u v : Fin 3 → ℝ) : (network hk hg).SameClass u v := by
  intro w hw
  have h0 := hw 0
  have h1 := hw 2
  have h2 := hw 3
  norm_num [network, Fin.sum_univ_succ] at h0 h1 h2
  simp [Fin.sum_univ_succ, h0, h1, h2]

/-- The siphons are precisely the sets containing the catalyst. -/
theorem siphon_iff (Z : Finset (Fin 3)) : (network hk hg).Siphon Z ↔ 2 ∈ Z := by
  constructor
  · intro hz
    have ha (h : 0 ∈ Z) : 2 ∈ Z := by
      obtain ⟨i,hi,hp⟩ := hz.2 0 ⟨0,h,by exact Nat.zero_lt_succ _⟩
      fin_cases i <;> first | exact hi | exact False.elim ((by decide : ¬ 0 < 0) hp)
    obtain ⟨i,hi⟩ := hz.1
    fin_cases i
    · exact ha hi
    · obtain ⟨j,hj,hp⟩ := hz.2 1 ⟨1,hi,by exact Nat.zero_lt_succ _⟩
      fin_cases j
      · exact ha hj
      · exact False.elim ((by decide : ¬ 0 < 0) hp)
      · exact hj
    · exact hi
  · intro h
    refine ⟨⟨2,h⟩,fun e _ => ⟨2,h,?_⟩⟩
    fin_cases e <;> exact Nat.zero_lt_succ _

/-- Seeding of nonnegative means is equivalent to positive catalyst mean. -/
theorem seeded_iff {m : Fin 3 → ℝ} (hm : ∀ i, 0 ≤ m i) :
    (network hk hg).Seeded m ↔ 0 < m 2 := by
  constructor
  · intro h
    simpa using h {2} ((siphon_iff hk hg _).mpr (Finset.mem_singleton_self _))
  · intro h Z hZ
    exact Finset.sum_pos' (fun i _ => hm i) ⟨2,(siphon_iff hk hg Z).mp hZ,h⟩

/-- All spatially constant reaction equilibria are given by the catalyst-free
plane together with the single point (1,1,1). -/
theorem field_zero_iff (u : Fin 3 → ℝ) :
    (network hk hg).field u = 0 ↔ u 2 = 0 ∨ u = 1 := by
  rw [field]
  constructor
  · intro h
    by_cases hc : u 2 = 0
    · exact .inl hc
    have h0 : k * u 2 * (1 - u 0) = 0 := congrFun h 0
    have h1 : k * u 2 * (u 0 - u 1) = 0 := congrFun h 1
    have h2 : γ * u 2 * (1 - u 2) = 0 := congrFun h 2
    have ha := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hk.ne' hc))
    have hb := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hk.ne' hc))
    have hz := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero hg.ne' hc))
    right
    funext i
    fin_cases i
    · exact ha.symm
    · exact (ha.trans hb).symm
    · exact hz.symm
  · rintro (h | rfl) <;> funext i <;> fin_cases i <;> simp_all

end SpatialRDAttractor.Cycle

