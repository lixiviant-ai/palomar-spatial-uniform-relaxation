module

public import SpatialRelaxation.Seed

@[expose] public section

namespace SpatialRDAttractor.Network

variable {S E : Type*} (N : Network S E)

/-- Retain exactly the enabled arrows, with their original labels as
subtype elements. The ambient space still includes the inactive species. -/
def active (P : Set S) : Network S {e // N.Enabled P e} where
  src e := N.src e.val
  dst e := N.dst e.val
  k e := N.k e.val
  positive e := N.positive e.val

variable [Fintype S] {P : Set S} {q u v : S → ℝ}

section
variable [Fintype E] [Fintype {e // N.Enabled P e}]

theorem active_balanced (hp : N.ClosedSupport P) (hq : N.Balanced q) :
    (N.active P).Balanced q := by
  classical
  refine ⟨hq.1,?_⟩
  intro f
  have mem (e : E) : e ∈ Finset.univ.filter (N.Enabled P) ↔ N.Enabled P e := by simp
  exact (Finset.sum_subtype _ mem (fun e => N.flux q e * f (N.src e))).symm.trans
    ((hp.balance_on_face hq f).trans
      (Finset.sum_subtype _ mem (fun e => N.flux q e * f (N.dst e))))

end

theorem active_field_eq [Fintype E] (P : Set S) [Fintype {e // N.Enabled P e}]
    (hu : ∀ i ∉ P, u i = 0) : (N.active P).field u = N.field u := by
  classical
  funext i
  have mem (e : E) : e ∈ Finset.univ.filter (N.Enabled P) ↔ N.Enabled P e := by simp
  refine (Finset.sum_subtype _ mem
    (fun e => N.flux u e * ((N.dst e i : ℝ) - (N.src e i : ℝ)))).symm.trans ?_
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro e he hn
  rw [disabled_flux_zero hu (mt (mem e).mpr hn),zero_mul]

theorem active_field_congr (P : Set S) [Fintype {e // N.Enabled P e}]
    (eq : ∀ i ∈ P, u i = v i) : (N.active P).field u = (N.active P).field v := by
  funext i
  apply Finset.sum_congr rfl
  intro e _
  apply congrArg (· * _)
  apply congrArg ((N.active P).k e * ·)
  apply Finset.prod_congr rfl
  intro j _
  by_cases a : 0 < N.src e.val j
  · rw [eq j (e.property j a)]
  · change u j ^ N.src e.val j = v j ^ N.src e.val j
    rw [Nat.eq_zero_of_not_pos a,pow_zero,pow_zero]

omit [Fintype S] in
private theorem active_change_zero (hp : N.ClosedSupport P) {i : S} (hi : i ∉ P)
    (e : {e // N.Enabled P e}) :
    ((N.active P).dst e i : ℝ) - ((N.active P).src e i : ℝ) = 0 := by
  have hs : N.src e.val i = 0 := Nat.eq_zero_of_not_pos fun h => hi (e.property i h)
  have hd : N.dst e.val i = 0 := Nat.eq_zero_of_not_pos fun h => hi (hp _ e.property i h)
  simp [active,hs,hd]

theorem active_field_zero [Fintype {e // N.Enabled P e}] (hp : N.ClosedSupport P)
    (u : S → ℝ) {i : S} (hi : i ∉ P) : (N.active P).field u i = 0 := by
  exact Finset.sum_eq_zero fun e _ => by rw [N.active_change_zero hp hi e,mul_zero]

/-- A missing coordinate is a separate conserved quantity in the reduced
network, so the auxiliary positive value is fixed by compatibility. -/
theorem active_sameClass (hp : N.ClosedSupport P) (cls : (N.active P).SameClass u v)
    {i : S} (hi : i ∉ P) : u i = v i := by
  classical
  let w := fun j => if j = i then (1:ℝ) else 0
  have inv : (N.active P).Invariant w := by
    intro e
    simpa [w] using N.active_change_zero hp hi e
  exact sub_eq_zero.mp (by simpa [w] using cls w inv)

end SpatialRDAttractor.Network
