module

public import SpatialRelaxation.CycleSpectrumModes

/-! Jordan index on the leading line of the catalytic cycle. -/

@[expose] public section

namespace SpatialRDAttractor.Cycle

variable {k γ : ℝ} (hk : 0 < k) (hg : 0 < γ)

/-- The generalized eigenspace at -k stabilizes at exactly the second power.
This is the maximal Jordan block size there. -/
theorem jordan (h : k < γ) (d : Fin 3 → ℝ) :
    ((network hk hg).complexBlock 1 d 0).maxUnifEigenspaceIndex (-(k : ℂ)) = 2 := by
  let A := (network hk hg).complexBlock 1 d 0
  let c := -(k : ℂ)
  let R := A - c • (1 : Module.End ℂ (Fin 3 → ℂ))
  have op (x : Fin 3 → ℂ) : R x = ![0,(k : ℂ)*x 0, ((k:ℂ)-γ)*x 2] := by
    funext i
    simp only [R,A,c,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,triangular]
    fin_cases i <;> simp
    ring
  have z (x : Fin 3 → ℂ) (m : ℕ) :
      (R^m) x 2 = ((k:ℂ)-γ)^m*x 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',Module.End.mul_apply,op,pow_succ',mul_assoc,← ih]
      rfl
  have kn : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have gn : (k : ℂ) - γ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne)
  have ker (m : ℕ) (hm : 2 ≤ m) (x : Fin 3 → ℂ) :
      x ∈ A.genEigenspace c m ↔ x 2 = 0 := by
    constructor
    · intro hx
      rw [Module.End.mem_genEigenspace_nat,LinearMap.mem_ker] at hx
      change (R^m) x = 0 at hx
      exact (mul_eq_zero.mp ((z x m).symm.trans (congrFun hx 2))).resolve_left (pow_ne_zero _ gn)
    intro hx
    have h₂ : (R^2) x = 0 := by
      rw [sq,Module.End.mul_apply,op,op,hx]
      funext i
      fin_cases i <;> simp
    rw [Module.End.mem_genEigenspace_nat,LinearMap.mem_ker]
    change (R^m) x = 0
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm,pow_add,Module.End.mul_apply,h₂,map_zero]
  let P := {n : ℕ | ∀ m : ℕ, n ≤ m → A.genEigenspace c n = A.genEigenspace c m}
  have two : 2 ∈ P := by
    intro m hm
    ext x
    exact (ker 2 le_rfl x).trans (ker m hm x).symm
  change sInf P = 2
  refine le_antisymm (csInf_le (OrderBot.bddBelow P) two) (le_csInf ⟨2,two⟩ ?_)
  intro n hn
  by_contra! lt
  let v : Fin 3 → ℂ := ![1,0,0]
  have hv : v ∈ A.genEigenspace c ((2:ℕ) : ℕ∞) := (ker 2 le_rfl v).mpr rfl
  rw [← hn 2 lt.le,hn 1 (by omega),Module.End.mem_genEigenspace_nat,LinearMap.mem_ker,pow_one] at hv
  change R v = 0 at hv
  rw [op] at hv
  have e : (k:ℂ)*1 = 0 := congrFun hv 1
  exact kn (by simpa using e)

/-- The static exponent k is strictly below the entropy envelope exponent
2ρ = 2k. The slow block is defective and all faster frequencies are excluded. -/
theorem rates (h : k < γ) {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i)
    {μ : ℕ → ℝ} (h₀ : μ 0 = 0) (hp : ∀ j, 0 < j → 0 < μ j) :
    IsLeast {r : ℝ | ∃ j, ∃ c ∈ (network hk hg).modeSpectrum 1 d (μ j), r = -c.re} k ∧
    (∀ j, ∀ c ∈ (network hk hg).modeSpectrum 1 d (μ j), -c.re = k →
      ((network hk hg).complexBlock 1 d (μ j)).maxUnifEigenspaceIndex c = 2) ∧
    IsLeast {r : ℝ | ∃ m ∈ ({0,μ 1} : Set ℝ), ∃ x : Fin 3 → ℝ, x ≠ 0 ∧
      (∀ i, (network hk hg).gramOp 1 x i + 2*m*d i*x i = r*x i)} k ∧ k < 2*k := by
  obtain ⟨least,slow⟩ := decay_minimum hk hg h hd h₀ hp
  refine ⟨least,?_,symmetric_minimum hk hg h hd (hp 1 Nat.one_pos),by linarith⟩
  intro j c hc he
  obtain ⟨rfl,rfl⟩ := slow j c hc he
  rw [h₀]
  exact jordan hk hg h d

end SpatialRDAttractor.Cycle

