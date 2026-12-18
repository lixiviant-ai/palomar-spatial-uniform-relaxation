module

public import SpatialRelaxation.JordanBootstrap

@[expose] public section

open Real

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {b : NeumannBasis U} {s : Finset b.ι} {ρ : ℝ} {k : ℕ}

/-- A common exponent strictly between the boundary and all faster retained
rates, also below the quadratic forcing exponent. -/
theorem slow_gap (band : SharpBand N q d b s ρ k) :
    ∃ α : ℝ, ρ < α ∧ α < 2*ρ ∧
      ∀ i ∈ s, ∀ c ∈ jordanSpectrum (N.modeEnd q d (b.μ i)), c.re = -ρ ∨ c.re < -α := by
  classical
  let rates := s.biUnion fun i =>
    (jordanSpectrum (N.modeEnd q d (b.μ i))).image (fun c => -c.re)
  let fast := insert (2*ρ) (rates.filter (fun x => ρ < x))
  have two : 2*ρ ∈ fast := Finset.mem_insert_self _ _
  have ne : fast.Nonempty := ⟨_,two⟩
  have gt : ρ < fast.min' ne := by
    rcases Finset.mem_insert.mp (fast.min'_mem ne) with eq|h
    · rw [eq]
      linarith only [band.2.1]
    exact (Finset.mem_filter.mp h).2
  obtain ⟨α,low,high⟩ := exists_between gt
  refine ⟨α,low,high.trans_le (Finset.min'_le fast _ two),?_⟩
  intro i hi c hc
  have h := band.2.2.1 i c ((N.modeEnd_hasEigenvalue _ _ _ _).mp ((jordan_mem _).mp hc))
  rcases h.eq_or_lt with e|lt
  · exact Or.inl (by linarith)
  have mem : -c.re ∈ rates := Finset.mem_biUnion.mpr
    ⟨i,hi,Finset.mem_image.mpr ⟨c,hc,rfl⟩⟩
  have f : -c.re ∈ fast := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨mem,lt⟩)
  exact Or.inr (by linarith only [high.trans_le (Finset.min'_le fast _ f)])

theorem poly_absorb {a b : ℝ} (ab : a < b) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → (1+t)^m*exp (-b*t) ≤ C*exp (-a*t) := by
  have dp := sub_pos.mpr ab
  refine ⟨((m.factorial:ℝ)/(b-a)^m)*exp (b-a),by positivity,?_⟩
  intro t tp
  have h := Real.pow_div_factorial_le_exp _
    (show 0 ≤ (b-a)*(1+t) by positivity) m
  rw [mul_pow, div_le_iff₀ (by positivity)] at h
  have le : (1+t)^m ≤ ((m.factorial:ℝ)/(b-a)^m)*exp ((b-a)*(1+t)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    simpa only [mul_comm] using h
  refine (mul_le_mul_of_nonneg_right le (exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← exp_add,mul_assoc,← exp_add,show (b-a)*(1+t)+ -b*t = b-a+ -a*t by ring]

end SpatialRDAttractor.Entry

