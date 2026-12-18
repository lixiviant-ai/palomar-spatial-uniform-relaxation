module

public import SpatialRelaxation.CycleSpectrumCore

/-! Exact spectral minima of the reaction-diffusion and symmetric blocks. -/

@[expose] public section

namespace SpatialRDAttractor.Cycle

variable {k γ : ℝ} (hk : 0 < k) (hg : 0 < γ)

theorem mode_spectrum (d : Fin 3 → ℝ) (μ : ℝ) (c : ℂ) :
    c ∈ (network hk hg).modeSpectrum 1 d μ ↔
      c = -((k + μ*d 0 : ℝ) : ℂ) ∨ c = -((k + μ*d 1 : ℝ) : ℂ) ∨
        c = -((γ + μ*d 2 : ℝ) : ℂ) := by
  let a := -((k + μ*d 0 : ℝ) : ℂ)
  let b := -((k + μ*d 1 : ℝ) : ℂ)
  let g := -((γ + μ*d 2 : ℝ) : ℂ)
  have eq (x : Fin 3 → ℂ) :
      (network hk hg).complexBlock 1 d μ x = ![a*x 0, k*x 0 + b*x 1, g*x 2] := by
    rw [triangular]
    simp only [a,b,g,neg_mul,sub_eq_add_neg]
  have witness (w : ℂ) (x : Fin 3 → ℂ) (nz : x ≠ 0)
      (e : ![a*x 0, k*x 0 + b*x 1, g*x 2] = w • x) :
      w ∈ (network hk hg).modeSpectrum 1 d μ :=
    ⟨x,⟨Module.End.mem_eigenspace_iff.mpr ((eq x).trans e),nz⟩,
      fun _ => ⟨mean_all hk hg _,mean_all hk hg _⟩⟩
  constructor
  · rintro ⟨x,h,_⟩
    have e := Module.End.mem_eigenspace_iff.mp h.1
    rw [eq] at e
    have e₀ : a*x 0 = c*x 0 := congrFun e 0
    have e₁ : k*x 0 + b*x 1 = c*x 1 := congrFun e 1
    have e₂ : g*x 2 = c*x 2 := congrFun e 2
    by_cases h₀ : x 0 ≠ 0
    · exact .inl (mul_right_cancel₀ h₀ e₀.symm)
    replace h₀ := not_not.mp h₀
    rw [h₀,mul_zero,zero_add] at e₁
    by_cases h₁ : x 1 ≠ 0
    · exact .inr (.inl (mul_right_cancel₀ h₁ e₁.symm))
    replace h₁ := not_not.mp h₁
    have nz : x 2 ≠ 0 := by
      intro z
      apply h.2
      funext i
      fin_cases i
      · exact h₀
      · exact h₁
      exact z
    exact .inr (.inr (mul_right_cancel₀ nz e₂.symm))
  rintro (rfl|rfl|rfl)
  · have nk : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    refine witness a ![a-b,k,0] (fun h => nk (congrFun h 1)) ?_
    change _ = a • _
    funext i
    fin_cases i <;> simp
    ring
  · refine witness b ![0,1,0] (fun h => one_ne_zero (congrFun h 1)) ?_
    funext i
    fin_cases i <;> simp
  · refine witness g ![0,0,1] (fun h => one_ne_zero (congrFun h 2)) ?_
    funext i
    fin_cases i <;> simp

theorem faster (h : k < γ) {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i)
    {μ : ℝ} (hp : 0 < μ) {c : ℂ} (hc : c ∈ (network hk hg).modeSpectrum 1 d μ) :
    k < -c.re := by
  rcases (mode_spectrum hk hg d μ c).mp hc with rfl|rfl|rfl <;>
    simp only [Complex.neg_re,Complex.ofReal_re,neg_neg] <;>
    linarith [mul_pos hp (hd 0),mul_pos hp (hd 1),mul_pos hp (hd 2)]

/-- The spectral decay minimum ρ is k and only the eigenvalue -k of the
constant block lies on its leading line. -/
theorem decay_minimum (h : k < γ) {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i)
    {μ : ℕ → ℝ} (h₀ : μ 0 = 0) (hp : ∀ j, 0 < j → 0 < μ j) :
    IsLeast {r : ℝ | ∃ j, ∃ c ∈ (network hk hg).modeSpectrum 1 d (μ j), r = -c.re} k ∧
    ∀ j, ∀ c ∈ (network hk hg).modeSpectrum 1 d (μ j),
      -c.re = k → j = 0 ∧ c = -(k : ℂ) := by
  have zero (c : ℂ) : c ∈ (network hk hg).modeSpectrum 1 d (μ 0) ↔
      c = -(k : ℂ) ∨ c = -(γ : ℂ) := by simp [mode_spectrum,h₀]
  refine ⟨⟨⟨0,-(k:ℂ),(zero _).mpr (.inl rfl),by simp⟩,?_⟩,?_⟩
  · rintro _ ⟨j,c,hc,rfl⟩
    cases j with
    | zero => rcases (zero _).mp hc with rfl|rfl <;> simp [h.le]
    | succ j => exact (faster hk hg h hd (hp _ (Nat.succ_pos j)) hc).le
  intro j c hc e
  have jz : j = 0 := by
    by_contra ne
    exact (faster hk hg h hd (hp _ (Nat.pos_of_ne_zero ne)) hc).ne e.symm
  subst j
  refine ⟨rfl,((zero _).mp hc).resolve_right ?_⟩
  rintro rfl
  simp [h.ne'] at e

/-- The least symmetric exponent λ* is k. The quadratic form comparison
includes every nonnegative frequency, with equality on the constant (1,1,0) direction. -/
theorem symmetric_minimum (h : k < γ) {d : Fin 3 → ℝ} (hd : ∀ i, 0 < d i)
    {μ : ℝ} (hm : 0 < μ) :
    IsLeast {r : ℝ | ∃ m ∈ ({0,μ} : Set ℝ), ∃ x : Fin 3 → ℝ, x ≠ 0 ∧
      (∀ i, (network hk hg).gramOp 1 x i + 2*m*d i*x i = r*x i)} k := by
  obtain ⟨x,hx,e⟩ := (gram_spectrum hk hg k).mpr (.inl rfl)
  refine ⟨⟨0,by simp,x,hx,fun i => by simp [e]⟩,?_⟩
  rintro r ⟨m,mem,y,ny,ey⟩
  have mp : 0 ≤ m := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    rcases mem with rfl|rfl
    · exact le_rfl
    exact hm.le
  have pos : 0 < ∑ i, (y i)^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ny
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  apply le_of_mul_le_mul_right _ pos
  rw [Finset.mul_sum,Finset.mul_sum]
  have step (i) : r * y i ^ 2 = y i * (network hk hg).gramOp 1 y i + 2*m*d i*y i^2 := by
    rw [sq,← mul_assoc,← ey]
    ring
  simp_rw [step]
  rw [Finset.sum_add_distrib]
  refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (by positivity) (hd i).le) (sq_nonneg _))
  simp [gram,Fin.sum_univ_succ]
  linarith only [mul_nonneg hk.le (sq_nonneg (y 0 - y 1)),
    mul_nonneg (show 0 ≤ 2*γ-k by linarith) (sq_nonneg (y 2))]

end SpatialRDAttractor.Cycle

