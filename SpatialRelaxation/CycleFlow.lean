module

public import SpatialRelaxation.HomogeneousFlow
public import SpatialRelaxation.CyclePath

/-! The explicit catalytic trajectory as an admitted spatial solution. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace SpatialRDAttractor.Cycle

open Entry

variable {k γ α β ε t : ℝ} {n : ℕ} {U : Set (Fin n → ℝ)}
    {d : Fin 3 → ℝ} {lo hi B : ℝ}

private theorem scale_lower (hg : 0 < γ) (he : 0 < ε) (ht : 0 ≤ t) :
    1 ≤ scale γ ε t :=
  le_add_of_nonneg_right (mul_nonneg he.le
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hg.le ht))))

/-- The B component stays nonnegative even when both A and B start at zero. -/
theorem path_nonnegative (hk : 0 < k) (hg : 0 < γ)
    (ha : -1 ≤ α) (hb : -1 ≤ β) (he : 0 < ε) (ht : 0 ≤ t) :
    ∀ i, 0 ≤ path k γ α β ε t i := by
  have p : 0 ≤ k * clock γ ε t :=
    mul_nonneg hk.le (mul_nonneg (inv_nonneg.mpr hg.le)
      (Real.log_nonneg (scale_lower hg he ht)))
  have e := Real.add_one_le_exp (k * clock γ ε t)
  intro i
  fin_cases i
  · change 0 ≤ 1 + α * exp (-k * clock γ ε t)
    rw [neg_mul,exp_neg,← div_eq_mul_inv,← neg_le_iff_add_nonneg,
      ← neg_div,div_le_iff₀ (exp_pos _)]
    linarith
  · change 0 ≤ 1 + (β + α * k * clock γ ε t) * exp (-k * clock γ ε t)
    rw [neg_mul,exp_neg,← div_eq_mul_inv,← neg_le_iff_add_nonneg,
      ← neg_div,div_le_iff₀ (exp_pos _)]
    linarith [mul_le_mul_of_nonneg_right ha p]
  exact (div_pos (mul_pos he (exp_pos _)) (scale_pos hg he ht)).le

/-- The denominator is clipped only at negative times. It exceeds the
cutoff in a neighborhood of every physical time, including zero. -/
noncomputable def extendedPath (k γ α β ε t : ℝ) : Fin 3 → ℝ :=
  let w := max (scale γ ε t) (1/2)
  let τ := γ⁻¹ * log w
  ![1 + α * exp (-k * τ), 1 + (β + α * k * τ) * exp (-k * τ),
    ε * exp (γ * t) / w]

theorem extendedPath_continuous (k γ α β ε : ℝ) : Continuous (extendedPath k γ α β ε) := by
  have c : Continuous (scale γ ε) := continuous_iff_continuousAt.mpr fun t =>
    (scale_deriv γ ε t).continuousAt
  have h (t : ℝ) : max (scale γ ε t) (1/2) ≠ 0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_right _ _)).ne'
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> simp [extendedPath] <;> fun_prop (disch := simpa using h)

theorem extendedPath_agrees (hg : 0 < γ) (he : 0 < ε) (ht : 0 ≤ t) (k α β : ℝ) :
    extendedPath k γ α β ε =ᶠ[𝓝 t] path k γ α β ε := by
  have p : 1/2 < scale γ ε t := lt_of_lt_of_le (by norm_num) (scale_lower hg he ht)
  filter_upwards [(scale_deriv γ ε t).continuousAt.eventually (lt_mem_nhds p)] with s hs
  simp only [extendedPath,max_eq_left hs.le,path,clock]

noncomputable def flow (d : Fin 3 → ℝ) (k γ α β ε : ℝ) : SpatialFlow (Fin 3) n :=
  homogeneousFlow d (extendedPath k γ α β ε)

theorem flow_value (hg : 0 < γ) (he : 0 < ε) (ht : 0 ≤ t) (d : Fin 3 → ℝ)
    (k α β : ℝ) (x : Fin n → ℝ) :
    (flow d k γ α β ε).u t x = path k γ α β ε t :=
  (extendedPath_agrees hg he ht k α β).self_of_nhds

theorem flow_initial (hg : 0 < γ) (he : 0 < ε) (d : Fin 3 → ℝ)
    (k α β : ℝ) (x : Fin n → ℝ) :
    (flow d k γ α β ε).initial x = ![1+α,1+β,ε] :=
  (flow_value hg he le_rfl d k α β x).trans (path_zero _ _ _ _ _)

theorem flow_represents [IsFiniteMeasure (domainMeasure U)] (d : Fin 3 → ℝ)
    (k γ α β ε : ℝ) :
    (flow d k γ α β ε).Represents U
      (fun i t => Lp.const 1 (domainMeasure U) (extendedPath k γ α β ε t i)) :=
  homogeneous_represents U d (extendedPath_continuous _ _ _ _ _)

theorem flow_solution (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (hk : 0 < k) (hg : 0 < γ) (ha : -1 ≤ α) (hb : -1 ≤ β) (he : 0 < ε)
    (hl : 0 < lo) (hd : ∀ i, lo ≤ d i ∧ d i ≤ hi)
    (bound : entropy 1 ![1+α,1+β,ε] ≤ B) :
    let f := flow (n := n) d k γ α β ε
    f.Admitted U (network hk hg) 1 lo hi B ∧ f.DriftBound U ∧
    f.Margin U (network hk hg) ε ∧
    ∃ v, f.Represents U v ∧ ∀ t ≥ (0:ℝ), ∀ i, ⇑(v i t) =ᵐ[domainMeasure U]
      fun _ => path k γ α β ε t i := by
  intro f
  let _ := domainProbability op bd conn.nonempty
  have eq (t : ℝ) (ht : 0 ≤ t) := (extendedPath_agrees hg he ht k α β).self_of_nhds
  have nn (t : ℝ) (ht : 0 ≤ t) : ∀ i, 0 ≤ extendedPath k γ α β ε t i := by
    rw [eq t ht]
    exact path_nonnegative hk hg ha hb he ht
  have ode (t : ℝ) (ht : 0 ≤ t) : HasDerivAt (extendedPath k γ α β ε)
      ((network hk hg).field (extendedPath k γ α β ε t)) t := by
    rw [eq t ht]
    exact (path_deriv hk hg he ht α β).congr_of_eventuallyEq (extendedPath_agrees hg he ht k α β)
  refine ⟨homogeneous_admitted op bd conn hl ((hd 0).1.trans (hd 0).2) hd
      (extendedPath_continuous _ _ _ _ _) nn ode ?_ (full_class hk hg _ _),
    homogeneous_drift U d _,?_,_,flow_represents d k γ α β ε,?_⟩
  · rw [eq 0 le_rfl,path_zero]
    exact bound
  · intro Z hz
    have m := (siphon_iff hk hg Z).mp hz
    change ε ≤ ∑ i ∈ Z, ∫ _ : Fin n → ℝ, extendedPath k γ α β ε 0 i ∂domainMeasure U
    simp only [integral_const,probReal_univ,one_smul]
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => nn 0 le_rfl i) m)
    rw [eq 0 le_rfl,path_zero]
    exact le_rfl
  intro t ht i
  rw [eq t ht]
  exact Lp.coeFn_const _ _ _

end SpatialRDAttractor.Cycle

