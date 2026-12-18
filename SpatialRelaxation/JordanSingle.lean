module

public import SpatialRelaxation.JordanBlocks
public import SpatialRelaxation.NeumannStart

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {ρ C M : ℝ} {k : ℕ}

def PathControl (N : Network S E) (q d : S → ℝ) (b : NeumannBasis U) (j : b.ι)
    (M : ℝ) (F : S → ℝ) (f : SpatialFlow S n) (y : ModePath S) : Prop :=
  (∀ t, 0 ≤ t → j = b.zero → N.meanMode q (y.value t)) ∧
  ∀ᵐ t : ℝ, 0 < t → CoefficientControl N b j q M (f.u t) (y.value t) ∧
    ∀ i, (∫ v in Ioc t (t+1), |y.forcing N q d (b.μ j) i v|) ≤ F i*f.energy U q t

theorem single_grid (b : NeumannBasis U) (j : b.ι) (rp : 0 ≤ ρ) (cp : 0 < C) (mp : 0 < M)
    {F : S → ℝ} (fp : ∀ i, 0 < F i)
    (flow : ∀ t : ℝ, 0 ≤ t → ∀ x : N.modeSpace q (b.μ j),
      ‖jordanFlow (N.modeEnd q d (b.μ j)) t x‖ ≤ C*((1+t)^k*exp (-ρ*t))*‖x‖) :
    ∃ D : ℝ, 0 < D ∧ ∀ (f : SpatialFlow S n) (y : ModePath S),
    PathControl N q d b j M F f y →
    ∀ᵐ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    let H := fun m : ℕ => f.energy U q (a+m)
    H 0 ≤ ε^2 → (∀ i, 0 ≤ H i) →
    ∀ (m : ℕ) (t : ℝ), t ∈ Ioc (a+m) (a+m+1) →
      ‖y.value t‖ ≤ ε*scaledMajorant ρ D k (fun i => H i/ε^2) m := by
  obtain ⟨K,kp,bu⟩ := lifted_budget N q d (b.μ j) F fp
  obtain ⟨D,dp,disc⟩ := discrete_mode rp cp mp kp flow
  refine ⟨D,dp,?_⟩
  intro f y path
  filter_upwards [regular_grid path.2,path.2] with a gr ct ap ε ep eu H init hp
  have mem (t) (tp : 0 ≤ t) (h : b.μ j = 0) :=
    path.1 t tp (Classical.byContradiction fun hn => (b.others j hn).1 h)
  refine disc y a ε H ap ep eu hp mem ?_ ?_
  · have h : f.energy U q a ≤ ε^2 := by simpa [H] using init
    refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ M*ε)).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    exact ((ct ap).1 i).1.trans (mul_le_mul_of_nonneg_left
      ((sqrt_le_sqrt h).trans_eq (sqrt_sq ep.le)) mp.le)
  intro i
  exact bu y _ _ (by positivity) (hp i) (gr ap i).2

end SpatialRDAttractor.Entry

