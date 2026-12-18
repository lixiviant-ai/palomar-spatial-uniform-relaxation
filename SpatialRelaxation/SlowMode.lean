module

public import SpatialRelaxation.SlowReality

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {ρ α C : ℝ} {k : ℕ}

/-- The coefficient is a real vector in the slow primary spaces.
Its first-order part is given by the projected initial cutoff mode. -/
theorem mode_expansion (b : NeumannBasis U) (j : b.ι) {F : S → ℝ} (fp : ∀ i, 0 < F i)
    (k : ℕ) (cp : 0 < C) (rp : 0 < ρ) (gap : ρ < α) (ag : α < 2*ρ)
    (spec : ∀ c ∈ jordanSpectrum (N.modeEnd q d (b.μ j)), c.re = -ρ ∨ c.re < -α) :
    ∃ L : ℝ, 0 < L ∧ ∀ (f : SpatialFlow S n) (y : ModePath S) (D ε M : ℝ),
      f.HasEnvelope U q ρ k C D ε → PathControl N q d b j M F f y →
      let μ := b.μ j
      let A := N.modeEnd q d μ
      let x := modeLift N q μ y.start
      ∃ w : N.modeSpace q μ, w ∈ slowSpace A ρ ∧ modeConj N q μ w = w ∧
        ‖w - slowProject A ρ x‖ ≤ L*ε^2 ∧
        ∀ t : ℝ, 0 < t →
          ‖modeLift N q μ (y.value t) - jordanOperator A t w‖ ≤
            L*exp (-α*t)*(‖y.start‖+ε^2) := by
  obtain ⟨K,kp,cost⟩ := weighted_mode b j N q d F fp k cp (rp.trans gap) ag
  obtain ⟨P,pp,expand⟩ := slow_expansion gap spec
  refine ⟨P*(1+K),by positivity,?_⟩
  intro f y D ε M env path μ A x
  obtain ⟨h,budget⟩ := cost f y D ε M env path
  let v := y.liftedForce N q d μ
  let z := fun t => modeLift N q μ (y.value t)
  have e : z 0 = x := by unfold z x; rw [y.initial]
  have mem : μ = 0 → N.meanMode q y.start := by
    intro eq
    rw [← y.initial]
    exact path.1 _ le_rfl (Classical.byContradiction fun hn => (b.others j hn).1 eq)
  have xn : ‖z 0‖ = ‖y.start‖ := by rw [e]; exact modeLift_norm N q μ mem
  obtain ⟨err,tail⟩ := expand v z h
  refine ⟨slowStart A ρ v (z 0),h.slowStart_mem gap,
    slowStart_real h gap (modeLift_real N q μ _) (fun _ => modeLift_real N q μ _),?_,?_⟩
  · rw [← e]
    refine err.trans ((mul_le_mul_of_nonneg_left budget pp.le).trans ?_)
    linarith only [mul_nonneg pp.le (sq_nonneg ε)]
  intro t tp
  have est := tail t tp
  rw [xn] at est
  refine est.trans ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl budget) (show 0 ≤ P*exp (-α*t) by positivity)).trans ?_)
  linarith only [show 0 ≤ P*exp (-α*t)*(K*‖y.start‖+ε^2) by positivity]

end SpatialRDAttractor.Entry

