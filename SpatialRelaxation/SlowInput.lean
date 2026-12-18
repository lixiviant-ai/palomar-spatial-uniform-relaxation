module

public import SpatialRelaxation.SlowWeighted
public import SpatialRelaxation.SlowEnergy
public import SpatialRelaxation.SlowWindows
public import SpatialRelaxation.SlowWeight
public import SpatialRelaxation.JordanBudget

@[expose] public section

open MeasureTheory Filter Set Real
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]

/-- The integrated forcing of each retained mode is quadratic in the
initial scale even after applying an exponential time weight. -/
theorem weighted_mode (b : NeumannBasis U) (j : b.ι) (N : Network S E) (q d : S → ℝ)
    (F : S → ℝ) (fp : ∀ i, 0 < F i) {C ρ α : ℝ} (k : ℕ) (cp : 0 < C)
    (ap : 0 < α) (ag : α < 2*ρ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : SpatialFlow S n) (y : ModePath S) (D ε M : ℝ),
      f.HasEnvelope U q ρ k C D ε → PathControl N q d b j M F f y →
      WeightedPath (N.modeEnd q d (b.μ j)) α (y.liftedForce N q d (b.μ j))
        (fun t => modeLift N q (b.μ j) (y.value t)) ∧
      weightedCost α (y.liftedForce N q d (b.μ j)) ≤ K*ε^2 := by
  obtain ⟨β,ab,bg⟩ := exists_between ag
  obtain ⟨L,lp,env⟩ := SpatialFlow.envelope_absorb U q k bg cp
  obtain ⟨A,pp,bu⟩ := lifted_budget N q d (b.μ j) F fp
  obtain ⟨P,hp,weight⟩ := unit_weight ap ab
  refine ⟨P*A*L,by positivity,?_⟩
  intro f y D ε M he path
  let v := y.liftedForce N q d (b.μ j)
  have iv (T : ℝ) (tp : 0 < T) : IntegrableOn v (Ioc 0 T) :=
    y.lifted_integrable N q d _ le_rfl tp
  have loc (T : ℝ) (tp : 0 < T) : IntegrableOn (fun t => ‖v t‖) (Ioc 0 T) :=
    (iv T tp).norm
  have step : ∀ᵐ t : ℝ, 0 < t → (∫ s in Ioc t (t+1), ‖v s‖) ≤ A*L*ε^2*exp (-β*t) := by
    filter_upwards [env f ε he,path.2] with t et ht tp
    refine (bu y t (ε^2*L*exp (-β*t)) tp.le (by positivity) ?_).trans_eq (by ring)
    intro i
    exact ((ht tp).2 i).trans (mul_le_mul_of_nonneg_left (et tp) (fp i).le)
  have full := unit_extend (by positivity : 0 ≤ A*L*ε^2) (ap.trans ab) loc step
  obtain ⟨iw,w⟩ := weight (A*L*ε^2) (by positivity) (fun t => ‖v t‖)
    (Eventually.of_forall fun _ _ => norm_nonneg _) loc (fun m => full m (Nat.cast_nonneg _))
  refine ⟨⟨iv,iw,?_⟩,w.trans_eq (by ring)⟩
  intro t tp
  have mem (s) (sp : 0 ≤ s) (h : b.μ j = 0) :=
    path.1 s sp (Classical.byContradiction fun hn => (b.others j hn).1 h)
  simpa only [sub_zero] using y.lifted_variation N q d (b.μ j) le_rfl tp.le tp mem

end SpatialRDAttractor.Entry
