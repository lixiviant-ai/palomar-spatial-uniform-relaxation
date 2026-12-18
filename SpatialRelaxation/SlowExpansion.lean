module

public import SpatialRelaxation.SlowPiece

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {A : Module.End ℂ V} {α ρ : ℝ}

noncomputable def slowStart (A : Module.End ℂ V) (ρ : ℝ) (v : ℝ → V) (x : V) :=
  ∑ c ∈ jordanSpectrum A, if c.re = -ρ then primaryStart A c v x else 0

noncomputable def slowProject (A : Module.End ℂ V) (ρ : ℝ) (x : V) :=
  ∑ c ∈ jordanSpectrum A, if c.re = -ρ then primary A c x else 0

noncomputable def slowSpace (A : Module.End ℂ V) (ρ : ℝ) :=
  ⨆ c ∈ jordanSpectrum A, ⨆ _ : c.re = -ρ, A.maxGenEigenspace c

theorem WeightedPath.slowStart_mem {v y : ℝ → V} (h : WeightedPath A α v y) (gap : ρ < α) :
    slowStart A ρ v (y 0) ∈ slowSpace A ρ := by
  unfold slowStart
  refine Submodule.sum_mem _ fun c hc => ?_
  split
  next he =>
    have sub : A.maxGenEigenspace c ≤ slowSpace A ρ :=
      le_iSup_of_le c (le_iSup_of_le hc (le_iSup_of_le he le_rfl))
    exact sub (h.primaryStart_mem hc (by linarith) _)
  exact Submodule.zero_mem _

/-- The leading coefficient differs from the slow projection of the trace
by at most a constant times the weighted forcing cost. The complementary
error decays at the same improved exponent used to weight the forcing. -/
theorem slow_expansion (gap : ρ < α)
    (spec : ∀ c ∈ jordanSpectrum A, c.re = -ρ ∨ c.re < -α) :
    ∃ C : ℝ, 0 < C ∧ ∀ v y : ℝ → V, WeightedPath A α v y →
      ‖slowStart A ρ v (y 0) - slowProject A ρ (y 0)‖ ≤ C*weightedCost α v ∧
      ∀ t : ℝ, 0 < t → ‖y t - jordanOperator A t (slowStart A ρ v (y 0))‖ ≤
        C*exp (-α*t)*(‖y 0‖ + weightedCost α v) := by
  choose! D dp step using fun c hc => primary_bounds hc gap (spec c hc)
  let C := ∑ c ∈ jordanSpectrum A, D c
  have cp : 0 ≤ C := Finset.sum_nonneg fun i hi => (dp i hi).le
  refine ⟨C+1,by positivity,?_⟩
  intro v y h
  have wp := cost_nonneg α v
  constructor
  · unfold slowStart slowProject
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (lt_add_one C).le wp))
    unfold C
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun c hc => (step c hc v y h).1
  intro t tp
  have e : y t = ∑ c ∈ jordanSpectrum A, primary A c (y t) := (jordan_sum A (y t)).symm
  rw [e,slowStart,map_sum,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (lt_add_one C).le (exp_pos _).le) (by positivity)))
  simp only [C,Finset.sum_mul]
  exact Finset.sum_le_sum fun c hc => (step c hc v y h).2 t tp

end SpatialRDAttractor.Entry

