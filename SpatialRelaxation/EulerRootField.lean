module

public import SpatialRelaxation.EulerRootJet
public import SpatialRelaxation.EulerGraph

@[expose] public section
open MeasureTheory Set Real Filter Topology
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {τ H : ℝ} {q d : S → ℝ}

noncomputable def EulerPath.rootField (p : EulerPath U N q d τ H) (i : S)
    (z : ℝ × (Fin n → ℝ)) (k : Fin n) := p.rootJet i ⌊z.1/τ⌋₊ z.2 k

theorem EulerPath.rootField_mem (p : EulerPath U N q d τ H) (hq : N.Balanced q)
    (hd : ∀ i, 0 < d i) (i : S) (T : ℝ) (k : Fin n) :
    MemLp (fun z => p.rootField i z k) 2 (cylMeasure U T) ∧
    (∫ z, (p.rootField i z k)^2 ∂cylMeasure U T) ≤ H/(4*d i) := by
  let f := fun j => probeCost U (p.rootJet i j)
  obtain ⟨int,b⟩ := euler_grid_bound p.tp f
    (fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (p.rootJet_budget hq hd i) T
  have m : Measurable (fun z => p.rootField i z k) := p.rootJet_measurable i k
  have a : Integrable (fun z => (p.rootField i z k)^2) (cylMeasure U T) ∧
      (∫ z, (p.rootField i z k)^2 ∂cylMeasure U T) ≤
        ∫ t in Ico 0 T, f ⌊t/τ⌋₊ := by
    unfold cylMeasure
    refine SpatialBarrier.Entry.sliceTotal _ (m.pow_const 2) _ int ?_
    filter_upwards with t
    have r (l) := ((p.rootJet_gradient i ⌊t/τ⌋₊).2.1 l).integrable_sq
    refine ⟨r k,ae_of_all _ fun _ => sq_nonneg _,?_⟩
    apply integral_mono (r k) (integrable_finsetSum _ fun l _ => r l)
    intro x
    exact Finset.single_le_sum (f := fun l => (p.rootJet i ⌊t/τ⌋₊ x l)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  exact ⟨(memLp_two_iff_integrable_sq m.aestronglyMeasurable).mpr a.1,a.2.trans b⟩

end SpatialRDAttractor.Entry
