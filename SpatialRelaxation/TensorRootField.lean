module

public import SpatialRelaxation.EulerRootJet
public import SpatialRelaxation.EulerRootField
public import SpatialRelaxation.TensorPath
public import SpatialRelaxation.TensorPathProfile

@[expose] public section
open MeasureTheory Set Real Filter Topology
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {τ H : ℝ} {q : S → ℝ} {lo hi R : ℝ}

namespace TensorPath

noncomputable def rootJet (p : TensorPath U N q lo hi R τ H) (i : S) (j : ℕ)
    (x : Fin n → ℝ) (k : Fin n) :=
  (p.g j i).val.snd k x / (2*√((p.w (j+1)).val x i+τ))

theorem rootJet_measurable (p : TensorPath U N q lo hi R τ H) (i : S) (k : Fin n) :
    Measurable (fun z : ℝ × (Fin n → ℝ) => p.rootJet i ⌊z.1/τ⌋₊ z.2 k) := by
  have m : Measurable (fun z : (Fin n → ℝ) × ℕ => p.rootJet i z.2 z.1 k) := by
    refine measurable_from_prod_countable_left fun j => ?_
    exact (Lp.stronglyMeasurable ((p.g j i).val.snd k)).measurable.div
      ((continuous_sqrt.measurable.comp (((measurable_pi_apply i).comp
        (p.w (j+1)).meas).add_const τ)).const_mul 2)
  exact m.comp (measurable_snd.prodMk (Nat.floor_mono.measurable.comp (measurable_fst.div_const τ)))

theorem rootJet_gradient [IsFiniteMeasure (domainMeasure U)] (p : TensorPath U N q lo hi R τ H)
    (i : S) (j : ℕ) : SobolevGradient (domainMeasure U)
      (fun x => √((p.w (j+1)).val x i+τ)) (p.rootJet i j) := by
  obtain ⟨K,b⟩ := (p.w (j+1)).box
  unfold rootJet
  rw [(p.pair j).1] at b ⊢
  exact euler_root_chain (form_gradient (p.g j i)) (b.mono fun _ h => h i) p.tp

theorem rootJet_cost (p : TensorPath U N q lo hi R τ H) (i : S) (j : ℕ) :
    4 * probeCost U (p.rootJet i j) = eulerCost (p.g j i) τ := by
  obtain ⟨K,b⟩ := (p.w (j+1)).box
  unfold probeCost rootJet eulerCost
  rw [(p.pair j).1] at b
  rw [← integral_const_mul,(p.pair j).1]
  apply integral_congr_ae
  filter_upwards [b] with x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have h : 0 < formInclusion U (p.g j i) x+τ :=
    add_pos_of_nonneg_of_pos (hx i).1 p.tp
  rw [div_pow,mul_pow,sq_sqrt h.le]
  field_simp
  ring

/-- Ellipticity controls the regularized square root independently of the drift. -/
theorem rootJet_budget (p : TensorPath U N q lo hi R τ H)
    (hq : N.Balanced q) (lp : 0 < lo) (i : S) (m : ℕ) :
    τ * ∑ j ∈ Finset.range m, probeCost U (p.rootJet i j) ≤ H/(4*lo) := by
  have e := (le_add_of_nonneg_left ((p.w m).energy_nonneg hq.1)).trans (p.budget τ p.tp m)
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) lp)).mpr
  refine le_trans ?_ e
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have nn (l : S) : 0 ≤ eulerCost (p.g j l) τ := by
    obtain ⟨_,b⟩ := (p.w (j+1)).box
    rw [(p.pair j).1] at b
    exact eulerCost_nonneg _ p.tp (b.mono fun _ h => (h l).1)
  unfold eulerLoss
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => add_nonneg
    (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg (mul_pos p.tp lp).le (nn l)))
    (Finset.mem_univ i))
  refine le_trans ?_ (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _))
  rw [← p.rootJet_cost]
  exact le_of_eq (by ring)

variable [IsProbabilityMeasure (domainMeasure U)]

noncomputable def rootField (p : TensorPath U N q lo hi R τ H) (i : S)
    (z : ℝ × (Fin n → ℝ)) (k : Fin n) := p.rootJet i ⌊z.1/τ⌋₊ z.2 k

theorem rootField_mem (p : TensorPath U N q lo hi R τ H) (hq : N.Balanced q)
    (lp : 0 < lo) (i : S) (T : ℝ) (k : Fin n) :
    MemLp (fun z => p.rootField i z k) 2 (cylMeasure U T) ∧
    (∫ z, (p.rootField i z k)^2 ∂cylMeasure U T) ≤ H/(4*lo) := by
  let f := fun j => probeCost U (p.rootJet i j)
  obtain ⟨int,b⟩ := euler_grid_bound p.tp f
    (fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (p.rootJet_budget hq lp i) T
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

end TensorPath
end SpatialRDAttractor.Entry

