module

public import SpatialRelaxation.EulerRootChain
public import SpatialRelaxation.EulerApproximation

@[expose] public section
open MeasureTheory Set Real Filter Topology
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {τ H : ℝ} {q d : S → ℝ}

namespace EulerPath

noncomputable def rootJet (p : EulerPath U N q d τ H) (i : S) (j : ℕ)
    (x : Fin n → ℝ) (k : Fin n) :=
  (p.g j i).val.snd k x / (2*√((p.w (j+1)).val x i+τ))

theorem rootJet_measurable (p : EulerPath U N q d τ H) (i : S) (k : Fin n) :
    Measurable (fun z : ℝ × (Fin n → ℝ) => p.rootJet i ⌊z.1/τ⌋₊ z.2 k) := by
  have m : Measurable (fun z : (Fin n → ℝ) × ℕ => p.rootJet i z.2 z.1 k) := by
    refine measurable_from_prod_countable_left fun j => ?_
    exact (Lp.stronglyMeasurable ((p.g j i).val.snd k)).measurable.div
      ((continuous_sqrt.measurable.comp (((measurable_pi_apply i).comp
        (p.w (j+1)).meas).add_const τ)).const_mul 2)
  exact m.comp (measurable_snd.prodMk (Nat.floor_mono.measurable.comp (measurable_fst.div_const τ)))

theorem rootJet_gradient [IsFiniteMeasure (domainMeasure U)] (p : EulerPath U N q d τ H)
    (i : S) (j : ℕ) : SobolevGradient (domainMeasure U)
      (fun x => √((p.w (j+1)).val x i+τ)) (p.rootJet i j) := by
  obtain ⟨K,b⟩ := (p.w (j+1)).box
  unfold rootJet
  rw [(p.pair j).1] at b ⊢
  exact euler_root_chain (form_gradient (p.g j i)) (b.mono fun _ h => h i) p.tp

theorem rootJet_cost (p : EulerPath U N q d τ H) (i : S) (j : ℕ) :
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

theorem rootJet_budget (p : EulerPath U N q d τ H)
    (hq : N.Balanced q) (hd : ∀ i, 0 < d i) (i : S) (m : ℕ) :
    τ * ∑ j ∈ Finset.range m, probeCost U (p.rootJet i j) ≤ H/(4*d i) := by
  have e := (le_add_of_nonneg_left ((p.w m).energy_nonneg hq.1)).trans (p.budget τ p.tp m)
  apply (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) (hd i))).mpr
  refine le_trans ?_ e
  rw [Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have nn (l : S) : 0 ≤ eulerCost (p.g j l) τ := by
    obtain ⟨_,b⟩ := (p.w (j+1)).box
    rw [(p.pair j).1] at b
    exact eulerCost_nonneg _ p.tp (b.mono fun _ h => (h l).1)
  unfold eulerLoss
  refine le_trans ?_ (Finset.single_le_sum (fun l _ => add_nonneg
    (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg (mul_pos p.tp (hd l)).le (nn l)))
    (Finset.mem_univ i))
  refine le_trans ?_ (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _))
  rw [← p.rootJet_cost]
  exact le_of_eq (by ring)

end EulerPath
end SpatialRDAttractor.Entry
