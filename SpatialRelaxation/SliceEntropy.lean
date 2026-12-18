module

public import SpatialRelaxation.SmallSet
public import SpatialRelaxation.SmallSetExtension
public import SpatialRelaxation.EntropyTail
public import SpatialRelaxation.EntropyTransfer
public import SpatialRelaxation.RootVariance

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}

/-- On low-gradient slices the converging means determine both L¹ and
entropy limits. This also applies when the limiting concentration is zero. -/
theorem slice_entropy (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    {v : ℕ → (Fin n → ℝ) → ℝ} {p : ℕ → (Fin n → ℝ) → Fin n → ℝ} {q z : ℝ}
    (hq : 0 < q) (mv : ∀ j, Measurable (v j))
    (nn : ∀ j, ∀ᵐ x ∂domainMeasure U, 0 ≤ v j x)
    (iv : ∀ j, Integrable (v j) (domainMeasure U))
    (ir : ∀ j, Integrable (fun x => rel q (v j x)) (domainMeasure U))
    (hg : ∀ j, SobolevGradient (domainMeasure U) (fun x => √(v j x)) (p j))
    (small : Tendsto (fun j => ∫ x, ∑ k, (p j x k)^2 ∂domainMeasure U) atTop (𝓝 0))
    (means : Tendsto (fun j => ∫ x, v j x ∂domainMeasure U) atTop (𝓝 z)) :
    Tendsto (fun j => ∫ x, |v j x-z| ∂domainMeasure U) atTop (𝓝 0) ∧
    Tendsto (fun j => ∫ x, rel q (v j x) ∂domainMeasure U) atTop (𝓝 (rel q z)) := by
  let μ := domainMeasure U
  let _ := domainProbability op bd conn.nonempty
  have l := root_convergence op bd conn lip nn iv hg small means
  refine ⟨l,rel_integral_limit hq mv nn iv ir l ?_⟩
  obtain ⟨C,hc,smooth⟩ := smooth_small_set op bd conn lip
  obtain ⟨A,hA⟩ := means.bddAbove_range
  obtain ⟨G,hG⟩ := small.bddAbove_range
  let M := max 0 (max A G)
  have hm : 0 ≤ M := le_max_left _ _
  have mass (j) : (∫ x, v j x ∂μ) ≤ M :=
    (hA (mem_range_self j)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have grad (j) : (∫ x, ∑ k, (p j x k)^2 ∂μ) ≤ M :=
    (hG (mem_range_self j)).trans ((le_max_right _ _).trans (le_max_right _ _))
  intro ε he
  obtain ⟨K,hK,tail⟩ := entropyTail μ n (show 0 ≤ 4*C*M by positivity) hm hq he
  refine ⟨K,hK,fun j => tail _ (mv j) (nn j) (iv j) (mass j) (ir j) ?_⟩
  intro D hd t ht ht'
  have b := (hg j).small_set hc.le smooth D hd t ht ht'
  have eq : (fun x => √(v j x) ^ 2) =ᵐ[μ] v j :=
    (nn j).mono fun x hx => sq_sqrt hx
  rw [integral_congr_ae (ae_restrict_of_ae eq),integral_congr_ae eq] at b
  refine b.trans (le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (grad j) (sq_nonneg t))
      (mul_le_mul_of_nonneg_left (mass j) (div_nonneg measureReal_nonneg (pow_nonneg ht.le n))))
    (by positivity)) ?_)
  exact le_of_eq (by ring)

end SpatialRDAttractor.Entry
