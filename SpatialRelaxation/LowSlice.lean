module

public import SpatialRelaxation.SliceEntropy
public import SpatialRelaxation.MeanCompact
public import SpatialRelaxation.WindowEnergy
public import SpatialRelaxation.EdgeLimit

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q z : S → ℝ} {lo hi B e : ℝ}
    {u : ℕ → (Fin n → ℝ) → S → ℝ}
    {p : ℕ → (Fin n → ℝ) → Fin n → S → ℝ}
    {A : ℕ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {δ : ℕ → ℝ}

theorem rel_coord_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : X → S → ℝ} (hq : ∀ i, 0 < q i) (mv : Measurable v)
    (nn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ v x i) (fin : Integrable (fun x => entropy q (v x)) μ)
    (i : S) : Integrable (fun x => rel (q i) (v x i)) μ := by
  apply fin.mono' (((continuous_rel (hq i)).measurable.comp
    ((measurable_pi_apply i).comp mv)).aestronglyMeasurable)
  filter_upwards [nn] with x hx
  simp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (rel_nonneg (hx i) (hq i))]
  exact Finset.single_le_sum (f := fun k => rel (q k) (v x k))
    (fun k _ => rel_nonneg (hx k) (hq k)) (Finset.mem_univ i)

theorem low_slice_limit (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hq : ∀ i, 0 < q i) (hl : 0 < lo) (hz : ∀ i, 0 ≤ z i)
    (mu : ∀ j, Measurable (u j)) (nn : ∀ j, ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u j x i)
    (fin : ∀ j, Integrable (fun x => entropy q (u j x)) (domainMeasure U))
    (hg : ∀ j i, SobolevGradient (domainMeasure U) (fun x => √(u j x i))
      (fun x k => p j x k i))
    (ip : ∀ j, Integrable (fun x => ‖p j x‖^2) (domainMeasure U))
    (ell : ∀ j, ∀ᵐ x ∂domainMeasure U, Elliptic lo hi (A j x))
    (hd : ∀ j, 0 ≤ δ j) (tiny : Tendsto δ atTop (𝓝 0))
    (loss : ∀ j, (∫⁻ x, totalLoss N q (u j x) (p j x) (A j x) ∂domainMeasure U)
      ≤ ENNReal.ofReal (δ j))
    (means : ∀ i, Tendsto (fun j => ∫ x, u j x i ∂domainMeasure U) atTop (𝓝 (z i))) :
    (∀ i, Tendsto (fun j => ∫ x, |u j x i - z i| ∂domainMeasure U) atTop (𝓝 0)) ∧
    Tendsto (fun j => ∫ x, entropy q (u j x) ∂domainMeasure U) atTop (𝓝 (entropy q z)) ∧
    N.EdgeEqual z q := by
  let μ := domainMeasure U
  let _ := domainProbability op bd conn.nonempty
  have iv (j) := entropy_integrable_coord hq (mu j).aemeasurable (nn j) (fin j)
  have ir (j) := rel_coord_integrable hq (mu j) (nn j) (fin j)
  have gr (i : S) : Tendsto (fun j => ∫ x, ∑ k, (p j x k i)^2 ∂μ) atTop (𝓝 0) := by
    have up : Tendsto (fun j => (n:ℝ)*(δ j / (4*lo))) atTop (𝓝 0) := by
      simpa using (tiny.div_const (4*lo)).const_mul (n:ℝ)
    refine squeeze_zero (fun j => integral_nonneg fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (fun j => ?_) up
    have g := integral_gradient_le (ip j) (ell j) hl (hd j) (loss j)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _))
    rw [← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun k _ =>
      ((hg j i).2.1 k).integrable_sq) ((ip j).const_mul _) ?_
    intro x
    have h (k : Fin n) : (p j x k i)^2 ≤ ‖p j x‖^2 := by
      have a := (norm_le_pi_norm (p j x k) i).trans (norm_le_pi_norm (p j x) k)
      simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (norm_nonneg _) a 2
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun k _ => h k)
  have both (i : S) := slice_entropy op bd conn lip (hq i)
    (fun j => (measurable_pi_apply i).comp (mu j)) (fun j => (nn j).mono fun _ hx => hx i)
    (fun j => iv j i) (fun j => ir j i) (fun j => hg j i) (gr i) (means i)
  have l := fun i => (both i).1
  refine ⟨l,?_,edge_limit hq hz mu iv l ?_⟩
  · unfold entropy
    simp_rw [integral_finsetSum _ (fun i _ => ir _ i)]
    exact tendsto_finsetSum _ fun i _ => (both i).2
  have s := ENNReal.tendsto_ofReal tiny
  rw [ENNReal.ofReal_zero] at s
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds s
    (fun _ => bot_le) fun j => (lintegral_mono fun _ => le_add_of_nonneg_right bot_le).trans
      (loss j)

end SpatialRDAttractor.Entry

