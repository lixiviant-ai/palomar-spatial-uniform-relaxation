module

public import SpatialRelaxation.EulerVariation
public import SpatialRelaxation.NeumannBound

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {φ : (S → ℝ) → ℝ} {H : ℝ} {q d : S → ℝ}

theorem NeumannBasis.countable_modes (b : NeumannBasis U) : Countable b.ι := by
  have union : (Set.univ : Set b.ι) ⊆ ⋃ k : ℕ, {i | b.μ i ≤ (k:ℝ)} := by
    intro i _
    obtain ⟨k,hk⟩ := exists_nat_gt (b.μ i)
    exact mem_iUnion.mpr ⟨k,hk.le⟩
  exact Set.countable_univ_iff.mp
    ((Set.countable_iUnion (fun k : ℕ => (b.finite k).countable)).mono union)

noncomputable def EulerPath.sliceAt {τ : ℝ} (p : EulerPath U N q d τ H) (t : ℝ) :=
  p.w (⌊t/τ⌋₊+1)

theorem EulerPath.slice_measurable {τ : ℝ} (p : EulerPath U N q d τ H) :
    Measurable (fun z : ℝ × (Fin n → ℝ) => (p.sliceAt z.1).val z.2) := by
  have h : Measurable (fun z : ℝ × (Fin n → ℝ) => ⌊z.1/τ⌋₊+1) :=
    (Nat.floor_mono.measurable.comp (measurable_fst.div_const τ)).add_const 1
  have m : Measurable (fun z : (Fin n → ℝ) × ℕ => (p.w z.2).val z.1) :=
    measurable_from_prod_countable_left fun j => (p.w j).meas
  exact m.comp (measurable_snd.prodMk h)

theorem euler_mode_bounds (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hd : ∀ i, 0 < d i)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) (hn : 0 ≤ H)
    (b : NeumannBasis U) (i : b.ι) :
    ∃ B K : ℝ, 0 ≤ K ∧ ∀ (τ : ℝ) (p : EulerPath U N q d τ H),
      (∀ j, |eulerProbe φ (b.e i) (p.w j)| ≤ B) ∧
      ∀ k : ℕ, (∑ j ∈ Finset.range k, |eulerProbe φ (b.e i) (p.w j) -
        eulerProbe φ (b.e i) (p.w (j+1))|) ≤ K*((k:ℝ)*τ + H) := by
  let _ := domainProbability op bd ne
  obtain ⟨M,mp,mb⟩ := b.bounded op bd ne lip i
  obtain ⟨A,ha⟩ := kg.exists_bound_of_continuous sm.continuous
  obtain ⟨K,kp,var⟩ := euler_variation (U := U) sm kg mp.le hq hd
  let a := fun x k => (b.w i).val.snd k x
  have y : 0 ≤ probeCost U a := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨M*|A|,K*(1+probeCost U a),by positivity,?_⟩
  intro τ p
  constructor
  · intro j
    unfold eulerProbe
    refine (abs_integral_le_integral_abs).trans ?_
    have h : ∀ᵐ x ∂domainMeasure U, |b.e i x * φ ((p.w j).val x)| ≤ M*|A| := by
      filter_upwards [mb] with x hx
      rw [abs_mul]
      exact mul_le_mul hx ((ha _).trans (le_abs_self _)) (abs_nonneg _) mp.le
    simpa using integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (integrable_const _) h
  intro k
  refine (var τ H p _ a (Lp.stronglyMeasurable _).measurable (b.gradient i) mb k).trans ?_
  rw [mul_assoc K]
  apply mul_le_mul_of_nonneg_left _ kp.le
  nlinarith [mul_nonneg y hn]

end SpatialRDAttractor.Entry
