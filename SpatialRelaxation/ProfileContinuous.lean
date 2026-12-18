module

public import SpatialRelaxation.ProfileShape

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]
    {b : NeumannBasis U}

/-- An essentially bounded test defines a continuous functional on L¹. -/
private theorem profile_functional {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} {L : ℝ} (lp : 0 < L) (mg : AEStronglyMeasurable g μ)
    (bg : ∀ᵐ x ∂μ, |g x| ≤ L) :
    Continuous (fun a : Lp ℝ 1 μ => ∫ x, g x * a x ∂μ) := by
  have it (a : Lp ℝ 1 μ) : Integrable (fun x => g x * a x) μ :=
    (L1.integrable_coeFn a).bdd_mul mg (c := L)
      (bg.mono fun x hx => by rwa [Real.norm_eq_abs])
  refine LipschitzWith.continuous (K := ⟨L,lp.le⟩) (LipschitzWith.of_dist_le_mul ?_)
  intro a c
  change dist (∫ x, g x * a x ∂μ) (∫ x, g x * c x ∂μ) ≤ L * dist a c
  rw [Real.dist_eq,← integral_sub (it a) (it c),L1.dist_eq_integral_dist,← integral_const_mul]
  simp only [Real.dist_eq]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae ((it a).sub (it c)).abs
    (((L1.integrable_coeFn a).sub (L1.integrable_coeFn c)).abs.const_mul L) ?_)
  filter_upwards [bg] with x hx
  simp only [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem profile_pair_continuous (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (q : S → ℝ) (v : S → ℝ → Lp ℝ 1 (domainMeasure U))
    (cv : ∀ i, Continuous (v i)) (s : Finset b.ι) (Y : ℝ → b.ι → S → ℝ)
    (cy : ∀ j i, Continuous (fun t => Y t j i)) :
    Continuous (fun t => ∑ i, ∫ x, b.synthesis s (Y t) x i *
      ((v i t x-q i)/√(q i)) ∂domainMeasure U) := by
  let _ := domainProbability op bd ne
  let w := fun t x i => (v i t x-q i)/√(q i)
  have term (j t i) : Integrable (fun x => b.e j x * w t x i) (domainMeasure U) := by
    obtain ⟨L,_,he⟩ := b.bounded op bd ne lip j
    exact (((L1.integrable_coeFn (v i t)).sub (integrable_const _)).div_const _).bdd_mul
      (Lp.memLp (b.e j)).aestronglyMeasurable (c := L)
      (he.mono fun x hx => by rwa [Real.norm_eq_abs])
  have ct (j i) : Continuous (fun t => ∫ x, b.e j x * w t x i ∂domainMeasure U) := by
    obtain ⟨L,lp,he⟩ := b.bounded op bd ne lip j
    have mg := (Lp.memLp (b.e j)).aestronglyMeasurable
    have base := (profile_functional lp mg he).comp (cv i)
    have ie : Integrable (fun x => b.e j x * q i) (domainMeasure U) :=
      ((Lp.memLp (b.e j)).integrable (by norm_num)).mul_const _
    refine ((base.sub (continuous_const (y := ∫ x, b.e j x * q i ∂domainMeasure U))).div_const
      (√(q i))).congr ?_
    intro t
    have iv : Integrable (fun x => b.e j x * v i t x) (domainMeasure U) :=
      (L1.integrable_coeFn (v i t)).bdd_mul mg (c := L)
        (he.mono fun x hx => by rwa [Real.norm_eq_abs])
    simp only [Pi.sub_apply,Function.comp_apply,w,← mul_div_assoc,mul_sub,integral_div,integral_sub iv ie]
  have proj (t i) : (∫ x, b.synthesis s (Y t) x i * w t x i ∂domainMeasure U) =
      ∑ j ∈ s, b.shapeSign j * Y t j i * (∫ x, b.e j x * w t x i ∂domainMeasure U) := by
    have eq (x) : b.synthesis s (Y t) x i * w t x i =
        ∑ j ∈ s, b.shapeSign j * Y t j i * (b.e j x * w t x i) := by
      rw [NeumannBasis.synthesis,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [eq]
    rw [integral_finsetSum _ (fun j _ => (term j t i).const_mul (b.shapeSign j * Y t j i))]
    simp only [integral_const_mul]
  change Continuous (fun t => ∑ i, ∫ x, b.synthesis s (Y t) x i * w t x i ∂domainMeasure U)
  simp_rw [proj]
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (cy j i)).mul (ct j i)

end SpatialRDAttractor.Entry

