module

public import SpatialRelaxation.NeumannNash
public import SpatialRelaxation.RootVarianceCore

@[expose] public section

open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}

private theorem smooth_normalized (op : IsOpen U) (bd : Bornology.IsBounded U)
    (ne : U.Nonempty) (lip : LipschitzBoundary U) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1/2 → ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f →
      (∫ x, (f x)^2 ∂domainMeasure U) ≤
        C * (t^2 * (∫ x, ∑ i, (coordGradient f x i)^2 ∂domainMeasure U) +
          ((t^n)⁻¹)^2 * (∫ x, |f x| ∂domainMeasure U)^2) := by
  have p := volumePos bd op ne
  obtain ⟨C,cp,h⟩ := smooth_nash op bd lip
  refine ⟨C*(1+volume.real U),by positivity,?_⟩
  intro t ht tu f hf
  let A := (volume.real U)⁻¹ * (∫ x in U, ∑ i, (coordGradient f x i)^2)
  let B := (volume.real U)⁻¹ * (∫ x in U, |f x|)
  have a : 0 ≤ A := mul_nonneg (by positivity)
    (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [domainMeasure,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,show (volume U).toReal = volume.real U from rfl]
  refine (mul_le_mul_of_nonneg_left (h t ht tu f hf) (inv_nonneg.mpr p.le)).trans ?_
  calc
    _ = C*(t^2*A + volume.real U*((t^n)⁻¹)^2*B^2) := by unfold A B; field_simp
    _ ≤ C*(1+volume.real U)*(t^2*A + ((t^n)⁻¹)^2*B^2) := by
      rw [mul_assoc C]
      apply mul_le_mul_of_nonneg_left _ cp.le
      nlinarith only [mul_nonneg (sq_nonneg ((t^n)⁻¹)) (sq_nonneg B),
        mul_nonneg (mul_nonneg p.le (sq_nonneg t)) a]

private theorem transfer_norms {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {v f : X → ℝ} (iv : MemLp v 2 μ) (ig : MemLp f 2 μ) :
    (∫ x, (v x)^2 ∂μ) ≤ 2*(∫ x, (v x-f x)^2 ∂μ) + 2*(∫ x, (f x)^2 ∂μ) ∧
    (∫ x, |f x| ∂μ)^2 ≤ 2*(∫ x, (v x-f x)^2 ∂μ) + 2*(∫ x, |v x| ∂μ)^2 := by
  have d : Integrable (fun x => (v x-f x)^2) μ := (iv.sub ig).integrable_sq
  constructor
  · rw [← integral_const_mul,← integral_const_mul,
      ← integral_add (d.const_mul _) (ig.integrable_sq.const_mul _)]
    refine integral_mono iv.integrable_sq ((d.const_mul _).add (ig.integrable_sq.const_mul _)) ?_
    intro x
    change (v x)^2 ≤ 2*(v x-f x)^2 + 2*(f x)^2
    nlinarith only [sq_nonneg (v x - 2*f x)]
  have k : Integrable (fun x => |v x-f x|) μ := ((iv.sub ig).integrable (by norm_num)).abs
  have k' : Integrable (fun x => |v x-f x|^2) μ := by simp only [sq_abs]; exact d
  let m := ∫ x, |v x-f x| ∂μ
  have e : m^2 ≤ ∫ x, (v x-f x)^2 ∂μ := by
    have b := integral_nonneg (μ := μ) (fun x => sq_nonneg (|v x-f x|-m))
    rw [(shiftVariance k k' m).2] at b
    simp only [sq_abs] at b
    unfold m at *
    linarith
  have a := (iv.integrable (by norm_num)).abs
  have i := (ig.integrable (by norm_num)).abs
  have c : (∫ x, |f x| ∂μ) ≤ m + ∫ x, |v x| ∂μ := by
    unfold m
    rw [← integral_add k a]
    apply integral_mono i (k.add a)
    intro x
    change |f x| ≤ |v x-f x| + |v x|
    simpa [abs_sub_comm (f x) (v x)] using abs_sub_le (f x) (v x) 0
  refine (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) c 2).trans ?_
  nlinarith only [e,sq_nonneg (m - ∫ x, |v x| ∂μ)]

/-- Nash estimate on the full Neumann form domain with probability
normalization. Both the function and its gradient are ambient limits. -/
theorem form_nash (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1/2 → ∀ v w,
      SobolevGradient (domainMeasure U) v w →
      (∫ x, (v x)^2 ∂domainMeasure U) ≤
        C * (t^2 * (∫ x, ∑ i, (w x i)^2 ∂domainMeasure U) +
          ((t^n)⁻¹)^2 * (∫ x, |v x| ∂domainMeasure U)^2) := by
  let μ := domainMeasure U
  let _ := domainProbability op bd ne
  obtain ⟨C,cp,smooth⟩ := smooth_normalized op bd ne lip
  refine ⟨4*C,by positivity,?_⟩
  rintro t ht tu v w ⟨iv,iw,f,c,b,d,p,q⟩
  have i : Integrable (fun x => ∑ k, (w x k)^2) μ :=
    integrable_finsetSum _ fun k _ => (iw k).integrable_sq
  let W := ∫ x, ∑ k, (w x k)^2 ∂μ
  let M := (∫ x, |v x| ∂μ)^2
  let D := fun j => ∫ x, ∑ k, (coordGradient (f j) x k - w x k)^2 ∂μ
  let F := fun j => ∫ x, (v x-f j x)^2 ∂μ
  let T := ((t^n)⁻¹)^2
  have l : Tendsto (fun j => 2*F j + 2*(C*(t^2*(2*D j+2*W) + T*(2*F j+2*M))))
      atTop (𝓝 (4*C*(t^2*W + T*M))) := by
    rw [show 4*C*(t^2*W + T*M) = 2*0+2*(C*(t^2*(2*0+2*W) + T*(2*0+2*M))) by ring]
    exact (p.const_mul 2).add ((((((q.const_mul 2).add_const (2*W)).const_mul (t^2)).add
      (((p.const_mul 2).add_const (2*M)).const_mul T)).const_mul C).const_mul 2)
  refine ge_of_tendsto l (Eventually.of_forall fun j => ?_)
  obtain ⟨a,r⟩ := transfer_norms iv (b j)
  have g := gradientTransfer (v := w) (f := coordGradient (f j)) iw (d j) i
  exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((smooth t ht tu (f j) (c j)).trans (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left g (sq_nonneg _))
        (mul_le_mul_of_nonneg_left r (sq_nonneg _))) cp.le)) (by norm_num)))

end SpatialRDAttractor.Entry
