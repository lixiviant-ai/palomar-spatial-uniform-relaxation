module

public import SpatialRelaxation.NeumannNashForm
public import SpatialRelaxation.NeumannTail
public import SpatialRelaxation.NeumannTrunc

@[expose] public section

open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}

private theorem tail_scale (A : ℝ) (n i : ℕ) :
    (2:ℝ)^i * (A*((1/(2*2^i))^2*1 +
      (((1/(2*2^i))^n)⁻¹)^2*(1/((2^i)^(n+1)))^2)) =
      A*(1/4+((2:ℝ)^n)^2)*(1/2:ℝ)^i := by
  rw [pow_succ (2^i:ℝ),div_pow (1:ℝ) (2*2^i) n,mul_pow (2:ℝ) (2^i) n,
    div_pow (1:ℝ) 2 i,one_pow,one_pow]
  field_simp
  ring

theorem tail_nash_of_trunc (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U)
    (trunc : ∀ v w, SobolevGradient (domainMeasure U) v w → ∀ k : ℝ, ∃ p,
      SobolevGradient (domainMeasure U) (fun x => max (v x-k) 0) p ∧
      (∫ x, ∑ i, (p x i)^2 ∂domainMeasure U) ≤ (∫ x, ∑ i, (w x i)^2 ∂domainMeasure U)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v w, SobolevGradient (domainMeasure U) v w →
      (∫ x, (v x)^2 ∂domainMeasure U) ≤ 1 →
      (∫ x, ∑ i, (w x i)^2 ∂domainMeasure U) ≤ 1 →
      ∀ i : ℕ, (2:ℝ)^i * excessSq (domainMeasure U) v (((2:ℝ)^i)^(n+1)) ≤ C*(1/2:ℝ)^i := by
  let _ := domainProbability op bd ne
  obtain ⟨A,ap,b⟩ := form_nash op bd ne lip
  refine ⟨A*(1/4+((2:ℝ)^n)^2),by positivity,?_⟩
  intro v w h hv hw i
  let k := ((2:ℝ)^i)^(n+1)
  let t := 1/(2*(2:ℝ)^i)
  have kp : 0 < k := by unfold k; positivity
  have tp : 0 < t := by unfold t; positivity
  have tu : t ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))
  obtain ⟨p,hp,bp⟩ := trunc v w h k
  have z := (excess_step h.1 (j := 0) le_rfl kp).1
  rw [sub_zero] at z
  have e := z.trans (div_le_div_of_nonneg_right ((excess_le h.1 0 le_rfl).trans hv) kp.le)
  have g := (b t tp tu _ _ hp).trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (bp.trans hw) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) e 2) (sq_nonneg _))) ap.le)
  exact (mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ (2:ℝ)^i)).trans_eq (tail_scale A n i)

theorem tail_nash (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) :
    ∃ C : ℝ, 0 < C ∧ ∀ v w, SobolevGradient (domainMeasure U) v w →
      (∫ x, (v x)^2 ∂domainMeasure U) ≤ 1 →
      (∫ x, ∑ i, (w x i)^2 ∂domainMeasure U) ≤ 1 →
      ∀ i : ℕ, (2:ℝ)^i * excessSq (domainMeasure U) v (((2:ℝ)^i)^(n+1)) ≤ C*(1/2:ℝ)^i := by
  let _ := domainProbability op bd ne
  refine tail_nash_of_trunc op bd ne lip ?_
  intro v w h k
  refine ⟨_,h.trunc k,?_⟩
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) (integrable_finsetSum _ fun i _ =>
      (h.2.1 i).integrable_sq) ?_
  filter_upwards with x
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases p : k < v x
  · simp [p]
  · simp [p,sq_nonneg]

end SpatialRDAttractor.Entry
