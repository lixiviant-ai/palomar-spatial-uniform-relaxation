module

public import SpatialRelaxation.ProfileSquare
public import SpatialRelaxation.NeumannBound

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]
    {q : S → ℝ} {b : NeumannBasis U}

/-- A single retained coefficient is observable by testing the physical
profile against its bounded eigenfunction, even in the presence of all
the other modes. -/
theorem sharp_observe (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : ∀ i, 0 < q i) (s : Finset b.ι) (j : b.ι) (hj : j ∈ s) :
    ∃ K : ℝ, 0 < K ∧ ∀ Y : b.ι → S → ℝ, ‖Y j‖ ≤
      K * ∑ i, ∫ x, |√(q i)*b.synthesis s Y x i| ∂domainMeasure U := by
  let _ := domainProbability op bd ne
  obtain ⟨L,lp,bound⟩ := b.bounded op bd ne lip j
  let K := (∑ i, L / √(q i)) + 1
  have kn (i) : 0 ≤ L / √(q i) := by positivity
  have kp : 0 < K := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => kn i) one_pos
  refine ⟨K,kp,?_⟩
  intro Y
  let D := fun i => ∫ x, |√(q i)*b.synthesis s Y x i| ∂domainMeasure U
  have dn (i) : 0 ≤ D i := integral_nonneg fun _ => abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg kp.le
    (Finset.sum_nonneg fun i _ => dn i))).mpr fun i => ?_
  have ki : L / √(q i) ≤ K :=
    (Finset.single_le_sum (f := fun k => L / √(q k)) (fun k _ => kn k)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one)
  refine le_trans (b := K * D i) ?_ (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := D) (fun k _ => dn k) (Finset.mem_univ i)) kp.le)
  have sign : |b.shapeSign j| = 1 := by
    rw [← sqrt_sq_eq_abs,b.shapeSign_sq,sqrt_one]
  have eq := congrArg abs (b.synthesis_projection s Y i j hj)
  rw [abs_mul,sign,one_mul] at eq
  unfold D
  rw [Real.norm_eq_abs,← eq,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono_ae
    ((Lp.memLp (b.e j)).integrable_mul (b.synthesis_mem s Y i)).abs
    (((b.synthesis_integrable s Y i).const_mul _).abs.const_mul _) ?_)
  filter_upwards [bound] with x hx
  rw [abs_mul,abs_mul,abs_of_pos (sqrt_pos.mpr (hq i)),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hx.trans ((div_le_iff₀ (sqrt_pos.mpr (hq i))).mp ki))
    (abs_nonneg _)

end SpatialRDAttractor.Entry

