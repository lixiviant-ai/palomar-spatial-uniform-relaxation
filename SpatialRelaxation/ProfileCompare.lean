module

public import SpatialRelaxation.ProfileTest

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]
    {q : S → ℝ} {b : NeumannBasis U}

/-- Changing all coefficients by at most h perturbs the spatial error
by at most a constant times h, uniformly in the solution. -/
theorem profile_compare (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : ∀ i, 0 < q i) (s : Finset b.ι) :
    ∃ K : ℝ, 0 < K ∧ ∀ (u : (Fin n → ℝ) → S → ℝ) (Y Z : b.ι → S → ℝ) (h : ℝ),
      (∀ i, Integrable (fun x => u x i) (domainMeasure U)) → 0 ≤ h →
      (∀ j ∈ s, ∀ i, |Y j i-Z j i| ≤ h) →
      profileError U q u (b.synthesis s Z) ≤ profileError U q u (b.synthesis s Y)+K*h := by
  let _ := domainProbability op bd ne
  obtain ⟨C,cp,bound⟩ := b.synthesis_bound op bd ne lip hq s (fun _ => 1) (fun _ => one_pos)
  have pn : 0 ≤ ∑ i, q i*C := Finset.sum_nonneg fun i _ => (mul_pos (hq i) cp).le
  refine ⟨(∑ i, q i*C)+1,by positivity,?_⟩
  intro u Y Z h iu hp close
  have point := bound (fun j i => Y j i-Z j i) h hp (fun j hj i => by
    simpa only [one_mul] using close j hj i)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (show (0:ℝ) ≤ 1 by norm_num)) hp) _)
  unfold profileError
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let F := fun (W : b.ι → S → ℝ) x => |u x i-q i-√(q i)*b.synthesis s W x i|
  have fi (W) : Integrable (F W) (domainMeasure U) :=
    (((iu i).sub (integrable_const _)).sub ((b.synthesis_integrable s W i).const_mul _)).abs
  have cmp : ∀ᵐ x ∂domainMeasure U, F Z x ≤ F Y x + q i*C*h := by
    filter_upwards [point] with x hx
    have sp := sqrt_pos.mpr (hq i)
    have hi := hx i
    rw [abs_div,abs_of_pos sp,div_le_iff₀ sp] at hi
    have eq : b.synthesis s (fun j k => Y j k - Z j k) x i =
        b.synthesis s Y x i - b.synthesis s Z x i := by
      simp only [NeumannBasis.synthesis,mul_sub,Finset.sum_sub_distrib]
    rw [eq] at hi
    unfold F
    rw [show u x i-q i-√(q i)*b.synthesis s Z x i =
      u x i-q i-√(q i)*b.synthesis s Y x i +
        √(q i)*(b.synthesis s Y x i-b.synthesis s Z x i) by ring]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul,abs_of_pos sp]
    refine (mul_le_mul_of_nonneg_left hi sp.le).trans_eq ?_
    rw [show √(q i)*(C*h*√(q i)) = √(q i)^2*C*h by ring,sq_sqrt (hq i).le]
  have est := integral_mono_ae (fi Z) ((fi Y).add (integrable_const _)) cmp
  simp only [Pi.add_apply] at est
  rw [integral_add (fi Y) (integrable_const _),integral_const] at est
  simpa only [F,probReal_univ,one_smul] using est

end SpatialRDAttractor.Entry

