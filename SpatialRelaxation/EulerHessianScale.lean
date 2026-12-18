module

public import SpatialRelaxation.EulerCutJet
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace SpatialRDAttractor.Entry

/-- The Hessian terms lose a factor of the logarithmic cutoff width.
The dimension and plateau enter only in the uniform constant. -/
theorem euler_hessian_scale {C : ℝ} (cp : 0 < C) (A : ℝ) (S : Type*) [Fintype S] :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℝ), 0 < R → ∀ (z p r : S → ℝ) (i : S),
      (∀ j, 0 ≤ z j) → let s := 1+∑ j, z j
      ∀ a b : ℝ, |a| ≤ C/(s*R) → |b| ≤ C/(s^2*R) →
      |p i * a * (∑ j,r j) + r i * a * (∑ j,p j) +
        (z i-A) * b * (∑ j,p j) * (∑ j,r j)| ≤ (K/R) * ((‖p‖^2+‖r‖^2)/s) := by
  let n : ℝ := Fintype.card S
  have hn : 0 ≤ n := by unfold n; positivity
  let D := C*(2*n + (1+|A|)*n^2)
  have hd : 0 ≤ D := by unfold D; positivity
  refine ⟨D+1,by positivity,?_⟩
  intro R rp z p r i nn s a b ha hb
  have h1 : 1 ≤ s := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => nn j)
  have sp := zero_lt_one.trans_le h1
  have zi : z i ≤ ∑ j, z j :=
    Finset.single_le_sum (f := z) (fun j _ => nn j) (Finset.mem_univ i)
  have za : |z i-A| ≤ (1+|A|)*s := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (nn i),add_mul,one_mul]
    exact add_le_add (zi.trans (le_add_of_nonneg_left zero_le_one))
      (le_mul_of_one_le_right (abs_nonneg A) h1)
  have hs (v : S → ℝ) : |∑ j, v j| ≤ n * ‖v‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa [n] using (Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => show |v j| ≤ ‖v‖ from norm_le_pi_norm v j))
  have hp : |p i| ≤ ‖p‖ := norm_le_pi_norm p i
  have hr : |r i| ≤ ‖r‖ := norm_le_pi_norm r i
  calc
    _ ≤ |p i * a * (∑ j,r j)| + |r i * a * (∑ j,p j)| +
        |(z i-A) * b * (∑ j,p j) * (∑ j,r j)| :=
      (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ ‖p‖ * (C/(s*R)) * (n*‖r‖) + ‖r‖ * (C/(s*R)) * (n*‖p‖) +
        (1+|A|)*s * (C/(s^2*R)) * (n*‖p‖) * (n*‖r‖) := by
      simp only [abs_mul]
      gcongr
      all_goals apply hs
    _ = (D/R) * ((‖p‖*‖r‖)/s) := by
      unfold D
      field_simp
      ring
    _ ≤ _ := by
      have hpr : ‖p‖*‖r‖ ≤ ‖p‖^2+‖r‖^2 := by
        nlinarith [sq_nonneg (‖p‖-‖r‖),mul_nonneg (norm_nonneg p) (norm_nonneg r)]
      gcongr
      exact le_add_of_nonneg_right zero_le_one

end SpatialRDAttractor.Entry
