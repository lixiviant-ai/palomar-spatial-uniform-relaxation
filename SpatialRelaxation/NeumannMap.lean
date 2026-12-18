module

public import SpatialRelaxation.NeumannSystem

@[expose] public section
open MeasureTheory Filter Set
namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S]

noncomputable def mapSpeed (P : (S → ℝ) →ₗ[ℝ] (S → ℝ)) (V : S → ℝ → ℝ)
    (i : S) (t : ℝ) := P (fun k => V k t) i

theorem linear_row [DecidableEq S] (P : (S → ℝ) →ₗ[ℝ] (S → ℝ)) (x : S → ℝ) (i : S) :
    P x i = ∑ k, P (Pi.single k 1) i * x k := by
  have e : ∑ k, x k • (Pi.single k (1:ℝ) : S → ℝ) = x := by
    funext k
    simp [Finset.sum_apply,Pi.single_apply]
  exact calc
    P x i = P (∑ k, x k • (Pi.single k (1:ℝ) : S → ℝ)) i := by rw [e]
    _ = _ := by simp [map_sum,Finset.sum_apply,mul_comm]

theorem linear_cost (P : (S → ℝ) →ₗ[ℝ] (S → ℝ)) (C : S → ℝ) (cp : ∀ k, 0 < C k) :
    ∃ D : S → ℝ, (∀ i, 0 < D i) ∧ ∀ x : S → ℝ, ∀ r : ℝ,
      (∀ k, |x k| ≤ C k*r) → ∀ i, |P x i| ≤ D i*r := by
  classical
  let w (i k : S) := |P (Pi.single k 1) i| * C k
  have wp (i k) : 0 ≤ w i k := mul_nonneg (abs_nonneg _) (cp k).le
  refine ⟨fun i => (∑ k, w i k)+1,fun i =>
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ => wp i k) one_pos,?_⟩
  intro x r h i
  have rp := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (h i)) (cp i)
  rw [linear_row,add_mul,one_mul,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans
    (le_add_of_nonneg_right rp))
  intro k _
  unfold w
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h k) (abs_nonneg _)

theorem map_primitive (P : (S → ℝ) →ₗ[ℝ] (S → ℝ)) (V : S → ℝ → ℝ)
    (x : S → ℝ) (i : S) (T : ℝ) (iv : ∀ k, IntervalIntegrable (V k) volume 0 T) :
    IntervalIntegrable (mapSpeed P V i) volume 0 T ∧
      primitive (P x i) (mapSpeed P V i) T =
        P (fun k => primitive (x k) (V k) T) i := by
  classical
  have e : mapSpeed P V i = fun t => ∑ k, P (Pi.single k 1) i * V k t :=
    funext fun _ => linear_row P _ i
  have w (k : S) (_ : k ∈ Finset.univ) :
      IntervalIntegrable (fun t => P (Pi.single k 1) i * V k t) volume 0 T :=
    (iv k).const_mul _
  rw [e]
  constructor
  · rw [intervalIntegrable_iff]
    exact integrable_finsetSum _ (fun k hk => intervalIntegrable_iff.mp (w k hk))
  unfold primitive
  rw [intervalIntegral.integral_finsetSum w,linear_row P x,linear_row P (fun k => _ + _)]
  simp only [intervalIntegral.integral_const_mul,mul_add,Finset.sum_add_distrib]

end SpatialRDAttractor.Entry

