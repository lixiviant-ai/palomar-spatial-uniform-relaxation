module

public import SpatialRelaxation.EulerDensity
public import SpatialRelaxation.TensorSlab

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]

theorem tensor_sum_bound {D hi B Y : ℝ} (dp : 0 < D) (yn : 0 ≤ Y)
    {z : S → ℝ} {p : Fin n → S → ℝ} (nn : ∀ j, 0 ≤ z j)
    (i : S) (A : Fin n → Fin n → ℝ) (b G : Fin n → ℝ)
    (ha : ∀ k l, |A k l| ≤ hi) (hb : ∀ k, |b k| ≤ B)
    (h : ∀ k l, |p l i * G k| ≤ D * (Y + floorSum z (p k) + floorSum z (p l)) ∧
      |z i * G k| ≤ D * (1 + Y + floorSum z (p k))) :
    |∑ k, ((∑ l, A k l * p l i) - b k * z i) * G k| ≤
      (n * (n * (|hi| * (D * 2)) + |B| * D)) * (1 + Y + ∑ k, floorSum z (p k)) := by
  let Z := ∑ k, floorSum z (p k)
  have sub (k) : floorSum z (p k) ≤ Z :=
    Finset.single_le_sum (f := fun l => floorSum z (p l)) (fun _ _ => floorSum_nonneg nn _)
      (Finset.mem_univ k)
  let T := 1 + Y + Z
  have step (k l) : |A k l * p l i * G k| ≤ |hi| * (D * 2) * T := by
    rw [mul_assoc,abs_mul,mul_assoc |hi|,mul_assoc D]
    refine mul_le_mul ((ha k l).trans (le_abs_self _)) ((h k l).1.trans ?_) (abs_nonneg _)
      (abs_nonneg _)
    apply mul_le_mul_of_nonneg_left _ dp.le
    unfold T
    linarith [sub k, sub l]
  have drift (k) : |b k * z i * G k| ≤ |B| * D * T := by
    rw [mul_assoc,abs_mul,mul_assoc]
    exact mul_le_mul ((hb k).trans (le_abs_self _))
      ((h k k).2.trans (mul_le_mul_of_nonneg_left (add_le_add_right (sub k) _) dp.le))
      (abs_nonneg _) (abs_nonneg _)
  have row (k) : |((∑ l, A k l * p l i) - b k * z i) * G k| ≤
      (n * (|hi| * (D * 2)) + |B| * D) * T := by
    rw [sub_mul,Finset.sum_mul,add_mul]
    refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (drift k))
    simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) fun l _ => step k l
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [T,Z,mul_assoc] using Finset.sum_le_sum (s := Finset.univ) fun k _ => row k

theorem tensor_integrate [IsProbabilityMeasure (domainMeasure U)]
    (g : S → neumannForm U)
    (nn : ∀ᵐ x ∂domainMeasure U, ∀ j, 0 ≤ formInclusion U (g j) x)
    {v : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (hv : SobolevGradient (domainMeasure U) v a)
    {H : (Fin n → ℝ) → ℝ} {C : ℝ}
    (bound : ∀ᵐ x ∂domainMeasure U, |H x| ≤ C * (1 + (∑ k, (a x k)^2) + eulerDensity g x)) :
    |∫ x, H x ∂domainMeasure U| ≤
      C*(1 + (∫ x, ∑ k, (a x k)^2 ∂domainMeasure U) + ∑ j, eulerCost (g j) 1) := by
  obtain ⟨ig,eq⟩ := euler_density g nn
  have ia := integrable_finsetSum Finset.univ fun k _ => (hv.2.1 k).integrable_sq
  have ic := integrable_const (μ := domainMeasure U) (1:ℝ)
  have e : (∫ _x, (1:ℝ) ∂domainMeasure U) = 1 := by simp
  rw [← eq]
  have ee := integral_add' ic ia
  rw [e] at ee
  rw [← ee,← integral_add (ic.add ia) ig,← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (((ic.add ia).add ig).const_mul C) bound)

end SpatialRDAttractor.Entry
