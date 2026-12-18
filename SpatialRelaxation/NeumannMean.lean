module

public import SpatialRelaxation.NeumannRayleigh
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Controlling the defect of the mean by the quadratic correction from compatibility. -/

@[expose] public section

namespace SpatialRDAttractor.Network

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

omit [Fintype I] in
theorem mean_decompose (q m : S → ℝ) :
    ∃ w, N.normalMode q w ∧ N.meanMode q (m-w) := by
  let V : Submodule ℝ (EuclideanSpace ℝ S) :=
    { carrier := {x | N.normalMode q (fun i => x i)}
      zero_mem' := by
        intro e
        simp [N.jumpPair_sum]
      add_mem' := by
        intro x y hx hy e
        simp only [N.jumpPair_sum, PiLp.add_apply, add_mul, Finset.sum_add_distrib]
        have a := hx e
        have b := hy e
        rw [N.jumpPair_sum] at a b
        exact (congrArg₂ (· + ·) a b).trans (add_zero _)
      smul_mem' := by
        intro c x hx e
        simp only [N.jumpPair_sum, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        have a := hx e
        rw [N.jumpPair_sum] at a
        exact (congrArg (c * ·) a).trans (mul_zero _) }
  let x : EuclideanSpace ℝ S := WithLp.toLp 2 m
  refine ⟨fun i => V.starProjection x i, V.starProjection_apply_mem x, ?_⟩
  intro v hv
  let y : EuclideanSpace ℝ S := WithLp.toLp 2 v
  have h : inner ℝ y (x - V.starProjection x) = 0 :=
    (Submodule.sub_starProjection_mem_orthogonal (K := V) x) y hv
  simp only [PiLp.inner_apply, Real.inner_apply] at h
  exact h

theorem mean_penalty {q m a : S → ℝ} {l : ℝ} (hl : 0 ≤ l)
    (ray : ∀ x, N.meanMode q x → l * (∑ i, x i^2) ≤ ∑ i, x i * N.gramOp q x i)
    (comp : N.meanMode q (m+a)) :
    l*(∑ i, m i^2) - (∑ i, m i * N.gramOp q m i) ≤ l*(∑ i, a i^2) := by
  obtain ⟨w,hw,hk⟩ := N.mean_decompose q m
  have gram : (∑ i, (m-w) i * N.gramOp q (m-w) i) = ∑ i, m i * N.gramOp q m i := by
    rw [N.gramOp_energy, N.gramOp_energy]
    refine Finset.sum_congr rfl fun e _ => ?_
    have he := hw e
    rw [N.jumpPair_sum] at he
    simp only [N.jumpPair_sum, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, he, sub_zero]
  have aux : (∑ i, m i^2) ≤ (∑ i, (m-w) i^2) + ∑ i, a i^2 := by
    have h : (∑ i, (m-w) i^2) + (∑ i, a i^2) - (∑ i, m i^2) +
        2*(∑ i, w i*(m+a) i) = ∑ i, (a i+w i)^2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rw [comp w hw, mul_zero, add_zero] at h
    exact sub_nonneg.mp (h.symm ▸ (Finset.sum_nonneg fun i _ => sq_nonneg (a i+w i)))
  have r := ray _ hk
  rw [gram] at r
  linarith only [r, mul_le_mul_of_nonneg_left aux hl]

end SpatialRDAttractor.Network

