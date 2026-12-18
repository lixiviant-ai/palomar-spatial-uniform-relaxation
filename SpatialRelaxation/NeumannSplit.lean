module

public import SpatialRelaxation.NeumannRayleigh
public import Mathlib.MeasureTheory.Function.L2Space

/-! Orthogonal splitting of the mass and reaction energy into spatial
means and fluctuations, before imposing any compatibility condition. -/

@[expose] public section

open MeasureTheory

namespace SpatialRDAttractor.Entry

variable {S E X : Type*} [Fintype S] [Fintype E] [MeasurableSpace X] {ν : Measure X}

omit [Fintype E] in
private theorem jump_lp (N : Network S E) (q : S → ℝ) (z : X → S → ℝ)
    (h : ∀ i, MemLp (fun x => z x i) 2 ν) (e : E) :
    MemLp (fun x => N.jumpPair q (z x) e) 2 ν := by
  simp_rw [N.jumpPair_sum]
  exact memLp_finsetSum _ fun i _ => (h i).mul_const _

theorem gram_integrable (N : Network S E) (q : S → ℝ) (z : X → S → ℝ)
    (h : ∀ i, MemLp (fun x => z x i) 2 ν) :
    Integrable (fun x => ∑ i, z x i * N.gramOp q (z x) i) ν := by
  simp_rw [N.gramOp_energy]
  exact integrable_finsetSum _ fun e _ => (jump_lp N q z h e).integrable_sq.const_mul _

variable [IsProbabilityMeasure ν]

private theorem sq_split {f : X → ℝ} (h : MemLp f 2 ν) :
    (∫ x, f x ^ 2 ∂ν) = (∫ x, f x ∂ν)^2 + ∫ x, (f x - ∫ y, f y ∂ν)^2 ∂ν := by
  let m := ∫ x, f x ∂ν
  have i := h.integrable_sq
  have j := ((h.integrable (by norm_num)).const_mul 2).mul_const m
  have ij : Integrable (fun x => f x^2 - 2*f x*m) ν := i.sub j
  change _ = m^2 + ∫ x, (f x-m)^2 ∂ν
  simp only [sub_sq]
  rw [integral_add ij (integrable_const _),integral_sub i j,
    integral_mul_const,integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold m
  ring

theorem neumann_split (N : Network S E) (q : S → ℝ) (z : X → S → ℝ)
    (h : ∀ i, MemLp (fun x => z x i) 2 ν) :
    let m := fun i => ∫ x, z x i ∂ν
    let w := fun x => z x - m
    ((∫ x, ∑ i, z x i ^ 2 ∂ν) = (∑ i, m i ^ 2) + ∫ x, ∑ i, w x i ^ 2 ∂ν) ∧
    ((∫ x, ∑ i, z x i * N.gramOp q (z x) i ∂ν) =
      (∑ i, m i * N.gramOp q m i) + ∫ x, ∑ i, w x i * N.gramOp q (w x) i ∂ν) := by
  intro m w
  have hw (i) : MemLp (fun x => w x i) 2 ν := (h i).sub (memLp_const _)
  constructor
  · rw [integral_finsetSum _ (fun i _ => (h i).integrable_sq),
      integral_finsetSum _ (fun i _ => (hw i).integrable_sq),← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => sq_split (h i)
  simp_rw [N.gramOp_energy]
  rw [integral_finsetSum _ (fun e _ => (jump_lp N q z h e).integrable_sq.const_mul _),
    integral_finsetSum _ (fun e _ => (jump_lp N q w hw e).integrable_sq.const_mul _),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have avg : (∫ x, N.jumpPair q (z x) e ∂ν) = N.jumpPair q m e := by
    simp_rw [N.jumpPair_sum]
    rw [integral_finsetSum _ (fun i _ => ((h i).integrable (by norm_num)).mul_const _)]
    simp only [integral_mul_const,m]
  have eq (x) : N.jumpPair q (z x) e - N.jumpPair q m e = N.jumpPair q (w x) e := by
    simp only [N.jumpPair_sum,w,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [integral_const_mul,integral_const_mul,sq_split (jump_lp N q z h e),avg,mul_add]
  simp_rw [eq]

end SpatialRDAttractor.Entry

