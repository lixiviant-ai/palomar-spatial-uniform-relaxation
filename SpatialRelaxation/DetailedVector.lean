module

public import SpatialRelaxation.JordanLift

@[expose] public section
namespace SpatialRDAttractor.Entry
variable {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {μ l : ℝ}

/-- A minimizing Rayleigh vector is an eigenvector. In the constant
block we only vary in compatible directions, including the residual. -/
theorem detailed_vector (hq : N.Balanced q)
    (sym : ∀ x y, (∑ i, x i * N.reactionOp q y i) = ∑ i, y i*N.reactionOp q x i)
    (bound : ∀ y, (μ=0 → N.meanMode q y) →
      l * (∑ i,y i^2) ≤ (∑ i,y i*N.gramOp q y i)+2*μ*(∑ i,d i*y i^2))
    (x : S → ℝ) (compat : μ=0 → N.meanMode q x) (unit : ∑ i, x i^2 = 1)
    (eq : (∑ i,x i*N.gramOp q x i)+2*μ*(∑ i,d i*x i^2) = l) :
    ((-l/2 : ℝ) : ℂ) ∈ N.modeSpectrum q d μ := by
  let R := fun (w : S → ℝ) i => -2*N.reactionOp q w i + (2*μ*d i-l)*w i
  let B := fun (v w : S → ℝ) => ∑ i, v i*R w i
  have expand (v w : S → ℝ) :
      B v w = -2*(∑ i, v i*N.reactionOp q w i) +
        2*μ*(∑ i, d i*(v i*w i))-l*(∑ i, v i*w i) := by
    unfold B R
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have swap (v w) : B v w = B w v := by
    rw [expand,expand,sym v w]
    simp only [mul_comm (v _) (w _)]
  have shift (v w z : S → ℝ) (t : ℝ) : B (fun i => v i+t*w i) z = B v z + t*B w z := by
    unfold B
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have diag (v) : B v v =
      (∑ i, v i*N.gramOp q v i)+2*μ*(∑ i,d i*v i^2)-l*(∑ i, v i^2) := by
    rw [expand]
    simp only [sq]
    linarith only [N.reactionOp_symmetric hq v v]
  have zero : B x x = 0 := by rw [diag,eq,unit,mul_one,sub_self]
  let y := R x
  have hy (h : μ = 0) : N.meanMode q y := by
    intro w hw
    have id (i) : w i*y i = -2*(w i*N.reactionOp q x i)-l*(w i*x i) := by
      unfold y R
      rw [h]
      ring
    simp only [id,Finset.sum_sub_distrib,← Finset.mul_sum,
      N.reactionOp_image q x w hw,compat h w hw,mul_zero,sub_zero]
  have vary (t : ℝ) : 0 ≤ B y y + t*(2*B y x) := by
    let z := fun i => y i+t*x i
    have hz (h : μ = 0) : N.meanMode q z := by
      intro w hw
      simp only [z,mul_add,mul_left_comm (w _) t,Finset.sum_add_distrib,
        ← Finset.mul_sum,hy h w hw,compat h w hw,mul_zero,add_zero]
    have nn : 0 ≤ B z z := by rw [diag]; exact sub_nonneg.mpr (bound z hz)
    unfold z at nn
    rw [shift,swap y,swap x (fun i => y i+t*x i),shift,shift,zero,swap x y] at nn
    linarith only [nn]
  have ortho : B y x = 0 := by
    by_contra bad
    have v := vary ((-B y y-1)/(2*B y x))
    rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) bad)] at v
    linarith
  have yr (i) : R x i = 0 := by
    change (∑ k, R x k*R x k) = 0 at ortho
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_self_nonneg (R x k))).mp ortho i (Finset.mem_univ _))
  have act : blockAction N q d μ x = (-l/2 : ℝ) • x := by
    funext i
    simp only [blockAction,Pi.smul_apply,smul_eq_mul]
    have h := yr i
    unfold R at h
    linarith
  let z : S → ℂ := fun i => x i
  refine ⟨z,⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩,?_⟩
  · funext i
    apply Complex.ext
    · simp only [N.complexBlock_real,z,Complex.ofReal_re,Pi.smul_apply,smul_eq_mul,
        Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero]
      exact congrFun act i
    simp [N.complexBlock_imaginary,z,Complex.mul_im,Network.reactionOp,Network.complexPair]
  · intro hz
    have hx (i) : x i = 0 := by simpa [z] using congrFun hz i
    simp [hx] at unit
  intro h
  exact ⟨compat h,fun w _ => by simp [z]⟩

end SpatialRDAttractor.Entry

