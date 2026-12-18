module

public import SpatialRelaxation.Weak

/-! Contraction of a species Hessian in a common family of spatial directions. -/

@[expose] public section

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S I : Type*} [Fintype I]

/-- The same spatial directions may carry different coefficients for each
species. Neither orthogonality nor symmetry of the Hessian is required. -/
theorem tensor_contract
    (H : (S → ℝ) →L[ℝ] (S → ℝ) →L[ℝ] ℝ)
    (A : S → Fin n → Fin n → ℝ) (e : I → Fin n → ℝ) (d : I → S → ℝ)
    (g : Fin n → S → ℝ)
    (rep : ∀ i j k, A i j k = ∑ l, d l i * e l j * e l k) :
    ∑ j, H (g j) (diffusion A g j) =
      ∑ l, H (fun i => ∑ j, e l j * g j i) (fun i => d l i * ∑ j, e l j * g j i) := by
  let u (l : I) (i : S) := ∑ k, e l k * g k i
  let v (l : I) (i : S) := d l i * u l i
  have flux (j) : diffusion A g j = ∑ l, e l j • v l := by
    funext i
    simp only [diffusion,rep,Finset.sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,u,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have grad (l) : u l = ∑ j, e l j • g j := by
    funext i
    simp only [u,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change _ = ∑ l, H (u l) (v l)
  simp only [flux,grad,map_sum,map_smul,sum_apply,
    smul_apply,smul_eq_mul]
  exact Finset.sum_comm

/-- Tightness converts the total directional square cost to the original
coordinate cost with a single factor, independent of species. -/
theorem tensor_frame_sq [Fintype S] (e : I → Fin n → ℝ) (g : Fin n → S → ℝ) {c : ℝ}
    (tight : ∀ j k, ∑ l, e l j * e l k = if j = k then c else 0) :
    ∑ l, ∑ i, (∑ j, e l j * g j i)^2 = c * ∑ j, ∑ i, (g j i)^2 := by
  let u (l : I) (i : S) := ∑ k, e l k * g k i
  have dual (j) (i) : ∑ l, e l j * u l i = c * g j i := by
    simp only [u, Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, tight, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  have pair (l) (i) : (u l i)^2 = ∑ j, (e l j * u l i) * g j i := by
    rw [sq,show u l i = ∑ k, e l k * g k i from rfl,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change ∑ l, ∑ i, (u l i)^2 = _
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j i => (g j i)^2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pair]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul,dual,sq,mul_assoc]

end SpatialRDAttractor.Entry
