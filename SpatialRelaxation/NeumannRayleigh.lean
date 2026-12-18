module

public import SpatialRelaxation.Spectral
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Tactic.FunProp

/-! Rayleigh quotients in entropy coordinates. The mean block is omitted
when the admissible mean space has no unit vectors. -/

@[expose] public section

open Set Real

namespace SpatialRDAttractor.Network

variable {S I : Type*} [Fintype S] [Fintype I]

private theorem quadratic_min (A : Set (S → ℝ)) (closed : IsClosed A)
    (cone : ∀ x ∈ A, ∀ c : ℝ, c • x ∈ A) (ex : ∃ x ∈ A, x ≠ 0)
    (F : (S → ℝ) → ℝ) (cont : Continuous F)
    (scale : ∀ x, ∀ c : ℝ, F (c • x) = c^2 * F x)
    (pos : ∀ x ∈ A, x ≠ 0 → 0 < F x) :
    ∃ l : ℝ, 0 < l ∧ (∀ x ∈ A, l * (∑ i, x i ^ 2) ≤ F x) ∧
      ∃ x ∈ A, (∑ i, x i ^ 2) = 1 ∧ F x = l := by
  let D := A ∩ {x | ∑ i, x i ^ 2 = (1:ℝ)}
  have compact : IsCompact D := by
    refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : S → ℝ) 1)
      (closed.inter (isClosed_eq (by fun_prop) continuous_const)) ?_
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    apply le_of_sq_le_sq _ zero_le_one
    rw [Real.norm_eq_abs,sq_abs,one_pow]
    exact (Finset.single_le_sum (f := fun i => x i^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans_eq hx.2
  have unit (x) (hx : x ∈ A) (ne : x ≠ 0) :
      ∃ c : ℝ, c • x ∈ D ∧ c^2 * (∑ i, x i^2) = 1 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have b : 0 < ∑ i, x i^2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
    let c := (√(∑ i, x i^2))⁻¹
    have e : c^2 * (∑ i, x i^2) = 1 := by
      unfold c
      rw [inv_pow,Real.sq_sqrt b.le,inv_mul_cancel₀ b.ne']
    refine ⟨c,⟨cone x hx c,?_⟩,e⟩
    simp only [mem_ofPred_eq,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,e]
  obtain ⟨x,hx,ne⟩ := ex
  obtain ⟨c,mem,_⟩ := unit x hx ne
  obtain ⟨y,hy,b⟩ := compact.exists_isMinOn ⟨_,mem⟩ cont.continuousOn
  have ny : y ≠ 0 := by
    intro z
    have eq : ∑ i, y i^2 = 1 := hy.2
    simp [z] at eq
  refine ⟨F y,pos _ hy.1 ny,?_,y,hy.1,hy.2,rfl⟩
  intro v hv
  by_cases nv : v = 0
  · have f0 := scale 0 0
    simp only [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at f0
    simp [nv,f0]
  obtain ⟨d,hd,e⟩ := unit v hv nv
  have p : F y ≤ F (d • v) := b hd
  rw [scale] at p
  refine (mul_le_mul_of_nonneg_right p (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans_eq ?_
  rw [mul_comm (d^2),mul_assoc,e,mul_one]

variable (N : Network S I) {q d : S → ℝ} {μ : ℝ}

omit [Fintype I] in
theorem meanMode_closed (q : S → ℝ) : IsClosed {x | N.meanMode q x} := by
  unfold meanMode
  rw [ofPred_forall]
  refine isClosed_iInter fun w => ?_
  rw [ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const

omit [Fintype I] in
theorem meanMode_smul {x : S → ℝ} (h : N.meanMode q x) (c : ℝ) :
    N.meanMode q (c • x) := by
  intro w hw
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (w _) c,← Finset.mul_sum,h _ hw,mul_zero]

theorem gram_continuous (q : S → ℝ) :
    Continuous (fun x => ∑ i, x i * N.gramOp q x i) := by
  unfold gramOp jumpPair complexPair
  fun_prop

theorem gram_scale (q x : S → ℝ) (c : ℝ) :
    (∑ i, (c • x) i * N.gramOp q (c • x) i) = c^2 * ∑ i, x i * N.gramOp q x i := by
  rw [gramOp_energy,gramOp_energy,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have p : N.jumpPair q (c • x) e = c * N.jumpPair q x e := by
    simp only [jumpPair_sum,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum]
  rw [p,mul_pow]
  ring

theorem mean_rayleigh (hq : N.Balanced q) (nontriv : ∃ x, N.meanMode q x ∧ x ≠ 0) :
    ∃ l : ℝ, 0 < l ∧ (∀ x, N.meanMode q x → l * (∑ i, x i^2) ≤ ∑ i, x i * N.gramOp q x i) ∧
      ∃ x, N.meanMode q x ∧ (∑ i, x i^2) = 1 ∧ (∑ i, x i * N.gramOp q x i) = l :=
  quadratic_min _ (N.meanMode_closed q) (fun _ hx => N.meanMode_smul hx) nontriv _
    (N.gram_continuous q) (N.gram_scale q) (fun _ hx => N.gramOp_strict hq hx)

theorem diffusion_rayleigh [Nonempty S] (hq : N.Balanced q) (hp : 0 < μ) (hd : ∀ i, 0 < d i) :
    ∃ l : ℝ, 0 < l ∧ (∀ x, l * (∑ i, x i^2) ≤
      (∑ i, x i * N.gramOp q x i) + 2*μ*(∑ i, d i*x i^2)) ∧
      ∃ x, (∑ i, x i^2) = 1 ∧ (∑ i, x i * N.gramOp q x i) + 2*μ*(∑ i, d i*x i^2) = l := by
  let F := fun x => (∑ i, x i * N.gramOp q x i) + 2*μ*(∑ i, d i*x i^2)
  have c : Continuous F := (N.gram_continuous q).add (by fun_prop)
  have s (x) (r : ℝ) : F (r • x) = r^2 * F x := by
    unfold F
    rw [gram_scale,mul_add]
    congr 1
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have p (x : S → ℝ) (_ : x ∈ (univ : Set (S → ℝ))) (ne : x ≠ 0) : 0 < F x := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact add_pos_of_nonneg_of_pos (N.gramOp_nonneg hq x) (mul_pos (by positivity)
      (Finset.sum_pos' (fun j _ => mul_nonneg (hd j).le (sq_nonneg _))
        ⟨i,Finset.mem_univ _,mul_pos (hd i) (sq_pos_of_ne_zero hi)⟩))
  obtain ⟨l,lp,b,x,_,u,e⟩ := quadratic_min _ isClosed_univ (fun _ _ _ => mem_univ _)
    ⟨1,mem_univ _,one_ne_zero⟩ F c s p
  exact ⟨l,lp,fun x => b x (mem_univ _),x,u,e⟩

/-- The static exponent is attained either by a compatible constant mode
or by an unrestricted first spatial mode. The latter alone is used for K = 0. -/
theorem static_rayleigh [Nonempty S] (hq : N.Balanced q) (hp : 0 < μ) (hd : ∀ i, 0 < d i) :
    ∃ l : ℝ, 0 < l ∧
      (∀ x, N.meanMode q x → l * (∑ i, x i^2) ≤ ∑ i, x i * N.gramOp q x i) ∧
      (∀ x, l * (∑ i, x i^2) ≤ (∑ i, x i * N.gramOp q x i) + 2*μ*(∑ i, d i*x i^2)) ∧
      ∃ x, (∑ i, x i^2) = 1 ∧
        ((N.meanMode q x ∧ (∑ i, x i * N.gramOp q x i) = l) ∨
          (∑ i, x i * N.gramOp q x i) + 2*μ*(∑ i, d i*x i^2) = l) := by
  obtain ⟨b,bp,db,y,uy,ey⟩ := N.diffusion_rayleigh hq hp hd
  by_cases ne : ∃ x, N.meanMode q x ∧ x ≠ 0
  · obtain ⟨a,ap,ma,x,mx,ux,ex⟩ := N.mean_rayleigh hq ne
    rcases le_total a b with ab|ba
    · exact ⟨a,ap,ma,fun z => (mul_le_mul_of_nonneg_right ab
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (db z),x,ux,.inl ⟨mx,ex⟩⟩
    exact ⟨b,bp,fun z mz => (mul_le_mul_of_nonneg_right ba
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (ma z mz),db,y,uy,.inr ey⟩
  refine ⟨b,bp,?_,db,y,uy,.inr ey⟩
  intro v mv
  have vz : v = 0 := Classical.byContradiction fun nv => ne ⟨v,mv,nv⟩
  simp [vz]

end SpatialRDAttractor.Network

