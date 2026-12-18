module

public import SpatialRelaxation.Network
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Convert

@[expose] public section

namespace SpatialRDAttractor.Network

noncomputable section

variable {S I : Type*} [Fintype S] [Fintype I]

/-- Pair a complex with an entropy-coordinate displacement. -/
def complexPair (q x : S → ℝ) (a : S → ℕ) : ℝ :=
  ∑ i, (a i : ℝ) / Real.sqrt (q i) * x i

variable (N : Network S I)

/-- The scaled reaction vector rₑ. -/
def scaledChange (q : S → ℝ) (e : I) (i : S) : ℝ :=
  ((N.dst e i : ℝ) - N.src e i) / Real.sqrt (q i)

/-- The component along the scaled reaction vector. -/
def jumpPair (q x : S → ℝ) (e : I) : ℝ :=
  complexPair q x (N.dst e) - complexPair q x (N.src e)

/-- Orthogonal complement of the stoichiometric space in entropy coordinates. -/
def normalMode (q x : S → ℝ) : Prop := ∀ e, N.jumpPair q x e = 0

/-- Admissible mean perturbations in entropy coordinates. -/
def meanMode (q x : S → ℝ) : Prop :=
  ∀ w, N.normalMode q w → ∑ i, w i * x i = 0

/-- The reaction linearization A acting on a displacement. -/
def reactionOp (q x : S → ℝ) (i : S) : ℝ :=
  ∑ e, N.flux q e * complexPair q x (N.src e) * N.scaledChange q e i

/-- The symmetric dissipation operator G. -/
def gramOp (q x : S → ℝ) (i : S) : ℝ :=
  ∑ e, N.flux q e * N.jumpPair q x e * N.scaledChange q e i

omit [Fintype I] in
theorem jumpPair_sum (q x : S → ℝ) (e : I) :
    N.jumpPair q x e = ∑ i, x i * N.scaledChange q e i := by
  unfold jumpPair complexPair scaledChange
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem pair_sum (q x : S → ℝ) (c : I → ℝ) :
    ∑ i, x i * (∑ e, c e * N.scaledChange q e i) =
      ∑ e, c e * N.jumpPair q x e := by
  simp only [Finset.mul_sum, N.jumpPair_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The range of A is in K, even without complex balance. -/
theorem reactionOp_image (q x : S → ℝ) : N.meanMode q (N.reactionOp q x) := by
  intro w hw
  unfold reactionOp
  rw [N.pair_sum]
  exact Finset.sum_eq_zero fun e _ => by rw [hw e, mul_zero]

/-- Identity (5.1) in bilinear form, testing against arbitrary real vectors. -/
theorem reactionOp_symmetric {q : S → ℝ} (hq : N.Balanced q) (x y : S → ℝ) :
    (∑ i, x i * N.reactionOp q y i) + (∑ i, y i * N.reactionOp q x i) =
      -(∑ i, x i * N.gramOp q y i) := by
  unfold reactionOp gramOp
  rw [N.pair_sum, N.pair_sum, N.pair_sum, eq_neg_iff_add_eq_zero,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have h := (hq.2 (fun a => complexPair q x a * complexPair q y a)).symm
  rw [← sub_eq_zero] at h
  rw [← h, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold jumpPair
  ring

/-- A annihilates the normal modes. -/
theorem reactionOp_normal {q x : S → ℝ} (hq : N.Balanced q) (hx : N.normalMode q x) :
    N.reactionOp q x = 0 := by
  classical
  funext j
  let y : S → ℝ := fun i => if i = j then 1 else 0
  have h := N.reactionOp_symmetric hq y x
  rw [N.reactionOp_image q y x hx, add_zero] at h
  have hg : N.gramOp q x = 0 := by
    funext i
    exact Finset.sum_eq_zero fun e _ => by rw [hx e, mul_zero, zero_mul]
  rw [hg] at h
  simpa [y] using h

theorem gramOp_energy (q x : S → ℝ) :
    ∑ i, x i * N.gramOp q x i = ∑ e, N.flux q e * (N.jumpPair q x e)^2 := by
  unfold gramOp
  rw [N.pair_sum]
  simp only [sq, mul_assoc]

private theorem spectral_flux_pos {q : S → ℝ} (hq : N.Balanced q) (e : I) :
    0 < N.flux q e :=
  mul_pos (N.positive e) (Finset.prod_pos fun i _ => pow_pos (hq.1 i) _)

theorem gramOp_nonneg {q : S → ℝ} (hq : N.Balanced q) (x : S → ℝ) :
    0 ≤ ∑ i, x i * N.gramOp q x i := by
  rw [N.gramOp_energy]
  exact Finset.sum_nonneg fun e _ =>
    mul_nonneg (N.spectral_flux_pos hq e).le (sq_nonneg _)

theorem gramOp_zero_energy {q x : S → ℝ} (hq : N.Balanced q)
    (h : ∑ i, x i * N.gramOp q x i = 0) : N.normalMode q x := by
  rw [N.gramOp_energy] at h
  have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ =>
    mul_nonneg (N.spectral_flux_pos hq e).le (sq_nonneg (N.jumpPair q x e)))).mp h
  intro e
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (h' e (Finset.mem_univ _))).resolve_left
    (N.spectral_flux_pos hq e).ne')

theorem gramOp_kernel {q x : S → ℝ} (hq : N.Balanced q) :
    N.gramOp q x = 0 ↔ N.normalMode q x := by
  constructor
  · intro h
    apply N.gramOp_zero_energy hq
    simp [h]
  · intro h
    funext i
    exact Finset.sum_eq_zero fun e _ => by rw [h e, mul_zero, zero_mul]

theorem gramOp_strict {q x : S → ℝ} (hq : N.Balanced q) (hk : N.meanMode q x)
    (hx : x ≠ 0) : 0 < ∑ i, x i * N.gramOp q x i := by
  apply lt_of_le_of_ne (N.gramOp_nonneg hq x)
  intro h
  have hs := hk x (N.gramOp_zero_energy hq h.symm)
  apply hx
  funext i
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (x j))).mp hs i (Finset.mem_univ i)
  exact (mul_eq_zero.mp he).elim id id


/-- Real and imaginary parts of the eigenvalue equation for A − μD.
For μ = 0 the admissible vectors must also belong to K. -/
def blockEigen (q d : S → ℝ) (μ a b : ℝ) (x y : S → ℝ) : Prop :=
  (x ≠ 0 ∨ y ≠ 0) ∧
  (∀ i, N.reactionOp q x i - μ * d i * x i = a * x i - b * y i) ∧
  (∀ i, N.reactionOp q y i - μ * d i * y i = b * x i + a * y i)

/-- The symmetric part determines the real part of a mode eigenvalue. -/
theorem blockEigen_energy {q d : S → ℝ} {μ a b : ℝ} {x y : S → ℝ}
    (hq : N.Balanced q) (h : N.blockEigen q d μ a b x y) :
    2 * (-a) * (∑ i, (x i ^ 2 + y i ^ 2)) =
      (∑ i, x i * N.gramOp q x i) + (∑ i, y i * N.gramOp q y i) +
      2 * μ * (∑ i, d i * (x i ^ 2 + y i ^ 2)) := by
  have hx := N.reactionOp_symmetric hq x x
  have hy := N.reactionOp_symmetric hq y y
  have hsum : (∑ i, x i * N.reactionOp q x i) + (∑ i, y i * N.reactionOp q y i) =
      a * (∑ i, (x i ^ 2 + y i ^ 2)) + μ * (∑ i, d i * (x i ^ 2 + y i ^ 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [sub_eq_iff_eq_add.mp (h.2.1 i), sub_eq_iff_eq_add.mp (h.2.2 i)]
    ring
  linarith only [hx, hy, hsum]

private theorem spectral_norm_pos {x y : S → ℝ} (h : x ≠ 0 ∨ y ≠ 0) :
    0 < ∑ i, (x i ^ 2 + y i ^ 2) := by
  have aux : ∀ z : S → ℝ, z ≠ 0 → 0 < ∑ i, z i ^ 2 := by
    intro z hz
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  rw [Finset.sum_add_distrib]
  rcases h with hx | hy
  · exact add_pos_of_pos_of_nonneg (aux x hx) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _) (aux y hy)

/-- Every eigenvalue of the constant block restricted to K is strictly stable. -/
theorem blockEigen_mean {q d : S → ℝ} {a b : ℝ} {x y : S → ℝ}
    (hq : N.Balanced q) (h : N.blockEigen q d 0 a b x y)
    (hx : N.meanMode q x) (hy : N.meanMode q y) : a < 0 := by
  have he := N.blockEigen_energy hq h
  rw [mul_zero, zero_mul, add_zero] at he
  have hp : 0 < (∑ i, x i * N.gramOp q x i) + (∑ i, y i * N.gramOp q y i) := by
    rcases h.1 with hn | hn
    · exact add_pos_of_pos_of_nonneg (N.gramOp_strict hq hx hn) (N.gramOp_nonneg hq y)
    · exact add_pos_of_nonneg_of_pos (N.gramOp_nonneg hq x) (N.gramOp_strict hq hy hn)
  rw [← he] at hp
  have hh := pos_of_mul_pos_left hp (spectral_norm_pos h.1).le
  linarith

/-- Diffusion gives a spectral lower bound on the decay exponent of every higher block. -/
theorem blockEigen_diffusion {q d : S → ℝ} {μ a b δ : ℝ} {x y : S → ℝ}
    (hq : N.Balanced q) (h : N.blockEigen q d μ a b x y)
    (hμ : 0 ≤ μ) (hd : ∀ i, δ ≤ d i) : μ * δ ≤ -a := by
  have he := N.blockEigen_energy hq h
  have hl : δ * (∑ i, (x i ^ 2 + y i ^ 2)) ≤ ∑ i, d i * (x i ^ 2 + y i ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hd i) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  apply le_of_mul_le_mul_right _ (spectral_norm_pos h.1)
  linarith only [he, mul_le_mul_of_nonneg_left hl hμ,
    N.gramOp_nonneg hq x, N.gramOp_nonneg hq y]


private theorem scaled_power_deriv (q x : ℝ) (hq : 0 < q) (n : ℕ) :
    HasDerivAt (fun t : ℝ => (q + t * (Real.sqrt q * x)) ^ n)
      (q ^ n * ((n : ℝ) / Real.sqrt q * x)) 0 := by
  have hd : HasDerivAt (fun t : ℝ => q + t * (Real.sqrt q * x)) (Real.sqrt q * x) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (Real.sqrt q * x)).const_add q)
  have hs := Real.sqrt_pos.mpr hq
  convert! hd.fun_pow n using 1
  simp only [zero_mul, add_zero]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ]
    have hs' : q / Real.sqrt q = Real.sqrt q := by
      apply (div_eq_iff hs.ne').mpr
      rw [← sq, Real.sq_sqrt hq.le]
    calc
      _ = q ^ n * (n.succ : ℝ) * (q / Real.sqrt q) * x := by ring
      _ = _ := by rw [hs']; ring

omit [Fintype S] in
private theorem scaled_monomial_deriv (q x : S → ℝ) (hq : ∀ i, 0 < q i) (a : S → ℕ)
    (s : Finset S) :
    HasDerivAt (fun t : ℝ => ∏ i ∈ s, (q i + t * (Real.sqrt (q i) * x i)) ^ a i)
      ((∏ i ∈ s, q i ^ a i) * (∑ i ∈ s, (a i : ℝ) / Real.sqrt (q i) * x i)) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    convert! (scaled_power_deriv (q i) (x i) (hq i) (a i)).fun_mul ih using 1
    simp only [zero_mul, add_zero]
    ring

/-- Directional derivative of the actual mass-action field in entropy coordinates. -/
theorem reactionOp_deriv {q : S → ℝ} (hq : N.Balanced q) (x : S → ℝ) (i : S) :
    HasDerivAt (fun t : ℝ =>
      N.field (fun j => q j + t * (Real.sqrt (q j) * x j)) i / Real.sqrt (q i))
      (N.reactionOp q x i) 0 := by
  simp only [field, flux, monomial, div_eq_mul_inv, Finset.sum_mul, reactionOp]
  apply HasDerivAt.fun_sum
  intro e _
  have hd := (scaled_monomial_deriv q x hq.1 (N.src e) Finset.univ).const_mul (N.k e)
  convert! ((hd.mul_const ((N.dst e i : ℝ) - N.src e i)).mul_const (Real.sqrt (q i))⁻¹) using 1
  unfold complexPair scaledChange
  ring


/-- Compatibility for the entropy coordinates is exactly compatibility of
the corresponding physical perturbation with the original equilibrium. -/
theorem meanMode_iff_sameClass {q : S → ℝ} (hq : N.Balanced q) (x : S → ℝ) :
    N.meanMode q x ↔ N.SameClass (fun i => q i + Real.sqrt (q i) * x i) q := by
  constructor
  · intro h w hw
    have hn : N.normalMode q (fun i => w i * Real.sqrt (q i)) := by
      intro e
      rw [N.jumpPair_sum, ← hw e]
      apply Finset.sum_congr rfl
      intro i _
      have hs := (Real.sqrt_pos.mpr (hq.1 i)).ne'
      unfold scaledChange
      field_simp
    simpa only [add_sub_cancel_left, mul_assoc] using h _ hn
  · intro h w hw
    have hi : N.Invariant (fun i => w i / Real.sqrt (q i)) := by
      intro e
      rw [← hw e, N.jumpPair_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold scaledChange
      ring
    rw [← h _ hi]
    apply Finset.sum_congr rfl
    intro i _
    have hs := (Real.sqrt_pos.mpr (hq.1 i)).ne'
    rw [add_sub_cancel_left]
    field_simp

end
end SpatialRDAttractor.Network

