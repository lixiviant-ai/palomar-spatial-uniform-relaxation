module

public import SpatialRelaxation.NeumannQuadratic
public import SpatialRelaxation.NeumannMass
public import SpatialRelaxation.NeumannFirst

@[expose] public section
open MeasureTheory Real
open scoped ENNReal
namespace SpatialRDAttractor.Entry

theorem rootOrder_bounds (n : ℕ) : 1 < rootOrder n ∧ rootOrder n ≤ 3/2 := by
  unfold rootOrder
  have h : 1 / (2*((n:ℝ)+1)) ≤ 1 / (2:ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact ⟨lt_add_of_pos_right _ (by positivity),by linarith⟩

theorem rootOrder_square {n : ℕ} {H : ℝ} (hp : 0 ≤ H) (hu : H ≤ 1) :
    H^2 ≤ H^rootOrder n := by
  rcases hp.eq_or_lt with h|hp
  · rw [← h,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact Real.rpow_nonneg le_rfl _
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge hp hu (by linarith [(rootOrder_bounds n).2])

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q d : S → ℝ} {lo l M : ℝ}

/-- A bound for the quadratic forms suffices. In particular one can use
the sharp minimum at fixed diffusivities or a common ellipticity floor. -/
theorem NeumannBasis.static_lower (b : NeumannBasis U)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hd : ∀ i, lo ≤ d i) (lp : 0 < l)
    (high : ∀ j, j ≠ b.zero → M ≤ b.μ j)
    (mean : ∀ x, N.meanMode q x → l * (∑ i, x i^2) ≤ ∑ i, x i * N.gramOp q x i)
    (ray : ∀ x, l * (∑ i, x i^2) ≤ (∑ i, x i * N.gramOp q x i) + 2*M*(∑ i, d i*x i^2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ),
      (∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i) →
      (∀ i, SobolevGradient (domainMeasure U) (fun x => √(u x i)) (fun x k => p x k i)) →
      Integrable (fun x => entropy q (u x)) (domainMeasure U) →
      N.SameClass (fun i => ∫ x, u x i ∂domainMeasure U) q →
      let H := ∫ x, entropy q (u x) ∂domainMeasure U
      H ≤ 1 → ENNReal.ofReal (l*H-C*H^rootOrder n) ≤ sliceLoss U N q d u p := by
  let _ := domainProbability op bd ne
  obtain ⟨A,ap,est⟩ := quadratic_estimates op bd ne lip hq hl l
  let K := ∑ i, (1/(2*√(q i)))^2
  have kp : 0 ≤ K := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨(l+1)*A+2*l*K,by positivity,?_⟩
  intro u p nn grad ie cls H hu
  let z := fun x i => √(u x i) - √(q i)
  let Z := ∫ x, ∑ i, (z x i)^2 ∂domainMeasure U
  obtain ⟨gz,mz,mass⟩ := root_mass hq.1 nn grad ie
  have zp : 0 ≤ Z := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 ≤ H := zp.trans mass
  by_cases low : gradEnergy U d p ≤ l*H
  · obtain ⟨eh,loss⟩ := est d hd u p nn grad ie low
    have comp := Network.root_mean_compatible hq u z nn (ae_of_all _ fun _ _ => rfl) mz cls
    have quad := b.static_spatial_corrected high (fun i => hl.trans_le (hd i)) ray lp.le
      mean z p gz comp
    have corr : Z^2 ≤ H^rootOrder n :=
      (pow_le_pow_left₀ zp mass 2).trans (rootOrder_square hp hu)
    have rem := mul_le_mul_of_nonneg_left corr (show 0 ≤ 2*l*K by positivity)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) loss
    unfold gradEnergy
    unfold K at rem ⊢
    unfold Z at rem
    unfold H at rem ⊢
    unfold z at quad rem
    linarith only [quad,rem,mul_le_mul_of_nonneg_left eh lp.le]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (diagonal_loss_diffusion N q u p d (ν := domainMeasure U) (fun i => (grad i).2.1))
  change _ ≤ 4*gradEnergy U d p
  exact (sub_le_self _ (by positivity)).trans (by linarith [mul_nonneg lp.le hp])

/-- Static entropy lower estimate, including construction of the first
positive Neumann frequency and of a minimizing unit Rayleigh direction. -/
theorem static_entropy_lower [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hd : ∀ i, lo ≤ d i) :
    ∃ (b : NeumannBasis U) (j : b.ι) (l C : ℝ),
      0 < b.μ j ∧ (∀ k, k ≠ b.zero → b.μ j ≤ b.μ k) ∧ 0 < l ∧ 0 < C ∧
      (∀ x, N.meanMode q x → l * (∑ i, x i^2) ≤ ∑ i, x i * N.gramOp q x i) ∧
      (∀ x, l * (∑ i, x i^2) ≤ (∑ i, x i * N.gramOp q x i) + 2*b.μ j*(∑ i, d i*x i^2)) ∧
      (∃ x, (∑ i, x i^2) = 1 ∧
        ((N.meanMode q x ∧ (∑ i, x i * N.gramOp q x i) = l) ∨
        (∑ i, x i * N.gramOp q x i) + 2*b.μ j*(∑ i, d i*x i^2) = l)) ∧
      ∀ (u : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ),
      (∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i) →
      (∀ i, SobolevGradient (domainMeasure U) (fun x => √(u x i)) (fun x k => p x k i)) →
      Integrable (fun x => entropy q (u x)) (domainMeasure U) →
      N.SameClass (fun i => ∫ x, u x i ∂domainMeasure U) q →
      let H := ∫ x, entropy q (u x) ∂domainMeasure U
      H ≤ 1 → ENNReal.ofReal (l*H-C*H^rootOrder n) ≤ sliceLoss U N q d u p := by
  obtain ⟨b⟩ := neumann_basis op bd conn lip
  obtain ⟨j,jp,high⟩ := b.first_positive hn op bd conn.nonempty
  obtain ⟨l,lp,mean,ray,attain⟩ := N.static_rayleigh hq jp (fun i => hl.trans_le (hd i))
  obtain ⟨C,cp,est⟩ := b.static_lower op bd conn.nonempty lip hq hl hd lp high mean ray
  exact ⟨b,j,l,C,jp,high,lp,cp,mean,ray,attain,est⟩

end SpatialRDAttractor.Entry

