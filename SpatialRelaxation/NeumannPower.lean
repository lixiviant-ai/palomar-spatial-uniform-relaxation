module

public import SpatialRelaxation.NeumannScale
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]

/-- Uniform higher-moment control from a common mass and diffusion
budget. The right limit in the radius also covers zero budget. -/
theorem vector_gain (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) {d : S → ℝ} {lo : ℝ} (hl : 0 < lo)
    (hd : ∀ i, lo ≤ d i) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ),
      (∀ i, SobolevGradient (domainMeasure U) (fun x => z x i) (fun x k => p x k i)) →
      ∀ E : ℝ, 0 ≤ E → (∫ x, ∑ i, (z x i)^2 ∂domainMeasure U) ≤ E →
      (∑ i, d i * (∫ x, ∑ k, (p x k i)^2 ∂domainMeasure U)) ≤ A*E →
      Integrable (fun x => ∑ i, |z x i| ^ gainPower n) (domainMeasure U) ∧
      (∫ x, ∑ i, |z x i| ^ gainPower n ∂domainMeasure U) ≤ C * E ^ (1+1/(2*((n:ℝ)+1))) := by
  obtain ⟨C,cp,g⟩ := sobolev_gain op bd ne lip
  let K := 1 + |A|/lo
  let α := 1+1/(2*((n:ℝ)+1))
  have kp : 0 < K := by unfold K; positivity
  refine ⟨((Fintype.card S:ℝ)+1)*C*K^α,by positivity,?_⟩
  intro z p h E ep m b
  let μ := domainMeasure U
  let R := √(K*E)
  have rp : 0 ≤ R := sqrt_nonneg _
  have rs : R^2 = K*E := sq_sqrt (mul_nonneg kp.le ep)
  have mass (i) : (∫ x, (z x i)^2 ∂μ) ≤ R^2 := by
    rw [integral_finsetSum _ (fun j _ => (h j).1.integrable_sq)] at m
    have k : 1 ≤ K := le_add_of_nonneg_right (by positivity)
    rw [rs]
    exact (Finset.single_le_sum (f := fun j => ∫ x, (z x j)^2 ∂μ)
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (m.trans (le_mul_of_one_le_left ep k))
  let P (i : S) := ∫ x, ∑ k, (p x k i)^2 ∂μ
  have pp (i) : 0 ≤ P i := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have grad (i) : P i ≤ R^2 := by
    have u := (mul_le_mul_of_nonneg_right (hd i) (pp i)).trans
      (Finset.single_le_sum (f := fun j => d j * P j)
        (fun j _ => mul_nonneg (hl.le.trans (hd j)) (pp j)) (Finset.mem_univ i))
    have l : lo * P i ≤ |A| * E := u.trans (b.trans (mul_le_mul_of_nonneg_right
      (le_abs_self A) ep))
    rw [rs,show K = 1+|A|/lo from rfl,add_mul,div_mul_eq_mul_div]
    refine le_trans ?_ (le_add_of_nonneg_left (show 0 ≤ 1*E by positivity))
    rw [le_div_iff₀ hl,mul_comm]
    exact l
  have step (i) (r : ℝ) (hr : R < r) :=
    g _ _ (h i) r (rp.trans_lt hr) ((mass i).trans (pow_le_pow_left₀ rp hr.le 2))
      ((grad i).trans (pow_le_pow_left₀ rp hr.le 2))
  have j (i) := (step i (R+1) (lt_add_one _)).1
  refine ⟨integrable_finsetSum _ (fun i _ => j i),?_⟩
  rw [integral_finsetSum _ (fun i _ => j i)]
  have e : R ^ gainPower n = K^α * E^α := by
    unfold R
    rw [sqrt_eq_rpow,← Real.rpow_mul (mul_nonneg kp.le ep),Real.mul_rpow kp.le ep,
      show (1/(2:ℝ))*gainPower n = α by unfold gainPower α; field_simp]
  have hlim : Tendsto (fun r : ℝ => C * r ^ gainPower n) (𝓝[>] R) (𝓝 (C * R ^ gainPower n)) :=
    ((Real.continuous_rpow_const (show 0 ≤ gainPower n by unfold gainPower; positivity)).const_mul C).continuousWithinAt
  refine (Finset.sum_le_sum fun i _ => ge_of_tendsto hlim ?_).trans ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (step i r hr).2
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,e]
  change _ ≤ ((Fintype.card S:ℝ)+1)*C*K^α*E^α
  rw [add_mul,add_mul,add_mul]
  exact le_trans (le_of_eq (by ring)) (le_add_of_nonneg_right (by positivity))

end SpatialRDAttractor.Entry
