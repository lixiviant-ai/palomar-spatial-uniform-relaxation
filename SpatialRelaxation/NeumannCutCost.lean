module

public import SpatialRelaxation.NeumannCut
public import SpatialRelaxation.Entropy

@[expose] public section

open Real Set Filter Topology Metric
namespace SpatialRDAttractor.Entry

variable {S : Type*} [Fintype S] {q : S → ℝ} {χ ζ : (S → ℝ) → ℝ}

theorem entropy_root_coordinate (hq : ∀ i, 0 < q i)
    {z : S → ℝ} (nz : ∀ i, 0 ≤ z i) (i : S) :
    (√(z i)-√(q i))^2 ≤ entropy q z :=
  (root_rel (nz i) (hq i)).trans (Finset.single_le_sum
    (f := fun k => rel (q k) (z k)) (fun k _ => rel_nonneg (nz k) (hq k)) (Finset.mem_univ i))

/-- Small relative entropy places the whole concentration vector
in any prescribed neighborhood, by the square-root lower bound. -/
theorem entropy_near (hq : ∀ i, 0 < q i) {A : Set (S → ℝ)} (ha : A ∈ 𝓝 q) :
    ∃ r : ℝ, 0 < r ∧ ∀ z, (∀ i, 0 ≤ z i) → entropy q z < r^2 → z ∈ A := by
  let F := fun v : S → ℝ => fun i => (v i)^2
  let p := fun i => √(q i)
  have c : Continuous F := by unfold F; fun_prop
  have e : F p = q := funext fun i => sq_sqrt (hq i).le
  have a : F ⁻¹' A ∈ 𝓝 p := (c.tendsto p) (by rwa [e] : A ∈ 𝓝 (F p))
  obtain ⟨r,rp,h⟩ := Metric.mem_nhds_iff.mp a
  refine ⟨r,rp,?_⟩
  intro z nz hz
  let y := fun i => √(z i)
  have m : y ∈ ball p r := by
    rw [mem_ball,dist_eq_norm,pi_norm_lt_iff rp]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    have b := (entropy_root_coordinate hq nz i).trans_lt hz
    exact abs_lt.mpr ⟨by unfold y p; nlinarith,by unfold y p; nlinarith⟩
  have a' : F y ∈ A := h m
  rwa [show F y = z from funext fun i => sq_sqrt (nz i)] at a'

theorem neumann_cut_cost (hq : ∀ i, 0 < q i) (hc : χ =ᶠ[𝓝 q] 1)
    (hz : ζ =ᶠ[𝓝 q] 0) (bounds : ∀ z, χ z ∈ Icc (0:ℝ) 1 ∧ ζ z ∈ Icc (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, (∀ i, 0 ≤ z i) → ζ z ^2 ≤ C*entropy q z ∧
      ∀ i, |cutCoordinate q χ i z - (z i-q i)/√(q i)| ≤ C*entropy q z ∧
        |cutCoordinate q χ i z - 2*(√(z i)-√(q i))| ≤ C*entropy q z := by
  obtain ⟨r,rp,near⟩ := entropy_near hq (A := {z | χ z = 1 ∧ ζ z = 0}) (hc.and hz)
  let D := ∑ i, (√(q i))⁻¹
  have dp : 0 ≤ D := Finset.sum_nonneg fun _ _ => by positivity
  let C := (r^2)⁻¹ + 2*D + 2/r
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro z nz
  let H := entropy q z
  have hp : 0 ≤ H := Finset.sum_nonneg fun i _ => rel_nonneg (nz i) (hq i)
  obtain ⟨a,b⟩ := bounds z
  have s : ζ z ^2 ≤ (r^2)⁻¹ * H := by
    rcases lt_or_ge H (r^2) with small|large
    · rw [(near z nz small).2]
      simp only [zero_pow (by decide : (2:ℕ) ≠ 0)]
      positivity
    have e := pow_le_pow_left₀ b.1 b.2 2
    rw [one_pow] at e
    exact e.trans ((le_inv_mul_iff₀ (by positivity : 0 < r^2)).mpr (by rwa [mul_one]))
  have ip : 0 ≤ (r^2)⁻¹ := by positivity
  have ip' : 0 ≤ 2/r := by positivity
  refine ⟨s.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) hp),?_⟩
  intro i
  let x := √(z i)-√(q i)
  let y := (z i-q i)/√(q i)
  have xb : x^2 ≤ H := entropy_root_coordinate hq nz i
  have root : 0 < √(q i) := sqrt_pos.mpr (hq i)
  have m : (√(q i))⁻¹ ≤ D := Finset.single_le_sum
    (f := fun j => (√(q j))⁻¹) (fun _ _ => by positivity) (Finset.mem_univ _)
  have e : |y - 2*x| ≤ D*H := by
    have eq : y - 2*x = (√(q i))⁻¹ * x^2 := by
      unfold y x
      field_simp
      nlinarith only [sq_sqrt (nz i),sq_sqrt (hq i).le]
    rw [eq,abs_of_nonneg (by positivity)]
    exact mul_le_mul m xb (sq_nonneg _) dp
  have d : |χ z*y - y| ≤ (D+2/r)*H := by
    rcases lt_or_ge H (r^2) with small|large
    · rw [(near z nz small).1,one_mul,sub_self,abs_zero]
      positivity
    have xh : |x| ≤ H/r := by
      rw [le_div_iff₀ rp]
      nlinarith only [large,xb,sq_abs x,sq_nonneg (|x|-r)]
    rw [← sub_one_mul,abs_mul]
    have t : |χ z-1| ≤ 1 := abs_le.mpr ⟨by linarith [a.1],by linarith [a.2]⟩
    refine (mul_le_of_le_one_left (abs_nonneg _) t).trans ?_
    have j := abs_sub_le y (2*x) 0
    rw [sub_zero,sub_zero,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at j
    rw [add_mul,div_mul_eq_mul_div,mul_div_assoc]
    exact j.trans (add_le_add e (mul_le_mul_of_nonneg_left xh (by norm_num)))
  constructor
  · exact d.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith) hp)
  refine (abs_sub_le (χ z*y) y (2*x)).trans ((add_le_add d e).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by unfold C; linarith) hp

end SpatialRDAttractor.Entry
