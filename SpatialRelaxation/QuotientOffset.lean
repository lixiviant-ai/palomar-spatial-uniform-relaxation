module

public import SpatialRelaxation.ProfileIntegral

@[expose] public section
open Real Filter Topology
namespace SpatialRDAttractor.Entry

/-- The quadratic correction cancels the mean of the squared perturbation
without changing its linear term. -/
theorem scalar_offset {q : ℝ} (hq : 0 < q) (x m : ℝ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ δ →
      ∃ r : ℝ, |r| ≤ C*a^2 ∧ (√q+r)^2+2*(√q+r)*a*x*m+(a*x)^2 = q+2*√q*a*x*m := by
  let b := fun a : ℝ => √q+a*x*m
  let D := fun a : ℝ => (b a)^2-(a*x)^2
  have p := sqrt_pos.mpr hq
  have cb : Continuous b := by unfold b; fun_prop
  have cd : Continuous D := by unfold D; fun_prop
  have lb : √q/2 < b 0 := by simpa [b] using half_lt_self p
  have ld : 0 < D 0 := by simpa [D,b] using sq_pos_of_pos p
  have good : ∀ᶠ a in 𝓝 (0 : ℝ), √q/2 < b a ∧ 0 < D a :=
    (cb.continuousAt.eventually (Ioi_mem_nhds lb)).and
      (cd.continuousAt.eventually (Ioi_mem_nhds ld))
  obtain ⟨d,dp,hd⟩ := Metric.eventually_nhds_iff.mp good
  refine ⟨(x^2+1)/(√q/2),d/2,by positivity,half_pos dp,?_⟩
  intro a ap ad
  have ha : dist a 0 < d := by
    rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos ap]
    exact ad.trans_lt (half_lt_self dp)
  obtain ⟨bl,dl⟩ := hd ha
  let r := √(D a)-b a
  have rel : (√(D a)+b a)*r = -(a*x)^2 := by
    unfold r
    rw [← sq_sub_sq,sq_sqrt dl.le]
    unfold D
    ring
  refine ⟨r,?_,?_⟩
  · have den : √q/2 ≤ √(D a)+b a := bl.le.trans (le_add_of_nonneg_left (sqrt_nonneg _))
    have dn := (half_pos p).trans_le den
    have ab := congrArg abs rel
    have ay : |(a*x)^2| = (a*x)^2 := abs_of_nonneg (sq_nonneg _)
    rw [abs_mul,abs_of_pos dn,abs_neg,ay] at ab
    rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos p),mul_comm]
    refine (mul_le_mul_of_nonneg_right den (abs_nonneg _)).trans ?_
    rw [ab]
    nlinarith only [sq_nonneg a]
  have eq := sq_sqrt dl.le
  change (√(D a))^2 = (√q+a*x*m)^2-(a*x)^2 at eq
  change (√q+(√(D a)-(√q+a*x*m)))^2+2*(√q+(√(D a)-(√q+a*x*m)))*a*x*m+(a*x)^2 = _
  linarith only [eq,sq_sqrt hq.le]

theorem quotient_offset {S : Type*} [Fintype S] {q : S → ℝ} (hq : ∀ i, 0 < q i)
    (x : S → ℝ) (m : ℝ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ δ →
      ∃ r : S → ℝ, ‖r‖ ≤ C*a^2 ∧ ∀ i,
        (√(q i)+r i)^2+2*(√(q i)+r i)*a*x i*m+(a*x i)^2 = q i+2*√(q i)*a*x i*m := by
  classical
  choose C δ cp dp work using fun i => scalar_offset (hq i) (x i) m
  let R := insert (1 : ℝ) (Finset.univ.image δ)
  have ne : R.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  have pos : 0 < R.min' ne := by
    rcases Finset.mem_insert.mp (R.min'_mem ne) with eq | h
    · rw [eq]; exact one_pos
    obtain ⟨i,_,eq⟩ := Finset.mem_image.mp h
    exact eq ▸ dp i
  have cn : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (cp i).le
  refine ⟨(∑ i, C i)+1,R.min' ne,by positivity,pos,?_⟩
  intro a ap ad
  choose r bound eq using fun i => work i a ap
    (ad.trans (R.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (Finset.mem_univ i)))))
  refine ⟨r,(pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_,eq⟩
  intro i
  rw [Real.norm_eq_abs]
  exact (bound i).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (f := C) (fun j _ => (cp j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)) (sq_nonneg _))

end SpatialRDAttractor.Entry

