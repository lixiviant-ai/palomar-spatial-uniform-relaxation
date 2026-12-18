module

public import SpatialRelaxation.EulerGridSlope
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
open Set Filter Topology
namespace SpatialRDAttractor.Entry

private noncomputable def edge (t : ℝ) := t * max t 0

private theorem edge_deriv (t : ℝ) : HasDerivAt edge (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with h|rfl|h
  · rw [max_eq_right h.le,mul_zero]
    refine (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    simp [edge,max_eq_right (le_of_lt hx)]
  · rw [max_self,mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    have c : Continuous (fun x : ℝ => max x 0) := continuous_id'.max continuous_const
    have l := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [max_self] at l
    refine l.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have nz : x ≠ 0 := hx
    simp [edge,smul_eq_mul,nz]
  rw [max_eq_left h.le,two_mul]
  have sq : HasDerivAt (fun x : ℝ => x*x) (t+t) t := by
    simpa using! (hasDerivAt_id' t).mul (hasDerivAt_id' t)
  refine sq.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds h] with x hx
  simp [edge,max_eq_left (le_of_lt hx)]

private noncomputable def clip (h x : ℝ) := max x 0 - max (x-h) 0

private theorem clip_eq {h : ℝ} (hp : 0 < h) (x : ℝ) : clip h x = min (max x 0) h := by
  unfold clip
  by_cases a : x ≤ h
  · rw [max_eq_right (sub_nonpos.mpr a),sub_zero,min_eq_left (max_le a hp.le)]
  rw [max_eq_left (hp.le.trans (le_of_not_ge a)),max_eq_left (sub_nonneg.mpr (le_of_not_ge a)),
    min_eq_right (le_of_not_ge a),sub_sub_cancel]

private noncomputable def rounded (a b h t : ℝ) :=
  ((edge (t-a) - edge (t-a-h)) - (edge (t-(b-h)) - edge (t-(b-h)-h))) /
    (2*h*(b-a-h))

private theorem rounded_deriv (a b h t : ℝ) : HasDerivAt (rounded a b h)
    (2*(clip h (t-a)-clip h (t-(b-h))) / (2*h*(b-a-h))) t := by
  have d (c : ℝ) : HasDerivAt (fun s => edge (s-c) - edge (s-c-h)) (2*clip h (t-c)) t := by
    have dt := (hasDerivAt_id' t).sub_const c
    simpa [clip,mul_sub,Function.comp_def] using!
      (((edge_deriv (t-c)).comp t dt).sub ((edge_deriv (t-c-h)).comp t (dt.sub_const h)))
  rw [mul_sub]
  exact ((d a).sub (d (b-h))).div_const _

private theorem rounded_smooth (a b h : ℝ) : ContDiff ℝ 1 (rounded a b h) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (rounded_deriv a b h t).differentiableAt,?_⟩
  rw [show deriv (rounded a b h) = _ from funext fun t => (rounded_deriv a b h t).deriv]
  unfold clip
  fun_prop

private theorem rounded_left {a b h t : ℝ} (hp : 0 < h) (hd : 2*h ≤ b-a) (ht : t ≤ a) :
    rounded a b h t = 0 ∧ deriv (rounded a b h) t = 0 := by
  rw [(rounded_deriv a b h t).deriv]
  simp [rounded,edge,clip,max_eq_right (show t-a ≤ 0 by linarith),
    max_eq_right (show t-a-h ≤ 0 by linarith),max_eq_right (show t-(b-h) ≤ 0 by linarith),
    max_eq_right (show t-(b-h)-h ≤ 0 by linarith)]

private theorem rounded_right {a b h t : ℝ} (hp : 0 < h) (hd : 2*h ≤ b-a) (ht : b ≤ t) :
    rounded a b h t = 1 ∧ deriv (rounded a b h) t = 0 := by
  rw [(rounded_deriv a b h t).deriv]
  have pd : 0 < b-a-h := by linarith
  simp only [rounded,edge,clip,max_eq_left (show 0 ≤ t-a by linarith),
    max_eq_left (show 0 ≤ t-a-h by linarith),max_eq_left (show 0 ≤ t-(b-h) by linarith),
    max_eq_left (show 0 ≤ t-(b-h)-h by linarith)]
  constructor
  · apply (div_eq_iff (by positivity : 2*h*(b-a-h) ≠ 0)).mpr
    ring
  ring

private theorem rounded_middle {a b h t : ℝ} (hp : 0 < h) (l : h ≤ t-a) (r : h ≤ b-t) :
    rounded a b h t = (t-a-h/2)/(b-a-h) ∧ deriv (rounded a b h) t = 1/(b-a-h) := by
  rw [(rounded_deriv a b h t).deriv]
  have pd : 0 < b-a-h := by linarith
  simp only [rounded,edge,clip,max_eq_left (show 0 ≤ t-a by linarith),
    max_eq_left (show 0 ≤ t-a-h by linarith),max_eq_right (show t-(b-h) ≤ 0 by linarith),
    max_eq_right (show t-(b-h)-h ≤ 0 by linarith)]
  constructor <;> field_simp <;> ring

private theorem rounded_bounds {a b h : ℝ} (hp : 0 < h) (hd : 2*h ≤ b-a) (t : ℝ) :
    deriv (rounded a b h) t ∈ Icc 0 (2/(b-a)) := by
  have pd : 0 < b-a-h := by linarith
  have pp : 0 < b-a := by linarith
  rw [(rounded_deriv a b h t).deriv]
  have mono : Monotone (clip h) := by
    intro x y xy
    rw [clip_eq hp,clip_eq hp]
    exact min_le_min (max_le_max xy le_rfl) le_rfl
  have lo : 0 ≤ clip h (t-(b-h)) := by
    rw [clip_eq hp]
    exact le_min (le_max_right _ _) hp.le
  have hi : clip h (t-a) ≤ h := by
    rw [clip_eq hp]
    exact min_le_right _ _
  refine ⟨div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (mono (by linarith))))
    (by positivity),?_⟩
  refine (div_le_div_of_nonneg_right
    (show 2*(clip h (t-a)-clip h (t-(b-h))) ≤ 2*h by linarith)
    (by positivity : 0 ≤ 2*h*(b-a-h))).trans ?_
  rw [show 2*h / (2*h*(b-a-h)) = 1/(b-a-h) by field_simp]
  exact (div_le_div_iff₀ pd pp).mpr (by linarith)

/-- A linear ramp with quadratic corners of width tending to zero. -/
theorem euler_ramp {a b : ℝ} (ab : a < b) :
    ∃ r : ℕ → ℝ → ℝ, (∀ j, ContDiff ℝ 1 (r j)) ∧
      (∀ j t, t ≤ a → r j t = 0) ∧ (∀ j t, b ≤ t → r j t = 1) ∧
      (∀ j t, r j t ∈ Icc (0:ℝ) 1) ∧
      (∀ t, Tendsto (fun j => r j t) atTop (𝓝 (max 0 (min 1 ((t-a)/(b-a)))))) ∧
      (∀ j t, |deriv (r j) t| ≤ 2/(b-a)) ∧
      (∀ t ∈ Ioo a b, Tendsto (fun j => deriv (r j) t) atTop (𝓝 (1/(b-a)))) ∧
      ∀ j t, t ∉ Ioo a b → deriv (r j) t = 0 := by
  let h := fun j : ℕ => ((b-a)/2)*(1/((j:ℝ)+1))
  have pp := sub_pos.mpr ab
  have hp (j) : 0 < h j := by unfold h; positivity
  have hd (j) : 2*h j ≤ b-a := by
    have le : 1/((j:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity : 0 < (j:ℝ)+1)).mpr
      (by simp)
    unfold h
    nlinarith [mul_le_mul_of_nonneg_left le pp.le]
  have hl : Tendsto h atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((b-a)/2)
  let r := fun j => rounded a b (h j)
  have left (j t) (ht : t ≤ a) := rounded_left (hp j) (hd j) ht
  have right (j t) (ht : b ≤ t) := rounded_right (hp j) (hd j) ht
  have middle (t) (ht : t ∈ Ioo a b) :
      ∀ᶠ j in atTop, r j t = (t-a-h j/2)/(b-a-h j) ∧ deriv (r j) t = 1/(b-a-h j) := by
    filter_upwards [hl.eventually (Iic_mem_nhds (sub_pos.mpr ht.1)),
      hl.eventually (Iic_mem_nhds (sub_pos.mpr ht.2))] with j l u
    exact rounded_middle (hp j) l u
  have den : Tendsto (fun j => b-a-h j) atTop (𝓝 (b-a)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := b-a)).sub hl
  refine ⟨r,fun j => rounded_smooth _ _ _,fun j t ht => (left j t ht).1,
    fun j t ht => (right j t ht).1,?_,?_,?_,?_,?_⟩
  · intro j t
    have mono : Monotone (r j) := monotone_of_deriv_nonneg
      ((rounded_smooth a b (h j)).differentiable one_ne_zero)
      (fun s => (rounded_bounds (hp j) (hd j) s).1)
    by_cases l : t ≤ a
    · rw [show r j t = 0 from (left j t l).1]
      exact ⟨le_rfl,zero_le_one⟩
    by_cases u : b ≤ t
    · rw [show r j t = 1 from (right j t u).1]
      exact ⟨zero_le_one,le_rfl⟩
    exact ⟨(left j a le_rfl).1.ge.trans (mono (le_of_not_ge l)),
      (mono (le_of_not_ge u)).trans (right j b le_rfl).1.le⟩
  · intro t
    by_cases l : t ≤ a
    · rw [max_eq_left ((min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr l) pp.le))]
      exact tendsto_const_nhds.congr fun j => (left j t l).1.symm
    by_cases u : b ≤ t
    · rw [min_eq_left ((le_div_iff₀ pp).mpr (by linarith)),max_eq_right zero_le_one]
      exact tendsto_const_nhds.congr fun j => (right j t u).1.symm
    rw [min_eq_right ((div_le_iff₀ pp).mpr (by linarith)),
      max_eq_right (div_nonneg (by linarith) pp.le)]
    have num : Tendsto (fun j => t-a-h j/2) atTop (𝓝 (t-a)) := by
      simpa only [zero_div,sub_zero] using
        (tendsto_const_nhds (x := t-a)).sub (hl.div_const 2)
    exact (num.div den pp.ne').congr' ((middle t ⟨lt_of_not_ge l,lt_of_not_ge u⟩).mono
      fun _ e => e.1.symm)
  · intro j t
    have hb := rounded_bounds (hp j) (hd j) t
    exact (abs_of_nonneg hb.1).le.trans hb.2
  · intro t ht
    exact (tendsto_const_nhds.div den pp.ne').congr' ((middle t ht).mono fun _ e => e.2.symm)
  intro j t ht
  by_cases l : t ≤ a
  · exact (left j t l).2
  exact (right j t (le_of_not_gt fun u => ht ⟨lt_of_not_ge l,u⟩)).2

end SpatialRDAttractor.Entry
