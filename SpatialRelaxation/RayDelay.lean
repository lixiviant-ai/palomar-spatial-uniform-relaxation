module

public import SpatialRelaxation.Ray
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

open Real Set Filter Topology

namespace SpatialRDAttractor.Ray

noncomputable def halfTime (x : ℝ) : ℝ :=
  x⁻¹ - 2 + artanh (1/2) - artanh x

private noncomputable def primitive (x : ℝ) : ℝ :=
  -x⁻¹ + (1/2) * (log (1+x) - log (1-x))

private theorem primitive_eq {x : ℝ} (hp : 0 < x) (hu : x ≤ 1/2) :
    primitive x = -x⁻¹ + artanh x := by
  rw [primitive,artanh_eq_half_log (show x ∈ Icc (-1) 1 from ⟨by linarith,by linarith⟩),
    log_div (by positivity) (by linarith)]

private theorem primitive_deriv {x : ℝ → ℝ} {t : ℝ} (hp : 0 < x t) (hu : x t ≤ 1/2)
    (h : HasDerivAt x (x t ^ 2 * (1-x t ^ 2)) t) :
    HasDerivAt (fun s => primitive (x s)) 1 t := by
  have p : 1 + x t ≠ 0 := by positivity
  have m : 1 - x t ≠ 0 := by linarith
  have d := (h.inv hp.ne').neg.add
    ((((h.const_add 1).log p).sub ((h.const_sub 1).log m)).const_mul (1/2))
  convert! d using 1
  field_simp
  ring

private theorem artanh_bounds {x : ℝ} (hp : 0 < x) (hu : x ≤ 1/2) :
    0 ≤ artanh x ∧ artanh x ≤ artanh (1/2) := by
  have m : x ∈ Ioo (-1) 1 := ⟨by linarith, by linarith⟩
  refine ⟨?_,strictMonoOn_artanh.monotoneOn m (by constructor <;> norm_num) hu⟩
  simpa using (strictMonoOn_artanh (show (0:ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num) m hp).le

/-- The first hitting time holds for every scalar solution. Separation
of variables is used only on an interval where positivity is proved. -/
theorem first_hit {x : ℝ → ℝ} (ct : Continuous x)
    (ode : ∀ t ≥ (0:ℝ), HasDerivAt x (x t ^ 2 * (1 - x t ^ 2)) t)
    (hp : 0 < x 0) (hu : x 0 < 1/2) :
    0 < halfTime (x 0) ∧ x (halfTime (x 0)) = 1/2 ∧
    ∀ t ∈ Ico 0 (halfTime (x 0)), x t < 1/2 := by
  have integrate (T : ℝ) (ht : 0 ≤ T) (small : ∀ t ∈ Icc 0 T, x t ≤ 1/2) :
      0 < x T ∧ T = primitive (x T) - primitive (x 0) := by
    have pos (t) (h : t ∈ Icc 0 T) : 0 < x t := by
      by_contra! neg
      obtain ⟨s,hs,zero⟩ := intermediate_value_Icc' h.1 ct.continuousOn ⟨neg,hp.le⟩
      let D := Icc 0 t ∩ x ⁻¹' {0}
      have ck : IsCompact D := isCompact_Icc.inter_right (isClosed_singleton.preimage ct)
      obtain ⟨r,hr,mini⟩ := ck.exists_isMinOn ⟨s,hs,zero⟩ continuousOn_id
      have mono : MonotoneOn x (Icc 0 r) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ct.continuousOn
          (fun v hv => (ode v (interior_subset hv).1).differentiableAt.differentiableWithinAt) ?_
        intro v hv
        rw [interior_Icc] at hv
        rw [(ode v hv.1.le).deriv]
        have vp : 0 < x v := by
          by_contra! low
          obtain ⟨w,hw,zw⟩ := intermediate_value_Icc' hv.1.le ct.continuousOn ⟨low,hp.le⟩
          have rw' : r ≤ w := mini (show w ∈ D from
            ⟨⟨hw.1,hw.2.trans (hv.2.le.trans hr.1.2)⟩,zw⟩)
          exact hv.2.not_ge (rw'.trans hw.2)
        have vu := small v ⟨hv.1.le,hv.2.le.trans (hr.1.2.trans h.2)⟩
        exact mul_nonneg (sq_nonneg _) (by nlinarith)
      have z : x r = 0 := hr.2
      exact hp.not_ge ((mono ⟨le_rfl,hr.1.1⟩ ⟨hr.1.1,le_rfl⟩ hr.1.1).trans_eq z)
    refine ⟨pos T ⟨ht,le_rfl⟩,?_⟩
    have eq : (∫ _ in (0:ℝ)..T, (1:ℝ)) = primitive (x T) - primitive (x 0) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => primitive (x t))
      · intro t h
        rw [uIcc_of_le ht] at h
        exact primitive_deriv (pos t h) (small t h) (ode t h.1)
      exact intervalIntegrable_const
    simpa using eq
  let T := |halfTime (x 0)|+1
  have tp : 0 < T := by unfold T; positivity
  have reach : ∃ t ∈ Icc 0 T, x t = 1/2 := by
    by_contra no
    have small (t) (ht : t ∈ Icc 0 T) : x t ≤ 1/2 := by
      by_contra! high
      obtain ⟨s,hs,e⟩ := intermediate_value_Icc ht.1 ct.continuousOn ⟨hu.le,high.le⟩
      exact no ⟨s,⟨hs.1,hs.2.trans ht.2⟩,e⟩
    obtain ⟨pt,eq⟩ := integrate T tp.le small
    have b := small T ⟨tp.le,le_rfl⟩
    rw [primitive_eq pt b,primitive_eq hp hu.le] at eq
    have bi : 2 ≤ (x T)⁻¹ := by rw [le_inv_comm₀ (by norm_num) pt]; norm_num; linarith
    have lt : halfTime (x 0) < T := (le_abs_self _).trans_lt (lt_add_one _)
    unfold halfTime at lt
    linarith only [eq,lt,bi,(artanh_bounds pt b).2]
  let D := Icc 0 T ∩ x ⁻¹' {1/2}
  obtain ⟨s,hs,es⟩ := reach
  have ck : IsCompact D := isCompact_Icc.inter_right (isClosed_singleton.preimage ct)
  obtain ⟨r,hr,mini⟩ := ck.exists_isMinOn ⟨s,hs,es⟩ continuousOn_id
  have er : x r = 1/2 := hr.2
  have early (t) (ht : t ∈ Ico 0 r) : x t < 1/2 := by
    by_contra! high
    obtain ⟨v,hv,e⟩ := intermediate_value_Icc ht.1 ct.continuousOn ⟨hu.le,high⟩
    have rv : r ≤ v := mini (show v ∈ D from ⟨⟨hv.1,hv.2.trans (ht.2.le.trans hr.1.2)⟩,e⟩)
    exact ht.2.not_ge (rv.trans hv.2)
  have eq := (integrate r hr.1.1 (fun t ht => by
    rcases ht.2.eq_or_lt with e|l
    · rw [e,er]
    exact (early t ⟨ht.1,l⟩).le)).2
  rw [er,primitive_eq (by norm_num) le_rfl,primitive_eq hp hu.le] at eq
  have time : halfTime (x 0) = r := by rw [eq]; unfold halfTime; ring
  rw [time]
  exact ⟨lt_of_le_of_ne hr.1.1 (fun e => hu.ne ((congrArg x e).trans er)),er,early⟩

/-- The algebraic delay has leading coefficient one. -/
theorem delay_limit : Tendsto (fun y => y * halfTime y) (𝓝[>] 0) (𝓝 1) := by
  have z : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have low := tendsto_const_nhds (x := (1:ℝ)) |>.sub (z.mul_const 2)
  have up := low.add (z.mul_const (artanh (1/2)))
  simp only [zero_mul,sub_zero,add_zero] at low up
  have ev : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y ∧ y ≤ 1/2 := by
    filter_upwards [self_mem_nhdsWithin,z.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
      with y hy h using ⟨hy,le_of_lt h⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low up ?_ ?_
  · filter_upwards [ev] with y h
    unfold halfTime
    linarith only [mul_inv_cancel₀ h.1.ne',mul_le_mul_of_nonneg_left (artanh_bounds h.1 h.2).2 h.1.le]
  filter_upwards [ev] with y h
  unfold halfTime
  linarith only [mul_inv_cancel₀ h.1.ne',mul_nonneg h.1.le (artanh_bounds h.1 h.2).1]

/-- Each seed in the delay regime has a global trajectory on the ray,
with fixed balanced reference and entropy budget independent of the seed. -/
theorem delayed_seeds {y : ℝ} (hp : 0 < y) (hu : y < 1/2) :
    ∃ x : ℝ → ℝ, x 0 = y ∧ Continuous x ∧
      (∀ t ≥ (0:ℝ), HasDerivAt (fun r _ => x r) (network.field (fun _ => x t)) t) ∧
      (∀ t ≥ (0:ℝ), 0 ≤ x t ∧ entropy 1 (fun _ : Fin 2 => x t) ≤ 2) ∧
      0 < halfTime y ∧ x (halfTime y) = 1/2 ∧ ∀ t ∈ Ico 0 (halfTime y), x t < 1/2 := by
  obtain ⟨x,ini,ct,ode,vec,bd⟩ := trajectory hp (by linarith)
  refine ⟨x,ini,ct,vec,bd,?_⟩
  rw [← ini]
  exact first_hit ct ode (ini.symm ▸ hp) (ini.symm ▸ hu)

end SpatialRDAttractor.Ray
