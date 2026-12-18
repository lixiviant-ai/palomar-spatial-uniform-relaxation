module

public import SpatialRelaxation.HeatCompareScale

/-! Heat-based subsolution for the catalyst with a scalar upper envelope. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real

namespace SpatialRDAttractor.Cycle

variable {L D K t : ℝ} {u ut ux uxx v vt vx vxx : ℝ → ℝ → ℝ}

variable {f E : ℝ → ℝ} {γ M : ℝ}

theorem logistic_bounds (hl : 0 < L) (hd : 0 ≤ D) (hg : 0 < γ)
    (h : Classical L u ut ux uxx) (tr : Trace L u f)
    (init : ∀ᵐ x ∂volume.restrict (Ioc 0 L), f x ∈ Icc (0:ℝ) 1)
    (hm : 0 ≤ M) (lower : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, -M ≤ u t x)
    (pde : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, ut t x - D*uxx t x = γ*u t x*(1-u t x)) :
    ∀ t, 0 < t → ∀ x ∈ Icc 0 L, u t x ∈ Icc (0:ℝ) 1 := by
  have lo : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, 0 ≤ u t x := by
    refine heat_compare hl hd (mul_nonneg hg.le (show 0 ≤ 1+M by positivity))
      (classical_constant L 0) h (trace_constant L 0) tr (init.mono fun _ h => h.1) ?_
    intro t ht x hx neg
    simp only [Pi.zero_apply,mul_zero,sub_zero,pde t ht x hx]
    linarith only [mul_nonneg (mul_nonneg hg.le (neg_nonneg.mpr neg.le))
      (show 0 ≤ M + u t x by linarith [lower t ht x hx])]
  have hi : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, u t x ≤ 1 := by
    refine heat_compare hl hd (le_refl 0) h (classical_constant L 1) tr (trace_constant L 1)
      (init.mono fun _ h => h.2) ?_
    intro t ht x hx pos
    simp only [Pi.zero_apply,mul_zero,sub_zero,pde t ht x hx,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hg.le (lo t ht x hx)) (sub_nonpos.mpr pos.le)
  exact fun t ht x hx => ⟨lo t ht x hx,hi t ht x hx⟩

noncomputable def denominator (γ : ℝ) (E : ℝ → ℝ) (t : ℝ) :=
  1 + γ * ∫ s in (0:ℝ)..t, E s

theorem denominator_ge (hg : 0 < γ) (en : ∀ t, 0 < t → 0 ≤ E t) (ht : 0 < t) :
    1 ≤ denominator γ E t := by
  unfold denominator
  rw [intervalIntegral.integral_of_le ht.le]
  exact le_add_of_nonneg_right (mul_nonneg hg.le (integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioc).mono fun t h => en t h.1)))

theorem denominator_deriv (γ : ℝ) (i : ∀ t, 0 < t → IntegrableOn E (Ioc 0 t))
    (c : ContinuousOn E (Ioi 0)) (ht : 0 < t) :
    HasDerivAt (denominator γ E) (γ*E t) t := by
  have it : IntervalIntegrable E volume 0 t := by
    rw [intervalIntegrable_iff,uIoc_of_le ht.le]
    exact i t ht
  exact ((intervalIntegral.integral_hasDerivAt_right it
    (c.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    (c.continuousAt (Ioi_mem_nhds ht))).const_mul γ).const_add 1

theorem denominator_limit (γ : ℝ) (i : ∀ t, 0 < t → IntegrableOn E (Ioc 0 t)) :
    Tendsto (denominator γ E) (𝓝[>] 0) (𝓝 1) := by
  have it : IntervalIntegrable E volume 0 1 := by
    rw [intervalIntegrable_iff,uIoc_of_le zero_le_one]
    exact i 1 one_pos
  have l := intervalIntegral.continuousOn_primitive_interval' it left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at l
  have e := (l 0 ⟨le_rfl,zero_le_one⟩).mono_of_mem_nhdsWithin
    (s := Ioi 0) (by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (zero_lt_one' ℝ))] with x hx h
      exact ⟨le_of_lt hx,h.le⟩)
  unfold denominator
  simpa only [intervalIntegral.integral_same,mul_zero,add_zero] using
    (e.tendsto.const_mul γ).const_add 1

/-- For E(t) bounding the sup norm of the linearly growing heat solution,
normalization by its integrated budget gives a logistic subsolution. -/
theorem logistic_lower (hl : 0 < L) (hd : 0 ≤ D) (hg : 0 < γ)
    (h : Classical L u ut ux uxx) (j : Classical L v vt vx vxx)
    (tr : Trace L u f) (sr : Trace L v f)
    (heat : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, ut t x = D*uxx t x)
    (logistic : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, vt t x - D*vxx t x = γ*v t x*(1-v t x))
    (init : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ f x)
    (nn : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, 0 ≤ v t x)
    (i : ∀ t, 0 < t → IntegrableOn E (Ioc 0 t)) (c : ContinuousOn E (Ioi 0))
    (bound : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, exp (γ*t)*u t x ≤ E t) :
    ∀ t, 0 < t → ∀ x ∈ Icc 0 L,
      exp (γ*t)*u t x / denominator γ E t ≤ v t x := by
  have nu := heat_nonnegative hl hd h tr init heat
  have en (t) (ht : 0 < t) : 0 ≤ E t :=
    (mul_nonneg (exp_pos _).le (nu t ht 0 ⟨le_rfl,hl.le⟩)).trans
      (bound t ht 0 ⟨le_rfl,hl.le⟩)
  let w := denominator γ E
  have wp (t) (ht : 0 < t) : 0 < w t := lt_of_lt_of_le one_pos (denominator_ge hg en ht)
  have dw (t) (ht : 0 < t) : HasDerivAt w (γ*E t) t := denominator_deriv _ i c ht
  have cw : ContinuousOn w (Ioi 0) :=
    fun t ht => (dw t ht).continuousAt.continuousWithinAt
  let a := fun t => exp (γ*t)/w t
  let da := fun t => γ*a t*(1-E t/w t)
  have der (t) (ht : 0 < t) : HasDerivAt a (da t) t := by
    have p := wp t ht
    convert (((hasDerivAt_id' t).const_mul γ).exp.fun_div (dw t ht) p.ne') using 1
    unfold da a
    field_simp
  have ac : ContinuousOn a (Ioi 0) := fun t ht => (der t ht).continuousAt.continuousWithinAt
  have dc : ContinuousOn da (Ioi 0) :=
    (continuousOn_const.mul ac).mul (continuousOn_const.sub (c.div cw fun t ht => (wp t ht).ne'))
  have al : Tendsto a (𝓝[>] 0) (𝓝 1) := by
    have cc : Continuous (fun t : ℝ => exp (γ*t)) := by fun_prop
    change Tendsto ((fun t => exp (γ*t)) / denominator γ E) (𝓝[>] 0) (𝓝 1)
    simpa only [mul_zero,Real.exp_zero,div_one] using
      (cc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.div (denominator_limit γ i) one_ne_zero
  have cmp := heat_compare hl hd hg.le (h.time_mul der dc) j
    (tr.time_mul hl h al) sr EventuallyLE.rfl
  have pde : ∀ t, 0 < t → ∀ x ∈ Icc 0 L, a t*u t x ≤ v t x := by
    apply cmp
    intro t ht x hx lt
    have e : a t * u t x ≤ E t / w t := by
      unfold a
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (bound t ht x hx) (wp _ ht).le
    have vp := nn t ht x hx
    have ep := vp.trans lt.le
    have q : v t x * v t x ≤ (a t * u t x) * (E t / w t) :=
      mul_le_mul lt.le (lt.le.trans e) vp ep
    rw [heat t ht x hx,logistic t ht x hx]
    unfold da
    linarith only [mul_le_mul_of_nonneg_left q hg.le]
  intro t ht x hx
  simpa only [a,w,div_mul_eq_mul_div] using pde t ht x hx

end SpatialRDAttractor.Cycle

