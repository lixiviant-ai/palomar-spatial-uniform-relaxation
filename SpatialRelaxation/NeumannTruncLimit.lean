module

public import SpatialRelaxation.NeumannTruncBase

@[expose] public section

open MeasureTheory Set Filter Topology

namespace SpatialRDAttractor.Entry.Truncation

/-- Choose the approximation scale slowly enough that the input error
vanishes even relative to the thickness of the transition layer. -/
theorem fast {n : ℕ} {U : Set (Fin n → ℝ)}
    {f : ℕ → (Fin n → ℝ) → ℝ} {v : (Fin n → ℝ) → ℝ}
    (mf : ∀ j, MemLp (f j) 2 (domainMeasure U)) (mv : MemLp v 2 (domainMeasure U))
    (l : Tendsto (fun j => ∫ x, (v x - f j x)^2 ∂domainMeasure U) atTop (𝓝 0)) :
    ∃ (σ : ℕ → ℕ) (r : ℕ → ℝ), Tendsto σ atTop atTop ∧ (∀ j, 0 < r j) ∧
      Tendsto r atTop atTop ∧ ∀ᵐ x ∂domainMeasure U,
        Tendsto (fun j => r j * (f (σ j) x - v x)) atTop (𝓝 0) := by
  let t (j : ℕ) := (j:ℝ)+1
  have pt (j) : 0 < t j := by unfold t; positivity
  have lt : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun j => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have sel (j) : ∃ m : ℕ, j ≤ m ∧
      (t j)^2 * (∫ x, (v x - f m x)^2 ∂domainMeasure U) < 1/t j := by
    have a := l.const_mul ((t j)^2)
    rw [mul_zero] at a
    exact ((eventually_ge_atTop j).and (a.eventually (gt_mem_nhds (one_div_pos.mpr (pt j))))).exists
  choose σ hσ hs using sel
  have top : Tendsto σ atTop atTop := tendsto_atTop_mono hσ tendsto_id
  let g (j) := fun x => t j * (f (σ j) x - v x)
  have mg (j) : MemLp (g j) 2 (domainMeasure U) := ((mf (σ j)).sub mv).const_mul (t j)
  let z (j) := (mg j).toLp
  have sq : Tendsto (fun j => ‖z j‖^2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => sq_nonneg _) (fun j => ?_) (lt.const_div_atTop 1)
    refine le_trans ?_ (hs j).le
    rw [domainL2_norm_sq,← integral_const_mul]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [(mg j).coeFn_toLp] with x hx
    change (z j x)^2 = _
    unfold z
    rw [hx]
    unfold g
    rw [mul_pow,sub_sq_comm]
  have lim : Tendsto z atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_zero] using sq.sqrt
  obtain ⟨τ,mt,ae⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  refine ⟨σ ∘ τ,t ∘ τ,top.comp mt.tendsto_atTop,fun j => pt _,lt.comp mt.tendsto_atTop,?_⟩
  filter_upwards [ae,ae_all_iff.mpr (fun j => (mg j).coeFn_toLp),
    Lp.coeFn_zero ℝ 2 (domainMeasure U)] with x hx ex zx
  rw [zx] at hx
  exact hx.congr' (Eventually.of_forall fun j => ex (τ j))

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem sq_limit {a b c : ℕ → X → ℝ}
    (ma : ∀ j, MemLp (a j) 2 μ) (mb : ∀ j, MemLp (b j) 2 μ)
    (mc : ∀ j, MemLp (c j) 2 μ)
    (la : Tendsto (fun j => ∫ x, (a j x)^2 ∂μ) atTop (𝓝 0))
    (lb : Tendsto (fun j => ∫ x, (b j x)^2 ∂μ) atTop (𝓝 0))
    (bd : ∀ j x, |c j x| ≤ |a j x| + |b j x|) :
    Tendsto (fun j => ∫ x, (c j x)^2 ∂μ) atTop (𝓝 0) := by
  have t := (la.add lb).const_mul 2
  rw [zero_add,mul_zero] at t
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) t
  rw [← integral_add (ma j).integrable_sq (mb j).integrable_sq,← integral_const_mul]
  refine integral_mono (mc j).integrable_sq
    (((ma j).integrable_sq.add (mb j).integrable_sq).const_mul 2) ?_
  intro x
  change (c j x)^2 ≤ 2 * ((a j x)^2 + (b j x)^2)
  have h := pow_le_pow_left₀ (abs_nonneg _) (bd j x) 2
  rw [sq_abs] at h
  nlinarith only [h,sq_abs (a j x),sq_abs (b j x),sq_nonneg (|a j x|-|b j x|)]

theorem prod {s y : X → ℝ} (ms : AEStronglyMeasurable s μ)
      (bs : ∀ x, s x ∈ Icc (0:ℝ) 1) (my : MemLp y 2 μ) : MemLp (s*y) 2 μ := by
    refine my.mono (ms.mul my.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg (bs x).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (bs x).2

theorem multiplier {a b : ℕ → X → ℝ} {v w : X → ℝ}
    (ma : ∀ j, MemLp (a j) 2 μ) (mv : MemLp v 2 μ)
    (mb : ∀ j, AEStronglyMeasurable (b j) μ) (mw : AEStronglyMeasurable w μ)
    (bb : ∀ j x, b j x ∈ Icc (0:ℝ) 1) (bw : ∀ x, w x ∈ Icc (0:ℝ) 1)
    (la : Tendsto (fun j => ∫ x, (a j x-v x)^2 ∂μ) atTop (𝓝 0))
    (lb : ∀ᵐ x ∂μ, Tendsto (fun j => b j x) atTop (𝓝 (w x))) :
    Tendsto (fun j => ∫ x, (b j x*a j x - w x*v x)^2 ∂μ) atTop (𝓝 0) := by
  have s (j) := (prod (mb j) (bb j) mv).sub (prod mw bw mv)
  have t : Tendsto (fun j => ∫ x, (b j x*v x - w x*v x)^2 ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero X ℝ (μ := μ)]
    apply tendsto_integral_of_dominated_convergence (fun x => (v x)^2)
    · exact fun j => (s j).integrable_sq.aestronglyMeasurable
    · exact mv.integrable_sq
    · intro j
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sub_mul,mul_pow]
      refine mul_le_of_le_one_left (sq_nonneg _) ?_
      have lo := sub_le_sub (bb j x).1 (bw x).2
      have hi := sub_le_sub (bb j x).2 (bw x).1
      nlinarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]
    filter_upwards [lb] with x hx
    simpa using (((hx.mul_const (v x)).sub_const (w x*v x)).pow 2)
  refine sq_limit (a := fun j => a j-v) (b := fun j x => b j x*v x-w x*v x)
    (fun j => (ma j).sub mv) s (fun j => (prod (mb j) (bb j) (ma j)).sub (prod mw bw mv))
    la t (fun j x => ?_)
  have h := abs_sub_le (b j x*a j x) (b j x*v x) (w x*v x)
  rw [← mul_sub,abs_mul,abs_of_nonneg (bb j x).1] at h
  exact h.trans (add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) (bb j x).2) _)

end SpatialRDAttractor.Entry.Truncation
