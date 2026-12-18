module

public import SpatialRelaxation.NeumannTruncLimit

@[expose] public section

open MeasureTheory Set Filter Topology

namespace SpatialRDAttractor.Entry

open Truncation

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsFiniteMeasure (domainMeasure U)]
    {v : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}

set_option maxHeartbeats 800000 in
/-- Strong truncation, with zero derivative chosen on the entire level set.
The scale in the smooth ramp follows the value approximation, so no
exceptional levels or regularity assumptions on the domain are needed. -/
theorem SobolevGradient.trunc (h : SobolevGradient (domainMeasure U) v a) (k : ℝ) :
    SobolevGradient (domainMeasure U) (fun x => max (v x-k) 0)
      (fun x i => if k < v x then a x i else 0) := by
  obtain ⟨mv,ma,f,sm,mf,mg,lv,lg⟩ := h
  obtain ⟨σ,r,st,rp,rt,lim⟩ := fast mf mv lv
  let b (j : ℕ) (x) := slope (r j) k (f (σ j) x)
  let w (x) := if k < v x then (1:ℝ) else 0
  let g (j : ℕ) := primitive (r j) k ∘ f (σ j)
  have bl : ∀ᵐ x ∂domainMeasure U, Tendsto (fun j => b j x) atTop (𝓝 (w x)) :=
    lim.mono fun x hx => slope_limit k rt hx
  have mb (j) : AEStronglyMeasurable (b j) (domainMeasure U) :=
    ((cs (r j) k).comp (sm (σ j)).continuous).aestronglyMeasurable
  have mw := aestronglyMeasurable_of_tendsto_ae atTop mb bl
  have bb (j x) : b j x ∈ Icc (0:ℝ) 1 := slope_bounds _ _ _
  have bw (x) : w x ∈ Icc (0:ℝ) 1 := by unfold w; split <;> simp
  have cg (j x i) : coordGradient (g j) x i = b j x * coordGradient (f (σ j)) x i := by
    unfold coordGradient g
    rw [((dp (r j) k (f (σ j) x)).comp_hasFDerivAt x
      ((sm (σ j)).differentiable one_ne_zero x).hasFDerivAt).fderiv]
    rfl
  have sg (j) : ContDiff ℝ 1 (g j) := (smooth (r j) k).comp (sm (σ j))
  have ig (j) : MemLp (g j) 2 (domainMeasure U) := by
    have p := ((mf (σ j)).sub (memLp_const k)).pos_part
    refine (p.norm.add (memLp_const (1/r j))).mono' (sg j).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    change ‖g j x‖ ≤ ‖max (f (σ j) x-k) 0‖ + 1/r j
    simp only [Real.norm_eq_abs]
    have ap : |g j x - max (f (σ j) x-k) 0| ≤ 1/r j := Truncation.approx (rp j) _ _
    linarith only [ap,abs_sub_abs_le_abs_sub (g j x) (max (f (σ j) x-k) 0)]
  have iv : MemLp (fun x => max (v x-k) 0) 2 (domainMeasure U) :=
    (mv.sub (memLp_const k)).pos_part
  have idg (j i) : MemLp (fun x => coordGradient (g j) x i) 2 (domainMeasure U) := by
    simp only [cg]
    exact Truncation.prod (mb j) (bb j) (mg (σ j) i)
  have ia (i) : MemLp (fun x => w x * a x i) 2 (domainMeasure U) :=
    Truncation.prod mw bw (ma i)
  have eq : (fun x i => if k < v x then a x i else 0) = (fun x i => w x * a x i) := by
    funext x i
    simp [w,ite_mul]
  rw [eq]
  refine ⟨iv,ia,g,sg,ig,idg,?_,?_⟩
  · have le : Tendsto (fun j => ∫ _ : Fin n → ℝ, (1/r j)^2 ∂domainMeasure U)
        atTop (𝓝 0) := by
      simpa only [integral_const,smul_eq_mul,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
        ((rt.const_div_atTop 1).pow 2).const_mul ((domainMeasure U).real univ)
    refine sq_limit (a := fun j x => v x - f (σ j) x) (b := fun j _ => 1/r j)
      (fun j => mv.sub (mf _)) (fun _ => memLp_const _) (fun j => iv.sub (ig j))
      (lv.comp st) le (fun j x => ?_)
    have e : |max (v x-k) 0 - max (f (σ j) x-k) 0| ≤ |v x - f (σ j) x| := by
      simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (v x - f (σ j) x)),sub_sub_sub_cancel_right] using
        abs_max_sub_max_le_max (v x-k) 0 (f (σ j) x-k) 0
    refine (abs_sub_le _ (max (f (σ j) x-k) 0) _).trans (add_le_add e ?_)
    rw [abs_sub_comm,abs_of_pos (one_div_pos.mpr (rp j))]
    exact Truncation.approx (rp j) _ _
  have step (i) : Tendsto (fun j => ∫ x, (coordGradient (g j) x i - w x*a x i)^2 ∂domainMeasure U)
      atTop (𝓝 0) := by
    simp only [cg]
    refine multiplier (fun j => mg (σ j) i) (ma i) mb mw bb bw ?_ bl
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun j => ?_) (lg.comp st)
    have d (l) := ((mg (σ j) l).sub (ma l)).integrable_sq
    refine integral_mono (d i) (integrable_finsetSum _ fun l _ => d l) ?_
    intro x
    exact Finset.single_le_sum (f := fun l => (coordGradient (f (σ j)) x l - a x l)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have sum := tendsto_finsetSum Finset.univ fun i _ => step i
  rw [Finset.sum_const_zero] at sum
  apply sum.congr'
  filter_upwards with j
  exact (integral_finsetSum _ fun i _ => ((idg j i).sub (ia i)).integrable_sq).symm

theorem form_trunc_energy {w : neumannForm U} {e : DomainL2 U} {μ : ℝ}
    (jw : formInclusion U w = e)
    (weak : ∀ v, inner ℝ w v = (1+μ)*inner ℝ e (formInclusion U v)) (k : ℝ) :
    (∫ x, ∑ i, (if k < e x then w.val.snd i x else 0)^2 ∂domainMeasure U) =
      μ * (∫ x, e x * max (e x-k) 0 ∂domainMeasure U) := by
  have h := form_gradient w
  rw [jw] at h
  refine Eq.trans ?_ (form_eigen_weak jw weak (h.trunc k))
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : k < e x <;> simp [hx,sq]

end SpatialRDAttractor.Entry
