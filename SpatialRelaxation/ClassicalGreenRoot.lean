module

public import SpatialRelaxation.ClassicalGreenWeak
public import SpatialRelaxation.EulerRootChain

@[expose] public section
open MeasureTheory Set Filter Real
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {d : S → ℝ} {u V : ℝ → (Fin n → ℝ) → S → ℝ}

theorem ClassicalGreen.root_measurable (h : ClassicalGreen U N d u V) :
    Measurable (Function.uncurry (greenRoot u)) := by
  refine Measurable.of_eval fun k => Measurable.of_eval fun i => ?_
  exact (((continuous_apply i).comp (h.cg.clm_apply
    (continuous_const (y := Pi.single k 1)))).measurable.div
      (continuous_const.mul (continuous_sqrt.comp ((continuous_apply i).comp h.cu))).measurable)

variable [IsProbabilityMeasure (domainMeasure U)]

theorem ClassicalGreen.energy (h : ClassicalGreen U N d u V) (op : IsOpen U)
    (bd : Bornology.IsBounded U) (pos : ∀ t ≥ (0:ℝ), ∀ x ∈ closure U, ∀ i, 0 < u t x i)
    (T : ℝ) :
    Integrable (fun z : ℝ × (Fin n → ℝ) => ‖greenRoot u z.1 z.2‖^2)
      ((volume.restrict (Ioc 0 T)).prod (domainMeasure U)) := by
  let K := Icc (0:ℝ) T ×ˢ closure U
  have c : ContinuousOn (Function.uncurry (greenRoot u)) K := by
    refine continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun i => ?_
    exact (((continuous_apply i).comp (h.cg.clm_apply
      (continuous_const (y := Pi.single k 1)))).continuousOn.div
      (continuous_const.mul (continuous_sqrt.comp ((continuous_apply i).comp h.cu))).continuousOn
        (fun z hz => by
          have e : 0 < √(u z.1 z.2 i) := sqrt_pos.mpr (pos _ hz.1.1 _ hz.2 i)
          exact (mul_pos (by norm_num : (0:ℝ) < 2) e).ne'))
  obtain ⟨C,b⟩ := (isCompact_Icc.prod bd.isCompact_closure).exists_bound_of_continuousOn
    (c.norm.pow (n := 2))
  refine (integrable_const C).mono' (h.root_measurable.norm.pow_const _).aestronglyMeasurable ?_
  have time : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) T), t ∈ Ioc (0:ℝ) T :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae time,
    Measure.quasiMeasurePreserving_snd.ae (domainSupport op)] with z ht hx
  exact b z ⟨⟨ht.1.le,ht.2⟩,subset_closure hx⟩

/-- Shift by the minimum of a time slice so the regularized Sobolev
square-root chain rule agrees exactly with the classical root. -/
theorem ClassicalGreen.roots (h : ClassicalGreen U N d u V) (op : IsOpen U)
    (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (pos : ∀ t ≥ (0:ℝ), ∀ x ∈ closure U, ∀ i, 0 < u t x i) :
    RootGradientLaw (SobolevGradient (domainMeasure U)) u (greenRoot u) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht i
  have ci : Continuous (fun x => u t x i) := (continuous_apply i).comp (h.cx t).continuous
  obtain ⟨x,hx,m⟩ := bd.isCompact_closure.exists_isMinOn ne.closure ci.continuousOn
  let δ := u t x i
  have dp : 0 < δ := pos t (le_of_lt ht) x hx i
  let F := fun y => u t y i - δ
  let P := fun y (k : Fin n) => fderiv ℝ (u t) y (Pi.single k 1) i
  have sf : ContDiff ℝ 1 F :=
    ((contDiff_apply ℝ (fun _ : S => ℝ) i).comp (h.cx t)).sub contDiff_const
  have der (y k) : coordGradient F y k = P y k := by
    have e := ((hasFDerivAt_apply (𝕜 := ℝ) i (u t y)).comp y
      (((h.cx t).differentiable one_ne_zero y).hasFDerivAt)).sub_const δ
    exact DFunLike.congr_fun e.fderiv (Pi.single k 1)
  have mem {w : (Fin n → ℝ) → ℝ} (cw : Continuous w) : MemLp w 2 (domainMeasure U) := by
    obtain ⟨C,b⟩ := bd.isCompact_closure.exists_bound_of_continuousOn cw.continuousOn
    exact MemLp.of_bound cw.aestronglyMeasurable C
      ((domainSupport op).mono fun y hy => b y (subset_closure hy))
  have mf := mem sf.continuous
  have mp (k) : MemLp (fun y => P y k) 2 (domainMeasure U) :=
    mem ((continuous_apply i).comp (((h.cx t).continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have grad : SobolevGradient (domainMeasure U) F P := by
    refine ⟨mf,mp,fun _ => F,fun _ => sf,fun _ => mf,?_,?_,?_⟩
    · intro j k
      simp_rw [der]
      exact mp k
    · simp
    · simp [der]
  obtain ⟨K,b⟩ := bd.isCompact_closure.exists_bound_of_continuousOn sf.continuous.continuousOn
  have box : ∀ᵐ y ∂domainMeasure U, F y ∈ Icc (0:ℝ) K := by
    filter_upwards [domainSupport op] with y hy
    exact ⟨sub_nonneg.mpr (m (subset_closure hy)),
      (le_abs_self _).trans (b y (subset_closure hy))⟩
  simpa only [F,P,sub_add_cancel,greenRoot] using euler_root_chain grad box dp

end SpatialRDAttractor.Entry
