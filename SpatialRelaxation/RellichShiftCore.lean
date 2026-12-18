module

public import SpatialRelaxation.WindowPoincare

/-! The segment estimates adapt WindowPoincare and the Apache-2.0
companion's star-patch proof, retaining both powers of the step size. -/

@[expose] public section

open MeasureTheory Set Function
namespace SpatialRDAttractor.StarPatch

variable {n : ℕ} {U V W : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
  {τ D : ℝ}

theorem stepMean (hτ : 0 < τ) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in (0:ℝ)..τ, g t)^2 ≤ τ * ∫ t in (0:ℝ)..τ, (g t)^2 := by
  let m := (∫ t in (0:ℝ)..τ, g t) / τ
  have l := intervalIntegral.integral_mono (μ := volume) hτ.le
    ((continuous_const.mul hg).intervalIntegrable _ _)
    (((hg.pow 2).add continuous_const).intervalIntegrable _ _)
    (show ∀ t, (2*m)*g t ≤ (g t)^2 + m^2 from fun t => by nlinarith [sq_nonneg (m-g t)])
  simp only [Pi.mul_apply, Pi.add_apply] at l
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((hg.pow 2).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul] at l
  dsimp [m] at l
  rw [sub_zero] at l
  field_simp at l
  linarith only [l]

theorem stepEnergy (hτ : 0 < τ) (hf : ContDiff ℝ 1 f) (x y : Fin n → ℝ) {D : ℝ} (b : dist y x ≤ D) :
    (f x - f ((1-τ) • x + τ • y))^2 ≤
    τ * ((n:ℝ)*D^2 * ∫ t in Ioc (0:ℝ) τ, energy f ((1-t) • x + t • y)) := by
  let p := fun t : ℝ => (1-t) • x + t • y
  let q := fun t => fderiv ℝ f (p t) (y-x)
  have dp (t : ℝ) : HasDerivAt p (y-x) t := by
    simpa [p, neg_add_eq_sub, Pi.add_def] using!
      (((hasDerivAt_id' t).const_sub 1).smul_const x).add ((hasDerivAt_id' t).smul_const y)
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (dp t).continuousAt
  have cq : Continuous q := ((hf.continuous_fderiv one_ne_zero).comp cp).clm_apply continuous_const
  have calcq : (∫ t in (0:ℝ)..τ, q t) = f ((1-τ) • x + τ • y) - f x := by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ p) (f' := q)
      (a := (0:ℝ)) (b := τ) (fun t _ =>
        ((hf.differentiable one_ne_zero) (p t)).hasFDerivAt.comp_hasDerivAt t (dp t))
      (cq.intervalIntegrable _ _)
    simpa only [p,Function.comp_apply,sub_zero,zero_smul,one_smul,add_zero] using e
  have pos := hτ.le
  have ce := (energy_continuous hf).comp cp
  have ord := intervalIntegral.integral_mono (μ := volume) pos ((cq.pow 2).intervalIntegrable _ _)
    ((continuous_const.mul ce).intervalIntegrable _ _)
    (show ∀ t, (q t)^2 ≤ (n:ℝ)*D^2*energy f (p t) from fun t =>
      directional _ _ (by rwa [← dist_eq_norm]))
  have r := (stepMean hτ cq).trans (mul_le_mul_of_nonneg_left ord hτ.le)
  simp only [Pi.mul_apply, Function.comp_apply] at r
  rw [calcq, sub_sq_comm, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le pos] at r
  exact r

theorem stepAveragedChange (hτ : 0 < τ) (uτ : τ ≤ 1/2) {g : (Fin n → ℝ) → ℝ} (cg : Continuous g) (gn : ∀ x, 0 ≤ g x)
    (ub : Bornology.IsBounded U) (vb : Bornology.IsBounded V)
    (y : Fin n → ℝ) (star : ∀ x ∈ V, segment ℝ x y ⊆ U) :
    (∫ x in V, ∫ t in Ioc (0:ℝ) τ, g ((1-t) • x + t • y)) ≤
      τ*2^n * ∫ x in U, g x := by
  have gi : IntegrableOn g U :=
    (cg.continuousOn.integrableOn_compact ub.isCompact_closure).mono_set subset_closure
  let h := fun (x : Fin n → ℝ) (t : ℝ) => g ((1-t) • x + t • y)
  let W := Ioc (0:ℝ) τ
  have wb : Bornology.IsBounded W := isCompact_Icc.isBounded.subset Ioc_subset_Icc_self
  have ch : Continuous (uncurry h) := by
    exact cg.comp (((continuous_const.sub continuous_snd).smul continuous_fst).add
      (continuous_snd.smul continuous_const))
  have i := prodIntegrable vb wb ch
  change (∫ x in V, ∫ t in W, h x t) ≤ _
  rw [integral_integral_swap i]
  calc
    _ ≤ ∫ _ in W, (2:ℝ)^n * ∫ x in U, g x := by
      apply setIntegral_mono_on i.integral_prod_right
        (integrableOn_const wb.measure_lt_top.ne) measurableSet_Ioc
      intro t ht
      have tp := ht.1
      have te : t ≤ τ := ht.2
      refine change gi gn (t • y) (r := 1-t) (by linarith) ?_
      intro x hx
      exact star x hx ⟨1-t,t,by linarith,tp.le,by ring,rfl⟩
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hτ.le,
        sub_zero,mul_assoc]

noncomputable def stepJump (τ : ℝ) (f : (Fin n → ℝ) → ℝ) (x y : Fin n → ℝ) :=
  (f x - f ((1-τ) • x + τ • y))^2



theorem stepJumpContinuous (τ : ℝ) (hf : Continuous f) : Continuous (uncurry (stepJump τ f)) := by
  unfold uncurry stepJump
  fun_prop

theorem stepJumpInt (hτ : 0 < τ) (uτ : τ ≤ 1/2) (ub : Bornology.IsBounded U) (vb : Bornology.IsBounded V)
    (vo : IsOpen V) (y : Fin n → ℝ)
    (star : ∀ x ∈ V, segment ℝ x y ⊆ U) (hd : ∀ x ∈ V, dist y x ≤ D)
    (hf : ContDiff ℝ 1 f) :
    (∫ x in V, stepJump τ f x y) ≤
      τ * ((n:ℝ)*D^2 * (τ*2^n * ∫ x in U, energy f x)) := by
  have cg := energy_continuous hf
  let h := fun (x : Fin n → ℝ) (t : ℝ) => energy f ((1-t) • x + t • y)
  let W := Ioc (0:ℝ) τ
  have wb : Bornology.IsBounded W := isCompact_Icc.isBounded.subset Ioc_subset_Icc_self
  have ch : Continuous (uncurry h) := by
    exact cg.comp (((continuous_const.sub continuous_snd).smul continuous_fst).add
      (continuous_snd.smul continuous_const))
  have i := (prodIntegrable vb wb ch).integral_prod_left
  have j : Continuous (fun x => stepJump τ f x y) :=
    (stepJumpContinuous τ hf.continuous).comp (continuous_id.prodMk continuous_const)
  calc
    _ ≤ ∫ x in V, τ * ((n:ℝ)*D^2 * ∫ t in W, h x t) := by
      apply setIntegral_mono_on
        ((j.continuousOn.integrableOn_compact vb.isCompact_closure).mono_set subset_closure)
        ((i.const_mul _).const_mul _) vo.measurableSet
      exact fun x hx => stepEnergy hτ hf x y (hd x hx)
    _ ≤ _ := by
      rw [integral_const_mul,integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ hτ.le
      exact mul_le_mul_of_nonneg_left
        (stepAveragedChange hτ uτ cg (energy_nonneg f) ub vb y star) (by positivity)

theorem stepJumpPair (hτ : 0 < τ) (uτ : τ ≤ 1/2) (ub : Bornology.IsBounded U)
    (vb : Bornology.IsBounded V) (vo : IsOpen V)
    (wb : Bornology.IsBounded W) (wo : IsOpen W)
    (star : ∀ x ∈ V, ∀ y ∈ W, segment ℝ x y ⊆ U)
    (hd : ∀ y ∈ W, ∀ x ∈ V, dist y x ≤ D)
    (hf : ContDiff ℝ 1 f) :
    (∫ y in W, ∫ x in V, stepJump τ f x y) ≤
      volume.real W * (τ * ((n:ℝ)*D^2 * (τ*2^n * ∫ x in U, energy f x))) := by
  have i := (prodIntegrable vb wb (stepJumpContinuous τ hf.continuous)).integral_prod_right
  rw [← smul_eq_mul, ← setIntegral_const]
  apply setIntegral_mono_on i (integrableOn_const wb.measure_lt_top.ne) wo.measurableSet
  exact fun y hy => stepJumpInt hτ uτ ub vb vo y (fun x hx => star x hx y hy) (hd y hy) hf

end SpatialRDAttractor.StarPatch
