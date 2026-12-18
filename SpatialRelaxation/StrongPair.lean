module

public import SpatialRelaxation.Restart
public import SpatialRelaxation.TensorBound
public import SpatialRelaxation.SobolevDefs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.Ring

/-! Separated spatial and temporal tests of the renormalized weak law.
The transport term is included with its sign in the spatial flux. -/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ContDiff

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E]
    {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ] {N : Network S E}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ}
    {φ : (S → ℝ) → ℝ} {ψ : (Fin n → ℝ) → ℝ} {lo hi : ℝ}

noncomputable def flux (φ : (S → ℝ) → ℝ) (z : S → ℝ) (p : Fin n → S → ℝ)
    (A : S → Fin n → Fin n → ℝ) (b : Fin n → ℝ) (k : Fin n) :=
  fderiv ℝ φ z (diffusion A (gradient z p) k) - b k * φ z

private theorem pair_direction (ψ : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) :
    fderiv ℝ ψ x v = ∑ k, coordGradient ψ x k * v k := by
  have e : v = ∑ k, v k • (Pi.single k 1 : Fin n → ℝ) := by
    simp only [← Pi.single_smul',smul_eq_mul,mul_one,Finset.univ_sum_single]
  conv_lhs => rw [e]
  simp only [map_sum,map_smul,smul_eq_mul,coordGradient,mul_comm]

omit [IsFiniteMeasure μ] in
private theorem time_mul {T : ℝ} {r : ℝ × (Fin n → ℝ) → ℝ} {a : ℝ → ℝ}
    (ir : Integrable r ((volume.restrict (Ioc 0 T)).prod μ)) (ca : Continuous a) :
    Integrable (fun z => a z.1 * r z) ((volume.restrict (Ioc 0 T)).prod μ) := by
  obtain ⟨L,hL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc 0 T) ca.continuousOn
  refine ir.bdd_mul (c := L) (ca.comp continuous_fst).aestronglyMeasurable ?_
  exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono
    fun z hz => hL _ (Ioc_subset_Icc_self hz)

theorem WeakIdentity.pair (h : WeakIdentity μ N A b u₀ u p)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (sp : ContDiff ℝ ∞ ψ) (kp : HasCompactSupport ψ)
    (int : ∀ T > (0:ℝ), let m := (volume.restrict (Ioc 0 T)).prod μ
      Integrable (fun z => ψ z.2 * φ (u z.1 z.2)) m ∧
      Integrable (fun z => ψ z.2 * rate N φ (u z.1 z.2) (p z.1 z.2) (A z.1 z.2) -
        ∑ k, coordGradient ψ z.2 k * flux φ (u z.1 z.2) (p z.1 z.2) (A z.1 z.2) (b z.1 z.2) k) m ∧
      Integrable (fun z => fderiv ℝ ψ z.2 (b z.1 z.2) * φ (u z.1 z.2)) m) :
    TimeLaw (fun t => ∫ x, ψ x * φ (u t x) ∂μ)
      (fun t => ∫ x, ψ x * rate N φ (u t x) (p t x) (A t x) -
        ∑ k, coordGradient ψ x k * flux φ (u t x) (p t x) (A t x) (b t x) k ∂μ)
      (∫ x, ψ x * φ (u₀ x) ∂μ) := by
  intro T tp a sa ka off
  let η := fun z : ℝ × (Fin n → ℝ) => a z.1 * ψ z.2
  have se : ContDiff ℝ ∞ η := (sa.comp contDiff_fst).mul (sp.comp contDiff_snd)
  have ke : HasCompactSupport η := by
    have m : IsCompact (tsupport a ×ˢ tsupport ψ) := IsCompact.prod ka kp
    refine IsCompact.of_isClosed_subset m (isClosed_tsupport η) (closure_minimal ?_ m.isClosed)
    intro z nz
    have e := mul_ne_zero_iff.mp (show a z.1*ψ z.2 ≠ 0 from nz)
    exact ⟨subset_tsupport _ e.1,subset_tsupport _ e.2⟩
  have w := h φ sm (kg.fderiv ℝ) T tp η se ke (fun t ht x => by simp [η,off _ ht])
  have de (t : ℝ) (x : Fin n → ℝ) : fderiv ℝ η (t,x) (1,0) = deriv a t * ψ x ∧
      ∀ v, fderiv ℝ η (t,x) (0,v) = a t * fderiv ℝ ψ x v := by
    have da := sa.differentiable (by simp)
    have dp := sp.differentiable (by simp)
    have ta : DifferentiableAt ℝ (a ∘ Prod.fst) (t,x) := (da t).comp _ differentiableAt_fst
    have tx : DifferentiableAt ℝ (ψ ∘ Prod.snd) (t,x) := (dp x).comp _ differentiableAt_snd
    have e : η = fun y => (a ∘ Prod.fst) y * (ψ ∘ Prod.snd) y := rfl
    rw [e,fderiv_fun_mul ta tx,fderiv_comp _ (da _) differentiableAt_fst,
      fderiv_comp _ (dp _) differentiableAt_snd,fderiv_fst,fderiv_snd]
    simp [mul_comm]
  obtain ⟨fi,ri,bi⟩ := int T tp
  have af := time_mul fi (sa.continuous_deriv (by simp))
  have ar := time_mul ri sa.continuous
  have ab := time_mul bi sa.continuous
  let F := fun z : ℝ × (Fin n → ℝ) => deriv a z.1 * (ψ z.2 * φ (u z.1 z.2))
  let R := fun z : ℝ × (Fin n → ℝ) =>
    a z.1 * (ψ z.2 * rate N φ (u z.1 z.2) (p z.1 z.2) (A z.1 z.2) -
      ∑ k, coordGradient ψ z.2 k * flux φ (u z.1 z.2) (p z.1 z.2) (A z.1 z.2) (b z.1 z.2) k)
  let H := fun z : ℝ × (Fin n → ℝ) => a z.1 * (fderiv ℝ ψ z.2 (b z.1 z.2) * φ (u z.1 z.2))
  have left (t : ℝ) (x : Fin n → ℝ) :
      η (t,x) * rate N φ (u t x) (p t x) (A t x) -
      ∑ k, fderiv ℝ η (t,x) (0,Pi.single k 1) *
        fderiv ℝ φ (u t x) (diffusion (A t x) (gradient (u t x) (p t x)) k) =
      R (t,x) - H (t,x) := by
    simp only [(de t x).2,R,H,η,flux,coordGradient]
    rw [pair_direction ψ x (b t x)]
    simp only [coordGradient,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,
      Finset.mul_sum,mul_assoc]
    ring
  have right (t : ℝ) (x : Fin n → ℝ) :
      (fderiv ℝ η (t,x) (1,0) + fderiv ℝ η (t,x) (0,b t x)) * φ (u t x) =
        F (t,x) + H (t,x) := by
    simp only [(de t x).1,(de t x).2,F,H,add_mul,mul_assoc]
  simp_rw [left,right,intervalIntegral.integral_of_le tp.le] at w
  rw [← integral_prod (fun z => R z - H z) (ar.sub ab),
    ← integral_prod (fun z => F z + H z) (af.add ab), integral_sub ar ab,
    integral_add af ab] at w
  have init : (∫ x, η (0,x) * φ (u₀ x) ∂μ) = a 0 * ∫ x, ψ x * φ (u₀ x) ∂μ := by
    simp only [η,mul_assoc,integral_const_mul]
  rw [init] at w
  rw [intervalIntegral.integral_of_le tp.le,intervalIntegral.integral_of_le tp.le,neg_mul]
  simp_rw [← integral_const_mul]
  rw [← integral_prod R ar,← integral_prod F af, integral_const_mul]
  unfold R F
  linarith only [w]


private theorem grad_bound (x : S → ℝ) (v : Fin n → S → ℝ) :
    ‖gradient x v‖ ≤ 2 * √‖x‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  have e := (le_abs_self (x i)).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i)
  rw [gradient,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 2*√(x i))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_sqrt e) (by norm_num))
    ((norm_le_pi_norm (v k) i).trans (norm_le_pi_norm v k)) (norm_nonneg _) (by positivity)

/-- The squared flux is bounded by a constant times one plus the
square-root gradient energy, independently of the concentration. -/
theorem flux_bound (n : ℕ) (lo hi L : ℝ) (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : S → ℝ) (v : Fin n → S → ℝ)
      (D : S → Fin n → Fin n → ℝ) (w : Fin n → ℝ), Elliptic lo hi D → ‖w‖ ≤ L →
      ∀ k, (flux φ z v D w k)^2 ≤ C * (1 + ‖v‖^2) := by
  let F := fun z => ‖fderiv ℝ φ z‖ * (n * hi * (2 * √‖z‖))
  have cont : Continuous F := by
    have c := sm.continuous_fderiv (by simp)
    unfold F
    fun_prop
  obtain ⟨M,hM⟩ := IsCompact.exists_bound_of_continuousOn (kg.fderiv ℝ) cont.continuousOn
  obtain ⟨P,hP⟩ := kg.exists_bound_of_continuous sm.continuous
  refine ⟨2 * (M^2 + (L*P)^2),by positivity,?_⟩
  intro z v D w ell hw k
  have diff : ‖fderiv ℝ φ z (diffusion D (gradient z v) k)‖ ≤ |M| * ‖v‖ := by
    by_cases hz : z ∈ tsupport (fderiv ℝ φ)
    · have hh := ell.positive.le.trans ell.ordered
      refine ((fderiv ℝ φ z).le_opNorm _).trans ?_
      refine (mul_le_mul_of_nonneg_left ((ell.norm_diffusion _ k).trans
        (mul_le_mul_of_nonneg_left (grad_bound z v) (by positivity))) (norm_nonneg _)).trans ?_
      rw [← mul_assoc ((n:ℝ)*hi),← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_abs_self (F z)).trans
        ((hM z hz).trans (le_abs_self M))) (norm_nonneg _)
    have e : fderiv ℝ φ z = 0 := (notMem_tsupport_iff_eventuallyEq.mp hz).self_of_nhds
    rw [e,zero_apply,norm_zero]
    positivity
  have adv : ‖w k * φ z‖ ≤ |L*P| := by
    rw [norm_mul,abs_mul]
    exact mul_le_mul (((norm_le_pi_norm w k).trans hw).trans (le_abs_self _))
      ((hP z).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
  have e : ‖flux φ z v D w k‖ ≤ |M| * ‖v‖ + |L*P| :=
    (norm_sub_le _ _).trans (add_le_add diff adv)
  have ep := pow_le_pow_left₀ (norm_nonneg _) e 2
  have g := sq_nonneg (|M| * ‖v‖ - |L*P|)
  rw [Real.norm_eq_abs,sq_abs,add_sq,mul_pow,sq_abs,sq_abs] at ep
  rw [sub_sq,mul_pow,sq_abs,sq_abs] at g
  linarith only [ep,g,sq_nonneg M,mul_nonneg (sq_nonneg (L*P)) (sq_nonneg ‖v‖)]

theorem AverageData.flux_component (h : AverageData μ N A b u₀ u p lo hi)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (mb : Measurable (Function.uncurry b))
    (bb : ∀ T > (0:ℝ), ∃ L : ℝ, ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod μ, ‖b z.1 z.2‖ ≤ L)
    (T : ℝ) (tp : 0 < T) (k : Fin n) :
    let ν := (volume.restrict (Ioc 0 T)).prod μ
    let F := fun z : ℝ × (Fin n → ℝ) => flux φ (u z.1 z.2) (p z.1 z.2) (A z.1 z.2) (b z.1 z.2) k
    Integrable F ν ∧ Integrable (fun z => F z ^ 2) ν := by
  intro ν F
  have c : Continuous (fun z : (S → ℝ) × (Fin n → S → ℝ) ×
      (S → Fin n → Fin n → ℝ) × (Fin n → ℝ) => flux φ z.1 z.2.1 z.2.2.1 z.2.2.2 k) := by
    have cf := sm.continuous_fderiv (by simp)
    have cg := sm.continuous
    unfold flux diffusion gradient
    fun_prop
  have mf : Measurable F := c.measurable.comp (h.mu.prodMk (h.mp.prodMk (h.ma.prodMk mb)))
  obtain ⟨L,lb⟩ := bb T tp
  obtain ⟨C,_,bound⟩ := flux_bound n lo hi L sm kg
  have sqi : Integrable (fun z => F z ^ 2) ν := by
    refine (((integrable_const (1:ℝ)).add (h.energy T tp)).const_mul C).mono'
      (mf.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [lb,h.ell T tp] with z hz he
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact bound _ _ _ _ he hz _
  refine ⟨((integrable_const (1:ℝ)).add sqi).mono' mf.aestronglyMeasurable ?_,sqi⟩
  refine Eventually.of_forall fun z => ?_
  change ‖F z‖ ≤ 1 + F z ^ 2
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [sq_nonneg (F z + 1),sq_nonneg (F z)],
    by linarith [sq_nonneg (F z - 1),sq_nonneg (F z)]⟩

theorem AverageData.flux_sq (h : AverageData μ N A b u₀ u p lo hi)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (mb : Measurable (Function.uncurry b))
    (bb : ∀ T > (0:ℝ), ∃ L : ℝ, ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod μ, ‖b z.1 z.2‖ ≤ L)
    (T : ℝ) (tp : 0 < T) :
    Integrable (fun z => ∑ k, (flux φ (u z.1 z.2) (p z.1 z.2) (A z.1 z.2) (b z.1 z.2) k)^2)
      ((volume.restrict (Ioc 0 T)).prod μ) :=
  integrable_finsetSum _ fun k _ => (h.flux_component sm kg mb bb T tp k).2

theorem AverageData.pair_integrable (h : AverageData μ N A b u₀ u p lo hi)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (sp : ContDiff ℝ ∞ ψ) (kp : HasCompactSupport ψ)
    (mb : Measurable (Function.uncurry b))
    (bb : ∀ T > (0:ℝ), ∃ L : ℝ, ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod μ, ‖b z.1 z.2‖ ≤ L)
    (T : ℝ) (tp : 0 < T) :
    let m := (volume.restrict (Ioc 0 T)).prod μ
    Integrable (fun z => ψ z.2 * φ (u z.1 z.2)) m ∧
    Integrable (fun z => ψ z.2 * rate N φ (u z.1 z.2) (p z.1 z.2) (A z.1 z.2) -
      ∑ k, coordGradient ψ z.2 k * flux φ (u z.1 z.2) (p z.1 z.2) (A z.1 z.2) (b z.1 z.2) k) m ∧
    Integrable (fun z => fderiv ℝ ψ z.2 (b z.1 z.2) * φ (u z.1 z.2)) m := by
  intro m
  obtain ⟨P,hp⟩ := kg.exists_bound_of_continuous sm.continuous
  obtain ⟨Q,hq⟩ := kp.exists_bound_of_continuous sp.continuous
  have dc := sp.continuous_fderiv (by simp)
  obtain ⟨D,hd⟩ := (kp.fderiv ℝ).exists_bound_of_continuous dc
  have v : Integrable (fun z => φ (u z.1 z.2)) m :=
    (integrable_const P).mono' (sm.continuous.measurable.comp h.mu).aestronglyMeasurable
      (Eventually.of_forall fun _ => hp _)
  have ms : AEStronglyMeasurable (fun z => ψ z.2) m :=
    (sp.continuous.comp continuous_snd).aestronglyMeasurable
  have bnd : ∀ᵐ z ∂m, ‖ψ z.2‖ ≤ Q := Eventually.of_forall fun _ => hq _
  have iv := integrable_rate N h.mu h.mp h.ma (h.ell T tp) (h.energy T tp) sm (kg.fderiv ℝ)
  refine ⟨v.bdd_mul ms bnd,(iv.bdd_mul ms bnd).sub ?_,?_⟩
  · refine integrable_finsetSum _ fun k _ => ?_
    have c : Continuous (fun z : ℝ × (Fin n → ℝ) => coordGradient ψ z.2 k) :=
      (dc.comp continuous_snd).clm_apply continuous_const
    refine (h.flux_component sm kg mb bb T tp k).1.bdd_mul
      (c := D * ‖(Pi.single k 1 : Fin n → ℝ)‖) c.aestronglyMeasurable ?_
    exact Eventually.of_forall fun z => ((fderiv ℝ ψ z.2).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _))
  · obtain ⟨L,lb⟩ := bb T tp
    have c : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) => fderiv ℝ ψ z.1 z.2) :=
      (dc.comp continuous_fst).clm_apply continuous_snd
    refine v.bdd_mul (c := |D| * |L|)
      (c.measurable.comp (measurable_snd.prodMk mb)).aestronglyMeasurable ?_
    filter_upwards [lb] with z hz
    exact ((fderiv ℝ ψ z.2).le_opNorm _).trans (mul_le_mul
      ((hd _).trans (le_abs_self _)) (hz.trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _))

theorem AverageData.pair (h : AverageData μ N A b u₀ u p lo hi)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (sp : ContDiff ℝ ∞ ψ) (kp : HasCompactSupport ψ)
    (mb : Measurable (Function.uncurry b))
    (bb : ∀ T > (0:ℝ), ∃ L : ℝ, ∀ᵐ z ∂(volume.restrict (Ioc 0 T)).prod μ, ‖b z.1 z.2‖ ≤ L) :
    TimeLaw (fun t => ∫ x, ψ x * φ (u t x) ∂μ)
      (fun t => ∫ x, ψ x * rate N φ (u t x) (p t x) (A t x) -
        ∑ k, coordGradient ψ x k * flux φ (u t x) (p t x) (A t x) (b t x) k ∂μ)
      (∫ x, ψ x * φ (u₀ x) ∂μ) :=
  h.weak.pair sm kg sp kp (h.pair_integrable sm kg sp kp mb bb)

end SpatialRDAttractor.Entry
