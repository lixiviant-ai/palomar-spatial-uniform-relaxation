module

public import SpatialRelaxation.TensorStep
public import SpatialRelaxation.TensorCorrection
public import SpatialRelaxation.SelectorHessian
public import SpatialRelaxation.SpatialFlow

/-! Single-point weak correction estimates on all slots. Adapted from
Spatial.Part15 (Apache-2.0). The test and its constants are chosen
before the trajectory, so the estimate is uniform over tensor fields. -/

@[expose] public section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff
open SpatialRDAttractor.Entry

namespace SpatialBarrier
variable {S E ι : Type*} [Fintype S] [Fintype E] [Fintype ι]
    {m : ℕ} {lo hi : ℝ}

theorem tensorOnePoint {D : Set (Fin m → ℝ)} {N : SpatialRDAttractor.Network S E}
    {q : S → ℝ} {B : ℝ} {f : SpatialFlow S m}
    (op : IsOpen D) (bd : Bornology.IsBounded D) (ne : D.Nonempty)
    (hf : f.Admitted D N q lo hi B)
    (g : ℕ → (S → ℝ) → ℝ) (sm : ∀ l, ContDiff ℝ ∞ (g l)) (kg : ∀ l, HasCompactSupport (g l))
    (C : ℝ) (pay : ∀ l, ∀ x : S → ℝ, (∀ i, 0 ≤ x i) →
      ∀ A : S → Fin m → Fin m → ℝ, Elliptic lo hi A → ∀ v : Fin m → S → ℝ,
      rate N (g l) x v A ≤ fderiv ℝ (g l) x (N.field x)+C*fisherSum v) :
    let μ := domainMeasure D
    ∃ T : Set ℝ, (∀ᵐ t, t ∈ T) ∧
      ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → a ≤ b →
      let τ := volume.restrict (Ioc a b)
      ∀ l, ∀ i : ι, TestStep (Measure.pi (fun _ : ι => μ)) (τ.prod (Measure.pi (fun _ : ι => μ)))
        (fun y => g l (f.u a (y i))) (fun y => g l (f.u b (y i)))
        (fun z => fderiv ℝ (g l) (f.u z.1 (z.2 i)) (N.field (f.u z.1 (z.2 i))))
        (C*(∫ z, fisherSum (f.p z.1 z.2) ∂τ.prod μ)) := by
  intro μ
  let _ := domainProbability op bd ne
  obtain ⟨T,_,full,law⟩ := hf.data.restart g sm kg
  refine ⟨{r | r ≠ 0 ∧ (0 ≤ r → r ∈ T)},?_,?_⟩
  · have nz : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
    exact nz.and full
  intro a ha b hb a0 ab τ l i
  have bp := a0.trans ab
  have eq := law a (ha.2 a0) b (hb.2 bp) ab l
  simp only [traceAt,ite_eq_right ha.1,ite_eq_right hb.1] at eq
  have sub : τ.prod μ ≤ (volume.restrict (Ioc 0 b)).prod μ :=
    Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc a0 le_rfl) le_rfl) le_rfl
  have bpos := lt_of_le_of_ne bp hb.1.symm
  have ip := (hf.data.energy _ bpos).mono_measure sub
  have ell := ae_mono sub (hf.data.ell _ bpos)
  have nn : ∀ᵐ y ∂τ.prod μ, ∀ j, 0 ≤ f.u y.1 y.2 j := by
    have s : MeasurableSet {y : ℝ × (Fin m → ℝ) | ∀ j, 0 ≤ f.u y.1 y.2 j} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun j =>
        measurableSet_le measurable_const ((measurable_pi_apply j).comp hf.data.mu)
    apply (Measure.ae_prod_iff_ae_ae s).mpr
    filter_upwards [ae_restrict_of_ae hf.nn,ae_restrict_mem measurableSet_Ioc] with t ht hp
    exact ht (a0.trans hp.1.le)
  have iv := integrable_rate N hf.data.mu hf.data.mp hf.data.ma ell ip (sm l)
    (HasCompactSupport.fderiv ℝ (kg l))
  obtain ⟨_,ir,iw⟩ := velocityIntegrable (τ.prod μ) N.field N.continuousField 0
    (Function.uncurry f.u) (Function.uncurry f.p) hf.data.mu hf.data.mp ip (g l) (sm l) (kg l)
  simp only [Function.uncurry] at ir iw
  obtain ⟨L,bound⟩ := (kg l).exists_bound_of_continuous (sm l).continuous
  have v (t : ℝ) : Integrable (fun y => g l (f.u t y)) μ :=
    (integrable_const L).mono' ((sm l).continuous.measurable.comp
      (hf.data.mu.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun _ => bound _)
  have step : TestStep μ (τ.prod μ) (fun y => g l (f.u a y)) (fun y => g l (f.u b y))
      (fun z => fderiv ℝ (g l) (f.u z.1 z.2) (N.field (f.u z.1 z.2)))
      (C*(∫ z, fisherSum (f.p z.1 z.2) ∂τ.prod μ)) := by
    refine ⟨v a,v b,ir,?_⟩
    rw [eq,add_sub_cancel_left,← integral_const_mul,← integral_add ir (iw.const_mul C)]
    exact integral_mono_ae iv (ir.add (iw.const_mul C)) ((nn.and ell).mono fun _ h =>
      pay l _ h.1 _ h.2 _)
  have e := measurePreserving_eval (fun _ : ι => μ) i
  exact step.lift e ((MeasurePreserving.id τ).prod e)

namespace Correction

variable {J G : Type*} [Fintype J] [Fintype G] [Nonempty S]
    {U : Finset S} {B : G → Finset S} {o : J → S}
    {W : (S → ℝ) → J → G → ℝ} {N : (S → ℝ) → J → J → ℝ}
    {χ : (S → ℝ) → ℝ}

theorem tensorCorrectionSample (K lo hi : ℝ)
    (c : HasCompactSupport χ)
    (n : ∀ j i, ∀ x ∈ tsupport χ, SmoothNear (fun y => N y j i) x)
    (a : ∀ j g, ∀ x ∈ tsupport χ, SmoothNear (fun y => W y j g) x)
    (h : ∀ x ∈ tsupport χ, SmoothNear χ x)
    (t : ∀ x ∈ tsupport χ, (∑ i ∈ U, x i) ≤ 1)
    (sub : ∀ g, B g ⊆ U) (mem : ∀ i, o i ∈ U) (out : ∀ i g, o i ∉ B g)
    (s : ℕ → S → ℝ) (sp : ∀ l i, 0 < s l i) (st : Tendsto s atTop (𝓝 0)) :
    ∃ C L : ℝ, 0 ≤ C ∧ ∃ g : ℕ → (S → ℝ) → ℝ,
      (∀ x : S → ℝ, (∀ i, 0 ≤ x i) → ∀ l, |g l x| ≤ L) ∧
      (∀ x : S → ℝ, (∀ i, 0 < x i) →
        let f := localCorrection χ N W K U B o
        Tendsto (fun l => g l x) atTop (𝓝 (f x)) ∧
        Tendsto (fun l => fderiv ℝ (g l) x) atTop (𝓝 (fderiv ℝ f x))) ∧
      (∀ x : S → ℝ, (∀ i, 0 ≤ x i) → ∀ l,
        fderiv ℝ (g l) x = fderiv ℝ (localCorrection χ N W K U B o) (x+s l)) ∧
      ∀ {D : Set (Fin m → ℝ)} {N₀ : SpatialRDAttractor.Network S E}
        {q : S → ℝ} {B₀ : ℝ} {f : SpatialFlow S m},
        IsOpen D → Bornology.IsBounded D → D.Nonempty → f.Admitted D N₀ q lo hi B₀ →
        let μ := domainMeasure D
        ∃ T : Set ℝ, (∀ᵐ t, t ∈ T) ∧
          ∀ a ∈ T, ∀ b ∈ T, 0 ≤ a → a ≤ b →
          let τ := volume.restrict (Ioc a b)
          ∀ l, ∀ i : ι, TestStep (Measure.pi (fun _ : ι => μ)) (τ.prod (Measure.pi (fun _ : ι => μ)))
            (fun y => g l (f.u a (y i))) (fun y => g l (f.u b (y i)))
            (fun z => fderiv ℝ (g l) (f.u z.1 (z.2 i)) (N₀.field (f.u z.1 (z.2 i))))
            (C*(∫ z, fisherSum (f.p z.1 z.2) ∂τ.prod μ)) := by
  let f := localCorrection χ N W K U B o
  obtain ⟨C,cp,bound⟩ := shiftedTensorCorrection (m := m) K lo hi c n a h t sub mem out
  choose g sm kg val using fun l => bound (s l) (sp l)
  obtain ⟨M,mpo,jet⟩ := uniformJet K 0 le_rfl c n a h sub mem out
  have data (x : S → ℝ) (xp : ∀ i, 0 < x i) : |f x| ≤ M ∧ ContDiffAt ℝ ∞ f x := by
    by_cases hx : x ∈ tsupport χ
    · have j := jet x hx (fun i _ => xp i) (t x hx) 0 0 (by simp) (by simp) (by simp) (by simp)
      exact ⟨by simpa [f] using! j.val,j.smooth.self_of_nhds⟩
    have e : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
      have q : χ y = 0 := Classical.byContradiction fun u => hy (subset_tsupport χ u)
      simp [f,localCorrection,q]
    exact ⟨by rw [e.self_of_nhds,abs_zero]; exact mpo,contDiffAt_const.congr_of_eventuallyEq e⟩
  refine ⟨C*(Fintype.card S : ℝ),M,by positivity,g,?_,?_,fun x xp l => (val l x xp).2.1,?_⟩
  · intro x xp l
    rw [(val l x xp).1]
    exact (data _ (fun i => add_pos_of_nonneg_of_pos (xp i) (sp l i))).1
  · intro x xp
    have j := (data x xp).2
    have e : Tendsto (fun l => x+s l) atTop (𝓝 x) := by simpa using! st.const_add x
    have pos : ∀ i, 0 ≤ x i := fun i => (xp i).le
    exact ⟨(j.continuousAt.tendsto.comp e).congr (fun l => (val l x pos).1.symm),
      ((j.continuousAt_fderiv (by decide)).tendsto.comp e).congr
        (fun l => (val l x pos).2.1.symm)⟩
  intro D N₀ q B₀ flow op bd ne admitted
  refine tensorOnePoint op bd ne admitted g sm kg _ ?_
  intro l x xp A ell p
  have j := (val l x xp).2.2 A ell p
  unfold rate fisherSum
  rw [neg_mul,neg_mul] at j
  linarith only [j]

end Correction
end SpatialBarrier
