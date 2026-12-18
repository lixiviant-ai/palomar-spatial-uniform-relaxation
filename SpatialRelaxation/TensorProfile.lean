module

public import SpatialRelaxation.TensorEnergy
public import SpatialRelaxation.TensorChart
public import SpatialRelaxation.TensorStep

/- Adapted from Spatial.Part12, spatial-global-attractor (Apache-2.0).
   The diffusion may vary from sample to sample. The constants and
   smallness requirements are fixed before the trajectory. -/
@[expose] public section

open Real MeasureTheory Filter Set Topology
open scoped ContDiff
open SpatialRDAttractor.Entry (SpatialFlow Elliptic domainMeasure)
namespace SpatialBarrier.Frame.Profile

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (S : ∀ i, ScaleData n (ι i))
    {G : (Fin n → ℝ) → ℝ} {L D H M V : ℝ}
    {A U : Type*} [Fintype A] [DecidableEq A] [Fintype U] [Nonempty U]
    {m : ℕ} {E : Type*} [Fintype E] {Ω : Set (Fin m → ℝ)}
    [IsProbabilityMeasure (domainMeasure Ω)] {N : SpatialRDAttractor.Network U E}
    {q : U → ℝ} {lo hi B : ℝ}


theorem tensorProfileSample (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (k : A → Fin n)
    (hp : 0 ≤ H) (kp : ∀ i j, 0 < (S i).K j) (vp : 1 ≤ V) (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ ε : A → ℝ, (∀ i, 0 < ε i) ∧
      ∀ {B : ℝ} (f : SpatialFlow U m), f.Admitted Ω N q lo hi B →
      ∃ R : Set ℝ, (∀ᵐ t, t ∈ R) ∧
      ∀ a ∈ R, ∀ b ∈ R, 0 ≤ a → a ≤ b →
      ∀ (P : (A → U → ℝ) → Profile n ι) (δ r : ℝ), 0 < δ → δ ≤ 1 → 0 < r →
      let W := fun z => (P z).kernel S G I δ
      ContDiff ℝ 1 W → HasCompactSupport W →
      let ν := Measure.pi (fun _ : A => domainMeasure Ω)
      let τ := volume.restrict (Ioc a b)
      let μ := τ.prod ν
      let z := fun y : ℝ × (A → Fin m → ℝ) => f.u y.1 ∘ y.2
      (∀ᵐ y ∂μ, let x := z y
        ∀ i, ∀ d : U → ℝ, (∀ j, d j = lo/(2*(Fintype.card U:ℝ)) ∨ d j = hi) →
          ∀ v : U → ℝ, (∀ j, |v j| ≤ √(x i j)) →
          ∃ ρ > (0:ℝ), ∀ y : A → U → ℝ, ‖y‖ ≤ r →
            Chart S (k i) V T (ε i) ρ (fun h l => P (Function.update x i
              (x i+h • v+l • (fun j => d j*v j))-y))) →
      TestStep ν μ (fun x => W (f.u a ∘ x)) (fun x => W (f.u b ∘ x))
        (fun y => fderiv ℝ W (z y) (N.field ∘ z y))
        (K*(1+|log δ|)*(Fintype.card A : ℝ)*
          (∫ y, fisherSum (f.p y.1 y.2) ∂τ.prod (domainMeasure Ω))) := by
  obtain ⟨K,pk,ε,pe,upper⟩ := tensorConvolvedUpper (U := U) (E := E) (m := m) S g I k hp kp vp T
  refine ⟨K,pk,ε,pe,?_⟩
  intro B f hf
  obtain ⟨R,he,law⟩ := SpatialRDAttractor.Entry.tensor_energy_test A hf
  refine ⟨R,he,?_⟩
  intro a ha b hb a0 ab P δ r pd du pr W sw kw ν τ μ z chart
  let _ : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioc])
  have j := law a ha b hb a0 ab W sw kw (K*(1+|log δ|)) r pr (by
    intro ψ sm cp np mass supp
    have sub : τ.prod (domainMeasure Ω) ≤
        (volume.restrict (Ioc 0 (b+1))).prod (domainMeasure Ω) :=
      Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc a0 (by linarith)) le_rfl) le_rfl
    have ell := ae_mono sub (hf.data.ell (b+1) (by linarith))
    have all : ∀ᵐ y ∂μ, ∀ i, Elliptic lo hi (f.A y.1 (y.2 i)) :=
      ae_all_iff.mpr fun i => ((MeasurePreserving.id τ).prod
        (measurePreserving_eval (fun _ : A => domainMeasure Ω) i)).quasiMeasurePreserving.ae ell
    filter_upwards [all,chart] with y hy cy
    exact upper ψ P N lo hi (f.A y.1 ∘ y.2) (z y) (f.p y.1 ∘ y.2) δ r pd du pr.le
      hy sm cp np mass supp sw.continuous kw cy)
  have e : kernelReaction W N.field = fun x => fderiv ℝ W x (N.field ∘ x) :=
    funext fun x => reactionDirection N.field W x (sw.differentiable (by decide) x)
  dsimp only at j
  rw [e] at j
  obtain ⟨D,hD⟩ := kw.exists_bound_of_continuous sw.continuous
  have iv (t : ℝ) : Integrable (fun x => W (f.u t ∘ x)) ν := by
    have mt : Measurable (fun x : A → Fin m → ℝ => f.u t ∘ x) :=
      Measurable.of_eval fun i => hf.data.mu.comp (measurable_const.prodMk (measurable_pi_apply i))
    exact (integrable_const D).mono' (sw.continuous.measurable.comp mt).aestronglyMeasurable
      (Eventually.of_forall fun x => hD _)
  refine ⟨iv a,iv b,?_,j⟩
  let F := fun x => fderiv ℝ W x (N.field ∘ x)
  have cf : Continuous F := (sw.continuous_fderiv (by decide)).clm_apply
    (continuous_pi fun i => N.continuousField.comp (continuous_apply i))
  have kf : HasCompactSupport F := by
    apply IsCompact.of_isClosed_subset (kw.fderiv ℝ) (isClosed_tsupport _)
    refine closure_mono fun x hx e => hx ?_
    simp [F,e]
  obtain ⟨L,l⟩ := kf.exists_bound_of_continuous cf
  have mz : Measurable z := Measurable.of_eval fun i => hf.data.mu.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  exact (integrable_const L).mono' (cf.measurable.comp mz).aestronglyMeasurable
    (Eventually.of_forall fun y => l _)

end SpatialBarrier.Frame.Profile
