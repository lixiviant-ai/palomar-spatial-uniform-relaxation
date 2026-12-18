module

public import SpatialRelaxation.TensorProfile
public import SpatialRelaxation.SelectorGuard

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


theorem tensorStripSample (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (k : A → Fin n) (base : Fin n)
    (hp : 0 ≤ H) (kp : ∀ i j, 0 < (S i).K j) (vp : 1 ≤ V) (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ ε : A → ℝ, (∀ i, 0 < ε i) ∧
      ∃ η > (0:ℝ), ∀ {B : ℝ} (f : SpatialFlow U m), f.Admitted Ω N q lo hi B →
      ∃ R : Set ℝ, (∀ᵐ t, t ∈ R) ∧
      ∀ a ∈ R, ∀ b ∈ R, 0 ≤ a → a ≤ b →
      ∀ (P : (A → U → ℝ) → Profile n ι) (δ r t : ℝ), 0 < δ → δ ≤ 1 → 0 < r → 0 < t → r ≤ t/8 →
      let W := fun z => (P z).kernel S G I δ
      HasCompactSupport (fun x => (P x).χ) →
      (∀ x ∈ tsupport (fun y => (P y).χ), strip t x → SmoothFields P x ∧ (P x).Positive ∧
        (∀ i j, (P x).w i j ≤ (S i).w j) ∧ (∀ i, 0 ≤ (P x).p i) ∧
        (∑ i, (P x).p i) = 1 ∧ (P x).total < η) →
      let ν := Measure.pi (fun _ : A => domainMeasure Ω)
      let τ := volume.restrict (Ioc a b)
      let μ := τ.prod ν
      let z := fun y : ℝ × (A → Fin m → ℝ) => f.u y.1 ∘ y.2
      (∀ᵐ x ∂ν, ∀ i j, 0 ≤ f.u a (x i) j) →
      (∀ᵐ x ∂ν, ∀ i j, 0 ≤ f.u b (x i) j) →
      (∀ᵐ y ∂μ, ∀ i j, 0 ≤ z y i j) →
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
  obtain ⟨K,pk,ε,pe,steps⟩ := tensorProfileSample (Ω := Ω) (N := N) (q := q)
    (lo := lo) (hi := hi) S g I k hp kp vp T
  obtain ⟨η,hη,sm⟩ := guardedKernel (A := A) (U := U) S g I base hp kp
  refine ⟨K,pk,ε,pe,η,hη,?_⟩
  intro B f hf
  obtain ⟨R,he,law⟩ := steps f hf
  refine ⟨R,he,?_⟩
  intro a ha b hb a0 ab P δ r t pd du pr tp tr W compact fields ν τ μ z left right pos chart
  obtain ⟨cs,ck⟩ := sm P t δ tp pd compact fields
  let Q := guarded P t
  let W' := fun x => (Q x).kernel S G I δ
  have near (x : A → U → ℝ) (xp : ∀ i j, 0 ≤ x i j) : W' =ᶠ[𝓝 x] W :=
    (guardedNear P tp xp).mono fun _ e => congrArg (fun B => Profile.kernel S G I δ B) e
  have p' := law a ha b hb a0 ab Q δ r pd du pr cs ck
  have test : TestStep ν μ (fun x => W' (f.u a ∘ x)) (fun x => W' (f.u b ∘ x))
      (fun y => fderiv ℝ W' (z y) (N.field ∘ z y))
      (K*(1+|log δ|)*(Fintype.card A : ℝ)*
        (∫ y, fisherSum (f.p y.1 y.2) ∂τ.prod (domainMeasure Ω))) := by
    apply p'
    filter_upwards [chart,pos] with y h b x i d corner v hv
    let L := fun (l w : ℝ) => Function.update (z y) i
      (z y i+l • v+w • (fun j => d j*v j))
    have c : Continuous (fun a : ℝ × ℝ => L a.1 a.2) := by
      unfold L
      fun_prop
    have a : ∀ i j, 0 ≤ L 0 0 i j := by simpa [L] using! b
    exact guardedRectangle L c a tp tr (h i d corner v hv)
  have al : (fun x => W' (f.u a ∘ x)) =ᵐ[ν] (fun x => W (f.u a ∘ x)) :=
    left.mono fun _ h => (near _ h).self_of_nhds
  have ar : (fun x => W' (f.u b ∘ x)) =ᵐ[ν] (fun x => W (f.u b ∘ x)) :=
    right.mono fun _ h => (near _ h).self_of_nhds
  have rate : (fun y => fderiv ℝ W' (z y) (N.field ∘ z y)) =ᵐ[μ]
      (fun y => fderiv ℝ W (z y) (N.field ∘ z y)) :=
    pos.mono fun y h => DFunLike.congr_fun (near _ h).fderiv_eq _
  refine ⟨test.left.congr al,test.right.congr ar,test.rate.congr rate,?_⟩
  rw [← integral_congr_ae al,← integral_congr_ae ar,← integral_congr_ae rate]
  exact test.bound

end SpatialBarrier.Frame.Profile
