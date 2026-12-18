module

public import SpatialRelaxation.TensorReady
public import SpatialRelaxation.TensorStrip

/- Adapted from Spatial.Part12, EntryChart (Apache-2.0). -/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile
open SpatialRDAttractor.Entry (SpatialFlow domainMeasure)
namespace SpatialBarrier.Entry

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (D : ∀ i, ScaleData n (ι i))
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M V : ℝ}
    {Y S : Type*} [Fintype Y] [DecidableEq Y] [Fintype S] [Nonempty S]
    {m : ℕ} {E : Type*} [Fintype E] {Ω : Set (Fin m → ℝ)}
    [IsProbabilityMeasure (domainMeasure Ω)] {N : SpatialRDAttractor.Network S E}
    {q : S → ℝ} {lo hi B : ℝ}

/-- The error constant is uniform in the solution, the cap and the
shift. Only the exceptional times depend on the solution. -/
theorem tensorUniformSteps
    (g : ValidPrice G L D₀ H M) (gz : G 0 = 0) (I : Finset (Fin n)) (k : Y → Fin n)
    (base : Fin n) (hp : 0 ≤ H) (kp : ∀ i j, 0 < (D i).K j) (vp : 1 ≤ V) (T : ℝ) :
    ∃ C ≥ (0:ℝ), ∃ e : Y → ℝ, (∀ i, 0 < e i) ∧ ∃ η > (0:ℝ),
    ∀ {B : ℝ} (f : SpatialFlow S m), f.Admitted Ω N q lo hi B →
    ∃ R : Set ℝ, (∀ᵐ t, t ∈ R) ∧
      ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
      ∀ Q, (∀ d : S → ℝ, (∀ i, d i = lo/(2*(Fintype.card S:ℝ)) ∨ d i = hi) →
        ChartReady D d k V T e η Q) →
      let W := fun z => (Q z).kernel D G I δ
      let ν := Measure.pi (fun _ : Y => domainMeasure Ω)
      (∀ x : Y → S → ℝ, (∀ i j, 0 < x i j) → |W x| ≤ 1*(14+|log δ|)) ∧
      ∀ l ∈ R, ∀ r ∈ R, 0 ≤ l → l ≤ r →
      (∀ᵐ y ∂domainMeasure Ω, ∀ i, 0 < f.u l y i) →
      (∀ᵐ y ∂domainMeasure Ω, ∀ i, 0 < f.u r y i) →
      (∀ᵐ z ∂(volume.restrict (Ioc l r)).prod ν, ∀ i j, 0 < f.u z.1 (z.2 i) j) →
      TestStep ν ((volume.restrict (Ioc l r)).prod ν)
        (fun x => W (f.u l ∘ x)) (fun x => W (f.u r ∘ x))
        (fun z => fderiv ℝ W (f.u z.1 ∘ z.2) (N.field ∘ f.u z.1 ∘ z.2))
        (C*(1+|log δ|)*(Fintype.card Y : ℝ) *
          ∫ z, fisherSum (f.p z.1 z.2) ∂(volume.restrict (Ioc l r)).prod (domainMeasure Ω)) := by
  obtain ⟨C,c,e,pe,η,pη,steps⟩ := tensorStripSample (Ω := Ω) (N := N) (q := q)
    (lo := lo) (hi := hi) D g I k base hp kp vp T
  obtain ⟨z,pz,endp⟩ := endpointBound D g gz I base hp kp
  refine ⟨C,c,e,pe,min η z,lt_min pη pz,?_⟩
  intro B f hf
  obtain ⟨R,hr,law⟩ := steps f hf
  refine ⟨R,hr,?_⟩
  intro δ pd du Q ready W ν
  obtain ⟨r,t,pr,pt,rt,compact,fields,bound,chart⟩ := corner_charts D _ _ k V T e _ Q ready
  constructor
  · intro x p
    refine endp _ _ _ pd du (bound x p) ?_
    intro ne
    have v : strip t x := fun i j => (neg_neg_of_pos pt).trans (p i j)
    obtain ⟨_,v,a,b,l,w⟩ := fields x (subset_tsupport _ ne) v
    exact ⟨⟨fun i => (v.xp i).le,fun i j => (v.bp i j).le,fun i j => (v.wp i j).le,a,b,l⟩,
      w.trans_le (min_le_right _ _)⟩
  intro a ha b hb pa ab left right pos
  have atTime (v) (p : ∀ᵐ y ∂domainMeasure Ω, ∀ i, 0 < f.u v y i) :
      ∀ᵐ x ∂ν, ∀ i j, 0 ≤ f.u v (x i) j :=
    eventually_all.mpr fun i =>
      (measurePreserving_eval (fun _ : Y => domainMeasure Ω) i).quasiMeasurePreserving.ae
        (p.mono fun _ m j => (m j).le)
  refine law a ha b hb pa ab Q δ r t pd du pr pt rt compact ?_
    (atTime _ left) (atTime _ right) (pos.mono fun _ m i j => (m i j).le)
    (pos.mono fun _ m => chart _ m)
  intro x hx tx
  obtain ⟨u,v,w,b,c,m⟩ := fields x hx tx
  exact ⟨u,v,w,b,c,m.trans_le (min_le_left _ _)⟩

end SpatialBarrier.Entry
