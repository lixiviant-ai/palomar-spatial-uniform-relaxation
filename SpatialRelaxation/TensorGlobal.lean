module

public import SpatialRelaxation.TensorCapLimit
public import SpatialRelaxation.TensorCoefficients
public import SpatialRelaxation.TensorCellJoint
public import SpatialRelaxation.TensorPathCompact
public import SpatialRelaxation.TensorGradient
public import SpatialRelaxation.EulerWeakSquare
public import SpatialRelaxation.EulerGlobalGradient
public import SpatialRelaxation.EulerGlobalSlices
public import SpatialRelaxation.EulerApproximation

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S] {N : Network S E}
    {lo hi Z : ℝ} {q : S → ℝ} {u : (Fin n → ℝ) → S → ℝ}

set_option maxHeartbeats 1000000 in
theorem tensor_global (D : TensorCoefficients U S lo hi Z) (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (lp : 0 < lo)
    (mu : Measurable u) (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (fin : Integrable (fun x => entropy q (u x)) (domainMeasure U)) :
    let H := ∫ x, entropy q (u x) ∂domainMeasure U
    ∃ (v : ℝ × (Fin n → ℝ) → S → ℝ)
      (g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ),
      Measurable v ∧ (∀ z i, 0 ≤ v z i) ∧ (∀ i, Measurable (g i)) ∧
      (∀ i, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), SobolevGradient (domainMeasure U)
        (fun x => √(v (t,x) i)) (fun x k => g i (t,x) k)) ∧
      (∀ m : ℕ, Integrable (fun z => entropy q (v z)) (cylMeasure U m) ∧
        (∫ z, entropy q (v z) ∂cylMeasure U m) ≤ (∫ _t in Ico (0:ℝ) m, H) ∧
        ∀ i, MemLp (fun z => √(v z i)) 2 (cylMeasure U m) ∧
          ∀ k, MemLp (fun z => g i z k) 2 (cylMeasure U m) ∧
            (∫ z, (g i z k)^2 ∂cylMeasure U m) ≤ H/(4*lo)) ∧
      ∀ (m : ℕ) (A M : ℝ), 0 ≤ M →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ i : S,
    ∃ φ : (S → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ z, (∀ j, 0 ≤ z j) → φ z = (z i-A)*logCap R (1+∑ j,z j)) ∧
      (∀ z, (∀ j, 0 ≤ z j) → ∀ r, fderiv ℝ φ z r =
        r i * logCap R (1+∑ j,z j) + (z i-A) * deriv (logCap R) (1+∑ j,z j) * (∑ j,r j)) ∧
      ∀ (η : ℝ → (Fin n → ℝ) → ℝ) (a : ℝ → (Fin n → ℝ) → Fin n → ℝ) (L : ℝ),
      Continuous (Function.uncurry η) → Continuous (Function.uncurry a) →
      (∀ x, ContDiff ℝ 1 (fun t => η t x)) →
      Continuous (fun z : ℝ × (Fin n → ℝ) => deriv (fun t => η t z.2) z.1) →
      (∀ t ≥ 0, SobolevGradient (domainMeasure U) (η t) (a t)) →
      (∀ t ≥ 0, ∀ x, |η t x| ≤ M) →
      (∀ t ≥ 0, ∀ x k, |a t x k| ≤ L) →
      (∀ t ≥ 0, ∀ x, |deriv (fun r => η r x) t| ≤ L) →
      (∀ t ≥ (m:ℝ)-1, η t = 0 ∧ a t = 0) →
      |(∫ x, η 0 x * φ (u x) ∂domainMeasure U) +
        (∫ z, deriv (fun t => η t z.2) z.1 * φ (v z) ∂cylMeasure U m) +
        (∫ z, η z.1 z.2 * fderiv ℝ φ (v z) (N.field (v z)) ∂cylMeasure U m) -
        (∫ z, (∑ k, ∑ i, ∑ l, g i z l * (D.A z i k l * 2 * √(v z i) * a z.1 z.2 k *
          fderiv ℝ φ (v z) (Pi.single i 1))) - ∑ k, D.b z k * a z.1 z.2 k * φ (v z) ∂cylMeasure U m)| ≤ C/R*H := by
  intro H
  obtain ⟨W,hW⟩ := D.slabs
  obtain ⟨h,p,v,coeff,recip,ht,hh,init,mv,nv,cv⟩ :=
    tensor_approximation W op bd conn lip hq lp mu nn fin
  choose y grad weak using fun (i : S) (m : ℕ) =>
    tensor_gradient op bd conn.nonempty hq lp p ht mv nv (cv m) i
  choose g mg eq using fun i => euler_global_gradient op bd conn.nonempty (y i) (fun z => √(v z i)) (grad i)
  refine ⟨v,g,mv,nv,mg,fun i => euler_global_slices (fun z => √(v z i)) (g i) (y i) (grad i) (eq i),?_,?_⟩
  · intro m
    obtain ⟨iv,bv,lim⟩ := tensor_strong hq lp p ht mv nv (cv m)
    refine ⟨iv,bv,fun i => ⟨(lim i).2.2.1,fun k =>
      ⟨(Lp.memLp (y i m k)).ae_eq (eq i m k).symm,?_⟩⟩⟩
    have r (j) := (p j).rootField_mem hq lp i m k
    refine le_trans (le_of_eq ?_) (euler_weak_square
      (u := fun j z => (p j).rootField i z k) (fun j => (r j).1)
      (fun j => (r j).2) (y i m k) (weak i m k))
    exact integral_congr_ae ((eq i m k).mono fun _ e => congrArg (fun t : ℝ => t^2) e)
  intro m A M mp
  have mt (j) : ∃ k : ℕ, (k:ℝ)*h j = m := by
    obtain ⟨k,hk⟩ := recip j
    exact ⟨m*k,by rw [Nat.cast_mul,mul_assoc,hk,mul_one]⟩
  obtain ⟨σ,inc,caA,cb⟩ := tensor_cell_joint (fun j => (p j).tp) ht mt
    D.A D.b D.ma D.mb (D.ell m) (D.hb m)
  have ea (j k) := (hW (h j) (p j).tp k).1
  have eb (j k) := (hW (h j) (p j).tp k).2
  have ca : ∀ᵐ z ∂cylMeasure U m,
      Tendsto (fun j => ((p (σ j)).C ⌊z.1/h (σ j)⌋₊).A z.2) atTop (𝓝 (D.A z)) := by
    simp_rw [coeff,ea]
    exact caA
  have cd' : ∀ᵐ z ∂cylMeasure U m,
      Tendsto (fun j => ((p (σ j)).C ⌊z.1/h (σ j)⌋₊).b z.2) atTop (𝓝 (D.b z)) := by
    simp_rw [coeff,eb]
    exact cb
  obtain ⟨C,cp,hc⟩ := tensor_cap_limit (h := h ∘ σ) op bd (fun j => p (σ j))
    (ht.comp inc.tendsto_atTop) (fun j => hh (σ j))
    (fun x => inc.tendsto_atTop.eventually (init x)) mv
    ((cv m).mono fun _ e => e.comp inc.tendsto_atTop) D.A D.ma (D.ell m) ca D.b D.mb cd'
    (fun i => y i m) (fun i k x => (weak i m k x).comp inc.tendsto_atTop)
    (Nat.cast_nonneg m) A hq lp mp
  refine ⟨C,cp,?_⟩
  intro R hr i
  obtain ⟨φ,sm,kg,e,e1,lim⟩ := hc R hr i
  refine ⟨φ,sm,kg,e,e1,?_⟩
  intro η a L ce ca se cd hv vb ab tb stop
  have hlim := lim η a L ce ca se cd hv vb ab tb stop
  refine le_trans (le_of_eq ?_) hlim
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (eq i m))] with z hz
  simp only [hz]

end SpatialRDAttractor.Entry

