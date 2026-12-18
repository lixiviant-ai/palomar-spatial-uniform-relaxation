module

public import SpatialRelaxation.EulerCapLimit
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
    {lo : ℝ} {q d : S → ℝ} {u : (Fin n → ℝ) → S → ℝ}

set_option maxHeartbeats 1000000 in
theorem euler_global (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (lp : 0 < lo) (hd : ∀ i, lo ≤ d i)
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
            (∫ z, (g i z k)^2 ∂cylMeasure U m) ≤ H/(4*d i)) ∧
      ∀ (m : ℕ) (A D M : ℝ), (∀ i, d i ≤ D) → 0 ≤ M →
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
        (∫ z, ∑ k, ∑ i, g i z k * (d i * 2 * √(v z i) * a z.1 z.2 k *
          fderiv ℝ φ (v z) (Pi.single i 1)) ∂cylMeasure U m)| ≤ C/R*H := by
  intro H
  obtain ⟨h,p,v,ht,hh,init,mv,nv,cv⟩ := euler_approximation op bd conn lip hq lp hd mu nn fin
  have dp (i) := lp.trans_le (hd i)
  choose y grad weak using fun (i : S) (m : ℕ) =>
    euler_gradient op bd conn.nonempty hq dp p ht mv nv (cv m) i
  choose g mg eq using fun i => euler_global_gradient op bd conn.nonempty (y i) (fun z => √(v z i)) (grad i)
  refine ⟨v,g,mv,nv,mg,fun i => euler_global_slices (fun z => √(v z i)) (g i) (y i) (grad i) (eq i),?_,?_⟩
  · intro m
    obtain ⟨iv,bv,lim⟩ := euler_strong hq dp p ht mv nv (cv m)
    refine ⟨iv,bv,fun i => ⟨(lim i).2.2.1,fun k =>
      ⟨(Lp.memLp (y i m k)).ae_eq (eq i m k).symm,?_⟩⟩⟩
    have r (j) := (p j).rootField_mem hq dp i m k
    refine le_trans (le_of_eq ?_) (euler_weak_square
      (u := fun j z => (p j).rootField i z k) (fun j => (r j).1)
      (fun j => (r j).2) (y i m k) (weak i m k))
    exact integral_congr_ae ((eq i m k).mono fun _ e => congrArg (fun t : ℝ => t^2) e)
  intro m A D M db mp
  obtain ⟨C,cp,hc⟩ := euler_cap_limit op bd p ht hh init mv (cv m)
    (fun i => y i m) (fun i => weak i m) (Nat.cast_nonneg m) A hq lp hd db mp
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
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [hz i k]

end SpatialRDAttractor.Entry
