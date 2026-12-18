module

public import SpatialRelaxation.NeumannStatic
public import SpatialRelaxation.NeumannDynamics
public import SpatialRelaxation.NeumannExterior
public import SpatialRelaxation.NeumannBlock
public import SpatialRelaxation.NeumannReplace
public import SpatialRelaxation.NeumannLarge

@[expose] public section
open MeasureTheory Real
namespace SpatialRDAttractor.Entry.NeumannBasis

variable {n : ℕ} {U : Set (Fin n → ℝ)} (b : NeumannBasis U)
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {q d : S → ℝ}
    {lo M r : ℝ}

/-- Exterior estimate in the cutoff variables. No sign of the difference
between entropy and the retained energy is assumed. -/
theorem cutoff_gap (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hd : ∀ i, lo ≤ d i) (rp : 0 < r) (mp : 0 < M)
    (s : Finset b.ι) (hz : b.zero ∈ s)
    (high : ∀ j ∉ s, ∀ i, r ≤ b.μ j * d i) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ)
      (Y : b.ι → S → ℝ),
      (∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i) →
      (∀ i, SobolevGradient (domainMeasure U) (fun x => √(u x i)) (fun x k => p x k i)) →
      Integrable (fun x => entropy q (u x)) (domainMeasure U) →
      N.SameClass (fun i => ∫ x, u x i ∂domainMeasure U) q →
      (∀ j ∈ s, CoefficientControl N b j q M u (Y j)) →
      let H := ∫ x, entropy q (u x) ∂domainMeasure U
      H ≤ 1 → ENNReal.ofReal (2*r*(H - (∑ j ∈ s, ∑ i, Y j i^2)/2) -
        (∑ j ∈ s, ∑ i, Y j i * blockAction N q d (b.μ j) (Y j) i) - C*H^rootOrder n) ≤
        sliceLoss U N q d u p := by
  let _ := domainProbability op bd ne
  let B := fun j => blockMap N q d (b.μ j)
  obtain ⟨A,_,large⟩ := neumann_large B s r mp
  obtain ⟨K,kp,rep⟩ := quadratic_replace B s r mp n
  obtain ⟨D,dp,est⟩ := quadratic_estimates op bd ne lip hq hl A
  let W := ∑ i, (1/(2*√(q i)))^2
  have wp : 0 ≤ W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let C := (2*r+1)*D+4*r*W+K
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro u p Y nn grad ie cls ctl H hu
  let z := fun x i => √(u x i) - √(q i)
  let Z := ∫ x, ∑ i, (z x i)^2 ∂domainMeasure U
  let m := fun j => b.coordinateMap N q j (fun i => ∫ x, b.e j x * z x i ∂domainMeasure U)
  obtain ⟨gz,_,mass⟩ := root_mass hq.1 nn grad ie
  have zp : 0 ≤ Z := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 ≤ H := zp.trans mass
  have size : ∀ j ∈ s, ∀ i, |Y j i| ≤ M*√H := fun j hj i => (ctl j hj i).1
  by_cases low : gradEnergy U d p ≤ A*H
  · have err : ∀ j ∈ s, ∀ i, |Y j i-2*m j i| ≤ M*H := by
      intro j hj i
      have h := (ctl j hj i).2.1
      rw [show (fun k => 2*(∫ x, b.e j x * (√(u x k)-√(q k)) ∂domainMeasure U)) =
        (2:ℝ) • (fun k => ∫ x, b.e j x * z x k ∂domainMeasure U) by rfl, map_smul] at h
      exact h
    have sub := rep H hp hu Y m size err
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at sub
    obtain ⟨eh,loss⟩ := est d hd u p nn grad ie low
    have quad := b.exterior_energy rp.le s hz hq (fun i => hl.trans_le (hd i)) high
      (z := z) nn (ae_of_all _ fun _ _ => rfl) gz cls
    have corr : Z^2 ≤ H^rootOrder n :=
      (pow_le_pow_left₀ zp mass 2).trans (rootOrder_square hp hu)
    have rem := mul_le_mul_of_nonneg_left corr (show 0 ≤ 4*r*W by positivity)
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) loss
    dsimp only [C,W,Z,H,m,z,B,blockMap,LinearMap.coe_mk,AddHom.coe_mk,gradEnergy] at sub rem quad eh ⊢
    linarith only [sub,quad,rem,mul_le_mul_of_nonneg_left eh (show 0 ≤ 2*r by positivity)]
  have a := large H Y hp size
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at a
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (diagonal_loss_diffusion N q u p d (ν := domainMeasure U) (fun i => (grad i).2.1))
  change _ ≤ 4*gradEnergy U d p
  refine (sub_le_self _ (mul_nonneg cp.le (Real.rpow_nonneg hp _))).trans ?_
  dsimp only [B,blockMap,LinearMap.coe_mk,AddHom.coe_mk] at a
  linarith only [a,low]

end SpatialRDAttractor.Entry.NeumannBasis

