module

public import SpatialRelaxation.NeumannProduction
public import SpatialRelaxation.NeumannRoot
public import SpatialRelaxation.NeumannLoss
public import SpatialRelaxation.NeumannEntropyIntegral

@[expose] public section
open MeasureTheory Real
open scoped ENNReal
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {q : S → ℝ} {lo : ℝ}

noncomputable def rootOrder (n : ℕ) : ℝ := 1+1/(2*((n:ℝ)+1))

noncomputable def gradEnergy (U : Set (Fin n → ℝ)) (d : S → ℝ)
    (p : (Fin n → ℝ) → Fin n → S → ℝ) :=
  ∑ i, d i * (∫ x, ∑ k, (p x k i)^2 ∂domainMeasure U)

noncomputable def sliceLoss (U : Set (Fin n → ℝ)) (N : Network S E) (q d : S → ℝ)
    (u : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ) :=
  ∫⁻ x, totalLoss N q (u x) (p x) (spatialDiagonal n d) ∂domainMeasure U

/-- Uniform quadratic estimates on the small-gradient branch. Using the
ellipticity floor in the Sobolev gain makes the constant independent of d. -/
theorem quadratic_estimates (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hl : 0 < lo) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : S → ℝ, (∀ i, lo ≤ d i) →
      ∀ (u : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ),
      (∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i) →
      (∀ i, SobolevGradient (domainMeasure U) (fun x => √(u x i)) (fun x k => p x k i)) →
      Integrable (fun x => entropy q (u x)) (domainMeasure U) →
      let H := ∫ x, entropy q (u x) ∂domainMeasure U
      let z := fun x i => √(u x i) - √(q i)
      gradEnergy U d p ≤ A*H →
      H ≤ 2*(∫ x, ∑ i, (z x i)^2 ∂domainMeasure U) + C*H^rootOrder n ∧
      ENNReal.ofReal (4*gradEnergy U d p +
        2*(∫ x, ∑ i, z x i*N.gramOp q (z x) i ∂domainMeasure U) - C*H^rootOrder n) ≤
        sliceLoss U N q d u p := by
  let _ := domainProbability op bd ne
  obtain ⟨M,mp,gain⟩ := root_gain op bd ne lip hq.1 (d := fun _ => lo) hl (fun _ => le_rfl) A
  obtain ⟨P,pp,prod⟩ := production_gain n hq
  obtain ⟨L,lp,ent⟩ := entropy_gain n hq.1
  refine ⟨(L+P)*M,by positivity,?_⟩
  intro d hd u p nn grad ie H z low
  obtain ⟨_,mz,mass⟩ := root_mass hq.1 nn grad ie
  have hp : 0 ≤ H := (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans mass
  have le : gradEnergy U (fun _ => lo) p ≤ gradEnergy U d p :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hd i)
      (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨ig,ub⟩ := gain u p nn grad ie (le.trans low)
  have he := (ent u z nn (ae_of_all _ fun _ _ => rfl) mz ig).2.2
  let R := fun x => ∑ i, |z x i| ^ gainPower n
  have bound (c : ℝ) (hc : 0 ≤ c) (lc : c ≤ L+P) :
      c*(∫ x, R x ∂domainMeasure U) ≤ (L+P)*M*H^rootOrder n := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ub hc).trans (mul_le_mul_of_nonneg_right lc (by positivity))
  refine ⟨he.trans (add_le_add le_rfl (bound L lp.le (by linarith))),?_⟩
  have gm := gram_integrable N q z mz
  have loss := diagonal_loss N q u p d (fun i => (grad i).2.1)
    ((gm.const_mul 2).sub (ig.const_mul P))
    (nn.mono fun x hx => prod (u x) (z x) hx (fun _ => rfl))
  rw [integral_sub' (gm.const_mul 2) (ig.const_mul P),integral_const_mul,integral_const_mul] at loss
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) loss
  have e := bound P pp.le (by linarith)
  unfold gradEnergy
  unfold R at e
  linarith only [e]

end SpatialRDAttractor.Entry

