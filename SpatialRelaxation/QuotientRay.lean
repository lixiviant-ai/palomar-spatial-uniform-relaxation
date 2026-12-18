module

public import SpatialRelaxation.QuotientLocal
public import SpatialRelaxation.QuotientIntegral
public import SpatialRelaxation.QuotientOffset
public import SpatialRelaxation.QuotientClass
public import SpatialRelaxation.QuotientLoss

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ}

def QuotientSlice (U : Set (Fin n → ℝ)) (N : Network S E) (q : S → ℝ)
    (u : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ) : Prop :=
  (∀ᵐ z ∂domainMeasure U, ∀ i, 0 ≤ u z i) ∧
  (∀ i, SobolevGradient (domainMeasure U) (fun z => √(u z i)) (fun z k => p z k i)) ∧
  Integrable (fun z => entropy q (u z)) (domainMeasure U) ∧
  N.SameClass (fun i => ∫ z, u z i ∂domainMeasure U) q

/-- Corrected affine roots give an exact gradient energy and preserve
all conservation laws, for either minimizing block. -/
theorem NeumannBasis.quotient_ray (b : NeumannBasis U)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hd : ∀ i, 0 < d i)
    (j : b.ι) (x : S → ℝ) (unit : ∑ i, x i^2 = 1)
    (compat : b.μ j = 0 → N.meanMode q x) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ δ →
      ∃ u p, QuotientSlice U N q u p ∧ Measurable u ∧
        (∀ᵐ z ∂domainMeasure U, ∀ i, 0 < u z i) ∧
        2*a^2-K*a^3 ≤ (∫ z, entropy q (u z) ∂domainMeasure U) ∧
        (∫ z, entropy q (u z) ∂domainMeasure U) ≤ 9*a^2+K*a^3 ∧
        sliceLoss U N q d u p ≤ ENNReal.ofReal
          (2*a^2*((∑ i, x i*N.gramOp q x i)+2*b.μ j*(∑ i, d i*x i^2))+K*a^3) := by
  let _ := domainProbability op bd ne
  obtain ⟨C,δ,cp,dp,offset⟩ := quotient_offset hq.1 x (∫ z, b.e j z ∂domainMeasure U)
  obtain ⟨L,lp,e⟩ := b.bounded op bd ne lip j
  obtain ⟨K,h,kp,hp,localEst⟩ := quotient_local hq unit cp lp
  refine ⟨K,min δ h,kp,lt_min dp hp,?_⟩
  intro a ap small
  obtain ⟨r,hr,eq⟩ := offset a ap (le_min_iff.mp small).1
  let y := fun z => r + (a*b.e j z) • x
  let u := fun z i => (√(q i)+y z i)^2
  let p := fun z k i => a*x i*(b.w j).val.snd k z
  let G := ∑ i, x i*N.gramOp q x i
  have est := e.mono fun z hz => localEst a (b.e j z) r ap (le_min_iff.mp small).2 hz hr
  have pos : ∀ᵐ z ∂domainMeasure U, ∀ i, 0 < u z i :=
    est.mono fun _ hz i => sq_pos_of_pos (hz.1 i)
  have nn := pos.mono fun _ hz i => (hz i).le
  have mu : Measurable u := by
    have me := (Lp.stronglyMeasurable (b.e j)).measurable
    apply Measurable.of_eval
    intro i
    simp only [u,y,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have grad (i) : SobolevGradient (domainMeasure U) (fun z => √(u z i))
      (fun z k => p z k i) := by
    have id (z) : √(q i)+y z i = (√(q i)+r i)+a*x i*b.e j z := by
      simp only [y,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    unfold u
    simp_rw [id]
    apply b.quotient_gradient op bd ne
    filter_upwards [est] with z hz
    rw [← id]
    exact hz.1 i
  obtain ⟨ie,lower,upper⟩ := b.quotient_bounds j a (K*a^3) hq.1 u mu nn
    (est.mono fun _ hz => ⟨hz.2.1,hz.2.2.1⟩)
  refine ⟨u,p,⟨nn,grad,ie,b.offset_class op bd ne hq j x compat a r eq⟩,mu,pos,lower,upper,?_⟩
  obtain ⟨ir,integ⟩ := b.quotient_integral j a (2*G) (K*a^3)
  have gn : 0 ≤ G := N.gramOp_nonneg hq x
  have loss := diagonal_loss_upper N q u p d (fun i k => (grad i).2.1 k) hd ir
    (Filter.Eventually.of_forall fun _ => by positivity)
    (est.mono fun z hz => by rw [mul_right_comm 2 G]; exact hz.2.2.2)
  rw [integ] at loss
  change sliceLoss U N q d u p ≤ ENNReal.ofReal (2*G*a^2+K*a^3+4*gradEnergy U d p) at loss
  unfold p at loss
  rw [b.affine_energy] at loss
  refine loss.trans (ENNReal.ofReal_le_ofReal ?_)
  unfold G
  exact le_of_eq (by ring)

end SpatialRDAttractor.Entry

