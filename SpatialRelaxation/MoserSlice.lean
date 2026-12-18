module

public import SpatialRelaxation.MoserRate
public import SpatialRelaxation.NeumannNashForm
public import SpatialRelaxation.NeumannChain

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {R lo : ℝ}

noncomputable def powerMass (U : Set (Fin n → ℝ)) (q : S → ℝ)
    (u : (Fin n → ℝ) → S → ℝ) (m : ℕ) :=
  ∑ i, ∫ x, |u x i-q i|^m ∂domainMeasure U

theorem powerMass_nonneg (U : Set (Fin n → ℝ)) (q : S → ℝ)
    (u : (Fin n → ℝ) → S → ℝ) (m : ℕ) : 0 ≤ powerMass U q u m :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

private theorem mass_square (a : S → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i, (a i)^2) ≤ (∑ i, a i)^2 := by
  rw [sq,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := a) (fun j _ => ha j) (Finset.mem_univ i)) (ha i)

/-- The same integrated gradient cost appears with opposite signs in
the spatial estimate and in the moment differential inequality. -/
theorem PowerTests.slice {φ : S → ℕ → (S → ℝ) → ℝ} (tests : PowerTests q R φ)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (rp : 0 < R)
    (hl : 0 < lo) (hd : ∀ i, lo ≤ d i) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ (m : ℕ), 0 < m →
      ∀ (u : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ),
      (∀ᵐ x ∂domainMeasure U, ‖u x‖ ≤ R) →
      (∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i) →
      (∀ i, SobolevGradient (domainMeasure U) (fun x => √(u x i)) (fun x k => p x k i)) →
      (∀ i, Integrable (fun x => rate N (φ i (2*m)) (u x) (p x) (spatialDiagonal n d))
        (domainMeasure U)) →
      ∃ G : ℝ, 0 ≤ G ∧
        (∑ i, ∫ x, rate N (φ i (2*m)) (u x) (p x) (spatialDiagonal n d) ∂domainMeasure U) ≤
          C*m*powerMass U q u (2*m)-lo*G ∧
        ∀ s : ℝ, 0 < s → s ≤ 1/2 →
          powerMass U q u (2*m) ≤ A*(s^2*G+((s^n)⁻¹)^2*(powerMass U q u m)^2) := by
  let _ := domainProbability op bd ne
  obtain ⟨A,ap,nash⟩ := form_nash op bd ne lip
  obtain ⟨C,cp,rateEst⟩ := tests.rate_bound hq rp hl hd n
  refine ⟨A,C,ap,cp,?_⟩
  intro m mp u p bound nn grad ir
  let v := fun i x => φ i m (u x)
  let g := fun i x k => fderiv ℝ (φ i m) (u x) (gradient (u x) (p x) k)
  let F := fun i x => ∑ k, (g i x k)^2
  let G := ∑ i, ∫ x, F i x ∂domainMeasure U
  have sob (i) : SobolevGradient (domainMeasure U) (v i) (g i) :=
    concentration_chain nn grad (tests i m).1 (tests i m).2.1
  have ig (i) : Integrable (F i) (domainMeasure U) :=
    integrable_finsetSum _ fun k _ => ((sob i).2.1 k).integrable_sq
  have ev (i) : ∀ᵐ x ∂domainMeasure U, v i x = (u x i-q i)^m :=
    bound.mono fun x hx => ((tests i m).2.2 _ hx).1.eq_of_nhds
  have eq (i) : ∀ᵐ x ∂domainMeasure U, (v i x)^2 = |u x i-q i|^(2*m) := by
    filter_upwards [ev i] with x ex
    rw [ex,Nat.mul_comm 2 m,pow_mul,← abs_pow,sq_abs]
  have mass : powerMass U q u (2*m) = ∑ i, ∫ x, (v i x)^2 ∂domainMeasure U :=
    Finset.sum_congr rfl fun i _ => (integral_congr_ae (eq i)).symm
  rw [mass]
  refine ⟨G,Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _,?_,?_⟩
  · have iz (i) := (sob i).1.integrable_sq
    have im := integrable_finsetSum Finset.univ (fun i _ => iz i)
    have iF := integrable_finsetSum Finset.univ (fun i _ => ig i)
    unfold G
    rw [← integral_finsetSum _ (fun i _ => ir i),← integral_finsetSum _ (fun i _ => iz i),
      ← integral_finsetSum _ (fun i _ => ig i),← integral_const_mul,← integral_const_mul,
      ← integral_sub (im.const_mul _) (iF.const_mul _)]
    refine integral_mono_ae (integrable_finsetSum _ (fun i _ => ir i))
      ((im.const_mul _).sub (iF.const_mul _)) ?_
    filter_upwards [bound,ae_all_iff.mpr ev] with x hx ex
    have a := rateEst m mp _ hx (p x)
    simpa only [Pi.sub_apply,F,g,ex,Nat.mul_comm 2 m,pow_mul] using a
  intro s sp su
  let L := fun i => ∫ x, |v i x| ∂domainMeasure U
  have sum : (∑ i, L i) = powerMass U q u m := by
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
    filter_upwards [ev i] with x ex
    rw [ex,abs_pow]
  rw [← sum]
  have le := mass_square L (fun _ => integral_nonneg fun _ => abs_nonneg _)
  refine le_trans (b := A*(s^2*G+((s^n)⁻¹)^2*(∑ i, (L i)^2))) ?_ (by gcongr)
  unfold G
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => nash s sp su _ _ (sob i)

end SpatialRDAttractor.Entry

