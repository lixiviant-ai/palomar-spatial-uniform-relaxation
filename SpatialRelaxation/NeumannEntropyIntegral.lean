module

public import SpatialRelaxation.NeumannEntropy
public import SpatialRelaxation.NeumannSobolev
public import SpatialRelaxation.EntropyEndpoint

@[expose] public section

open MeasureTheory Set Real

namespace SpatialRDAttractor.Entry

/-- Integrated sharp quadratic comparison in the centered square-root
variables. All constants precede the choice of profile and measure. -/
theorem entropy_gain {S : Type*} [Fintype S] (n : ℕ) {q : S → ℝ} (hq : ∀ i, 0 < q i) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X} (u z : X → S → ℝ),
      (∀ᵐ x ∂μ, ∀ i, 0 ≤ u x i) → (∀ᵐ x ∂μ, ∀ i, z x i = √(u x i) - √(q i)) →
      (∀ i, MemLp (fun x => z x i) 2 μ) →
      Integrable (fun x => ∑ i, |z x i| ^ gainPower n) μ →
      Integrable (fun x => entropy q (u x)) μ ∧
      (∫ x, ∑ i, (z x i)^2 ∂μ) ≤ (∫ x, entropy q (u x) ∂μ) ∧
      (∫ x, entropy q (u x) ∂μ) ≤ 2*(∫ x, ∑ i, (z x i)^2 ∂μ) +
        C*(∫ x, ∑ i, |z x i| ^ gainPower n ∂μ) := by
  have hp : 0 < 1/((n:ℝ)+1) := by positivity
  have hu : 1/((n:ℝ)+1) ≤ 1 := div_le_self zero_le_one (by simp)
  choose A ap bound using fun i => rel_quadratic_upper (hq i) hp hu
  let C := (∑ i, A i)+1
  have cp : 0 < C := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => (ap i).le) one_pos
  have ac (i) : A i ≤ C :=
    (Finset.single_le_sum (f := A) (fun k _ => (ap k).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)
  refine ⟨C,cp,?_⟩
  intro X _ μ u z nn eq mz ip
  have mu : AEMeasurable u μ := by
    refine aemeasurable_pi_iff.mpr fun i => ?_
    have a := ((mz i).aestronglyMeasurable.aemeasurable.add
      (aemeasurable_const (b := √(q i)))).pow_const (2:ℕ)
    apply a.congr
    filter_upwards [nn,eq] with x hx ex
    change (z x i + √(q i))^2 = u x i
    rw [ex,sub_add_cancel,sq_sqrt (hx i)]
  have me := ((continuous_entropy hq).measurable.comp_aemeasurable mu).aestronglyMeasurable
  have iz : Integrable (fun x => ∑ i, (z x i)^2) μ :=
    integrable_finsetSum _ fun i _ => (mz i).integrable_sq
  have lower : ∀ᵐ x ∂μ, (∑ i, (z x i)^2) ≤ entropy q (u x) := by
    filter_upwards [nn,eq] with x hx ex
    exact Finset.sum_le_sum fun i _ => by rw [ex]; exact root_rel (hx i) (hq i)
  have upper : ∀ᵐ x ∂μ, entropy q (u x) ≤
      2*(∑ i, (z x i)^2) + C*(∑ i, |z x i| ^ gainPower n) := by
    filter_upwards [nn,eq] with x hx ex
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [ex]
    exact (bound i _ (hx i)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (ac i) (rpow_nonneg (abs_nonneg _) _)))
  have major := (iz.const_mul 2).add (ip.const_mul C)
  have ie : Integrable (fun x => entropy q (u x)) μ := by
    refine major.mono' me ?_
    filter_upwards [lower,upper] with x lo hi
    have p : 0 ≤ entropy q (u x) :=
      (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans lo
    rwa [Real.norm_eq_abs,abs_of_nonneg p]
  refine ⟨ie,integral_mono_ae iz ie lower,?_⟩
  rw [← integral_const_mul,← integral_const_mul,← integral_add (iz.const_mul 2) (ip.const_mul C)]
  exact integral_mono_ae ie major upper

end SpatialRDAttractor.Entry
