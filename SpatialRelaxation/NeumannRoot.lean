module

public import SpatialRelaxation.NeumannPower
public import SpatialRelaxation.NeumannEntropyIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations

@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace SpatialRDAttractor.Entry

theorem SobolevGradient.sub_const {K : Type*} [Fintype K] [DecidableEq K]
    {μ : Measure (K → ℝ)} [IsFiniteMeasure μ] {v : (K → ℝ) → ℝ}
    {p : (K → ℝ) → K → ℝ} (h : SobolevGradient μ v p) (c : ℝ) :
    SobolevGradient μ (fun x => v x-c) p := by
  obtain ⟨mv,mp,f,sm,mf,mg,lv,lg⟩ := h
  have e (j x i) : coordGradient (fun y => f j y-c) x i = coordGradient (f j) x i := by
    rw [coordGradient,fderiv_sub_const]
    rfl
  refine ⟨mv.sub (memLp_const c),mp,fun j x => f j x-c,fun j => (sm j).sub contDiff_const,
    fun j => (mf j).sub (memLp_const c),?_,?_,?_⟩
  · simpa only [e] using mg
  · simpa only [sub_sub_sub_cancel_right] using lv
  · simpa only [e] using lg

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S] {q : S → ℝ}

theorem root_mass [IsFiniteMeasure (domainMeasure U)] {u : (Fin n → ℝ) → S → ℝ}
    {p : (Fin n → ℝ) → Fin n → S → ℝ} (hq : ∀ i, 0 < q i)
    (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (grad : ∀ i, SobolevGradient (domainMeasure U) (fun x => √(u x i)) (fun x k => p x k i))
    (ie : Integrable (fun x => entropy q (u x)) (domainMeasure U)) :
    let z := fun x i => √(u x i) - √(q i)
    (∀ i, SobolevGradient (domainMeasure U) (fun x => z x i) (fun x k => p x k i)) ∧
    (∀ i, MemLp (fun x => z x i) 2 (domainMeasure U)) ∧
    (∫ x, ∑ i, (z x i)^2 ∂domainMeasure U) ≤ ∫ x, entropy q (u x) ∂domainMeasure U := by
  intro z
  have g (i) := (grad i).sub_const (√(q i))
  refine ⟨g,fun i => (g i).1,integral_mono_ae
    (integrable_finsetSum _ fun i _ => (g i).1.integrable_sq) ie ?_⟩
  filter_upwards [nn] with x hx
  exact Finset.sum_le_sum fun i _ => root_rel (hx i) (hq i)

/-- An entropy budget and a comparable diffusion budget imply a
higher moment estimate for all centered square roots together. -/
theorem root_gain (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : ∀ i, 0 < q i) {d : S → ℝ} {lo : ℝ} (hl : 0 < lo)
    (hd : ∀ i, lo ≤ d i) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ),
      (∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i) →
      (∀ i, SobolevGradient (domainMeasure U) (fun x => √(u x i)) (fun x k => p x k i)) →
      Integrable (fun x => entropy q (u x)) (domainMeasure U) →
      let E := ∫ x, entropy q (u x) ∂domainMeasure U
      let z := fun x i => √(u x i) - √(q i)
      (∑ i, d i * (∫ x, ∑ k, (p x k i)^2 ∂domainMeasure U)) ≤ A*E →
      Integrable (fun x => ∑ i, |z x i| ^ gainPower n) (domainMeasure U) ∧
      (∫ x, ∑ i, |z x i| ^ gainPower n ∂domainMeasure U) ≤ C * E ^ (1+1/(2*((n:ℝ)+1))) := by
  let _ := domainProbability op bd ne
  obtain ⟨C,cp,b⟩ := vector_gain op bd ne lip hl hd A
  refine ⟨C,cp,?_⟩
  intro u p nn grad ie E z budget
  obtain ⟨g,_,mass⟩ := root_mass hq nn grad ie
  have ep : 0 ≤ E := (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).trans mass
  exact b z p g E ep mass budget

end SpatialRDAttractor.Entry
