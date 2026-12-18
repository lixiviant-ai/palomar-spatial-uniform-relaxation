module

public import SpatialRelaxation.RellichPatch
public import SpatialRelaxation.WindowStar
public import SpatialRelaxation.RellichInclusion

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}

private theorem pair_bound {u v w : (Fin n → ℝ) → ℝ}
    (i : IntegrableOn u U volume) (k : IntegrableOn v U volume)
    (wp : ∀ x, 0 ≤ w x) (hw : ∀ x, w x ≤ 2*u x + 2*v x)
    {B : ℝ} (hu : (∫ x in U, u x) ≤ B) (hv : (∫ x in U, v x) ≤ B) :
    (∫ x in U, w x) ≤ 4*B := by
  have e : (∫ x in U, w x) ≤ ∫ x in U, 2*u x + 2*v x :=
    integral_mono_of_nonneg (ae_of_all _ wp) ((i.const_mul 2).add (k.const_mul 2))
      (ae_of_all _ hw)
  rw [integral_add (i.const_mul 2) (k.const_mul 2),integral_const_mul,integral_const_mul] at e
  linarith

theorem smooth_rellich (op : IsOpen U) (bd : Bornology.IsBounded U) (lip : LipschitzBoundary U)
    (f : ℕ → (Fin n → ℝ) → ℝ) (cf : ∀ j, ContDiff ℝ 1 (f j))
    (B : ℝ) (b : ∀ j, (∫ x in U, (f j x)^2) ≤ B)
    (grad : ∀ j, (∫ x in U, ∑ i, (coordGradient (f j) x i)^2) ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto
      (fun p : ℕ × ℕ => ∫ x in U, (f (σ p.1) x - f (σ p.2) x)^2) atTop (𝓝 0) := by
  obtain ⟨σ,mono,conv⟩ := rellich_weak bd f (fun j => (cf j).continuous) b
  refine ⟨σ,mono,?_⟩
  let g := fun p : ℕ × ℕ => f (σ p.1) - f (σ p.2)
  have cg (p) : ContDiff ℝ 1 (g p) := (cf _).sub (cf _)
  have bg (p) : (∫ x in U, g p x ^ 2) ≤ 4*B := by
    apply pair_bound (boundedIntegrable bd ((cf _).continuous.pow 2))
      (boundedIntegrable bd ((cf _).continuous.pow 2)) (fun _ => sq_nonneg _) _
      (b (σ p.1)) (b (σ p.2))
    intro x
    simp only [g,Pi.sub_apply,Pi.pow_apply]
    nlinarith [sq_nonneg (f (σ p.1) x + f (σ p.2) x)]
  have eg (p) : (∫ x in U, ∑ i, coordGradient (g p) x i ^ 2) ≤ 4*B := by
    apply pair_bound (boundedIntegrable bd (StarPatch.energy_continuous (cf _)))
      (boundedIntegrable bd (StarPatch.energy_continuous (cf _)))
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) _ (grad (σ p.1)) (grad (σ p.2))
    intro x
    unfold StarPatch.energy
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [coordGradient,g,fderiv_sub ((cf _).differentiable one_ne_zero x)
      ((cf _).differentiable one_ne_zero x),sub_apply]
    nlinarith [sq_nonneg (fderiv ℝ (f (σ p.1)) x (Pi.single i 1) +
      fderiv ℝ (f (σ p.2)) x (Pi.single i 1))]
  have weak (W) (mw : MeasurableSet W) (sub : W ⊆ U) :
      Tendsto (fun p => ∫ x in W, g p x) atTop (𝓝 0) := by
    obtain ⟨c,hc⟩ := conv W mw sub
    have a : Tendsto (@Prod.fst ℕ ℕ) atTop atTop := tendsto_atTop.2 fun k =>
      (eventually_ge_atTop (k,k)).mono fun _ h => h.1
    have d : Tendsto (@Prod.snd ℕ ℕ) atTop atTop := tendsto_atTop.2 fun k =>
      (eventually_ge_atTop (k,k)).mono fun _ h => h.2
    have i (j) := boundedIntegrable (bd.subset sub) (cf j).continuous
    simpa only [g,Pi.sub_apply,integral_sub (i _) (i _),Function.comp_def,sub_self]
      using (hc.comp a).sub (hc.comp d)
  obtain ⟨m,s,V,cover,t⟩ := lip.starCover op bd
  have lim (i) : Tendsto (fun p => ∫ x in s i, g p x ^ 2) atTop (𝓝 0) := by
    obtain ⟨so,su,vo,vn,vs,star⟩ := t i
    exact rellich_patch_zero bd so su vo vn vs star g cg bg eg weak
  have hi : Tendsto (fun p => ∑ i, ∫ x in s i, g p x ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => lim i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun _ => integral_nonneg fun _ => sq_nonneg _)
    (fun p => coverIntegral cover (fun i => (t i).1)
      (boundedIntegrable bd ((cg p).continuous.pow 2)) (fun _ => sq_nonneg _))

theorem neumann_compact (op : IsOpen U) (bd : Bornology.IsBounded U)
    (ne : U.Nonempty) (lip : LipschitzBoundary U) :
    IsCompactOperator (formInclusion U) :=
  formInclusion_compact op bd ne (smooth_rellich op bd lip)

end SpatialRDAttractor.Entry

