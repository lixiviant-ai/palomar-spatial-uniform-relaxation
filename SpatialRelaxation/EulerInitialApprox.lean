module

public import SpatialRelaxation.NeumannFormDense
public import SpatialRelaxation.NeumannFormEnergy

@[expose] public section
open MeasureTheory Filter Topology
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)] {δ : ℝ}

/-- Approximate in the norm of the required initial error. The smooth
compactly supported representative is bounded and has an admissible jet. -/
theorem euler_initial_approx {u : (Fin n → ℝ) → ℝ}
    (mu : MemLp u 2 (domainMeasure U)) (dp : 0 < δ) :
    ∃ (w : (Fin n → ℝ) → ℝ) (p : (Fin n → ℝ) → Fin n → ℝ) (K : ℝ),
      SobolevGradient (domainMeasure U) w p ∧
      (∀ᵐ x ∂domainMeasure U, |w x| ≤ K) ∧
      (∫ x, |w x-u x| ∂domainMeasure U) ≤ δ := by
  have iu : MemLp u 1 (domainMeasure U) := mu.mono_exponent (by norm_num)
  have dense := Lp.dense_hasCompactSupport_contDiff (μ := domainMeasure U)
    (F := ℝ) (p := 1) (by norm_num)
  obtain ⟨v,⟨w,hw,kw,sw⟩,dist⟩ := Metric.mem_closure_iff.mp (dense (iu.toLp u)) δ dp
  obtain ⟨K,hK⟩ := kw.exists_bound_of_continuous sw.continuous
  refine ⟨w,coordGradient w,K,?_,ae_of_all _ fun x => ?_,?_⟩
  · have mw : MemLp w 2 (domainMeasure U) := sw.continuous.memLp_of_hasCompactSupport kw
    have mp (i : Fin n) : MemLp (fun x => coordGradient w x i) 2 (domainMeasure U) :=
      ((sw.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        (kw.fderiv_apply ℝ (Pi.single i 1))
    refine ⟨mw,mp,fun _ => w,fun _ => sw.of_le (by simp),fun _ => mw,fun _ => mp,?_,?_⟩
    · simp
    simp
  · rw [← Real.norm_eq_abs]
    exact hK x
  rw [dist_comm,dist_eq_norm,L1.norm_eq_integral_norm] at dist
  refine le_trans (le_of_eq ?_) dist.le
  apply integral_congr_ae
  have eq := (Lp.coeFn_sub v (iu.toLp u)).trans (hw.sub iu.coeFn_toLp)
  filter_upwards [eq] with x hx
  rw [hx,Pi.sub_apply,Real.norm_eq_abs]

/-- A finite set of components admits one common bound and retains
the prescribed accuracy in each component, even for an empty index set. -/
theorem euler_initial_vector {S : Type*} [Fintype S] {u : (Fin n → ℝ) → S → ℝ}
    (mu : ∀ i, MemLp (fun x => u x i) 2 (domainMeasure U)) (dp : 0 < δ) :
    ∃ (w : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ) (K : ℝ),
      (∀ i, SobolevGradient (domainMeasure U) (fun x => w x i) (fun x k => p x k i)) ∧
      (∀ᵐ x ∂domainMeasure U, ∀ i, |w x i| ≤ K) ∧
      ∀ i, (∫ x, |w x i-u x i| ∂domainMeasure U) ≤ δ := by
  choose w p K g b e using fun i => euler_initial_approx (mu i) dp
  refine ⟨fun x i => w i x,fun x k i => p i x k,∑ i, |K i|,g,?_,e⟩
  filter_upwards [ae_all_iff.mpr b] with x hx i
  exact ((hx i).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun j => |K j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))

end SpatialRDAttractor.Entry
