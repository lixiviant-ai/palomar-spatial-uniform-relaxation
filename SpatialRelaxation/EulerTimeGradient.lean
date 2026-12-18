module

public import SpatialRelaxation.EulerTail
public import SpatialRelaxation.EulerGrid
public import SpatialRelaxation.EulerSpatialBudget
public import SpatialRelaxation.EulerModes

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}

theorem euler_integrated_tail (b : NeumannBasis U) {M : ℝ} (mp : 0 < M)
    (s : Finset b.ι) (high : ∀ i ∉ s, M ≤ b.μ i)
    {f g : ℝ → (Fin n → ℝ) → ℝ} {a c : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    (hf : ∀ t, SobolevGradient (domainMeasure U) (f t) (a t))
    (hg : ∀ t, SobolevGradient (domainMeasure U) (g t) (c t))
    {T B : ℝ}
    (ha : IntegrableOn (fun t => probeCost U (a t)) (Ico 0 T))
    (hc : IntegrableOn (fun t => probeCost U (c t)) (Ico 0 T))
    (ba : (∫ t in Ico 0 T, probeCost U (a t)) ≤ B)
    (bc : (∫ t in Ico 0 T, probeCost U (c t)) ≤ B)
    (il : IntegrableOn (fun t => ∑ i ∈ s, ((∫ x, b.e i x*f t x ∂domainMeasure U) -
      (∫ x, b.e i x*g t x ∂domainMeasure U))^2) (Ico 0 T)) :
    M*(∫ t in Ico 0 T, ∫ x, (f t x-g t x)^2 ∂domainMeasure U) ≤
      M*(∫ t in Ico 0 T, ∑ i ∈ s, ((∫ x, b.e i x*f t x ∂domainMeasure U) -
      (∫ x, b.e i x*g t x ∂domainMeasure U))^2) + 4*B := by
  unfold IntegrableOn at ha hc il
  rw [← integral_const_mul]
  refine le_trans (integral_mono_of_nonneg
    (ae_of_all _ fun t => mul_nonneg mp.le (integral_nonneg fun _ => sq_nonneg _))
    ((il.const_mul M).add ((ha.add hc).const_mul 2))
    (ae_of_all _ fun t => b.euler_tail M s high (hf t) (hg t))) ?_
  rw [integral_add' (il.const_mul M) ((ha.add hc).const_mul 2),integral_const_mul,
    integral_const_mul,integral_add' ha hc]
  exact add_le_add le_rfl (by linarith)

variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {φ : (S → ℝ) → ℝ} {H lo : ℝ} {q d : S → ℝ}

theorem euler_time_gradient [IsFiniteMeasure (domainMeasure U)]
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ)
    (hq : N.Balanced q) (lp : 0 < lo) (hd : ∀ i, lo ≤ d i) :
    ∃ C : ℝ, ∀ (τ H : ℝ) (p : EulerPath U N q d τ H),
      ∃ a : ℝ → (Fin n → ℝ) → Fin n → ℝ,
        (∀ t, SobolevGradient (domainMeasure U) (fun x => φ ((p.sliceAt t).val x)) (a t)) ∧
        ∀ T : ℝ, IntegrableOn (fun t => probeCost U (a t)) (Ico 0 T) ∧
          (∫ t in Ico 0 T, probeCost U (a t)) ≤ C*H := by
  obtain ⟨C,_,h⟩ := euler_spatial_budget (U := U) sm kg hq lp hd
  refine ⟨C,?_⟩
  intro τ H p
  obtain ⟨a,grad,est⟩ := h τ H p
  refine ⟨fun t => a ⌊t/τ⌋₊,fun _ => grad _,?_⟩
  exact euler_grid_bound p.tp (fun j => probeCost U (a j))
    (fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) est

end SpatialRDAttractor.Entry
