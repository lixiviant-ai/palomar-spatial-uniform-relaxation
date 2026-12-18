module

public import SpatialRelaxation.EulerTimeGradient
public import SpatialRelaxation.EulerTailLimit
public import SpatialRelaxation.EulerCylinder
public import SpatialRelaxation.EulerSelect

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {τ : ℕ → ℝ} {H lo : ℝ} {q d : S → ℝ} {φ : (S → ℝ) → ℝ}

theorem euler_test_cauchy (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (lp : 0 < lo) (hd : ∀ i, lo ≤ d i)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) (hn : 0 ≤ H)
    (b : NeumannBasis U) (p : ∀ m, EulerPath U N q d (τ m) H)
    (conv : ∀ i, ∀ᵐ t : ℝ, ∃ y : ℝ,
      Tendsto (fun j => eulerProbe φ (b.e i) ((p j).sliceAt t)) atTop (𝓝 y)) (T : ℝ) :
    Tendsto (fun z : ℕ × ℕ => ∫ x, (φ (((p z.1).sliceAt x.1).val x.2) -
      φ (((p z.2).sliceAt x.1).val x.2))^2 ∂cylMeasure U T) atTop (𝓝 0) := by
  let _ := domainProbability op bd ne
  let f := fun i m t => eulerProbe φ (b.e i) ((p m).sliceAt t)
  have mf (i m) : Measurable (f i m) := by
    have g : Measurable (fun j : ℕ => eulerProbe φ (b.e i) ((p m).w (j+1))) :=
      measurable_of_countable _
    exact g.comp (Nat.floor_mono.measurable.comp (measurable_id'.div_const (τ m)))
  have bf (i) : ∃ B : ℝ, ∀ m t, |f i m t| ≤ B := by
    obtain ⟨B,_,_,h⟩ := euler_mode_bounds op bd ne lip hq (fun j => lp.trans_le (hd j))
      sm kg hn b i
    exact ⟨B,fun m _ => (h _ (p m)).1 _⟩
  obtain ⟨C,h⟩ := euler_time_gradient (U := U) sm kg hq lp hd
  choose a grad est using fun m => h _ H (p m)
  refine euler_tail_limit (B := 4*(C*H)) (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  intro M mp
  obtain ⟨s,hs⟩ := b.band M
  have high : ∀ i ∉ s, M ≤ b.μ i := fun i hi => le_of_not_ge fun h => hi ((hs i).mpr h)
  refine ⟨_,euler_modal_limit s f mf bf conv T,?_⟩
  intro z
  rw [(p z.1).cyl_square (p z.2) T sm kg]
  exact euler_integrated_tail b mp s high (grad z.1) (grad z.2)
    (est z.1 T).1 (est z.2 T).1 (est z.1 T).2 (est z.2 T).2 (euler_modal_int s f mf bf T z)

end SpatialRDAttractor.Entry
