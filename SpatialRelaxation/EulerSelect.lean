module

public import SpatialRelaxation.EulerHelly
public import SpatialRelaxation.EulerModes
public import SpatialRelaxation.EulerMonotone

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

theorem euler_select {I : Type*} [Countable I] {τ : ℕ → ℝ} {H : ℝ}
    (x : I → ℕ → ℕ → ℝ) (tp : ∀ m, 0 < τ m) (tu : ∀ m, τ m ≤ 1)
    (bounds : ∀ i, ∃ B K : ℝ, 0 ≤ K ∧ ∀ m, (∀ j, |x i m j| ≤ B) ∧
      ∀ k : ℕ, (∑ j ∈ Finset.range k, |x i m j-x i m (j+1)|) ≤ K*((k:ℝ)*τ m + H)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, ∀ᵐ t : ℝ, ∃ y : ℝ,
      Tendsto (fun j => x i (σ j) (⌊t/τ (σ j)⌋₊+1)) atTop (𝓝 y) := by
  choose B K kp h using bounds
  choose a b ma mb eq ba bb using fun i m =>
    euler_monotone (x i m) (tp m) (tu m) (kp i) (h i m).1 (h i m).2
  let u := fun z : I × Bool => if z.2 then a z.1 else b z.1
  have mono : ∀ z m, Monotone (u z m) := by
    rintro ⟨i,_|_⟩ m
    · exact mb i m
    · exact ma i m
  have bd : ∀ z t, ∃ R : ℝ, ∀ m, |u z m t| ≤ R := by
    rintro ⟨i,s⟩ t
    refine ⟨B i + K i*(|t|+1+H),?_⟩
    cases s
    · exact fun m => bb i m t
    · exact fun m => ba i m t
  obtain ⟨σ,inc,c⟩ := euler_helly u mono bd
  refine ⟨σ,inc,fun i => ?_⟩
  filter_upwards [c (i,true),c (i,false)] with t ht hs
  obtain ⟨y,hy⟩ := ht
  obtain ⟨z,hz⟩ := hs
  refine ⟨y-z,?_⟩
  simp_rw [eq]
  exact hy.sub hz

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {τ : ℕ → ℝ} {H : ℝ} {q d : S → ℝ}

theorem euler_modes_select {I : Type*} [Countable I]
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hd : ∀ i, 0 < d i)
    (φ : I → (S → ℝ) → ℝ) (sm : ∀ l, ContDiff ℝ ∞ (φ l))
    (kg : ∀ l, HasCompactSupport (φ l)) (hn : 0 ≤ H)
    (b : NeumannBasis U) (p : ∀ m, EulerPath U N q d (τ m) H) (tu : ∀ m, τ m ≤ 1) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ l i, ∀ᵐ t : ℝ, ∃ y : ℝ,
      Tendsto (fun j => eulerProbe (φ l) (b.e i) ((p (σ j)).sliceAt t)) atTop (𝓝 y) := by
  let _ := b.countable_modes
  let x := fun z : I × b.ι => fun m j => eulerProbe (φ z.1) (b.e z.2) ((p m).w j)
  have h (z : I × b.ι) := euler_mode_bounds op bd ne lip hq hd (sm z.1) (kg z.1) hn b z.2
  obtain ⟨σ,inc,c⟩ := euler_select (H := H) x (fun m => (p m).tp) tu (fun z => by
    obtain ⟨B,K,kp,hz⟩ := h z
    exact ⟨B,K,kp,fun m => hz _ (p m)⟩)
  exact ⟨σ,inc,fun l i => c (l,i)⟩

end SpatialRDAttractor.Entry
