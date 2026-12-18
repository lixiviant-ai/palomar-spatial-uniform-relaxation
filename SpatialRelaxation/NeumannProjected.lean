module

public import SpatialRelaxation.NeumannOrient
public import SpatialRelaxation.NeumannBudget

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi : ℝ}

/-- Projected modal trajectory, with integral time derivative. -/
structure ModePath (S : Type*) where
  start : S → ℝ
  speed : S → ℝ → ℝ
  loc : ∀ i T, 0 < T → IntervalIntegrable (speed i) volume 0 T

noncomputable def ModePath.value (y : ModePath S) (t : ℝ) (i : S) :=
  primitive (y.start i) (y.speed i) t

omit [Fintype S] in
theorem ModePath.ac (y : ModePath S) (i : S) (T : ℝ) (ht : 0 < T) :
    AbsolutelyContinuousOnInterval (fun t => y.value t i) 0 T :=
  primitiveAC _ (y.loc i T ht)

omit [Fintype S] in
theorem ModePath.initial (y : ModePath S) : y.value 0 = y.start := by
  ext i; simp [value,primitive]

noncomputable def ModePath.forcing (y : ModePath S) (N : Network S E)
    (q d : S → ℝ) (μ : ℝ) (i : S) (t : ℝ) :=
  y.speed i t - blockAction N q d μ (y.value t) i

noncomputable def retained (N : Network S E) (b : NeumannBasis U) (j : b.ι)
    (q : S → ℝ) (χ : (S → ℝ) → ℝ) (u : (Fin n → ℝ) → S → ℝ) :=
  b.coordinateMap N q j (modeVector b j q χ u)

omit [Fintype E] in
theorem retained_zero (N : Network S E) (b : NeumannBasis U) (q : S → ℝ)
    (χ : (S → ℝ) → ℝ) (u : (Fin n → ℝ) → S → ℝ) :
    retained N b b.zero q χ u =
      N.meanProjection q (fun k => ∫ x, cutCoordinate q χ k (u x) ∂domainMeasure U) :=
  b.coordinate_integral N q (fun x k => cutCoordinate q χ k (u x))

set_option maxHeartbeats 600000 in
theorem projected_system (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hl : 0 < lo) (lh : lo ≤ hi)
    (b : NeumannBasis U) :
    ∃ χ : (S → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (χ =ᶠ[𝓝 q] 1) ∧ (∀ z, χ z ∈ Icc (0:ℝ) 1) ∧
      ∀ j : b.ι, ∃ C : S → ℝ, (∀ i, 0 < C i) ∧
      ∀ (d : S → ℝ), (∀ k, d k ∈ Icc lo hi) →
      ∀ (B : ℝ), 0 ≤ B → ∀ f : SpatialFlow S n, f.Admitted U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      ∃ y : ModePath S, y.start = retained N b j q χ f.initial ∧
        (∀ t, 0 ≤ t → j = b.zero → N.meanMode q (y.value t)) ∧
        ∀ᵐ t : ℝ, 0 < t →
          retained N b j q χ (f.u t) = y.value t ∧
          ∀ i, |y.forcing N q d (b.μ j) i t| ≤ C i * f.modeCost U q t := by
  obtain ⟨χ,sc,kc,hc,bc,law⟩ := modal_system op bd ne lip hq hl lh b
  refine ⟨χ,sc,kc,hc,bc,?_⟩
  intro j
  let P := b.coordinateMap N q j
  obtain ⟨C,cp,work⟩ := law j
  obtain ⟨D,dp,bound⟩ := linear_cost P C cp
  refine ⟨D,dp,?_⟩
  intro d hd B hb f h zero diag
  obtain ⟨V,iv,_,eq⟩ := work d hd B hb f h zero diag
  let x := modeVector b j q χ f.initial
  let a (t : ℝ) (k : S) := primitive (x k) (V k) t
  let y : ModePath S := ⟨P x,mapSpeed P V,fun i T ht =>
    (map_primitive P V x i T (fun k => iv k T ht)).1⟩
  have val (t) (ht : 0 ≤ t) : y.value t = P (a t) := by
    rcases ht.eq_or_lt with e|e
    · subst t
      rw [y.initial]
      simp [y,a,primitive]
    exact funext fun i => (map_primitive P V x i t (fun k => iv k t e)).2
  refine ⟨y,rfl,?_,?_⟩
  · intro t ht hj
    rw [val t ht]
    unfold P
    rw [hj]
    exact b.coordinate_mean N q _
  filter_upwards [eq] with t et ht
  obtain ⟨raw,err⟩ := et ht
  refine ⟨?_,?_⟩
  · rw [val t ht.le]
    exact congrArg P raw
  have le := bound ((fun k => V k t) - blockAction N q d (b.μ j) (a t))
    (f.modeCost U q t) err
  rw [map_sub,b.coordinate_action hq] at le
  intro i
  unfold ModePath.forcing
  rw [val t ht.le]
  exact le i

end SpatialRDAttractor.Entry

