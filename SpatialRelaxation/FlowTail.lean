module

public import SpatialRelaxation.SpatialFlow
public import SpatialRelaxation.ReturnsDiagonal

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ}

namespace SpatialFlow
variable {f : SpatialFlow S n} {ζ : (S → ℝ) → ℝ} {R : Set ℝ}

open scoped ENNReal


/-- The real cumulative budget is finite by the entropy inequality. -/
noncomputable def spent (f : SpatialFlow S n) (U : Set (Fin n → ℝ))
    (N : Network S E) (q : S → ℝ) (t : ℕ) : ℝ := (f.loss U N q 0 t).toReal

variable [IsProbabilityMeasure (domainMeasure U)]

theorem loss_mono {a b c d : ℝ} (ha : c ≤ a) (hb : b ≤ d) :
    f.loss U N q a b ≤ f.loss U N q c d :=
  lintegral_mono' (Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc ha hb)
    le_rfl) le_rfl) (le_refl _)

theorem EnergyTimes.finite (r : f.EnergyTimes U N q B R)
    {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) : f.loss U N q a t ≠ ⊤ :=
  ne_of_lt (lt_of_le_of_lt ((loss_mono ha le_rfl).trans (r.budget t ht)) ENNReal.ofReal_lt_top)

theorem EnergyTimes.spent_mono (r : f.EnergyTimes U N q B R) :
    Monotone (f.spent U N q) := by
  intro i j h
  exact ENNReal.toReal_mono (r.finite le_rfl (Nat.cast_nonneg _))
    (loss_mono le_rfl (Nat.cast_le.mpr h))

omit [IsProbabilityMeasure (domainMeasure U)] in
theorem EnergyTimes.spent_bound (r : f.EnergyTimes U N q B R) (hb : 0 ≤ B) (j : ℕ) :
    f.spent U N q j ∈ Icc (0:ℝ) B := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (r.budget j (Nat.cast_nonneg j))).trans
    (ENNReal.toReal_ofReal hb).le

theorem Admitted.spent_sub (h : f.Admitted U N q lo hi B) (hq : ∀ i, 0 < q i)
    (r : f.EnergyTimes U N q B R) {i j : ℕ} (hij : i ≤ j) :
    f.spent U N q j - f.spent U N q i = (f.loss U N q i j).toReal := by
  have m : Measurable (fun y : ℝ × (Fin n → ℝ) => totalLoss N q (f.u y.1 y.2) (f.p y.1 y.2) (f.A y.1 y.2)) := totalLoss_measurable N hq h.data.mu h.data.mp h.data.ma
  have split : f.loss U N q 0 j = f.loss U N q 0 i + f.loss U N q i j := by
    unfold loss
    rw [lintegral_prod _ m.aemeasurable,lintegral_prod _ m.aemeasurable,
      lintegral_prod _ m.aemeasurable]
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.cast_nonneg i) (Nat.cast_le.mpr hij),
      lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
  unfold spent
  rw [split,ENNReal.toReal_add (r.finite le_rfl (Nat.cast_nonneg _))
    (r.finite (Nat.cast_nonneg _) (Nat.cast_nonneg _)),add_sub_cancel_left]

variable {g : ℕ → SpatialFlow S n} {D : ℕ → Set ℝ}

/-- Uniform smallness on the tail ending at the moving integer horizon. -/
def SmallTail (g : ℕ → SpatialFlow S n) (U : Set (Fin n → ℝ))
    (N : Network S E) (q : S → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ A : ℕ in atTop, ∀ᶠ j : ℕ in atTop,
    ((g j).loss U N q A j).toReal < ε

theorem tail_subsequence (hq : ∀ i, 0 < q i) (hb : 0 ≤ B)
    (ad : ∀ j, (g j).Admitted U N q lo hi B) (reg : ∀ j, (g j).EnergyTimes U N q B (D j)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ SmallTail (g ∘ s) U N q := by
  obtain ⟨s,hs,tiny⟩ := dissipationDiagonal (F := fun j => (g j).spent U N q)
    (fun j => (reg j).spent_mono) (fun j => (reg j).spent_bound hb)
  refine ⟨s,hs,?_⟩
  intro ε he
  filter_upwards [tiny ε he] with A hA
  filter_upwards [hA,eventually_ge_atTop A] with j hj le
  rw [(ad (s j)).spent_sub hq (reg (s j)) le] at hj
  exact hj

theorem SmallTail.units (tail : SmallTail g U N q)
    (reg : ∀ j, (g j).EnergyTimes U N q B (D j))
    {s : ℕ → ℕ} {a : ℕ → ℝ} (hs : Tendsto s atTop atTop) (ha : Tendsto a atTop atTop)
    (pos : ∀ j, 0 < a j) (inside : ∀ j, a j + 1 ≤ s j) :
    ∃ δ : ℕ → ℝ, (∀ j, 0 < δ j) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ j, (g (s j)).loss U N q (a j) (a j + 1) ≤ ENNReal.ofReal (δ j) := by
  let L := fun j => (g (s j)).loss U N q (a j) (a j + 1)
  have lim : Tendsto (fun j => (L j).toReal) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le ENNReal.toReal_nonneg,?_⟩
    intro ε he
    obtain ⟨A,b⟩ := (tail ε he).exists
    filter_upwards [hs.eventually b,ha.eventually (eventually_ge_atTop (A:ℝ))] with j hj late
    exact lt_of_le_of_lt (ENNReal.toReal_mono
      ((reg (s j)).finite (Nat.cast_nonneg A) (Nat.cast_nonneg (s j)))
      (loss_mono late (inside j))) hj
  refine ⟨fun j => (L j).toReal + 1 / ((j:ℝ)+1),fun j => by positivity,?_,?_⟩
  · simpa using lim.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  intro j
  have f : L j ≠ ⊤ := (reg (s j)).finite (pos j).le ((pos j).trans (lt_add_one _)).le
  exact (ENNReal.ofReal_toReal f).symm.le.trans
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity)))

end SpatialFlow
end SpatialRDAttractor.Entry

