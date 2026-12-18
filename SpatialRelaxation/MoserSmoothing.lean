module

public import SpatialRelaxation.MoserMoment
public import SpatialRelaxation.MoserBridge
public import SpatialRelaxation.MoserTest

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q d : S → ℝ} {lo hi B R : ℝ}

theorem moser_smoothing [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (rp : 0 < R)
    (hl : 0 < lo) (hh : 0 < hi) (hd : ∀ i, lo ≤ d i) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (B : ℝ), 0 ≤ B → ∀ f : SpatialFlow S n,
    f.Admitted U N q lo hi B → f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
    (∀ᵐ t : ℝ, 0 < t → ∀ᵐ x ∂domainMeasure U, ‖f.u t x‖ ≤ R) →
    ∀ᵐ t : ℝ, 1 ≤ t → ∀ L : ℝ, 0 ≤ L →
      (∀ᵐ r : ℝ, r ∈ Ioc (t-1) t → powerMass U q (f.u r) 1 ≤ L) →
      ∀ j : ℕ, 0 < j → powerMass U q (f.u t) (2^j) ≤ (K*L)^(2^j : ℕ) := by
  obtain ⟨φ,test⟩ := moser_tests q R
  have tests : PowerTests q R φ := test
  obtain ⟨A,C,ap,cp,slice⟩ := tests.slice op bd ne lip hq rp hl hd
  obtain ⟨K,kp,bridge⟩ := moser_bridge hn ap cp hl
  refine ⟨K,kp,?_⟩
  intro B hb f h zero diag ub
  have mom := tests.moment op bd ne h ub
  choose b eq using fun m => (mom m).2
  refine bridge (fun m t => powerMass U q (f.u t) m) (f.powerRate U N φ)
    b (fun m => (mom m).1) eq (fun m t => powerMass_nonneg _ _ _ _) ?_
  intro m mp
  have reg (i : S) := h.modal_slices op bd ne hq hh hb zero
    (tests i (2*m)).1 (tests i (2*m)).2.1
  filter_upwards [ub,ae_all_iff.mpr reg] with t bound ht tp
  obtain ⟨i⟩ := ‹Nonempty S›
  have good := ht i tp
  unfold SpatialFlow.powerRate
  rw [diag]
  refine slice m mp (f.u t) (f.p t) (bound tp) good.1 good.2.1 ?_
  intro j
  have ir := (ht j tp).2.2.2.2.1
  rw [diag] at ir
  exact ir

end SpatialRDAttractor.Entry
