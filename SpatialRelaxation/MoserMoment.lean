module

public import SpatialRelaxation.MoserSlice
public import SpatialRelaxation.NeumannSlice

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B R : ℝ} {f : SpatialFlow S n}
    {φ : S → ℕ → (S → ℝ) → ℝ}

noncomputable def SpatialFlow.powerRate (f : SpatialFlow S n)
    (U : Set (Fin n → ℝ)) (N : Network S E) (φ : S → ℕ → (S → ℝ) → ℝ)
    (m : ℕ) (t : ℝ) :=
  ∑ i, ∫ x, rate N (φ i m) (f.u t x) (f.p t x) (f.A t x) ∂domainMeasure U

theorem PowerTests.moment (tests : PowerTests q R φ)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (h : f.Admitted U N q lo hi B)
    (ub : ∀ᵐ t : ℝ, 0 < t → ∀ᵐ x ∂domainMeasure U, ‖f.u t x‖ ≤ R)
    (m : ℕ) :
    (∀ T : ℝ, 0 < T → IntervalIntegrable (f.powerRate U N φ m) volume 0 T) ∧
    ∃ b : ℝ, ∀ᵐ t : ℝ, 0 < t → Even m →
      powerMass U q (f.u t) m = primitive b (f.powerRate U N φ m) t := by
  let _ := domainProbability op bd ne
  let V := fun i t => ∫ x, rate N (φ i m) (f.u t x) (f.p t x) (f.A t x) ∂domainMeasure U
  have a := h.data
  have iv (T : ℝ) (tp : 0 < T) (i : S) : Integrable (V i) (volume.restrict (Ioc 0 T)) :=
    (integrable_rate N a.mu a.mp a.ma (a.ell T tp) (a.energy T tp)
      (tests i m).1 ((tests i m).2.1.fderiv ℝ)).integral_prod_left
  constructor
  · intro T tp
    rw [intervalIntegrable_iff,uIoc_of_le tp.le]
    exact integrable_finsetSum _ fun i _ => iv T tp i
  refine ⟨∑ i, ∫ x, φ i m (f.initial x) ∂domainMeasure U, ?_⟩
  have law (i : S) := (a.weak.endpoints bd (domainSupport op) a.mu a.mp a.ma a.ell
    a.energy (tests i m).1 (tests i m).2.1).2
  filter_upwards [ub,ae_all_iff.mpr law] with t ht eq tp ev
  unfold primitive SpatialFlow.powerRate powerMass
  rw [intervalIntegral.integral_of_le tp.le,integral_finsetSum _ (fun i _ => iv t tp i),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e := eq i tp.le
  rw [intervalIntegral.integral_of_le tp.le] at e
  refine Eq.trans ?_ e
  apply integral_congr_ae
  filter_upwards [ht tp] with x hx
  refine Eq.trans ?_ ((tests i m).2.2 _ hx).1.eq_of_nhds.symm
  obtain ⟨r, hr⟩ := ev
  rw [hr,← mul_two,pow_mul,pow_mul,← abs_pow,sq_abs]

end SpatialRDAttractor.Entry
