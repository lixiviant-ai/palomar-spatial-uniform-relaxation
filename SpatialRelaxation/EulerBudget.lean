module

public import SpatialRelaxation.EulerLoss
public import SpatialRelaxation.EulerScheme
public import SpatialRelaxation.EulerTruncate

@[expose] public section
open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q d : S → ℝ} {u : (Fin n → ℝ) → S → ℝ}

/-- Every finite horizon has the same budget, even as the mesh, the
initial truncation and the denominator floor vary independently. -/
theorem euler_budget (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hq : N.Balanced q) (hd : ∀ i, 0 < d i)
    (mu : Measurable u) (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (fin : Integrable (fun x => entropy q (u x)) (domainMeasure U)) :
    ∃ Φ : (S → ℝ) → ℝ → S → ℝ,
      (∀ t : ℝ, 0 ≤ t → Continuous (fun m => Φ m t)) ∧
      (∀ m : S → ℝ, (∀ i, 0 ≤ m i) → Φ m 0 = m ∧ Continuous (Φ m) ∧
        (∀ t ≥ (0:ℝ), ∀ i, 0 ≤ Φ m t i) ∧
        (∀ t ≥ (0:ℝ), HasDerivAt (Φ m) (N.field (Φ m t)) t) ∧
        ∀ t ≥ (0:ℝ), entropy q (Φ m t) ≤ entropy q m) ∧
      ∀ τ : ℝ, 0 < τ → ∀ m : ℕ,
        ∃ (w : ℕ → EulerProfile U S) (g : ℕ → S → neumannForm U),
          w 0 = euler_truncate hq.1 mu nn m ∧
          (∀ j : ℕ, EulerPair U d τ Φ (w j) (w (j+1)) (g j)) ∧
          ∀ r : ℝ, 0 < r → ∀ k : ℕ,
            (w k).energy q +
              ∑ j ∈ Finset.range k, eulerLoss d τ r Φ (w j) (w (j+1)) (g j) ≤
            ∫ x, entropy q (u x) ∂domainMeasure U := by
  let _ := domainProbability op bd ne
  obtain ⟨Φ,ct,law,steps⟩ := euler_scheme op bd ne hq hd
  refine ⟨Φ,ct,law,?_⟩
  intro τ tp m
  obtain ⟨w,g,init,pair⟩ := steps τ tp (euler_truncate hq.1 mu nn m)
  refine ⟨w,g,init,pair,?_⟩
  intro r rp k
  induction k with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,add_zero,init]
    exact (euler_truncate_entropy hq.1 mu nn fin m).2.2
  | succ k ih =>
    have step := (pair k).bound hq.1 hd tp rp (ct τ tp.le) fun z hz =>
      ⟨(law z hz).2.2.1 τ tp.le,(law z hz).2.2.2.2 τ tp.le⟩
    rw [Finset.sum_range_succ,add_comm (∑ j ∈ Finset.range k, _),← add_assoc]
    exact (add_le_add step le_rfl).trans ih

end SpatialRDAttractor.Entry
