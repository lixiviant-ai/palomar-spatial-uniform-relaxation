module

public import SpatialRelaxation.NeumannTrunc
public import SpatialRelaxation.NeumannSobolev

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

/-- Signed negative part for the elliptic positivity test. The gradient
is taken to be zero on the entire contact set. -/
theorem euler_clip {n : ℕ} {U : Set (Fin n → ℝ)}
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    {u : (Fin n → ℝ) → ℝ} {p : (Fin n → ℝ) → Fin n → ℝ}
    (h : SobolevGradient (domainMeasure U) u p) :
    SobolevGradient (domainMeasure U) (fun x => min (u x) 0)
      (fun x k => if u x < 0 then p x k else 0) := by
  let _ := domainProbability op bd ne
  have g := ((h.scale (-1)).trunc 0).scale (-1)
  have eq (t : ℝ) : -max (-t) 0 = min t 0 := by
    rcases le_total t 0 with ht|ht
    · rw [min_eq_left ht,max_eq_left (neg_nonneg.mpr ht),neg_neg]
    rw [min_eq_right ht,max_eq_right (neg_nonpos.mpr ht),neg_zero]
  have slope (t y : ℝ) : -(if t < 0 then -y else 0) = if t < 0 then y else 0 := by
    split <;> simp
  simpa only [neg_one_mul,sub_zero,eq,neg_pos,slope] using g

end SpatialRDAttractor.Entry

