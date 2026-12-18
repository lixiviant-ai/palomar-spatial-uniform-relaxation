module

public import SpatialRelaxation.Dissipation
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
open Real
namespace SpatialRDAttractor.Entry

private theorem exponential_cubic {t : ℝ} (h : |t| ≤ 1) :
    |exp t - 1 - t - t^2/2| ≤ |t|^3 := by
  have e := Real.exp_bound h (n := 3) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2,
    show 0 ≤ |t|^3 by positivity]

/-- A dual test at the linearized activity gap avoids taking a
logarithm of either activity. -/
theorem fenchel_cubic {a b t r M : ℝ} (mp : 0 < M) (rp : 0 ≤ r)
    (ht : |t| ≤ M*r) (small : M*r ≤ 1)
    (hb : |b-1| ≤ M*r) (gap : |a-b-t| ≤ M*r^2) :
    t^2/2 - (M^2+3*M^3)*r^3 ≤ a*t - b*(exp t-1) := by
  have v : |b| ≤ 2 := abs_le.mpr ⟨by linarith [(abs_le.mp hb).1],by linarith [(abs_le.mp hb).2]⟩
  have e := exponential_cubic (ht.trans small)
  have first : |(a-b-t)*t| ≤ M^2*r^3 := by
    rw [abs_mul]
    exact (mul_le_mul gap ht (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have second : |(b-1)*t^2| ≤ M^3*r^3 := by
    rw [abs_mul,abs_pow]
    exact (mul_le_mul hb (pow_le_pow_left₀ (abs_nonneg _) ht 2)
      (by positivity) (by positivity)).trans_eq (by ring)
  have third : |b*(exp t-1-t-t^2/2)| ≤ 2*M^3*r^3 := by
    rw [abs_mul]
    exact (mul_le_mul v (e.trans (pow_le_pow_left₀ (abs_nonneg _) ht 3))
      (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  linarith only [(abs_le.mp first).1,(abs_le.mp second).2,(abs_le.mp third).2,
    show 0 ≤ M^3*r^3 by positivity]

end SpatialRDAttractor.Entry

