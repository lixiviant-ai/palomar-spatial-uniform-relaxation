module

public import SpatialRelaxation.HeatUniform
public import SpatialRelaxation.HeatRelaxation
public import SpatialRelaxation.MinuteActivation

@[expose] public section

open Set Real
namespace SpatialRDAttractor.Cycle.IntervalSolution

/-- Concentrations are normalized by 1 mM, distance is in metres and
time in seconds. The same guarantee works for every placement of a
mean seed of one nanomolar on the closed reflecting interval. -/
theorem minute_guarantee
    (w : IntervalSolution 0.003 0.000000001 0.0000000008 0.0000000005
      0.002 0.005 0.5 0.000001) :
    (∀ x ∈ Icc (0:ℝ) 0.003, 0.50756 < w.c 3450 x) ∧
    ∀ t ≥ (109:ℝ)*60, ∀ x ∈ Icc (0:ℝ) 0.003,
      |w.a t x-1| < 0.00982 ∧ |w.b t x-1| < 0.00982 ∧ |w.c t x-1| < 0.0000002 := by
  have first : ∀ x ∈ Icc (0:ℝ) 0.003, 0.50756 < w.c 3450 x := by
    intro x hx
    have b := w.activation (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      3450 (by norm_num) x hx
    exact (minute_activation minute_frequency.le).2.2.trans_le b.1
  refine ⟨first,?_⟩
  intro t ht x hx
  have hs : 3090 ≤ t-3450 := by linarith only [ht]
  have half (y) (hy : y ∈ Icc (0:ℝ) 0.003) : 1/2 ≤ w.c 3450 y :=
    (show (1:ℝ)/2 ≤ 0.50756 by norm_num).trans (first y hy).le
  obtain ⟨a,b,c⟩ := w.relaxation (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num : (0:ℝ) < 3450)
    half (t-3450) (le_trans (by norm_num) hs) x hx
  rw [add_sub_cancel] at a b c
  rw [abs_sub_comm] at c
  obtain ⟨da,db,dc⟩ := minute_decay hs
  exact ⟨a.trans_lt da,b.trans_lt db,c.trans_lt dc⟩

end SpatialRDAttractor.Cycle.IntervalSolution

