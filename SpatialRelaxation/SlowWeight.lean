module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Set Filter Real
open scoped Function
namespace SpatialRDAttractor.Entry

/-- Geometric decay of the unit masses gives exponential integrability
at every smaller positive rate. -/
theorem unit_weight {α β : ℝ} (ap : 0 < α) (gap : α < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℝ, 0 ≤ M → ∀ f : ℝ → ℝ, (∀ᵐ t : ℝ, 0 < t → 0 ≤ f t) →
      (∀ T : ℝ, 0 < T → IntegrableOn f (Ioc 0 T)) →
      (∀ n : ℕ, (∫ t in Ioc (n:ℝ) (n+1), f t) ≤ M*exp (-β*n)) →
      IntegrableOn (fun t => exp (α*t)*f t) (Ioi 0) ∧
      (∫ t in Ioi 0, exp (α*t)*f t) ≤ C*M := by
  let r := exp (α-β)
  have rp : 0 < r := exp_pos _
  have ru : r < 1 := exp_lt_one_iff.mpr (sub_neg.mpr gap)
  refine ⟨exp α * (1-r)⁻¹,mul_pos (exp_pos _) (inv_pos.mpr (sub_pos.mpr ru)),?_⟩
  intro M mp f nn fi b
  let s := fun n : ℕ => Ioc (n:ℝ) (n+1)
  let g := fun t : ℝ => exp (α*t) * f t
  have u : (⋃ n, s n) = Ioi 0 := by
    have ub : ¬BddAbove (range fun n : ℕ => (n:ℝ)) := by
      rintro ⟨y,hy⟩
      obtain ⟨n,hn⟩ := exists_nat_gt y
      exact hn.not_ge (hy (mem_range_self n))
    simpa [s] using iUnion_Ioc_map_succ_eq_Ioi (f := fun n : ℕ => (n:ℝ))
      (by simp) ub
  have d : Pairwise (Disjoint on s) := by
    have mono : Monotone (fun n : ℕ => (n:ℝ)) := fun _ _ h => Nat.cast_le.mpr h
    simpa [s] using mono.pairwise_disjoint_on_Ioc_succ
  have j (n) : IntegrableOn f (s n) :=
    (fi _ (show 0 < (n:ℝ)+1 by positivity)).mono_set
      (Ioc_subset_Ioc (Nat.cast_nonneg n) le_rfl)
  have ge (n : ℕ) : ∀ᵐ t ∂volume.restrict (s n),
      0 ≤ g t ∧ g t ≤ exp (α*(n+1)) * f t := by
    filter_upwards [ae_restrict_of_ae nn,ae_restrict_mem measurableSet_Ioc] with t nt ht
    have p := nt ((Nat.cast_nonneg n).trans_lt ht.1)
    exact ⟨mul_nonneg (exp_pos _).le p,mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 ap.le)) p⟩
  have i (n) : IntegrableOn g (s n) := by
    refine ((j n).const_mul (exp (α*(n+1)))).mono'
      ((show Continuous (fun t => exp (α*t)) by fun_prop).aestronglyMeasurable.mul
        (j n).aestronglyMeasurable) ?_
    filter_upwards [ge n] with t ht
    rw [Real.norm_of_nonneg ht.1]
    exact ht.2
  have est (n : ℕ) : (∫ t in s n, g t) ≤ exp α * M * r^n := by
    refine (integral_mono_ae (i n) ((j n).const_mul (exp (α*(n+1))))
      ((ge n).mono fun _ h => h.2)).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (b n) (exp_pos _).le).trans_eq ?_
    unfold r
    rw [← exp_nat_mul,mul_left_comm,mul_comm (exp α) M,mul_assoc,← exp_add,← exp_add]
    congr 2
    ring
  have z := (hasSum_geometric_of_lt_one rp.le ru).mul_left (exp α * M)
  have sm := Summable.of_nonneg_of_le
    (fun n => integral_nonneg_of_ae ((ge n).mono fun _ h => h.1)) est z.summable
  have eq (n) : (∫ t in s n, ‖g t‖) = ∫ t in s n, g t :=
    integral_congr_ae ((ge n).mono fun _ h => Real.norm_of_nonneg h.1)
  have ig := integrableOn_iUnion_of_summable_integral_norm i
    (by simp_rw [eq]; exact sm)
  rw [← u]
  refine ⟨ig,?_⟩
  rw [integral_iUnion (fun _ => measurableSet_Ioc) d ig]
  exact (sm.tsum_le_tsum est z.summable).trans_eq (z.tsum_eq.trans (by ring))

end SpatialRDAttractor.Entry
