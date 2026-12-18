module

public import SpatialRelaxation.SlowProduct
public import SpatialRelaxation.SlowPair
public import SpatialRelaxation.JordanSingle

@[expose] public section

open MeasureTheory Set Filter Real

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]

/-- Weighted forcing work on the retained band. The estimate is uniform
over the flow and its family of absolutely continuous modal paths. -/
theorem weighted_band_force (b : NeumannBasis U) (s : Finset b.ι)
    (N : Network S E) (q d : S → ℝ) (M : b.ι → ℝ) (F : b.ι → S → ℝ)
    (mp : ∀ j, 0 < M j) (fp : ∀ j i, 0 < F j i) {β γ A : ℝ}
    (bp : 0 < β) (gp : 0 < γ) (gap : γ < β+β/2) (ap : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f : SpatialFlow S n) (y : b.ι → ModePath S),
      (∀ j, PathControl N q d b j (M j) (F j) f (y j)) →
      (∀ᵐ t : ℝ, 0 < t → f.energy U q t ≤ A*exp (-β*t)) →
      IntegrableOn (fun t => exp (γ*t)*|bandForce N q d b s y t|) (Ioi 0) ∧
      (∫ t in Ioi 0, exp (γ*t)*|bandForce N q d b s y t|) ≤ K := by
  choose D dp cost using fun j i => product_weight bp gp gap
    (mul_pos (mp j) (sqrt_pos.mpr ap)) (mul_pos (fp j i) ap)
  refine ⟨(∑ j ∈ s, ∑ i, D j i)+1,add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => (dp j i).le) one_pos,?_⟩
  intro f y path tail
  let a := fun j i t => (y j).value t i
  let v := fun j i t => (y j).forcing N q d (b.μ j) i t
  let g := fun j i t => exp (γ*t)*|a j i t * v j i t|
  have term (j i) : IntegrableOn (g j i) (Ioi 0) ∧ (∫ t in Ioi 0, g j i t) ≤ D j i := by
    refine cost j i (a j i) (v j i) ?_ ?_ (fun T tp =>
      ((y j).forcing_local N q d (b.μ j) i tp).1) ?_
    · have h : LocalTimeIntegral ((y j).speed i) := fun T tp => ((y j).loc i T tp).1
      have e : a j i = fun t => (y j).start i + primitive 0 ((y j).speed i) t := by
        ext t
        simp [a,ModePath.value,primitive]
      rw [e]
      exact continuousOn_const.add h.continuous
    · filter_upwards [(path j).2,tail] with t ht et tp
      refine (((ht tp).1 i).1).trans ((mul_le_mul_of_nonneg_left
        (sqrt_le_sqrt (et tp)) (mp j).le).trans_eq ?_)
      rw [sqrt_mul ap.le,mul_assoc]
    · filter_upwards [(path j).2,tail] with t ht et tp
      rw [mul_assoc]
      exact ((ht tp).2 i).trans (mul_le_mul_of_nonneg_left (et tp) (fp j i).le)
  have col (j) := integrable_finsetSum Finset.univ fun i _ => (term j i).1
  have total := integrable_finsetSum s fun j _ => col j
  have bm : AEStronglyMeasurable (bandForce N q d b s y) (volume.restrict (Ioi 0)) := by
    have e : Ioi (0:ℝ) = ⋃ i : ℕ, Ioc (0:ℝ) (i+1) := by
      ext x
      simp only [mem_Ioi,mem_iUnion,mem_Ioc]
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := exists_nat_gt x
        exact ⟨i,hx,by linarith⟩
      exact fun ⟨_,hx,_⟩ => hx
    rw [e,aestronglyMeasurable_iUnion_iff]
    intro i
    have p : 0 < (i:ℝ)+1 := by positivity
    exact (band_balance N q d b s y le_rfl p.le p).1.aestronglyMeasurable
  have bound (t) : exp (γ*t)*|bandForce N q d b s y t| ≤ ∑ j ∈ s, ∑ i, g j i t := by
    unfold g
    simp only [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    unfold bandForce
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
  have int : IntegrableOn (fun t => exp (γ*t)*|bandForce N q d b s y t|) (Ioi 0) := by
    refine total.mono' ((show Continuous (fun t => exp (γ*t)) by fun_prop).aestronglyMeasurable.mul
      (continuous_abs.comp_aestronglyMeasurable bm)) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact bound t
  refine ⟨int,(integral_mono int total bound).trans ?_⟩
  rw [integral_finsetSum s (fun j _ => col j)]
  refine (Finset.sum_le_sum ?_).trans (le_add_of_nonneg_right zero_le_one)
  intro j _
  rw [integral_finsetSum _ (fun i _ => (term j i).1)]
  exact Finset.sum_le_sum fun i _ => (term j i).2

end SpatialRDAttractor.Entry
