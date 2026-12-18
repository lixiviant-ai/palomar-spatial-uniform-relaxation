module

public import SpatialRelaxation.HeatGuarantee
public import SpatialRelaxation.CycleFlow

@[expose] public section

open MeasureTheory Filter Set Topology Real
namespace SpatialRDAttractor.Cycle

/-- Spatially constant solutions with nonzero deviations and nontrivial
catalyst dynamics belong to the interval class for any diffusivities. -/
theorem interval_path {k g ε α β L M : ℝ} (hk : 0 < k) (hg : 0 < g)
    (he : 0 < ε) (hu : ε ≤ 1) (hl : 0 < L)
    (ha : |α| ≤ M) (hb : |β| ≤ M) (Da Db Dc : ℝ) :
    ∃ w : IntervalSolution L Da Db Dc k g M ε,
      ∀ t x, w.a t x = path k g α β ε t 0 ∧ w.b t x = path k g α β ε t 1 ∧
        w.c t x = path k g α β ε t 2 := by
  let p := path k g α β ε
  let u := fun (i : Fin 3) t => p t i
  let d := fun (i : Fin 3) t => (network hk hg).field (p t) i
  have der (i) (t) (ht : 0 ≤ t) : HasDerivAt (u i) (d i t) t :=
    hasDerivAt_pi.mp (path_deriv hk hg he ht α β) i
  have co (i) : ContinuousOn (u i) (Ioi 0) :=
    fun t h => (der i t (le_of_lt h)).continuousAt.continuousWithinAt
  have dc (i) : ContinuousOn (d i) (Ioi 0) := by
    have a := co 0
    have b := co 1
    have c := co 2
    unfold d
    simp_rw [field hk hg]
    fin_cases i
    · exact (continuousOn_const.mul c).mul (continuousOn_const.sub a)
    · exact (continuousOn_const.mul c).mul (a.sub b)
    exact (continuousOn_const.mul c).mul (continuousOn_const.sub c)
  have sc (i) := scalar_classical L (f := u i) (d := d i)
    (fun t ht => der i t ht.le) (dc i)
  have tr (i) := scalar_trace L (der i 0 le_rfl).continuousAt
  have eq : u 2 0 = ε := by simp [u,p,path_zero]
  refine ⟨⟨fun t _ => u 0 t,fun t _ => u 1 t,fun t _ => u 2 t,
    fun _ => u 0 0,fun _ => u 1 0,fun _ => u 2 0,fun t _ => d 0 t,0,0,
    fun t _ => d 1 t,0,0,fun t _ => d 2 t,0,0,sc 0,sc 1,sc 2,tr 0,tr 1,tr 2,
    ?_,?_,?_,?_,?_,?_,?_,?_⟩,fun _ _ => ⟨rfl,rfl,rfl⟩⟩
  · exact Eventually.of_forall fun _ => by simpa [u,p,path_zero] using ha
  · exact Eventually.of_forall fun _ => by simpa [u,p,path_zero] using hb
  · exact Eventually.of_forall fun _ => by rw [eq]; exact ⟨he.le,hu⟩
  · rw [eq,cosineCoeff_zero]
    simp [Measure.real,Real.volume_Ioc,hl.le]
    field_simp
  · refine ⟨0,le_rfl,fun t ht _ _ => ?_⟩
    rw [neg_zero]
    exact div_nonneg (mul_nonneg he.le (exp_pos _).le) (scale_pos hg he ht.le).le
  all_goals intro t _ x _; simp [d,u,field]

/-- The all-flat row of the comparison table, with its prescribed means. -/
theorem flat_interval :
    ∃ w : IntervalSolution 0.003 0.000000001 0.0000000008 0.0000000005
      0.002 0.005 0.5 0.000001, ∀ t x,
        w.a t x = path 0.002 0.005 0.4 0 0.000001 t 0 ∧
        w.b t x = path 0.002 0.005 0.4 0 0.000001 t 1 ∧
        w.c t x = path 0.002 0.005 0.4 0 0.000001 t 2 := by
  apply interval_path <;> norm_num

end SpatialRDAttractor.Cycle

