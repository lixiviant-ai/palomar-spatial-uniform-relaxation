module

public import SpatialRelaxation.CycleAsymptoticEntropy
public import SpatialRelaxation.CycleAsymptoticPath

@[expose] public section

open Real Filter Topology

namespace SpatialRDAttractor.Cycle

/-- Sharp homogeneous asymptotics in (6.2). The error in the second
species accounts for the entire leading term in both quantities. -/
theorem path_asymptotics {k γ α ε : ℝ} (hk : 0 < k) (hγ : k < γ)
    (hα : α ≠ 0) (hε : 0 < ε) (β : ℝ) :
    let v := path k γ α β ε
    let leading := fun t => |α| * k * ε ^ (-k/γ) * t * exp (-k*t)
    Tendsto (fun t => (∑ i, |v t i - 1|) / leading t) atTop (𝓝 1) ∧
    Tendsto (fun t => entropy 1 (v t) / ((leading t)^2 / 2)) atTop (𝓝 1) := by
  intro v leading
  let c := |α| * k * ε ^ (-k/γ)
  let r := fun t => t * exp (-k*t)
  have cp : 0 < c := mul_pos (mul_pos (abs_pos.mpr hα) hk) (rpow_pos_of_pos hε _)
  have eq (t : ℝ) : leading t = c * r t := mul_assoc _ _ _
  have rp : ∀ᶠ t in atTop, 0 < r t :=
    (eventually_gt_atTop 0).mono fun _ ht => mul_pos ht (exp_pos _)
  have ne := rp.mono fun _ ht => ht.ne'
  obtain ⟨a,b,d⟩ := path_scaled hk hγ hε α β
  have val : |α * k * ε ^ (-k/γ)| = c := by
    rw [abs_mul,abs_mul,abs_of_pos hk,abs_of_pos (rpow_pos_of_pos hε _)]
  constructor
  · have l := (a.abs.add (b.abs.add d.abs)).div_const c
    rw [abs_zero,zero_add,add_zero,val,div_self cp.ne'] at l
    refine l.congr' ?_
    filter_upwards [rp] with t ht
    change (|(v t 0-1)/r t| + (|(v t 1-1)/r t| + |(v t 2-1)/r t|))/c = _
    rw [eq,Fin.sum_univ_three]
    simp only [abs_div,abs_of_pos ht]
    ring
  · have ta := rel_scaled (x := fun t => v t 0) (linear_decay hk) ne a
    have tb := rel_scaled (x := fun t => v t 1) (linear_decay hk) ne b
    have td := rel_scaled (x := fun t => v t 2) (linear_decay hk) ne d
    have l := (ta.add (tb.add td)).div_const (c^2)
    rw [show (α*k*ε ^ (-k/γ))^2 = c^2 from (sq_abs _).symm.trans
      (congrArg (fun x : ℝ => x^2) val),zero_pow (by decide : 2 ≠ 0),
      zero_add,add_zero,div_self (pow_ne_zero 2 cp.ne')] at l
    refine l.congr fun t => ?_
    rw [eq,entropy,Fin.sum_univ_three]
    simp only [Pi.one_apply,r]
    ring

end SpatialRDAttractor.Cycle
