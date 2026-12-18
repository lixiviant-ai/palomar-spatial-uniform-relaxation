module

public import SpatialRelaxation.EulerBlendLimit

@[expose] public section
open Set
namespace SpatialRDAttractor.Entry

theorem cell_ramp_range (τ : ℝ) (j : ℕ) (t : ℝ) :
    cellRamp τ j t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

/-- Inside a half-open cell the blend is exactly the convex combination
of its endpoint values, including the left endpoint. -/
theorem euler_blend_local {τ T t : ℝ} (tp : 0 < τ) (m : ℕ) (mt : (m:ℝ)*τ = T)
    (ht : t ∈ Ico (0:ℝ) T) (b : ℕ → ℝ) :
    let j := ⌊t/τ⌋₊
    let s := cellRamp τ j t
    nodeBlend m (cellRamp τ) b t = (1-s)*b j + s*b (j+1) := by
  intro j s
  have lo : (j:ℝ)*τ ≤ t := (le_div_iff₀ tp).mp (Nat.floor_le (div_nonneg ht.1 tp.le))
  have hi : t < ((j:ℝ)+1)*τ := (div_lt_iff₀ tp).mp (Nat.lt_floor_add_one (t/τ))
  have jm : j+1 ≤ m := by
    have a : (j:ℝ) < m := (mul_lt_mul_iff_left₀ tp).mp (lo.trans_lt (ht.2.trans_eq mt.symm))
    exact Nat.succ_le_of_lt (by exact_mod_cast a)
  have full (i : ℕ) (r : ℝ) (hr : ((i:ℝ)+1)*τ ≤ r) : cellRamp τ i r = 1 := by
    have a : 1 ≤ (r-i*τ)/τ := by
      rw [le_div_iff₀ tp]
      linarith only [hr]
    rw [cellRamp,min_eq_left a,max_eq_right zero_le_one]
  have tail (i : ℕ) (ei : j+1 ≤ i) : cellRamp τ i t = 0 := by
    have a : (j:ℝ)+1 ≤ i := by exact_mod_cast ei
    have h : t ≤ i*τ := hi.le.trans (mul_le_mul_of_nonneg_right a tp.le)
    exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h) tp.le))
  have reduce (l : ℕ) (hl : j+1 ≤ l) :
      nodeBlend l (cellRamp τ) b t = nodeBlend (j+1) (cellRamp τ) b t := by
    induction l, hl using Nat.le_induction with
    | base => rfl
    | succ l hl ih =>
      rw [← ih,nodeBlend,nodeBlend,Finset.sum_range_succ,tail l hl,zero_mul,add_zero]
  have last : nodeBlend (j+1) (cellRamp τ) b t =
      nodeBlend j (cellRamp τ) b t + s*(b (j+1)-b j) := by
    rw [nodeBlend,nodeBlend,Finset.sum_range_succ,add_assoc]
  rw [reduce m jm,last,nodeBlend_end tp full b j lo]
  ring

end SpatialRDAttractor.Entry
