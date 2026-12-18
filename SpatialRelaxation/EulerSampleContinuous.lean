module

public import SpatialRelaxation.EulerGridNode
public import SpatialRelaxation.EulerGridSlope

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {u : ℝ × (Fin n → ℝ) → ℝ} {τ K : ℝ}

private theorem sample_size (tp : 0 < τ) (j : ℕ) : 0 < volume.real (gridCell τ j) := by
  unfold gridCell
  rw [Real.volume_real_Ico_of_le (by rw [add_mul,one_mul]; exact le_add_of_nonneg_right tp.le),
    add_mul,one_mul,add_sub_cancel_left]
  exact tp

private theorem sample_abs (tp : 0 < τ) (j : ℕ) (x : Fin n → ℝ)
    (b : ∀ t ∈ gridCell τ j, |u (t,x)| ≤ K) : |eulerCell (gridCell τ j) u x| ≤ K := by
  have sp := sample_size tp j
  let _ : IsFiniteMeasure (volume.restrict (gridCell τ j)) := by unfold gridCell; infer_instance
  rw [eulerCell,abs_mul,abs_of_pos (inv_pos.mpr sp),inv_mul_le_iff₀ sp]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← smul_eq_mul,← setIntegral_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _) ?_
  exact (ae_restrict_mem measurableSet_Ico).mono b

theorem euler_sample_bound (tp : 0 < τ) (m : ℕ) (kp : 0 ≤ K)
    (bu : ∀ z, |u z| ≤ K) (j : ℕ) (x : Fin n → ℝ) :
    |gridNode τ m 0 0 u j x| ≤ K := by
  cases j with
  | zero => simpa [gridNode] using kp
  | succ j =>
    by_cases hj : j < m
    · simpa only [gridNode,ite_eq_left hj,zero_add] using sample_abs (u := u) tp j x
        (fun t _ => bu (t,x))
    simpa [gridNode,hj] using kp

/-- Every fixed offset of the grid index samples a shrinking cell at an
interior time. The endpoint conventions eventually play no role. -/
theorem euler_sample_continuous {T t : ℝ} {h : ℕ → ℝ} {m : ℕ → ℕ}
    (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0)) (mt : ∀ j, (m j:ℝ)*h j = T)
    (l : ℕ) (cu : Continuous u) (tp : 0 < t) (tt : t < T) (x : Fin n → ℝ) :
    Tendsto (fun j => gridNode (h j) (m j) 0 0 u (⌊t/h j⌋₊+l) x) atTop (𝓝 (u (t,x))) := by
  let q := fun j => ⌊t/h j⌋₊+l
  have rq : Tendsto (fun j => (q j:ℝ)*h j) atTop (𝓝 t) := by
    simpa only [q,Nat.cast_add,add_mul,mul_zero,add_zero] using
      (euler_grid_left hp ht tp.le).add (ht.const_mul (l:ℝ))
  have lq := rq.sub ht
  rw [sub_zero] at lq
  have cx : Continuous (fun s => u (s,x)) := cu.comp (continuous_id.prodMk continuous_const)
  refine Metric.tendsto_nhds.mpr fun ε ep => ?_
  obtain ⟨δ,dp,close⟩ := Metric.continuousAt_iff.mp (cx.continuousAt (x := t)) (ε/2) (half_pos ep)
  filter_upwards [rq.eventually (lt_mem_nhds tp),rq.eventually (gt_mem_nhds tt),
    lq.eventually (lt_mem_nhds (sub_lt_self t dp)),
    rq.eventually (gt_mem_nhds (lt_add_of_pos_right t dp))] with j pos last lo hi
  change 0 < (q j:ℝ)*h j at pos
  change (q j:ℝ)*h j < T at last
  change t-δ < (q j:ℝ)*h j-h j at lo
  change (q j:ℝ)*h j < t+δ at hi
  change dist (gridNode (h j) (m j) 0 0 u (q j) x) (u (t,x)) < ε
  rw [← mt j] at last
  have small : q j < m j := by exact_mod_cast lt_of_mul_lt_mul_right last (hp j).le
  cases e : q j with
  | zero => simp [e] at pos
  | succ k =>
    rw [e] at small lo hi
    simp only [Nat.cast_succ,add_mul,one_mul,add_sub_cancel_right] at lo hi
    rw [gridNode,ite_eq_left (Nat.lt_of_succ_lt small),zero_add,Real.dist_eq]
    have b := sample_abs (u := fun z => u z-u (t,x)) (K := ε/2) (hp j) k x
    have bound : ∀ s ∈ gridCell (h j) k, |u (s,x)-u (t,x)| ≤ ε/2 := by
      intro s hs
      have a := hs.2
      rw [add_mul,one_mul] at a
      have lt : dist s t < δ := by
        rw [Real.dist_eq,abs_lt]
        constructor <;> linarith only [lo,hi,hs.1,a]
      simpa only [Real.dist_eq] using (close lt).le
    have r := b bound
    have ic : IntegrableOn (fun s => u (s,x)) (gridCell (h j) k) :=
      (cx.integrableOn_Icc).mono_set Ico_subset_Icc_self
    let _ : IsFiniteMeasure (volume.restrict (gridCell (h j) k)) := by
      unfold gridCell
      infer_instance
    rw [eulerCell,integral_sub ic (integrable_const _),setIntegral_const,smul_eq_mul,
      mul_sub,inv_mul_cancel_left₀ (sample_size (hp j) k).ne'] at r
    exact r.trans_lt (half_lt_self ep)

/-- The fixed offset eventually avoids both exterior node conventions. -/
theorem euler_sample_inside {T t : ℝ} {h : ℕ → ℝ} {m : ℕ → ℕ}
    (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0)) (mt : ∀ j, (m j:ℝ)*h j = T)
    (l : ℕ) (tp : 0 < t) (tt : t < T) :
    ∀ᶠ j in atTop, 0 < ⌊t/h j⌋₊+l ∧ ⌊t/h j⌋₊+l ≤ m j := by
  let q := fun j => ⌊t/h j⌋₊+l
  have rq : Tendsto (fun j => (q j:ℝ)*h j) atTop (𝓝 t) := by
    simpa only [q,Nat.cast_add,add_mul,mul_zero,add_zero] using
      (euler_grid_left hp ht tp.le).add (ht.const_mul (l:ℝ))
  filter_upwards [rq.eventually (lt_mem_nhds tp),rq.eventually (gt_mem_nhds tt)] with j pos last
  change 0 < (q j:ℝ)*h j at pos
  change (q j:ℝ)*h j < T at last
  rw [← mt j] at last
  have small : q j < m j := by exact_mod_cast lt_of_mul_lt_mul_right last (hp j).le
  refine ⟨Nat.pos_of_ne_zero ?_,small.le⟩
  intro hz
  change q j = 0 at hz
  simp [hz] at pos

end SpatialRDAttractor.Entry
