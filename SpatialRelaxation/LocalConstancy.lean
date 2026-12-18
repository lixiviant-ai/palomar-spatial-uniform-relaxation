module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Connected.Basic

@[expose] public section

open MeasureTheory Set Filter Metric

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {f : (Fin n → ℝ) → ℝ}

/-- Fubini chooses a single base point whose translate agrees with it for
almost every sufficiently small displacement. Half the radius ensures the
entire smaller ball is reached using admissible displacements. -/
theorem translation_ball_const (hf : Measurable f) (x : Fin n → ℝ) {r : ℝ}
    (hr : 0 < r) (h : ∀ v : Fin n → ℝ, ‖v‖ < r →
      ∀ᵐ y ∂volume.restrict (ball x r), f (y + v) = f y) :
    ∃ c : ℝ, ∀ᵐ y ∂volume.restrict (ball x (r / 2)), f y = c := by
  have hm : MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | f (p.2 + p.1) = f p.2} :=
    measurableSet_eq_fun (hf.comp (measurable_snd.add measurable_fst)) (hf.comp measurable_snd)
  have allv : ∀ᵐ v ∂volume.restrict (ball (0 : Fin n → ℝ) r),
      ∀ᵐ y ∂volume.restrict (ball x (r/2)), f (y + v) = f y := by
    refine ae_restrict_of_forall_mem measurableSet_ball fun v hv =>
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (half_le_self hr.le)) (h v ?_)
    simpa only [mem_ball, dist_zero_right] using hv
  have ally : ∀ᵐ y ∂volume.restrict (ball x (r/2)),
      ∀ᵐ v ∂volume.restrict (ball (0 : Fin n → ℝ) r), f (y + v) = f y :=
    (Measure.ae_ae_comm (p := fun v y => f (y + v) = f y) hm).mp allv
  obtain ⟨y, hy, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (isOpen_ball.measure_pos volume (nonempty_ball.mpr (half_pos hr))).ne' ally
  have move := (measurePreserving_add_right volume (-y)).quasiMeasurePreserving.ae
    (ae_imp_of_ae_restrict hgood)
  refine ⟨f y, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae move] with z hz hmove
  have close : z + -y ∈ ball (0 : Fin n → ℝ) r := by
    rw [mem_ball, dist_zero_right, ← sub_eq_add_neg, ← dist_eq_norm]
    have d := dist_triangle z x y
    rw [dist_comm x y] at d
    exact d.trans_lt ((add_lt_add (mem_ball.mp hz) (mem_ball.mp hy)).trans_eq (add_halves r))
  simpa only [add_comm z (-y), ← add_assoc, add_neg_cancel, zero_add] using hmove close

set_option maxHeartbeats 650000 in
/-- Almost everywhere invariance for small translations, locally at every
point of a connected set, implies a single almost everywhere constant.
The neighborhoods in the hypothesis need not have a common radius. -/
theorem local_constancy {U : Set (Fin n → ℝ)} (hf : Measurable f)
    (conn : IsConnected U)
    (h : ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ∀ v : Fin n → ℝ, ‖v‖ < r →
      ∀ᵐ y ∂volume.restrict (ball x r), f (y + v) = f y) :
    ∃ c : ℝ, ∀ᵐ y ∂volume.restrict U, f y = c := by
  let V (c : ℝ) : Set (Fin n → ℝ) :=
    {x | ∃ B : Set (Fin n → ℝ), IsOpen B ∧ x ∈ B ∧ ∀ᵐ y ∂volume.restrict B, f y = c}
  have op (c : ℝ) : IsOpen (V c) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨B, hB, hx, he⟩
    exact ⟨B, fun y hy => ⟨B, hB, hy, he⟩, hB, hx⟩
  have agree {c d : ℝ} {x : Fin n → ℝ} (hc : x ∈ V c) (hd : x ∈ V d) : c = d := by
    obtain ⟨B, hb, hx, he⟩ := hc
    obtain ⟨W, hw, hx', he'⟩ := hd
    obtain ⟨y, _, hy, hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      ((hb.inter hw).measure_pos volume ⟨x,hx,hx'⟩).ne'
      ((ae_restrict_of_ae_restrict_of_subset inter_subset_left he).and
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right he'))
    exact hy.symm.trans hy'
  have cover (x : Fin n → ℝ) (hx : x ∈ U) : ∃ c, x ∈ V c := by
    obtain ⟨r, hr, allv⟩ := h x hx
    obtain ⟨c, hc⟩ := translation_ball_const hf x hr allv
    exact ⟨c, _, isOpen_ball, mem_ball_self (half_pos hr), hc⟩
  obtain ⟨x, hx⟩ := conn.nonempty
  obtain ⟨c, hc⟩ := cover x hx
  let W := ⋃ d : {d : ℝ // d ≠ c}, V d.val
  have dis : Disjoint (V c) W := by
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨d, hd⟩ := mem_iUnion.mp hy'
    exact d.property (agree hd hy)
  have union : U ⊆ V c ∪ W := by
    intro y hy
    obtain ⟨d, hd⟩ := cover y hy
    by_cases e : d = c
    · exact Or.inl (e ▸ hd)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨d, e⟩, hd⟩)
  have sub : U ⊆ V c :=
    (conn.isPreconnected.subset_or_subset (op c) (show IsOpen W from isOpen_iUnion fun d => op d.val)
      dis union).resolve_right (fun incl => Set.disjoint_left.mp dis hc (incl hx))
  have neighborhoods (y : U) : ∃ B : Set (Fin n → ℝ), IsOpen B ∧ y.val ∈ B ∧
      ∀ᵐ t ∂volume.restrict B, f t = c := sub y.property
  choose B hB hb he using neighborhoods
  obtain ⟨t, ht, ht'⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
    B hB (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hb _⟩)
  refine ⟨c, ae_restrict_of_ae_restrict_of_subset ht' ?_⟩
  exact (ae_restrict_biUnion_iff B ht _).mpr fun y _ => he y

end SpatialRDAttractor.Entry
