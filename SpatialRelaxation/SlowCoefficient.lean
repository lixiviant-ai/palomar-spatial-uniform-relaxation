module

public import SpatialRelaxation.SlowWeighted

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {A : Module.End ℂ V} {c : ℂ} {α C t : ℝ} {v y : ℝ → V}

noncomputable def primaryTail (A : Module.End ℂ V) (c : ℂ) (v : ℝ → V) (t : ℝ) :=
  ∫ s in Ioi t, primary A c (jordanOperator A (t-s) (v s))

noncomputable def primaryStart (A : Module.End ℂ V) (c : ℂ) (v : ℝ → V) (x : V) :=
  primary A c x + primaryTail A c v 0

theorem primary_comm (hc : c ∈ jordanSpectrum A) (t : ℝ) (x : V) :
    jordanOperator A t (primary A c x) = primary A c (jordanOperator A t x) := by
  rw [primary_left A hc,primary_right A hc]

namespace WeightedPath
theorem tail_estimate (h : WeightedPath A α v y) (hc : c ∈ jordanSpectrum A)
    (cp : 0 < C)
    (b : ∀ t : ℝ, t ≤ 0 → ∀ x : V, ‖jordanPart A c t x‖ ≤ C*exp (-α*t)*‖x‖)
    (tp : 0 ≤ t) :
    IntegrableOn (fun s => primary A c (jordanOperator A (t-s) (v s))) (Ioi t) ∧
    ‖primaryTail A c v t‖ ≤ C*exp (-α*t)*weightedCost α v :=
  h.estimate hc cp (Ioi_subset_Ioi tp) measurableSet_Ioi
    (fun _ hs => b _ (sub_nonpos.mpr (le_of_lt hs)))

theorem primaryStart_mem (h : WeightedPath A α v y) (hc : c ∈ jordanSpectrum A)
    (slow : -α < c.re) (x : V) : primaryStart A c v x ∈ A.maxGenEigenspace c := by
  let _ := FiniteDimensional.complete ℂ V
  obtain ⟨D,dp,b⟩ := jordanPart_backward A α c slow
  have i := (h.tail_estimate hc dp b le_rfl).1
  have e : primary A c (primaryTail A c v 0) = primaryTail A c v 0 := by
    unfold primaryTail
    rw [← (primary A c).integral_comp_comm i]
    exact integral_congr_ae (ae_of_all _ fun _ => jordanProj_same A (jordanProj_mem A c _))
  unfold primaryStart
  exact Submodule.add_mem _ (jordanProj_mem A c x) (by rw [← e]; exact jordanProj_mem A c _)

/-- The correction after propagation is the negative of the remaining
backwards integral. The growing inverse is used only on the slow space. -/
theorem primary_identity (h : WeightedPath A α v y) (hc : c ∈ jordanSpectrum A)
    (slow : -α < c.re) (tp : 0 < t) :
    primary A c (y t) - jordanOperator A t (primaryStart A c v (y 0)) =
      -primaryTail A c v t := by
  let _ := FiniteDimensional.complete ℂ V
  obtain ⟨D,dp,b⟩ := jordanPart_backward A α c slow
  have i := (h.tail_estimate hc dp b le_rfl).1
  have u : Ioi (0:ℝ) = Ioc 0 t ∪ Ioi t := by
    ext s
    simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · exact fun hs => (le_or_gt s t).imp (fun st => ⟨hs,st⟩) id
    exact fun hs => hs.elim And.left (fun ht => tp.trans ht)
  have dis : Disjoint (Ioc (0:ℝ) t) (Ioi t) :=
    disjoint_left.mpr fun _ hs ht => (not_lt.mpr hs.2) ht
  have eq : jordanOperator A t (primaryTail A c v 0) =
      (∫ s in Ioc 0 t, primary A c (jordanOperator A (t-s) (v s))) + primaryTail A c v t := by
    unfold primaryTail
    rw [← (jordanOperator A t).integral_comp_comm i]
    simp only [primary_comm hc,jordanOperator_add,zero_sub,← sub_eq_add_neg]
    have left := (primary A c).integrable_comp (jordan_integrable A t (h.loc t tp))
    have right := (h.tail_estimate hc dp b tp.le).1
    rw [u,setIntegral_union dis measurableSet_Ioi left right]
  rw [h.projected c tp,primaryStart,map_add,primary_comm hc,eq]
  abel

end WeightedPath
end SpatialRDAttractor.Entry

