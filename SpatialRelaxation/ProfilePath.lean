module

public import SpatialRelaxation.ProfileRegular

@[expose] public section
open MeasureTheory Set Real Filter Topology
namespace SpatialRDAttractor.Entry
variable {S : Type*} [Fintype S] {J : Type*}

omit [Fintype S] in
theorem ModePath.clamped (y : ModePath S) (i : S) :
    Continuous (fun t : ℝ => y.value (max 0 t) i) := by
  have c : ContinuousOn (fun t => y.value t i) (Ici 0) := by
    intro x hx
    have p : 0 < x+1 := lt_of_le_of_lt hx (lt_add_one x)
    have cc : ContinuousOn (fun t => y.value t i) (Icc 0 (x+1)) := by
      simpa only [ModePath.value,uIcc_of_le p.le] using
        (primitiveAC (y.start i) (y.loc i _ p)).continuousOn
    exact (cc x ⟨hx,(lt_add_one _).le⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (ge_mem_nhds (lt_add_one x)))
  exact c.comp_continuous (continuous_const.max continuous_id) (fun t => le_max_left _ _)

theorem band_clamped (s : Finset J) (y : J → ModePath S) :
    Continuous (fun t : ℝ => bandSq s y (max 0 t)) :=
  continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
    ((y j).clamped i).pow 2

theorem profile_extend {F G : ℝ → ℝ} (cf : Continuous F) (cg : Continuous G)
    (ae : ∀ᵐ t : ℝ, 0 < t → F t ≤ G t) (t : ℝ) (ht : 0 ≤ t) : F t ≤ G t := by
  have ex (j : ℕ) : ∃ r ∈ Ioo t (t + 1/((j:ℝ)+1)), 0 < r → F r ≤ G r :=
    Measure.exists_mem_of_measure_ne_zero_of_ae
      ((Measure.measure_Ioo_pos volume).mpr (lt_add_of_pos_right _ (by positivity))).ne'
      (ae_restrict_of_ae ae)
  choose s mem good using ex
  have l := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
  rw [add_zero] at l
  have lim : Tendsto s atTop (𝓝 t) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
      (fun j => (mem j).1.le) (fun j => (mem j).2.le)
  exact le_of_tendsto_of_tendsto ((cf.tendsto t).comp lim) ((cg.tendsto t).comp lim)
    (Eventually.of_forall fun j => good j (ht.trans_lt (mem j).1))

end SpatialRDAttractor.Entry

