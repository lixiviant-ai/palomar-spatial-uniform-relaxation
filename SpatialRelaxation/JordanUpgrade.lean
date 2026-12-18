module

public import SpatialRelaxation.UniformDistance
public import SpatialRelaxation.StrongRepresentative

/-! Extension of a continuous entropy bound from almost every time to the
continuous L¹ representative, using Fatou on the full spatial profile. -/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B T : ℝ} {f : SpatialFlow S n}
    {v : S → ℝ → Lp ℝ 1 (domainMeasure U)}

private theorem approach_regular {P : ℝ → Prop} (full : ∀ᵐ t : ℝ, P t) (t : ℝ) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 t) ∧ ∀ j, t < s j ∧ P (s j) := by
  have ex (j : ℕ) : ∃ r ∈ Ioo t (t + 1/((j:ℝ)+1)), P r :=
    Measure.exists_mem_of_measure_ne_zero_of_ae
      ((Measure.measure_Ioo_pos volume).mpr (lt_add_of_pos_right _ (by positivity))).ne'
      (ae_restrict_of_ae full)
  choose s mem good using ex
  refine ⟨s,?_,fun j => ⟨(mem j).1,good j⟩⟩
  have l := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
  rw [add_zero] at l
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
    (fun j => (mem j).1.le) (fun j => (mem j).2.le)

/-- A continuous upper envelope valid at almost all late times holds at
every late time for the strong representative. A right-hand sequence
includes the first instant of the closed tail. -/
theorem Admitted.energy_upgrade (h : f.Admitted U N q lo hi B)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (hq : N.Balanced q) (hh : 0 < hi) (hb : 0 ≤ B)
    (hv : f.Represents U v) (tp : 0 ≤ T)
    {g : ℝ → ℝ} (cg : Continuous g)
    (tail : ∀ᵐ t : ℝ, T < t → f.energy U q t ≤ g t)
    (t : ℝ) (ht : T ≤ t) :
    let z := fun x i => v i t x
    Slice U z ∧ Integrable (fun x => entropy q (z x)) (domainMeasure U) ∧
      (∫ x, entropy q (z x) ∂domainMeasure U) ≤ g t := by
  intro z
  let μ := domainMeasure U
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨R,r⟩ := h.energyTimes op bd conn.nonempty hq hh hb
  obtain ⟨s,lim,reg⟩ := approach_regular (tail.and (r.full.and (ae_all_iff.mpr fun i => (hv i).2.2))) t
  have ts (j) := ht.trans_lt (reg j).1
  have ps (j) := tp.trans_lt (ts j)
  have mem (j) := (reg j).2.2.1 (ps j)
  have iu (j i) : Integrable (fun x => f.u (s j) x i) μ :=
    (L1.integrable_coeFn (v i (s j))).congr ((reg j).2.2.2 i (ps j))
  have mz : Measurable z := Measurable.of_eval fun i => (Lp.stronglyMeasurable (v i t)).measurable
  have iz (i) : Integrable (fun x => z x i) μ := L1.integrable_coeFn (v i t)
  let u (j : ℕ) (x : Fin n → ℝ) (i : S) := f.u (s j) x i - z x i
  have dist (i) : Tendsto (fun j => ∫ x, |u j x i - (0 : S → ℝ) i| ∂μ) atTop (𝓝 0) := by
    have a := tendsto_iff_dist_tendsto_zero.mp (((hv i).1.tendsto t).comp lim)
    refine a.congr fun j => ?_
    change dist (v i (s j)) (v i t) = _
    rw [L1.dist_eq_integral_dist]
    refine integral_congr_ae ?_
    filter_upwards [(reg j).2.2.2 i (ps j)] with x hx
    simp only [u,z,Pi.zero_apply,sub_zero,Real.dist_eq,hx]
  obtain ⟨σ,ms,conv⟩ := slice_constant_subseq (μ := μ) (u := u) (z := 0)
    (fun j i => (iu j i).sub (iz i)) dist
  let w (j) := f.u (s (σ j))
  have cv : ∀ᵐ x ∂μ, Tendsto (fun j => w j x) atTop (𝓝 (z x)) := by
    filter_upwards [conv] with x hx
    simpa only [zero_add,sub_add_cancel] using
      (show Tendsto (fun j => w j x - z x) atTop (𝓝 0) from hx).add_const (z x)
  have nw (j) : ∀ᵐ x ∂μ, ∀ i, 0 ≤ w j x i := r.nn _ (mem _)
  have nz : ∀ᵐ x ∂μ, ∀ i, 0 ≤ z x i := by
    filter_upwards [cv,ae_all_iff.mpr nw] with x hx nn i
    exact ge_of_tendsto (tendsto_pi_nhds.mp hx i) (Eventually.of_forall fun j => nn j i)
  have fin (j) : Integrable (fun x => entropy q (w j x)) μ := r.fin _ (mem _)
  have nonneg (j) : ∀ᵐ x ∂μ, 0 ≤ entropy q (w j x) :=
    (nw j).mono fun _ hx => Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i)
  have below (j) : (∫ x, entropy q (w j x) ∂μ) ≤ g (s (σ j)) :=
    (reg (σ j)).2.1 (ts _)
  have env : Tendsto (fun j => g (s (σ j))) atTop (𝓝 (g t)) :=
    (cg.tendsto t).comp (lim.comp ms.tendsto_atTop)
  have gp : 0 ≤ g t :=
    ge_of_tendsto env (Eventually.of_forall fun j =>
      (integral_nonneg_of_ae (nonneg j)).trans (below j))
  let F (j : ℕ) (x : Fin n → ℝ) := ENNReal.ofReal (entropy q (w j x))
  have m (j) : AEMeasurable (F j) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (fin j).aemeasurable
  have bnd : (∫⁻ x, ENNReal.ofReal (entropy q (z x)) ∂μ) ≤ ENNReal.ofReal (g t) := by
    refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le' (u := atTop) m).trans ?_)
    · filter_upwards [cv] with x hx
      exact (ENNReal.tendsto_ofReal (((continuous_entropy hq.1).tendsto _).comp hx)).liminf_eq.symm.le
    refine (liminf_le_liminf ?_).trans (ENNReal.tendsto_ofReal env).liminf_eq.le
    filter_upwards with j
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (fin j) (nonneg j)]
    exact ENNReal.ofReal_le_ofReal (below j)
  have nonneg_z : ∀ᵐ x ∂μ, 0 ≤ entropy q (z x) :=
    nz.mono fun _ hx => Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i)
  have me := ENNReal.continuous_ofReal.measurable.comp ((continuous_entropy hq.1).measurable.comp mz)
  have a := integrable_toReal_of_lintegral_ne_top me.aemeasurable
    (bnd.trans_lt ENNReal.ofReal_lt_top).ne
  have i : Integrable (fun x => entropy q (z x)) μ :=
    a.congr (nonneg_z.mono fun _ hx => ENNReal.toReal_ofReal hx)
  refine ⟨⟨mz,nz,iz⟩,i,(ENNReal.ofReal_le_ofReal_iff gp).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal i nonneg_z]
  exact bnd

end SpatialRDAttractor.Entry.SpatialFlow
