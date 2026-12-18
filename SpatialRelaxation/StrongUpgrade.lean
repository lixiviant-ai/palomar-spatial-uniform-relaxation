module

public import SpatialRelaxation.UniformDistance
public import SpatialRelaxation.StrongTrace

/-! Extension of simultaneous tail bounds from almost every time to the
continuous L¹ representative, using Fatou on the full spatial profile. -/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B ε T : ℝ} {f : SpatialFlow S n}
    {v w : S → ℝ → Lp ℝ 1 (domainMeasure U)}

private theorem approach {P : ℝ → Prop} (full : ∀ᵐ t : ℝ, P t) (t : ℝ) :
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

omit [Fintype S] in
theorem strong_unique
    (hrep : ∀ i, Continuous (v i) ∧
      (⇑(v i 0) =ᵐ[domainMeasure U] fun x => f.initial x i) ∧
      ∀ᵐ t : ℝ, 0 < t → ⇑(v i t) =ᵐ[domainMeasure U] fun x => f.u t x i)
    (hrep' : ∀ i, Continuous (w i) ∧
      (⇑(w i 0) =ᵐ[domainMeasure U] fun x => f.initial x i) ∧
      ∀ᵐ t : ℝ, 0 < t → ⇑(w i t) =ᵐ[domainMeasure U] fun x => f.u t x i)
    (i : S) (t : ℝ) (ht : 0 ≤ t) : v i t = w i t := by
  obtain ⟨s,lim,g⟩ := approach ((hrep i).2.2.and (hrep' i).2.2) t
  have eq (j) : v i (s j) = w i (s j) := by
    have p := ht.trans_lt (g j).1
    exact Lp.ext (((g j).2.1 p).trans ((g j).2.2 p).symm)
  exact tendsto_nhds_unique
    ((((hrep i).1.tendsto t).comp lim).congr eq) (((hrep' i).1.tendsto t).comp lim)

private theorem pass_density {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : ℕ → X → S → ℝ} {z : X → S → ℝ} (mz : Measurable z)
    (nz : ∀ᵐ x ∂μ, ∀ i, 0 ≤ z x i)
    (conv : ∀ᵐ x ∂μ, Tendsto (fun j => u j x) atTop (𝓝 (z x)))
    (ep : 0 ≤ ε) (F : (S → ℝ) → ℝ) (c : Continuous F)
    (nn : ∀ y : S → ℝ, (∀ i, 0 ≤ y i) → 0 ≤ F y)
    (nu : ∀ j, ∀ᵐ x ∂μ, ∀ i, 0 ≤ u j x i)
    (fin : ∀ j, Integrable (fun x => F (u j x)) μ)
    (small : ∀ j, (∫ x, F (u j x) ∂μ) < ε) :
    Integrable (fun x => F (z x)) μ ∧ (∫ x, F (z x) ∂μ) ≤ ε := by
  let g (j : ℕ) (x : X) := ENNReal.ofReal (F (u j x))
  have mg (j) : AEMeasurable (g j) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (fin j).aemeasurable
  have bnd : (∫⁻ x, ENNReal.ofReal (F (z x)) ∂μ) ≤ ENNReal.ofReal ε := by
    refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le' (u := atTop) mg).trans ?_)
    · filter_upwards [conv] with x hx
      exact (ENNReal.tendsto_ofReal ((c.tendsto _).comp hx)).liminf_eq.symm.le
    · refine liminf_le_of_frequently_le' (Eventually.of_forall fun j => ?_).frequently
      unfold g
      rw [← ofReal_integral_eq_lintegral_ofReal (fin j) ((nu j).mono fun x h => nn _ h)]
      exact ENNReal.ofReal_le_ofReal (small j).le
  have m := ENNReal.continuous_ofReal.measurable.comp (c.measurable.comp mz)
  have a := integrable_toReal_of_lintegral_ne_top m.aemeasurable
    (bnd.trans_lt ENNReal.ofReal_lt_top).ne
  have i : Integrable (fun x => F (z x)) μ :=
    a.congr (nz.mono fun _ h => ENNReal.toReal_ofReal (nn _ h))
  refine ⟨i,(ENNReal.ofReal_le_ofReal_iff ep).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal i (nz.mono fun _ h => nn _ h)]
  exact bnd

/-- At any prescribed time in the tail, approach from regular times on
the right. The entropy is lower semicontinuous under strong L¹ convergence. -/
theorem Admitted.strong_upgrade (h : f.Admitted U N q lo hi B)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (hq : N.Balanced q) (hh : 0 < hi) (hb : 0 ≤ B)
    (hrep : ∀ i, Continuous (v i) ∧
      (⇑(v i 0) =ᵐ[domainMeasure U] fun x => f.initial x i) ∧
      ∀ᵐ t : ℝ, 0 < t → ⇑(v i t) =ᵐ[domainMeasure U] fun x => f.u t x i)
    (tp : 0 < T)
    (tail : ∀ᵐ t : ℝ, T ≤ t → Slice U (f.u t) ∧ f.energy U q t < ε ∧ f.distanceTo U q t < ε)
    (t : ℝ) (ht : T ≤ t) :
    let z := fun x i => v i t x
    Slice U z ∧ Integrable (fun x => entropy q (z x)) (domainMeasure U) ∧
      (∫ x, entropy q (z x) ∂domainMeasure U) ≤ ε ∧
      (∑ i, ∫ x, |z x i - q i| ∂domainMeasure U) ≤ ε := by
  intro z
  let μ := domainMeasure U
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨R,r⟩ := h.energyTimes op bd conn.nonempty hq hh hb
  obtain ⟨s,lim,g⟩ := approach (tail.and (r.full.and (ae_all_iff.mpr fun i => (hrep i).2.2))) t
  have ts (j) := ht.trans (g j).1.le
  have ps (j) := tp.trans_le (ts j)
  have sl (j) := ((g j).2.1 (ts j)).1
  have mz : Measurable z := Measurable.of_eval fun i => (Lp.stronglyMeasurable (v i t)).measurable
  have iz (i) : Integrable (fun x => z x i) μ := L1.integrable_coeFn (v i t)
  let u (j : ℕ) (x : Fin n → ℝ) (i : S) := f.u (s j) x i - z x i
  have dist (i) : Tendsto (fun j => ∫ x, |u j x i - (0 : S → ℝ) i| ∂μ) atTop (𝓝 0) := by
    have a := tendsto_iff_dist_tendsto_zero.mp (((hrep i).1.tendsto t).comp lim)
    refine a.congr fun j => ?_
    change dist (v i (s j)) (v i t) = _
    rw [L1.dist_eq_integral_dist]
    refine integral_congr_ae ?_
    filter_upwards [(g j).2.2.2 i (ps j)] with x hx
    simp only [u,z,Pi.zero_apply,sub_zero,Real.dist_eq,hx]
  obtain ⟨σ,_,conv⟩ := slice_constant_subseq (μ := μ) (u := u) (z := 0)
    (fun j i => ((sl j).2.2 i).sub (iz i)) dist
  let w (j) := f.u (s (σ j))
  have cv : ∀ᵐ x ∂μ, Tendsto (fun j => w j x) atTop (𝓝 (z x)) := by
    filter_upwards [conv] with x hx
    simpa only [zero_add,sub_add_cancel] using
      (show Tendsto (fun j => w j x - z x) atTop (𝓝 0) from hx).add_const (z x)
  have nw (j) : ∀ᵐ x ∂μ, ∀ i, 0 ≤ w j x i := (sl (σ j)).2.1
  have nz : ∀ᵐ x ∂μ, ∀ i, 0 ≤ z x i := by
    filter_upwards [cv,ae_all_iff.mpr nw] with x hx nn i
    exact ge_of_tendsto (tendsto_pi_nhds.mp hx i) (Eventually.of_forall fun j => nn j i)
  have iw (j i) : Integrable (fun x => |w j x i - q i|) μ :=
    (((sl (σ j)).2.2 i).sub (integrable_const _)).abs
  have ep : 0 ≤ ε := le_trans (Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => abs_nonneg _) (((g 0).2.1 (ts 0)).2.2.le)
  obtain ⟨fi,b⟩ := pass_density mz nz cv ep (entropy q) (continuous_entropy hq.1)
    (fun _ p => Finset.sum_nonneg fun i _ => rel_nonneg (p i) (hq.1 i)) nw
    (fun j => r.fin _ ((g (σ j)).2.2.1 (ps _))) (fun j => ((g (σ j)).2.1 (ts _)).2.1)
  refine ⟨⟨mz,nz,iz⟩,fi,b,?_⟩
  have d := pass_density mz nz cv ep (fun y => ∑ i, |y i - q i|) (by fun_prop)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) nw
    (fun j => integrable_finsetSum _ fun i _ => iw j i) (fun j => by
      rw [integral_finsetSum _ fun i _ => iw j i]
      exact ((g (σ j)).2.1 (ts _)).2.2)
  have idist (i) : Integrable (fun x => |z x i - q i|) μ :=
    ((iz i).sub (integrable_const (q i))).abs
  rw [← integral_finsetSum _ fun i _ => idist i]
  exact d.2

end SpatialRDAttractor.Entry.SpatialFlow
