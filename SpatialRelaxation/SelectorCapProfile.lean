module

public import SpatialRelaxation.SelectorCapLimit

@[expose] public section

open MeasureTheory Filter Topology Real Set
open SpatialRDAttractor.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*} [∀ a, Fintype (ι a)]
    {D : Selection N A F e ι} {M : S → ℝ} {κ s δ : ℝ}

variable (reg : D.Regular (residentBox A M κ)) (cut : PhysicalCut A M κ s D.cut)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (env : ∀ l, ContinuousOn (fun u => (D.raw l u).mean D.T G I)
        (selectionDomain A (residentBox A M κ) s) ∧
      ∀ u ∈ selectionDomain A (residentBox A M κ) s, 0 ≤ (D.raw l u).mean D.T G I ∧
        (D.raw l u).mean D.T G I ≤ 1 ∧
        (0 < (D.raw l u).total → 0 < (D.raw l u).mean D.T G I))


variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (a : Fin n → ℝ) (mass : ∑ i, a i = 1) (b : (S → ℝ) → ℝ)
    {C : ℝ} (cb : ContinuousOn b (Ici 0)) (bb : ∀ x, 0 ≤ x → |b x| ≤ C)

noncomputable def profileCap (D : Selection N A F e ι) (G : (Fin n → ℝ) → ℝ)
    (I : Finset (Fin n)) (μ : Measure X) (a : Fin n → ℝ) (b : (S → ℝ) → ℝ)
    (δ : ℝ) (u : X → S → ℝ) :=
  averagedCap μ δ a (fun i v => (D.raw i v).kernel D.T G I δ) b u

include reg cut env mass cb bb

theorem Regular.profile_split (dp : 0 < δ) (du : δ ≤ 1) {u : X → S → ℝ}
    (mu : Measurable u) (nn : ∀ᵐ x ∂μ, ∀ i, 0 ≤ u x i) :
    let ν := Measure.pi (fun _ : Fin n => μ)
    let J := ∫ y, D.mainCap G I δ (u ∘ y) ∂ν
    D.profileCap G I μ a b δ u = J - (∫ x, b (u x) ∂μ) / (1+|log δ|) ∧
    |D.profileCap G I μ a b δ u - J| ≤ C / (1+|log δ|) ∧
    |D.profileCap G I μ a b δ u| ≤ 5 + C := by
  intro ν J
  let V := (Ici 0).indicator (D.mainCap G I δ)
  have eq (v) (h : 0 ≤ v) : V v = D.mainCap G I δ v := indicator_of_mem h _
  have bd (v) (hv : 0 ≤ v) : |V v| ≤ 5 := by
    have bounds := reg.mainCap_bounds cut G I env dp du hv
    rw [eq v hv,abs_of_nonneg bounds.1]
    exact bounds.2
  have sv := averagedCap_split μ δ a (fun i v => (D.raw i v).kernel D.T G I δ)
    b (fun l y => (D.raw l y).χ) (fun l y => (D.raw l y).mean D.T G I)
    V mass (fun _ _ _ => rfl) (reg.mainCap_measurable cut G I env dp)
    eq bd cb bb mu nn
  have nv : ∀ᵐ y ∂ν, 0 ≤ u ∘ y := eventually_all.mpr fun j =>
    (measurePreserving_eval (fun _ : Fin n => μ) j).quasiMeasurePreserving.ae nn
  have je : (∫ y, V (u ∘ y) ∂ν) = J := integral_congr_ae (nv.mono fun _ h => eq _ h)
  have sp : D.profileCap G I μ a b δ u = J - (∫ x, b (u x) ∂μ) / (1+|log δ|) :=
    sv.2.2.2.1.trans (congrArg (fun x => x - (∫ y, b (u y) ∂μ) / (1+|log δ|)) je)
  have cbnd : |∫ x, b (u x) ∂μ| ≤ C := by
    simpa using integral_mono_ae sv.2.1.abs (integrable_const C)
      (nn.mono fun x hx => bb (u x) hx) |>.trans' abs_integral_le_integral_abs
  have jb : |J| ≤ 5 := by
    rw [← je]
    refine abs_integral_le_integral_abs.trans ?_
    simpa using integral_mono_ae sv.1.abs (integrable_const (5:ℝ))
      (nv.mono fun y hy => bd (u ∘ y) hy)
  have db : |(∫ x, b (u x) ∂μ) / (1+|log δ|)| ≤ C / (1+|log δ|) := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 1+|log δ|)]
    exact div_le_div_of_nonneg_right cbnd (by positivity)
  refine ⟨sp,?_,?_⟩
  · rw [sp,sub_right_comm,sub_self,zero_sub,abs_neg]
    exact db
  rw [sp]
  exact (abs_sub _ _).trans (add_le_add jb (db.trans (div_le_self
    ((abs_nonneg _).trans cbnd) (le_add_of_nonneg_right (abs_nonneg _)))))

theorem Regular.profile_limit (k : Fin n) {u : X → S → ℝ}
    (mu : Measurable u) (pos : ∀ᵐ x ∂μ, ∀ i, 0 < u x i) :
    Tendsto (fun δ => D.profileCap G I μ a b δ u) (𝓝[>] 0) (𝓝 ((∫ x, D.cut (u x) ∂μ)^n)) := by
  have l := (reg.mainCap_integral cut G I env μ k mu pos).sub
    ((tendsto_const_nhds (x := ∫ x, b (u x) ∂μ)).div_atTop cap_normalizer_top)
  rw [sub_zero] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with δ hd hu
  exact (reg.profile_split cut G I env μ a mass b cb bb hd (le_of_lt hu) mu
    (pos.mono fun _ h i => (h i).le)).1.symm

theorem Regular.profile_constant (dp : 0 < δ) (du : δ ≤ 1) {z : S → ℝ} (zp : 0 ≤ z) :
    D.profileCap G I μ a b δ (fun _ => z) =
      D.mainCap G I δ (fun _ => z) - b z / (1+|log δ|) := by
  simpa only [Function.comp_def,integral_const,probReal_univ,one_smul] using
    (reg.profile_split cut G I env μ a mass b cb bb dp du (u := fun _ => z)
      measurable_const (Eventually.of_forall fun _ => zp)).1

theorem Regular.profile_continuity (dp : 0 < δ) (du : δ ≤ 1)
    {z : S → ℝ} (zp : 0 ≤ z) (u : ℕ → X → S → ℝ)
    (mu : ∀ j, Measurable (u j)) (nn : ∀ j, ∀ᵐ x ∂μ, ∀ i, 0 ≤ u j x i)
    (iu : ∀ j i, Integrable (fun x => u j x i) μ)
    (lim : ∀ i, Tendsto (fun j => ∫ x, |u j x i - z i| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun j => D.profileCap G I μ a b δ (u j)) atTop
      (𝓝 (D.profileCap G I μ a b δ (fun _ => z))) := by
  rw [reg.profile_constant cut G I env μ a mass b cb bb dp du zp]
  have bound (v) (hv : 0 ≤ v) : |D.mainCap G I δ v| ≤ 5 := by
    have h := reg.mainCap_bounds cut G I env dp du hv
    rw [abs_of_nonneg h.1]
    exact h.2
  have main := cone_kernel_limit (D.mainCap G I δ) (reg.mainCap_measurable cut G I env dp)
    zp (reg.mainCap_continuous cut G I env dp _ (fun _ => zp)) bound mu nn iu lim
  have corr := correction_limit b cb zp bb mu nn iu lim
  exact (main.sub (corr.div_const (1+|log δ|))).congr' (Eventually.of_forall fun j =>
    (reg.profile_split cut G I env μ a mass b cb bb dp du (mu j) (nn j)).1.symm)

end SpatialBarrier.Network.Selection

