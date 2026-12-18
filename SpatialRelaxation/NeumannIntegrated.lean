module

public import SpatialRelaxation.NeumannWindow

@[expose] public section
open MeasureTheory Set Filter Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi B r : ℝ} {f : SpatialFlow S n}

noncomputable def modalPair (N : Network S E) (q d : S → ℝ) (b : NeumannBasis U)
    (s : Finset b.ι) (r : ℝ) (y : b.ι → ModePath S) (t : ℝ) :=
  r*(∑ j ∈ s, ∑ i, (y j).value t i^2) +
    ∑ j ∈ s, ∑ i, (y j).value t i * blockAction N q d (b.μ j) ((y j).value t) i

theorem modalPair_continuous (N : Network S E) (q d : S → ℝ) (b : NeumannBasis U)
    (s : Finset b.ι) (r : ℝ) (y : b.ι → ModePath S) {T : ℝ} (tp : 0 < T) :
    ContinuousOn (modalPair N q d b s r y) (Icc 0 T) := by
  have c (j i) : ContinuousOn (fun t => (y j).value t i) (Icc 0 T) := by
    rw [← uIcc_of_le tp.le]
    exact ((y j).ac i T tp).continuousOn
  unfold modalPair
  refine ContinuousOn.add (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ =>
    continuousOn_finsetSum _ fun i _ => (c j i).pow 2)) (continuousOn_finsetSum _ fun j _ =>
    continuousOn_finsetSum _ fun i _ => (c j i).mul ?_)
  unfold blockAction Network.reactionOp Network.complexPair
  refine ContinuousOn.sub (continuousOn_finsetSum _ fun _ _ => ?_) (continuousOn_const.mul (c j i))
  exact (continuousOn_const.mul (continuousOn_finsetSum _ fun k _ =>
    continuousOn_const.mul (c j k))).mul continuousOn_const

theorem integrated_gap_uniform
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi)
    (hd : ∀ i, lo ≤ d i) (rp : 0 < r) (b : NeumannBasis U)
    (s : Finset b.ι) (hz : b.zero ∈ s)
    (high : ∀ j ∉ s, ∀ i, r ≤ b.μ j * d i)
    (M : b.ι → ℝ) (mp : ∀ j, 0 < M j) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 0 ≤ B → ∀ f : SpatialFlow S n,
    f.Admitted U N q lo hi B → f.A = (fun _ _ => spatialDiagonal n d) →
    ∀ y : b.ι → ModePath S, (∀ j, ∀ᵐ t : ℝ, 0 < t → CoefficientControl N b j q (M j) (f.u t) ((y j).value t)) →
    ∃ R : Set ℝ, f.EnergyTimes U N q B R ∧
      ∀ a ∈ insert (0:ℝ) R, ∀ t ∈ R, a ≤ t → f.traceEnergy U q a ≤ 1 →
        f.energy U q t + (∫ v in Ioc a t,
          2*r*f.energy U q v - modalPair N q d b s r y v -
            C*f.energy U q v^rootOrder n) ≤ f.traceEnergy U q a := by
  let L := ∑ j ∈ s, M j
  have lm (j) (hj : j ∈ s) : M j ≤ L :=
    Finset.single_le_sum (fun i _ => (mp i).le) hj
  obtain ⟨C,cp,est⟩ := b.cutoff_gap op bd ne lip hq hl hd rp ((mp _).trans_le (lm _ hz)) s hz high
  refine ⟨C,cp,?_⟩
  intro B hb f h ha y ctl
  obtain ⟨R,reg,win⟩ := h.small_window op bd ne hq hh hb ha
  refine ⟨R,reg,?_⟩
  intro a ar t tr at' small
  apply (win a ar t tr at' small).2 _ _ _ (modalPair_continuous N q d b s r y (reg.positive t tr))
  filter_upwards [reg.full,(ae_restrict_iff' measurableSet_Ioi).mp h.grad,
    ae_all_iff.mpr (fun j : s => ctl j.val)] with v rv gv cv vp hu
  have vr := rv vp
  have ep : 0 ≤ f.energy U q v := integral_nonneg_of_ae ((reg.nn v vr).mono fun _ hx =>
    Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i))
  have size : ∀ j ∈ s, CoefficientControl N b j q L (f.u v) ((y j).value v) := by
    intro j hj i
    obtain ⟨u,w,z⟩ := cv ⟨j,hj⟩ vp i
    have m := mul_le_mul_of_nonneg_right (lm j hj) ep
    exact ⟨u.trans (mul_le_mul_of_nonneg_right (lm j hj) (Real.sqrt_nonneg _)),w.trans m,z.trans m⟩
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (est _ _ (fun j => (y j).value v) (reg.nn _ vr) (gv vp) (reg.fin _ vr) (reg.cls _ vr) size hu)
  unfold modalPair SpatialFlow.energy
  exact le_of_eq (by ring)

theorem SpatialFlow.Admitted.integrated_gap (h : f.Admitted U N q lo hi B)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi) (hb : 0 ≤ B) (ha : f.A = fun _ _ => spatialDiagonal n d)
    (hd : ∀ i, lo ≤ d i) (rp : 0 < r) (b : NeumannBasis U)
    (s : Finset b.ι) (hz : b.zero ∈ s)
    (high : ∀ j ∉ s, ∀ i, r ≤ b.μ j * d i) (y : b.ι → ModePath S)
    (M : b.ι → ℝ) (mp : ∀ j, 0 < M j)
    (ctl : ∀ j, ∀ᵐ t : ℝ, 0 < t → CoefficientControl N b j q (M j) (f.u t) ((y j).value t)) :
    ∃ (C : ℝ) (R : Set ℝ), 0 < C ∧ f.EnergyTimes U N q B R ∧
      ∀ a ∈ insert (0:ℝ) R, ∀ t ∈ R, a ≤ t → f.traceEnergy U q a ≤ 1 →
        f.energy U q t + (∫ v in Ioc a t,
          2*r*f.energy U q v - modalPair N q d b s r y v -
            C*f.energy U q v^rootOrder n) ≤ f.traceEnergy U q a := by
  obtain ⟨C,cp,law⟩ := integrated_gap_uniform op bd ne lip hq hl hh hd rp b s hz high M mp
  obtain ⟨R,reg,win⟩ := law B hb f h ha y ctl
  exact ⟨C,R,cp,reg,win⟩

end SpatialRDAttractor.Entry

