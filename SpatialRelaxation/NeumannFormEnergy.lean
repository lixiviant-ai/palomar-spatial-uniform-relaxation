module

public import SpatialRelaxation.NeumannForm

@[expose] public section

open MeasureTheory Set Filter Topology

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}

theorem domainL2_norm_sq (v : DomainL2 U) :
    ‖v‖^2 = ∫ x, (v x)^2 ∂domainMeasure U := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,sq]

private theorem jet_norm (v : JetL2 U) :
    ‖v‖^2 = ‖v.fst‖^2 + ∫ x, ∑ i, (v.snd i x)^2 ∂domainMeasure U := by
  rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2,
    integral_finsetSum _ (fun i _ => (Lp.memLp (v.snd i)).integrable_sq)]
  simp only [domainL2_norm_sq]

theorem form_norm_sq (v : neumannForm U) :
    ‖v‖^2 = ‖formInclusion U v‖^2 + ∫ x, ∑ i, (v.val.snd i x)^2 ∂domainMeasure U :=
  jet_norm v.val

private theorem jet_distance {v w : JetL2 U} {f g : (Fin n → ℝ) → ℝ}
    {a : (Fin n → ℝ) → Fin n → ℝ}
    (hf : v.fst =ᵐ[domainMeasure U] f)
    (ha : ∀ i, v.snd i =ᵐ[domainMeasure U] (fun x => a x i))
    (hg : w.fst =ᵐ[domainMeasure U] g)
    (hb : ∀ i, w.snd i =ᵐ[domainMeasure U] (fun x => coordGradient g x i)) :
    dist w v ^ 2 = (∫ x, (f x - g x)^2 ∂domainMeasure U) +
      ∫ x, ∑ i, (coordGradient g x i - a x i)^2 ∂domainMeasure U := by
  rw [dist_eq_norm,jet_norm,domainL2_norm_sq]
  congr 1
  · apply integral_congr_ae
    have e : ⇑(w-v).fst =ᵐ[domainMeasure U] g - f :=
      (Lp.coeFn_sub w.fst v.fst).trans (hg.sub hf)
    filter_upwards [e] with x hx
    rw [hx,Pi.sub_apply,sub_sq_comm]
  · apply integral_congr_ae
    have e (i) : ⇑((w-v).snd i) =ᵐ[domainMeasure U] (fun x => coordGradient g x i - a x i) :=
      (Lp.coeFn_sub (w.snd i) (v.snd i)).trans ((hb i).sub (ha i))
    filter_upwards [ae_all_iff.mpr e] with x hx
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun z : ℝ => z^2) (hx i))

/-- Changing representatives does not change the closed graph. -/
theorem mem_neumannForm_iff {v : JetL2 U} {f : (Fin n → ℝ) → ℝ}
    {a : (Fin n → ℝ) → Fin n → ℝ}
    (hf : v.fst =ᵐ[domainMeasure U] f)
    (ha : ∀ i, v.snd i =ᵐ[domainMeasure U] (fun x => a x i)) :
    v ∈ neumannForm U ↔ SobolevGradient (domainMeasure U) f a := by
  change v ∈ closure (smoothJets U : Set (JetL2 U)) ↔ _
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨w,hw,lim⟩
    change ∀ j, ∃ g : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 g ∧
      (w j).fst =ᵐ[domainMeasure U] g ∧
      ∀ i, (w j).snd i =ᵐ[domainMeasure U] (fun x => coordGradient g x i) at hw
    choose g sm hg hb using hw
    have l := (tendsto_iff_dist_tendsto_zero.mp lim).pow 2
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at l
    refine ⟨(Lp.memLp v.fst).ae_eq hf,fun i => (Lp.memLp (v.snd i)).ae_eq (ha i),
      g,sm,fun j => (Lp.memLp (w j).fst).ae_eq (hg j),
      fun j i => (Lp.memLp ((w j).snd i)).ae_eq (hb j i),?_,?_⟩
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
        (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (fun j => ?_)
      rw [jet_distance hf ha (hg j) (hb j)]
      exact le_add_of_nonneg_right (integral_nonneg fun _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
        (fun _ => integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (fun j => ?_)
      rw [jet_distance hf ha (hg j) (hb j)]
      exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  · rintro ⟨_,_,g,sm,hg,hb,lv,ld⟩
    let w (j) : JetL2 U := WithLp.toLp 2 ((hg j).toLp,WithLp.toLp 2 (fun i => (hb j i).toLp))
    refine ⟨w,fun j => ⟨g j,sm j,(hg j).coeFn_toLp,fun i => (hb j i).coeFn_toLp⟩,?_⟩
    have eq (j) : dist (w j) v ^ 2 = (∫ x, (f x - g j x)^2 ∂domainMeasure U) +
        ∫ x, ∑ i, (coordGradient (g j) x i - a x i)^2 ∂domainMeasure U :=
      jet_distance (w := w j) hf ha (hg j).coeFn_toLp (fun i => (hb j i).coeFn_toLp)
    have lim := (lv.add ld).sqrt
    simp only [← eq,Real.sqrt_sq dist_nonneg,zero_add,Real.sqrt_zero] at lim
    exact tendsto_iff_dist_tendsto_zero.mpr lim

theorem form_gradient (v : neumannForm U) :
    SobolevGradient (domainMeasure U) (formInclusion U v) (fun x i => v.val.snd i x) :=
  (mem_neumannForm_iff (v := v.val) (a := fun x i => v.val.snd i x)
    (ae_eq_refl _) (fun _ => ae_eq_refl _)).mp v.property

theorem SobolevGradient.exists_form {f : (Fin n → ℝ) → ℝ}
    {a : (Fin n → ℝ) → Fin n → ℝ} (h : SobolevGradient (domainMeasure U) f a) :
    ∃ v : neumannForm U, formInclusion U v =ᵐ[domainMeasure U] f ∧
      ∀ i, v.val.snd i =ᵐ[domainMeasure U] (fun x => a x i) := by
  let v : JetL2 U := WithLp.toLp 2 (h.1.toLp,WithLp.toLp 2 (fun i => (h.2.1 i).toLp))
  have e := h.1.coeFn_toLp
  have d (i) := (h.2.1 i).coeFn_toLp
  exact ⟨⟨v,(mem_neumannForm_iff (v := v) (a := a) e d).mpr h⟩,e,d⟩

end SpatialRDAttractor.Entry
