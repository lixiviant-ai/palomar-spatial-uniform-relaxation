module

public import SpatialRelaxation.ClassicalGreenRoot
public import SpatialRelaxation.ClassicalPositive
public import SpatialRelaxation.StrongAttraction

@[expose] public section
open MeasureTheory Set Filter Real Topology
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi : ℝ} {u V : ℝ → (Fin n → ℝ) → S → ℝ}

noncomputable def greenFlow (d : S → ℝ) (u : ℝ → (Fin n → ℝ) → S → ℝ) : SpatialFlow S n :=
  ⟨fun _ _ => spatialDiagonal n d,0,u 0,u,greenRoot u⟩

/-- Admission follows from scalar Green identities, a positive initial
profile and compatibility. No entropy estimate on the evolution is assumed. -/
theorem ClassicalGreen.admitted (h : ClassicalGreen U N d u V)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hq : N.Balanced q) (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi)
    (init : ∀ x ∈ closure U, ∀ i, 0 < u 0 x i)
    (cls : N.SameClass (fun i => ∫ x, u 0 x i ∂domainMeasure U) q) :
    ∃ B : ℝ, 0 ≤ B ∧ (greenFlow d u).Admitted U N q lo hi B := by
  let _ := domainProbability op bd ne
  have pos := classical_green_positive h op bd ne (fun i => hl.trans_le (hd i).1) init
  have ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u 0 x i :=
    (domainSupport op).mono fun x hx i => (init x (subset_closure hx) i).le
  have fi := green_integrable op bd ((continuous_entropy hq.1).comp (h.cx 0).continuous)
  refine ⟨∫ x, entropy q (u 0 x) ∂domainMeasure U,
    integral_nonneg_of_ae (ini.mono fun _ hx => Finset.sum_nonneg fun i _ =>
      rel_nonneg (hx i) (hq.1 i)),⟨?_,(h.cx 0).continuous.measurable,ini,fi,?_,
        h.roots op bd ne pos,le_rfl,cls⟩⟩
  · exact ⟨h.weak op bd pos,⟨U,bd,domainSupport op⟩,h.cu.measurable,
      h.root_measurable,measurable_const,fun _ _ => ae_of_all _ fun _ =>
        elliptic_diagonal n hl lh hd,fun T _ => h.energy op bd pos T⟩
  exact ae_of_all _ fun t ht => (domainSupport op).mono (h.nn t ht)

/-- The continuous representative can be taken to equal the original
classical trajectory on every slice, even at exceptional times. -/
theorem ClassicalGreen.represents (h : ClassicalGreen U N d u V)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty) :
    ∃ v, (greenFlow d u).Represents U v ∧ ∀ i t,
      ⇑(v i t) =ᵐ[domainMeasure U] fun x => u t x i := by
  let _ := domainProbability op bd ne
  have ic (i : S) (t : ℝ) : Integrable (fun x => u t x i) (domainMeasure U) :=
    green_integrable op bd ((continuous_apply i).comp (h.cx t).continuous)
  let v := fun i t => (ic i t).toL1 _
  have eq (i t) : ⇑(v i t) =ᵐ[domainMeasure U] fun x => u t x i := (ic i t).coeFn_toL1
  refine ⟨v,fun i => ⟨?_,eq i 0,ae_of_all _ fun t _ => eq i t⟩,eq⟩
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_dist_tendsto_zero.mpr
  let F := fun r x => dist (u r x i) (u t x i)
  have cf : Continuous (Function.uncurry F) :=
    ((continuous_apply i).comp h.cu).dist
      (((continuous_apply i).comp (h.cx t).continuous).comp continuous_snd)
  obtain ⟨B,b⟩ := ((isCompact_Icc (a := t-1) (b := t+1)).prod
    bd.isCompact_closure).exists_bound_of_continuousOn cf.continuousOn
  have lim : Tendsto (fun r => ∫ x, F r x ∂domainMeasure U) (𝓝 t)
      (𝓝 (∫ x, F t x ∂domainMeasure U)) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := F) (fun _ => B)
      (Eventually.of_forall fun r =>
        (cf.comp (continuous_const.prodMk continuous_id')).aestronglyMeasurable)
      ?_ (integrable_const _) ?_
    · filter_upwards [Icc_mem_nhds (sub_one_lt t) (lt_add_one t)] with r hr
      exact (domainSupport op).mono fun x hx => b (r,x) ⟨hr,subset_closure hx⟩
    exact ae_of_all _ fun x =>
      (cf.comp (continuous_id'.prodMk (continuous_const (y := x)))).continuousAt
  rw [show (∫ x, F t x ∂domainMeasure U) = 0 by simp [F]] at lim
  refine lim.congr fun r => ?_
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [eq i r,eq i t] with x hx hy
  simp [F,hx,hy]

end SpatialRDAttractor.Entry
