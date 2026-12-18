module

public import SpatialRelaxation.SelectorClosure

@[expose] public section

open MeasureTheory Real Filter Set Topology

namespace SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B γ : ℝ}

/-- Young's inequality on the square roots. The parameter can be chosen
after the tolerance is given and before choosing a solution. -/
private theorem root_young {x b t : ℝ} (nx : 0 ≤ x) (pb : 0 < b) (pt : 0 < t) :
    t*|x-b| ≤ (t+1)*rel b x + t^2*b := by
  have h := mul_le_mul_of_nonneg_left (root_rel nx pb) (show 0 ≤ t+1 by positivity)
  have ex := congrArg (fun a => t*a) (sq_sqrt nx)
  have eb := congrArg (fun a => t*a) (sq_sqrt pb.le)
  have eb' := congrArg (fun a => t^2*a) (sq_sqrt pb.le)
  rcases le_total b x with l | l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)]
    linarith only [h,ex,eb,eb',sq_nonneg ((√x-√b)-t*√b)]
  · rw [abs_of_nonpos (sub_nonpos.mpr l)]
    linarith only [h,ex,eb,eb',sq_nonneg ((√x-√b)+t*√b),
      mul_nonneg pt.le (sq_nonneg (√x-√b))]

noncomputable def distanceTo (f : SpatialFlow S n) (U : Set (Fin n → ℝ)) (q : S → ℝ) (t : ℝ) :=
  ∑ i, ∫ x, |f.u t x i-q i| ∂domainMeasure U

theorem energy_distance [IsProbabilityMeasure (domainMeasure U)]
    {f : SpatialFlow S n} {t a : ℝ} (pa : 0 < a) (hq : ∀ i, 0 < q i)
    (sl : Slice U (f.u t)) (fin : Integrable (fun x => entropy q (f.u t x)) (domainMeasure U)) :
    a*f.distanceTo U q t ≤ (a+1)*f.energy U q t + a^2 * ∑ i, q i := by
  let μ := domainMeasure U
  have i (j) : Integrable (fun x => |f.u t x j-q j|) μ :=
    ((sl.2.2 j).sub (integrable_const _)).abs
  have l := (integrable_finsetSum Finset.univ (fun j _ => i j)).const_mul a
  have r := (fin.const_mul (a+1)).add (integrable_const (a^2 * ∑ j, q j))
  have b := integral_mono_ae l r (by
    filter_upwards [sl.2.1] with x hx
    simp only [Pi.add_apply,entropy,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => root_young (hx j) (hq j) pa)
  simp only [Pi.add_apply] at b
  erw [integral_const_mul,integral_finsetSum _ (fun j _ => i j),
    integral_add (fin.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul] at b
  exact b

/-- Simultaneous entropy and L¹ control on a common tail. Each flow
may have its own null set of exceptional times. -/
theorem uniform_regular_both (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hq : N.Balanced q) (hl : 0 < lo) (hh : 0 < hi) (hb : 0 ≤ B) (hg : 0 < γ)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ f : SpatialFlow S n, f.Admitted U N q lo hi B → f.Margin U N γ →
      ∀ᵐ t : ℝ, T ≤ t → Slice U (f.u t) ∧ f.energy U q t < ε ∧ f.distanceTo U q t < ε := by
  let _ := domainProbability op bd conn.nonempty
  let Q := ∑ j, q j
  have qp : 0 ≤ Q := Finset.sum_nonneg fun j _ => (hq.1 j).le
  let a := ε / (2*(Q+1))
  have pa : 0 < a := by unfold a; positivity
  have eq : a*(2*(Q+1)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨T,_,tail⟩ := uniform_regular op bd conn lip hq hl hh hb hg
    (min ε (a*ε/2/(a+1))) (lt_min ep (by positivity))
  refine ⟨max 1 T,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro f h m
  obtain ⟨D,r⟩ := h.energyTimes op bd conn.nonempty hq hh hb
  filter_upwards [r.full,tail f h m] with t reg st
  intro lt₀
  obtain ⟨one,tt⟩ := max_le_iff.mp lt₀
  have mem := reg (zero_lt_one.trans_le one)
  have mv : Measurable (f.u t) := h.data.mu.comp (measurable_const.prodMk measurable_id)
  have sl : Slice U (f.u t) := ⟨mv,r.nn _ mem,
    entropy_integrable_coord hq.1 mv.aemeasurable (r.nn _ mem) (r.fin _ mem)⟩
  obtain ⟨ee,small⟩ := lt_min_iff.mp (st tt)
  refine ⟨sl,ee,(mul_lt_mul_iff_right₀ pa).mp ((energy_distance pa hq.1 sl (r.fin _ mem)).trans_lt ?_)⟩
  have k := (lt_div_iff₀ (by positivity : 0 < a+1)).mp small
  change (a+1)*f.energy U q t + a^2*Q < a*ε
  linarith only [k,congrArg (fun x => a*x) eq,sq_nonneg a]

omit [Fintype E] in
theorem seeded_margin {f : SpatialFlow S n}
    (hs : N.Seeded (fun i => ∫ x, f.initial x i ∂domainMeasure U)) :
    ∃ γ : ℝ, 0 < γ ∧ f.Margin U N γ := by
  classical
  have ev (Z : Finset S) : ∀ᶠ γ in 𝓝[>] (0:ℝ), N.Siphon Z →
      γ ≤ ∑ i ∈ Z, ∫ x, f.initial x i ∂domainMeasure U := by
    by_cases hz : N.Siphon Z
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (hs Z hz))] with y hy using fun _ => hy
    exact Eventually.of_forall fun _ h => (hz h).elim
  exact ((eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and
    (eventually_all.mpr ev)).exists

/-- A seeded trajectory in the balanced class converges in essential
time in both gauges. This statement is invariant under changing null slices. -/
theorem seeded_essential (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hq : N.Balanced q) (hl : 0 < lo) (hh : 0 < hi) (hb : 0 ≤ B)
    {f : SpatialFlow S n} (h : f.Admitted U N q lo hi B)
    (hs : N.Seeded (fun i => ∫ x, f.initial x i ∂domainMeasure U)) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
      ∀ᵐ t : ℝ, T ≤ t → Slice U (f.u t) ∧ f.energy U q t < ε ∧ f.distanceTo U q t < ε := by
  intro ε ep
  obtain ⟨γ,hg,m⟩ := seeded_margin (f := f) hs
  obtain ⟨T,tp,tail⟩ := uniform_regular_both op bd conn lip hq hl hh hb hg ep
  exact ⟨T,tp,tail f h m⟩

end SpatialRDAttractor.Entry.SpatialFlow
