module

public import SpatialRelaxation.TensorModes
public import SpatialRelaxation.EulerCompact
public import SpatialRelaxation.TensorSpatialBudget

@[expose] public section
open MeasureTheory Set Real Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {H lo hi R T : ℝ} {q : S → ℝ} {φ : (S → ℝ) → ℝ}
    {τ h : ℕ → ℝ} {u : (Fin n → ℝ) → S → ℝ}

theorem tensor_test_cauchy (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (lp : 0 < lo)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport φ) (hn : 0 ≤ H)
    (b : NeumannBasis U) (p : ∀ m, TensorPath U N q lo hi R (τ m) H)
    (conv : ∀ i, ∀ᵐ t : ℝ, ∃ y : ℝ,
      Tendsto (fun j => eulerProbe φ (b.e i) ((p j).sliceAt t)) atTop (𝓝 y)) (T : ℝ) :
    Tendsto (fun z : ℕ × ℕ => ∫ x, (φ (((p z.1).sliceAt x.1).val x.2) -
      φ (((p z.2).sliceAt x.1).val x.2))^2 ∂cylMeasure U T) atTop (𝓝 0) := by
  let _ := domainProbability op bd ne
  let f := fun i m t => eulerProbe φ (b.e i) ((p m).sliceAt t)
  have mf (i m) : Measurable (f i m) := by
    have g : Measurable (fun j : ℕ => eulerProbe φ (b.e i) ((p m).w (j+1))) :=
      measurable_of_countable _
    exact g.comp (Nat.floor_mono.measurable.comp (measurable_id'.div_const (τ m)))
  have bf (i) : ∃ B : ℝ, ∀ m t, |f i m t| ≤ B := by
    obtain ⟨B,_,_,h⟩ := tensor_mode_bounds (hi := hi) (R := R) op bd ne lip hq lp
      sm kg hn b i
    exact ⟨B,fun m _ => (h _ (p m)).1 _⟩
  obtain ⟨C,h⟩ := tensor_time_gradient (U := U) (hi := hi) (R := R) sm kg hq lp
  choose a grad est using fun m => h _ H (p m)
  refine euler_tail_limit (B := 4*(C*H)) (fun _ => integral_nonneg fun _ => sq_nonneg _) ?_
  intro M mp
  obtain ⟨s,hs⟩ := b.band M
  have high : ∀ i ∉ s, M ≤ b.μ i := fun i hi => le_of_not_ge fun h => hi ((hs i).mpr h)
  refine ⟨_,euler_modal_limit s f mf bf conv T,?_⟩
  intro z
  rw [(p z.1).cyl_square (p z.2) T sm kg]
  exact euler_integrated_tail b mp s high (grad z.1) (grad z.2)
    (est z.1 T).1 (est z.2 T).1 (est z.1 T).2 (est z.2 T).2 (euler_modal_int s f mf bf T z)

theorem tensor_tests_ae {I : Type*} [Countable I] {h : ℕ → ℝ}
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (lp : 0 < lo)
    (φ : I → (S → ℝ) → ℝ) (sm : ∀ l, ContDiff ℝ ∞ (φ l))
    (kg : ∀ l, HasCompactSupport (φ l)) (hn : 0 ≤ H)
    (p : ∀ m, TensorPath U N q lo hi R (h m) H) (tu : ∀ m, h m ≤ 1) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k : ℕ, ∀ᵐ z ∂cylMeasure U k, ∀ i,
      ∃ y : ℝ, Tendsto (fun j => φ i ((p (σ j)).profile z)) atTop (𝓝 y) := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨b⟩ := neumann_basis op bd conn lip
  obtain ⟨s,inc,limit⟩ := tensor_modes_select op bd conn.nonempty lip hq
    lp φ sm kg hn b p tu
  let μ := fun a : ℕ × I => cylMeasure U a.1
  let f := fun a : ℕ × I => fun j z => φ a.2 ((p (s j)).profile z)
  obtain ⟨r,ir,ae⟩ := euler_fast μ f
    (fun a j => (p (s j)).test_mem a.1 (sm a.2) (kg a.2))
    (fun a => tensor_test_cauchy op bd conn.nonempty lip hq lp (sm a.2) (kg a.2)
      hn b (τ := fun j => h (s j)) (fun j => p (s j)) (limit a.2) a.1)
  exact ⟨s ∘ r,inc.comp ir,fun k => ae_all_iff.mpr fun i => ae (k,i)⟩

theorem tensor_compact (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (lp : 0 < lo)
    (hn : 0 ≤ H) (p : ∀ m, TensorPath U N q lo hi R (h m) H) (tu : ∀ m, h m ≤ 1) :
    ∃ (σ : ℕ → ℕ) (v : ℝ × (Fin n → ℝ) → S → ℝ), StrictMono σ ∧ Measurable v ∧
      (∀ x i, 0 ≤ v x i) ∧ ∀ k : ℕ, ∀ᵐ x ∂cylMeasure U k,
        Tendsto (fun j => (p (σ j)).profile x) atTop (𝓝 (v x)) := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨φ,sm,kg,sep⟩ := euler_separate S
  obtain ⟨σ,inc,conv⟩ := tensor_tests_ae op bd conn lip hq lp φ sm kg hn p tu
  let u := fun j => (p (σ j)).profile
  have mu (j) : Measurable (u j) := (p (σ j)).slice_measurable
  obtain ⟨v,mv,nv,lim⟩ := euler_measurable_limit u mu
  refine ⟨σ,v,inc,mv,nv,?_⟩
  intro k
  have nn (j) := (p (σ j)).cyl_nn k
  have en (j) := (p (σ j)).cyl_energy hq lp k
  have freq := euler_frequent hq.1 mu nn (fun j => (en j).1) (fun j => (en j).2)
  filter_upwards [conv k,freq,ae_all_iff.mpr nn] with x cx fx nx
  exact lim x nx (sep (fun j => u j x) fx cx)

theorem tensor_approximation (C : ℝ → ℕ → TensorSlab U S lo hi R) (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (lp : 0 < lo)
    (mu : Measurable u) (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (fin : Integrable (fun x => entropy q (u x)) (domainMeasure U)) :
    let H := ∫ x, entropy q (u x) ∂domainMeasure U
    ∃ (h : ℕ → ℝ) (p : ∀ j, TensorPath U N q lo hi R (h j) H)
      (v : ℝ × (Fin n → ℝ) → S → ℝ),
      (∀ j, (p j).C = C (h j)) ∧ (∀ j, ∃ k : ℕ, (k:ℝ)*h j = 1) ∧ Tendsto h atTop (𝓝 0) ∧ (∀ j, h j ≤ 1) ∧
      (∀ x, ∀ᶠ j in atTop, ((p j).w 0).val x = u x) ∧
      Measurable v ∧ (∀ x i, 0 ≤ v x i) ∧
      ∀ k : ℕ, ∀ᵐ x ∂cylMeasure U k,
        Tendsto (fun j => (p j).profile x) atTop (𝓝 (v x)) := by
  intro H
  let h := fun j : ℕ => 1 / ((j:ℝ)+1)
  have hp (j) : 0 < h j := by unfold h; positivity
  have hu (j) : h j ≤ 1 := one_div_le_one_div_of_le one_pos
    (show (1:ℝ) ≤ (j:ℝ)+1 from le_add_of_nonneg_left (Nat.cast_nonneg _)) |>.trans (by norm_num)
  have pos : 0 ≤ H := by
    apply integral_nonneg_of_ae
    filter_upwards [nn] with x hx
    exact Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i)
  choose p coeff init using fun j => tensor_paths op bd conn.nonempty hq
    lp (C (h j)) mu nn fin (hp j) j
  obtain ⟨σ,v,inc,mv,nv,cv⟩ := tensor_compact op bd conn lip hq lp pos p hu
  refine ⟨h ∘ σ,fun j => p (σ j),v,fun j => coeff (σ j),?_,
    tendsto_one_div_add_atTop_nhds_zero_nat.comp inc.tendsto_atTop,fun j => hu (σ j),
    ?_,mv,nv,cv⟩
  · intro j
    refine ⟨σ j + 1,?_⟩
    simp only [Function.comp_apply,h,Nat.cast_add,Nat.cast_one]
    field_simp
  intro x
  filter_upwards [inc.tendsto_atTop.eventually (euler_truncate_eq hq.1 mu nn x)] with j hj
  rw [init]
  exact hj

end SpatialRDAttractor.Entry

