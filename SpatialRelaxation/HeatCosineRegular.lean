module

public import SpatialRelaxation.HeatCosineBound
public import SpatialRelaxation.HeatCompareDefs
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace SpatialRDAttractor.Cycle

variable {L l t δ : ℝ} {c : ℝ → ℝ}

theorem heatTerm_sq_summable (hl : 0 < l) (ht : 0 < t) :
    Summable (fun n : ℕ => ((n+1:ℕ):ℝ)^2 * heatTerm l t (n+1)) := by
  have a := (heatTerm_summable hl (half_pos ht)).mul_left (2/(l*t))
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (sq_nonneg _) (heatTerm_pos _ _ _).le)
    ?_ a
  intro n
  let k := ((n+1:ℕ):ℝ)^2
  have aux : k ≤ 2/(l*t) * exp (l*t*k/2) := by
    have b := add_one_le_exp (k*l*t/2)
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_right aux (heatTerm_pos _ _ _).le).trans_eq ?_
  unfold heatTerm k
  rw [mul_assoc,← exp_add]
  congr 2
  ring

def ModeFamily (F : ℕ → ℝ → ℝ → ℝ) : Prop :=
  (∀ n, Continuous (Function.uncurry (F n))) ∧
  ∀ δ : ℝ, 0 < δ → ∃ b : ℕ → ℝ, Summable b ∧ ∀ n t x, δ < t → ‖F n t x‖ ≤ b n

variable {F G : ℕ → ℝ → ℝ → ℝ}

theorem ModeFamily.summable (h : ModeFamily F) (ht : 0 < t) (x : ℝ) :
    Summable (fun n => F n t x) := by
  obtain ⟨_,s,b⟩ := h.2 _ (half_pos ht)
  exact Summable.of_norm_bounded s (fun n => b n t x (half_lt_self ht))

theorem ModeFamily.joint (h : ModeFamily F) (L : ℝ) :
    ContinuousOn (Function.uncurry (fun t x => ∑' n, F n t x)) (Ioi (0:ℝ) ×ˢ Icc 0 L) := by
  intro p hp
  have ht : 0 < p.1 := hp.1
  obtain ⟨_,s,b⟩ := h.2 _ (half_pos ht)
  have aux : ContinuousOn (fun q : ℝ × ℝ => ∑' n, F n q.1 q.2) {q | p.1/2 < q.1} :=
    continuousOn_tsum (f := fun n => Function.uncurry (F n))
      (fun n => (h.1 n).continuousOn) s (fun n q hq => b n q.1 q.2 hq)
  exact (aux.continuousAt (continuousAt_fst.preimage_mem_nhds (Ioi_mem_nhds
    (half_lt_self ht)))).continuousWithinAt

theorem ModeFamily.dt (h : ModeFamily F) (h' : ModeFamily G)
    (d : ∀ n x t, HasDerivAt (fun s => F n s x) (G n t x) t)
    (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => ∑' n, F n s x) (∑' n, G n t x) t := by
  obtain ⟨_,s,b⟩ := h'.2 _ (half_pos ht)
  have a : t ∈ Ioi (t/2) := half_lt_self ht
  exact hasDerivAt_tsum_of_isPreconnected (g := fun n y => F n y x) (g' := fun n y => G n y x)
    s isOpen_Ioi isPreconnected_Ioi (fun n y _ => d n x y) (fun n y hy => b n y x hy)
    a (h.summable ht x) a

theorem ModeFamily.dx (h : ModeFamily F) (h' : ModeFamily G)
    (d : ∀ n t x, HasDerivAt (F n t) (G n t x) x)
    (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun y => ∑' n, F n t y) (∑' n, G n t x) x := by
  obtain ⟨_,s,b⟩ := h'.2 _ (half_pos ht)
  exact hasDerivAt_tsum (g := fun n y => F n t y) (g' := fun n y => G n t y)
    s (fun n y => d n t y) (fun n y => b n t y (half_lt_self ht)) (h.summable ht x) x

theorem heatMode_family (hL : 0 < L) (hl : 0 < l)
    (ic : IntegrableOn c (Ioc 0 L)) (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x) :
    ModeFamily (fun n t x => heatMode L l c t x (n+1)) := by
  constructor
  · intro n
    simp only [heatMode,heatTerm,mode]
    fun_prop
  intro δ hd
  have hp := (abs_nonneg _).trans (cosineCoeff_bound hL ic nc 0)
  refine ⟨_,(heatTerm_summable hl hd).mul_left (2*cosineCoeff L c 0),?_⟩
  intro n t x h
  exact (heatMode_abs hL ic nc rfl l t x (n+1)).trans
    (mul_le_mul_of_nonneg_left (heatTerm_anti hl h.le _) (by positivity))

end SpatialRDAttractor.Cycle
