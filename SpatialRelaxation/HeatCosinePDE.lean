module

public import SpatialRelaxation.HeatCosineRegular

@[expose] public section

open MeasureTheory Set Filter Topology Real
namespace SpatialRDAttractor.Cycle
noncomputable section

variable {L l D : ℝ} {c : ℝ → ℝ}

def heatMode2 (L l : ℝ) (c : ℝ → ℝ) (a : ℝ) (n : ℕ) (t x : ℝ) :=
  -a * ((n+1:ℕ):ℝ)^2 * heatMode L l c t x (n+1)

def heatModeX (L l : ℝ) (c : ℝ → ℝ) (n : ℕ) (t x : ℝ) :=
  2 * cosineCoeff L c (n+1) * heatTerm l t (n+1) *
    (-sin (((n+1:ℕ):ℝ)*(π/L)*x) * (((n+1:ℕ):ℝ)*(π/L)))

theorem heatMode2_family (hL : 0 < L) (hl : 0 < l)
    (ic : IntegrableOn c (Ioc 0 L)) (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x) (a : ℝ) :
    ModeFamily (heatMode2 L l c a) := by
  constructor
  · intro n
    unfold heatMode2 heatMode heatTerm mode
    fun_prop
  intro δ hd
  have hp := (abs_nonneg _).trans (cosineCoeff_bound hL ic nc 0)
  refine ⟨_,(heatTerm_sq_summable hl hd).mul_left (|a| *(2*cosineCoeff L c 0)),?_⟩
  intro n t x h
  rw [heatMode2,norm_mul,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg ((n+1:ℕ):ℝ))]
  have b := (heatMode_abs hL ic nc rfl l t x (n+1)).trans
    (mul_le_mul_of_nonneg_left (heatTerm_anti hl h.le _) (by positivity))
  exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ |a| * ((n+1:ℕ):ℝ)^2)).trans_eq (by ring)

theorem heatModeX_family (hL : 0 < L) (hl : 0 < l)
    (ic : IntegrableOn c (Ioc 0 L)) (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x) :
    ModeFamily (heatModeX L l c) := by
  constructor
  · intro n
    unfold heatModeX heatTerm
    fun_prop
  intro δ hd
  have hp := (abs_nonneg _).trans (cosineCoeff_bound hL ic nc 0)
  refine ⟨_,(heatTerm_sq_summable hl hd).mul_left (π/L*(2*cosineCoeff L c 0)),?_⟩
  intro n t x h
  have b : ((n+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ)^2 := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [heatModeX,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos (heatTerm_pos _ _ _),
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_neg,abs_of_pos
    (by positivity : 0 < ((n+1:ℕ):ℝ)*(π/L))]
  have p := heatTerm_pos l t (n+1)
  have m := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
    (cosineCoeff_bound hL ic nc (n+1)) (by norm_num : (0:ℝ) ≤ 2)) (heatTerm_anti hl h.le (n+1))
    p.le (by positivity)) (mul_le_mul (abs_sin_le_one (((n+1:ℕ):ℝ)*(π/L)*x))
    (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ π/L)) (by positivity) zero_le_one)
    (by positivity) (by have := heatTerm_pos l δ (n+1); positivity)
  exact m.trans_eq (by ring)

theorem cosineHeat_classical (hL : 0 < L) (hl : 0 < l)
    (ic : IntegrableOn c (Ioc 0 L)) (nc : ∀ᵐ x ∂volume.restrict (Ioc 0 L), 0 ≤ c x)
    (eq : l = D*(π/L)^2) :
    ∃ ut ux uxx, Classical L (cosineHeat L l c) ut ux uxx ∧
      ∀ t, 0 < t → ∀ x ∈ Icc 0 L, ut t x = D*uxx t x := by
  have h := heatMode_family hL hl ic nc
  have ht := heatMode2_family hL hl ic nc l
  have hx := heatModeX_family hL hl ic nc
  have hxx := heatMode2_family hL hl ic nc ((π/L)^2)
  refine ⟨_,_,_,⟨continuousOn_const.add (h.joint L),ht.joint L,hx.joint L,hxx.joint L,
    ?_,?_,?_,?_⟩,?_⟩
  · intro t pt x _
    refine (h.dt ht ?_ pt x).const_add _
    intro n y s
    unfold heatMode2 heatMode heatTerm
    convert (((hasDerivAt_id' s).const_mul (-l*((n+1:ℕ):ℝ)^2)).exp.const_mul
      (2*cosineCoeff L c (n+1))).mul_const (mode L (n+1) y) using 1
    ring
  · intro t pt x _
    refine (h.dx hx ?_ pt x).const_add _
    intro n s y
    unfold heatModeX heatMode mode
    simpa using (((hasDerivAt_id' y).const_mul (((n+1:ℕ):ℝ)*(π/L))).cos.const_mul
      (2*cosineCoeff L c (n+1)*heatTerm l s (n+1)))
  · intro t pt x _
    refine hx.dx hxx ?_ pt x
    intro n s y
    unfold heatModeX heatMode2 heatMode mode
    convert ((((hasDerivAt_id' y).const_mul (((n+1:ℕ):ℝ)*(π/L))).sin.neg.mul_const
      (((n+1:ℕ):ℝ)*(π/L))).const_mul (2*cosineCoeff L c (n+1)*heatTerm l s (n+1))) using 1
    ring
  · intro t _
    constructor
    · refine (tsum_congr (g := fun _ => (0:ℝ)) ?_).trans tsum_zero
      intro n
      simp [heatModeX]
    · refine (tsum_congr (g := fun _ => (0:ℝ)) ?_).trans tsum_zero
      intro n
      rw [heatModeX,show ((n+1:ℕ):ℝ)*(π/L)*L = ((n+1:ℕ):ℝ)*π by field_simp,sin_nat_mul_pi]
      simp
  · intro t _ x _
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [heatMode2,heatMode2,eq]
    ring

end
end SpatialRDAttractor.Cycle
