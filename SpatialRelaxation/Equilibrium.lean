module

public import SpatialRelaxation.Network
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

/-!
# Equilibrium selection on positive compatibility classes

The finite-dimensional argument is adapted from the Apache-2.0 companion library
for *A boundary barrier for conservative complex-balanced reaction–diffusion systems*
(Spatial.Part01, Part02, Part08). Only balance and feasibility enter this argument.
-/

@[expose] public section

open Real

namespace SpatialRDAttractor

noncomputable def directedCost (a b : ℝ) := a * log (a/b) - a + b

theorem rootEntropy {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (√a - √b)^2 ≤ directedCost a b := by
  have h := log_le_sub_one_of_pos (show 0 < √b / √a by positivity)
  rw [log_div (by positivity) (by positivity), log_sqrt hb.le, log_sqrt ha.le] at h
  have r : a * (√b / √a) = √a * √b := by
    rw [← mul_div_assoc, div_eq_iff (by positivity)]
    nlinarith only [congrArg (fun v => v * √b) (sq_sqrt ha.le)]
  have k := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub a _ 1, r] at k
  unfold directedCost
  rw [log_div ha.ne' hb.ne', sub_sq, sq_sqrt ha.le, sq_sqrt hb.le]
  linarith

namespace Network

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

def EdgeEqual (u q : S → ℝ) : Prop :=
  ∀ e, monomial (u/q) (N.src e) = monomial (u/q) (N.dst e)

/-- This real-valued formula for the entropy dissipation is used on
strictly positive samples only. -/
noncomputable def dissipation (u q : S → ℝ) :=
  ∑ e, N.flux q e * directedCost (monomial (u/q) (N.src e)) (monomial (u/q) (N.dst e))

theorem monomialPos {u : S → ℝ} (hu : ∀ i, 0 < u i) (a : S → ℕ) :
    0 < monomial u a := Finset.prod_pos fun i _ => pow_pos (hu i) _

omit [Fintype I] in
theorem fluxPos {u : S → ℝ} (hu : ∀ i, 0 < u i) (e : I) :
    0 < N.flux u e := mul_pos (N.positive e) (monomialPos hu _)

omit [Fintype I] in
theorem fluxScale (u q : S → ℝ) (hq : ∀ i, 0 < q i) (e : I) :
    N.flux q e * monomial (u/q) (N.src e) = N.flux u e := by
  unfold flux monomial
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.div_apply, ← mul_pow, mul_div_cancel₀ _ (hq i).ne']

theorem continuousField : Continuous N.field := by
  unfold field flux monomial
  fun_prop

theorem invariantField (w : S → ℝ) (hw : N.Invariant w) (u : S → ℝ) :
    ∑ i, w i * N.field u i = 0 := by
  unfold field
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp_rw [mul_left_comm (w _) (N.flux u e), ← Finset.mul_sum, hw e, mul_zero]

theorem balancedZero {q : S → ℝ} (h : N.Balanced q) : N.field q = 0 := by
  ext i
  unfold field
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (h.2 (fun a => (a i : ℝ))).symm

end Network
end SpatialRDAttractor

/-! ### NetworkEntropy -/

section

open Real

namespace SpatialRDAttractor.Network

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

theorem logMonomial (u q : S → ℝ) (hu : ∀ i, 0 < u i) (hq : ∀ i, 0 < q i)
    (a : S → ℕ) : log (monomial (u/q) a) = ∑ i, log (u i / q i) * (a i : ℝ) := by
  unfold monomial
  simp only [Pi.div_apply]
  rw [log_prod (fun i _ => (pow_pos (div_pos (hu i) (hq i)) (a i)).ne')]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.log_pow, mul_comm]

omit [Fintype I] in
theorem logInvariant {u q : S → ℝ} (hu : ∀ i, 0 < u i) (hq : ∀ i, 0 < q i)
    (edge : N.EdgeEqual u q) : N.Invariant (fun i => log (u i / q i)) := by
  intro e
  have h := congrArg log (edge e)
  rw [logMonomial u q hu hq, logMonomial u q hu hq] at h
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr h.symm

omit [Fintype I] in
/-- A positive limit with the edge equalities and the conserved
linear quantities must be the reference point. -/
theorem positiveUnique {u q : S → ℝ} (hu : ∀ i, 0 < u i) (hq : ∀ i, 0 < q i)
    (edge : N.EdgeEqual u q) (cls : N.SameClass u q) : u = q := by
  have h := cls _ (N.logInvariant hu hq edge)
  let f := fun i => log (u i/q i) * (u i-q i)
  have strict (i : S) (ne : u i ≠ q i) : 0 < f i := by
    unfold f
    rw [log_div (hu i).ne' (hq i).ne']
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (log_lt_log (hu i) lt)) (sub_neg.mpr lt)
    · exact mul_pos (sub_pos.mpr (log_lt_log (hq i) gt)) (sub_pos.mpr gt)
  have nn (i : S) : 0 ≤ f i := by
    by_cases e : u i = q i
    · simp [f,e]
    exact (strict i e).le
  ext i
  by_contra ne
  have up := Finset.single_le_sum (f := f) (fun j _ => nn j) (Finset.mem_univ i)
  exact (strict i ne).not_ge (up.trans_eq h)

theorem entropyProduction {u q : S → ℝ} (hu : ∀ i, 0 < u i) (hq : N.Balanced q) :
    ∑ i, log (u i/q i) * N.field u i = -N.dissipation u q := by
  let a := monomial (u/q)
  have pa (v : S → ℕ) : 0 < a v := monomialPos (fun i => div_pos (hu i) (hq.1 i)) v
  have h (e : I) : (∑ i, log (u i/q i) * (N.flux u e *
      ((N.dst e i : ℝ) - (N.src e i : ℝ)))) =
      -(N.flux q e * directedCost (a (N.src e)) (a (N.dst e))) -
        N.flux q e * a (N.src e) + N.flux q e * a (N.dst e) := by
    simp_rw [mul_left_comm (log _) (N.flux u e), ← Finset.mul_sum, mul_sub,
      Finset.sum_sub_distrib]
    rw [← logMonomial u q hu hq.1, ← logMonomial u q hu hq.1,
      ← N.fluxScale u q hq.1 e]
    unfold directedCost
    rw [log_div (pa _).ne' (pa _).ne']
    unfold a
    ring
  unfold field
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hq.2 a, sub_add_cancel]
  rfl

end SpatialRDAttractor.Network

end

/-! ### DualMinimum -/

section

open Real Set

namespace SpatialRDAttractor.Network

private noncomputable def offset (q m : ℝ) := |2*m*(1-log (2*m/q))|

/-- A supporting tangent at log(2m/q) controls large positive
coordinates. The affine term alone controls negative coordinates. -/
theorem dualBound (q m x : ℝ) (hq : 0 < q) (hm : 0 < m) :
    m * |x| ≤ q * exp x - m*x + |2*m*(1-log (2*m/q))| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    have a := add_one_le_exp (x - log (2*m/q))
    rw [exp_sub, exp_log (by positivity : 0 < 2*m/q), div_div_eq_mul_div,
      le_div_iff₀ (by positivity : 0 < 2*m)] at a
    linarith only [a, neg_le_abs (2*m*(1-log (2*m/q)))]
  · rw [abs_of_nonpos h]
    linarith [mul_pos hq (exp_pos x), abs_nonneg (2*m*(1-log (2*m/q)))]

variable {S I : Type*} [Fintype S] [Fintype I]

noncomputable def dualEnergy (q m w : S → ℝ) := ∑ i, (q i * exp (w i) - m i * w i)

variable (N : Network S I)

omit [Fintype I] in
theorem dualMinimum (q m : S → ℝ) (hq : ∀ i, 0 < q i) (hm : ∀ i, 0 < m i) :
    ∃ w, N.Invariant w ∧ ∀ v, N.Invariant v → dualEnergy q m w ≤ dualEnergy q m v := by
  let K := dualEnergy q m 0 + ∑ i, offset (q i) (m i)
  let box := Icc (fun i => -(K / m i)) (fun i => K / m i)
  have sub (v : S → ℝ) (h : dualEnergy q m v ≤ dualEnergy q m 0) : v ∈ box := by
    have bd (i : S) : |v i| ≤ K / m i := by
      rw [le_div_iff₀ (hm i), mul_comm]
      have nn (j : S) (_ : j ∈ Finset.univ) := mul_nonneg (hm j).le (abs_nonneg (v j))
      have hi := Finset.single_le_sum nn (Finset.mem_univ i)
      have sum := Finset.sum_le_sum (s := Finset.univ)
        (fun j _ => dualBound (q j) (m j) (v j) (hq j) (hm j))
      rw [Finset.sum_add_distrib] at sum
      exact hi.trans (sum.trans (add_le_add h le_rfl))
    exact ⟨fun i => (abs_le.mp (bd i)).1, fun i => (abs_le.mp (bd i)).2⟩
  have closed : IsClosed {v | N.Invariant v} := by
    unfold Invariant
    rw [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  have cmp : IsCompact (box ∩ {v | N.Invariant v}) := isCompact_Icc.inter_right closed
  have zero : N.Invariant 0 := by simp [Invariant]
  have hc : Continuous (dualEnergy q m) := by unfold dualEnergy; fun_prop
  obtain ⟨w,hw,low⟩ := cmp.exists_isMinOn ⟨0,sub 0 le_rfl,zero⟩ hc.continuousOn
  refine ⟨w,hw.2,?_⟩
  intro v hv
  rcases le_total (dualEnergy q m v) (dualEnergy q m 0) with l|l
  · exact low ⟨sub v l,hv⟩
  · exact (low ⟨sub 0 le_rfl,zero⟩).trans l

end SpatialRDAttractor.Network

end

/-! ### BalancedClass -/

section

open Real

namespace SpatialRDAttractor.Network

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

noncomputable def tilt (q w : S → ℝ) := fun i => q i * exp (w i)

omit [Fintype I] in
theorem dualClass (q m w : S → ℝ) (hw : N.Invariant w)
    (low : ∀ v, N.Invariant v → dualEnergy q m w ≤ dualEnergy q m v) :
    N.SameClass (tilt q w) m := by
  intro h hh
  let path := fun t : ℝ => fun i => w i + t * h i
  have inv (t : ℝ) : N.Invariant (path t) := by
    intro e
    simp only [path, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw e, hh e, mul_zero, add_zero]
  have min : IsLocalMin (fun t => dualEnergy q m (path t)) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have z : path 0 = w := by ext; simp [path]
    change dualEnergy q m (path 0) ≤ dualEnergy q m (path t)
    rw [z]
    exact low _ (inv t)
  have d (i : S) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t => q i * exp (path t i) - m i * path t i)
        (h i * (tilt q w i - m i)) 0 := by
    have a : HasDerivAt (fun t => path t i) (h i) 0 := by
      simpa [path] using! (((hasDerivAt_id' (0:ℝ)).mul_const (h i)).const_add (w i))
    convert! (a.exp.const_mul (q i)).sub (a.const_mul (m i)) using 1
    simp only [tilt, path, zero_mul, add_zero]
    ring
  exact (HasDerivAt.fun_sum d).deriv.symm.trans min.deriv_eq_zero

theorem tiltBalanced {q w : S → ℝ} (hq : N.Balanced q) (hw : N.Invariant w) :
    N.Balanced (tilt q w) := by
  have p (i : S) : 0 < tilt q w i := mul_pos (hq.1 i) (exp_pos _)
  have edge : N.EdgeEqual (tilt q w) q := by
    intro e
    have h := hw e
    simp_rw [mul_sub, Finset.sum_sub_distrib] at h
    have m (a : S → ℕ) : log (monomial (tilt q w / q) a) = ∑ i, w i * (a i : ℝ) := by
      rw [logMonomial _ _ p hq.1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tilt, mul_div_cancel_left₀ _ (hq.1 i).ne', log_exp]
    have mp (a : S → ℕ) : 0 < monomial (tilt q w / q) a :=
      monomialPos (fun i => div_pos (p i) (hq.1 i)) a
    apply Real.log_injOn_pos (Set.mem_Ioi.mpr (mp _)) (Set.mem_Ioi.mpr (mp _))
    rw [m, m]
    exact (sub_eq_zero.mp h).symm
  refine ⟨p,?_⟩
  intro f
  have h := hq.2 (fun a => monomial (tilt q w / q) a * f a)
  simp only [← mul_assoc] at h
  unfold EdgeEqual at edge
  simp_rw [← edge, N.fluxScale (tilt q w) q hq.1] at h
  exact h

theorem existsBalanced {q : S → ℝ} (hq : N.Balanced q)
    (m : S → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ z, N.Balanced z ∧ N.SameClass z m := by
  obtain ⟨w,hw,low⟩ := N.dualMinimum q m hq.1 hm
  exact ⟨tilt q w, N.tiltBalanced hq hw, N.dualClass q m w hw low⟩

end SpatialRDAttractor.Network

end

/-! ### RootDefect -/

section

open Real

namespace SpatialRDAttractor.Network

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)

noncomputable def rootDefect (q u : S → ℝ) :=
  ∑ e, N.flux q e * (√(monomial (u/q) (N.src e)) - √(monomial (u/q) (N.dst e)))^2

theorem continuousDefect (q : S → ℝ) : Continuous (N.rootDefect q) := by
  unfold rootDefect monomial
  simp only [Pi.div_apply]
  fun_prop

theorem defectNonneg {q : S → ℝ} (hq : ∀ i, 0 < q i) (u : S → ℝ) :
    0 ≤ N.rootDefect q u := Finset.sum_nonneg fun e _ =>
  mul_nonneg (N.fluxPos hq e).le (sq_nonneg _)

theorem defectBound {q u : S → ℝ} (hq : ∀ i, 0 < q i) (hu : ∀ i, 0 < u i) :
    N.rootDefect q u ≤ N.dissipation u q := by
  have p (a : S → ℕ) := monomialPos (u := u/q) (fun i => div_pos (hu i) (hq i)) a
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
    (rootEntropy (p _) (p _)) (N.fluxPos hq e).le

theorem defectEdge {q u : S → ℝ} (hq : ∀ i, 0 < q i) (hu : ∀ i, 0 ≤ u i)
    (h : N.rootDefect q u ≤ 0) : N.EdgeEqual u q := by
  have p (a : S → ℕ) : 0 ≤ monomial (u/q) a :=
    Finset.prod_nonneg fun i _ => pow_nonneg (div_nonneg (hu i) (hq i).le) _
  intro e
  unfold rootDefect at h
  have b := (Finset.single_le_sum (fun j _ => mul_nonneg (N.fluxPos hq j).le
    (sq_nonneg (√(monomial (u/q) (N.src j)) - √(monomial (u/q) (N.dst j)))))
    (Finset.mem_univ e)).trans h
  by_contra ne
  have k : √(monomial (u/q) (N.src e)) ≠ √(monomial (u/q) (N.dst e)) := by
    intro eq
    apply ne
    exact (sq_sqrt (p (N.src e))).symm.trans ((congrArg (fun r : ℝ => r^2) eq).trans
      (sq_sqrt (p (N.dst e))))
  exact (mul_pos (N.fluxPos hq e) (sq_pos_of_ne_zero (sub_ne_zero.mpr k))).not_ge b

omit [Fintype I] in
theorem classPair {u q m : S → ℝ} (hu : N.SameClass u m) (hq : N.SameClass q m) :
    N.SameClass u q := by
  intro w hw
  have h := congrArg₂ (fun a b : ℝ => a-b) (hu w hw) (hq w hw)
  simp only [← Finset.sum_sub_distrib, ← mul_sub, sub_sub_sub_cancel_right, sub_self] at h
  exact h

theorem uniqueEquilibrium {q m u : S → ℝ} (hq : N.Balanced q) (cq : N.SameClass q m)
    (hu : ∀ i, 0 < u i) (cu : N.SameClass u m) (zero : N.field u = 0) : u = q := by
  have z := N.entropyProduction hu hq
  simp [zero] at z
  exact N.positiveUnique hu hq.1 (N.defectEdge hq.1 (fun i => (hu i).le)
    ((N.defectBound hq.1 hu).trans_eq z)) (N.classPair cu cq)

end SpatialRDAttractor.Network

end


