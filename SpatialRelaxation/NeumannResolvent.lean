module

public import SpatialRelaxation.NeumannSpectral
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Ring

/-! Neumann eigenfunctions from the compact dense inclusion of a real
form domain into the ambient Hilbert space. -/

@[expose] public section

open Set Filter
open scoped InnerProduct Topology

namespace SpatialRDAttractor.Entry

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Apply the compact spectral theorem to J J†. The form norm includes the
ambient squared norm, so the Neumann frequency is 1/r − 1 rather than 1/r. -/
theorem neumann_resolvent [CompleteSpace V] [CompleteSpace H] {J : V →L[ℝ] H}
    (hc : IsCompactOperator J) (dense : DenseRange J) (contract : ∀ v, ‖J v‖ ≤ ‖v‖) :
    ∃ (ι : Type) (e : HilbertBasis ι ℝ H) (μ : ι → ℝ) (w : ι → V),
      (∀ i, 0 ≤ μ i) ∧ (∀ i, J (w i) = e i) ∧
      (∀ i v, inner ℝ (w i) v = (1+μ i)*inner ℝ (e i) (J v)) ∧
      (∀ M : ℝ, {i | μ i ≤ M}.Finite) := by
  let K := J.comp (J†)
  have ck : IsCompactOperator K := hc.comp_clm (J†)
  have sym : K.IsSymmetric := by
    intro x y
    change inner ℝ (J ((J†) x)) y = inner ℝ x (J ((J†) y))
    rw [← J.adjoint_inner_right,← J.adjoint_inner_left]
  have pos (x : H) (hx : x ≠ 0) : 0 < inner ℝ x (K x) := by
    change 0 < inner ℝ x (J ((J†) x))
    rw [← J.adjoint_inner_left,real_inner_self_eq_norm_sq]
    apply sq_pos_of_pos
    apply norm_pos_iff.mpr
    intro z
    have e : (fun y => inner ℝ x y) = fun _ => (0:ℝ) := by
      apply dense.equalizer (continuous_const.inner continuous_id) continuous_const
      funext v
      change inner ℝ x (J v) = 0
      rw [← J.adjoint_inner_left,z,inner_zero_left]
    exact hx ((inner_self_eq_zero (𝕜 := ℝ)).mp (congrFun e x))
  obtain ⟨ι,e,r,rp,he,fin⟩ := compact_positive_basis ck sym pos
  let w := fun i => (r i)⁻¹ • (J†) (e i)
  let μ := fun i => (r i)⁻¹ - 1
  have jw (i) : J (w i) = e i := by
    unfold w
    rw [map_smul]
    change (r i)⁻¹ • K (e i) = e i
    rw [he,inv_smul_smul₀ (rp i).ne']
  have weak (i) (v : V) : inner ℝ (w i) v = (1+μ i)*inner ℝ (e i) (J v) := by
    unfold w μ
    rw [real_inner_smul_left,J.adjoint_inner_left]
    ring
  have nn (i) : 0 ≤ μ i := by
    have b := pow_le_pow_left₀ (norm_nonneg _) (contract (w i)) 2
    have p := weak i (w i)
    rw [jw,e.orthonormal.norm_eq_one] at b
    rw [jw,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one] at p
    linarith
  refine ⟨ι,e,μ,w,nn,jw,weak,fun M => ?_⟩
  by_cases m : M < 0
  · exact (finite_empty).subset fun i hi => False.elim ((nn i).not_gt (lt_of_le_of_lt hi m))
  have p : 0 < M + 1 := by linarith
  refine (fin _ (inv_pos.mpr p)).subset ?_
  intro i hi
  change (M+1)⁻¹ ≤ r i
  rw [inv_le_comm₀ p (rp i)]
  change (r i)⁻¹ - 1 ≤ M at hi
  linarith

variable {ι : Type*} (J : V →L[ℝ] H) (e : HilbertBasis ι ℝ H) (μ : ι → ℝ) (w : ι → V)

/-- Bessel inequality in the form norm, keeping the inclusion into H explicit. -/
theorem neumann_bessel (jw : ∀ i, J (w i) = e i)
    (weak : ∀ i v, inner ℝ (w i) v = (1+μ i)*inner ℝ (e i) (J v))
    (s : Finset ι) (v : V) :
    ∑ i ∈ s, (1+μ i)*inner ℝ (e i) (J v)^2 ≤ ‖v‖^2 := by
  let a := fun i => inner ℝ (e i) (J v)
  let P := ∑ i ∈ s, a i • w i
  have p : J P = ∑ i ∈ s, a i • e i := by simp only [P,map_sum,map_smul,jw]
  have eq (x : V) (h : ∀ i ∈ s, inner ℝ (e i) (J x) = a i) :
      inner ℝ P x = ∑ i ∈ s, (1+μ i)*inner ℝ (e i) (J v)^2 := by
    unfold P
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [real_inner_smul_left,weak,h i hi]
    unfold a
    ring
  have q := eq P (by
    intro i hi
    rw [p]
    exact e.orthonormal.inner_right_sum _ hi)
  have b := sq_nonneg ‖P-v‖
  rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq P,q,eq v (fun _ _ => rfl)] at b
  linarith

/-- Retain an arbitrary finite set of modes. If the complementary frequencies
are at least M, the omitted squared L² mass costs at least M times that mass
in the gradient form. No enumeration or simplicity of eigenvalues is needed. -/
theorem neumann_high_modes (jw : ∀ i, J (w i) = e i)
    (weak : ∀ i v, inner ℝ (w i) v = (1+μ i)*inner ℝ (e i) (J v))
    (M : ℝ) (s : Finset ι) (high : ∀ i ∉ s, M ≤ μ i) (v : V) :
    (∑ i ∈ s, μ i * inner ℝ (e i) (J v)^2) +
      M*(‖J v‖^2 - ∑ i ∈ s, inner ℝ (e i) (J v)^2) ≤ ‖v‖^2 - ‖J v‖^2 := by
  classical
  let a := fun i => inner ℝ (e i) (J v)^2
  let b := fun i => μ i * a i
  have lim : Tendsto (fun t : Finset ι => ∑ i ∈ t, a i) atTop (𝓝 (‖J v‖^2)) := by
    have h := e.hasSum_inner_mul_inner (J v) (J v)
    simp only [real_inner_comm _ (J v),real_inner_self_eq_norm_sq,← sq] at h
    exact h
  refine le_of_tendsto_of_tendsto
    (((lim.sub_const (∑ i ∈ s, a i)).const_mul M).const_add (∑ i ∈ s, b i))
    (tendsto_const_nhds.sub lim) ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  have bes := neumann_bessel J e μ w jw weak t v
  simp only [add_mul,one_mul,Finset.sum_add_distrib] at bes
  change (∑ i ∈ t, a i) + (∑ i ∈ t, b i) ≤ ‖v‖^2 at bes
  have cut : M * (∑ i ∈ t \ s, a i) ≤ ∑ i ∈ t \ s, b i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (high i (Finset.mem_sdiff.mp hi).2) (sq_nonneg _)
  have ha := Finset.sum_sdiff ht (f := a)
  have hb := Finset.sum_sdiff ht (f := b)
  rw [eq_sub_iff_add_eq.mpr ha,eq_sub_iff_add_eq.mpr hb] at cut
  linarith only [bes,cut]

end SpatialRDAttractor.Entry

