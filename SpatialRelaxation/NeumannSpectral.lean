module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic.Linarith

/-! Compact positive self-adjoint resolvents. Each eigenvalue is indexed
with multiplicity, without choosing an enumeration of a Hilbert basis. -/

@[expose] public section

open Set Module

namespace SpatialRDAttractor.Entry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {K : H →L[ℝ] H}

/-- Every positive threshold retains only finitely many orthonormal
eigenvectors. Their images under K are separated by the threshold. -/
theorem finite_large_modes {ι : Type*} {e : ι → H} {r : ι → ℝ}
    (hc : IsCompactOperator K) (hon : Orthonormal ℝ e)
    (he : ∀ i, K (e i) = r i • e i) {ε : ℝ} (hp : 0 < ε) :
    {i | ε ≤ r i}.Finite := by
  obtain ⟨C,compact,b⟩ := hc.image_closedBall_subset_compact 1
  obtain ⟨F,_,hf,cover⟩ := Metric.finite_approx_of_totallyBounded
    compact.totallyBounded _ (half_pos hp)
  have near (i : ι) : ∃ y : F, dist (K (e i)) (y : H) < ε/2 := by
    have mem : K (e i) ∈ C := b ⟨e i,by simp [Metric.mem_closedBall,hon.norm_eq_one],rfl⟩
    obtain ⟨y,hy,d⟩ := mem_iUnion₂.mp (cover mem)
    exact ⟨⟨y,hy⟩,d⟩
  choose y close using near
  let _ := hf.to_subtype
  refine finite_coe_iff.mp (Finite.of_injective (fun i : {i | ε ≤ r i} => y i.val) ?_)
  intro i j eq
  apply Subtype.ext
  by_contra ne
  have d : dist (K (e i)) (K (e j)) < ε := by
    change y i.val = y j.val at eq
    have a := close i.val
    rw [eq] at a
    exact (dist_triangle_right _ _ _).trans_lt (by linarith only [a,close j.val])
  have p := real_inner_le_norm (e i) (K (e i) - K (e j))
  rw [inner_sub_right,he,he,real_inner_smul_right,real_inner_smul_right,
    hon.2 ne,real_inner_self_eq_norm_sq,hon.norm_eq_one] at p
  rw [dist_eq_norm,he,he] at d
  linarith only [p,d,show ε ≤ r i from i.property]

variable [CompleteSpace H]

/-- Spectral basis of a strictly positive compact symmetric operator.
In particular no zero eigenvalue needs to be removed from the index type. -/
theorem compact_positive_basis (hc : IsCompactOperator K) (hs : K.IsSymmetric)
    (hp : ∀ x : H, x ≠ 0 → 0 < inner ℝ x (K x)) :
    ∃ (ι : Type) (e : HilbertBasis ι ℝ H) (r : ι → ℝ),
      (∀ i, 0 < r i) ∧ (∀ i, K (e i) = r i • e i) ∧
        ∀ ε : ℝ, 0 < ε → {i | ε ≤ r i}.Finite := by
  classical
  let V := fun a : ℝ => Module.End.eigenspace K.toLinearMap a
  have fd (a : ℝ) : FiniteDimensional ℝ (V a) := by
    by_cases h : a = 0
    · subst a
      have z : V 0 = ⊥ := by
        apply eq_bot_iff.mpr
        intro x hx
        apply (Submodule.mem_bot ℝ).mpr
        by_contra ne
        have e : K x = (0:ℝ) • x := Module.End.mem_eigenspace_iff.mp hx
        have p := hp x ne
        simp [e] at p
      rw [z]
      infer_instance
    exact ContinuousLinearMap.finite_dimensional_eigenspace hc a h
  let ι := Σ a : ℝ, Fin (finrank ℝ (V a))
  let B := fun a => stdOrthonormalBasis ℝ (V a)
  let e : ι → H := fun i => B i.1 i.2
  have sym : K.toLinearMap.IsSymmetric := hs
  have hon : Orthonormal ℝ e :=
    sym.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (v_family := fun a => B a) (fun a => (B a).orthonormal)
  have he (i : ι) : K (e i) = i.1 • e i :=
    Module.End.mem_eigenspace_iff.mp (B i.1 i.2).property
  have positive (i : ι) : 0 < i.1 := by
    have p := hp (e i) (hon.ne_zero i)
    simpa only [he,real_inner_smul_right,real_inner_self_eq_norm_sq,hon.norm_eq_one,
      one_pow,mul_one] using p
  have span : (⨆ a, V a) ≤ Submodule.span ℝ (range e) := by
    refine iSup_le fun a x hx => ?_
    let z : V a := ⟨x,hx⟩
    have sum := congrArg (V a).subtype ((B a).sum_repr z)
    rw [map_sum] at sum
    change (V a).subtype z ∈ _
    rw [← sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a,j⟩,rfl⟩)
  have zero : (Submodule.span ℝ (range e))ᗮ = ⊥ := by
    refine eq_bot_iff.mpr ((Submodule.orthogonal_le span).trans ?_)
    exact (ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs).le
  refine ⟨ι,HilbertBasis.mkOfOrthogonalEqBot hon zero,fun i => i.1,positive,?_,
    fun _ ep => finite_large_modes hc hon he ep⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact he

end SpatialRDAttractor.Entry

