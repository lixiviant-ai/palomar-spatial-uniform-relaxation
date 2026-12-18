module

public import SpatialRelaxation.JordanRestriction
public import SpatialRelaxation.JordanIndex
public import Mathlib.Tactic.Abel

@[expose] public section
open scoped ComplexConjugate
namespace SpatialRDAttractor.Entry
variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {q d : S → ℝ}
    {μ : ℝ} {c : ℂ}

private noncomputable def realDot (u v : S → ℂ) : ℝ :=
  ∑ i, ((u i).re * (v i).re + (u i).im * (v i).im)

private theorem realDot_zero {u : S → ℂ} (h : realDot u u = 0) : u = 0 := by
  unfold realDot at h
  simp only [← sq] at h
  funext i
  have a := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => add_nonneg (sq_nonneg (u j).re) (sq_nonneg (u j).im))).mp h i
      (Finset.mem_univ i)
  apply Complex.ext
  · change (u i).re = 0
    exact sq_eq_zero_iff.mp (by linarith only [a,sq_nonneg (u i).re,sq_nonneg (u i).im])
  change (u i).im = 0
  exact sq_eq_zero_iff.mp (by linarith only [a,sq_nonneg (u i).re,sq_nonneg (u i).im])

private theorem shifted_adjoint
    (sym : ∀ x y, (∑ i, x i * N.reactionOp q y i) = ∑ i, y i*N.reactionOp q x i)
    (c : ℂ) (x y : N.modeSpace q μ) (d : S → ℝ) :
    realDot (((N.modeEnd q d μ - c • 1) x).val) y.val =
    realDot x.val (((N.modeEnd q d μ - (conj c) • 1) y).val) := by
  let X := x.val
  let Y := y.val
  change realDot (N.complexBlock q d μ X - c • X) Y =
    realDot X (N.complexBlock q d μ Y - (conj c) • Y)
  have a := sym (fun i => (X i).re) (fun i => (Y i).re)
  have b := sym (fun i => (X i).im) (fun i => (Y i).im)
  rw [← sub_eq_zero]
  apply Eq.trans _ (show
      ((∑ i, (Y i).re*N.reactionOp q (fun j => (X j).re) i) -
        ∑ i, (X i).re*N.reactionOp q (fun j => (Y j).re) i) +
      ((∑ i, (Y i).im*N.reactionOp q (fun j => (X j).im) i) -
        ∑ i, (X i).im*N.reactionOp q (fun j => (Y j).im) i) = 0 by
    rw [a,b,sub_self,sub_self,add_zero])
  unfold realDot
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    N.complexBlock_real,N.complexBlock_imaginary]
  ring

/-- A normal shift cannot carry a length-two Jordan chain. Use the
real Euclidean pairing on the ambient coordinates, independently of
the norm chosen on the compatible subspace. -/
theorem detailed_jordan
    (sym : ∀ x y, (∑ i, x i * N.reactionOp q y i) = ∑ i, y i*N.reactionOp q x i)
    (hc : c ∈ N.modeSpectrum q d μ) : jordanSize (N.modeEnd q d μ) c = 1 := by
  let A := N.modeEnd q d μ
  let B := A-c • 1
  let D := A-(conj c) • 1
  have ev : A.HasEigenvalue c := (N.modeEnd_hasEigenvalue q d μ c).mpr hc
  have p := jordanSize_pos ev
  have adj (x y : N.modeSpace q μ) : realDot (B x).val y.val = realDot x.val (D y).val :=
    shifted_adjoint sym c x y d
  have cm (x : N.modeSpace q μ) : B (D x) = D (B x) := by
    simp only [B,D,LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,
      map_sub,map_smul,smul_sub,smul_smul,mul_comm c (conj c)]
    abel
  change jordanSize A c = 1
  by_contra bad
  let m := jordanSize A c - 2
  have sz : jordanSize A c = m + 2 := by unfold m; omega
  obtain ⟨x,hx,top⟩ := jordanSize_witness ev
  have kill := jordanSize_kill hx
  rw [sz,show m+2-1=m+1 by omega,pow_succ',Module.End.mul_apply] at top
  change (B ^ jordanSize A c) x = 0 at kill
  rw [sz,pow_succ',pow_succ' B m,Module.End.mul_apply,Module.End.mul_apply] at kill
  let u := (B^m) x
  have z : B (B u) = 0 := kill
  have v : D (B u) = 0 := by
    apply Subtype.ext
    apply realDot_zero
    rw [← adj,cm,z,map_zero]
    simp [realDot]
  apply top
  change B u = 0
  apply Subtype.ext
  apply realDot_zero
  rw [adj,v]
  simp [realDot]

end SpatialRDAttractor.Entry

