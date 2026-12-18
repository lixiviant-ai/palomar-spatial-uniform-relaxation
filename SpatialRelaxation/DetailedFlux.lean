module

public import SpatialRelaxation.Spectral

@[expose] public section
namespace SpatialRDAttractor.Network

variable {S E : Type*} [Fintype S] [Fintype E]

/-- The ordered-pair flux measure is symmetric. Indicator tests recover
the two total fluxes between each pair of complexes even with parallel arrows. -/
def Detailed (N : Network S E) (q : S → ℝ) : Prop :=
  (∀ i, 0 < q i) ∧ ∀ f : (S → ℕ) → (S → ℕ) → ℝ,
    ∑ e, N.flux q e * f (N.src e) (N.dst e) =
      ∑ e, N.flux q e * f (N.dst e) (N.src e)

variable {N : Network S E} {q : S → ℝ}

theorem detailed_of_reversal (hq : ∀ i, 0 < q i) (r : E ≃ E)
    (src : ∀ e, N.src (r e) = N.dst e) (dst : ∀ e, N.dst (r e) = N.src e)
    (rate : ∀ e, N.flux q (r e) = N.flux q e) : N.Detailed q := by
  refine ⟨hq,?_⟩
  intro f
  rw [← Equiv.sum_comp r (fun e => N.flux q e * f (N.src e) (N.dst e))]
  simp only [src,dst,rate]

theorem Detailed.balanced (h : N.Detailed q) : N.Balanced q :=
  ⟨h.1, fun f => h.2 (fun a _ => f a)⟩

/-- Pair each flux with its reversed contribution before summing. -/
theorem Detailed.reaction (h : N.Detailed q) (x : S → ℝ) (i : S) :
    N.reactionOp q x i = -(N.gramOp q x i)/2 := by
  let f := fun a b : S → ℕ =>
    complexPair q x a * (((b i : ℝ) - (a i : ℝ)) / Real.sqrt (q i))
  have swap := sub_eq_zero.mpr (h.2 f)
  suffices eq : N.reactionOp q x i + N.reactionOp q x i + N.gramOp q x i = 0 by
    linarith only [eq]
  unfold reactionOp gramOp
  rw [← swap,← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  unfold f scaledChange jumpPair
  ring

theorem Detailed.symmetric (h : N.Detailed q) (x y : S → ℝ) :
    (∑ i, x i * N.reactionOp q y i) = ∑ i, y i * N.reactionOp q x i := by
  have rel := N.reactionOp_symmetric h.balanced x y
  have twice : 2*(∑ i, x i * N.reactionOp q y i) = -(∑ i, x i * N.gramOp q y i) := by
    rw [Finset.mul_sum,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.reaction]
    ring
  linarith only [rel,twice]

end SpatialRDAttractor.Network

