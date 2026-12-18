module

public import SpatialRelaxation.NeumannOrient

@[expose] public section
namespace SpatialRDAttractor.Entry

noncomputable def blockMap {S E : Type*} [Fintype S] [Fintype E]
    (N : Network S E) (q d : S → ℝ) (μ : ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun := blockAction N q d μ
  map_add' x y := by
    funext i
    simp only [blockAction,Network.reactionOp,Network.complexPair,Pi.add_apply,mul_add,
      Finset.sum_add_distrib,add_mul]
    ring
  map_smul' a x := by
    funext i
    simp only [blockAction,Network.reactionOp,Network.complexPair,Pi.smul_apply,smul_eq_mul,
      RingHom.id_apply,mul_sub,Finset.mul_sum,Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
      ring
    ring

end SpatialRDAttractor.Entry

