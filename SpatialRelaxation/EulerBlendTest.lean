module

public import SpatialRelaxation.EulerNodeBlend
public import SpatialRelaxation.EulerTail
public import SpatialRelaxation.NeumannSobolev

@[expose] public section
namespace SpatialRDAttractor.Entry

/-- Blend a finite sequence of spatial tests. Derivatives in space use
the same weights, while those in time use the derivatives of the weights. -/
theorem euler_blend_test {n : ℕ} {U : Set (Fin n → ℝ)} (m : ℕ)
    {r : ℕ → ℝ → ℝ} {b : ℕ → (Fin n → ℝ) → ℝ} {c : ℕ → (Fin n → ℝ) → Fin n → ℝ}
    (cb : ∀ j, Continuous (b j)) (cc : ∀ j, Continuous (c j))
    (grad : ∀ j, SobolevGradient (domainMeasure U) (b j) (c j))
    (sm : ∀ j, ContDiff ℝ 1 (r j)) :
    let η := fun t x => nodeBlend m r (fun j => b j x) t
    let a := fun t x k => nodeBlend m r (fun j => c j x k) t
    Continuous (Function.uncurry η) ∧ Continuous (Function.uncurry a) ∧
    (∀ x, ContDiff ℝ 1 (fun t => η t x)) ∧
    Continuous (fun z : ℝ × (Fin n → ℝ) => deriv (fun t => η t z.2) z.1) ∧
    ∀ t : ℝ, SobolevGradient (domainMeasure U) (η t) (a t) := by
  have cr (j) := (sm j).continuous
  have dr (j) := (contDiff_one_iff_deriv.mp (sm j)).2
  dsimp only [Function.uncurry]
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold nodeBlend
    exact ((cb 0).comp continuous_snd).add (continuous_finsetSum _ fun j _ =>
      ((cr j).comp continuous_fst).mul (((cb (j+1)).sub (cb j)).comp continuous_snd))
  · apply continuous_pi
    intro k
    have ck (j) := (continuous_apply k).comp (cc j)
    exact ((ck 0).comp continuous_snd).add (continuous_finsetSum _ fun j _ =>
      ((cr j).comp continuous_fst).mul (((ck (j+1)).sub (ck j)).comp continuous_snd))
  · intro x
    unfold nodeBlend
    fun_prop
  · simp_rw [(nodeBlend_deriv sm _ m _).deriv]
    exact continuous_finsetSum _ fun j _ =>
      ((dr j).comp continuous_fst).mul (((cb (j+1)).sub (cb j)).comp continuous_snd)
  · intro t
    induction m with
    | zero => simpa [nodeBlend] using grad 0
    | succ m ih =>
      have diff := ((grad (m+1)).difference (grad m)).scale (-(r m t))
      simpa only [nodeBlend,Finset.sum_range_succ,add_assoc,neg_mul,sub_neg_eq_add] using
        ih.difference diff

end SpatialRDAttractor.Entry
