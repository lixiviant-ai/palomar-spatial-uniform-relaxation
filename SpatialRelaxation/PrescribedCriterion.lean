module

public import SpatialRelaxation.TensorNecessary
public import SpatialRelaxation.TensorSmoothDiv
public import SpatialRelaxation.TensorDivSquare

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {lo hi Z : ℝ} {q : S → ℝ} {M : Set (S → ℝ)} {B : ℝ}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}

/-- The two uniform criteria with fixed prescribed diffusion and transport.
Only the ambient gradient test is required for the drift. -/
theorem prescribed_criterion (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi)
    (ma : Measurable (Function.uncurry A))
    (ell : ∀ T, ∀ᵐ z ∂cylMeasure U T, Elliptic lo hi (A z.1 z.2))
    (mb : Measurable (Function.uncurry b))
    (hb : ∀ t ≥ 0, ∀ x ∈ U, ∀ k, |b t x k| ≤ Z)
    (div : ∀ t ≥ 0, ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f →
      (∑ k, ∫ x, b t x k * coordGradient f x k ∂domainMeasure U) = 0)
    (hb₀ : 0 ≤ B)
    (hm : ∀ m ∈ M, (∀ i, 0 ≤ m i) ∧ N.SameClass m q ∧ entropy q m ≤ B) :
    let coef := fun f : SpatialFlow S n => f.A = A ∧ f.b = b
    (SeedMargin N M ↔ UniformFamily U N q lo hi B M coef (fun e _ => e)) ∧
    (SeedMargin N M ↔ UniformFamily U N q lo hi B M coef (fun _ l => l)) := by
  let _ := domainProbability op bd conn.nonempty
  have mt (t : ℝ) : Measurable (b t) := mb.comp (measurable_const.prodMk measurable_id')
  have ht (t) (tp : 0 ≤ t) : ∀ᵐ x ∂domainMeasure U, ∀ k, |b t x k| ≤ Z :=
    (domainSupport op).mono fun x hx => hb t tp x hx
  have dt (t) (tp : 0 ≤ t) := tensor_smooth_div (mt t) (ht t tp) (div t tp)
  have bb (T) : ∀ᵐ z ∂cylMeasure U T, ∀ k, |b z.1 z.2 k| ≤ Z := by
    unfold cylMeasure
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := volume) (measurableSet_Ico (a := 0) (b := T))),
      Measure.quasiMeasurePreserving_snd.ae (domainSupport op)] with z hz hx
    exact hb _ hz.1 _ hx
  let D : TensorCoefficients U S lo hi Z :=
    ⟨Function.uncurry A,Function.uncurry b,ma,mb,ell,bb,fun v =>
      (ae_restrict_mem measurableSet_Ici).mono fun t h =>
        tensor_div_square (mt t) (ht t h) (dt t h) v,
      (ae_restrict_mem measurableSet_Ici).mono fun t h => dt t h⟩
  exact tensor_uniform_criterion D op bd conn lip hq hl lh hb₀ hm

end SpatialRDAttractor.Entry
