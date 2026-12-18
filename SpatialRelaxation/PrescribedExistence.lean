module

public import SpatialRelaxation.TensorExistence
public import SpatialRelaxation.TensorSmoothDiv
public import SpatialRelaxation.TensorDivSquare

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {lo hi Z : ℝ} {r : S → ℝ} {u₀ : (Fin n → ℝ) → S → ℝ}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}

/-- Existence with prescribed coefficients. The integral against every
ambient C¹ gradient encodes incompressibility and vanishing normal flux.
When seeding fails, one may choose a trajectory confined to the closure
of the initially present species. -/
theorem prescribed_existence (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U) (hr : N.Balanced r)
    (hl : 0 < lo) (lh : lo ≤ hi)
    (ma : Measurable (Function.uncurry A))
    (ell : ∀ T, ∀ᵐ z ∂cylMeasure U T, Elliptic lo hi (A z.1 z.2))
    (mb : Measurable (Function.uncurry b))
    (hb : ∀ t ≥ 0, ∀ x ∈ U, ∀ k, |b t x k| ≤ Z)
    (div : ∀ t ≥ 0, ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f →
      (∑ k, ∫ x, b t x k * coordGradient f x k ∂domainMeasure U) = 0)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u₀ x i)
    (fin : Integrable (fun x => entropy r (u₀ x)) (domainMeasure U)) :
    let m := fun i => ∫ x, u₀ x i ∂domainMeasure U
    let P := N.closure {i | 0 < m i}
    ∃ u p, AverageData (domainMeasure U) N A b u₀ u p lo hi ∧
      (∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u t x i) ∧
      RootGradientLaw (SobolevGradient (domainMeasure U)) u p ∧
      (¬ N.Seeded m → P ≠ univ ∧ N.ClosedSupport P ∧
        (∀ᵐ x ∂domainMeasure U, ∀ i ∉ P, u₀ x i = 0) ∧
        (∀ᵐ t ∂volume.restrict (Ioi 0), ∀ᵐ x ∂domainMeasure U, ∀ i ∉ P, u t x i = 0)) := by
  intro m P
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
  by_cases hs : N.Seeded m
  · obtain ⟨u,p,data,nn,g⟩ := tensor_existence D op bd conn lip hr hl mi ini fin
    exact ⟨u,p,data,nn,g,fun h => (h hs).elim⟩
  obtain ⟨ne,cp,u,p,data,nn,g,zero,absent⟩ :=
    tensor_proper_face D op bd conn lip hr hl mi ini fin (hl.trans_le lh) hs
  exact ⟨u,p,data,nn,g,fun _ => ⟨ne,cp,zero,absent⟩⟩

end SpatialRDAttractor.Entry
