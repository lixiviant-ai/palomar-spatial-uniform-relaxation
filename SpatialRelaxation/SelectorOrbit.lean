module

public import SpatialRelaxation.SelectorSteps
public import SpatialRelaxation.TensorOnePoint

/- Adapted from Spatial.Parts 12–17 of spatial-global-attractor (Apache-2.0).
The product and permutation estimates here require no conserved ceiling. -/
@[expose] public section


section

open MeasureTheory Filter

namespace SpatialBarrier

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Upper passage for signed reaction terms. No integrability of the
pointwise limiting reaction is needed. -/
theorem cappedReactionLimit (R : ℕ → X → ℝ) (r H B : X → ℝ)
    (hi : ∀ n, Integrable (R n) μ) (hH : Integrable H μ) (hB : Integrable B μ)
    (dom : ∀ n, ∀ᵐ x ∂μ, R n x ≤ H x)
    (conv : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (nhds (r x)))
    (target : ∀ᵐ x ∂μ, r x ≤ B x)
    (c : ℕ → ℝ) (v : ℝ) (hc : Tendsto c atTop (nhds v))
    (upper : ∀ n, c n ≤ ∫ x, R n x ∂μ) :
    v ≤ ∫ x, B x ∂μ := by
  let L (n : ℕ) (x : X) := max (R n x) (B x)
  have hint (n : ℕ) : Integrable (L n) μ := (hi n).sup hB
  have hlim : Tendsto (fun n => ∫ x, L n x ∂μ) atTop (nhds (∫ x, B x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |H x| + |B x|)
      (fun n => (hint n).aestronglyMeasurable) (hH.abs.add hB.abs) ?_ ?_
    · intro n
      filter_upwards [dom n] with x hx
      rw [Real.norm_eq_abs, abs_le]
      have a := le_abs_self (H x)
      have b := le_abs_self (B x)
      have d := neg_le_abs (B x)
      have e := abs_nonneg (H x)
      have f := abs_nonneg (B x)
      exact ⟨by linarith [show B x ≤ L n x from le_max_right _ _],
        max_le (by linarith) (by linarith)⟩
    · filter_upwards [conv, target] with x h1 h2
      have h := h1.max (tendsto_const_nhds (x := B x))
      rw [max_eq_right h2] at h
      exact h
  exact le_of_tendsto_of_tendsto hc hlim (Eventually.of_forall fun n =>
    (upper n).trans (integral_mono (hi n) (hint n) (fun _ => le_max_left _ _)))

/-- First remove the convolution at each fixed inward shift, then
remove the shifts. C bounds the integrated adverse diffusion uniformly.
Hn may diverge as the shift decreases. -/
theorem twoStageBarrier (A : ℕ → ℕ → X → ℝ) (R : ℕ → X → ℝ)
    (r H B : X → ℝ) (Hn : ℕ → X → ℝ)
    (ai : ∀ n k, Integrable (A n k) μ) (ri : ∀ n, Integrable (R n) μ)
    (hH : Integrable H μ) (hB : Integrable B μ) (hn : ∀ n, Integrable (Hn n) μ)
    (ad : ∀ n k, ∀ᵐ x ∂μ, A n k x ≤ Hn n x)
    (ac : ∀ n, ∀ᵐ x ∂μ, Tendsto (fun k => A n k x) atTop (nhds (R n x)))
    (rd : ∀ n, ∀ᵐ x ∂μ, R n x ≤ H x)
    (rc : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (nhds (r x)))
    (target : ∀ᵐ x ∂μ, r x ≤ B x)
    (e : ℕ → ℕ → ℝ) (c : ℕ → ℝ) (v C : ℝ)
    (he : ∀ n, Tendsto (e n) atTop (nhds (c n))) (hc : Tendsto c atTop (nhds v))
    (smooth : ∀ n k, e n k ≤ C + ∫ x, A n k x ∂μ) :
    v ≤ C + ∫ x, B x ∂μ := by
  apply sub_le_iff_le_add'.mp
  refine cappedReactionLimit R r H B ri hH hB rd rc target
    (fun n => c n - C) _ (hc.sub_const C) ?_
  intro n
  exact cappedReactionLimit (A n) (R n) (Hn n) (R n) (ai n) (hn n) (ri n)
    (ad n) (ac n) (Eventually.of_forall fun _ => le_rfl)
    (fun k => e n k - C) _ ((he n).sub_const C)
    (fun k => sub_le_iff_le_add'.mpr (smooth n k))

end SpatialBarrier

end



section

open MeasureTheory Set Real Filter
open SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E K Ω : Type*} [Fintype S] [Fintype E] [Fintype K] [MeasurableSpace Ω]
    {N : Network S E} {q d : S → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℝ → Ω → S → ℝ} {p : ℝ → Ω → K → S → ℝ} {u₀ : Ω → S → ℝ}
    {B : ℝ → ℝ} {P : ℝ}

noncomputable def deviation (N : Network S E) (q m v : S → ℝ) :=
  N.dissipation v q + ∑ i, (√(v i) - √(m i))^2

end SpatialBarrier.Entry
end


section

open MeasureTheory Set Real Filter
namespace SpatialBarrier.Entry

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {τ : Measure ℝ} [SigmaFinite τ]
    {ν : Measure X} [IsFiniteMeasure ν]

theorem sliceTotal (f : ℝ × Ω → ℝ) (m : Measurable f) (B : ℝ → ℝ) (ib : Integrable B τ)
    (h : ∀ᵐ t ∂τ, Integrable (fun y => f (t,y)) μ ∧
      (∀ᵐ y ∂μ, 0 ≤ f (t,y)) ∧ (∫ y, f (t,y) ∂μ) ≤ B t) :
    Integrable f (τ.prod μ) ∧ (∫ z, f z ∂τ.prod μ) ≤ ∫ t, B t ∂τ := by
  have i : Integrable f (τ.prod μ) := by
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr ⟨h.mono fun _ a => a.1,?_⟩
    refine Integrable.mono' ib (m.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable) ?_
    filter_upwards [h] with t a
    have b : (fun y => ‖f (t,y)‖) =ᵐ[μ] fun y => f (t,y) :=
      a.2.1.mono fun _ l => Real.norm_of_nonneg l
    rw [integral_congr_ae b,Real.norm_of_nonneg (integral_nonneg_of_ae a.2.1)]
    exact a.2.2
  refine ⟨i,?_⟩
  rw [integral_prod _ i]
  exact integral_mono_ae i.integral_prod_left ib (h.mono fun _ a => a.2.2)

omit [IsProbabilityMeasure μ] in
theorem sampleTotal (sample : Y → X → Ω)
    (mp : ∀ i, MeasurePreserving (sample i) ν μ)
    (f : ℝ × Ω → ℝ) (fi : Integrable f (τ.prod μ)) :
    Integrable (fun z : ℝ × X => ∑ i, f (z.1,sample i z.2)) (τ.prod ν) ∧
    (∫ z : ℝ × X, ∑ i, f (z.1,sample i z.2) ∂τ.prod ν) =
      (Fintype.card Y:ℝ) * ∫ q, f q ∂τ.prod μ := by
  let g := fun (i : Y) (z : ℝ × X) => (z.1,sample i z.2)
  have law (i) : MeasurePreserving (g i) (τ.prod ν) (τ.prod μ) :=
    (MeasurePreserving.id τ).prod (mp i)
  have hi (i) : Integrable (fun z => f (g i z)) (τ.prod ν) :=
    ((law i).integrable_comp fi.aestronglyMeasurable).mpr fi
  have e (i) : (∫ z, f (g i z) ∂τ.prod ν) = ∫ q, f q ∂τ.prod μ := by
    have a : AEStronglyMeasurable f ((τ.prod ν).map (g i)) :=
      (law i).map_eq.symm ▸ fi.aestronglyMeasurable
    exact (integral_map (law i).measurable.aemeasurable a).symm.trans (by rw [(law i).map_eq])
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [e]

end SpatialBarrier.Entry

end



section

open MeasureTheory Set Real Filter
open SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E K Ω : Type*} [Fintype S] [Fintype E] [Fintype K] [MeasurableSpace Ω]
    {N : Network S E} {q d : S → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℝ → Ω → S → ℝ} {p : ℝ → Ω → K → S → ℝ} {u₀ : Ω → S → ℝ}
    {B : ℝ → ℝ} {P : ℝ}

theorem measurableDeviation (N : Network S E) (q : S → ℝ)
    (mu : Measurable (Function.uncurry u)) :
    Measurable (fun z : ℝ × Ω => deviation N q (mean μ u z.1) (u z.1 z.2)) := by
  have md : Measurable (fun v => N.dissipation v q) := by
    unfold dissipation directedCost monomial
    simp only [Pi.div_apply]
    fun_prop
  have m (i : S) : Measurable (fun t => mean μ u t i) :=
    (((measurable_pi_apply i).comp mu).stronglyMeasurable.integral_prod_right').measurable
  refine (md.comp mu).add (Finset.measurable_fun_sum _ fun i _ => ?_)
  exact ((Real.continuous_sqrt.measurable.comp ((measurable_pi_apply i).comp mu)).sub
    (Real.continuous_sqrt.measurable.comp ((m i).comp measurable_fst))).pow_const 2

noncomputable def joint (N : Network S E) (q : S → ℝ)
    {Y : Type*} [Fintype Y] (m : S → ℝ) (v : Y → S → ℝ) :=
  ∑ i, deviation N q m (v i)

end SpatialBarrier.Entry
end


section

open MeasureTheory Filter Topology
namespace SpatialBarrier.TestStep

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {m : Measure X}

theorem removeShift (a b : ℕ → Y → ℝ) (r : ℕ → X → ℝ) (C : ℝ)
    (step : ∀ n, TestStep ν m (a n) (b n) (r n) C)
    (a₀ b₀ : Y → ℝ) (r₀ H B : X → ℝ) (L : ℝ)
    (la : ∀ n, ∀ᵐ y ∂ν, |a n y| ≤ L) (lb : ∀ n, ∀ᵐ y ∂ν, |b n y| ≤ L)
    (ta : ∀ᵐ y ∂ν, Tendsto (fun n => a n y) atTop (𝓝 (a₀ y)))
    (tb : ∀ᵐ y ∂ν, Tendsto (fun n => b n y) atTop (𝓝 (b₀ y)))
    (ih : Integrable H m) (ib : Integrable B m)
    (dom : ∀ n, ∀ᵐ x ∂m, r n x ≤ H x)
    (tr : ∀ᵐ x ∂m, Tendsto (fun n => r n x) atTop (𝓝 (r₀ x)))
    (bound : ∀ᵐ x ∂m, r₀ x ≤ B x) :
    (∫ y, b₀ y ∂ν)-(∫ y, a₀ y ∂ν) ≤ (∫ x, B x ∂m)+C := by
  have ea := tendsto_integral_of_dominated_convergence (fun _ => L)
    (fun n => (step n).left.aestronglyMeasurable) (integrable_const _)
    (by simpa only [Real.norm_eq_abs] using! la) ta
  have eb := tendsto_integral_of_dominated_convergence (fun _ => L)
    (fun n => (step n).right.aestronglyMeasurable) (integrable_const _)
    (by simpa only [Real.norm_eq_abs] using! lb) tb
  apply sub_le_iff_le_add.mp
  exact cappedReactionLimit r r₀ H B (fun n => (step n).rate) ih ib dom tr bound
    _ _ ((eb.sub ea).sub_const C) (fun n => sub_le_iff_le_add.mpr (step n).bound)

end SpatialBarrier.TestStep

end



section

open MeasureTheory Filter Real
namespace SpatialBarrier.Entry

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure Y} {m : Measure X} {a b u v : Y → ℝ} {r s : X → ℝ} {C D K : ℝ}

theorem addSteps (h : TestStep ν m a b r C) (g : TestStep ν m u v s D)
    (le : C+D ≤ K) : TestStep ν m (fun y => a y+u y) (fun y => b y+v y)
      (fun x => r x+s x) K := by
  refine ⟨h.left.add g.left,h.right.add g.right,h.rate.add g.rate,?_⟩
  rw [integral_add h.left g.left,integral_add h.right g.right,integral_add h.rate g.rate]
  linarith only [h.bound,g.bound,le]

theorem sumSteps {L : Type*} [Fintype L] (u v : L → Y → ℝ) (s : L → X → ℝ)
    (h : ∀ i, TestStep ν m (u i) (v i) (s i) C) :
    TestStep ν m (fun y => ∑ i, u i y) (fun y => ∑ i, v i y)
      (fun x => ∑ i, s i x) ((Fintype.card L:ℝ)*C) := by
  simpa only [one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using!
    TestStep.combine u v s (fun _ => C) (fun _ => 1) (fun _ => zero_le_one) h

theorem mixSteps {L : Type*} [Fintype L] (u v : L → Y → ℝ) (s : L → X → ℝ)
    (w : L → ℝ) (p : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1)
    (h : ∀ i, TestStep ν m (u i) (v i) (s i) C) :
    TestStep ν m (fun y => ∑ i, w i*u i y) (fun y => ∑ i, w i*v i y)
      (fun x => ∑ i, w i*s i x) C := by
  simpa only [← Finset.sum_mul,mass,one_mul] using!
    TestStep.combine u v s (fun _ => C) w p h

end SpatialBarrier.Entry

end



section

open MeasureTheory Set Real Filter Topology
open SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E K Ω : Type*} [Fintype S] [Fintype E] [Fintype K] [MeasurableSpace Ω]
    {N : Network S E} {q d : S → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℝ → Ω → S → ℝ} {p : ℝ → Ω → K → S → ℝ} {u₀ : Ω → S → ℝ}
    {B : ℝ → ℝ} {P : ℝ}

variable {Y X V : Type*} [Fintype Y] [MeasurableSpace X] [MeasurableSpace V]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {ν : Measure V}
    {A : Finset S} {κ s C δ : ℝ}
    {F W : (Ω → S → ℝ) → V → ℝ} {U : (Ω → S → ℝ) → ℝ}

variable {L : Type*} [Fintype L] {a : Y → ℝ}
    {φ : ℕ → L → (Y → S → ℝ) → ℝ} {g : ℕ → (S → ℝ) → ℝ}
    {f : L → (Y → S → ℝ) → ℝ} {b : (S → ℝ) → ℝ}

noncomputable def assemble (a : Y → ℝ)
    (f : L → (Y → S → ℝ) → ℝ) (b : (S → ℝ) → ℝ) (v : Y → S → ℝ) :=
  (∑ i, f i v) + ∑ j, a j * b (v j)

noncomputable def drift (N : Network S E) (a : Y → ℝ)
    (f : L → (Y → S → ℝ) → ℝ) (b : (S → ℝ) → ℝ) (v : Y → S → ℝ) :=
  assemble a (fun i w => fderiv ℝ (f i) w (N.field ∘ w))
    (fun x => fderiv ℝ b x (N.field x)) v

theorem driftLimit (N : Network S E) (a : Y → ℝ) (v : Y → S → ℝ)
    (ad : ∀ i, Tendsto (fun n => φ n i v) atTop (𝓝 (f i v)) ∧
      Tendsto (fun n => fderiv ℝ (φ n i) v (N.field ∘ v)) atTop (𝓝 (fderiv ℝ (f i) v (N.field ∘ v))))
    (bd : ∀ j, Tendsto (fun n => g n (v j)) atTop (𝓝 (b (v j))) ∧
      Tendsto (fun n => fderiv ℝ (g n) (v j)) atTop (𝓝 (fderiv ℝ b (v j)))) :
    Tendsto (fun n => assemble a (φ n) (g n) v) atTop (𝓝 (assemble a f b v)) ∧
    Tendsto (fun n => drift N a (φ n) (g n) v) atTop (𝓝 (drift N a f b v)) := by
  constructor
  · exact (tendsto_finsetSum Finset.univ (fun i _ => (ad i).1)).add
      (tendsto_finsetSum Finset.univ (fun j _ => (bd j).1.const_mul (a j)))
  exact (tendsto_finsetSum Finset.univ fun i _ =>
    (ad i).2).add
    (tendsto_finsetSum Finset.univ fun j _ =>
      (((show Continuous (fun r : (S → ℝ) →L[ℝ] ℝ => r (N.field (v j))) by fun_prop).continuousAt.tendsto.comp (bd j).2)).const_mul (a j))

omit [Fintype S] in
theorem assembleBound {M R : ℝ} (p : ∀ j, 0 ≤ a j) (s : ∑ j, a j = 1)
    (v : Y → S → ℝ) (af : ∀ i, |f i v| ≤ M) (ab : ∀ j, |b (v j)| ≤ R) :
    |assemble a f b v| ≤ (Fintype.card L : ℝ)*M + R := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun i _ => af i)).trans_eq ?_)
    simp
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ i, a i*R) ?_ ?_)
  · exact Finset.sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (p i)]
      exact mul_le_mul_of_nonneg_left (ab i) (p i)
  rw [← Finset.sum_mul,s,one_mul]

end SpatialBarrier.Entry

end



section

open Real Filter Topology Set MeasureTheory
namespace SpatialBarrier.Entry

variable {S Y Ω : Type*} [Fintype Y] [DecidableEq Y] [MeasurableSpace Ω]

noncomputable def uniform {L : Type*} [Fintype L] (_ : L) : ℝ :=
  (Fintype.card L : ℝ)⁻¹

theorem uniformNonneg {L : Type*} [Fintype L] (i : L) : 0 ≤ uniform i := by
  unfold uniform
  positivity

theorem uniformMass (L : Type*) [Fintype L] [Nonempty L] : ∑ i : L, uniform i = 1 := by
  simp only [uniform,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

noncomputable def orbit (f : (Y → S → ℝ) → ℝ) (v : Y → S → ℝ) :=
  ∑ σ : Equiv.Perm Y, uniform σ * f (v ∘ σ)

theorem orbitLimit {f : ℕ → (Y → S → ℝ) → ℝ} {b : (Y → S → ℝ) → ℝ}
    (h : ∀ v, (∀ j i, 0 < v j i) → Tendsto (fun n => f n v) atTop (𝓝 (b v)))
    (v : Y → S → ℝ) (p : ∀ j i, 0 < v j i) :
    Tendsto (fun n => orbit (f n) v) atTop (𝓝 (orbit b v)) :=
  tendsto_finsetSum _ fun σ _ =>
    (h (v ∘ σ) (fun j i => p (σ j) i)).const_mul _

theorem orbitStep (μ : Measure Ω) [IsProbabilityMeasure μ] (τ : Measure ℝ) [IsFiniteMeasure τ]
    (u : ℝ → Ω → S → ℝ) (f : (Y → S → ℝ) → ℝ) {a b : (Y → Ω) → ℝ} {C : ℝ}
    (h : TestStep (Measure.pi (fun _ : Y => μ)) (τ.prod (Measure.pi fun _ : Y => μ))
      a b (fun z => f (u z.1 ∘ z.2)) C) :
    TestStep (Measure.pi (fun _ : Y => μ)) (τ.prod (Measure.pi fun _ : Y => μ))
      a b (fun z => orbit f (u z.1 ∘ z.2)) C := by
  let ρ := Measure.pi (fun _ : Y => μ)
  have mp (σ : Equiv.Perm Y) : MeasurePreserving (fun x : Y → Ω => x ∘ σ) ρ ρ := by
    have e : (fun x : Y → Ω => x ∘ σ) = MeasurableEquiv.piCongrLeft (fun _ => Ω) σ.symm := by
      ext x i
      obtain ⟨j,rfl⟩ := σ.symm.surjective i
      simp [MeasurableEquiv.coe_piCongrLeft]
    rw [e]
    exact measurePreserving_piCongrLeft (fun _ : Y => μ) σ.symm
  have step (σ : Equiv.Perm Y) :
      TestStep ρ (τ.prod ρ) a b (fun z => f (u z.1 ∘ z.2 ∘ σ)) C :=
    h.lift (MeasurePreserving.id ρ) ((MeasurePreserving.id τ).prod (mp σ))
  have y := mixSteps (fun _ : Equiv.Perm Y => a) (fun _ => b)
    (fun σ (z : ℝ × (Y → Ω)) => f (u z.1 ∘ z.2 ∘ σ)) uniform uniformNonneg
    (uniformMass _) step
  simp only [← Finset.sum_mul,uniformMass,one_mul] at y
  exact y

end SpatialBarrier.Entry

end



section

open MeasureTheory Set Real Filter Topology
open SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E K Ω : Type*} [Fintype S] [Fintype E] [Fintype K] [MeasurableSpace Ω]
    {N : Network S E} {q d : S → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u : ℝ → Ω → S → ℝ} {p : ℝ → Ω → K → S → ℝ} {u₀ : Ω → S → ℝ}
    {B : ℝ → ℝ} {P : ℝ}

variable {Y X V : Type*} [Fintype Y] [DecidableEq Y] [MeasurableSpace X] [MeasurableSpace V]
    {ρ : Measure X} [IsProbabilityMeasure ρ] {ν : Measure V}
    {A : Finset S} {κ s C δ : ℝ}
    {F W : (Ω → S → ℝ) → V → ℝ} {U : (Ω → S → ℝ) → ℝ}

variable {L : Type*} [Fintype L] {a : Y → ℝ}
    {φ : ℕ → L → (Y → S → ℝ) → ℝ} {g : ℕ → (S → ℝ) → ℝ}
    {f : L → (Y → S → ℝ) → ℝ} {b : (S → ℝ) → ℝ}

theorem orbitBound {h : (Y → S → ℝ) → ℝ} {m : S → ℝ} {R : ℝ}
    (u : ∀ v, (∀ i j, 0 < v i j) → h v ≤ R*(1+joint N q m v))
    (v : Y → S → ℝ) (p : ∀ i j, 0 < v i j) :
    orbit h v ≤ R*(1+joint N q m v) := by
  have a (σ : Equiv.Perm Y) : h (v ∘ σ) ≤ R*(1+joint N q m v) := by
    have e : joint N q m (v ∘ σ) = joint N q m v :=
      Equiv.sum_comp σ (fun i => deviation N q m (v i))
    exact (u (v ∘ σ) (fun i j => p (σ i) j)).trans_eq (by rw [e])
  unfold orbit
  refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (a i) (uniformNonneg i)).trans_eq ?_
  rw [← Finset.sum_mul,uniformMass,one_mul]

end SpatialBarrier.Entry
end
