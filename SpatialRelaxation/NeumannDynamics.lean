module

public import SpatialRelaxation.NeumannForcing
public import SpatialRelaxation.NeumannProjectedSize

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi : ℝ}

/-- The three coefficient estimates, both at the prescribed trace and
at almost every positive time. The basis orientation is applied throughout. -/
def CoefficientControl (N : Network S E) (b : NeumannBasis U) (j : b.ι)
    (q : S → ℝ) (M : ℝ) (u : (Fin n → ℝ) → S → ℝ) (y : S → ℝ) : Prop :=
  let H := ∫ x, entropy q (u x) ∂domainMeasure U
  ∀ i, |y i| ≤ M*√H ∧
    |y i - b.coordinateMap N q j (fun k =>
      2*(∫ x, b.e j x * (√(u x k)-√(q k)) ∂domainMeasure U)) i| ≤ M*H ∧
    |y i - b.coordinateMap N q j (fun k =>
      ∫ x, b.e j x * ((u x k-q k)/√(q k)) ∂domainMeasure U) i| ≤ M*H

/-- Projected equation, coefficient sizes and forcing bounds from the
renormalized identity. No regularity of the trajectory beyond admission
is required. -/
theorem modal_dynamics (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hl : 0 < lo) (lh : lo ≤ hi)
    (b : NeumannBasis U) :
    ∃ χ : (S → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (χ =ᶠ[𝓝 q] 1) ∧ (∀ z, χ z ∈ Icc (0:ℝ) 1) ∧
      ∀ j : b.ι, ∃ (M : ℝ) (C : S → ℝ), 0 < M ∧ (∀ i, 0 < C i) ∧
      ∀ (d : S → ℝ), (∀ k, d k ∈ Icc lo hi) →
      ∀ (B : ℝ), 0 ≤ B → ∀ f : SpatialFlow S n, f.Admitted U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      ∃ y : ModePath S, y.start = retained N b j q χ f.initial ∧
        CoefficientControl N b j q M f.initial y.start ∧
        (∀ t, 0 ≤ t → j = b.zero → N.meanMode q (y.value t)) ∧
        ∀ᵐ t : ℝ, 0 < t →
          retained N b j q χ (f.u t) = y.value t ∧
          CoefficientControl N b j q M (f.u t) (y.value t) ∧
          ∀ i, HasDerivAt (fun s => y.value s i)
            (blockAction N q d (b.μ j) (y.value t) i + y.forcing N q d (b.μ j) i t) t ∧
            |y.forcing N q d (b.μ j) i t| ≤ C i * f.modeCost U q t ∧
            (∫ s in Ioc t (t+1), |y.forcing N q d (b.μ j) i s|) ≤
              C i*(1+1/(4*lo))*f.energy U q t := by
  obtain ⟨χ,sc,kc,hc,bc,law⟩ := projected_system op bd ne lip hq hl lh b
  refine ⟨χ,sc,kc,hc,bc,?_⟩
  intro j
  obtain ⟨C,cp,work⟩ := law j
  obtain ⟨M,mp,size⟩ := projected_mode_size N op bd ne lip hq.1 sc kc hc bc b j
  refine ⟨M,C,mp,cp,?_⟩
  intro d hd B hb f h zero diag
  obtain ⟨y,init,mean,step⟩ := work d hd B hb f h zero diag
  refine ⟨y,init,?_,mean,?_⟩
  · rw [init]
    exact size _ h.mi.aemeasurable h.ini h.fin
  have budget := y.forcing_budget (d := d) (μ := b.μ j) h op bd ne hq hl (hl.trans_le lh)
    cp (step.mono fun t ht tp => (ht tp).2)
  obtain ⟨D,reg⟩ := h.energyTimes op bd ne hq (hl.trans_le lh) hb
  filter_upwards [step,budget,y.equation N q d (b.μ j),reg.full] with t eq bt de rt tp
  obtain ⟨ey,e⟩ := eq tp
  refine ⟨ey,?_,fun i => ⟨de tp i,e i,bt tp i⟩⟩
  rw [← ey]
  have mt : Measurable (f.u t) := h.data.mu.comp (measurable_const.prodMk measurable_id)
  exact size _ mt.aemeasurable (reg.nn _ (rt tp)) (reg.fin _ (rt tp))

end SpatialRDAttractor.Entry

