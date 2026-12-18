module

public import SpatialRelaxation.EulerGridPair
public import SpatialRelaxation.EulerBlendRestrict

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] [DecidableEq S]
    {h : ℕ → ℝ} {m : ℕ → ℕ} {T M L : ℝ} {φ : (S → ℝ) → ℝ}
    {η : ℝ → (Fin n → ℝ) → ℝ} {a : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {v : ℕ → ℕ → (Fin n → ℝ) → S → ℝ} {p : ℕ → ℕ → (Fin n → ℝ) → Fin n → S → ℝ}
    {u : ℝ × (Fin n → ℝ) → S → ℝ} {g : ℝ × (Fin n → ℝ) → Fin n → S → ℝ}

    {H : ℝ} {f : S → ℝ × (Fin n → ℝ) → ℝ} {F : S → Fin n → ℝ × (Fin n → ℝ) → ℝ}

noncomputable def capForcing (U : Set (Fin n → ℝ)) (T : ℝ) (φ : (S → ℝ) → ℝ)
    (η : ℝ → (Fin n → ℝ) → ℝ) (a : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (u : ℝ × (Fin n → ℝ) → S → ℝ) (g : ℝ × (Fin n → ℝ) → Fin n → S → ℝ)
    (f : S → ℝ × (Fin n → ℝ) → ℝ) (F : S → Fin n → ℝ × (Fin n → ℝ) → ℝ) :=
  ∑ i, ((∫ z, (η z.1 z.2 * fderiv ℝ φ (u z) (Pi.single i 1)) * f i z ∂cylMeasure U T) -
    ∑ k, ∫ z, (η z.1 z.2 * fderiv ℝ (fderiv ℝ φ) (u z) (g z k) (Pi.single i 1) +
        fderiv ℝ φ (u z) (Pi.single i 1) * a z.1 z.2 k) * F i k z ∂cylMeasure U T)

theorem grid_forcing_limit (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0))
    (mt : ∀ j, (m j:ℝ)*h j=T) (th : T ≤ H)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ))
    (hv : GridValues U T h v u) (hg : GridDirections U T h p g)
    (ce : Continuous (Function.uncurry η)) (be : ∀ t ≥ (0:ℝ), ∀ x, |η t x| ≤ M)
    (ca : Continuous (Function.uncurry a)) (ba : ∀ t ≥ (0:ℝ), ∀ x k, |a t x k| ≤ L)
    (off : η T = 0 ∧ a T = 0) (mf : ∀ i, MemLp (f i) 2 (cylMeasure U H))
    (mF : ∀ i k, MemLp (F i k) 2 (cylMeasure U H)) :
    Tendsto (fun j => ∑ i,
      ((∫ z, cellBlend (h j) (m j) (nodeProbe φ (v j) (fun l => η (l*h j)) i) z *
        f i z ∂cylMeasure U H) -
        ∑ k, ∫ z, cellBlend (h j) (m j)
          (fun l x => nodeGrad φ (v j) (p j) (fun l => η (l*h j))
            (fun l => a (l*h j)) i l x k) z * F i k z ∂cylMeasure U H)) atTop
        (𝓝 (capForcing U T φ η a u g f F)) := by
  unfold capForcing
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have r := grid_probe_limit hp ht mt sm kg i hv ce be ((mf i).mono_measure (cylMeasure_mono th))
  have s (k) := grid_gradient_limit hp ht mt sm kg i hv hg ce be ca ba k
    ((mF i k).mono_measure (cylMeasure_mono th))
  refine (r.sub (tendsto_finsetSum Finset.univ fun k _ => s k)).congr'
    (Eventually.of_forall fun j => ?_)
  congr 1
  · exact (euler_blend_restrict (hp j) (m j) (mt j) th
      (b := nodeProbe φ (v j) (fun l => η (l*h j)) i) (by
        funext x
        simp [nodeProbe,mt j,off.1]) (f i)).symm
  · refine Finset.sum_congr rfl fun k _ => ?_
    exact (euler_blend_restrict (hp j) (m j) (mt j) th
      (b := fun l x => nodeGrad φ (v j) (p j) (fun l => η (l*h j))
        (fun l => a (l*h j)) i l x k) (by
          funext x
          simp [nodeGrad,mt j,off.1,off.2]) (F i k)).symm

end SpatialRDAttractor.Entry
