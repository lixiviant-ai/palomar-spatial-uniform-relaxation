module

public import SpatialRelaxation.EulerSegmentLimit
public import SpatialRelaxation.EulerNonlinearCells
public import SpatialRelaxation.EulerBoundedGrid
public import SpatialRelaxation.EulerBlendStrong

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

def GridValues (U : Set (Fin n → ℝ)) (T : ℝ) (h : ℕ → ℝ)
    (v : ℕ → ℕ → (Fin n → ℝ) → S → ℝ) (u : ℝ × (Fin n → ℝ) → S → ℝ) :=
  ∀ l : ℕ, l ≤ 2 → NodeLimit (cylMeasure U T)
    (fun j z => v j (⌊z.1/h j⌋₊+l) z.2) u

def GridDirections (U : Set (Fin n → ℝ)) (T : ℝ) (h : ℕ → ℝ)
    (p : ℕ → ℕ → (Fin n → ℝ) → Fin n → S → ℝ) (g : ℝ × (Fin n → ℝ) → Fin n → S → ℝ) :=
  ∀ l : ℕ, l ≤ 2 → ∀ k i, StrongSq (cylMeasure U T)
    (fun j z => p j (⌊z.1/h j⌋₊+l) z.2 k i) (fun z => g z k i)

theorem grid_probe_limit (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0))
    (mt : ∀ j, (m j:ℝ)*h j=T) (sm : ContDiff ℝ ∞ φ)
    (kg : HasCompactSupport (fderiv ℝ φ)) (i : S)
    (hv : GridValues U T h v u) (ce : Continuous (Function.uncurry η))
    (be : ∀ t ≥ (0:ℝ), ∀ x, |η t x| ≤ M)
    {f : ℝ × (Fin n → ℝ) → ℝ} (mf : MemLp f 2 (cylMeasure U T)) :
    Tendsto (fun j => ∫ z, cellBlend (h j) (m j)
      (nodeProbe φ (v j) (fun l => η (l*h j)) i) z * f z ∂cylMeasure U T) atTop
      (𝓝 (∫ z, (η z.1 z.2 * fderiv ℝ φ (u z) (Pi.single i 1)) * f z ∂cylMeasure U T)) := by
  have r (l : ℕ) (hl : l ≤ 1) :=
    (euler_bounded_grid U T hp ht ce be l).mul
      (euler_segment_limit sm kg i (hv l (by omega)) (hv (l+1) (by omega))).strong
  have x := r 0 (by decide)
  have y := r 1 (by decide)
  exact euler_blend_strong hp mt (fun j => nodeProbe φ (v j) (fun l => η (l*h j)) i)
    x.target mf x.mem y.mem x.limit y.limit

set_option maxHeartbeats 600000 in
theorem grid_gradient_limit (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0))
    (mt : ∀ j, (m j:ℝ)*h j=T) (sm : ContDiff ℝ ∞ φ)
    (kg : HasCompactSupport (fderiv ℝ φ)) (i : S)
    (hv : GridValues U T h v u) (hg : GridDirections U T h p g)
    (ce : Continuous (Function.uncurry η)) (be : ∀ t ≥ (0:ℝ), ∀ x, |η t x| ≤ M)
    (ca : Continuous (Function.uncurry a)) (ba : ∀ t ≥ (0:ℝ), ∀ x k, |a t x k| ≤ L)
    (k : Fin n) {F : ℝ × (Fin n → ℝ) → ℝ} (mf : MemLp F 2 (cylMeasure U T)) :
    Tendsto (fun j => ∫ z, cellBlend (h j) (m j)
      (fun l x => nodeGrad φ (v j) (p j) (fun l => η (l*h j))
        (fun l => a (l*h j)) i l x k) z * F z ∂cylMeasure U T) atTop
      (𝓝 (∫ z, (η z.1 z.2 * fderiv ℝ (fderiv ℝ φ) (u z) (g z k) (Pi.single i 1) +
        fderiv ℝ φ (u z) (Pi.single i 1) * a z.1 z.2 k) * F z ∂cylMeasure U T)) := by
  have c : Continuous (Function.uncurry (fun t x => a t x k)) := (continuous_apply k).comp ca
  have r (l : ℕ) (hl : l ≤ 1) :=
    ((euler_bounded_grid U T hp ht ce be l).mul
      (euler_segment_deriv_limit sm i (hv l (by omega)) (hv (l+1) (by omega))
        (p := fun j z => p j (⌊z.1/h j⌋₊+l) z.2 k)
        (q := fun j z => p j (⌊z.1/h j⌋₊+(l+1)) z.2 k)
        (r := fun z => g z k) (hg l (by omega) k) (hg (l+1) (by omega) k))).add
      ((euler_segment_limit sm kg i (hv l (by omega)) (hv (l+1) (by omega))).mul
        (euler_bounded_grid U T hp ht c (fun t h x => ba t h x k) l).strong)
  have x := r 0 (by decide)
  have y := r 1 (by decide)
  exact euler_blend_strong hp mt (fun j l x => nodeGrad φ (v j) (p j) (fun l => η (l*h j))
    (fun l => a (l*h j)) i l x k) x.target mf x.mem y.mem x.limit y.limit

end SpatialRDAttractor.Entry
