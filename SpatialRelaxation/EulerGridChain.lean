module

public import SpatialRelaxation.EulerGridForcing
public import SpatialRelaxation.EulerOuterTime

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

    {K C B A δ : ℝ} {w : (Fin n → ℝ) → S → ℝ}

set_option maxHeartbeats 1200000 in
theorem euler_grid_chain (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0))
    (mt : ∀ j, (m j:ℝ)*h j=T) (th : T ≤ H-1)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ))
    (cb : ∀ x y i, |eulerSeg φ x y i| ≤ C) (mp : 0 ≤ M) (cp : 0 ≤ C)
    {u₀ : S → (Fin n → ℝ) → ℝ} {V : S → ℝ × (Fin n → ℝ) → ℝ}
    (eq : ∀ i, CapEquation U H (|M*C|+3) B (u₀ i) (V i) (f i) (F i))
    (hv : GridValues U T h v u) (hg : GridDirections U T h p g)
    (grad : ∀ j l i, SobolevGradient (domainMeasure U) (fun x => v j l x i)
      (fun x k => p j l x k i))
    (bv : ∀ j l, ∀ᵐ x ∂domainMeasure U, ∀ i, |v j l x i| ≤ K)
    (cell : ∀ j l, l < m j → ∀ x i, v j (l+1) x i = A + eulerCell (gridCell (h j) l) (V i) x)
    (init : ∀ j, v j 0 = w)
    (err : ∀ i, (∫ x, |w x i-A-u₀ i x| ∂domainMeasure U) ≤ δ)
    (ce : Continuous (Function.uncurry η)) (se : ∀ x, ContDiff ℝ 1 (fun t => η t x))
    (be : ∀ t ≥ (0:ℝ), ∀ x, |η t x| ≤ M)
    (de : ∀ t ≥ (0:ℝ), ∀ x, |deriv (fun r => η r x) t| ≤ L)
    (ca : Continuous (Function.uncurry a)) (ba : ∀ t ≥ (0:ℝ), ∀ x k, |a t x k| ≤ L)
    (ha : ∀ t ≥ 0, SobolevGradient (domainMeasure U) (η t) (a t))
    (off : ∀ t ≥ T, η t = 0 ∧ a t = 0) :
    |(∫ x, φ (w x) * η 0 x ∂domainMeasure U) +
      (∫ z, deriv (fun t => η t z.2) z.1 * φ (u z) ∂cylMeasure U T) +
      capForcing U T φ η a u g f F| ≤ Fintype.card S * (B + M*C*δ) := by
  have tm := euler_outer_time hp ht mt sm hv (fun j l i => (grad j l i).1) bv init ce se be de
  have fr := grid_forcing_limit hp ht mt (th.trans (sub_le_self _ zero_le_one)) sm kg hv hg
    ce be ca ba (off T le_rfl) (fun i => (eq i).source) (fun i => (eq i).flux)
  refine le_of_tendsto (tm.add fr).abs (Eventually.of_forall fun j => ?_)
  have pos (l : ℕ) : 0 ≤ l*h j := mul_nonneg (Nat.cast_nonneg _) (hp j).le
  have tail (l : ℕ) (hl : m j ≤ l) : T ≤ l*h j :=
    (mt j).symm.le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (hp j).le)
  exact euler_nonlinear_cells op bd ne sm cb mp cp eq (hp j) (m j) ((mt j).le.trans th)
    (v j) (p j) (grad j) (bv j) (cell j) (by rw [init j]; exact err)
    (fun l => η (l*h j)) (fun l => a (l*h j)) (fun l => ha _ (pos l))
    (fun l => ae_of_all _ (be _ (pos l))) (fun l hl => off _ (tail l hl))

end SpatialRDAttractor.Entry
