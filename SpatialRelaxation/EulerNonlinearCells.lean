module

public import SpatialRelaxation.EulerShiftCells
public import SpatialRelaxation.EulerNodeProbe
public import SpatialRelaxation.EulerSegmentSobolev
public import SpatialRelaxation.NeumannProduct

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S : Type*} [Fintype S] [DecidableEq S]
    {T M B τ A K δ C : ℝ} {φ : (S → ℝ) → ℝ}

noncomputable def nodeGrad (φ : (S → ℝ) → ℝ)
    (v : ℕ → (Fin n → ℝ) → S → ℝ) (p : ℕ → (Fin n → ℝ) → Fin n → S → ℝ)
    (a : ℕ → (Fin n → ℝ) → ℝ) (r : ℕ → (Fin n → ℝ) → Fin n → ℝ)
    (i : S) (j : ℕ) (x : Fin n → ℝ) (k : Fin n) :=
  a j x * fderiv ℝ (fun z : (S → ℝ) × (S → ℝ) => eulerSeg φ z.1 z.2 i)
    (v j x,v (j+1) x) (p j x k,p (j+1) x k) +
      eulerSeg φ (v j x) (v (j+1) x) i * r j x k

set_option maxHeartbeats 700000 in
theorem euler_nonlinear_cells (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (sm : ContDiff ℝ ∞ φ) (cb : ∀ x y i, |eulerSeg φ x y i| ≤ C)
    (mp : 0 ≤ M) (cp : 0 ≤ C)
    {u₀ : S → (Fin n → ℝ) → ℝ} {u f : S → ℝ × (Fin n → ℝ) → ℝ}
    {F : S → Fin n → ℝ × (Fin n → ℝ) → ℝ}
    (eq : ∀ i, CapEquation U T (|M*C|+3) B (u₀ i) (u i) (f i) (F i))
    (tp : 0 < τ) (m : ℕ) (mt : m*τ ≤ T-1)
    (v : ℕ → (Fin n → ℝ) → S → ℝ) (p : ℕ → (Fin n → ℝ) → Fin n → S → ℝ)
    (hv : ∀ j i, SobolevGradient (domainMeasure U) (fun x => v j x i) (fun x k => p j x k i))
    (bv : ∀ j, ∀ᵐ x ∂domainMeasure U, ∀ i, |v j x i| ≤ K)
    (cell : ∀ j < m, ∀ x i, v (j+1) x i = A + eulerCell (gridCell τ j) (u i) x)
    (init : ∀ i, (∫ x, |v 0 x i-A-u₀ i x| ∂domainMeasure U) ≤ δ)
    (a : ℕ → (Fin n → ℝ) → ℝ) (r : ℕ → (Fin n → ℝ) → Fin n → ℝ)
    (ha : ∀ j, SobolevGradient (domainMeasure U) (a j) (r j))
    (ba : ∀ j, ∀ᵐ x ∂domainMeasure U, |a j x| ≤ M)
    (off : ∀ j ≥ m, a j = 0 ∧ r j = 0) :
    |(∫ x, φ (v 0 x)*a 0 x + ∑ j ∈ Finset.range m,
      φ (v (j+1) x)*(a (j+1) x - a j x) ∂domainMeasure U) +
      ∑ i, ((∫ z, cellBlend τ m (nodeProbe φ v a i) z * f i z ∂cylMeasure U T) -
        ∑ k, ∫ z, cellBlend τ m (fun j x => nodeGrad φ v p a r i j x k) z *
          F i k z ∂cylMeasure U T)| ≤ Fintype.card S * (B + M*C*δ) := by
  have grad (i j) : SobolevGradient (domainMeasure U) (nodeProbe φ v a i j)
      (nodeGrad φ v p a r i j) :=
    (ha j).product (euler_segment_sobolev (v := v j) (w := v (j+1))
      (p := p j) (r := p (j+1)) sm (hv j) (hv (j+1)) (bv j) (bv (j+1)) i)
      (ba j) (ae_of_all _ fun _ => cb _ _ i)
  have bb (i j) : ∀ᵐ x ∂domainMeasure U, |nodeProbe φ v a i j x| ≤ M*C := by
    filter_upwards [ba j] with x hx
    rw [nodeProbe,abs_mul]
    exact mul_le_mul hx (cb _ _ i) (abs_nonneg _) mp
  have stop (i j) (h : m ≤ j) : nodeProbe φ v a i j = 0 ∧ nodeGrad φ v p a r i j = 0 := by
    obtain ⟨e,d⟩ := off j h
    constructor
    · funext x
      simp [nodeProbe,e]
    · funext x k
      simp [nodeGrad,e,d]
  have int (i) : Integrable (fun x => v 0 x i-A-u₀ i x) (domainMeasure U) :=
    (((hv 0 i).1.integrable (by norm_num)).sub (integrable_const A)).sub
      ((eq i).init.integrable (by norm_num))
  have step (i) := (eq i).shift_cells op bd ne tp m mt (grad i) (bb i) (stop i)
    A (fun j x => v j x i) (int i) (fun j h x => cell j h x i)
  exact node_probe_error sm v a m (fun x => congrFun (off m le_rfl).1 x) _
    (fun i => (step i).1) fun i => (step i).2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (init i) (mul_nonneg mp cp)))

end SpatialRDAttractor.Entry
