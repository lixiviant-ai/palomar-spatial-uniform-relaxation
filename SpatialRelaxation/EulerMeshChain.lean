module

public import SpatialRelaxation.EulerGridChain
public import SpatialRelaxation.EulerGridSubsequence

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
theorem euler_mesh_chain (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (tp : 0 < T) (th : T ≤ H-1)
    (sm : ContDiff ℝ ∞ φ) (kg : HasCompactSupport (fderiv ℝ φ))
    (cb : ∀ x y i, |eulerSeg φ x y i| ≤ C) (mp : 0 ≤ M) (cp : 0 ≤ C)
    {u₀ : S → (Fin n → ℝ) → ℝ} {V : S → ℝ × (Fin n → ℝ) → ℝ}
    (eq : ∀ i, CapEquation U H (|M*C|+3) B (u₀ i) (V i) (f i) (F i))
    {G : S → Fin n → ℝ × (Fin n → ℝ) → ℝ}
    (mg : ∀ i k, MemLp (G i k) 2 (cylMeasure U H))
    (sg : ∀ i, ∀ᵐ t ∂volume.restrict (Ico (0:ℝ) H), SobolevGradient (domainMeasure U)
      (fun x => V i (t,x)) (fun x k => G i k (t,x)))
    (b : ∀ i, ∀ᵐ z ∂cylMeasure U H, |V i z| ≤ K)
    {r : (Fin n → ℝ) → Fin n → S → ℝ} {D : ℝ}
    (hw : ∀ i, SobolevGradient (domainMeasure U) (fun x => w x i) (fun x k => r x k i))
    (bw : ∀ᵐ x ∂domainMeasure U, ∀ i, |w x i| ≤ D)
    (err : ∀ i, (∫ x, |w x i-A-u₀ i x| ∂domainMeasure U) ≤ δ)
    (ce : Continuous (Function.uncurry η)) (se : ∀ x, ContDiff ℝ 1 (fun t => η t x))
    (be : ∀ t ≥ (0:ℝ), ∀ x, |η t x| ≤ M)
    (de : ∀ t ≥ (0:ℝ), ∀ x, |deriv (fun r => η r x) t| ≤ L)
    (ca : Continuous (Function.uncurry a)) (ba : ∀ t ≥ (0:ℝ), ∀ x k, |a t x k| ≤ L)
    (ha : ∀ t ≥ 0, SobolevGradient (domainMeasure U) (η t) (a t))
    (off : ∀ t ≥ T, η t = 0 ∧ a t = 0) :
    |(∫ x, φ (w x) * η 0 x ∂domainMeasure U) +
      (∫ z, deriv (fun t => η t z.2) z.1 * φ (fun i => A+V i z) ∂cylMeasure U T) +
      capForcing U T φ η a (fun z i => A+V i z) (fun z k i => G i k z) f F| ≤ Fintype.card S * (B + M*C*δ) := by
  let m := fun j : ℕ => j+1
  let h := fun j : ℕ => T * (1/((j:ℝ)+1))
  have hp (j) : 0 < h j := by unfold h; positivity
  have ht : Tendsto h atTop (𝓝 0) := by
    simpa [h] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T
  have mt (j) : (m j:ℝ)*h j=T := by
    simp only [m,h,Nat.cast_add,Nat.cast_one]
    field_simp
  let v := fun j l x i => gridNode (h j) (m j) A (fun y => w y i) (V i) l x
  let p := fun j l x k i => gridNode (h j) (m j) 0 (fun y => r y k i) (G i k) l x
  have tl := th.trans (sub_le_self _ zero_le_one)
  have info (j l i) := gridNode_gradient (hp j) (m j) ((mt j).le.trans tl) A (hw i)
    (bw.mono fun _ h => (h i).trans (le_max_right K D)) (eq i).val (mg i) (sg i)
    ((b i).mono fun _ h => h.trans (le_max_left K D)) l
  have bv (j l) : ∀ᵐ x ∂domainMeasure U, ∀ i, |v j l x i| ≤ |A|+max K D :=
    ae_all_iff.mpr fun i => (info j l i).2
  have sub : cylMeasure U T ≤ cylMeasure U H := cylMeasure_mono tl
  obtain ⟨σ,inc,cv⟩ := euler_grid_subsequence (w := fun i x => w x i)
    hp ht mt (fun i => (eq i).val.mono_measure sub) (fun i => (hw i).1) A bv
  have cg := euler_grid_directions (w := fun i x k => r x k i)
    (fun j => hp (σ j)) (ht.comp inc.tendsto_atTop) (m := m ∘ σ) (fun j => mt (σ j))
    (fun i k => (mg i k).mono_measure sub) (fun i k => (hw i).2.1 k)
  have cell (j l) (hl : l < m j) (x i) :
      v j (l+1) x i = A + eulerCell (gridCell (h j) l) (V i) x := by
    simp only [v,gridNode,ite_eq_left hl]
  exact euler_grid_chain (v := v ∘ σ) (p := p ∘ σ) (m := m ∘ σ)
    op bd ne (fun j => hp (σ j)) (ht.comp inc.tendsto_atTop) (fun j => mt (σ j))
    th sm kg cb mp cp eq cv cg (fun j l i => (info (σ j) l i).1)
    (fun j => bv (σ j)) (fun j => cell (σ j)) (fun _ => rfl) err ce se be de ca ba ha off

end SpatialRDAttractor.Entry
