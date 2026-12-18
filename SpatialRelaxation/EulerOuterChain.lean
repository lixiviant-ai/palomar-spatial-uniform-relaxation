module

public import SpatialRelaxation.EulerMeshChain
public import SpatialRelaxation.EulerInitialApprox
public import SpatialRelaxation.EulerInitialOuter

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
theorem euler_outer_chain (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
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
    (ce : Continuous (Function.uncurry η)) (se : ∀ x, ContDiff ℝ 1 (fun t => η t x))
    (be : ∀ t ≥ (0:ℝ), ∀ x, |η t x| ≤ M)
    (de : ∀ t ≥ (0:ℝ), ∀ x, |deriv (fun r => η r x) t| ≤ L)
    (ca : Continuous (Function.uncurry a)) (ba : ∀ t ≥ (0:ℝ), ∀ x k, |a t x k| ≤ L)
    (ha : ∀ t ≥ 0, SobolevGradient (domainMeasure U) (η t) (a t))
    (off : ∀ t ≥ T, η t = 0 ∧ a t = 0) :
    |(∫ x, φ (fun i => A+u₀ i x) * η 0 x ∂domainMeasure U) +
      (∫ z, deriv (fun t => η t z.2) z.1 * φ (fun i => A+V i z) ∂cylMeasure U T) +
      capForcing U T φ η a (fun z i => A+V i z) (fun z k i => G i k z) f F| ≤ Fintype.card S * B := by
  let w₀ := fun x i => A+u₀ i x
  have mu (i) : MemLp (fun x => w₀ x i) 2 (domainMeasure U) :=
    (memLp_const A).add (eq i).init
  obtain ⟨D,_,hD⟩ := euler_initial_outer (U := U) sm kg mp
  have me : Measurable (η 0) :=
    (show Continuous (η 0) from ce.comp (continuous_const.prodMk continuous_id')).measurable
  let J := fun w : (Fin n → ℝ) → S → ℝ => ∫ x, φ (w x) * η 0 x ∂domainMeasure U
  let P := ∫ z, deriv (fun t => η t z.2) z.1 * φ (fun i => A+V i z) ∂cylMeasure U T
  let Q := capForcing U T φ η a (fun z i => A+V i z) (fun z k i => G i k z) f F
  have step (δ : ℝ) (dp : 0 < δ) :
      |J w₀ + P + Q| ≤ (Fintype.card S : ℝ)*(B+M*C*δ) + D*δ := by
    obtain ⟨w,r,K',hw,bw,ew⟩ := euler_initial_vector (u := w₀) mu dp
    have err (i) : (∫ x, |w x i-A-u₀ i x| ∂domainMeasure U) ≤ δ := by
      simp_rw [sub_sub]
      exact ew i
    have e : |J w-J w₀| ≤ D*δ :=
      hD w w₀ (fun i => (hw i).1) mu (η 0) me (be 0 le_rfl) δ dp.le ew
    have t : |J w+P+Q| ≤ (Fintype.card S : ℝ)*(B+M*C*δ) :=
      euler_mesh_chain op bd ne tp th sm kg cb mp cp eq mg sg b hw bw err ce se be de ca ba ha off
    rw [show J w₀+P+Q = (J w+P+Q)-(J w-J w₀) by ring]
    exact (abs_sub _ _).trans (add_le_add t e)
  have l : Tendsto (fun δ : ℝ => (Fintype.card S : ℝ)*(B+M*C*δ) + D*δ)
      (𝓝[>] (0:ℝ)) (𝓝 ((Fintype.card S : ℝ)*B)) := by
    have c : Continuous (fun δ : ℝ => (Fintype.card S : ℝ)*(B+M*C*δ) + D*δ) := by fun_prop
    simpa using (c.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  exact ge_of_tendsto l (Eventually.mono self_mem_nhdsWithin fun δ hd => step δ hd)

end SpatialRDAttractor.Entry
