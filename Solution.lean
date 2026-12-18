module

public import Mathlib
public import SpatialRelaxation.PrescribedExistence
public import SpatialRelaxation.StrongAttraction
public import SpatialRelaxation.ActiveRestart
public import SpatialRelaxation.PrescribedCriterion
public import SpatialRelaxation.TensorRateGlobal
public import SpatialRelaxation.JordanEnvelope
public import SpatialRelaxation.SharpAttainment
public import SpatialRelaxation.ClassicalGreenSup

@[expose] public section

open MeasureTheory Real Set Filter Topology Metric
open scoped ContDiff NNReal ENNReal

namespace SpatialRelaxation

open SpatialRDAttractor SpatialRDAttractor.Entry SpatialRDAttractor.Entry.SpatialFlow

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {lo hi Z B γ : ℝ} {q d r : S → ℝ} {M : Set (S → ℝ)} {f : SpatialFlow S n}
    {u₀ : (Fin n → ℝ) → S → ℝ}
    {u V : ℝ → (Fin n → ℝ) → S → ℝ}
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}

/-- **Theorem 1.1, existence.** Prescribe a measurable uniformly elliptic tensor and
a bounded drift annihilating ambient gradients. For unseeded data a solution
can be chosen to remain on a proper closed face. -/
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
  exact SpatialRDAttractor.Entry.prescribed_existence op bd conn lip hr hl lh ma ell mb hb div mi ini fin

/-- **Theorem 1.1, seeded data.** The compatible positive equilibrium is unique.
Every solution converges to it in entropy and L¹ at ordinary times on
its continuous representative and at almost every late time on the raw profile. -/
theorem seeded_attraction (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    {r : S → ℝ} (hr : N.Balanced r) (hl : 0 < lo) (hh : 0 < hi)
    (data : AverageData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi)
    (mi : Measurable f.initial) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.initial x i)
    (fin : Integrable (fun x => entropy r (f.initial x)) (domainMeasure U))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.u t x i)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) f.u f.p)
    (dr : f.DriftBound U)
    (hs : N.Seeded (fun i => ∫ x, f.initial x i ∂domainMeasure U)) :
    let m := fun i => ∫ x, f.initial x i ∂domainMeasure U
    ∃ q, N.Balanced q ∧ N.SameClass q m ∧ N.field q = 0 ∧
      (∀ u, (∀ i, 0 < u i) → N.SameClass u m → N.field u = 0 → u = q) ∧
      (∃ v, f.Represents U v ∧
        (∀ w, f.Represents U w → ∀ i, ∀ t ≥ (0:ℝ), v i t = w i t) ∧
        Tendsto (fun t => ∫ x, entropy q (fun i => v i t x) ∂domainMeasure U) atTop (𝓝 0) ∧
        Tendsto (fun t => ∑ i, ∫ x, |v i t x - q i| ∂domainMeasure U) atTop (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
        ∀ᵐ t : ℝ, T ≤ t → Slice U (f.u t) ∧ f.energy U q t < ε ∧ f.distanceTo U q t < ε := by
  exact SpatialRDAttractor.Entry.SpatialFlow.seeded_attraction op bd conn lip hr hl hh data mi ini fin nn grad dr hs

/-- **Theorem 1.1, eventual support.** After stabilization, the restart mean
selects the unique equilibrium in the active class. The support may exceed
the least closed support of the initial data. -/
theorem active_attraction (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hr : N.Balanced r) (hl : 0 < lo) (hh : 0 < hi)
    (data : AverageData (domainMeasure U) N f.A f.b f.initial f.u f.p lo hi)
    (mi : Measurable f.initial) (ini : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.initial x i)
    (fin : Integrable (fun x => entropy r (f.initial x)) (domainMeasure U))
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ f.u t x i)
    (grad : RootGradientLaw (SobolevGradient (domainMeasure U)) f.u f.p)
    (dr : f.DriftBound U) :
    ∃ v, f.Represents U v ∧
      (∀ w, f.Represents U w → ∀ i, ∀ t ≥ (0:ℝ), v i t = w i t) ∧
      ∃ P : Set S, N.ClosedSupport P ∧
      N.closure {i | 0 < ∫ x, f.initial x i ∂domainMeasure U} ⊆ P ∧
      ∃ T a : ℝ, 0 < T ∧ T < a ∧
      (∀ᵐ t : ℝ, T ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 < f.u t x i ↔ i ∈ P) ∧
      (∀ i, ⇑(v i a) =ᵐ[domainMeasure U] fun x => f.u a x i) ∧
      (∀ᵐ x ∂domainMeasure U, ∀ i, 0 < f.u a x i ↔ i ∈ P) ∧
      ∃ q, FaceEquilibrium N P (fun i => ∫ x, f.u a x i ∂domainMeasure U) q ∧
        (∀ y, FaceEquilibrium N P (fun i => ∫ x, f.u a x i ∂domainMeasure U) y → y = q) ∧
        Tendsto (fun t => ∑ i, ∫ x, |v i t x - q i| ∂domainMeasure U) atTop (𝓝 0) := by
  exact SpatialRDAttractor.Entry.SpatialFlow.active_attraction op bd conn lip hr hl hh data mi ini fin nn grad dr

/-- **Theorem 1.2.** For each fixed admissible tensor and drift, a common
positive seed margin is necessary and sufficient separately for uniform
entropy relaxation and uniform L¹ convergence over the given means. -/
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
  exact SpatialRDAttractor.Entry.prescribed_criterion op bd conn lip hq hl lh ma ell mb hb div hb₀ hm

/-- **Theorem 1.2, common time.** With a common positive seed margin and
entropy budget, one time works for both errors and every admitted trajectory,
including varying coefficients. No common drift bound enters that time. -/
theorem uniform_attraction (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hq : N.Balanced q) (hl : 0 < lo) (hh : 0 < hi) (hb : 0 ≤ B) (hg : 0 < γ)
    {ε : ℝ} (ep : 0 < ε) :
    ∃ T : ℝ, 0 < T ∧ ∀ w : SpatialFlow S n, w.Admitted U N q lo hi B → w.Margin U N γ →
      w.DriftBound U → (∃ v, w.Represents U v) ∧
      ∀ v, w.Represents U v → ∀ t ≥ T, TailBound U q v t ε := by
  exact SpatialRDAttractor.Entry.SpatialFlow.uniform_attraction op bd conn lip hq hl hh hb hg ep

/-- **Section 5.1, static entropy rate.** The limiting static quotient gives an exponential
entropy bound and half the exponent in L¹. For arbitrary tensors use the
ellipticity floor in the quotient. Diagonal diffusion permits its actual values. -/
theorem tensor_exponential [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi) (hd : ∀ i, lo ≤ d i) :
    ∃ l : ℝ, 0 < l ∧ StaticQuotient U N q d l ∧
    ∀ B : ℝ, 0 ≤ B → ∀ γ : ℝ, 0 < γ →
      ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ f : SpatialFlow S n,
      f.Admitted U N q lo hi B → f.Margin U N γ → f.DriftBound U →
      (f.A = (fun _ _ => spatialDiagonal n d) ∨ d = (fun _ => lo)) →
      f.HasEnvelope U q (l/2) 0 C D 1 := by
  exact SpatialRDAttractor.Entry.tensor_exponential hn op bd conn lip hq hl hh hd

/-- **Theorem 5.1, upper bounds.** For fixed diagonal diffusion without drift, the slowest compatible
Neumann modes and their largest Jordan blocks determine a common upper
envelope. It is uniform for a fixed seed margin and scales with the
amplitude of sufficiently small perturbations. -/
theorem sharp_envelope [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi) :
    ∃ (b : NeumannBasis U) (s : Finset b.ι) (ρ : ℝ) (k : ℕ) (δ : ℝ),
    SharpBand N q d b s ρ k ∧ 0 < δ ∧ δ ≤ 1 ∧
    ∀ B : ℝ, 0 ≤ B →
    (∀ γ : ℝ, 0 < γ → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ f : SpatialFlow S n,
      f.Admitted U N q lo hi B → f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      f.Margin U N γ → f.HasEnvelope U q ρ k C D 1) ∧
    (∀ f : SpatialFlow S n, f.Admitted U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      N.Seeded (fun i => ∫ x, f.initial x i ∂domainMeasure U) →
      ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ f.HasEnvelope U q ρ k C D 1) ∧
    (∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ f : SpatialFlow S n, f.Admitted U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ε^2 ≤ δ →
      (∫ x, entropy q (f.initial x) ∂domainMeasure U) ≤ ε^2 →
      f.HasEnvelope U q ρ k C D ε) := by
  exact SpatialRDAttractor.Entry.sharp_envelope hn op bd conn lip hq hl lh hd

/-- **Theorem 5.1, sharpness.** A single Neumann mode gives arbitrarily small positive perturbations
attaining the spectral exponent and polynomial degree. Solutions exist
for these traces and all admitted solutions with these traces and
coefficients obey matching upper and lower bounds. -/
theorem sharp_attainment [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi)
 :
    ∃ (b : NeumannBasis U) (s : Finset b.ι) (ρ : ℝ) (k : ℕ),
    SharpBand N q d b s ρ k ∧
    ∃ (j : b.ι) (x : S → ℝ) (δ K W C D : ℝ), j ∈ s ∧ x ≠ 0 ∧
    0 < δ ∧ 0 < K ∧ 0 < W ∧ 0 < C ∧ 0 < D ∧
    ∀ a : ℝ, 0 < a → a ≤ δ →
      let u := b.seedData q j x a
      Measurable u ∧ (∀ᵐ z ∂domainMeasure U, ∀ i, 0 < u z i ∧ |u z i-q i| ≤ a*K) ∧
      N.SameClass (fun i => ∫ z, u z i ∂domainMeasure U) q ∧
      Integrable (fun z => entropy q (u z)) (domainMeasure U) ∧
      (∫ z, entropy q (u z) ∂domainMeasure U) ≤ (W*a)^2 ∧ (W*a)^2 ≤ 1 ∧
      b.coordinateMap N q j (fun i =>
        ∫ z, b.e j z * ((u z i-q i)/√(q i)) ∂domainMeasure U) = a • x ∧
      (∃ f : SpatialFlow S n, f.initial = u ∧ f.Admitted U N q lo hi 1 ∧
        f.b = 0 ∧ f.A = (fun _ _ => spatialDiagonal n d) ∧
        f.HasEnvelope U q ρ k C D (W*a) ∧ AttainsRate f U q ρ k) ∧
      ∀ f : SpatialFlow S n, f.initial = u → f.Admitted U N q lo hi 1 →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      f.HasEnvelope U q ρ k C D (W*a) ∧ AttainsRate f U q ρ k := by
  exact SpatialRDAttractor.Entry.sharp_attainment hn op bd conn lip hq hl lh hd

/-- **Classical consequence of Theorems 1.1 and 5.1.** Start strictly positive
on the closure and assume the scalar Neumann Green identities and regularity
in ClassicalGreen. The original concentrations converge in entropy and L¹ to the
unique compatible positive equilibrium. A global range bound also gives the
spectral upper bound pointwise from time one, without a positive lower bound. -/
theorem classical_green_sup [Nonempty S] (hn : 0 < n)
    (h : ClassicalGreen U N d u V)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hr : N.Balanced r)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi)
    (init : ∀ x ∈ closure U, ∀ i, 0 < u 0 x i) :
    let m := fun i => ∫ x, u 0 x i ∂domainMeasure U
    ∃ q, N.Balanced q ∧ N.SameClass q m ∧ N.field q = 0 ∧
      (∀ y, (∀ i, 0 < y i) → N.SameClass y m → N.field y = 0 → y = q) ∧
      Tendsto (fun t => ∫ x, entropy q (u t x) ∂domainMeasure U) atTop (𝓝 0) ∧
      Tendsto (fun t => ∑ i, ∫ x, |u t x i - q i| ∂domainMeasure U) atTop (𝓝 0) ∧
      ∃ (b : NeumannBasis U) (s : Finset b.ι) (ρ : ℝ) (k : ℕ),
        SharpBand N q d b s ρ k ∧
        ∀ R : ℝ, 0 < R → (∀ t ≥ (0:ℝ), ∀ x ∈ U, ‖u t x‖ ≤ R) →
        ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 1 ≤ t → ∀ x ∈ U, ∀ i,
          |u t x i-q i| ≤ M*((1+t)^k*exp (-ρ*t)) := by
  exact SpatialRDAttractor.Entry.classical_green_sup hn h op bd conn lip hr hl lh hd init

end SpatialRelaxation
