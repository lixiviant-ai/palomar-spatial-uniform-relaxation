module

public import SpatialRelaxation.EulerProductStrong
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section
open MeasureTheory Filter Topology
namespace SpatialRDAttractor.Entry
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Type*}

private def StrongPair (μ : Measure X) (a : ℕ → X → ℝ) (b : X → ℝ) :=
  (∀ j, MemLp (a j) 2 μ) ∧ MemLp b 2 μ ∧
    Tendsto (fun j => ∫ z, (a j z-b z)^2 ∂μ) atTop (𝓝 0)

private theorem add_pair {a b : ℕ → X → ℝ} {c d : X → ℝ}
    (h : StrongPair μ a c) (k : StrongPair μ b d) :
    StrongPair μ (fun j z => a j z+b j z) (fun z => c z+d z) := by
  have m (j) : MemLp (fun z => a j z+b j z) 2 μ := (h.1 j).add (k.1 j)
  have p : MemLp (fun z => c z+d z) 2 μ := h.2.1.add k.2.1
  refine ⟨m,p,Truncation.sq_limit (a := fun j z => a j z-c z) (b := fun j z => b j z-d z)
    (fun j => (h.1 j).sub h.2.1) (fun j => (k.1 j).sub k.2.1)
    (fun j => (m j).sub p) h.2.2 k.2.2 (fun j z => ?_)⟩
  rw [add_sub_add_comm]
  exact abs_add_le _ _

private theorem sum_pair {a : S → ℕ → X → ℝ} {b : S → X → ℝ}
    (h : ∀ i, StrongPair μ (a i) (b i)) (s : Finset S) :
    StrongPair μ (fun j z => ∑ i ∈ s, a i j z) (fun z => ∑ i ∈ s, b i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => MemLp.zero,MemLp.zero,by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add_pair (h i) ih

variable [Fintype S]
private theorem expand_clm [DecidableEq S] (A : ((S → ℝ) × (S → ℝ)) →L[ℝ] ℝ)
    (x y : S → ℝ) :
    A (x,y) = (∑ i, A (Pi.single i 1,0)*x i) + ∑ i, A (0,Pi.single i 1)*y i := by
  have expand (D : (S → ℝ) →L[ℝ] ℝ) (v : S → ℝ) : D v = ∑ i, D (Pi.single i 1)*v i := by
    have eq : v = ∑ i, v i • (Pi.single i (1:ℝ) : S → ℝ) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv => lhs; rw [eq,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
  have lhs := expand (A.comp (ContinuousLinearMap.inl ℝ (S → ℝ) (S → ℝ))) x
  have rhs := expand (A.comp (ContinuousLinearMap.inr ℝ (S → ℝ) (S → ℝ))) y
  calc
    _ = A (x,0) + A (0,y) := by rw [← map_add]; simp
    _ = _ := congrArg₂ (· + ·) lhs rhs

theorem euler_clm_strong {M : ℝ}
    {L : ℕ → X → ((S → ℝ) × (S → ℝ)) →L[ℝ] ℝ}
    {L₀ : X → ((S → ℝ) × (S → ℝ)) →L[ℝ] ℝ}
    {P Q : ℕ → X → S → ℝ} {P₀ Q₀ : X → S → ℝ}
    (ml : ∀ j, AEStronglyMeasurable (L j) μ) (ml₀ : AEStronglyMeasurable L₀ μ)
    (bl : ∀ j, ∀ᵐ z ∂μ, ‖L j z‖ ≤ M) (bl₀ : ∀ᵐ z ∂μ, ‖L₀ z‖ ≤ M)
    (ll : ∀ᵐ z ∂μ, Tendsto (fun j => L j z) atTop (𝓝 (L₀ z)))
    (mp : ∀ j i, MemLp (fun z => P j z i) 2 μ) (mp₀ : ∀ i, MemLp (fun z => P₀ z i) 2 μ)
    (lp : ∀ i, Tendsto (fun j => ∫ z, (P j z i-P₀ z i)^2 ∂μ) atTop (𝓝 0))
    (mq : ∀ j i, MemLp (fun z => Q j z i) 2 μ) (mq₀ : ∀ i, MemLp (fun z => Q₀ z i) 2 μ)
    (lq : ∀ i, Tendsto (fun j => ∫ z, (Q j z i-Q₀ z i)^2 ∂μ) atTop (𝓝 0)) :
    (∀ j, MemLp (fun z => L j z (P j z,Q j z)) 2 μ) ∧
      MemLp (fun z => L₀ z (P₀ z,Q₀ z)) 2 μ ∧
      Tendsto (fun j => ∫ z, (L j z (P j z,Q j z)-L₀ z (P₀ z,Q₀ z))^2 ∂μ)
        atTop (𝓝 0) := by
  classical
  have term (e : (S → ℝ) × (S → ℝ)) {a : ℕ → X → ℝ} {b : X → ℝ}
      (h : StrongPair μ a b) :
      StrongPair μ (fun j z => L j z e * a j z) (fun z => L₀ z e * b z) := by
    have c : Continuous (fun A : ((S → ℝ) × (S → ℝ)) →L[ℝ] ℝ => A e) :=
      continuous_id'.clm_apply continuous_const
    have bound (A : ((S → ℝ) × (S → ℝ)) →L[ℝ] ℝ) (hA : ‖A‖ ≤ M) : |A e| ≤ M*‖e‖ :=
      (A.le_opNorm e).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    exact euler_product_strong (fun j => c.comp_aestronglyMeasurable (ml j))
      (c.comp_aestronglyMeasurable ml₀) (fun j => (bl j).mono fun _ => bound _)
      (bl₀.mono fun _ => bound _) (ll.mono fun _ hz => (c.tendsto _).comp hz)
      h.1 h.2.1 h.2.2
  have p (i) : StrongPair μ (fun j z => P j z i) (fun z => P₀ z i) :=
    ⟨fun j => mp j i,mp₀ i,lp i⟩
  have q (i) : StrongPair μ (fun j z => Q j z i) (fun z => Q₀ z i) :=
    ⟨fun j => mq j i,mq₀ i,lq i⟩
  change StrongPair μ (fun j z => L j z (P j z,Q j z)) (fun z => L₀ z (P₀ z,Q₀ z))
  rw [show (fun j z => L j z (P j z,Q j z)) = _ from
        funext fun j => funext fun z => expand_clm (L j z) (P j z) (Q j z),
      show (fun z => L₀ z (P₀ z,Q₀ z)) = _ from
        funext fun z => expand_clm (L₀ z) (P₀ z) (Q₀ z)]
  exact add_pair (sum_pair (fun i => term (Pi.single i 1,0) (p i)) Finset.univ)
    (sum_pair (fun i => term (0,Pi.single i 1) (q i)) Finset.univ)

end SpatialRDAttractor.Entry
