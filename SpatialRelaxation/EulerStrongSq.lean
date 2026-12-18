module

public import SpatialRelaxation.EulerProductStrong
public import SpatialRelaxation.EulerNodeSample
public import SpatialRelaxation.EulerSampleAE

@[expose] public section
open MeasureTheory Set Real Filter Topology
namespace SpatialRDAttractor.Entry
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

structure StrongSq (μ : Measure X) (a : ℕ → X → ℝ) (v : X → ℝ) : Prop where
  mem : ∀ j, MemLp (a j) 2 μ
  target : MemLp v 2 μ
  limit : Tendsto (fun j => ∫ z, (a j z-v z)^2 ∂μ) atTop (𝓝 0)

structure BoundedPointwise (μ : Measure X) (a : ℕ → X → ℝ) (v : X → ℝ) : Prop where
  meas : ∀ j, AEStronglyMeasurable (a j) μ
  target : AEStronglyMeasurable v μ
  bound : ∃ M : ℝ, (∀ j, ∀ᵐ z ∂μ, |a j z| ≤ M) ∧ ∀ᵐ z ∂μ, |v z| ≤ M
  limit : ∀ᵐ z ∂μ, Tendsto (fun j => a j z) atTop (𝓝 (v z))

variable {a b : ℕ → X → ℝ} {v w : X → ℝ}

theorem StrongSq.add (ha : StrongSq μ a v) (hb : StrongSq μ b w) :
    StrongSq μ (fun j z => a j z+b j z) (fun z => v z+w z) := by
  refine ⟨fun j => (ha.mem j).add (hb.mem j),ha.target.add hb.target,?_⟩
  refine Truncation.sq_limit (a := fun j z => a j z-v z) (b := fun j z => b j z-w z)
    (fun j => (ha.mem j).sub ha.target) (fun j => (hb.mem j).sub hb.target)
    (fun j => ((ha.mem j).add (hb.mem j)).sub (ha.target.add hb.target)) ha.limit hb.limit ?_
  intro j z
  rw [show a j z + b j z - (v z + w z) = a j z - v z + (b j z - w z) by ring]
  exact abs_add_le _ _

theorem StrongSq.subseq (ha : StrongSq μ a v) {σ : ℕ → ℕ} (inc : StrictMono σ) :
    StrongSq μ (fun j => a (σ j)) v :=
  ⟨fun j => ha.mem (σ j),ha.target,ha.limit.comp inc.tendsto_atTop⟩

theorem BoundedPointwise.mul (ha : BoundedPointwise μ a v) (hb : StrongSq μ b w) :
    StrongSq μ (fun j z => a j z*b j z) (fun z => v z*w z) := by
  obtain ⟨_,ba,bv⟩ := ha.bound
  obtain ⟨m,t,l⟩ := euler_product_strong ha.meas ha.target ba bv ha.limit
    hb.mem hb.target hb.limit
  exact ⟨m,t,l⟩

theorem BoundedPointwise.strong [IsFiniteMeasure μ] (ha : BoundedPointwise μ a v) :
    StrongSq μ a v := by
  have h : StrongSq μ (fun _ _ => 1) (fun _ => 1) :=
    ⟨fun _ => memLp_const _,memLp_const _,by simp⟩
  simpa using ha.mul h

variable {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {T : ℝ} {h : ℕ → ℝ} {m : ℕ → ℕ}

theorem nodeSample_strong (hp : ∀ j, 0 < h j) (ht : Tendsto h atTop (𝓝 0))
    (mt : ∀ j, (m j:ℝ)*h j=T)
    {u : ℝ × (Fin n → ℝ) → ℝ} {w : (Fin n → ℝ) → ℝ}
    (hu : MemLp u 2 (cylMeasure U T)) (hw : MemLp w 2 (domainMeasure U))
    (l : ℕ) (A : ℝ) :
    StrongSq (cylMeasure U T) (fun j => nodeSample (h j) (m j) l A w u)
      (fun z => A+u z) :=
  ⟨fun j => nodeSample_mem (hp j) _ (mt j) hu hw l A,(memLp_const A).add hu,
    nodeSample_limit hp ht mt hu hw l A⟩

theorem nodeSample_joint {S : Type*} [Fintype S] (hp : ∀ j, 0 < h j)
    (ht : Tendsto h atTop (𝓝 0)) (mt : ∀ j, (m j:ℝ)*h j=T)
    {u : S → ℝ × (Fin n → ℝ) → ℝ} {w : S → (Fin n → ℝ) → ℝ}
    (hu : ∀ i, MemLp (u i) 2 (cylMeasure U T)) (hw : ∀ i, MemLp (w i) 2 (domainMeasure U))
    (A : ℝ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᵐ z ∂cylMeasure U T, ∀ l : Fin 3,
      Tendsto (fun j i => nodeSample (h (σ j)) (m (σ j)) l A (w i) (u i) z)
        atTop (𝓝 (fun i => A+u i z)) := by
  have s (p : Fin 3 × S) := nodeSample_strong hp ht mt (hu p.2) (hw p.2) p.1 A
  obtain ⟨σ,inc,lim⟩ := euler_sample_ae
    (u := fun j (p : Fin 3 × S) => nodeSample (h j) (m j) p.1 A (w p.2) (u p.2))
    (v := fun p z => A+u p.2 z) (fun j p => (s p).mem j)
    (fun p => (s p).target) (fun p => (s p).limit)
  exact ⟨σ,inc,lim.mono fun _ hz l => tendsto_pi_nhds.mpr fun i => hz (l,i)⟩

end SpatialRDAttractor.Entry
