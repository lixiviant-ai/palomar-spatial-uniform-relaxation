module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
open MeasureTheory Filter Topology
namespace SpatialRDAttractor.Entry

variable {X : Type*} [MeasurableSpace X]

/-- Convert the integral Cauchy criterion to an extraction that also
works after any previous strictly increasing restriction of the indices. -/
private theorem fast_step (μ : Measure X) (f : ℕ → X → ℝ)
    (hf : ∀ m, MemLp (f m) 2 μ)
    (c : Tendsto (fun z : ℕ × ℕ => ∫ x, (f z.1 x - f z.2 x)^2 ∂μ) atTop (𝓝 0))
    (τ : {t : ℕ → ℕ // StrictMono t}) :
    ∃ η : ℕ → ℕ, StrictMono η ∧ ∀ᵐ x ∂μ, ∃ y : ℝ,
      Tendsto (fun j => f (τ.val (η j)) x) atTop (𝓝 y) := by
  let z := fun m => (hf m).toLp
  have cz : CauchySeq z := by
    have cs : Tendsto (fun p : ℕ × ℕ => ‖z p.1 - z p.2‖^2) atTop (𝓝 0) := by
      refine c.congr' (Eventually.of_forall fun p => ?_)
      change _ = ‖z p.1 - z p.2‖^2
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      have e : ⇑(z p.1 - z p.2) =ᵐ[μ] f p.1 - f p.2 :=
        (Lp.coeFn_sub _ _).trans ((hf p.1).coeFn_toLp.sub (hf p.2).coeFn_toLp)
      filter_upwards [e] with x hx
      simp only [Real.inner_apply,hx,Pi.sub_apply,sq]
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using cs.sqrt
  obtain ⟨w,lim⟩ := cauchySeq_tendsto_of_complete cz
  obtain ⟨η,hη,ae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (lim.comp τ.property.tendsto_atTop)).exists_seq_tendsto_ae
  refine ⟨η,hη,?_⟩
  filter_upwards [ae,ae_all_iff.mpr (fun j => (hf j).coeFn_toLp)] with x hx ex
  exact ⟨w x,hx.congr' (Eventually.of_forall fun j => ex (τ.val (η j)))⟩

/-- Diagonal extraction for countably many measures. At each stage refine
the previous subsequence. Every later diagonal term belongs to its tail. -/
theorem euler_fast {I : Type*} [Countable I] (μ : I → Measure X) (f : I → ℕ → X → ℝ)
    (hf : ∀ i m, MemLp (f i m) 2 (μ i))
    (c : ∀ i, Tendsto (fun z : ℕ × ℕ => ∫ x, (f i z.1 x - f i z.2 x)^2 ∂μ i)
      atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, ∀ᵐ x ∂μ i, ∃ y : ℝ,
      Tendsto (fun j => f i (σ j) x) atTop (𝓝 y) := by
  cases isEmpty_or_nonempty I with
  | inl h => exact ⟨id,strictMono_id,fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨e,onto⟩ := exists_surjective_nat I
    choose η inc conv using fun n => fast_step (μ (e n)) (f (e n)) (hf (e n)) (c (e n))
    let a : ℕ → {t : ℕ → ℕ // StrictMono t} := Nat.rec ⟨id,strictMono_id⟩
      (fun n t => ⟨t.val ∘ η n t,t.property.comp (inc n t)⟩)
    have step (n j : ℕ) : (a (n+1)).val j = (a n).val (η n (a n) j) := rfl
    let σ := fun j => (a j).val j
    have ms : StrictMono σ := by
      apply strictMono_nat_of_lt_succ
      intro n
      unfold σ
      rw [step]
      exact (a n).property ((Nat.lt_succ_self n).trans_le ((inc n (a n)).id_le _))
    have tail (n m : ℕ) (hm : n ≤ m) (j : ℕ) :
        ∃ k ≥ j, (a m).val j = (a n).val k := by
      induction m, hm using Nat.le_induction generalizing j with
      | base => exact ⟨j,le_rfl,rfl⟩
      | succ m _ ih =>
        rw [step]
        obtain ⟨k,hk,eq⟩ := ih (η m (a m) j)
        exact ⟨k,((inc m (a m)).id_le j).trans hk,eq⟩
    refine ⟨σ,ms,?_⟩
    intro i
    obtain ⟨n,rfl⟩ := onto i
    filter_upwards [conv n (a n)] with x hx
    obtain ⟨y,hy⟩ := hx
    refine ⟨y,?_⟩
    intro s hs
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hy.eventually hs)
    change ∀ᶠ j in atTop, f (e n) (σ j) x ∈ s
    filter_upwards [eventually_ge_atTop (n+1),eventually_ge_atTop N] with j hj hj'
    obtain ⟨k,hk,eq⟩ := tail (n+1) j hj j
    change f (e n) ((a j).val j) x ∈ s
    rw [eq,step]
    exact hN k (hj'.trans hk)

end SpatialRDAttractor.Entry
