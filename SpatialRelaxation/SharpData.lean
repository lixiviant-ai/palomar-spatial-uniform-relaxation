module

public import SpatialRelaxation.SharpFamily
public import SpatialRelaxation.SharpSeed
public import SpatialRelaxation.SharpEntropy

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi : ℝ}

/-- A ray of positive compatible data converging uniformly in essential
supremum to q, with matching upper and lower rates for every admitted
solution having the specified trace. -/
theorem sharp_data [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi) :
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
      ∀ f : SpatialFlow S n, f.initial = u → f.Admitted U N q lo hi 1 →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      f.HasEnvelope U q ρ k C D (W*a) ∧ AttainsRate f U q ρ k := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨b,s,ρ,k,band,j,x,hj,xn,compat,work⟩ := sharp_family hn op bd conn lip hq hl lh hd
  obtain ⟨L,lp,bound⟩ := b.bounded op bd conn.nonempty lip j
  let p := fun i => √(q i)*(b.shapeSign j*x i)
  let v := fun z i => b.e j z * p i
  have mv : Measurable v :=
    Measurable.of_eval fun i => (Lp.stronglyMeasurable (b.e j)).measurable.mul_const _
  let K := L*‖p‖+1
  have kp : 0 < K := by unfold K; positivity
  have small : ∀ᵐ z ∂domainMeasure U, ∀ i, |v z i| ≤ K := by
    filter_upwards [bound] with z hz i
    unfold v K
    rw [abs_mul]
    have h := norm_le_pi_norm p i
    rw [Real.norm_eq_abs] at h
    exact (mul_le_mul hz h (abs_nonneg _) lp.le).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨W,r,wp,rp,entropyBound⟩ := sharp_entropy hq.1 v mv kp small
  obtain ⟨δ,C,D,dp,cp,dd,attain⟩ := work W wp
  refine ⟨b,s,ρ,k,band,j,x,min r δ,K,W,C,D,hj,xn,lt_min rp dp,kp,wp,cp,dd,?_⟩
  intro a ap ha u
  have eq : (fun z i => q i+a*v z i) = u := by
    funext z i
    unfold u NeumannBasis.seedData v p
    ring
  have h := entropyBound a ap (le_min_iff.mp ha).1
  have hh : (∀ᵐ z ∂domainMeasure U, ∀ i, 0 < u z i) ∧
      Integrable (fun z => entropy q (u z)) (domainMeasure U) ∧
      (∫ z, entropy q (u z) ∂domainMeasure U) ≤ (W*a)^2 := by
    rw [← eq]
    exact h
  obtain ⟨pos,fin,en⟩ := hh
  obtain ⟨sq,lower⟩ := attain a ap (le_min_iff.mp ha).2
  have proj := b.seed_project hq j x compat a
  refine ⟨?_,?_,b.seed_class op bd conn.nonempty hq j x compat a,fin,en,sq,proj,?_⟩
  · rw [← eq]
    exact Measurable.of_eval fun i => measurable_const.add
      (measurable_const.mul ((measurable_pi_apply i).comp mv))
  · filter_upwards [pos,small] with z hz sz i
    refine ⟨hz i,?_⟩
    rw [← eq,add_sub_cancel_left,abs_mul,abs_of_pos ap]
    exact mul_le_mul_of_nonneg_left (sz i) ap.le
  intro f init adm zero diag
  apply lower f adm zero diag
  · rw [init]
    exact en
  rw [init]
  exact proj

end SpatialRDAttractor.Entry

