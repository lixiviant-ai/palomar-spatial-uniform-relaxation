module

public import SpatialRelaxation.ProfileCost
public import SpatialRelaxation.ProfilePair
public import SpatialRelaxation.ProfileSquare
public import SpatialRelaxation.ProfileBound
public import SpatialRelaxation.ProfileIntegral

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S]
    {q : S → ℝ} {b : NeumannBasis U}

noncomputable def profileError (U : Set (Fin n → ℝ)) (q : S → ℝ)
    (u z : (Fin n → ℝ) → S → ℝ) :=
  ∑ i, ∫ x, |u x i-q i-√(q i)*z x i| ∂domainMeasure U

theorem profile_test (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (N : Network S E) (hq : ∀ i, 0 < q i)
    (s : Finset b.ι) (M : b.ι → ℝ) (mp : ∀ j, 0 < M j) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (u : (Fin n → ℝ) → S → ℝ) (Y : b.ι → S → ℝ) (a h : ℝ),
    (∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i) →
    (∀ i, Integrable (fun x => u x i) (domainMeasure U)) →
    Integrable (fun x => entropy q (u x)) (domainMeasure U) →
    (b.zero ∈ s → N.meanMode q (Y b.zero)) →
    (∀ j ∈ s, CoefficientControl N b j q (M j) u (Y j)) →
    (∫ x, entropy q (u x) ∂domainMeasure U) ≤ h^2 →
    0 ≤ a → a ≤ h → C*h ≤ 1 →
    a * profileError U q u (b.synthesis s Y) ≤
      (∫ x, entropy q (u x) ∂domainMeasure U) - (∑ j ∈ s, ∑ i, Y j i^2)/2 +
      K*(a^2+h^3) := by
  let _ := domainProbability op bd ne
  obtain ⟨L,lp,bound⟩ := b.synthesis_bound op bd ne lip hq s M mp
  let P := ∑ j ∈ s, ∑ _i : S, (M j)^2
  let Q := ∑ i, q i
  have pn : 0 ≤ P := by unfold P; positivity
  have qn : 0 ≤ Q := Finset.sum_nonneg fun i _ => (hq i).le
  let K := 1 + P + Q + 8*Q*(1+L)^3
  refine ⟨2*(1+L),K,by positivity,by unfold K; positivity,?_⟩
  intro u Y a h nn iu ie compat ctl small ap ah late
  have hp := ap.trans ah
  obtain ⟨size,cost⟩ := profile_cost hp small mp ctl
  let v := fun x i => (u x i-q i)/√(q i)
  obtain ⟨ip,pair⟩ := b.synthesis_pair_compatible op bd ne lip N q s Y compat v
    (fun i => ((iu i).sub (integrable_const _)).div_const _)
  have bh : L*h ≤ (1+L)*h := by nlinarith
  have tilt := (bound Y h hp size).mono fun x hx i => (hx i).trans bh
  have est := profile_integral (z := b.synthesis s Y) hq nn iu
    (fun i => b.synthesis_integrable s Y i) ie ip (b.synthesis_sq_integrable s Y) tilt ap
    (ah.trans (by nlinarith)) (by rwa [← mul_assoc])
  unfold v at pair
  rw [pair] at est
  simp only [b.synthesis_square] at est
  rw [Finset.sum_comm (s := Finset.univ) (t := s)] at est
  have ka : Q/2 ≤ K := by
    unfold K
    linarith only [pn,qn,show 0 ≤ 8*Q*(1+L)^3 by positivity]
  have kh : P+8*Q*(1+L)^3 ≤ K := by unfold K; linarith
  unfold profileError
  unfold P Q at ka kh
  linarith only [cost,est,mul_le_mul_of_nonneg_right ka (sq_nonneg a),
    mul_le_mul_of_nonneg_right kh (pow_nonneg hp 3)]

end SpatialRDAttractor.Entry

