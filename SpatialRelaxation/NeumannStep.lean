module

public import SpatialRelaxation.NeumannDamped
public import SpatialRelaxation.SpectralBootstrap

@[expose] public section
open MeasureTheory Set Filter Real
namespace SpatialRDAttractor.Entry

theorem weighted_unit {a k K Y E F : ℝ} {g : ℝ → ℝ}
    (kp : 0 ≤ k) (cp : 0 ≤ K)
    (ineq : exp (2*k*(a+1))*F ≤ exp (2*k*a)*E +
      ∫ v in Ioc a (a+1), exp (2*k*v)*(K*g v))
    (bound : ∀ v ∈ Ioc a (a+1), g v ≤ Y^2) :
    F ≤ exp (-2*k)*E + K*Y^2 := by
  let L := exp (2*k*(a+1))*(K*Y^2)
  have upper : (∫ v in Ioc a (a+1), exp (2*k*v)*(K*g v)) ≤ L := by
    by_cases hi : IntegrableOn (fun v => exp (2*k*v)*(K*g v)) (Ioc a (a+1)) volume
    · have c : IntegrableOn (fun _ => L) (Ioc a (a+1)) volume := integrable_const _
      have m : (∫ v in Ioc a (a+1), exp (2*k*v)*(K*g v)) ≤
          ∫ _ in Ioc a (a+1), L := by
        refine integral_mono_ae hi c ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound v hv) cp)
          (exp_pos _).le).trans (mul_le_mul_of_nonneg_right
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv.2 (by positivity))) (by positivity))
      simpa [setIntegral_const,Real.volume_real_Ioc] using m
    rw [integral_undef hi]
    unfold L
    positivity
  apply le_of_mul_le_mul_left _ (exp_pos (2*k*(a+1)))
  rw [mul_add (exp _),← mul_assoc,← exp_add,show 2*k*(a+1)+ -2*k = 2*k*a by ring]
  exact ineq.trans (add_le_add_right upper _)

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi r l : ℝ}

theorem entropy_step
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi)
    (hd : ∀ i, lo ≤ d i) (lp : 0 < l) (lr : l < r) (b : NeumannBasis U)
    (s : Finset b.ι) (hz : b.zero ∈ s)
    (high : ∀ j ∉ s, ∀ i, r ≤ b.μ j * d i)
    (M : b.ι → ℝ) (mp : ∀ j, 0 < M j) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < K ∧ ∀ B : ℝ, 0 ≤ B → ∀ f : SpatialFlow S n,
    f.Admitted U N q lo hi B → f.A = (fun _ _ => spatialDiagonal n d) →
    ∀ y : b.ι → ModePath S, (∀ j, ∀ᵐ t : ℝ, 0 < t → CoefficientControl N b j q (M j) (f.u t) ((y j).value t)) →
    ∃ R : Set ℝ, f.EnergyTimes U N q B R ∧
      ∀ a ∈ insert (0:ℝ) R, a+1 ∈ R → f.traceEnergy U q a ≤ δ →
      ∀ Y : ℝ, (∀ v ∈ Ioc a (a+1), (∑ j ∈ s, ∑ i, (y j).value v i^2) ≤ Y^2) →
        f.energy U q (a+1) ≤ exp (-2*l)*f.traceEnergy U q a + K*Y^2 := by
  obtain ⟨δ,K,dp,du,kp,law⟩ := damped_entropy op bd ne lip hq hl hh hd lp lr b s hz high M mp
  refine ⟨δ,K,dp,du,kp,?_⟩
  intro B hb f h ha y ctl
  obtain ⟨R,reg,step⟩ := law B hb f h ha y ctl
  refine ⟨R,reg,?_⟩
  intro a ar tr small Y bound
  exact weighted_unit lp.le kp.le (step a ar _ tr (lt_add_one _).le small) bound

end SpatialRDAttractor.Entry

