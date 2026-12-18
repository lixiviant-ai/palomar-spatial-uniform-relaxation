module

public import SpatialRelaxation.NeumannResolvent
public import SpatialRelaxation.NeumannFormEnergy
public import SpatialRelaxation.RootVarianceCore
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! The unique constant mode of the normalized connected Neumann domain. -/

@[expose] public section

open Set Filter MeasureTheory

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {ι : Type*}
    (e : HilbertBasis ι ℝ (DomainL2 U)) (μ : ι → ℝ) (w : ι → neumannForm U)

/-- The constant concentration one has zero gradient in the closed form. -/
theorem form_one (U : Set (Fin n → ℝ)) [IsFiniteMeasure (domainMeasure U)] :
    ∃ z : neumannForm U, formInclusion U z = Lp.const 2 (domainMeasure U) (1:ℝ) ∧
      ∀ v : neumannForm U, inner ℝ v z = inner ℝ (formInclusion U v) (formInclusion U z) := by
  let j : JetL2 U := WithLp.toLp 2 (Lp.const 2 (domainMeasure U) (1:ℝ),0)
  have mem : j ∈ smoothJets U := by
    refine ⟨fun _ => 1,contDiff_const,Lp.coeFn_const _ _ _,fun i => ?_⟩
    change ⇑(0 : DomainL2 U) =ᵐ[domainMeasure U] _
    simp [coordGradient]
    exact Lp.coeFn_zero ℝ 2 (domainMeasure U)
  refine ⟨⟨j,(smoothJets U).le_topologicalClosure mem⟩,rfl,fun v => ?_⟩
  change inner ℝ v.val.fst j.fst + inner ℝ v.val.snd (0 : PiLp 2 (fun _ : Fin n => DomainL2 U)) =
    inner ℝ v.val.fst j.fst
  rw [inner_zero_right,add_zero]

theorem inner_domain_const [IsFiniteMeasure (domainMeasure U)] (v : DomainL2 U) (c : ℝ) :
    inner ℝ v (Lp.const 2 (domainMeasure U) c) = c * ∫ x, v x ∂domainMeasure U := by
  rw [L2.inner_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_const 2 (domainMeasure U) c] with x hx
  rw [Real.inner_apply,hx]
  exact mul_comm _ _

theorem neumann_mode_energy (jw : ∀ i, formInclusion U (w i) = e i)
    (weak : ∀ i v, inner ℝ (w i) v = (1+μ i)*inner ℝ (e i) (formInclusion U v))
    (i : ι) :
    (∫ x, ∑ k, ((w i).val.snd k x)^2 ∂domainMeasure U) = μ i := by
  have b := weak i (w i)
  rw [jw,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,e.orthonormal.norm_eq_one] at b
  have p := form_norm_sq (w i)
  rw [jw,e.orthonormal.norm_eq_one] at p
  linarith

private theorem zero_mode (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (jw : ∀ i, formInclusion U (w i) = e i)
    (weak : ∀ i v, inner ℝ (w i) v = (1+μ i)*inner ℝ (e i) (formInclusion U v))
    (i : ι) (hi : μ i = 0) :
    |∫ x, e i x ∂domainMeasure U| = 1 ∧
      ⇑(e i) =ᵐ[domainMeasure U] fun _ => ∫ x, e i x ∂domainMeasure U := by
  let _ := domainProbability op bd conn.nonempty
  let m := ∫ x, e i x ∂domainMeasure U
  obtain ⟨P,_,pc⟩ := rootPoincare op bd conn lip
  have b := pc _ _ (form_gradient (w i))
  rw [jw,neumann_mode_energy e μ w jw weak i,hi,mul_zero] at b
  have z : (∫ x, (e i x - m)^2 ∂domainMeasure U) = 0 :=
    le_antisymm b (integral_nonneg fun _ => sq_nonneg _)
  have int := ((Lp.memLp (e i)).sub (memLp_const m)).integrable_sq
  have a : ⇑(e i) =ᵐ[domainMeasure U] fun _ => m := by
    have zz := (integral_eq_zero_iff_of_nonneg
      (f := fun x => (e i x - m)^2) (fun _ => sq_nonneg _) int).mp z
    filter_upwards [zz] with x hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have one : (∫ x, (e i x)^2 ∂domainMeasure U) = 1 := by
    rw [← domainL2_norm_sq,e.orthonormal.norm_eq_one,one_pow]
  have eq : (∫ x, (e i x)^2 ∂domainMeasure U) = ∫ _ : Fin n → ℝ, m^2 ∂domainMeasure U :=
    integral_congr_ae (a.mono fun _ hx => congrArg (fun r : ℝ => r^2) hx)
  rw [eq,integral_const,probReal_univ,one_smul] at one
  refine ⟨?_,a⟩
  change |m| = 1
  rw [← Real.sqrt_sq_eq_abs,one,Real.sqrt_one]

theorem neumann_constant (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (e : HilbertBasis ι ℝ (DomainL2 U)) (μ : ι → ℝ) (w : ι → neumannForm U)
    (jw : ∀ i, formInclusion U (w i) = e i)
    (weak : ∀ i v, inner ℝ (w i) v = (1+μ i)*inner ℝ (e i) (formInclusion U v)) :
    ∃ i₀, μ i₀ = 0 ∧ (∃ c : ℝ, |c| = 1 ∧ ⇑(e i₀) =ᵐ[domainMeasure U] fun _ => c) ∧
      ∀ i, i ≠ i₀ → μ i ≠ 0 ∧ (∫ x, e i x ∂domainMeasure U) = 0 := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨z,jz,oz⟩ := form_one U
  let a := formInclusion U z
  have one : inner ℝ a a = 1 := by
    unfold a
    rw [jz,inner_domain_const,one_mul]
    refine Eq.trans (integral_congr_ae (Lp.coeFn_const _ _ _)) ?_
    simp [Function.const]
  have ex : ∃ i, inner ℝ (e i) a ≠ 0 := by
    by_contra! p
    have b := e.tsum_inner_mul_inner a a
    rw [one] at b
    simp [p] at b
  obtain ⟨i₀,ne⟩ := ex
  have zero : μ i₀ = 0 := by
    have b := weak i₀ z
    rw [oz,jw] at b
    apply (mul_eq_zero.mp (show μ i₀ * inner ℝ (e i₀) a = 0 by
      unfold a
      linarith)).resolve_right ne
  obtain ⟨abs,eq⟩ := zero_mode e μ w op bd conn lip jw weak i₀ zero
  refine ⟨i₀,zero,⟨_,abs,eq⟩,?_⟩
  intro i ne
  let m := ∫ x, e i₀ x ∂domainMeasure U
  have nz : m ≠ 0 := abs_pos.mp (show 0 < |m| by rw [show |m| = 1 from abs]; exact one_pos)
  have c : e i₀ = Lp.const 2 (domainMeasure U) m :=
    Lp.ext (eq.trans (Lp.coeFn_const _ _ _).symm)
  have b : inner ℝ (e i) (e i₀) = 0 := e.orthonormal.2 ne
  rw [c,inner_domain_const] at b
  have e₀ := (mul_eq_zero.mp b).resolve_left nz
  refine ⟨fun h => ?_,e₀⟩
  have a' := (zero_mode e μ w op bd conn lip jw weak i h).1
  rw [e₀,abs_zero] at a'
  exact zero_ne_one a'

end SpatialRDAttractor.Entry

