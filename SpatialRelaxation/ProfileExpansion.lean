module

public import SpatialRelaxation.ProfileAll
public import SpatialRelaxation.ProfileNorm
public import SpatialRelaxation.ProfileCompare

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {ρ C lo hi B γ R α L : ℝ}
    {b : NeumannBasis U}

/-- One real slow coefficient for the entire trajectory, common to every
continuous representative and to the spatial and entropy expansions. -/
def SlowExpansion (U : Set (Fin n → ℝ)) (N : Network S E) (q d : S → ℝ)
    (b : NeumannBasis U) (s : Finset b.ι) (ρ α L ξ T P Q : ℝ) (M : b.ι → ℝ)
    (f : SpatialFlow S n) (ε : ℝ) : Prop :=
  ∃ (y : b.ι → ModePath S) (w : ∀ j : s, N.modeSpace q (b.μ j)),
    (∀ j, CoefficientControl N b j q (M j) f.initial (y j).start) ∧
    LeadingModes N q d b s ρ α L ε y w ∧
    ∀ v, f.Represents U v → ∀ t : ℝ, T ≤ t →
      let u := fun x i => v i t x
      let Z := slowValue N q d b s w t
      profileError U q u (b.synthesis s Z) ≤ P*exp (-(ρ+ξ)*t) ∧
      |(∫ x, entropy q (u x) ∂domainMeasure U) - (∑ j ∈ s, ∑ i, Z j i^2)/2| ≤
        Q*exp (-(2*ρ+ξ)*t)

theorem profile_expansion (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hh : 0 < hi) (hb : 0 ≤ B)
    (rp : 0 < ρ) (ag : ρ < α) (gg : 2*ρ < γ) (cp : 0 < C) (pr : 0 < R) (lp : 0 < L)
    (d : S → ℝ) (s : Finset b.ι) (M : b.ι → ℝ) (mp : ∀ j, 0 < M j) (k : ℕ) (lo : ℝ) :
    ∃ ξ T P Q : ℝ, 0 < ξ ∧ 0 < T ∧ 0 < P ∧ 0 < Q ∧
    ∀ (f : SpatialFlow S n) (D ε : ℝ), 0 < ε → ε ≤ 1 →
      f.Admitted U N q lo hi B → f.HasEnvelope U q ρ k C D ε →
      ModalEstimate U N q d b s ρ α γ L R M f ε →
      SlowExpansion U N q d b s ρ α L ξ T P Q M f ε := by
  obtain ⟨β,σ,T,P,A,_,br,rs,sa,prod,tp,pp,ap,all⟩ :=
    profile_all op bd conn lip hq hh hb rp ag gg cp pr s M mp k lo
  obtain ⟨J,jp,lead⟩ := profile_leading N q d b s M mp lo hi B ρ α lp
  obtain ⟨K,kp,cmp⟩ := profile_compare op bd conn.nonempty lip hq.1 s
  obtain ⟨F,fp,norm⟩ := profile_norm (S := S) s M mp ap jp
  let ξ := β+σ-2*ρ
  refine ⟨ξ,T,P+K*J,P+F,sub_pos.mpr prod,tp,by positivity,by positivity,?_⟩
  rintro f D ε ep eu h he ⟨y,w,init,mean,slow,ctl⟩
  refine ⟨y,w,init,slow,?_⟩
  intro v hv t late u Z
  have pos := tp.trans_le late
  obtain ⟨size,sp,en⟩ := all f y D ε ep eu h he mean ctl v hv t late
  let Y := fun j => (y j).value t
  have decay {a c : ℝ} (ac : a ≤ c) : exp (-c*t) ≤ exp (-a*t) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ac) pos.le)
  have close (j) (hj : j ∈ s) (i) : |Y j i-Z j i| ≤ J*exp (-σ*t) :=
    (lead f y w ε ep eu h init mean slow j hj t pos i).trans
      (mul_le_mul_of_nonneg_left (decay sa.le) jp.le)
  constructor
  · have iu (i) : Integrable (fun x => u x i) (domainMeasure U) :=
      L1.integrable_coeFn (v i t)
    refine (cmp u Y Z _ iu (by positivity) close).trans ?_
    refine le_trans (b := (P+K*J)*exp (-σ*t)) ?_
      (mul_le_mul_of_nonneg_left (decay (by unfold ξ; linarith)) (by positivity))
    rw [add_mul,mul_assoc K]
    exact add_le_add sp le_rfl
  have e := norm Y Z _ _ (exp_pos _).le (decay (br.trans rs).le) size close
  have prod_eq : exp (-(2*ρ+ξ)*t) = exp (-β*t)*exp (-σ*t) := by
    rw [← exp_add]
    congr 1
    unfold ξ
    ring
  rw [prod_eq]
  have small : exp (-σ*t)^2 ≤ exp (-β*t)*exp (-σ*t) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (decay (br.trans rs).le) (exp_pos _).le
  have upper := en.trans (mul_le_mul_of_nonneg_left small pp.le)
  change |(∫ x, entropy q (u x) ∂domainMeasure U) - (∑ j ∈ s, ∑ i, Y j i^2)/2| ≤ _ at upper
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp upper).1,(abs_le.mp upper).2,
    (abs_le.mp e).1,(abs_le.mp e).2,show 0 ≤ F*(exp (-β*t)*exp (-σ*t)) by positivity]

end SpatialRDAttractor.Entry

