module

public import SpatialRelaxation.HomogeneousGlobal
public import SpatialRelaxation.HomogeneousFlow
public import SpatialRelaxation.Necessity

@[expose] public section

open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q d : S → ℝ} {lo hi B : ℝ} {M : Set (S → ℝ)}

def SeedMargin (N : Network S E) (M : Set (S → ℝ)) : Prop :=
  ∃ γ : ℝ, 0 < γ ∧ ∀ m ∈ M, ∀ Z : Finset S, N.Siphon Z → γ ≤ ∑ i ∈ Z, m i

/-- The time is common to every initial profile, solution and coefficient
choice in the family. The observable takes entropy and L¹ error as arguments. -/
def UniformFamily (U : Set (Fin n → ℝ)) (N : Network S E) (q : S → ℝ)
    (lo hi B : ℝ) (M : Set (S → ℝ)) (coef : SpatialFlow S n → Prop)
    (obs : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧
    ∀ f : SpatialFlow S n, f.Admitted U N q lo hi B → f.DriftBound U → coef f →
      (fun i => ∫ x, f.initial x i ∂domainMeasure U) ∈ M →
      (∃ v, f.Represents U v) ∧ ∀ v, f.Represents U v → ∀ t ≥ T,
        obs (∫ x, entropy q (fun i => v i t x) ∂domainMeasure U)
          (∑ i, ∫ x, |v i t x - q i| ∂domainMeasure U) < ε

private theorem necessary (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (hq : N.Balanced q) (hl : 0 < lo) (lh : lo ≤ hi)
    (hd : ∀ i, lo ≤ d i ∧ d i ≤ hi)
    (hm : ∀ m ∈ M, (∀ i, 0 ≤ m i) ∧ N.SameClass m q ∧ entropy q m ≤ B)
    {coef : SpatialFlow S n → Prop} (hc : ∀ u, coef (homogeneousFlow d u))
    {obs : ℝ → ℝ → ℝ}
    (close : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ w : S → ℝ, (∀ i, 0 ≤ w i) →
      obs (entropy q w) (∑ i, |w i - q i|) < δ → (∑ i, |w i - q i|) < ε)
    (un : UniformFamily U N q lo hi B M coef obs) : SeedMargin N M := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨L,lp,box⟩ := entropy_box hq.1 B
  apply N.uniform_margin hq.1 M lp
  intro Z hz
  obtain ⟨δ,dp,near⟩ := close _ (half_pos (Finset.sum_pos (fun i (_ : i ∈ Z) => hq.1 i) hz.1))
  obtain ⟨T,tp,tail⟩ := un δ dp
  refine ⟨T,tp.le,?_⟩
  intro m mem
  obtain ⟨mn,cls,b⟩ := hm m mem
  obtain ⟨u,init,ct,nn,ode,en⟩ := Network.global_reaction hq mn
  refine ⟨u,init,fun t ht i => ⟨nn t ht.1 i,box _ (nn t ht.1) ((en t ht.1).trans b) i⟩,
    fun t ht => hasDerivAt_pi.mp (ode t ht.1),near _ (nn T tp.le) ?_⟩
  have adm := homogeneous_admitted op bd conn hl lh hd ct nn ode
    (q := q) (B := B) (by rwa [init]) (by rwa [init])
  have st := (tail _ adm (homogeneous_drift U d u) (hc u)
    (by simpa [homogeneousFlow,init] using mem)).2 _ (homogeneous_represents U d ct) T le_rfl
  let v := fun i => Lp.const 1 (domainMeasure U) (u T i)
  have eq : ∀ᵐ x ∂domainMeasure U, ∀ i, v i x = u T i :=
    ae_all_iff.mpr fun i => Lp.coeFn_const _ _ _
  have e : (∫ x, entropy q (fun i => v i x) ∂domainMeasure U) = entropy q (u T) := by
    calc
      _ = ∫ _x, entropy q (u T) ∂domainMeasure U :=
        integral_congr_ae (eq.mono fun _ h => congrArg (entropy q) (funext h))
      _ = _ := by simp
  have l (i) : (∫ x, |v i x - q i| ∂domainMeasure U) = |u T i - q i| := by
    calc
      _ = ∫ _x, |u T i - q i| ∂domainMeasure U :=
        integral_congr_ae (eq.mono fun _ h => congrArg (fun z => |z - q i|) (h i))
      _ = _ := by simp
  change obs (∫ x, entropy q (fun i => v i x) ∂domainMeasure U)
    (∑ i, ∫ x, |v i x - q i| ∂domainMeasure U) < δ at st
  simpa only [e,l] using st

/-- Uniform attraction is equivalent to a common seed margin, separately
for each error. Any coefficient class containing the homogeneous tests works. -/
theorem uniform_criterion (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hb : 0 ≤ B) (hd : ∀ i, lo ≤ d i ∧ d i ≤ hi)
    (hm : ∀ m ∈ M, (∀ i, 0 ≤ m i) ∧ N.SameClass m q ∧ entropy q m ≤ B)
    {coef : SpatialFlow S n → Prop} (hc : ∀ u, coef (homogeneousFlow d u)) :
    (SeedMargin N M ↔ UniformFamily U N q lo hi B M coef (fun e _ => e)) ∧
    (SeedMargin N M ↔ UniformFamily U N q lo hi B M coef (fun _ l => l)) := by
  let _ := domainProbability op bd conn.nonempty
  have suff (obs : ℝ → ℝ → ℝ) (pick : ∀ e l ε, e < ε → l < ε → obs e l < ε)
      (h : SeedMargin N M) : UniformFamily U N q lo hi B M coef obs := by
    obtain ⟨γ,gp,margin⟩ := h
    intro ε ep
    obtain ⟨T,tp,tail⟩ := SpatialFlow.uniform_attraction op bd conn lip hq hl (hl.trans_le lh) hb gp ep
    refine ⟨T,tp,?_⟩
    intro f adm dr _ mem
    obtain ⟨ex,all⟩ := tail f adm (margin _ mem) dr
    refine ⟨ex,?_⟩
    intro v hv t ht
    exact pick _ _ _ (all v hv t ht).2.2.1 (all v hv t ht).2.2.2
  refine ⟨⟨suff _ (fun _ _ _ h _ => h),necessary op bd conn hq hl lh hd hm hc ?_⟩,
    ⟨suff _ (fun _ _ _ _ h => h),necessary op bd conn hq hl lh hd hm hc
      (fun ε ep => ⟨ε,ep,fun _ _ h => h⟩)⟩⟩
  intro ε ep
  let Q := ∑ j, q j
  have qp : 0 ≤ Q := Finset.sum_nonneg fun j _ => (hq.1 j).le
  let a := ε / (2*(Q+1))
  have pa : 0 < a := by unfold a; positivity
  have eq : a*(2*(Q+1)) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨a*ε/2/(a+1),by positivity,?_⟩
  intro w nn small
  have k := (lt_div_iff₀ (by positivity : 0 < a+1)).mp small
  have b := SpatialFlow.energy_distance (f := homogeneousFlow d (fun _ => w)) (U := U)
    (t := 0) pa hq.1 ⟨measurable_const,Eventually.of_forall fun _ => nn,
      fun _ => integrable_const _⟩ (integrable_const (μ := domainMeasure U) (entropy q w))
  simp [SpatialFlow.energy,SpatialFlow.distanceTo,homogeneousFlow] at b
  apply (mul_lt_mul_iff_right₀ pa).mp
  refine b.trans_lt ?_
  change (a+1)*entropy q w + a^2*Q < a*ε
  linarith only [k,congrArg (fun x => a*x) eq,sq_nonneg a]

def FixedDiffusion (d : S → ℝ) (f : SpatialFlow S n) : Prop :=
  f.A = (fun _ _ i k l => if k = l then d i else 0) ∧ f.b = (fun _ _ => 0)

theorem fixed_uniform_criterion (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hb : 0 ≤ B) (hd : ∀ i, lo ≤ d i ∧ d i ≤ hi)
    (hm : ∀ m ∈ M, (∀ i, 0 ≤ m i) ∧ N.SameClass m q ∧ entropy q m ≤ B) :
    (SeedMargin N M ↔ UniformFamily U N q lo hi B M (FixedDiffusion d) (fun e _ => e)) ∧
    (SeedMargin N M ↔ UniformFamily U N q lo hi B M (FixedDiffusion d) (fun _ l => l)) :=
  uniform_criterion op bd conn lip hq hl lh hb hd hm (fun _ => ⟨rfl,rfl⟩)

end SpatialRDAttractor.Entry

