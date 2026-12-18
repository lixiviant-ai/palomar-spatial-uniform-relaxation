module

public import SpatialRelaxation.TensorNecessaryWeak
public import SpatialRelaxation.UniformCriterion

@[expose] public section
open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*}
    {lo hi Z B : ℝ}

def FixedTensor (D : TensorCoefficients U S lo hi Z) (f : SpatialFlow S n) : Prop :=
  f.A = (fun t x => D.A (t,x)) ∧ f.b = (fun t x => D.b (t,x))

noncomputable def tensorHomogeneous (D : TensorCoefficients U S lo hi Z) (u : ℝ → S → ℝ) :
    SpatialFlow S n :=
  ⟨fun t x => D.A (t,x),fun t x => D.b (t,x),fun _ => u 0,fun t _ => u t,fun _ _ => 0⟩

variable [Fintype S] [Fintype E] {N : Network S E} {q : S → ℝ} {M : Set (S → ℝ)}

theorem tensor_homogeneous_admitted [IsProbabilityMeasure (domainMeasure U)]
    (D : TensorCoefficients U S lo hi Z) {d : S → ℝ} {u : ℝ → S → ℝ}
    (adm : (homogeneousFlow d u).Admitted U N q lo hi B) :
    (tensorHomogeneous D u).Admitted U N q lo hi B ∧ (tensorHomogeneous D u).DriftBound U := by
  have sub (T : ℝ) : Ioc (0:ℝ) T ⊆ Ico (0:ℝ) (T+1) := fun _ hx =>
    ⟨hx.1.le,hx.2.trans_lt (lt_add_one _)⟩
  have weak := tensor_homogeneous_weak (N := N) (u := u)
    (A := (homogeneousFlow d u).A) D adm.data.weak
  refine ⟨⟨⟨weak,adm.data.bounded,adm.data.mu,adm.data.mp,D.ma,?_,adm.data.energy⟩,
    adm.mi,adm.ini,adm.fin,adm.nn,adm.grad,adm.initial_bound,adm.cls⟩,D.mb,?_⟩
  · intro T _
    exact ae_mono (Measure.prod_mono (Measure.restrict_mono (sub T) le_rfl) le_rfl)
      (D.ell (T+1))
  intro T _
  refine ⟨|Z|,?_⟩
  have h := ae_mono (Measure.prod_mono (Measure.restrict_mono (sub T) le_rfl)
    (le_refl (domainMeasure U))) (D.hb (T+1))
  filter_upwards [h] with z hz
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg Z)).mpr fun k =>
    (hz k).trans (le_abs_self _)

/-- A coefficient family containing the constant-in-space trajectories of a
single admissible tensor and drift already detects every small seed. -/
theorem tensor_family_criterion (D : TensorCoefficients U S lo hi Z)
    (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hb : 0 ≤ B)
    (hm : ∀ m ∈ M, (∀ i, 0 ≤ m i) ∧ N.SameClass m q ∧ entropy q m ≤ B)
    {coef : SpatialFlow S n → Prop} (hc : ∀ u, coef (tensorHomogeneous D u)) :
    (SeedMargin N M ↔ UniformFamily U N q lo hi B M coef (fun e _ => e)) ∧
    (SeedMargin N M ↔ UniformFamily U N q lo hi B M coef (fun _ l => l)) := by
  let _ := domainProbability op bd conn.nonempty
  let d := fun _ : S => lo
  have hd : ∀ i, lo ≤ d i ∧ d i ≤ hi := fun _ => ⟨le_rfl,lh⟩
  let tests := fun f : SpatialFlow S n => ∃ u, f = homogeneousFlow d u
  have all := uniform_criterion op bd conn lip hq hl lh hb hd hm
    (coef := fun _ => True) (fun _ => trivial)
  have few := uniform_criterion op bd conn lip hq hl lh hb hd hm
    (coef := tests) (fun u => ⟨u,rfl⟩)
  have transfer (obs : ℝ → ℝ → ℝ)
      (wide : SeedMargin N M ↔ UniformFamily U N q lo hi B M (fun _ => True) obs)
      (narrow : SeedMargin N M ↔ UniformFamily U N q lo hi B M tests obs) :
      SeedMargin N M ↔ UniformFamily U N q lo hi B M coef obs := by
    constructor
    · intro h ε ep
      obtain ⟨T,tp,tail⟩ := wide.mp h ε ep
      exact ⟨T,tp,fun f a b _ => tail f a b trivial⟩
    intro h
    apply narrow.mpr
    intro ε ep
    obtain ⟨T,tp,tail⟩ := h ε ep
    refine ⟨T,tp,?_⟩
    rintro f adm _ ⟨u,rfl⟩ mem
    obtain ⟨ad,dr⟩ := tensor_homogeneous_admitted D adm
    exact tail (tensorHomogeneous D u) ad dr (hc u) mem
  exact ⟨transfer _ all.1 few.1,transfer _ all.2 few.2⟩

theorem tensor_uniform_criterion (D : TensorCoefficients U S lo hi Z)
    (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (lh : lo ≤ hi) (hb : 0 ≤ B)
    (hm : ∀ m ∈ M, (∀ i, 0 ≤ m i) ∧ N.SameClass m q ∧ entropy q m ≤ B) :
    (SeedMargin N M ↔ UniformFamily U N q lo hi B M (FixedTensor D) (fun e _ => e)) ∧
    (SeedMargin N M ↔ UniformFamily U N q lo hi B M (FixedTensor D) (fun _ l => l)) :=
  tensor_family_criterion D op bd conn lip hq hl lh hb hm (fun _ => ⟨rfl,rfl⟩)

end SpatialRDAttractor.Entry
