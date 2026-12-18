module

public import SpatialRelaxation.FlowTail
public import SpatialRelaxation.FlowCompact
public import SpatialRelaxation.FiniteWindow

@[expose] public section

open MeasureTheory Real Filter Topology Set
open scoped ContDiff
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi B : ℝ}

namespace SpatialFlow
variable {f : SpatialFlow S n} {ζ : (S → ℝ) → ℝ} {R : Set ℝ}

variable {γ : ℝ}

def Margin (f : SpatialFlow S n) (U : Set (Fin n → ℝ)) (N : Network S E) (γ : ℝ) : Prop :=
  ∀ Z, N.Siphon Z → γ ≤ ∑ i ∈ Z, ∫ x, f.initial x i ∂domainMeasure U

/-- Intermediate essential-time formulation of the sufficiency direction. -/
def UniformAE (U : Set (Fin n → ℝ)) (N : Network S E) (q : S → ℝ)
    (lo hi B γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 ≤ T ∧ ∀ f : SpatialFlow S n,
    f.Admitted U N q lo hi B → f.Margin U N γ →
    ∀ᵐ t : ℝ, T ≤ t → f.energy U q t < ε

theorem Regular.refine {Q : Set ℝ} (h : f.Regular U N q B ζ R)
    (hq : ∀ᵐ t : ℝ, 0 ≤ t → t ∈ Q) : f.Regular U N q B ζ (R ∩ Q) := by
  refine ⟨⟨?_,fun t ht => h.positive t ht.1,fun t ht => h.nn t ht.1,
    fun t ht => h.fin t ht.1,fun t ht => h.bound t ht.1,fun t ht => h.cls t ht.1,
    fun _ ha _ ht hat => h.anti ha.1 ht.1 hat,h.budget⟩,
    fun a ha t ht => h.restart a ha.1 t ht.1⟩
  filter_upwards [h.full,hq] with t ht hm tp
  exact ⟨ht tp,hm tp.le⟩

/-- The moving-horizon data obtained if the uniform estimate fails.
The cutoff and all concentration floors precede the sequence of solutions. -/
structure Failure (U : Set (Fin n → ℝ)) (N : Network S E) (q : S → ℝ)
    (lo hi B γ : ℝ) where
  ε : ℝ
  pos : 0 < ε
  ζ : (S → ℝ) → ℝ
  sm : ContDiff ℝ ∞ ζ
  kg : HasCompactSupport ζ
  rng : ∀ x : S → ℝ, (∀ i, 0 ≤ x i) → ζ x ∈ Icc (0:ℝ) 1
  one : ∀ x : S → ℝ, (∀ i, 0 ≤ x i) → (∀ i, x i ≤ meanCeiling q B) → ζ x = 1
  d : ℝ → Ioi (0:ℝ) → ℝ
  dp : ∀ T η, 0 < d T η
  g : ℕ → SpatialFlow S n
  D : ℕ → Set ℝ
  T : ℕ → ℝ
  ad : ∀ j, (g j).Admitted U N q lo hi B
  margin : ∀ j, (g j).Margin U N γ
  reg : ∀ j, (g j).Regular U N q B ζ (D j)
  endReg : ∀ j, T j ∈ D j
  late : ∀ j : ℕ, (j:ℝ) ≤ T j
  floorE : ∀ j, ε ≤ (g j).energy U q (T j)
  window : ∀ j L η, ∀ t ∈ D j, (Fintype.card S:ℝ)+1 ≤ t → t ≤ L → ∀ i,
    (domainMeasure U).real {x | (g j).u t x i ≤ d L η} < (η:ℝ)
  tail : SmallTail g U N q

theorem failure_of_not_uniform (op : IsOpen U) (bd : Bornology.IsBounded U)
    (conn : IsConnected U) (lip : LipschitzBoundary U)
    (hq : N.Balanced q) (hl : 0 < lo) (hh : 0 < hi) (hb : 0 ≤ B) (hg : 0 < γ)
    (bad : ¬ UniformAE U N q lo hi B γ) :
    Nonempty (Failure U N q lo hi B γ) := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨ζ,sm,kg,rng,one⟩ := moment_cutoff S (meanCeiling_nonneg q B)
  obtain ⟨d,dp,win⟩ := finiteWindow op bd conn lip hq hl hh hb hg
  unfold UniformAE at bad
  obtain ⟨ε,hε⟩ := not_forall.mp bad
  obtain ⟨pos,fail⟩ := not_imp.mp hε
  have pick (j : ℕ) :
      ∃ (g : SpatialFlow S n) (D : Set ℝ) (T : ℝ),
      g.Admitted U N q lo hi B ∧ g.Margin U N γ ∧ g.Regular U N q B ζ D ∧
      T ∈ D ∧ (j:ℝ) ≤ T ∧ ε ≤ g.energy U q T ∧
      ∀ L η, ∀ t ∈ D, (Fintype.card S:ℝ)+1 ≤ t → t ≤ L → ∀ i,
        (domainMeasure U).real {x | g.u t x i ≤ d L η} < (η:ℝ) := by
    by_contra no
    apply fail
    refine ⟨(j:ℝ)+1,by positivity,?_⟩
    intro g ad margin
    obtain ⟨Q,r⟩ := ad.regular op bd conn.nonempty hq hh hb sm kg
    obtain ⟨W,_,full,small⟩ := win ad.data ad.mi ad.ini ad.fin ad.nn ad.grad ad.initial_bound margin
    have reg := r.refine full
    filter_upwards [reg.full] with T ht late
    have lt : (j:ℝ) < T := (lt_add_one _).trans_le late
    by_contra! floorE
    exact no ⟨g,Q ∩ W,T,ad,margin,reg,ht ((Nat.cast_nonneg j).trans_lt lt),lt.le,
      floorE,fun L η t m => small L η t m.2⟩
  choose g D T ad margin reg endReg late floorE window using pick
  obtain ⟨s,mono,tail⟩ := tail_subsequence hq.1 hb ad (fun j => (reg j).toEnergyTimes)
  refine ⟨⟨ε,pos,ζ,sm,kg,rng,one,d,dp,g ∘ s,D ∘ s,T ∘ s,fun j => ad (s j),
    fun j => margin (s j),fun j => reg (s j),fun j => endReg (s j),?_,
    fun j => floorE (s j),fun j => window (s j),tail⟩⟩
  exact fun j => (Nat.cast_le.mpr (mono.id_le j)).trans (late (s j))

end SpatialFlow
end SpatialRDAttractor.Entry

