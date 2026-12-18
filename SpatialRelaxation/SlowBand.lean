module

public import SpatialRelaxation.SlowMode

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {ρ α C lo : ℝ} {k : ℕ}
    {b : NeumannBasis U} {s : Finset b.ι}

theorem SharpBand.enlarge (band : SharpBand N q d b s ρ k)
    (lp : 0 < lo) (hd : ∀ i, lo ≤ d i) :
    ∃ u : Finset b.ι, s ⊆ u ∧ SharpBand N q d b u ρ k ∧
      ∀ j ∉ u, ∀ i, ρ+1 ≤ b.μ j*d i := by
  classical
  let u := s ∪ (b.finite ((ρ+1)/lo)).toFinset
  have sub : s ⊆ u := Finset.subset_union_left
  obtain ⟨hz,rp,low,all,j,hj,z,hz',eq,sz⟩ := band
  refine ⟨u,sub,⟨sub hz,rp,low,?_,j,sub hj,z,hz',eq,sz⟩,?_⟩
  · intro i c hc e
    exact ⟨sub (all i c hc e).1,(all i c hc e).2⟩
  intro i hi a
  have h : (ρ+1)/lo ≤ b.μ i := by
    by_contra! bad
    exact hi (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr bad.le))
  exact ((div_le_iff₀ lp).mp h).trans (mul_le_mul_of_nonneg_left (hd a) (b.nonneg i))

def LeadingModes (N : Network S E) (q d : S → ℝ) (b : NeumannBasis U) (s : Finset b.ι)
    (ρ α L ε : ℝ) (y : b.ι → ModePath S)
    (w : ∀ j : s, N.modeSpace q (b.μ j)) : Prop :=
  ∀ j : s, let μ := b.μ j
           let A := N.modeEnd q d μ
           let x := modeLift N q μ (y j).start
           w j ∈ slowSpace A ρ ∧ modeConj N q μ (w j) = w j ∧
             ‖w j - slowProject A ρ x‖ ≤ L*ε^2 ∧
             ∀ t : ℝ, 0 < t →
               ‖modeLift N q μ ((y j).value t) - jordanOperator A t (w j)‖ ≤
                 L*exp (-α*t)*(‖(y j).start‖+ε^2)

theorem band_expansion (band : SharpBand N q d b s ρ k)
    (F : b.ι → S → ℝ) (fp : ∀ j i, 0 < F j i) (cp : 0 < C) :
    ∃ α L : ℝ, ρ < α ∧ α < 2*ρ ∧ 0 < L ∧ ∀ (f : SpatialFlow S n) (y : b.ι → ModePath S)
      (D ε : ℝ) (M : b.ι → ℝ), f.HasEnvelope U q ρ k C D ε →
      (∀ j, PathControl N q d b j (M j) (F j) f (y j)) →
      ∃ w, LeadingModes N q d b s ρ α L ε y w := by
  obtain ⟨a,gap,ag,spec⟩ := slow_gap band
  choose P pp law using fun j : s =>
    mode_expansion b j (fp j) k cp band.2.1 gap ag (spec j j.property)
  let L := ∑ j : s, P j
  have lp : 0 < L := Finset.sum_pos (fun j _ => pp j) ⟨⟨b.zero,band.1⟩,Finset.mem_univ _⟩
  refine ⟨a,L,gap,ag,lp,?_⟩
  intro f y D ε M env ctl
  have e (j : s) := law j f (y j) D ε (M j) env (ctl j)
  dsimp only at e
  choose w hw using e
  refine ⟨w,?_⟩
  intro j
  have pl : P j ≤ L := Finset.single_le_sum (fun u _ => (pp u).le) (Finset.mem_univ _)
  obtain ⟨mem,conj,init,err⟩ := hw j
  refine ⟨mem,conj,init.trans (mul_le_mul_of_nonneg_right pl (sq_nonneg _)),?_⟩
  intro t tp
  exact (err t tp).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right pl (exp_pos _).le) (by positivity))

end SpatialRDAttractor.Entry

