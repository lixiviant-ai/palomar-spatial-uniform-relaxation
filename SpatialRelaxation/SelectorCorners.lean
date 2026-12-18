module

public import SpatialRelaxation.SelectorGeometry

/- Uniform version of EntryUniformReady, Spatial.Part17 (Apache-2.0).
   All corners use the same cutoff scale and the same scaling of the
   profile, which is essential before sampling multiple tensor fields. -/

@[expose] public section

open Real Filter Topology Set
open scoped ContDiff
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    (D : Selection N A F e ι) {U : Set (S → ℝ)}

omit [DecidableEq S] in
private theorem speedBox (K : Set (Fin n → S → ℝ)) (c : IsCompact K) (lo hi : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ d : S → ℝ, (∀ i, d i = lo ∨ d i = hi) →
      Radius K d R ∧ ‖d‖ ≤ R ∧ ‖d⁻¹‖ ≤ R := by
  refine SpatialRDAttractor.Entry.common_corner_bound lo hi
    (fun d R => Radius K d R ∧ ‖d‖ ≤ R ∧ ‖d⁻¹‖ ≤ R) ?_ ?_
  · intro d
    obtain ⟨b,rad⟩ := speedRadius K d c
    let R := max b (max ‖d‖ ‖d⁻¹‖)
    have u : ‖d‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    refine ⟨R,(norm_nonneg _).trans u,?_,u,(le_max_right _ _).trans (le_max_right _ _)⟩
    intro k z x v w V t sp hx ht
    obtain ⟨l,r⟩ := rad k z x v w V t sp hx ht
    exact ⟨l.trans (le_max_left _ _),r.trans (le_max_left _ _)⟩
  · intro d a b ab good
    refine ⟨?_,good.2.1.trans ab,good.2.2.trans ab⟩
    intro k z x v w V t sp hx ht
    obtain ⟨l,r⟩ := good.1 k z x v w V t sp hx ht
    exact ⟨l.trans ab,r.trans ab⟩

variable [Fintype β] [∀ a, Fintype (ι a)]

theorem uniformCorners (reg : D.Regular U) (c : IsCompact U) {lo hi : ℝ}
    (lp : 0 < lo) (hp : 0 < hi) :
    ∃ V ≥ (1:ℝ), ∀ e₀ : Fin n → ℝ, (∀ j, 0 < e₀ j) → ∀ η > (0:ℝ),
    ∃ ε > (0:ℝ), ∀ χ : (S → ℝ) → ℝ,
      let P : Selection N A F e ι := { D with cut := χ }
      P.Regular U → HasCompactSupport χ →
      (∀ y ∈ tsupport χ, 0 ≤ y → y ∈ interior U) →
      (∃ ψ : (S → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ x, χ x = (ψ x)^2) →
      (∀ l, ∀ x : Fin n → S → ℝ, 0 ≤ x → (∀ j, x j ∈ tsupport χ) → (P.raw l x).total < ε) →
      ∃ α ≥ (1:ℝ), ∀ t > (0:ℝ), n*t ≤ ε → ∀ l,
        ∀ d : S → ℝ, (∀ i, d i = lo ∨ d i = hi) →
        ChartReady D.T d id V 1 e₀ η (fun x => translate t α (P.raw l x)) := by
  obtain ⟨R,_,rad⟩ := speedBox _ (compactRegion n c) lo hi
  obtain ⟨B,_,jets⟩ := uniformJets D reg c R
  let V := max (max 1 B) R
  have vp : 1 ≤ V := (le_max_left _ B).trans (le_max_left _ _)
  have vb : B ≤ V := (le_max_right 1 _).trans (le_max_left _ _)
  refine ⟨V,vp,?_⟩
  intro e₀ ep η hη
  obtain ⟨k,kp,q⟩ := commonSmall e₀ ep
  let ε := min k η
  have pos : 0 < ε := lt_min kp hη
  refine ⟨ε/2,half_pos pos,?_⟩
  intro χ P r compact su sq small
  obtain ⟨α,ap,cut⟩ := scaleRaw P r c sq R
  refine ⟨α,ap,?_⟩
  intro t tp b l d corner
  obtain ⟨radius,ub,ib⟩ := rad d corner
  have rates (i) : 0 < d i ∧ 1 ≤ V*d i ∧ d i ≤ V := by
    have dp : 0 < d i := (corner i).elim (fun a => a.symm ▸ lp) (fun a => a.symm ▸ hp)
    have upper (x : S → ℝ) : x i ≤ ‖x‖ :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using! norm_le_pi_norm x i)
    refine ⟨dp,?_,(upper d).trans (ub.trans (le_max_right _ _))⟩
    rw [← div_le_iff₀ dp,one_div]
    exact (upper d⁻¹).trans (ib.trans (le_max_right _ _))
  exact chartAtShift P l r compact su vp tp ap rates radius (jets V vb χ r l) (cut l)
    e₀ η ε (min_le_right _ _) (fun i => (min_le_left _ _).trans (q i).le)
    (fun x m p => (add_lt_add_of_lt_of_le (small l x p m) b).trans_eq (add_halves _))

end SpatialBarrier.Entry
