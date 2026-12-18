module

public import SpatialRelaxation.ClassicalGreenAttraction
public import SpatialRelaxation.FamilySup

@[expose] public section
open MeasureTheory Set Filter Topology Real
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {r d : S → ℝ} {lo hi : ℝ} {u V : ℝ → (Fin n → ℝ) → S → ℝ}

/-- Classical solutions converge in ordinary time. If the trajectory has
a common range bound, the sharp spectral envelope also holds pointwise on
the whole domain from time one onward. -/
theorem classical_green_sup [Nonempty S] (hn : 0 < n)
    (h : ClassicalGreen U N d u V)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hr : N.Balanced r)
    (hl : 0 < lo) (lh : lo ≤ hi) (hd : ∀ i, d i ∈ Icc lo hi)
    (init : ∀ x ∈ closure U, ∀ i, 0 < u 0 x i) :
    let m := fun i => ∫ x, u 0 x i ∂domainMeasure U
    ∃ q, N.Balanced q ∧ N.SameClass q m ∧ N.field q = 0 ∧
      (∀ y, (∀ i, 0 < y i) → N.SameClass y m → N.field y = 0 → y = q) ∧
      Tendsto (fun t => ∫ x, entropy q (u t x) ∂domainMeasure U) atTop (𝓝 0) ∧
      Tendsto (fun t => ∑ i, ∫ x, |u t x i - q i| ∂domainMeasure U) atTop (𝓝 0) ∧
      ∃ (b : NeumannBasis U) (s : Finset b.ι) (ρ : ℝ) (k : ℕ),
        SharpBand N q d b s ρ k ∧
        ∀ R : ℝ, 0 < R → (∀ t ≥ (0:ℝ), ∀ x ∈ U, ‖u t x‖ ≤ R) →
        ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 1 ≤ t → ∀ x ∈ U, ∀ i,
          |u t x i-q i| ≤ M*((1+t)^k*exp (-ρ*t)) := by
  obtain ⟨q,hq,cls,eq,uniq,⟨B,hb,adm⟩,en,l1⟩ :=
    classical_green_attraction h op bd conn lip hr hl lh hd init
  obtain ⟨γ,gp,margin⟩ := SpatialFlow.seeded_margin (f := greenFlow d u)
    (h.seeded op bd conn.nonempty init)
  obtain ⟨b,s,ρ,k,band,sup⟩ := family_sup hn op bd conn lip hq hl lh hd
  refine ⟨q,hq,cls,eq,uniq,en,l1,b,s,ρ,k,band,?_⟩
  intro R rp ub
  obtain ⟨M,mp,point⟩ := sup B hb γ gp R rp
  refine ⟨M,mp,point (greenFlow d u) adm rfl rfl margin ?_ ?_ ?_⟩
  · exact ae_of_all _ fun t ht => (domainSupport op).mono (ub t ht.le)
  · exact fun i t _ => ((continuous_apply i).comp (h.cx t).continuous).continuousOn
  · exact fun i x _ => ((continuous_apply i).comp
      (h.cu.comp (continuous_id'.prodMk (continuous_const (y := x))))).continuousOn

end SpatialRDAttractor.Entry
