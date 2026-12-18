module

public import SpatialRelaxation.EulerMeasurable
public import SpatialRelaxation.EulerFrequent
public import SpatialRelaxation.EulerSeparate

@[expose] public section
open MeasureTheory Set Real Filter Topology
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {h : ℕ → ℝ} {H lo : ℝ} {q d : S → ℝ}

/-- Strong pointwise compactness on every finite cylinder, with a single
measurable limit. No uniform essential bound on the profiles is required. -/
theorem euler_compact (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (lp : 0 < lo) (hd : ∀ i, lo ≤ d i)
    (hn : 0 ≤ H) (p : ∀ m, EulerPath U N q d (h m) H) (tu : ∀ m, h m ≤ 1) :
    ∃ (σ : ℕ → ℕ) (v : ℝ × (Fin n → ℝ) → S → ℝ), StrictMono σ ∧ Measurable v ∧
      (∀ x i, 0 ≤ v x i) ∧ ∀ k : ℕ, ∀ᵐ x ∂cylMeasure U k,
        Tendsto (fun j => (p (σ j)).profile x) atTop (𝓝 (v x)) := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨φ,sm,kg,sep⟩ := euler_separate S
  obtain ⟨σ,inc,conv⟩ := euler_tests_ae op bd conn lip hq lp hd φ sm kg hn p tu
  let u := fun j => (p (σ j)).profile
  have mu (j) : Measurable (u j) := (p (σ j)).slice_measurable
  obtain ⟨v,mv,nv,lim⟩ := euler_measurable_limit u mu
  refine ⟨σ,v,inc,mv,nv,?_⟩
  intro k
  have nn (j) := (p (σ j)).cyl_nn k
  have en (j) := (p (σ j)).cyl_energy hq (fun i => lp.trans_le (hd i)) k
  have freq := euler_frequent hq.1 mu nn (fun j => (en j).1) (fun j => (en j).2)
  filter_upwards [conv k,freq,ae_all_iff.mpr nn] with x cx fx nx
  exact lim x nx (sep (fun j => u j x) fx cx)

end SpatialRDAttractor.Entry
