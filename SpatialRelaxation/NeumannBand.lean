module

public import SpatialRelaxation.NeumannMinimum
public import SpatialRelaxation.NeumannBound
public import SpatialRelaxation.NeumannFirst

@[expose] public section
open MeasureTheory Set Filter
namespace SpatialRDAttractor.Network
open Entry

variable {S I : Type*} [Fintype S] [Fintype I] (N : Network S I)
    {n : ℕ} {U : Set (Fin n → ℝ)}

/-- A finite band containing the slow spectrum, obtained from the domain
and network. Every retained eigenfunction has a common essential bound.
The high-mode coefficient is strictly above the minimum decay rate. -/
theorem neumann_band [Nonempty S] {q d : S → ℝ} {δ : ℝ} (hq : N.Balanced q)
    (hδ : 0 < δ) (hd : ∀ i, δ ≤ d i) (hn : 0 < n) (op : IsOpen U)
    (bd : Bornology.IsBounded U) (conn : IsConnected U) (lip : LipschitzBoundary U) :
    ∃ (b : NeumannBasis U) (s : Finset b.ι) (j : b.ι) (c : ℂ) (L : ℝ),
      b.zero ∈ s ∧ j ∈ s ∧ c ∈ N.modeSpectrum q d (b.μ j) ∧ 0 < -c.re ∧
      (∀ i, ∀ z ∈ N.modeSpectrum q d (b.μ i), -c.re ≤ -z.re) ∧
      (∀ i, i ∈ s ↔ b.μ i * δ ≤ -c.re + 1) ∧
      0 < L ∧ (∀ᵐ x ∂domainMeasure U, ∀ i ∈ s, |b.e i x| ≤ L) ∧
      ∀ f a, SobolevGradient (domainMeasure U) f a →
        (∑ i ∈ s, b.μ i * (∫ x, b.e i x * f x ∂domainMeasure U)^2) +
          ((-c.re+1)/δ)*((∫ x, f x^2 ∂domainMeasure U) -
            ∑ i ∈ s, (∫ x, b.e i x * f x ∂domainMeasure U)^2) ≤
          ∫ x, ∑ k, (a x k)^2 ∂domainMeasure U := by
  classical
  obtain ⟨b⟩ := neumann_basis op bd conn lip
  obtain ⟨i,p,_⟩ := b.first_positive hn op bd conn.nonempty
  obtain ⟨s,j,c,z,hj,hc,cp,low,mem⟩ := N.band_minimum hq hδ hd b ⟨i,p⟩
  choose K kp bound using b.bounded op bd conn.nonempty lip
  refine ⟨b,s,j,c,∑ r ∈ s, K r,z,hj,hc,cp,low,mem,
    Finset.sum_pos (fun r _ => kp r) ⟨_,z⟩,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr (fun r : s => bound r.val)] with x hx
    intro r hr
    exact (hx ⟨r,hr⟩).trans (Finset.single_le_sum (fun k _ => (kp k).le) hr)
  intro f a h
  refine b.projection _ s (fun r hr => ?_) h
  exact (div_le_iff₀ hδ).mpr (not_le.mp (mt (mem r).mpr hr)).le

end SpatialRDAttractor.Network

