module

public import SpatialRelaxation.NeumannSlice

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi : ℝ}

noncomputable def spatialDiagonal (n : ℕ) (d : S → ℝ) (i : S) (k l : Fin n) :=
  if k = l then d i else 0

omit [Fintype S] in
theorem elliptic_diagonal (n : ℕ) {d : S → ℝ} (hl : 0 < lo) (lh : lo ≤ hi)
    (hd : ∀ i, d i ∈ Icc lo hi) : Elliptic lo hi (spatialDiagonal n d) := by
  refine ⟨hl,lh,fun i k l => by simp [spatialDiagonal,eq_comm],?_,?_⟩
  · intro i v
    simp only [spatialDiagonal,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      (mul_le_mul_of_nonneg_right (hd i).1 (sq_nonneg (v k))).trans_eq (by ring)
  intro i v
  simp only [spatialDiagonal,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ =>
    le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (hd i).2 (sq_nonneg (v k)))

set_option maxHeartbeats 800000 in
/-- For each species and mode the cutoff test has a primitive with
the prescribed trace. The diffusion error constant is chosen before the
trajectory and diffusivities, and is uniform over the ellipticity interval. -/
theorem cut_evolution (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q) (hl : 0 < lo) (lh : lo ≤ hi)
    (b : NeumannBasis U) :
    ∃ χ : (S → ℝ) → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (χ =ᶠ[𝓝 q] 1) ∧ (∀ z, χ z ∈ Icc (0:ℝ) 1) ∧
      ∀ (i : S) (j : b.ι), ∃ C : ℝ, 0 < C ∧
      ∀ (d : S → ℝ), (∀ k, d k ∈ Icc lo hi) →
      ∀ (B : ℝ), 0 ≤ B → ∀ f : SpatialFlow S n, f.Admitted U N q lo hi B →
      f.b = 0 → f.A = (fun _ _ => spatialDiagonal n d) →
      let φ := cutCoordinate q χ i
      let y₀ := ∫ x, b.e j x * φ (f.initial x) ∂domainMeasure U
      ∃ V : ℝ → ℝ, (∀ T > (0:ℝ), IntervalIntegrable V volume 0 T) ∧
        (∀ T > (0:ℝ), AbsolutelyContinuousOnInterval (primitive y₀ V) 0 T) ∧
        ∀ᵐ t : ℝ, 0 < t →
          (∫ x, b.e j x * φ (f.u t x) ∂domainMeasure U) = primitive y₀ V t ∧
          |V t - ((∫ x, b.e j x * rate N φ (f.u t x) (f.p t x) (spatialDiagonal n d)
            ∂domainMeasure U) - b.μ j*d i*primitive y₀ V t)| ≤
            C*(f.energy U q t + ∫ x, ‖f.p t x‖^2 ∂domainMeasure U) := by
  let _ := domainProbability op bd ne
  obtain ⟨χ,ζ,sc,kc,sz,kz,hc,hz,bounds,tests,shell⟩ := neumann_cut q
  obtain ⟨M,mp,cost⟩ := neumann_cut_cost hq.1 hc hz bounds
  refine ⟨χ,sc,kc,hc,fun z => (bounds z).1,?_⟩
  intro i j
  obtain ⟨sm,kg⟩ := tests i
  obtain ⟨_,_,he⟩ := b.bounded op bd ne lip j
  have bz (z) : |ζ z| ≤ 1 := by rw [abs_of_nonneg (bounds z).2.1]; exact (bounds z).2.2
  obtain ⟨C,cp,work⟩ := modal_diffusion_cost b j he sm kg sz kz bz mp
    (fun z nz => (cost z nz).1) lo hi
  refine ⟨C,cp,?_⟩
  intro d hd B hb f h zero diag φ y₀
  have data := h.data
  rw [zero,diag] at data
  obtain ⟨iv,ac,law⟩ := b.mode_law j data op bd ne lip h.mi sm kg
  refine ⟨_,iv,ac,?_⟩
  have slices := h.modal_slices op bd ne hq (hl.trans_le lh) hb zero sm kg
  rw [diag] at slices
  filter_upwards [law,slices] with t lt st tp
  refine ⟨lt tp,?_⟩
  obtain ⟨nn,grad,ie,ip,ir,mf⟩ := st tp
  rw [← lt tp]
  exact work _ _ (elliptic_diagonal n hl lh hd)
    (by rw [abs_of_pos (hl.trans_le (hd i).1)];exact (hd i).2)
    (fun z h => shell z h i n d) (f.u t) (f.p t) _ nn grad ie ip ir mf

end SpatialRDAttractor.Entry

