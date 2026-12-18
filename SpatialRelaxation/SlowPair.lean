module

public import SpatialRelaxation.JordanBlocks
public import SpatialRelaxation.NeumannIntegrated

@[expose] public section

open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E]

noncomputable def bandForce (N : Network S E) (q d : S → ℝ) (b : NeumannBasis U)
    (s : Finset b.ι) (y : b.ι → ModePath S) (t : ℝ) :=
  ∑ j ∈ s, ∑ i, (y j).value t i * (y j).forcing N q d (b.μ j) i t

omit [Fintype S] in
private theorem half_square (y : ModePath S) (i : S)
    {a t : ℝ} (ap : 0 ≤ a) (at' : a ≤ t) (tp : 0 < t) :
    (y.value t i)^2/2 - (y.value a i)^2/2 =
      ∫ v in Ioc a t, y.value v i * y.speed i v := by
  have sub : uIcc a t ⊆ uIcc 0 t := by
    rw [uIcc_of_le at',uIcc_of_le tp.le]
    exact Icc_subset_Icc ap le_rfl
  let z := fun v => y.value v i
  have ac : AbsolutelyContinuousOnInterval z a t := (y.ac i t tp).mono sub
  have id : (z t)^2 - (z a)^2 = 2 * ∫ v in Ioc a t, z v * y.speed i v := by
    rw [sq,sq,← Pi.mul_apply,← Pi.mul_apply,← (ac.mul ac).integral_deriv_eq_sub,
      intervalIntegral.integral_of_le at',← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (y.loc i t tp).ae_hasDerivAt_integral] with v hv der
    have hv' : v ∈ uIcc 0 t := sub (by rw [uIcc_of_le at']; exact Ioc_subset_Icc_self hv)
    have dv : HasDerivAt z (y.speed i v) v := (der hv' 0 (by simp)).const_add (y.start i)
    rw [(dv.mul dv).deriv]
    ring
  rw [← sub_div]
  exact (div_eq_iff (by norm_num : (2:ℝ) ≠ 0)).mpr (id.trans (mul_comm _ _))

/-- Exact balance for the half squared norm of a finite spectral band. -/
theorem band_balance (N : Network S E) (q d : S → ℝ) (b : NeumannBasis U)
    (s : Finset b.ι) (y : b.ι → ModePath S)
    {a t : ℝ} (ap : 0 ≤ a) (at' : a ≤ t) (tp : 0 < t) :
    IntegrableOn (bandForce N q d b s y) (Ioc a t) ∧
    bandSq s y t/2 - bandSq s y a/2 =
      ∫ v in Ioc a t, modalPair N q d b s 0 y v + bandForce N q d b s y v := by
  have prod (j : b.ι) (i : S) {w : ℝ → ℝ} (iw : IntervalIntegrable w volume 0 t) :
      IntegrableOn (fun v => (y j).value v i * w v) (Ioc a t) :=
    (iw.continuousOn_mul ((y j).ac i t tp).continuousOn).1.mono_set (Ioc_subset_Ioc ap le_rfl)
  constructor
  · exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ =>
      prod j i ((y j).forcing_local N q d (b.μ j) i tp)
  have eq (v) : modalPair N q d b s 0 y v + bandForce N q d b s y v =
      ∑ j ∈ s, ∑ i, (y j).value v i * (y j).speed i v := by
    simp only [modalPair,zero_mul,zero_add,bandForce,ModePath.forcing,mul_sub,
      Finset.sum_sub_distrib,add_sub_cancel]
  simp_rw [eq]
  have int (j i) := prod j i ((y j).loc i t tp)
  have sum (j) := integrable_finsetSum Finset.univ fun i _ => int j i
  rw [integral_finsetSum _ (fun j _ => sum j),bandSq,bandSq,Finset.sum_div,
    Finset.sum_div,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun i _ => int j i),Finset.sum_div,
    Finset.sum_div,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => half_square (y j) i ap at' tp

end SpatialRDAttractor.Entry
