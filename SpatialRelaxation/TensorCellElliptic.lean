module

public import SpatialRelaxation.TensorBoundCore
public import SpatialRelaxation.EulerCellSum

@[expose] public section
open MeasureTheory Set
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} {lo hi : ℝ}

/-- Closedness permits exchanging the time and space quantifiers even
though the quadratic form inequalities range over all real vectors. -/
private theorem tensor_cell_closed :
    IsClosed {A : S → Fin n → Fin n → ℝ | Elliptic lo hi A} := by
  by_cases h : 0 < lo ∧ lo ≤ hi
  · have eq : {A : S → Fin n → Fin n → ℝ | Elliptic lo hi A} =
        {A | ∀ i k l, A i k l = A i l k} ∩
        {A | ∀ i (v : Fin n → ℝ), lo * (∑ k, v k ^ 2) ≤
          ∑ k, v k * (∑ l, A i k l * v l)} ∩
        {A | ∀ i (v : Fin n → ℝ), (∑ k, v k * (∑ l, A i k l * v l)) ≤
          hi * (∑ k, v k ^ 2)} := by
      ext A
      exact ⟨fun (e : Elliptic lo hi A) => ⟨⟨e.symm,e.lower⟩,e.upper⟩,
        fun e => ⟨h.1,h.2,e.1.1,e.1.2,e.2⟩⟩
    rw [eq]
    simp only [ofPred_forall]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · exact isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun l =>
        isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_iInter fun v =>
        isClosed_le continuous_const (by fun_prop)
    · exact isClosed_iInter fun i => isClosed_iInter fun v =>
        isClosed_le (by fun_prop) continuous_const
  have e : {A : S → Fin n → Fin n → ℝ | Elliptic lo hi A} = ∅ :=
    eq_empty_of_forall_notMem fun _ a => h ⟨a.positive,a.ordered⟩
  rw [e]
  exact isClosed_empty

/-- Averaging over a complete time cell preserves the original two
ellipticity constants, with no loss depending on spatial dimension. -/
theorem tensor_cell_elliptic [Fintype S] [IsProbabilityMeasure (domainMeasure U)]
    {A : ℝ × (Fin n → ℝ) → S → Fin n → Fin n → ℝ} (ma : Measurable A)
    {τ : ℝ} (tp : 0 < τ) (j : ℕ)
    (ell : ∀ᵐ t ∂volume.restrict (gridCell τ j), ∀ᵐ x ∂domainMeasure U,
      Elliptic lo hi (A (t,x))) :
    ∀ᵐ x ∂domainMeasure U, Elliptic lo hi
      (fun i k l => eulerCell (gridCell τ j) (fun z => A z i k l) x) := by
  let μ := volume.restrict (gridCell τ j)
  have pos : 0 < volume.real (gridCell τ j) := by
    unfold gridCell
    rw [Real.volume_real_Ico_of_le (by rw [add_mul,one_mul]; exact le_add_of_nonneg_right tp.le)]
    linarith
  have size : μ.real univ = volume.real (gridCell τ j) := measureReal_restrict_apply_univ _
  let _ : IsFiniteMeasure μ := by unfold μ gridCell; infer_instance
  let _ : NeZero μ := ⟨by
    intro e
    rw [← size,e] at pos
    simp at pos⟩
  have ms : MeasurableSet {z | Elliptic lo hi (A z)} := ma tensor_cell_closed.measurableSet
  filter_upwards [(Measure.ae_ae_comm (μ := μ) (ν := domainMeasure U)
    (p := fun t x => Elliptic lo hi (A (t,x))) ms).mp ell] with x hx
  obtain ⟨_,h⟩ := hx.exists
  have ig (i : S) (k l : Fin n) : Integrable (fun t => A (t,x) i k l) μ := by
    have m : Measurable (fun t => A (t,x) i k l) := by fun_prop
    exact (memLp_one_iff_integrable.mp (MemLp.of_bound m.aestronglyMeasurable hi
      (hx.mono fun _ ht => by rw [Real.norm_eq_abs]; exact ht.coeff_le i k l)))
  have forms (i : S) (v : Fin n → ℝ) :
      (∑ k, v k * (∑ l, eulerCell (gridCell τ j) (fun z => A z i k l) x * v l)) ∈
        Icc (lo * ∑ k, v k ^ 2) (hi * ∑ k, v k ^ 2) := by
    let Q := fun t : ℝ => ∑ k, v k * (∑ l, A (t,x) i k l * v l)
    have row (k : Fin n) : Integrable (fun t => v k * (∑ l, A (t,x) i k l * v l)) μ :=
      (integrable_finsetSum _ fun l _ => (ig i k l).mul_const (v l)).const_mul (v k)
    have iq : Integrable Q μ := integrable_finsetSum _ fun k _ => row k
    have eq : (∑ k, v k * (∑ l, eulerCell (gridCell τ j) (fun z => A z i k l) x * v l)) =
        (volume.real (gridCell τ j))⁻¹ * ∫ t, Q t ∂μ := by
      unfold Q
      rw [integral_finsetSum _ (fun k _ => row k), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_finsetSum _ (fun l _ => (ig i k l).mul_const (v l)),
        mul_left_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [integral_mul_const]
      unfold eulerCell μ
      ring
    rw [eq]
    constructor
    · rw [le_inv_mul_iff₀ pos]
      simpa only [integral_const,smul_eq_mul,size] using
        (integral_mono_ae (integrable_const (lo * ∑ k, v k ^ 2)) iq
          (hx.mono fun _ ht => ht.lower i v))
    · rw [inv_mul_le_iff₀ pos]
      simpa only [integral_const,smul_eq_mul,size] using
        (integral_mono_ae iq (integrable_const (hi * ∑ k, v k ^ 2))
          (hx.mono fun _ ht => ht.upper i v))
  refine ⟨h.positive,h.ordered,?_,fun i v => (forms i v).1,fun i v => (forms i v).2⟩
  intro i k l
  exact congrArg (fun y : ℝ => (volume.real (gridCell τ j))⁻¹ * y)
    (integral_congr_ae (hx.mono fun _ ht => ht.symm i k l))

end SpatialRDAttractor.Entry
