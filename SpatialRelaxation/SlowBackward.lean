module

public import SpatialRelaxation.JordanBound

@[expose] public section

namespace SpatialRDAttractor.Entry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- On a slow block the reversed flow grows strictly slower than the
chosen exponential bound, including the entire nilpotent factor. -/
theorem jordanPart_backward (A : Module.End ℂ V) (α : ℝ) (c : ℂ) (hc : -α < c.re) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ≤ 0 → ∀ x : V,
      ‖jordanPart A c t x‖ ≤ C*Real.exp (-α*t)*‖x‖ := by
  have neg : (-c).re < - -α := by rw [Complex.neg_re]; exact neg_lt_neg hc
  have rev : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : V,
      ‖jordanPart A c (-t) x‖ ≤ C*Real.exp (α*t)*‖x‖ := by
    apply jordan_sum_bound (Finset.range (jordanSize A c))
      (fun m t x => jordanCoeff c m (-t) • (((A-c • 1)^m) (jordanProj A c x)))
      (fun t => Real.exp (α*t)) (fun _ _ => (Real.exp_pos _).le)
    intro m _
    refine jordan_term_bound (V := V) (((A-c • 1)^m) * jordanProj A c)
      (fun t => jordanCoeff c m (-t)) (fun t => Real.exp (α*t)) ?_
    obtain ⟨C,cp,h⟩ := jordan_scalar (-c) (-α) m 0 neg.le (fun e => (neg.ne e).elim)
    refine ⟨C,cp,fun t ht => ?_⟩
    simpa only [jordanCoeff,Complex.ofReal_neg,neg_mul,mul_neg,Complex.norm_div,
      Complex.norm_mul,Complex.norm_pow,norm_neg,neg_neg,pow_zero,mul_one] using h t ht
  obtain ⟨C,cp,h⟩ := rev
  refine ⟨C,cp,fun t ht x => ?_⟩
  simpa only [neg_neg,neg_mul,mul_neg] using h (-t) (neg_nonneg.mpr ht) x

end SpatialRDAttractor.Entry
