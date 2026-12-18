module

public import SpatialRelaxation.NeumannFormEnergy

@[expose] public section

open MeasureTheory Set Filter Topology

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)}

private theorem component_sq {v w : DomainL2 U} {f g : (Fin n → ℝ) → ℝ}
    (hf : v =ᵐ[domainMeasure U] f) (hg : w =ᵐ[domainMeasure U] g) :
    ‖v - w‖^2 = ∫ x, (f x - g x)^2 ∂domainMeasure U := by
  rw [domainL2_norm_sq]
  apply integral_congr_ae
  filter_upwards [(Lp.coeFn_sub v w).trans (hf.sub hg)] with x hx
  exact congrArg (fun t : ℝ => t^2) hx

/-- Strong L² convergence of the values and of each gradient component
preserves the closed Neumann graph. -/
theorem euler_sobolev_closed {f : ℕ → (Fin n → ℝ) → ℝ}
    {a : ℕ → (Fin n → ℝ) → Fin n → ℝ} {g : (Fin n → ℝ) → ℝ}
    {b : (Fin n → ℝ) → Fin n → ℝ}
    (h : ∀ j, SobolevGradient (domainMeasure U) (f j) (a j))
    (mg : MemLp g 2 (domainMeasure U))
    (mb : ∀ i, MemLp (fun x => b x i) 2 (domainMeasure U))
    (lf : Tendsto (fun j => ∫ x, (f j x-g x)^2 ∂domainMeasure U) atTop (𝓝 0))
    (la : ∀ i, Tendsto (fun j => ∫ x, (a j x i-b x i)^2 ∂domainMeasure U) atTop (𝓝 0)) :
    SobolevGradient (domainMeasure U) g b := by
  let v : JetL2 U := WithLp.toLp 2 (mg.toLp,WithLp.toLp 2 (fun i => (mb i).toLp))
  apply (mem_neumannForm_iff (v := v) (a := b) mg.coeFn_toLp (fun i => (mb i).coeFn_toLp)).mp
  choose w hw ha using fun j => (h j).exists_form
  have eq (j) : dist (w j).val v ^ 2 = (∫ x, (f j x-g x)^2 ∂domainMeasure U) +
      ∑ i, ∫ x, (a j x i-b x i)^2 ∂domainMeasure U := by
    rw [dist_eq_norm,WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · exact component_sq (v := (w j).val.fst) (w := v.fst) (hw j) mg.coeFn_toLp
    · exact component_sq (v := (w j).val.snd i) (w := v.snd i) (ha j i) (mb i).coeFn_toLp
  have lim := (lf.add (tendsto_finsetSum Finset.univ (fun i _ => la i))).sqrt
  simp only [← eq,Real.sqrt_sq dist_nonneg,Finset.sum_const_zero,zero_add,Real.sqrt_zero] at lim
  change v ∈ closure (smoothJets U : Set (JetL2 U))
  exact isClosed_closure.mem_of_tendsto
    (tendsto_iff_dist_tendsto_zero.mpr lim) (Eventually.of_forall fun j => (w j).property)

end SpatialRDAttractor.Entry
