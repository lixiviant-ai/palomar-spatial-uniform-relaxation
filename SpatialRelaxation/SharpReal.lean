module

public import SpatialRelaxation.JordanLift

@[expose] public section
namespace SpatialRDAttractor.Entry
variable {S E : Type*} [Fintype S] [Fintype E]

/-- At least one real component of a longest chain excites its highest
power after primary projection, including in the compatible mean space. -/
theorem sharp_real (N : Network S E) (q d : S → ℝ) (μ : ℝ) {c : ℂ} {k : ℕ}
    (hc : (N.modeEnd q d μ).HasEigenvalue c) (sz : jordanSize (N.modeEnd q d μ) c = k+1) :
    ∃ x : S → ℝ, (μ = 0 → N.meanMode q x) ∧
      ((N.modeEnd q d μ - c • 1)^k) (jordanProj (N.modeEnd q d μ) c (modeLift N q μ x)) ≠ 0 := by
  obtain ⟨z,hz,top⟩ := jordanSize_witness hc
  rw [sz,Nat.add_sub_cancel] at top
  let u := fun i => (z.val i).re
  let v := fun i => (z.val i).im
  have hu : μ = 0 → N.meanMode q u := fun h =>
    ((N.mem_modeSpace q μ z.val).mp z.property h).1
  have hv : μ = 0 → N.meanMode q v := fun h =>
    ((N.mem_modeSpace q μ z.val).mp z.property h).2
  have decomp : modeLift N q μ u + Complex.I • modeLift N q μ v = z := by
    apply Subtype.ext
    funext i
    change (modeLift N q μ u).val i + Complex.I * (modeLift N q μ v).val i = z.val i
    rw [modeLift_apply N q μ hu,modeLift_apply N q μ hv,mul_comm]
    exact Complex.re_add_im _
  by_contra! vanish
  apply top
  rw [← jordanProj_same _ hz,← decomp,map_add,map_smul,map_add,map_smul,
    vanish u hu,vanish v hv,smul_zero,add_zero]

end SpatialRDAttractor.Entry

