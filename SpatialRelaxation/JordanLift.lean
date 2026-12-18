module

public import SpatialRelaxation.JordanModes
public import SpatialRelaxation.JordanVariation
public import SpatialRelaxation.NeumannForcing

@[expose] public section
namespace SpatialRDAttractor.Entry
noncomputable section

variable {S E : Type*} [Fintype S] (N : Network S E) (q : S → ℝ) (μ : ℝ)

def compatiblePart : Module.End ℝ (S → ℝ) :=
  if μ = 0 then N.meanProjection q else 1

def modeLift : (S → ℝ) →ₗ[ℝ] N.modeSpace q μ where
  toFun x := ⟨fun i => ((compatiblePart N q μ x i : ℝ) : ℂ), by
    rw [N.mem_modeSpace]
    intro h
    simp only [Complex.ofReal_re,Complex.ofReal_im,compatiblePart,ite_eq_left h]
    exact ⟨N.meanProjection_mem q x,fun w _ => by simp⟩⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    simp [map_add]
  map_smul' t x := by
    apply Subtype.ext
    funext i
    simp [Complex.real_smul]

theorem modeLift_apply {x : S → ℝ} (hx : μ = 0 → N.meanMode q x) (i : S) :
    (modeLift N q μ x).val i = (x i : ℂ) := by
  change ((compatiblePart N q μ x i : ℝ) : ℂ) = _
  by_cases h : μ = 0
  · simp [compatiblePart,h,N.meanProjection_eq (hx h)]
  simp [compatiblePart,h]

theorem modeLift_norm {x : S → ℝ} (hx : μ = 0 → N.meanMode q x) :
    ‖modeLift N q μ x‖ = ‖x‖ := by
  change ‖(modeLift N q μ x).val‖ = _
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    rw [modeLift_apply N q μ hx,Complex.norm_real]
    exact norm_le_pi_norm x i
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
  have h := norm_le_pi_norm (modeLift N q μ x).val i
  rwa [modeLift_apply N q μ hx,Complex.norm_real] at h

theorem modeLift_block [Fintype E] (d : S → ℝ) {x : S → ℝ} (hx : μ = 0 → N.meanMode q x) :
    modeLift N q μ (blockAction N q d μ x) = N.modeEnd q d μ (modeLift N q μ x) := by
  have m : μ = 0 → N.meanMode q (blockAction N q d μ x) := by
    intro h
    rw [show blockAction N q d μ x = N.reactionOp q x by ext; simp [blockAction,h]]
    exact N.reactionOp_image q x
  apply Subtype.ext
  funext i
  rw [modeLift_apply N q μ m,N.modeEnd_apply]
  apply Complex.ext
  · simp only [Complex.ofReal_re,N.complexBlock_real,modeLift_apply N q μ hx]
    rfl
  simp [N.complexBlock_imaginary,modeLift_apply N q μ hx,Network.reactionOp,Network.complexPair]

end
end SpatialRDAttractor.Entry

