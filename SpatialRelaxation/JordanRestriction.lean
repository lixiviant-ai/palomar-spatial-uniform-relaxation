module

public import SpatialRelaxation.SpectralMinimum
public import SpatialRelaxation.NeumannRayleigh

/-! The admissible complex modal operator. Only the spatially constant
mode is constrained by conservation laws. -/

@[expose] public section

namespace SpatialRDAttractor.Network

noncomputable section

variable {S E : Type*} [Fintype S] (N : Network S E)

private theorem compatible_add {q x y : S → ℝ} (a : N.meanMode q x) (b : N.meanMode q y) :
    N.meanMode q (fun j => x j + y j) := by
  intro w hw
  simp only [mul_add,Finset.sum_add_distrib,a _ hw,b _ hw,add_zero]

private theorem compatible_scale {q x : S → ℝ} (a : N.meanMode q x) (t : ℝ) :
    N.meanMode q (fun j => t * x j) := N.meanMode_smul a t

def modeSpace (q : S → ℝ) (μ : ℝ) : Submodule ℂ (S → ℂ) where
  carrier := {z | μ = 0 → N.meanMode q (fun j => (z j).re) ∧ N.meanMode q (fun j => (z j).im)}
  zero_mem' := by
    intro _
    constructor <;> intro w _ <;> simp
  add_mem' := by
    intro z w hz hw h
    obtain ⟨a,b⟩ := hz h
    obtain ⟨c,d⟩ := hw h
    exact ⟨N.compatible_add a c,N.compatible_add b d⟩
  smul_mem' := by
    intro t z hz h
    obtain ⟨a,b⟩ := hz h
    simp only [Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.mul_im,sub_eq_add_neg,← neg_mul]
    exact ⟨N.compatible_add (N.compatible_scale a t.re) (N.compatible_scale b (-t.im)),
      N.compatible_add (N.compatible_scale b t.re) (N.compatible_scale a t.im)⟩

theorem mem_modeSpace (q : S → ℝ) (μ : ℝ) (z : S → ℂ) :
    z ∈ N.modeSpace q μ ↔
      (μ = 0 → N.meanMode q (fun j => (z j).re) ∧ N.meanMode q (fun j => (z j).im)) := Iff.rfl

variable [Fintype E]

theorem complexBlock_mem_modeSpace (q d : S → ℝ) (μ : ℝ) (z : S → ℂ) :
    N.complexBlock q d μ z ∈ N.modeSpace q μ := by
  rw [N.mem_modeSpace]
  intro h
  simp only [N.complexBlock_real,N.complexBlock_imaginary,h,zero_mul,sub_zero]
  exact ⟨N.reactionOp_image q _,N.reactionOp_image q _⟩

def modeEnd (q d : S → ℝ) (μ : ℝ) : Module.End ℂ (N.modeSpace q μ) :=
  (N.complexBlock q d μ).restrict (p := N.modeSpace q μ)
    (fun z _ => N.complexBlock_mem_modeSpace q d μ z)

theorem modeEnd_apply (q d : S → ℝ) (μ : ℝ) (z : N.modeSpace q μ) :
    (N.modeEnd q d μ z).val = N.complexBlock q d μ z.val := rfl

theorem modeEnd_hasEigenvalue (q d : S → ℝ) (μ : ℝ) (c : ℂ) :
    (N.modeEnd q d μ).HasEigenvalue c ↔ c ∈ N.modeSpectrum q d μ := by
  constructor
  · intro h
    obtain ⟨z,hz⟩ := h.exists_hasEigenvector
    refine ⟨z.val,⟨Module.End.mem_eigenspace_iff.mpr ?_,fun eq => hz.2 (Subtype.ext eq)⟩,z.property⟩
    exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hz.1)
  · rintro ⟨z,hz,mem⟩
    let w : N.modeSpace q μ := ⟨z,mem⟩
    have eig : w ∈ (N.modeEnd q d μ).eigenspace c :=
      Module.End.mem_eigenspace_iff.mpr (Subtype.ext (Module.End.mem_eigenspace_iff.mp hz.1))
    intro he
    have zero := (Submodule.mem_bot ℂ).mp (he ▸ eig : w ∈ (⊥ : Submodule ℂ (N.modeSpace q μ)))
    exact hz.2 (congrArg Subtype.val zero)

end

end SpatialRDAttractor.Network

