module

public import SpatialRelaxation.NeumannBasis
public import SpatialRelaxation.JordanRestriction
public import SpatialRelaxation.JordanProjection
public import SpatialRelaxation.JordanIndex

@[expose] public section

namespace SpatialRDAttractor.Entry

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]

/-- The largest slow Jordan size is attained and is one more than the
degree of the associated polynomial factor. -/
theorem jordan_band (b : NeumannBasis U) (s : Finset b.ι) (N : Network S E)
    (q d : S → ℝ) (ρ : ℝ)
    (ex : ∃ j ∈ s, ∃ c ∈ N.modeSpectrum q d (b.μ j), c.re = -ρ) :
    ∃ k : ℕ, (∀ i ∈ s, ∀ z ∈ jordanSpectrum (N.modeEnd q d (b.μ i)), z.re = -ρ →
      jordanSize (N.modeEnd q d (b.μ i)) z ≤ k+1) ∧
      ∃ i ∈ s, ∃ z ∈ jordanSpectrum (N.modeEnd q d (b.μ i)), z.re = -ρ ∧
        jordanSize (N.modeEnd q d (b.μ i)) z = k+1 := by
  classical
  let A := fun i => N.modeEnd q d (b.μ i)
  let sizes := s.biUnion fun i =>
    ((jordanSpectrum (A i)).filter (fun z => z.re = -ρ)).image (jordanSize (A i))
  have mem (i) (hi : i ∈ s) (z) (hz : z ∈ jordanSpectrum (A i)) (hr : z.re = -ρ) :
      jordanSize (A i) z ∈ sizes :=
    Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,hr⟩,rfl⟩⟩
  obtain ⟨j,hj,c,hc,eq⟩ := ex
  have eig : (A j).HasEigenvalue c := (N.modeEnd_hasEigenvalue q d _ _).mpr hc
  have hit := mem j hj c ((jordan_mem _).mpr eig) eq
  have ne : sizes.Nonempty := ⟨_,hit⟩
  have pos : 0 < sizes.max' ne :=
    (jordanSize_pos eig).trans_le (Finset.le_max' sizes _ hit)
  have plus : sizes.max' ne - 1 + 1 = sizes.max' ne := Nat.sub_add_cancel pos
  refine ⟨sizes.max' ne - 1,?_⟩
  rw [plus]
  refine ⟨fun i hi z hz hr => Finset.le_max' sizes _ (mem i hi z hz hr),?_⟩
  obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp (sizes.max'_mem ne)
  obtain ⟨z,hz,sz⟩ := Finset.mem_image.mp h
  exact ⟨i,hi,z,(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2,sz⟩

end SpatialRDAttractor.Entry

