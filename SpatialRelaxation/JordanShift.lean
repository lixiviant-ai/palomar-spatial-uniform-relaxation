module

public import SpatialRelaxation.JordanIndex

@[expose] public section

namespace SpatialRDAttractor.Entry

/-- Coefficient shift on a finite Jordan chain. The last term is
removed by the annihilating power at the given vector. -/
theorem jordan_shift {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A : Module.End ℂ V) (c : ℂ) (x : V) (p : ℕ) (hp : 0 < p)
    (kill : ((A-c • 1)^p) x = 0) (f : ℕ → ℂ) :
    (∑ m ∈ Finset.range p, (c*f m + (if m = 0 then 0 else f (m-1))) • (((A-c • 1)^m) x)) =
      ∑ m ∈ Finset.range p, f m • (((A-c • 1)^m) (A x)) := by
  let B := A-c • 1
  have e (m : ℕ) : f m • ((B^m) (A x)) =
      (c*f m) • ((B^m) x) + f m • ((B^(m+1)) x) := by
    have h : A x = c • x + B x := by
      unfold B
      simp
    rw [h,map_add,map_smul,smul_add,mul_comm c,mul_smul,pow_succ,Module.End.mul_apply]
  have step : (∑ m ∈ Finset.range p, (if m = 0 then 0 else f (m-1)) • ((B^m) x)) =
      ∑ m ∈ Finset.range p, f m • ((B^(m+1)) x) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have k : (B^(j+1)) x = 0 := kill
    rw [Finset.sum_range_succ',Finset.sum_range_succ (fun m => f m • ((B^(m+1)) x))]
    simp [k]
  change (∑ m ∈ Finset.range p, (c*f m + (if m = 0 then 0 else f (m-1))) • ((B^m) x)) =
      ∑ m ∈ Finset.range p, f m • ((B^m) (A x))
  simp only [add_smul,e,Finset.sum_add_distrib,step]

end SpatialRDAttractor.Entry
