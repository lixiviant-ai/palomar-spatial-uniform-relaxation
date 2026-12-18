module

public import SpatialRelaxation.RellichShiftCore

@[expose] public section

open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry
open StarPatch

variable {n : ℕ} {U s V : Set (Fin n → ℝ)}

theorem rellich_shift_pair (ub : Bornology.IsBounded U) (so : IsOpen s) (su : s ⊆ U)
    (vo : IsOpen V) (vs : V ⊆ s)
    (star : ∀ x ∈ s, ∀ y ∈ V, segment ℝ x y ⊆ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1/2 → ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f →
      (∫ x in s, ∫ y in V, (f x - f ((1-t) • x + t • y))^2) ≤
        C*t^2*(∫ x in U, ∑ k, coordGradient f x k ^ 2) := by
  obtain ⟨D,hd⟩ := Metric.isBounded_iff.mp ub
  have sb := ub.subset su
  have vb := sb.subset vs
  let c := volume.real V * ((n:ℝ)*D^2 * 2^n)
  have cn : 0 ≤ c := by unfold c; positivity
  refine ⟨c+1,by positivity,?_⟩
  intro t ht tu f hf
  have i := prodIntegrable sb vb (stepJumpContinuous t hf.continuous)
  have b := stepJumpPair ht tu ub sb so vb vo (fun x hx y hy => (star x hx y hy).trans su)
    (fun y hy x hx => hd (su (vs hy)) (su hx)) hf
  rw [← integral_integral_swap i] at b
  have g : 0 ≤ ∫ x in U, energy f x := integral_nonneg (energy_nonneg f)
  refine b.trans ?_
  change _ ≤ (c+1)*t^2*(∫ x in U, energy f x)
  rw [add_mul c,one_mul,add_mul]
  exact le_trans (le_of_eq (by unfold c; ring)) (le_add_of_nonneg_right (mul_nonneg (sq_nonneg t) g))

theorem rellich_jensen (vb : Bornology.IsBounded V) (vp : 0 < volume.real V)
    {g : (Fin n → ℝ) → ℝ} (cg : Continuous g) (a : ℝ) :
    volume.real V * (a - (∫ y in V, g y) / volume.real V)^2 ≤ ∫ y in V, (a - g y)^2 := by
  let m := (∫ y in V, g y) / volume.real V
  have e : volume.real V*m = ∫ y in V, g y := by unfold m; field_simp
  have z : 0 ≤ ∫ y in V, (m - g y)^2 := integral_nonneg (fun _ => sq_nonneg _)
  change volume.real V * (a-m)^2 ≤ _
  rw [patchSquare vb cg,← e] at z ⊢
  linarith only [z]

/-- Averages over contracted copies of the star kernel uniformly approximate
ambient C¹ functions with bounded Dirichlet energy. -/
theorem rellich_shift (ub : Bornology.IsBounded U) (so : IsOpen s) (su : s ⊆ U)
    (vo : IsOpen V) (vn : V.Nonempty) (vs : V ⊆ s)
    (star : ∀ x ∈ s, ∀ y ∈ V, segment ℝ x y ⊆ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1/2 → ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f →
      (∫ x in s, (f x - (∫ y in V, f ((1-t) • x + t • y)) / volume.real V)^2) ≤
        C*t^2*(∫ x in U, ∑ k, coordGradient f x k ^ 2) := by
  have sb := ub.subset su
  have vb := sb.subset vs
  have vp := volumePos vb vo vn
  obtain ⟨C,cp,b⟩ := rellich_shift_pair ub so su vo vs star
  refine ⟨C / volume.real V,div_pos cp vp,?_⟩
  intro t ht tu f hf
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ vp,mul_comm _ (volume.real V),
    ← integral_const_mul]
  refine le_trans ?_ (b t ht tu f hf)
  have i := (prodIntegrable sb vb (stepJumpContinuous t hf.continuous)).integral_prod_left
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => mul_nonneg vp.le (sq_nonneg _)) i
  filter_upwards with x
  exact rellich_jensen vb vp (g := fun y => f ((1-t) • x + t • y))
    (hf.continuous.comp (by fun_prop)) (f x)

end SpatialRDAttractor.Entry
