module

public import SpatialRelaxation.ProfilePath
public import SpatialRelaxation.ProfileContinuous

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S]
    {N : Network S E} {q : S → ℝ} {b : NeumannBasis U}
    {s : Finset b.ι} {M : b.ι → ℝ} {f : SpatialFlow S n}
    {v : S → ℝ → Lp ℝ 1 (domainMeasure U)}

theorem profile_transfer (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hv : f.Represents U v)
    (y : b.ι → ModePath S) (mp : ∀ j, 0 < M j)
    (mean : ∀ j, ∀ t, 0 ≤ t → j = b.zero → N.meanMode q ((y j).value t))
    (ctl : ∀ᵐ t : ℝ, 0 < t → ∀ j ∈ s, CoefficientControl N b j q (M j) (f.u t) ((y j).value t))
    {H : ℝ → ℝ} (ch : Continuous H) (hp : ∀ t, 0 ≤ H t)
    (bound : ∀ᵐ t : ℝ, 0 < t → f.energy U q t ≤ H t ^ 2)
    (t : ℝ) (tn : 0 ≤ t) :
    (∀ j ∈ s, ∀ i, |(y j).value t i| ≤ M j*H t) ∧
    bandSq s y t -
      (∑ i, ∫ x, b.synthesis s (fun j => (y j).value t) x i *
        ((v i t x-q i)/√(q i)) ∂domainMeasure U) ≤
      (∑ j ∈ s, ∑ _i : S, (M j)^2)*H t^3 := by
  let _ := domainProbability op bd ne
  let Y := fun r j => (y j).value (max 0 r)
  have cy : ∀ j i, Continuous (fun r => Y r j i) := fun j i => (y j).clamped i
  have pair := profile_pair_continuous op bd ne lip q v (fun i => (hv i).1) s Y cy
  constructor
  · intro j hj i
    have val := profile_extend (cy j i).abs ((continuous_const (y := M j)).mul ch)
    have ae : ∀ᵐ r : ℝ, 0 < r → |Y r j i| ≤ M j*H r := by
      filter_upwards [bound,ctl] with r hr cr pos
      unfold Y
      rw [max_eq_right pos.le]
      exact (profile_cost (hp r) (hr pos) mp (cr pos)).1 j hj i
    simpa only [Y,max_eq_right tn,Pi.mul_apply] using val ae t tn
  let P := ∑ j ∈ s, ∑ _i : S, (M j)^2
  have rhs : Continuous (fun r => P * H r^3) := continuous_const.mul (ch.pow 3)
  have val := profile_extend ((band_clamped s y).sub pair) rhs
  suffices h : bandSq s y (max 0 t) -
      (∑ i, ∫ x, b.synthesis s (Y t) x i *
        ((v i t x-q i)/√(q i)) ∂domainMeasure U) ≤ P*H t^3 by
    simpa only [Y,max_eq_right tn] using h
  refine val ?_ t tn
  filter_upwards [bound,ctl,ae_all_iff.mpr (fun i => (hv i).2.2)] with r hr cr vr pos
  simp only [Pi.sub_apply,Y,max_eq_right pos.le]
  have iu (i) : Integrable (fun x => f.u r x i) (domainMeasure U) :=
    (L1.integrable_coeFn (v i r)).congr (vr i pos)
  let z := fun x i => (f.u r x i-q i)/√(q i)
  obtain ⟨_,eq⟩ := b.synthesis_pair_compatible op bd ne lip N q s
    (fun j => (y j).value r) (fun _ => mean _ _ pos.le rfl) z
    (fun i => ((iu i).sub (integrable_const _)).div_const _)
  have e (i : S) : (∫ x, b.synthesis s (fun j => (y j).value r) x i *
      ((v i r x-q i)/√(q i)) ∂domainMeasure U) =
      ∫ x, b.synthesis s (fun j => (y j).value r) x i * z x i ∂domainMeasure U := by
    apply integral_congr_ae
    filter_upwards [vr i pos] with x hx
    rw [hx]
  simp_rw [e]
  rw [eq]
  exact (profile_cost (hp r) (hr pos) mp (cr pos)).2

end SpatialRDAttractor.Entry

