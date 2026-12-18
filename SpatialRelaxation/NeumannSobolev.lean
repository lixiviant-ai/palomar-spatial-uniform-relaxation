module

public import SpatialRelaxation.NeumannGain
public import SpatialRelaxation.NeumannTailNash

@[expose] public section
open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}

theorem SobolevGradient.scale {v : (Fin n → ℝ) → ℝ} {a : (Fin n → ℝ) → Fin n → ℝ}
    (h : SobolevGradient (domainMeasure U) v a) (r : ℝ) :
    SobolevGradient (domainMeasure U) (fun x => r*v x) (fun x i => r*a x i) := by
  obtain ⟨w,hv,ha⟩ := h.exists_form
  exact (mem_neumannForm_iff (v := r • w.val)
    ((Lp.coeFn_smul r w.val.fst).trans (hv.const_smul r))
    (fun i => (Lp.coeFn_smul r (w.val.snd i)).trans ((ha i).const_smul r))).mp
      ((neumannForm U).smul_mem r w.property)

noncomputable def gainPower (n : ℕ) : ℝ := 2+1/((n:ℝ)+1)

theorem unit_sobolev_gain (op : IsOpen U) (bd : Bornology.IsBounded U)
    (ne : U.Nonempty) (lip : LipschitzBoundary U) :
    ∃ C : ℝ, 0 < C ∧ ∀ v a, SobolevGradient (domainMeasure U) v a →
      (∫ x, (v x)^2 ∂domainMeasure U) ≤ 1 →
      (∫ x, ∑ i, (a x i)^2 ∂domainMeasure U) ≤ 1 →
      Integrable (fun x => |v x| ^ gainPower n) (domainMeasure U) ∧
      (∫ x, |v x| ^ gainPower n ∂domainMeasure U) ≤ C := by
  let _ := domainProbability op bd ne
  obtain ⟨C,cp,t⟩ := tail_nash op bd ne lip
  refine ⟨16*(1+2*C)+16*(1+2*C),by positivity,?_⟩
  intro v a h m g
  have hn : SobolevGradient (domainMeasure U) (fun x => -v x) (fun x i => -a x i) := by
    simpa only [neg_one_mul] using h.scale (-1)
  have mn : (∫ x, (-v x)^2 ∂domainMeasure U) ≤ 1 := by simpa only [neg_sq] using m
  have gn : (∫ x, ∑ i, (-a x i)^2 ∂domainMeasure U) ≤ 1 := by simpa only [neg_sq] using g
  obtain ⟨i,b⟩ := dyadic_gain n h.1 m cp (t _ _ h m g)
  obtain ⟨j,d⟩ := dyadic_gain n hn.1 mn cp (t _ _ hn mn gn)
  have eq : (fun x => |v x| ^ gainPower n) =
      (fun x => max (v x) 0 ^ gainPower n) + (fun x => max (-v x) 0 ^ gainPower n) := by
    funext x
    have p : gainPower n ≠ 0 := by unfold gainPower; positivity
    rw [Pi.add_apply]
    rcases le_total 0 (v x) with hx|hx
    · rw [abs_of_nonneg hx,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),Real.zero_rpow p,add_zero]
    rw [abs_of_nonpos hx,max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),Real.zero_rpow p,zero_add]
  rw [eq]
  exact ⟨i.add j,(integral_add' i j).trans_le (add_le_add b d)⟩

end SpatialRDAttractor.Entry

