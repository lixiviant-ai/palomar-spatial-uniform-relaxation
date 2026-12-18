module

public import SpatialRelaxation.RellichShift
public import SpatialRelaxation.WindowStar

@[expose] public section

open MeasureTheory Set Filter
open scoped Pointwise
namespace SpatialRDAttractor.Entry
open StarPatch

variable {n : ℕ} {U s V : Set (Fin n → ℝ)}

private theorem avg_bound (bd : Bornology.IsBounded U) (su : s ⊆ U)
    (vp : 0 < volume.real V)
    (star : ∀ x ∈ s, ∀ y ∈ V, segment ℝ x y ⊆ s)
    {t : ℝ} (ht : 0 < t) (tu : t ≤ 1/2)
    {f : (Fin n → ℝ) → ℝ} (cf : Continuous f) (x) (hx : x ∈ s) :
    |(∫ y in V, f ((1-t) • x + t • y)) / volume.real V| ≤
      (t^n)⁻¹ * (∫ y in U, |f y|) / volume.real V := by
  let w := (1-t) • x
  have sub : (fun y => w+y) '' (t • V) ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hz
    exact su (star x hx y hy ⟨1-t,t,by linarith,ht.le,by ring,rfl⟩)
  have tr : (∫ y in t • V, f (w+y)) = ∫ z in (fun y => w+y) '' (t • V), f z :=
    ((measurePreserving_add_left volume w).setIntegral_image_emb
      (Homeomorph.addLeft w).measurableEmbedding f (t • V)).symm
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun y => f (w+y)) V ht,
    smul_eq_mul,Module.finrank_pi,Fintype.card_fin,tr,abs_div,abs_of_pos vp,abs_mul,
    abs_of_pos (by positivity : 0 < (t^n)⁻¹)]
  apply div_le_div_of_nonneg_right _ vp.le
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact abs_integral_le_integral_abs.trans
    (setIntegral_mono_set (boundedIntegrable bd cf.abs) (ae_of_all _ fun _ => abs_nonneg _)
      (ae_of_all _ fun _ h => sub h))

private theorem patch_nash (bd : Bornology.IsBounded U) (so : IsOpen s) (su : s ⊆ U)
    (vo : IsOpen V) (vn : V.Nonempty) (vs : V ⊆ s)
    (star : ∀ x ∈ s, ∀ y ∈ V, segment ℝ x y ⊆ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1/2 → ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f →
      (∫ x in s, (f x)^2) ≤ C * (t^2 * (∫ x in U, ∑ i, (coordGradient f x i)^2) +
        ((t^n)⁻¹)^2 * (∫ x in U, |f x|)^2) := by
  have sb := bd.subset su
  have vb := sb.subset vs
  have vp := volumePos vb vo vn
  obtain ⟨C,cp,b⟩ := rellich_shift_pair bd so su vo vs star
  let K := 2*C/volume.real V
  let H := 2*volume.real s/(volume.real V)^2
  have kp : 0 < K := by unfold K; positivity
  have hp : 0 ≤ H := by unfold H; positivity
  refine ⟨K+H,by positivity,?_⟩
  intro t ht tu f hf
  let R := (t^n)⁻¹ * (∫ y in U, |f y|) / volume.real V
  have i : IntegrableOn (fun x => ∫ y in V, stepJump t f x y) s :=
    (prodIntegrable sb vb (stepJumpContinuous t hf.continuous)).integral_prod_left
  have j : IntegrableOn (fun _ => 2*R^2) s volume := integrableOn_const sb.measure_lt_top.ne
  have raw : (∫ x in s, (f x)^2) ≤
      ∫ x in s, 2/volume.real V * (∫ y in V, stepJump t f x y) + 2*R^2 := by
    apply setIntegral_mono_on (boundedIntegrable sb (hf.continuous.pow 2))
      ((i.const_mul _).add j) so.measurableSet
    intro x hx
    let g := fun y => f ((1-t) • x + t • y)
    let m := (∫ y in V, g y) / volume.real V
    have z : m^2 ≤ R^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (avg_bound bd su vp star ht tu hf.continuous x hx) _
    have jx : volume.real V * (f x - m)^2 ≤ ∫ y in V, stepJump t f x y :=
      rellich_jensen vb vp (g := g) (hf.continuous.comp (by fun_prop)) _
    have d := mul_le_mul_of_nonneg_left jx (show 0 ≤ 2/volume.real V by positivity)
    rw [← mul_assoc,div_mul_cancel₀ _ vp.ne'] at d
    change (f x)^2 ≤ 2/volume.real V * (∫ y in V, stepJump t f x y) + 2*R^2
    nlinarith only [z,d,sq_nonneg (f x - 2*m)]
  rw [integral_add (i.const_mul _) j,integral_const_mul,setIntegral_const,smul_eq_mul] at raw
  refine raw.trans ((add_le_add (mul_le_mul_of_nonneg_left (b t ht tu f hf)
    (show 0 ≤ 2/volume.real V by positivity)) le_rfl).trans ?_)
  let A := t^2 * (∫ x in U, ∑ i, (coordGradient f x i)^2)
  let B := ((t^n)⁻¹)^2 * (∫ x in U, |f x|)^2
  have ap : 0 ≤ A := mul_nonneg (sq_nonneg _)
    (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have bp : 0 ≤ B := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ = K*A + H*B := by unfold K H A B R; ring
    _ ≤ (K+H)*(A+B) := by nlinarith only [mul_nonneg kp.le bp,mul_nonneg hp ap]

/-- A tunable estimate on bounded Lipschitz domains from a finite
star cover and a bound for each average by the global L¹ norm. -/
theorem smooth_nash (op : IsOpen U) (bd : Bornology.IsBounded U) (lip : LipschitzBoundary U) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1/2 → ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f →
      (∫ x in U, (f x)^2) ≤ C * (t^2 * (∫ x in U, ∑ i, (coordGradient f x i)^2) +
        ((t^n)⁻¹)^2 * (∫ x in U, |f x|)^2) := by
  obtain ⟨m,s,V,cov,h⟩ := lip.starCover op bd
  choose C cp b using fun i : Fin m =>
    patch_nash bd (h i).1 (h i).2.1 (h i).2.2.1 (h i).2.2.2.1 (h i).2.2.2.2.1 (h i).2.2.2.2.2
  have cn : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (cp i).le
  refine ⟨(∑ i, C i)+1,by positivity,?_⟩
  intro t ht tu f hf
  refine (coverIntegral cov (fun i => (h i).1) (boundedIntegrable bd (hf.continuous.pow 2))
    (fun x => sq_nonneg _)).trans ?_
  rw [add_mul,one_mul,Finset.sum_mul]
  refine (Finset.sum_le_sum fun i _ => b i t ht tu f hf).trans
    (le_add_of_nonneg_right (add_nonneg ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))))
  exact mul_nonneg (sq_nonneg _) (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)

end SpatialRDAttractor.Entry
