module

public import SpatialRelaxation.SelectorJets
public import SpatialRelaxation.TensorUniform

/- Adapted from Spatial.Part15 of spatial-global-attractor (Apache-2.0).
   A single smooth extension now works for every admissible tensor field. -/

@[expose] public section

/-! ### InwardExtension -/

section

open Real Filter Topology
open scoped ContDiff
namespace SpatialBarrier

variable {S : Type*} [Fintype S]

theorem inwardExtension (f : (S → ℝ) → ℝ) (k : HasCompactSupport f)
    (sm : ∀ x : S → ℝ, (∀ i, 0 < x i) → ContDiffAt ℝ ∞ f x)
    (s : S → ℝ) (sp : ∀ i, 0 < s i) :
    ∃ g : (S → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      ∀ x : S → ℝ, (∀ i, 0 ≤ x i) → g =ᶠ[𝓝 x] fun y => f (y+s) := by
  let a := fun (x : S → ℝ) i => (4*x i+2*s i)/s i
  have c (i) : ContDiff ℝ ∞ (fun x => a x i) := by unfold a; fun_prop
  let w := fun x => ∏ i, smoothTransition (a x i)
  have cw : ContDiff ℝ ∞ w :=
    contDiff_prod (f := fun i x => smoothTransition (a x i)) fun i _ => smoothTransition.contDiff.comp (c i)
  let g := fun x => w x*f (x+s)
  have h : HasCompactSupport (fun x => f (x+s)) := k.comp_homeomorph (Homeomorph.addRight s)
  refine ⟨g,contDiff_iff_contDiffAt.mpr ?_,HasCompactSupport.mul_left h,?_⟩
  · intro x
    by_cases b : ∀ i, 0 < (x+s) i
    · exact cw.contDiffAt.mul ((sm _ b).comp x (by fun_prop : ContDiffAt ℝ ∞ (fun y => y+s) x))
    push Not at b
    obtain ⟨i,hi⟩ := b
    have t : a x i < 0 := div_neg_of_neg_of_pos (by
      change x i+s i ≤ 0 at hi
      linarith [sp i]) (sp i)
    have e : g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(c i).continuous.continuousAt.eventually (gt_mem_nhds t)] with y hy
      have z : w y = 0 := Finset.prod_eq_zero (Finset.mem_univ i)
        (smoothTransition.zero_of_nonpos (le_of_lt hy))
      simp [g,z]
    exact contDiffAt_const.congr_of_eventuallyEq e
  intro x hx
  have e : ∀ᶠ y in 𝓝 x, ∀ i, 1 < a y i := by
    refine eventually_all.mpr fun i => (c i).continuous.continuousAt.eventually (lt_mem_nhds ?_)
    exact (lt_div_iff₀ (sp i)).mpr (by linarith [sp i,hx i])
  filter_upwards [e] with y hy
  have z : w y = 1 := Finset.prod_eq_one fun i _ => smoothTransition.one_of_one_le (hy i).le
  simp [g,z]

end SpatialBarrier

end

/-! ### ShiftedCorrection -/

section

open Real Filter Topology
open scoped ContDiff
namespace SpatialBarrier.Correction

variable {S J G : Type*} [Fintype S] [Fintype J] [Fintype G]
    {U : Finset S} {B : G → Finset S} {o : J → S}
    {W : (S → ℝ) → J → G → ℝ} {N : (S → ℝ) → J → J → ℝ}
    {χ : (S → ℝ) → ℝ}

open SpatialRDAttractor.Entry
theorem shiftedTensorCorrection [Nonempty S] {m : ℕ} (K lo hi : ℝ)
    (c : HasCompactSupport χ)
    (n : ∀ j i, ∀ x ∈ tsupport χ, SmoothNear (fun y => N y j i) x)
    (a : ∀ j g, ∀ x ∈ tsupport χ, SmoothNear (fun y => W y j g) x)
    (h : ∀ x ∈ tsupport χ, SmoothNear χ x)
    (t : ∀ x ∈ tsupport χ, (∑ i ∈ U, x i) ≤ 1)
    (sub : ∀ g, B g ⊆ U) (mem : ∀ i, o i ∈ U) (out : ∀ i g, o i ∉ B g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : S → ℝ, (∀ i, 0 < s i) →
      ∃ g : (S → ℝ) → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
        ∀ x : S → ℝ, (∀ i, 0 ≤ x i) →
        let f := localCorrection χ N W K U B o
        g x = f (x+s) ∧ fderiv ℝ g x = fderiv ℝ f (x+s) ∧
        ∀ (A : S → Fin m → Fin m → ℝ), Elliptic lo hi A → ∀ p : Fin m → S → ℝ,
          -C * (Fintype.card S : ℝ) * (∑ j, ∑ i, p j i ^ 2) ≤
            ∑ j, fderiv ℝ (fderiv ℝ g) x (gradient x p j) (diffusion A (gradient x p) j) := by
  let f := localCorrection χ N W K U B o
  have supp : tsupport f ⊆ tsupport χ := by
    refine closure_mono fun x hx => ?_
    exact fun e => hx (by simp [f,localCorrection,e])
  have cf : HasCompactSupport f := IsCompact.of_isClosed_subset c (isClosed_tsupport _) supp
  obtain ⟨M,_,jet⟩ := uniformJet K 0 le_rfl c n a h sub mem out
  have sm (x : S → ℝ) (xp : ∀ i, 0 < x i) : ContDiffAt ℝ ∞ f x := by
    by_cases hx : x ∈ tsupport χ
    · exact (jet x hx (fun i _ => xp i) (t x hx) 0 0 (by simp) (by simp)
        (by simp) (by simp)).smooth.self_of_nhds
    have e : f =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
      exact Classical.byContradiction fun u => hy (supp (subset_tsupport f u))
    exact contDiffAt_const.congr_of_eventuallyEq e
  let P := fun (d : S → ℝ) (C : ℝ) =>
    ∀ x ∈ tsupport χ, (∀ i ∈ U, 0 < x i) → (∑ i ∈ U, x i) ≤ 1 →
      ∀ ξ p : S → ℝ, (∀ i, |ξ i| ≤ 2*√(x i)*|p i|) →
      |fderiv ℝ (fderiv ℝ f) x ξ (fun i => d i*ξ i)| ≤ C*(∑ i, (p i)^2)
  obtain ⟨C,cp,b⟩ := SpatialRDAttractor.Entry.common_corner_bound
    (lo / (2 * (Fintype.card S : ℝ))) hi P
    (fun d => correctionFifteen K d c n a h sub mem out)
    (fun _ _ _ le prev y hy yp sum ξ p dir => (prev y hy yp sum ξ p dir).trans
      (mul_le_mul_of_nonneg_right le (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  refine ⟨C,cp,?_⟩
  intro s sp
  obtain ⟨g,sg,kg,eq⟩ := inwardExtension f cf sm s sp
  refine ⟨g,sg,kg,?_⟩
  intro x xp
  have e := eq x xp
  have he : fderiv ℝ (fun y => f (y+s)) = fun y => fderiv ℝ f (y+s) :=
    funext fun _ => fderiv_comp_add_right _
  refine ⟨e.self_of_nhds,(e.fderiv_eq (𝕜 := ℝ)).trans (congrFun he x),?_⟩
  intro A ell p
  have e2 : fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ f) (x+s) := by
    rw [(e.fderiv (𝕜 := ℝ)).fderiv_eq,he,fderiv_comp_add_right]
  rw [e2]
  apply ell.lift_corners
  intro d hd w
  by_cases hx : x+s ∈ tsupport χ
  · rw [neg_mul]
    apply (abs_le.mp (b d hd _ hx (fun i _ => add_pos_of_nonneg_of_pos (xp i) (sp i))
      (t _ hx) _ w ?_)).1
    intro i
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*√(x i))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (le_add_of_nonneg_right (sp i).le)) (by norm_num)) (abs_nonneg _)
  have z : x+s ∉ tsupport (fderiv ℝ f) := fun E => hx (supp (tsupport_fderiv_subset ℝ E))
  rw [fderiv_of_notMem_tsupport ℝ z]
  simp only [zero_apply,neg_mul,neg_nonpos]
  exact mul_nonneg cp (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end SpatialBarrier.Correction

end


