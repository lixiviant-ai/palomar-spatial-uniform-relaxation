module

public import SpatialRelaxation.SobolevPass
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Connected.Basic

/-!
# Smooth Poincaré inequality on a finite star cover

Adapted from Spatial.Part01 and Spatial.Part08 of the Apache-2.0 companion
*A boundary barrier for conservative complex-balanced reaction–diffusion systems*.
The proof assumes the geometric cover directly, uses the shared domain measure
and minimizes the squared error at the domain mean.
-/

@[expose] public section

section

open MeasureTheory Set Filter
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}

theorem normalizeDomain {f g : (Fin n → ℝ) → ℝ} {C : ℝ}
    (b : (∫ x in U, f x) ≤ C*(∫ x in U, g x)) :
    (∫ x, f x ∂domainMeasure U) ≤ C*(∫ x, g x ∂domainMeasure U) := by
  rw [domainMeasure,integral_smul_measure,integral_smul_measure,smul_eq_mul,smul_eq_mul,
    mul_left_comm C]
  exact mul_le_mul_of_nonneg_left b ENNReal.toReal_nonneg

end SpatialRDAttractor.Entry

end

/-! ### StarVariance -/

section

open MeasureTheory Set Real Filter
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {s V : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}

theorem boundedIntegrable (h : Bornology.IsBounded s) (cf : Continuous f) :
    IntegrableOn f s volume :=
  (cf.continuousOn.integrableOn_compact h.isCompact_closure).mono_set subset_closure

theorem volumePos (h : Bornology.IsBounded s) (o : IsOpen s) (p : s.Nonempty) :
    0 < volume.real s :=
  ENNReal.toReal_pos (o.measure_pos volume p).ne' h.measure_lt_top.ne

noncomputable def patchCenter (V : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :=
  (∫ x in V, f x) / volume.real V

theorem patchSquare (b : Bornology.IsBounded V) (cf : Continuous f) (a : ℝ) :
    (∫ y in V, (a - f y)^2) =
      volume.real V*a^2 - 2*a*(∫ y in V, f y) + ∫ y in V, (f y)^2 := by
  have l : IntegrableOn (fun _ => a^2) V volume := boundedIntegrable b continuous_const
  have m := (boundedIntegrable b cf).const_mul (2*a)
  have r : IntegrableOn (fun x => (f x)^2) V volume := boundedIntegrable b (by fun_prop)
  have lm : Integrable (fun y => a^2 - 2*a*f y) (volume.restrict V) := boundedIntegrable b (by fun_prop)
  simp_rw [show ∀ y, (a - f y)^2 = a^2 - 2*a*f y + (f y)^2 from fun y => by ring]
  rw [integral_add lm r,integral_sub l m,integral_const_mul,setIntegral_const,smul_eq_mul]

theorem starVariance (bs : Bornology.IsBounded s) (bv : Bornology.IsBounded V)
    (vp : 0 < volume.real V) (cf : Continuous f) :
    volume.real V * (∫ x in s, (f x - patchCenter V f)^2) ≤
      ∫ x in s, ∫ y in V, (f x - f y)^2 := by
  let a := patchCenter V f
  have center : volume.real V*a = ∫ y in V, f y := by
    unfold a patchCenter
    field_simp
  have z : 0 ≤ ∫ y in V, (a - f y)^2 := integral_nonneg fun _ => sq_nonneg _
  rw [patchSquare bv cf,← center] at z
  simp_rw [patchSquare bv cf,← center]
  rw [← integral_const_mul]
  apply integral_mono (boundedIntegrable bs (by fun_prop)) (boundedIntegrable bs (by fun_prop))
  intro x
  change volume.real V * (f x - a)^2 ≤ _
  linarith only [z]

end SpatialRDAttractor.Entry

end

/-! ### StarGluing -/

section

open Set MeasureTheory Filter
namespace SpatialRDAttractor.Entry

variable {X ι : Type*} [TopologicalSpace X] {U : Set X} {s : ι → Set X}

theorem coverPropagation (conn : IsConnected U) (cover : U = ⋃ i, s i)
    (op : ∀ i, IsOpen (s i)) (ne : ∀ i, (s i).Nonempty)
    (p : ι → Prop) (start : ∃ i, p i)
    (step : ∀ i j, p i → (s i ∩ s j).Nonempty → p j) : ∀ i, p i := by
  classical
  let A := ⋃ i : {i // p i}, s i.val
  let B := ⋃ i : {i // ¬p i}, s i.val
  have a : IsOpen A := isOpen_iUnion fun i => op i.val
  have b : IsOpen B := isOpen_iUnion fun i => op i.val
  have sub : U ⊆ A ∪ B := by
    rw [cover]
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    by_cases t : p i
    · exact Or.inl (mem_iUnion.mpr ⟨⟨i,t⟩,hi⟩)
    exact Or.inr (mem_iUnion.mpr ⟨⟨i,t⟩,hi⟩)
  intro j
  by_contra h
  obtain ⟨i,pi⟩ := start
  obtain ⟨x,xi⟩ := ne i
  obtain ⟨y,yj⟩ := ne j
  have m (k) : s k ⊆ U := by rw [cover]; exact subset_iUnion s k
  obtain ⟨z,_,za,zb⟩ := conn.2 A B a b sub
    ⟨x,m i xi,mem_iUnion.mpr ⟨⟨i,pi⟩,xi⟩⟩ ⟨y,m j yj,mem_iUnion.mpr ⟨⟨j,h⟩,yj⟩⟩
  obtain ⟨k,mk⟩ := mem_iUnion.mp za
  obtain ⟨l,ml⟩ := mem_iUnion.mp zb
  exact l.property (step k.val l.val k.property ⟨z,mk,ml⟩)

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}

theorem coverIntegral [Fintype ι] (cover : U = ⋃ i, s i) (op : ∀ i, IsOpen (s i))
    {f : X → ℝ} (fi : IntegrableOn f U μ) (fp : ∀ x, 0 ≤ f x) :
    (∫ x in U, f x ∂μ) ≤ ∑ i, ∫ x in s i, f x ∂μ := by
  classical
  have m (k) : s k ⊆ U := by rw [cover]; exact subset_iUnion s k
  have a (i) : Integrable ((s i).indicator f) μ :=
    (integrable_indicator_iff (op i).measurableSet).mpr (fi.mono_set (m i))
  have b : IsOpen U := cover.symm ▸ isOpen_iUnion op
  simp_rw [← integral_indicator (op _).measurableSet]
  rw [← integral_finsetSum _ (fun i _ => a i),← integral_indicator b.measurableSet]
  apply integral_mono ((integrable_indicator_iff b.measurableSet).mpr fi)
    (integrable_finsetSum _ (fun i _ => a i))
  intro x
  have h (i) (_ : i ∈ Finset.univ) : 0 ≤ (s i).indicator f x := indicator_nonneg (fun z _ => fp z) x
  by_cases hx : x ∈ U
  · rw [indicator_of_mem hx]
    obtain ⟨i,m⟩ := mem_iUnion.mp (cover ▸ hx)
    exact le_trans (le_of_eq (indicator_of_mem m f).symm) (Finset.single_le_sum h (Finset.mem_univ i))
  rw [indicator_of_notMem hx]
  exact Finset.sum_nonneg h

end SpatialRDAttractor.Entry

end

/-! ### StarOverlap -/

section

open MeasureTheory Set Real Filter
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {s t : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}

theorem patchTriangle (b : Bornology.IsBounded s) (cf : Continuous f) (a c : ℝ) :
    (∫ x in s, (f x - a)^2) ≤ 2*(∫ x in s, (f x - c)^2) + 2*volume.real s*(c-a)^2 := by
  have l := boundedIntegrable b (show Continuous (fun x => 2*(f x - c)^2) by fun_prop)
  have r := boundedIntegrable b (show Continuous (fun _ => 2*(c-a)^2) from continuous_const)
  have z := integral_mono (boundedIntegrable b (show Continuous (fun x => (f x - a)^2) by
    fun_prop)) (l.add r) (fun x => by
      change (f x - a)^2 ≤ 2*(f x - c)^2 + 2*(c-a)^2
      nlinarith only [sq_nonneg (f x-c-(c-a))])
  simp only [Pi.add_apply] at z
  rw [integral_add l r,integral_const_mul,setIntegral_const,smul_eq_mul] at z
  linarith

theorem overlapTriangle (bs : Bornology.IsBounded s) (bt : Bornology.IsBounded t)
    (cf : Continuous f) (a c : ℝ) :
    volume.real (s ∩ t)*(c-a)^2 ≤
      2*(∫ x in s, (f x - a)^2) + 2*(∫ x in t, (f x - c)^2) := by
  have l := boundedIntegrable bs (show Continuous (fun x => (f x - a)^2) by fun_prop)
  have r := boundedIntegrable bt (show Continuous (fun x => (f x - c)^2) by fun_prop)
  have x := (l.mono_set (inter_subset_left (s := s) (t := t))).const_mul (2:ℝ)
  have y := (r.mono_set (inter_subset_right (s := s) (t := t))).const_mul (2:ℝ)
  have z := integral_mono (boundedIntegrable (bs.subset (inter_subset_left (t := t)))
    (show Continuous (fun _ => (c-a)^2) from continuous_const)) (x.add y) (fun u => by
      change (c-a)^2 ≤ 2*(f u - a)^2 + 2*(f u - c)^2
      nlinarith only [sq_nonneg (2*f u-a-c)])
  simp only [Pi.add_apply] at z
  rw [integral_add x y,integral_const_mul,integral_const_mul,setIntegral_const,smul_eq_mul] at z
  exact z.trans (add_le_add
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set l (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ m => m.1)) (by norm_num))
    (mul_le_mul_of_nonneg_left (setIntegral_mono_set r (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall fun _ m => m.2)) (by norm_num)))

theorem transferCenter (bs : Bornology.IsBounded s) (bt : Bornology.IsBounded t)
    (p : 0 < volume.real (s ∩ t)) (cf : Continuous f) {a c X Y J : ℝ}
    (left : (∫ x in s, (f x - a)^2) ≤ X*J) (right : (∫ x in t, (f x - c)^2) ≤ Y*J) :
    (∫ x in t, (f x - a)^2) ≤
      (2*Y + 2*volume.real t*((2*X+2*Y)/volume.real (s ∩ t)))*J := by
  have h : (c-a)^2 ≤ ((2*X+2*Y)/volume.real (s ∩ t))*J := by
    rw [div_mul_eq_mul_div,le_div_iff₀ p]
    linarith only [left,right,overlapTriangle bs bt cf a c]
  have tp : 0 ≤ volume.real t := measureReal_nonneg
  linarith only [right,patchTriangle bt cf a c,mul_le_mul_of_nonneg_left h tp]

end SpatialRDAttractor.Entry

end
/-! ### StarPatch -/

section

open MeasureTheory Set Real Filter
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}

noncomputable def domainEnergy (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :=
  ∫ x in U, ∑ i : Fin n, (fderiv ℝ f x (Pi.single i 1))^2

theorem domainEnergy_mono (bd : Bornology.IsBounded U) {s : Set (Fin n → ℝ)} (sub : s ⊆ U)
    {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) :
    domainEnergy s f ≤ domainEnergy U f := by
  have v := hf.continuous_fderiv one_ne_zero
  unfold domainEnergy
  apply setIntegral_mono_set (boundedIntegrable bd ?_) _ (Eventually.of_forall sub)
  · exact continuous_finsetSum _ fun i _ => (v.clm_apply continuous_const).pow 2
  exact Eventually.of_forall fun x => Finset.sum_nonneg fun i _ => sq_nonneg _

def PatchBound (U s V : Set (Fin n → ℝ)) (C : ℝ) : Prop :=
  ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f →
    (∫ x in s, (f x - patchCenter V f)^2) ≤ C*domainEnergy U f

theorem patchBound_of_pairs {s V : Set (Fin n → ℝ)}
    (bd : Bornology.IsBounded U) (sub : s ⊆ U) (vo : IsOpen V)
    (vn : V.Nonempty) (vs : V ⊆ s)
    (w : ∃ C > (0:ℝ), ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f →
      (∫ x in s, ∫ y in V, (f x - f y)^2) ≤ C*domainEnergy s f) :
    ∃ C ≥ (0:ℝ), PatchBound U s V C := by
  obtain ⟨C,cp,b⟩ := w
  have bs := bd.subset sub
  have bv := bs.subset vs
  have vp := volumePos bv vo vn
  refine ⟨C/volume.real V,by positivity,?_⟩
  intro f h
  rw [div_mul_eq_mul_div,le_div_iff₀ vp,mul_comm]
  exact (starVariance bs bv vp h.continuous).trans ((b f h).trans
    (mul_le_mul_of_nonneg_left (domainEnergy_mono bd sub h) cp.le))

theorem patchBound_global {m : ℕ} {s V : Fin m → Set (Fin n → ℝ)}
    (bd : Bornology.IsBounded U) (conn : IsConnected U) (cover : U = ⋃ i, s i)
    (op : ∀ i, IsOpen (s i)) (ne : ∀ i, (s i).Nonempty)
    (w : ∀ i, ∃ C ≥ (0:ℝ), PatchBound U (s i) (V i) C) :
    ∃ C ≥ (0:ℝ), ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f → ∃ a : ℝ,
      (∫ x in U, (f x - a)^2) ≤ C*domainEnergy U f := by
  classical
  have bs (i) : Bornology.IsBounded (s i) := bd.subset (by rw [cover];exact subset_iUnion s i)
  obtain ⟨x,hx⟩ := conn.1
  obtain ⟨j,_⟩ := mem_iUnion.mp (cover ▸ hx)
  let p := fun i => ∃ C ≥ (0:ℝ), PatchBound U (s i) (V j) C
  have step (i k) (h : p i) (meet : (s i ∩ s k).Nonempty) : p k := by
    obtain ⟨X,xp,left⟩ := h
    obtain ⟨Y,yp,right⟩ := w k
    have vp := volumePos ((bs i).subset inter_subset_left) ((op i).inter (op k)) meet
    have kn : 0 ≤ volume.real (s k) := measureReal_nonneg
    exact ⟨2*Y+2*volume.real (s k)*((2*X+2*Y)/volume.real (s i ∩ s k)),by positivity,
      fun f hf => transferCenter (bs i) (bs k) vp hf.continuous (left f hf) (right f hf)⟩
  choose C cp pay using (show ∀ i, ∃ C ≥ (0:ℝ), PatchBound U (s i) (V j) C from
    coverPropagation conn cover op ne p ⟨j,w j⟩ step)
  refine ⟨∑ i, C i,Finset.sum_nonneg fun i _ => cp i,?_⟩
  intro f hf
  refine ⟨patchCenter (V j) f,?_⟩
  rw [Finset.sum_mul]
  have cf := hf.continuous
  exact (coverIntegral cover op (boundedIntegrable bd (by fun_prop)) (fun _ => sq_nonneg _)).trans
    (Finset.sum_le_sum fun i _ => pay i f hf)

end SpatialRDAttractor.Entry

end

/-! ### TraceHighStarSegment -/

section

open MeasureTheory Set
open scoped Pointwise
namespace SpatialRDAttractor.StarPatch

variable {n : ℕ} {U V : Set (Fin n → ℝ)}

noncomputable def energy (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :=
  ∑ i : Fin n, (fderiv ℝ f x (Pi.single i 1))^2

variable {f : (Fin n → ℝ) → ℝ}

theorem energy_continuous (hf : ContDiff ℝ 1 f) : Continuous (energy f) :=
  continuous_finsetSum _ fun _ _ =>
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2

theorem energy_nonneg (f : (Fin n → ℝ) → ℝ) (x) : 0 ≤ energy f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem directional (x v : Fin n → ℝ) {D : ℝ} (h : ‖v‖ ≤ D) :
    (fderiv ℝ f x v)^2 ≤ (n:ℝ)*D^2*energy f x := by
  let a := fderiv ℝ f x
  have ve : v = ∑ i, v i • (Pi.single i 1 : Fin n → ℝ) := by
    simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  have e : a v = ∑ i, v i * a (Pi.single i 1) := by
    conv_lhs => rw [ve]
    simp only [map_sum, map_smul, smul_eq_mul]
  have sz : (∑ i, (v i)^2) ≤ (n:ℝ)*D^2 := by
    calc
      _ ≤ ∑ _ : Fin n, D^2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm v i).trans h) _
      _ = _ := by simp
  change (a v)^2 ≤ _
  rw [e]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ v (fun i => a (Pi.single i 1))).trans
    (mul_le_mul_of_nonneg_right sz (energy_nonneg _ _))

theorem halfMean {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in (0:ℝ)..1/2, g t)^2 ≤ ∫ t in (0:ℝ)..1/2, (g t)^2 := by
  let m := ∫ t in (0:ℝ)..1/2, g t
  have l := intervalIntegral.integral_mono (μ := volume) (show (0:ℝ) ≤ 1/2 by norm_num)
    ((continuous_const.mul hg).intervalIntegrable _ _)
    (((hg.pow 2).add continuous_const).intervalIntegrable _ _)
    (show ∀ t, (2*m)*g t ≤ (g t)^2 + m^2 from fun t => by nlinarith [sq_nonneg (m-g t)])
  simp only [Pi.mul_apply, Pi.add_apply] at l
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((hg.pow 2).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul] at l
  dsimp [m] at l
  linarith only [l,sq_nonneg (∫ t in (0:ℝ)..1/2, g t)]

theorem halfEnergy (hf : ContDiff ℝ 1 f) (x y : Fin n → ℝ) {D : ℝ} (b : dist y x ≤ D) :
    (f x - f ((1/2:ℝ) • x + (1/2:ℝ) • y))^2 ≤
    (n:ℝ)*D^2 * ∫ t in Ioc (0:ℝ) (1/2), energy f ((1-t) • x + t • y) := by
  let p := fun t : ℝ => (1-t) • x + t • y
  let q := fun t => fderiv ℝ f (p t) (y-x)
  have dp (t : ℝ) : HasDerivAt p (y-x) t := by
    simpa [p, neg_add_eq_sub, Pi.add_def] using!
      (((hasDerivAt_id' t).const_sub 1).smul_const x).add ((hasDerivAt_id' t).smul_const y)
  have cp : Continuous p := continuous_iff_continuousAt.mpr fun t => (dp t).continuousAt
  have cq : Continuous q := ((hf.continuous_fderiv one_ne_zero).comp cp).clm_apply continuous_const
  have calcq : (∫ t in (0:ℝ)..1/2, q t) = f ((1/2:ℝ) • x + (1/2:ℝ) • y) - f x := by
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ p) (f' := q)
      (a := (0:ℝ)) (b := 1/2) (fun t _ =>
        ((hf.differentiable one_ne_zero) (p t)).hasFDerivAt.comp_hasDerivAt t (dp t))
      (cq.intervalIntegrable _ _)
    simpa only [p,Function.comp_apply,sub_zero,zero_smul,one_smul,add_zero,show (1:ℝ)-1/2 = 1/2 by norm_num] using e
  have pos : (0:ℝ) ≤ 1/2 := by norm_num
  have ce := (energy_continuous hf).comp cp
  have ord := intervalIntegral.integral_mono (μ := volume) pos ((cq.pow 2).intervalIntegrable _ _)
    ((continuous_const.mul ce).intervalIntegrable _ _)
    (show ∀ t, (q t)^2 ≤ (n:ℝ)*D^2*energy f (p t) from fun t =>
      directional _ _ (by rwa [← dist_eq_norm]))
  have r := (halfMean cq).trans ord
  simp only [Pi.mul_apply, Function.comp_apply] at r
  rw [calcq, sub_sq_comm, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le pos] at r
  exact r

end SpatialRDAttractor.StarPatch

end

/-! ### TraceHighStarChange -/

section

open MeasureTheory Set
open scoped Pointwise
namespace SpatialRDAttractor.StarPatch

variable {n : ℕ} {U V : Set (Fin n → ℝ)}

theorem change {g : (Fin n → ℝ) → ℝ} (gi : IntegrableOn g U) (gn : ∀ x, 0 ≤ g x)
    (w : Fin n → ℝ) {r : ℝ} (r0 : 1/2 ≤ r) (sub : ∀ x ∈ V, r • x + w ∈ U) :
    (∫ x in V, g (r • x + w)) ≤ (2:ℝ)^n * ∫ x in U, g x := by
  have rp : 0 < r := by linarith
  let W := r • V
  have inside : (fun x => x+w) '' W ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp hz
    exact sub x hx
  have tr : (∫ x in W, g (x+w)) = ∫ z in (fun x => x+w) '' W, g z :=
    ((measurePreserving_add_right volume w).setIntegral_image_emb
      (Homeomorph.addRight w).measurableEmbedding g W).symm
  have img := setIntegral_mono_set gi (ae_of_all _ gn) (ae_of_all _ (fun _ h => inside h))
  have b : (r^n)⁻¹ ≤ (2:ℝ)^n := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr rp.le)
      ((inv_le_comm₀ rp (by norm_num)).mpr (by simpa [one_div] using r0)) _
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun z => g (z+w)) V rp,
    smul_eq_mul, Module.finrank_pi, Fintype.card_fin, tr]
  exact (mul_le_mul_of_nonneg_left img (by positivity)).trans
    (mul_le_mul_of_nonneg_right b (integral_nonneg gn))

end SpatialRDAttractor.StarPatch

end

/-! ### TraceHighStarSwap -/

section

open MeasureTheory Set
open scoped Pointwise
namespace SpatialRDAttractor.StarPatch

variable {n : ℕ} {U V : Set (Fin n → ℝ)}

open Function

theorem prodIntegrable {Y : Type*} [MetricSpace Y] [ProperSpace Y] [MeasureSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y]
    [IsFiniteMeasureOnCompacts (volume : Measure Y)] [SigmaFinite (volume : Measure Y)]
    {W : Set Y} {g : (Fin n → ℝ) → Y → ℝ}
    (ub : Bornology.IsBounded U) (wb : Bornology.IsBounded W)
    (cg : Continuous (uncurry g)) :
    Integrable (uncurry g) ((volume.restrict U).prod (volume.restrict W)) := by
  rw [Measure.prod_restrict]
  exact (cg.continuousOn.integrableOn_compact
    (ub.isCompact_closure.prod wb.isCompact_closure)).mono_set
    (Set.prod_mono subset_closure subset_closure)

theorem averagedChange {g : (Fin n → ℝ) → ℝ} (cg : Continuous g) (gn : ∀ x, 0 ≤ g x)
    (ub : Bornology.IsBounded U) (vb : Bornology.IsBounded V)
    (y : Fin n → ℝ) (star : ∀ x ∈ V, segment ℝ x y ⊆ U) :
    (∫ x in V, ∫ t in Ioc (0:ℝ) (1/2), g ((1-t) • x + t • y)) ≤
      (1/2:ℝ)*2^n * ∫ x in U, g x := by
  have gi : IntegrableOn g U :=
    (cg.continuousOn.integrableOn_compact ub.isCompact_closure).mono_set subset_closure
  let h := fun (x : Fin n → ℝ) (t : ℝ) => g ((1-t) • x + t • y)
  let W := Ioc (0:ℝ) (1/2)
  have wb : Bornology.IsBounded W := isCompact_Icc.isBounded.subset Ioc_subset_Icc_self
  have ch : Continuous (uncurry h) := by
    exact cg.comp (((continuous_const.sub continuous_snd).smul continuous_fst).add
      (continuous_snd.smul continuous_const))
  have i := prodIntegrable vb wb ch
  change (∫ x in V, ∫ t in W, h x t) ≤ _
  rw [integral_integral_swap i]
  calc
    _ ≤ ∫ _ in W, (2:ℝ)^n * ∫ x in U, g x := by
      apply setIntegral_mono_on i.integral_prod_right
        (integrableOn_const wb.measure_lt_top.ne) measurableSet_Ioc
      intro t ht
      have tp := ht.1
      have te := ht.2
      refine change gi gn (t • y) (r := 1-t) (by linarith) ?_
      intro x hx
      exact star x hx ⟨1-t,t,by linarith,tp.le,by ring,rfl⟩
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num),
        sub_zero,mul_assoc]

end SpatialRDAttractor.StarPatch

end

/-! ### TraceHighStarPair -/

section

open MeasureTheory Set
open scoped Pointwise
namespace SpatialRDAttractor.StarPatch

variable {n : ℕ} {U V : Set (Fin n → ℝ)}

open Function

noncomputable def jump (f : (Fin n → ℝ) → ℝ) (x y : Fin n → ℝ) :=
  (f x - f ((1/2:ℝ) • x + (1/2:ℝ) • y))^2

variable {f : (Fin n → ℝ) → ℝ} {W : Set (Fin n → ℝ)} {D : ℝ}

theorem jumpContinuous (hf : Continuous f) : Continuous (uncurry (jump f)) := by
  unfold uncurry jump
  fun_prop

theorem jumpInt (ub : Bornology.IsBounded U) (vb : Bornology.IsBounded V)
    (vo : IsOpen V) (y : Fin n → ℝ)
    (star : ∀ x ∈ V, segment ℝ x y ⊆ U) (hd : ∀ x ∈ V, dist y x ≤ D)
    (hf : ContDiff ℝ 1 f) :
    (∫ x in V, jump f x y) ≤
      (n:ℝ)*D^2 * ((1/2:ℝ)*2^n * ∫ x in U, energy f x) := by
  have cg := energy_continuous hf
  let h := fun (x : Fin n → ℝ) (t : ℝ) => energy f ((1-t) • x + t • y)
  let W := Ioc (0:ℝ) (1/2)
  have wb : Bornology.IsBounded W := isCompact_Icc.isBounded.subset Ioc_subset_Icc_self
  have ch : Continuous (uncurry h) := by
    exact cg.comp (((continuous_const.sub continuous_snd).smul continuous_fst).add
      (continuous_snd.smul continuous_const))
  have i := (prodIntegrable vb wb ch).integral_prod_left
  have j : Continuous (fun x => jump f x y) :=
    (jumpContinuous hf.continuous).comp (continuous_id.prodMk continuous_const)
  calc
    _ ≤ ∫ x in V, (n:ℝ)*D^2 * ∫ t in W, h x t := by
      apply setIntegral_mono_on
        ((j.continuousOn.integrableOn_compact vb.isCompact_closure).mono_set subset_closure)
        (i.const_mul _) vo.measurableSet
      exact fun x hx => halfEnergy hf x y (hd x hx)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (averagedChange cg (energy_nonneg f) ub vb y star) (by positivity)

theorem jumpPair (ub : Bornology.IsBounded U)
    (vb : Bornology.IsBounded V) (vo : IsOpen V)
    (wb : Bornology.IsBounded W) (wo : IsOpen W)
    (star : ∀ x ∈ V, ∀ y ∈ W, segment ℝ x y ⊆ U)
    (hd : ∀ y ∈ W, ∀ x ∈ V, dist y x ≤ D)
    (hf : ContDiff ℝ 1 f) :
    (∫ y in W, ∫ x in V, jump f x y) ≤
      volume.real W * ((n:ℝ)*D^2 * ((1/2:ℝ)*2^n * ∫ x in U, energy f x)) := by
  have i := (prodIntegrable vb wb (jumpContinuous hf.continuous)).integral_prod_right
  rw [← smul_eq_mul, ← setIntegral_const]
  apply setIntegral_mono_on i (integrableOn_const wb.measure_lt_top.ne) wo.measurableSet
  exact fun y hy => jumpInt ub vb vo y (fun x hx => star x hx y hy) (hd y hy) hf

end SpatialRDAttractor.StarPatch

end

/-! ### TraceHighStar -/

section

open MeasureTheory Set Function
namespace SpatialRDAttractor
open StarPatch

theorem starPoincare {n : ℕ} {U V : Set (Fin n → ℝ)}
    (ub : Bornology.IsBounded U) (uo : IsOpen U) (vo : IsOpen V) (sub : V ⊆ U)
    (star : ∀ x ∈ U, ∀ y ∈ V, segment ℝ x y ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 f →
      (∫ x in U, ∫ y in V, (f x - f y)^2) ≤
        C * (∫ x in U, ∑ i : Fin n, (fderiv ℝ f x (Pi.single i 1))^2) := by
  have vb := ub.subset sub
  obtain ⟨D,b⟩ := Metric.isBounded_iff.mp ub
  let c := (volume.real V + volume.real U) * ((n:ℝ)*D^2*2^n)
  have cn : 0 ≤ c := by unfold c; positivity
  refine ⟨c+1, by positivity, ?_⟩
  intro f hf
  have sx (y) (hy : y ∈ V) (x) (hx : x ∈ U) : segment ℝ y x ⊆ U := by
    rw [segment_symm]
    exact star x hx y hy
  have left := jumpPair ub ub uo vb vo star (fun _ hy _ hx => b (sub hy) hx) hf
  have right := jumpPair ub vb vo ub uo sx (fun _ hx _ hy => b hx (sub hy)) hf
  let q := fun x y => (f x - f y)^2
  let s := fun x y => jump f y x
  have hq : Continuous (uncurry q) :=
    ((hf.continuous.comp continuous_fst).sub (hf.continuous.comp continuous_snd)).pow 2
  have hs : Continuous (uncurry s) := (jumpContinuous hf.continuous).comp continuous_swap
  have i := prodIntegrable ub vb hq
  have l := prodIntegrable ub vb (jumpContinuous hf.continuous)
  have r := prodIntegrable ub vb hs
  have h (z) : uncurry q z ≤ 2 * uncurry (jump f) z + 2 * uncurry s z := by
    obtain ⟨x,y⟩ := z
    change (f x - f y)^2 ≤ 2*jump f x y + 2*jump f y x
    unfold jump
    rw [add_comm ((1/2:ℝ) • y)]
    nlinarith only [sq_nonneg (f x + f y - 2*f ((1/2:ℝ) • x + (1/2:ℝ) • y))]
  let I := ∫ x in U, energy f x
  have ip : 0 ≤ I := integral_nonneg (energy_nonneg f)
  have raw : (∫ z, uncurry q z ∂(volume.restrict U).prod (volume.restrict V)) ≤
      ∫ z, 2 * uncurry (jump f) z + 2 * uncurry s z ∂(volume.restrict U).prod (volume.restrict V) :=
    integral_mono i ((l.const_mul _).add (r.const_mul _)) h
  rw [integral_prod _ i, integral_add (l.const_mul _) (r.const_mul _),
    integral_const_mul, integral_const_mul, integral_prod_symm _ l, integral_prod _ r] at raw
  change (∫ x in U, ∫ y in V, (f x - f y)^2) ≤ (c+1)*I
  refine raw.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left left (by norm_num))
    (mul_le_mul_of_nonneg_left right (by norm_num))).trans ?_
  rw [add_mul c, one_mul]
  refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right ip)
  unfold c I
  ring

end SpatialRDAttractor

end

open MeasureTheory Set
namespace SpatialRDAttractor.Entry

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem shiftVariance {v : Ω → ℝ} (iv : Integrable v μ)
    (sq : Integrable (fun x => (v x)^2) μ) (a : ℝ) :
    Integrable (fun x => (v x-a)^2) μ ∧
    (∫ x, (v x-a)^2 ∂μ) = (∫ x, (v x)^2 ∂μ) - 2*a*(∫ x, v x ∂μ) + a^2 := by
  have e : (fun x => (v x-a)^2) = fun x => (v x)^2 - 2*a*v x + a^2 :=
    funext fun x => by ring
  have j := iv.const_mul (2*a)
  have t : Integrable (fun x => (v x)^2 - 2*a*v x) μ := sq.sub j
  have k : Integrable (fun _ : Ω => a^2) μ := integrable_const _
  rw [e]
  refine ⟨t.add k,?_⟩
  rw [integral_add t k,integral_sub sq j,integral_const_mul,integral_const,probReal_univ,one_smul]

/-- On a connected domain covered by finitely many open patches, each
star-shaped with respect to an open core, a common Poincaré constant
works for all continuously differentiable ambient functions. -/
theorem window_poincare {n : ℕ} {U : Set (Fin n → ℝ)}
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (cover : ∃ (m : ℕ) (s V : Fin m → Set (Fin n → ℝ)), U = (⋃ i, s i) ∧
      ∀ i, IsOpen (s i) ∧ s i ⊆ U ∧ IsOpen (V i) ∧ (V i).Nonempty ∧ V i ⊆ s i ∧
      ∀ x ∈ s i, ∀ y ∈ V i, segment ℝ x y ⊆ s i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 F →
      (∫ x, (F x - ∫ y, F y ∂domainMeasure U)^2 ∂domainMeasure U) ≤
        C * ∫ x, ∑ k, coordGradient F x k ^ 2 ∂domainMeasure U := by
  obtain ⟨m,s,V,cover,t⟩ := cover
  have pair (i : Fin m) : ∃ C ≥ (0:ℝ), PatchBound U (s i) (V i) C := by
    obtain ⟨so,su,vo,vn,vs,seg⟩ := t i
    exact patchBound_of_pairs bd su vo vn vs (starPoincare (bd.subset su) so vo vs seg)
  have ne (i : Fin m) : (s i).Nonempty := by
    obtain ⟨_,_,_,hn,sub,_⟩ := t i
    exact hn.mono sub
  obtain ⟨C,cp,h⟩ := patchBound_global bd conn cover (fun i => (t i).1) ne pair
  refine ⟨C,cp,?_⟩
  intro F hF
  obtain ⟨a,ha⟩ := h F hF
  let _ := domainProbability op bd conn.1
  have integ {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) : Integrable g (domainMeasure U) :=
    (boundedIntegrable bd hg).integrable.smul_measure
      (ENNReal.inv_ne_top.mpr (op.measure_pos volume conn.1).ne')
  have shift := shiftVariance (integ hF.continuous) (integ (hF.continuous.pow 2))
  refine le_trans ?_ (normalizeDomain (g := fun x => ∑ k, coordGradient F x k ^ 2) ha)
  rw [(shift _).2, (shift a).2]
  linarith only [sq_nonneg ((∫ x, F x ∂domainMeasure U) - a)]

end SpatialRDAttractor.Entry
