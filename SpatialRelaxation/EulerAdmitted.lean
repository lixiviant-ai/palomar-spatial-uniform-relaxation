module

public import SpatialRelaxation.EulerScalarBalance
public import SpatialRelaxation.NeumannEvolution
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

@[expose] public section
open MeasureTheory Set Real Filter
namespace SpatialRDAttractor.Entry

theorem euler_average {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {lo hi : ℝ} {q d : S → ℝ} {u : (Fin n → ℝ) → S → ℝ}
    {v : ℝ × (Fin n → ℝ) → S → ℝ} {g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ}
    (op : IsOpen U) (bd : Bornology.IsBounded U) (lp : 0 < lo) (lh : lo ≤ hi)
    (hd : ∀ i, lo ≤ d i) (db : ∀ i, d i ≤ hi)
    (_mu : Measurable u) (_nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (_fin : Integrable (fun x => entropy q (u x)) (domainMeasure U))
    (mv : Measurable v) (nv : ∀ z i, 0 ≤ v z i) (mg : ∀ i, Measurable (g i))
    (grad : ∀ i, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), SobolevGradient (domainMeasure U)
      (fun x => √(v (t,x) i)) (fun x k => g i (t,x) k))
    (est : let H := ∫ x, entropy q (u x) ∂domainMeasure U
      ∀ m : ℕ, Integrable (fun z => entropy q (v z)) (cylMeasure U m) ∧
        (∫ z, entropy q (v z) ∂cylMeasure U m) ≤ (∫ _t in Ico (0:ℝ) m, H) ∧
        ∀ i, MemLp (fun z => √(v z i)) 2 (cylMeasure U m) ∧
          ∀ k, MemLp (fun z => g i z k) 2 (cylMeasure U m) ∧
            (∫ z, (g i z k)^2 ∂cylMeasure U m) ≤ H/(4*d i))
    (weak : WeakIdentity (domainMeasure U) N (fun _ _ => spatialDiagonal n d) 0 u
      (fun t x => v (t,x)) (fun t x k i => g i (t,x) k)) :
    ∃ u' p, AverageData (domainMeasure U) N (fun _ _ => spatialDiagonal n d) 0 u u' p lo hi ∧
      (∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u' t x i) ∧
      RootGradientLaw (SobolevGradient (domainMeasure U)) u' p := by
  let p := fun (z : ℝ × (Fin n → ℝ)) k i => g i z k
  have mp : Measurable p := Measurable.of_eval fun k =>
    Measurable.of_eval fun i => (measurable_pi_apply k).comp (mg i)
  refine ⟨fun t x => v (t,x),fun t x => p (t,x),⟨weak,⟨U,bd,domainSupport op⟩,mv,mp,measurable_const,fun _ _ =>
    ae_of_all _ fun _ => elliptic_diagonal n lp lh (fun i => ⟨hd i,db i⟩),?_⟩,
    ae_of_all _ fun t _ => ae_of_all _ fun x => nv (t,x),?_⟩
  · intro T _
    obtain ⟨m,hm⟩ := exists_nat_gt T
    have pm : MemLp p 2 (cylMeasure U m) :=
      MemLp.of_eval fun k => MemLp.of_eval fun i => (((est m).2.2 i).2 k).1
    have sub : Ioc (0:ℝ) T ⊆ Ico (0:ℝ) (m:ℝ) := fun _ hx => ⟨hx.1.le,hx.2.trans_lt hm⟩
    have ip := (memLp_two_iff_integrable_sq_norm pm.aestronglyMeasurable).mp pm
    exact ip.mono_measure (Measure.prod_mono (Measure.restrict_mono sub le_rfl) le_rfl)
  exact ae_mono (Measure.restrict_mono Ioi_subset_Ici_self le_rfl) (ae_all_iff.mpr grad)

theorem euler_admitted {n : ℕ} {U : Set (Fin n → ℝ)} [IsProbabilityMeasure (domainMeasure U)]
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {lo hi B : ℝ} {q d : S → ℝ} {u : (Fin n → ℝ) → S → ℝ}
    {v : ℝ × (Fin n → ℝ) → S → ℝ} {g : S → ℝ × (Fin n → ℝ) → Fin n → ℝ}
    (op : IsOpen U) (bd : Bornology.IsBounded U) (lp : 0 < lo) (lh : lo ≤ hi)
    (hd : ∀ i, lo ≤ d i) (db : ∀ i, d i ≤ hi)
    (mu : Measurable u) (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (fin : Integrable (fun x => entropy q (u x)) (domainMeasure U))
    (initial_bound : (∫ x, entropy q (u x) ∂domainMeasure U) ≤ B)
    (cls : N.SameClass (fun i => ∫ x, u x i ∂domainMeasure U) q)
    (mv : Measurable v) (nv : ∀ z i, 0 ≤ v z i) (mg : ∀ i, Measurable (g i))
    (grad : ∀ i, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), SobolevGradient (domainMeasure U)
      (fun x => √(v (t,x) i)) (fun x k => g i (t,x) k))
    (est : let H := ∫ x, entropy q (u x) ∂domainMeasure U
      ∀ m : ℕ, Integrable (fun z => entropy q (v z)) (cylMeasure U m) ∧
        (∫ z, entropy q (v z) ∂cylMeasure U m) ≤ (∫ _t in Ico (0:ℝ) m, H) ∧
        ∀ i, MemLp (fun z => √(v z i)) 2 (cylMeasure U m) ∧
          ∀ k, MemLp (fun z => g i z k) 2 (cylMeasure U m) ∧
            (∫ z, (g i z k)^2 ∂cylMeasure U m) ≤ H/(4*d i))
    (weak : WeakIdentity (domainMeasure U) N (fun _ _ => spatialDiagonal n d) 0 u
      (fun t x => v (t,x)) (fun t x k i => g i (t,x) k)) :
    ∃ f : SpatialFlow S n, f.initial = u ∧ f.Admitted U N q lo hi B ∧
      f.b = 0 ∧ f.A = (fun _ _ => spatialDiagonal n d) := by
  obtain ⟨u',p,data,nn',grad'⟩ := euler_average op bd lp lh hd db mu nn fin mv nv mg grad est weak
  exact ⟨⟨fun _ _ => spatialDiagonal n d,0,u,u',p⟩,rfl,
    ⟨data,mu,nn,fin,nn',grad',initial_bound,cls⟩,rfl,rfl⟩

end SpatialRDAttractor.Entry
