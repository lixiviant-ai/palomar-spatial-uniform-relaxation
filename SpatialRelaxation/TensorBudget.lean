module

public import SpatialRelaxation.TensorDissipation
public import SpatialRelaxation.TensorScheme
public import SpatialRelaxation.EulerBudget

@[expose] public section
open MeasureTheory Set Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S : Type*} [Fintype S]
    {q : S → ℝ} {lo hi M : ℝ} {C : TensorSlab U S lo hi M} {τ r : ℝ} {v w : EulerProfile U S}
    {Φ : (S → ℝ) → ℝ → S → ℝ} {g : S → neumannForm U}

theorem TensorPair.loss_nonneg (pair : TensorPair C τ Φ v w g)
    (lp : 0 < lo) (tp : 0 < τ) (rp : 0 < r) :
    0 ≤ eulerLoss (fun _ => lo) τ r Φ v w g := by
  refine Finset.sum_nonneg fun i _ => add_nonneg (integral_nonneg fun _ => sq_nonneg _)
    (mul_nonneg (mul_pos tp lp).le (eulerCost_nonneg _ rp ?_))
  obtain ⟨_,b⟩ := w.box
  rw [pair.1] at b
  exact b.mono fun _ h => (h i).1

theorem TensorPair.bound [IsFiniteMeasure (domainMeasure U)]
    (pair : TensorPair C τ Φ v w g) (hq : ∀ i, 0 < q i)
    (lp : 0 < lo) (tp : 0 < τ) (rp : 0 < r)
    (ct : Continuous (fun m => Φ m τ))
    (law : ∀ z, (∀ i, 0 ≤ z i) → (∀ i, 0 ≤ Φ z τ i) ∧ entropy q (Φ z τ) ≤ entropy q z) :
    w.energy q + eulerLoss (fun _ => lo) τ r Φ v w g ≤ v.energy q := by
  obtain ⟨p,hp,le⟩ := v.react hq ct law
  refine le_trans ?_ le
  rw [(w.parts hq).2,(p.parts hq).2,eulerLoss,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨f,eq,e⟩ := pair.2 i
  have ef : f =ᵐ[domainMeasure U] fun x => p.val x i := by rw [hp]; exact eq
  obtain ⟨B,b⟩ := w.box
  let K := max p.box.choose B
  have bf : ∀ᵐ x ∂domainMeasure U, f x ∈ Icc (0:ℝ) K := by
    filter_upwards [ef,p.box.choose_spec] with x hx h
    rw [hx]
    exact ⟨(h i).1,(h i).2.trans (le_max_left _ _)⟩
  have bu : ∀ᵐ x ∂domainMeasure U, formInclusion U (g i) x ∈ Icc (0:ℝ) K := by
    rw [pair.1] at b
    exact b.mono fun _ h => ⟨(h i).1,(h i).2.trans (le_max_right _ _)⟩
  have diss := C.dissipation e tp.le lp rp (hq i) bf bu
  have er : (∫ x, rel (q i) (f x) ∂domainMeasure U) =
      ∫ x, rel (q i) (p.val x i) ∂domainMeasure U := by
    apply integral_congr_ae
    filter_upwards [ef] with x hx
    rw [hx]
  have ej : (∫ x, (√(f x)-√(formInclusion U (g i) x))^2 ∂domainMeasure U) =
      ∫ x, (√(Φ (v.val x) τ i)-√(formInclusion U (g i) x))^2 ∂domainMeasure U := by
    apply integral_congr_ae
    filter_upwards [eq] with x hx
    rw [hx]
  rw [er,ej,add_assoc] at diss
  rw [pair.1]
  exact diss

variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q : S → ℝ} {lo hi M : ℝ} {u : (Fin n → ℝ) → S → ℝ}

/-- Every finite horizon has the same budget, even as the mesh, the
initial truncation and the denominator floor vary independently. -/
theorem tensor_budget (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hq : N.Balanced q) (lp : 0 < lo)
    (mu : Measurable u) (nn : ∀ᵐ x ∂domainMeasure U, ∀ i, 0 ≤ u x i)
    (fin : Integrable (fun x => entropy q (u x)) (domainMeasure U)) :
    ∃ Φ : (S → ℝ) → ℝ → S → ℝ,
      (∀ t : ℝ, 0 ≤ t → Continuous (fun m => Φ m t)) ∧
      (∀ m : S → ℝ, (∀ i, 0 ≤ m i) → Φ m 0 = m ∧ Continuous (Φ m) ∧
        (∀ t ≥ (0:ℝ), ∀ i, 0 ≤ Φ m t i) ∧
        (∀ t ≥ (0:ℝ), HasDerivAt (Φ m) (N.field (Φ m t)) t) ∧
        ∀ t ≥ (0:ℝ), entropy q (Φ m t) ≤ entropy q m) ∧
      ∀ τ : ℝ, 0 < τ → ∀ (C : ℕ → TensorSlab U S lo hi M) (m : ℕ),
        ∃ (w : ℕ → EulerProfile U S) (g : ℕ → S → neumannForm U),
          w 0 = euler_truncate hq.1 mu nn m ∧
          (∀ j : ℕ, TensorPair (C j) τ Φ (w j) (w (j+1)) (g j)) ∧
          ∀ r : ℝ, 0 < r → ∀ k : ℕ,
            (w k).energy q +
              ∑ j ∈ Finset.range k, eulerLoss (fun _ => lo) τ r Φ (w j) (w (j+1)) (g j) ≤
            ∫ x, entropy q (u x) ∂domainMeasure U := by
  let _ := domainProbability op bd ne
  obtain ⟨Φ,ct,law,steps⟩ := tensor_scheme (hi := hi) (M := M) op bd ne hq lp
  refine ⟨Φ,ct,law,?_⟩
  intro τ tp C m
  obtain ⟨w,g,init,pair⟩ := steps τ tp C (euler_truncate hq.1 mu nn m)
  refine ⟨w,g,init,pair,?_⟩
  intro r rp k
  induction k with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty,add_zero,init]
    exact (euler_truncate_entropy hq.1 mu nn fin m).2.2
  | succ k ih =>
    have step := (pair k).bound hq.1 lp tp rp (ct τ tp.le) fun z hz =>
      ⟨(law z hz).2.2.1 τ tp.le,(law z hz).2.2.2.2 τ tp.le⟩
    rw [Finset.sum_range_succ,add_comm (∑ j ∈ Finset.range k, _),← add_assoc]
    exact (add_le_add step le_rfl).trans ih

end SpatialRDAttractor.Entry

