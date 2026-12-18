module

public import SpatialRelaxation.NeumannStep

@[expose] public section
open MeasureTheory Set Filter Real
namespace SpatialRDAttractor.Entry

theorem regular_grid {P : ℝ → Prop} (full : ∀ᵐ t : ℝ, 0 < t → P t) :
    ∀ᵐ a : ℝ, 0 < a → ∀ m : ℕ, P (a+m) := by
  filter_upwards [ae_all_iff.mpr (fun m : ℕ =>
    (measurePreserving_add_right volume (m:ℝ)).quasiMeasurePreserving.ae full)] with a ha ap m
  exact ha m (show 0 < a + (m:ℝ) by positivity)

variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi r l : ℝ}

theorem entropy_grid
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi)
    (hd : ∀ i, lo ≤ d i) (lp : 0 < l) (lr : l < r) (b : NeumannBasis U)
    (s : Finset b.ι) (hz : b.zero ∈ s)
    (high : ∀ j ∉ s, ∀ i, r ≤ b.μ j * d i)
    (M : b.ι → ℝ) (mp : ∀ j, 0 < M j) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < K ∧ ∀ B : ℝ, 0 ≤ B → ∀ f : SpatialFlow S n,
    f.Admitted U N q lo hi B → f.A = (fun _ _ => spatialDiagonal n d) →
    ∀ y : b.ι → ModePath S, (∀ j, ∀ᵐ t : ℝ, 0 < t → CoefficientControl N b j q (M j) (f.u t) ((y j).value t)) →
    ∀ᵐ a : ℝ, 0 < a → f.energy U q a ≤ δ →
      let H := fun m : ℕ => f.energy U q (a+m)
      (∀ m, 0 ≤ H m) ∧ Antitone H ∧
      ∀ (m : ℕ) (Y : ℝ), (∀ v ∈ Ioc (a+m) (a+m+1), (∑ j ∈ s, ∑ i, (y j).value v i^2) ≤ Y^2) →
        H (m+1) ≤ exp (-2*l)*H m + K*Y^2 := by
  obtain ⟨δ,K,dp,du,kp,law⟩ := entropy_step op bd ne lip hq hl hh hd lp lr b s hz high M mp
  refine ⟨δ,K,dp,du,kp,?_⟩
  intro B hb f h ha y ctl
  obtain ⟨R,reg,step⟩ := law B hb f h ha y ctl
  filter_upwards [regular_grid reg.full] with a grid ap small
  have ar : a ∈ R := by simpa using grid ap 0
  refine ⟨fun m => integral_nonneg_of_ae ((reg.nn _ (grid ap m)).mono fun _ hx =>
    Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i)),?_,?_⟩
  · intro i j ij
    exact reg.anti (grid ap i) (grid ap j) (by gcongr)
  intro m Y bound
  have tr : a+m+1 ∈ R := by simpa [Nat.cast_add,← add_assoc] using grid ap (m+1)
  have e : f.traceEnergy U q (a+m) = f.energy U q (a+m) :=
    ite_eq_right (by positivity : (a+(m:ℝ)) ≠ 0)
  have sm := (reg.anti ar (grid ap m) (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans small
  have w := step _ (mem_insert_of_mem _ (grid ap m)) tr (e.le.trans sm) Y bound
  rw [e] at w
  simpa only [Nat.cast_add,Nat.cast_one,← add_assoc] using w

end SpatialRDAttractor.Entry

