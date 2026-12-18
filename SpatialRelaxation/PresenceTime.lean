module

public import SpatialRelaxation.PresenceRestart
public import SpatialRelaxation.PresenceSlice

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {lo hi : ℝ}

variable {μ : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    {A : ℝ → (Fin n → ℝ) → S → Fin n → Fin n → ℝ}
    {b : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    {u₀ : (Fin n → ℝ) → S → ℝ} {u : ℝ → (Fin n → ℝ) → S → ℝ}
    {p : ℝ → (Fin n → ℝ) → Fin n → S → ℝ}

/-- Exhaust the positive time axis using regular right endpoints. -/
theorem regular_exhaustion {R : Set ℝ} (full : ∀ᵐ t : ℝ, 0 ≤ t → t ∈ R)
    {P : ℝ → Prop} (h : ∀ t ∈ R, 0 < t → ∀ᵐ r ∂volume.restrict (Ioc 0 t), P r) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), P r := by
  have big (j : ℕ) : ∃ t : ℝ, j < t ∧ t ∈ R := by
    have hp : volume (Ioo (j:ℝ) (j+1)) ≠ 0 :=
      ((Measure.measure_Ioo_pos volume).mpr (lt_add_one _)).ne'
    obtain ⟨t,ht,hr⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp (ae_restrict_of_ae full)
    exact ⟨t,ht.1,hr ((Nat.cast_nonneg j).trans ht.1.le)⟩
  choose T gt mem using big
  have a := ae_all_iff.mpr fun j =>
    (ae_restrict_iff' measurableSet_Ioc).mp (h (T j) (mem j) ((Nat.cast_nonneg j).trans_lt (gt j)))
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [a] with r hr hpos
  obtain ⟨j,hj⟩ := exists_nat_gt r
  exact hr j ⟨hpos,(hj.trans (gt j)).le⟩

/-- The energy of the spatial cutoff vanishes along a subsequence on
almost every time slice. A majorant avoids choosing pointwise representatives
for the weak gradients of the composed tests. -/
def VanishingGradients (μ : Measure (Fin n → ℝ)) (f : ℕ → (S → ℝ) → ℝ)
    (v : (Fin n → ℝ) → S → ℝ) (p : (Fin n → ℝ) → Fin n → S → ℝ) : Prop :=
  ∃ (s : ℕ → ℕ) (g : ℕ → (Fin n → ℝ) → ℝ), StrictMono s ∧
    (∀ j, Integrable (g j) μ) ∧
    (∀ j, ∀ᵐ x ∂μ, shellFirst (f (s j)) (v x) (gradient (v x) (p x)) ≤ g j x) ∧
    Tendsto (fun j => ∫ x, g j x ∂μ) atTop (𝓝 0)

theorem AverageData.presenceTime (h : AverageData μ N A b u₀ u p lo hi)
    (w : PresenceFamily N n hi i) (hlo : 0 < lo)
    (mi : Measurable u₀) (ini : ∀ᵐ x ∂μ, ∀ k, 0 ≤ u₀ x k)
    (nn : ∀ᵐ t, 0 ≤ t → ∀ᵐ x ∂μ, ∀ k, 0 ≤ u t x k) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      presenceMean μ u₀ i ≤ presenceMean μ (u r) i ∧
      (∀ᵐ x ∂μ, u r x i = 0 → N.production (u r x) i = 0) ∧
      VanishingGradients μ w.f (u r) (p r) := by
  obtain ⟨R,base,full,restart⟩ := h.presenceRestart w hlo mi ini nn
  apply regular_exhaustion full
  intro t ht tp
  obtain ⟨_,absent,g,hg,hn,hb,_,s,hs,summ⟩ := restart 0 base t ht tp.le
  have ha := ae_all_iff.mpr fun j => Measure.ae_ae_of_ae_prod (hb (s j))
  filter_upwards [ae_restrict_of_ae full,ae_restrict_mem measurableSet_Ioc,
    Measure.ae_ae_of_ae_prod absent,ha,presence_slice hg hn summ] with r hr mem hzero bound sl
  refine ⟨?_,hzero,s,fun j x => g (s j) (r,x),hs,fun j => sl.2 (s j),bound,sl.1⟩
  simpa [traceAt,mem.1.ne'] using (restart 0 base r (hr mem.1.le) mem.1.le).1

end SpatialRDAttractor.Entry


