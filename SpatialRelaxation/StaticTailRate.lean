module

public import SpatialRelaxation.StaticTailCompare
public import SpatialRelaxation.TensorRateInterval
public import SpatialRelaxation.DetailedMinimum

@[expose] public section
open MeasureTheory Set Filter Real
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)} {S E : Type*} [Fintype S] [Fintype E]
    {N : Network S E} {q d : S → ℝ} {lo hi l : ℝ}

/-- The exact static exponent controls every regular interval starting
at small entropy. In the tensor case the static quotient uses the common
ellipticity floor. Both cases permit transport. -/
theorem static_tail_rate [Nonempty S] (hn : 0 < n)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (conn : IsConnected U)
    (lip : LipschitzBoundary U) (hq : N.Balanced q)
    (hl : 0 < lo) (hh : 0 < hi) (hd : ∀ i, lo ≤ d i)
    (lp : 0 < l) (sq : StaticQuotient U N q d l) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ B : ℝ, 0 ≤ B → ∀ f : SpatialFlow S n,
    f.Admitted U N q lo hi B → (f.A = (fun _ _ => spatialDiagonal n d) ∨ d = (fun _ => lo)) →
    ∃ R : Set ℝ, f.EnergyTimes U N q B R ∧
      ∀ a ∈ R, ∀ t ∈ R, a ≤ t → f.energy U q a ≤ δ →
        exp (l*t)*f.energy U q t ≤ M*exp (l*a) := by
  let _ := domainProbability op bd conn.nonempty
  obtain ⟨b,j,r,C,jp,first,_,cp,_,_,hit,est⟩ :=
    static_entropy_lower hn op bd conn lip hq hl hd
  have lr : l ≤ r := by
    obtain ⟨b',j',r',jp',first',rp,mean,ray,_,quo⟩ := static_quotient hn op bd conn lip hq hl hd
    rw [first_frequency_eq jp' first' jp first] at ray
    apply (sq.le quo rp).trans
    obtain ⟨x,unit,hit'⟩ := hit
    rcases hit' with ⟨hx,e⟩|e
    · simpa only [unit,mul_one,e] using mean x hx
    simpa only [unit,mul_one,e] using ray x
  obtain ⟨δ,M,dp,mp,_,compare⟩ := static_tail_compare (n := n) lp cp
  refine ⟨δ,M,dp,mp,?_⟩
  intro B hb f h ha
  obtain ⟨R,reg,step⟩ : ∃ R, f.EnergyTimes U N q B R ∧
      ∀ a ∈ R, ∀ t ∈ R, a ≤ t → ENNReal.ofReal (f.energy U q t) +
        (∫⁻ s in Ioc a t, sliceLoss U N q d (f.u s) (f.p s)) ≤
          ENNReal.ofReal (f.energy U q a) := by
    rcases ha with ha|e
    · obtain ⟨R,reg,_,law⟩ := h.intervalEntropy op bd conn.nonempty hq hh hb ha
      exact ⟨R,reg,law⟩
    rw [e]
    obtain ⟨R,reg,_,law⟩ := h.tensor_interval op bd conn.nonempty hq hh hb
    exact ⟨R,reg,law⟩
  have nn (s) (sr : s ∈ R) : 0 ≤ f.energy U q s :=
    integral_nonneg_of_ae ((reg.nn _ sr).mono fun _ hx =>
      Finset.sum_nonneg fun i _ => rel_nonneg (hx i) (hq.1 i))
  refine ⟨R,reg,compare _ R (h.energy_measurable hq) reg.full reg.positive nn reg.anti ?_⟩
  intro a ar t tr at' small
  have ap := reg.positive a ar
  have ie := h.energy_interval op bd conn.nonempty hq reg (t := t) ap.le
  have ip : IntegrableOn (fun s => f.energy U q s^rootOrder n) (Ioc a t) volume := by
    have one : IntegrableOn (fun _ => (1:ℝ)) (Ioc a t) volume := integrable_const _
    refine one.mono' ((h.energy_measurable hq).pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae reg.full] with s hs rs
    have sr := rs (ap.trans hs.1)
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (nn _ sr) _)]
    exact Real.rpow_le_one (nn _ sr) ((reg.anti ar sr hs.1.le).trans small)
      (by linarith [(rootOrder_bounds n).1])
  refine interval_lower (nn _ ar) (step a ar t tr at') ((ie.const_mul l).sub (ip.const_mul C)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae reg.full,
    ae_restrict_of_ae ((ae_restrict_iff' measurableSet_Ioi).mp h.grad)] with s hs rs gs
  have sp := ap.trans hs.1
  have sr := rs sp
  exact (ENNReal.ofReal_le_ofReal (sub_le_sub (mul_le_mul_of_nonneg_right lr (nn _ sr))
    le_rfl)).trans (est _ _ (reg.nn _ sr) (gs sp) (reg.fin _ sr) (reg.cls _ sr)
      ((reg.anti ar sr hs.1.le).trans small))

end SpatialRDAttractor.Entry
