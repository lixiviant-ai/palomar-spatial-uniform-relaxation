module

public import SpatialRelaxation.PresenceFamily
public import SpatialRelaxation.PresenceGradient
public import SpatialRelaxation.PresenceIntegral

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {lo hi : ℝ}

namespace PresenceFamily
variable (w : PresenceFamily N n hi i)

noncomputable def allowance (j : ℕ) :=
  w.M j / logLevel (w.K j) (w.δ j) + 2 * (w.D / w.H j)

noncomputable def multiplier (lo : ℝ) (j : ℕ) :=
  (3 + 2 / (lo * logLevel (w.K j) (w.δ j)) * (2 * (1 + (n:ℝ)^2 * hi^2))) *
    (w.C * (log (w.H j) / w.H j))

noncomputable def corrected (lo : ℝ) (j : ℕ) (z : S → ℝ) (p : Fin n → S → ℝ)
    (A : S → Fin n → Fin n → ℝ) :=
  rate N (w.g j) z p A + w.allowance j + w.multiplier lo j * ‖p‖^2

theorem limits (z : S → ℝ) (hz : ∀ k, 0 ≤ z k) :
    Tendsto (fun j => w.f j z) atTop (𝓝 (if 0 < z i then 1 else 0)) ∧
    Tendsto (fun j => w.g j z) atTop (𝓝 (if 0 < z i then 1 else 0)) := by
  constructor
  · apply (w.lim z hz).congr'
    filter_upwards [w.exhaust z hz] with j hj
    rw [(w.agree j z hz).1.eq_of_nhds,hj,one_mul]
  apply (w.lim z hz).congr'
  filter_upwards [w.exhaust z hz] with j hj
  rw [(w.agree j z hz).2.1.eq_of_nhds,hj,one_pow,one_mul]

theorem lower (j : ℕ) {z : S → ℝ} (hz : ∀ k, 0 ≤ z k) (p : Fin n → S → ℝ)
    {A : S → Fin n → Fin n → ℝ} (ha : Elliptic lo hi A) :
    0 ≤ w.corrected lo j z p A ∧
    (z i = 0 → w.X j z = 1 → N.production z i ≤
      1 / ((j:ℝ)+1) * w.corrected lo j z p A) ∧
    shellFirst (w.f j) z (gradient z p) ≤
      2 * (w.C * (log (w.H j) / w.H j) * ‖p‖^2) +
      4 / (lo * logLevel (w.K j) (w.δ j)) * w.corrected lo j z p A := by
  obtain ⟨hx,box,hc⟩ := w.box j z hz
  obtain ⟨ef,eg,_⟩ := w.agree j z hz
  obtain ⟨hb,hr⟩ := w.shell j ha hz p
  have hm := zero_le_one.trans (w.mpos j)
  have hD := div_nonneg w.dpos.le (w.pos j).le
  have hp := N.production_nonneg hz i
  have hl := logLevel_pos (w.kpos j) (w.d j)
  have b := presence_debit ha (w.kpos j) (w.d j) (hz i) (w.smoothX j) (w.sg j)
    eg hx box hm hc hD hr hb
  have cost : w.X j z ^ 2 * N.production z i /
      (logLevel (w.K j) (w.δ j) * (z i + w.δ j)) ≤ w.corrected lo j z p A := by
    refine le_trans (le_add_of_nonneg_right (mul_nonneg
      (mul_nonneg (div_nonneg (mul_pos ha.positive hl).le (by norm_num)) (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (b.trans ?_)
    unfold corrected allowance multiplier
    exact le_of_eq (by ring)
  have nn := (div_nonneg (mul_nonneg (sq_nonneg _) hp)
    (mul_pos hl (add_pos_of_nonneg_of_pos (hz i) (w.d j))).le).trans cost
  refine ⟨nn,?_,?_⟩
  · intro hzero hX
    rw [hzero,zero_add,hX,one_pow,one_mul,mul_comm (logLevel _ _)] at cost
    exact ((div_le_iff₀ (mul_pos (w.d j) hl)).mp cost).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (w.small j) nn)
  · have h := presence_gradient_rate ha (w.kpos j) (w.d j) hz (w.smoothX j) (w.sf j)
      (w.sg j) ef eg hx box hm hc hD hr hb
    refine h.trans (le_of_eq ?_)
    unfold corrected allowance multiplier
    ring

end PresenceFamily
end SpatialRDAttractor.Entry
