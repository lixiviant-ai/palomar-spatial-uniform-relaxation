module

public import SpatialRelaxation.SelectorOuter

/- Adapted from Spatial.Parts 16–17 of spatial-global-attractor (Apache-2.0).
Here the rate plan only needs an upper bound in the tube. -/
@[expose] public section

/-! ### ChartBridgeOfferBox (Part15) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Correction

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M L q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)


def PatchData.OfferBox (R : ℝ) : Prop :=
  1 ≤ R ∧
  (∀ a i, 1 ≤ R*(d.template e kp big pp a).B i ∧ 1 ≤ R*(d.template e kp big pp a).P i) ∧
  (∀ k : F, ∀ x ∈ U, ∀ i : k.val, 0 < N.groupWeight A k.val (p k) (r k) x i ∧
    1 ≤ R * N.groupWeight A k.val (p k) (r k) x i) ∧
  (∀ k : F, ∀ i ∈ N.capableRow A F k, ∀ x ∈ U, 1 ≤ R*N.faceYield A F x M m i k)

theorem PatchData.offerBoxLate {Y : A → F → ℕ}
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (pk : ∀ k : F, N.Picks A k.val (p k))
    (compact : IsCompact U) (pos : ∀ x ∈ U, ∀ i, i ∉ A → 0 < x i)
    (ub : ∀ x ∈ U, ∀ i, i ∉ A → x i ≤ M i)
    (mp : ∀ i, i ∉ A → 0 < M i) :
    ∀ᶠ R in atTop, d.OfferBox e p r kp big pp R := by
  classical
  obtain ⟨H,_,t⟩ := uniformShare fam p pk r compact pos
  have a : ∀ᶠ R in atTop, ∀ b i, 1 ≤ R*(d.template e kp big pp b).B i ∧
      1 ≤ R*(d.template e kp big pp b).P i := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun i => ?_
    let T := d.template e kp big pp b
    filter_upwards [eventually_ge_atTop (1/T.B i),eventually_ge_atTop (1/T.P i)] with R l z
    exact ⟨(div_le_iff₀ ((T.kp i).trans_lt (T.big i))).mp l,(div_le_iff₀ (T.pp i)).mp z⟩
  have b : ∀ᶠ R in atTop, ∀ k : F, ∀ i : S, i ∈ N.capableRow A F k →
      ∀ x ∈ U, 1 ≤ R*N.faceYield A F x M m i k := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun i => ?_
    by_cases z : i ∈ N.capableRow A F k
    · obtain ⟨hi,v⟩ := Finset.mem_filter.mp z
      obtain ⟨δ,dp,l⟩ := yieldFloor c compact pos ub mp hi v
      filter_upwards [eventually_ge_atTop (1/δ)] with R low
      intro _ x h
      exact ((div_le_iff₀ dp).mp low).trans (mul_le_mul_of_nonneg_left (l x h m)
        ((div_nonneg zero_le_one dp.le).trans low))
    exact Eventually.of_forall fun _ h => (z h).elim
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop H,a,b] with R rp rh v y
  refine ⟨rp,v,?_,y⟩
  intro k x hx i
  obtain ⟨q,_,l⟩ := t k x hx i
  exact ⟨q,l.trans (mul_le_mul_of_nonneg_right rh q.le)⟩

theorem PatchData.lightLate :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (a : Fin n → β) (t : ℝ), 0 < t → t ≤ ε →
    let T := d.template e kp big pp a
    ∀ w, w ≤ T.w →
      (∑ i, w i*(T.K i*(2*t))) ≤ 1 ∧ (∑ i, w i*T.P i*(2*t)) ≤ 1/2 := by
  refine eventually_all.mpr fun a => ?_
  let T := d.template e kp big pp a
  have h : Continuous (fun x : ℝ => ∑ i, T.w i*(T.K i*(2*x))) := by fun_prop
  have f : Continuous (fun x : ℝ => ∑ i, T.w i*T.P i*(2*x)) := by fun_prop
  filter_upwards [h.continuousWithinAt.eventually (gt_mem_nhds
    (show (∑ i, T.w i*(T.K i*(2*(0:ℝ)))) < 1 by simp)), f.continuousWithinAt.eventually
    (gt_mem_nhds (show (∑ i, T.w i*T.P i*(2*(0:ℝ))) < 1/2 by norm_num))]
    with ε hp fp
  intro t tp tu T' w wu
  have z := mul_le_mul_of_nonneg_left tu (by norm_num : (0:ℝ) ≤ 2)
  constructor
  · refine (Finset.sum_le_sum fun i _ => ?_).trans hp.le
    exact mul_le_mul (wu i) (mul_le_mul_of_nonneg_left z (T.kp i))
      (mul_nonneg (T.kp i) (by positivity)) (T.wp i)
  refine (Finset.sum_le_sum fun i _ => ?_).trans fp.le
  exact mul_le_mul (mul_le_mul_of_nonneg_right (wu i) (T.pp i).le) z (by positivity)
    (mul_nonneg (T.wp i) (T.pp i).le)

end SpatialBarrier.Network

end


/-! ### ChartBridgeOfferFloor (Part15) -/


section

open Real MeasureTheory Set Filter Topology
open scoped NNReal
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] {G : (Fin n → ℝ) → ℝ}
    {L D H M a t d p : ℝ}

theorem countFloor (r : ι → ℝ≥0) (light : (∑ i, (r i : ℝ)) ≤ 1/2)
    {f : (ι → ℕ) → ℝ} (hp : ∀ m, f m ∈ Icc 0 H) :
    (1/2:ℝ)*f 0 ≤ ∫ m, f m ∂countsLaw r := by
  have hi := countBounded (r := r) (fun m => (abs_of_nonneg (hp m).1).trans_le (hp m).2)
  have mass : (1/2:ℝ) ≤ jointMass r 0 := by
    have e : jointMass r 0 = exp (-(∑ i, (r i : ℝ))) := by
      rw [← Finset.sum_neg_distrib,Real.exp_sum]
      simp [jointMass,countMass,ProbabilityTheory.poissonMeasure_real_singleton]
    rw [e]
    exact (show (1/2:ℝ) ≤ -(∑ i, (r i : ℝ)) + 1 by linarith).trans (add_one_le_exp _)
  exact (mul_le_mul_of_nonneg_right mass (hp 0).1).trans
    (((jointSum hi).summable.le_tsum 0 (fun m _ =>
      mul_nonneg (jointNonneg _ _) (hp m).1)).trans_eq (jointSum hi).tsum_eq)

theorem offerFloor (S : ScaleData n ι) (g : ValidPrice G L D H M) (i : ι)
    (ap : 0 < a) (light : (∑ j, S.w j*S.P j*a) ≤ 1/2) (p : ℝ) :
    (1/2:ℝ)*slopeField G (S.slot i)
      (stepPoint (S.anchorInput a) (S.slot i) (probe p a (S.x (S.slot i)) (S.K i) (S.P i))) ≤
      S.offered G i p a := by
  have l : (∑ j, (S.r a j : ℝ)) ≤ 1/2 := by
    have h (j) : (S.r a j : ℝ) = S.w j*S.P j*a := Real.coe_toNNReal _
      (mul_nonneg (mul_nonneg (S.wp _) (S.pp _).le) ap.le)
    simp only [h]
    exact light
  let q := probe p a (S.x (S.slot i)) (S.K i) (S.P i)
  have qp : 0 ≤ q := div_nonneg (le_max_right _ _) (mul_pos (S.pp i) ap).le
  have lo := (min_le_left (S.x (S.slot i)) 1).trans (le_add_of_nonneg_right qp)
  have w := S.shiftedRange ap g.ray (S.slot i) qp (lt_min (S.pos _) one_pos) (min_le_right _ _) lo
  have e : S.anchorInput a = S.cloud a S.x S.b 0 := by
    simp [anchorInput,cloud,jumpPoint,z,baseAt]
  rw [e]
  exact countFloor (S.r a) l w

end SpatialBarrier.Frame.ScaleData

end

/-! ### ChartBridgeOfferPay (Part16) -/


section

open Real MeasureTheory Set Filter Topology
open scoped NNReal
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] {G : (Fin n → ℝ) → ℝ}
    {L D H M a t d p : ℝ}

theorem offerPositive (S : ScaleData n ι) (g : ValidPrice G L D H M)
    (tp : 0 < t) (tu : t ≤ 1) (I : Finset (Fin n)) (i : ι) (p : ℝ) :
    0 ≤ S.demand G I i t p := by
  apply integral_nonneg_of_ae
  filter_upwards [doubleSupport] with r hr
  have u := windowScale tp hr (mem_of_mem_nhds (bandMem tp))
  exact S.demandPositive (tp.trans u.1) tu tp g.ray I i p


theorem anchorProbe (S : ScaleData n ι) (i : ι) {X σ R : ℝ} (xp : 0 < X) (sp : 0 < σ)
    (rp : 0 < R) (tp : 0 < t) (a : ℝ) (aw : a ∈ Ioo t (2*t))
    (load : (∑ j, S.w j*(S.K j*(2*t))) ≤ 1)
    (bound : ∀ k, 2*S.x k + S.b i/(S.P i*t) < R)
    (coord : 2*S.x (S.slot i) + S.b i/(S.P i*t) ≤ d*(X+S.b i)/σ)
    (dp : 0 < d) (late : L+log d ≤ -log σ)
    (near : ∀ y ∈ positiveCone (Fin n), ‖y‖ < R →
      ∀ k, |slopeField G k y + log (y k)| ≤ L) :
    -log (X+S.b i)+2*log σ ≤ slopeField G (S.slot i)
      (stepPoint (S.anchorInput a) (S.slot i) (probe (S.b i) a (S.x (S.slot i)) (S.K i) (S.P i))) := by
  let k := S.slot i
  let v := probe (S.b i) a (S.x k) (S.K i) (S.P i)
  let y := stepPoint (S.anchorInput a) k v
  have ap := tp.trans aw.1
  have vp : 0 ≤ v := div_nonneg (le_max_right _ _) (mul_pos (S.pp i) ap).le
  have vu : v ≤ S.b i/(S.P i*t) := by
    exact div_le_div₀ (S.bp i) (max_le (sub_le_self _ (mul_nonneg (mul_nonneg (S.kp _) ap.le)
      (S.pos k).le)) (S.bp i)) (mul_pos (S.pp i) tp)
      (mul_le_mul_of_nonneg_left aw.1.le (S.pp i).le)
  have yb (j) : y j ≤ 2*S.x j + S.b i/(S.P i*t) := by
    have m := S.anchorUpper ap ((Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left aw.2.le (S.kp j)) (S.wp j)).trans load) j
    change S.anchorInput a j + v*(Pi.single k (1:ℝ) : Fin n → ℝ) j ≤ _
    refine add_le_add m ?_
    rw [Pi.single_apply]
    split
    · rwa [mul_one]
    rw [mul_zero]
    exact vp.trans vu
  have yp : y ∈ positiveCone (Fin n) :=
    stepPos (fun j => (S.pos j).trans_le (S.anchorLower ap j)) k vp
  have yn : ‖y‖ < R := (pi_norm_lt_iff rp).mpr fun j => by
    rw [Real.norm_eq_abs,abs_of_pos (yp j)]
    exact (yb j).trans_lt (bound j)
  have l := (abs_le.mp (near y yp yn k)).1
  have h := log_le_log (yp k) ((yb k).trans coord)
  have b := add_pos_of_pos_of_nonneg xp (S.bp i)
  rw [log_div (mul_pos dp b).ne' sp.ne',log_mul dp.ne' b.ne'] at h
  change _ ≤ slopeField G k y
  linarith only [l,h,late]


variable [DecidableEq ι]

theorem donorNonnegative (S : ScaleData n ι) (g : ValidPrice G L D H M)
    (tp : 0 < t) (tu : t ≤ 1) (I : Finset (Fin n)) (i : ι) (bp : 0 < S.b i) :
    0 ≤ deriv (S.donorStep G I t i) 0 := by
  have z (v) : |G v| ≤ M := (abs_of_nonneg (g.bound v).1).trans_le (g.bound v).2
  rw [(S.donorDemand tp i I bp g.support g.smooth g.ray z).deriv]
  exact mul_nonneg (S.wp i) (S.offerPositive g tp tu I i _)

theorem donorFloorPay (S : ScaleData n ι) (g : ValidPrice G L D H M)
    (tp : 0 < t) (tu : t ≤ 1) (I : Finset (Fin n)) (i : ι) (bp : 0 < S.b i)
    (cap : S.b i ≤ S.B i*t^2) (light : (∑ j, S.w j*S.P j*(2*t)) ≤ 1/2)
    (lo : ∀ a ∈ Ioo t (2*t), p ≤ slopeField G (S.slot i)
      (stepPoint (S.anchorInput a) (S.slot i) (probe (S.b i) a (S.x (S.slot i)) (S.K i) (S.P i)))) :
    S.w i * ((1/2:ℝ)*max p 0) ≤ deriv (S.donorStep G I t i) 0 := by
  have z (v) : |G v| ≤ M := (abs_of_nonneg (g.bound v).1).trans_le (g.bound v).2
  rw [(S.donorDemand tp i I bp g.support g.smooth g.ray z).deriv]
  apply mul_le_mul_of_nonneg_left _ (S.wp i)
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/2),mul_zero]
  refine max_le ?_ (S.offerPositive g tp tu I i _)
  refine le_trans (b := ∫ _ : ℝ, (1/2:ℝ)*p ∂doubleLaw) (by simp) ?_
  refine integral_mono_ae (integrable_const _) (S.demandInt tp g.smooth g.ray I i _) ?_
  filter_upwards [doubleSupport] with r hr
  have u := windowScale tp hr (mem_of_mem_nhds (bandMem tp))
  have bound := (Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left u.2.le (mul_nonneg (S.wp j) (S.pp j).le))).trans light
  have big := cap.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ tp.le u.1.le 2) ((S.kp i).trans (S.big i).le))
  unfold demandAt
  rw [ite_eq_left big]
  have l := neg_nonneg.mpr (log_nonpos tp.le tu)
  exact ((mul_le_mul_of_nonneg_left (lo _ u) (by norm_num : (0:ℝ) ≤ 1/2)).trans
    (S.offerFloor g i (tp.trans u.1) bound (S.b i))).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (by split <;> norm_num)))

end SpatialBarrier.Frame.ScaleData

end


/-! ### ChartBridgeOfferScale (Part16) -/


section

open Real MeasureTheory Set Filter Topology
open scoped NNReal
namespace SpatialBarrier.Frame.ScaleData

variable {n : ℕ} {ι : Type*} [Fintype ι] {G : (Fin n → ℝ) → ℝ}
    {L D H M a t d p : ℝ}

theorem offerAlgebra {σ B P K X x b : ℝ} (sp : 0 < σ) (su : σ ≤ 1)
    (kp : 1 ≤ K) (small : K^3*σ^2 ≤ 1) (tp : 0 < t) (low : σ ≤ K*t)
    (bl : 1 ≤ K*B) (pl : 1 ≤ K*P) (pp : 0 < P)
    (bp : 0 < b) (tiny : b ≤ σ^4) (xp : 0 < X) (xu : x ≤ K*X) :
    b ≤ B*t^2 ∧ b/(P*t) ≤ K^2*σ^3 ∧
    2*x+b/(P*t) ≤ (K^2+2*K)*(X+b)/σ := by
  have kk : 0 < K := zero_lt_one.trans_le kp
  have a : σ ≤ K^2*(P*t) := by
    linarith only [low,mul_le_mul_of_nonneg_right pl (mul_pos kk tp).le]
  have q : b/(P*t)*σ ≤ K^2*b := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos pp tp)]
    linarith only [mul_le_mul_of_nonneg_left a bp.le]
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ kk
    have w := pow_le_pow_left₀ sp.le low 2
    have e := mul_le_mul_of_nonneg_right small (sq_nonneg t)
    have f := mul_le_mul_of_nonneg_right w (show 0 ≤ K*σ^2 by positivity)
    linarith only [e,f,mul_le_mul_of_nonneg_left tiny kk.le,mul_le_mul_of_nonneg_right bl (sq_nonneg t)]
  · apply le_of_mul_le_mul_right _ sp
    linarith only [q,mul_le_mul_of_nonneg_left tiny (sq_nonneg K)]
  rw [le_div_iff₀ sp,add_mul]
  have e : x*σ ≤ K*X := (mul_le_mul_of_nonneg_right xu sp.le).trans
    (mul_le_of_le_one_right (mul_pos kk xp).le su)
  linarith only [q,e,mul_nonneg (sq_nonneg K) xp.le,mul_pos kk bp]

theorem offerScale [DecidableEq ι] (g : ValidPrice G L D H M) {K : ℝ} (kp : 1 ≤ K) :
    ∃ ε > (0:ℝ), ∀ (S : ScaleData n ι) (i : ι) (I : Finset (Fin n)) (t σ X : ℝ),
      0 < t → t ≤ ε → 0 < σ → σ ≤ ε → σ ≤ K*t → 0 < X → S.x (S.slot i) ≤ K*X →
      (∀ k, S.x k ≤ t) → 1 ≤ K*S.B i → 1 ≤ K*S.P i →
      0 < S.b i → S.b i ≤ σ^4 →
      (∑ j, S.w j*(S.K j*(2*t))) ≤ 1 → (∑ j, S.w j*S.P j*(2*t)) ≤ 1/2 →
      S.w i * ((1/2:ℝ)*Correction.excessLog σ (S.b i) X) ≤
        deriv (S.donorStep G I t i) 0 := by
  obtain ⟨R,rp,h⟩ := Metric.eventually_nhds_iff.mp g.near
  let d := K^2+2*K
  have kk : 0 < K := zero_lt_one.trans_le kp
  have dp : 0 < d := by unfold d; positivity
  have u : ∀ᶠ y in 𝓝[>] (0:ℝ), K^3*y^2 < 1 :=
    (show Continuous (fun y : ℝ => K^3*y^2) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by norm_num : K^3*(0:ℝ)^2 < 1))
  have w : ∀ᶠ y in 𝓝[>] (0:ℝ), 2*y+K^2*y^3 < R :=
    (show Continuous (fun y : ℝ => 2*y+K^2*y^3) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using! rp : 2*(0:ℝ)+K^2*(0:ℝ)^3 < R))
  obtain ⟨ε,ep,a,b,c,e⟩ := (eventually_mem_nhdsWithin.and (u.and (w.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (exp_pos (-(L+log d))))).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)))))).exists
  refine ⟨ε,ep,?_⟩
  intro S i I t σ X tp tu sp su low xp xu short bl pl bp tiny load light
  have small := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le su 2)
    (show 0 ≤ K^3 by positivity)).trans a.le
  obtain ⟨cap,z,q⟩ := offerAlgebra sp (su.trans e.le) kp small tp low bl pl (S.pp i) bp tiny xp xu
  refine S.donorFloorPay g tp (tu.trans e.le) I i bp cap light ?_
  intro v vw
  refine S.anchorProbe (L := L) (d := d) i xp sp rp tp v vw load ?_ q dp ?_ ?_
  · intro k
    have l := z.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ sp.le su 3) (sq_nonneg K))
    exact (add_le_add (mul_le_mul_of_nonneg_left ((short k).trans tu) (by norm_num : (0:ℝ) ≤ 2)) l).trans_lt b
  · have f := log_le_log sp (su.trans c.le)
    rw [log_exp] at f
    linarith only [f]
  exact fun y yp r => (h (y := y) (by rwa [dist_zero_right]) yp).2.2

end SpatialBarrier.Frame.ScaleData

end


/-! ### ChartBridgeColumn (Part16) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Correction

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M L q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)


variable {χ : (S → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {X D H Z R : ℝ}
    {u : Fin n → S → ℝ}

noncomputable def PatchData.extraColumn (χ : (S → ℝ) → ℝ)
    (reg : (d.selection e p r kp big pp χ).Regular U) (u : Fin n → S → ℝ)
    (hu : ∀ j, u j ∈ U) (up : ∀ j i, 0 < u j i)
    (l : ∀ k, (e k).val) (a : Fin n → β) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (i : PatchColumns N A F e) :=
  let T := d.selection e p r kp big pp χ
  let f := T.raw l u
  let S := f.atPoint T.T (reg.positive l hu up) a
  deriv (S.donorStep G I f.total i) 0 *
    N.extraInput A F (u i.1) M m ⟨i.2.val,donorOfColumn i.2⟩

set_option maxHeartbeats 500000 in
theorem PatchData.columnPay [Nonempty (Fin n)] (w : d.OfferBox e p r kp big pp R)
    (g : ValidPrice G X D H Z) (I : Finset (Fin n)) :
    ∃ ε > (0:ℝ), ∀ χ (reg : (d.selection e p r kp big pp χ).Regular U)
      (u : Fin n → S → ℝ) (hu : ∀ j, u j ∈ U) (up : ∀ j i, 0 < u j i)
      (_ub : ∀ j, u j ≤ M) (l : ∀ k, (e k).val),
      let t := ((d.selection e p r kp big pp χ).raw l u).total
      t ≤ ε → (∀ k, missing A (u k) ≤ ε) → (∀ k, missing A (u k) ≤ R*t) →
      ∀ a (i : PatchColumns N A F e),
        N.rowCredit A F M m (u i.1) (e i.1) i.2 ≤
          2*R*d.extraColumn e p r kp big pp χ reg u hu up l a G I i := by
  obtain ⟨η,ep,pay⟩ := ScaleData.offerScale (ι := PatchColumns N A F e) g w.1
  obtain ⟨b,bp,light⟩ := (eventually_mem_nhdsWithin.and (d.lightLate e kp big pp)).exists
  refine ⟨min 1 (min η b),lt_min one_pos (lt_min ep bp),?_⟩
  intro χ reg v hv vp ub l t tu su lo a i
  let T := d.selection e p r kp big pp χ
  let f := T.raw l v
  let S := f.atPoint T.T (reg.positive l hv vp) a
  have pos := reg.positive l hv vp
  have short (k) : f.x k ≤ t := Finset.single_le_sum (s := Finset.univ) (f := f.x)
    (fun j _ => (pos.xp j).le) (Finset.mem_univ k)
  let k := i.1
  let x := totals A F (v k) (e k)
  have tp := (pos.xp k).trans_le (short k)
  have late := tu.trans (min_le_left _ _)
  have z := N.extraPos (vp i.1) (ub i.1) m
    (⟨i.2.val,donorOfColumn i.2⟩ : donors A F)
  have rp := zero_lt_one.trans_le w.1
  have bp : 0 < S.b i := pos.bp a i
  have h : 0 < missing A (v k) := (vp k i.2.val).trans_le
    (Finset.single_le_sum (f := v k) (fun j _ => (vp k j).le)
      (Finset.mem_filter.mp (donorOfColumn i.2)).1)
  have pw := S.donorNonnegative g tp late I i bp
  unfold rowCredit
  split
  next tiny =>
    have xp := memberTotal (vp k) (e k) (l k).val (l k).property
    obtain ⟨pii,piir⟩ := w.2.2.1 (e k) (v k) (hv k) (l k)
    have xu : S.x (S.slot i) ≤ R*x := by
      apply (div_le_iff₀ pii).mpr
      rw [mul_right_comm]
      exact xp.trans (le_mul_of_one_le_left ((vp k _).le.trans xp) piir)
    have lds := light a t tp (tu.trans ((min_le_right _ _).trans (min_le_right _ _))) S.w
      (fun j => (reg.yield a j _ (hv _)).2)
    have bnd := w.2.1 a i
    have bound := pay S i I t (missing A (v k)) x tp
      (tu.trans ((min_le_right _ _).trans (min_le_left _ _))) h
      ((su k).trans ((min_le_right _ _).trans (min_le_left _ _))) (lo k)
      ((vp k _).trans_le xp) xu short bnd.1 bnd.2 bp tiny lds.1 lds.2
    have yw : 1 ≤ R*S.w i := w.2.2.2 (e k) i.2.val i.2.property (v k) (hv k)
    have b : excessLog (missing A (v k)) (S.b i) x ≤ 2*R*deriv (S.donorStep G I t i) 0 := by
      have p : 0 ≤ excessLog (missing A (v k)) (S.b i) x := le_max_right _ _
      linarith only [mul_le_mul_of_nonneg_left bound rp.le,mul_le_mul_of_nonneg_right yw p]
    unfold extraColumn
    dsimp only
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right b z
  exact mul_nonneg (by positivity) (mul_nonneg pw z)

end SpatialBarrier.Network

end


/-! ### ChartBridgeAverage (Part16) -/


section

open Equiv
namespace SpatialBarrier.FinLaw

variable {A B X : Type*} [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [Nonempty A]

theorem slotAverage (f : A → A → ℝ) :
    (uniform A).avg (fun j => ∑ k, f j k) =
      (uniform (Perm A)).avg (fun σ => ∑ k, f (σ k) k) := by
  rw [sumAvg,sumAvg]
  exact Finset.sum_congr rfl fun k _ => (uniformSlot k (fun j => f j k)).symm

theorem payCredits (p : Perm A → FinLaw B) (l : Perm A → B → FinLaw X)
    {a c r : ℝ} (ap : 0 ≤ a) (cp : 0 ≤ c) (rp : 0 < r)
    (h : A → ℝ) (f : A → A → ℝ) (W : Perm A → B → ℝ) (g : Perm A → B → X → ℝ)
    (fp : ∀ j k, 0 ≤ f j k)
    (bill : ∀ j, h j ≤ c * ∑ k, f j k)
    (price : ∀ σ b, a*c*r ≤ W σ b)
    (pay : ∀ σ b x, (∑ k, f (σ k) k) ≤ r*g σ b x) :
    a * (uniform A).avg h ≤ (uniform (Perm A)).avg
      (fun σ => (p σ).avg (fun b => W σ b * (l σ b).avg (g σ b))) := by
  have t := (uniform A).mono bill
  rw [mul,slotAverage f] at t
  refine (mul_le_mul_of_nonneg_left t ap).trans ?_
  rw [← mul_assoc,← mul]
  apply mono
  intro σ
  rw [← (p σ).const (a*c*(∑ k, f (σ k) k))]
  apply mono
  intro b
  rw [← mul,← (l σ b).const (a*c*(∑ k, f (σ k) k))]
  apply mono
  intro x
  have z := (Finset.sum_nonneg fun k _ => fp (σ k) k).trans (pay σ b x)
  have gp := nonneg_of_mul_nonneg_right z rp
  apply (mul_le_mul_of_nonneg_left (pay σ b x) (mul_nonneg ap cp)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (price σ b) gp

end SpatialBarrier.FinLaw

end


/-! ### ChartBridgeOrbit (Part16) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Correction

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M L q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)


variable {χ : (S → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {X D H Z R : ℝ}
    {u : Fin n → S → ℝ}

open FinLaw Equiv

noncomputable def PatchData.extraPrice (χ : (S → ℝ) → ℝ)
    (reg : (d.selection e p r kp big pp χ).Regular U)
    (u : Fin n → S → ℝ) (hu : ∀ j, u j ∈ U) (up : ∀ j i, 0 < u j i)
    (l : ∀ k, (e k).val) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (δ : ℝ) (a₀ : Fin n → β) :=
  let T := d.selection e p r kp big pp χ
  outerWeight δ ((T.raw l u).mean T.T G I) *
    (T.sample u a₀ 0 reg hu up l).law.avg (fun a =>
      ∑ i : PatchColumns N A F e, d.extraColumn e p r kp big pp χ reg u hu up l a G I i)

set_option maxHeartbeats 900000 in
theorem PatchData.extraPayment [Nonempty (Fin n)] {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) a (Y a))
    (w : d.OfferBox e p r kp big pp R) {s C J : ℝ}
    (bounds : N.SparseBounds A F q L M m J C s)
    (g : ValidPrice G X D H Z) (I : Finset (Fin n)) :
    ∃ ε > (0:ℝ), ∀ χ (reg : (d.selection e p r kp big pp χ).Regular U)
      (u : Fin n → S → ℝ) (hu : ∀ j, u j ∈ U) (up : ∀ j i, 0 < u j i)
      (_box : ∀ j, DriftBox A L M s (u j)) (δ α : ℝ) (a₀ : Fin n → β)
      (_ap : 0 ≤ α) (_su : ∀ j, missing A (u j) ≤ ε),
      let T := d.selection e p r kp big pp χ
      (∀ σ : Perm (Fin n), ∀ l,
        let f := T.raw l (u ∘ σ)
        f.total ≤ ε ∧ (∀ k, missing A (u (σ k)) ≤ R*f.total) ∧
          α*creditFactor A F C J*(2*R) ≤ outerWeight δ (f.mean T.T G I)) →
      α * (uniform (Fin n)).avg (fun j => N.extraCharge A F (u j) M m J) ≤
        (uniform (Perm (Fin n))).avg (fun σ =>
          (independent (T.shares (u ∘ σ) reg (fun i => hu (σ i)))).avg
            (fun l => d.extraPrice e p r kp big pp χ reg (u ∘ σ) (fun i => hu (σ i))
              (fun i => up (σ i)) l G I δ a₀)) := by
  obtain ⟨ε,ep,t⟩ := d.columnPay e p r kp big pp w g I
  refine ⟨ε,ep,?_⟩
  intro χ reg v hv vp box δ α a₀ ap su T conds
  have rp := zero_lt_one.trans_le w.1
  have cp := zero_lt_one.trans_le bounds.cp
  have jp := zero_lt_one.trans_le bounds.jp
  have cf : 0 ≤ creditFactor A F C J := by unfold creditFactor; positivity
  refine payCredits (fun σ : Perm (Fin n) =>
      independent (T.shares (v ∘ σ) reg (fun i => hv (σ i))))
    (fun σ l => (T.sample (v ∘ σ) a₀ 0 reg (fun i => hv (σ i)) (fun i => vp (σ i)) l).law)
    ap cf (r:=2*R) (by positivity) (fun j => N.extraCharge A F (v j) M m J)
    (fun j k => N.allCredit A F M m (v j) (e k))
    (fun σ l => outerWeight δ ((T.raw l (v ∘ σ)).mean T.T G I))
    (fun σ l a => ∑ i, d.extraColumn e p r kp big pp χ reg (v ∘ σ)
      (fun i => hv (σ i)) (fun i => vp (σ i)) l a G I i) ?_ ?_ ?_ ?_
  · exact fun j k => Finset.sum_nonneg fun i _ => N.rowCreditPos (vp j) (box j).upper m (e k) i
  · intro j
    rw [Equiv.sum_comp e (N.allCredit A F M m (v j))]
    exact bounds.credit c (box j)
  · exact fun σ l => (conds σ l).2.2
  intro σ l a
  have h := t χ reg (v ∘ σ) (fun i => hv (σ i)) (fun i => vp (σ i))
    (fun i => (box (σ i)).upper) l (conds σ l).1 (fun i => su (σ i)) (conds σ l).2.1 a
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => h i)
  unfold PatchColumns
  rw [Fintype.sum_sigma]
  exact le_rfl

end SpatialBarrier.Network

end


/-! ### SlotCorrection (Part16) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network
variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P) (χ : (S → ℝ) → ℝ)
    {G : (Fin n → ℝ) → ℝ} {L X H W γ : ℝ}
    (u : Fin n → S → ℝ) (l : ∀ k, (e k).val)


theorem PatchData.slotCorrection
    (reg : (d.selection e p r kp big pp χ).Regular U)
    (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (g : ValidPrice G L X H W) (I : Finset (Fin n)) (δ : ℝ) (a₀ : Fin n → β)
    (tp : 0 < ((d.selection e p r kp big pp χ).raw l u).total) :
    (∑ k, (d.selection e p r kp big pp χ).extraSlot u G I δ k l (reg.positive l hu up)) =
      d.extraPrice e p r kp big pp χ reg u hu up l G I δ a₀ := by
  let T := d.selection e p r kp big pp χ
  let f := T.raw l u
  let Z := f.atPoint T.T (reg.positive l hu up)
  let v := fun a => d.extraColumn e p r kp big pp χ reg u hu up l a G I
  have b (a) (i : PatchColumns N A F e) :
      v a i = (Z a).donorBase G I i f.total *
        N.extraInput A F (u i.1) M m ⟨i.2.val,donorOfColumn i.2⟩ := by
    have eq : deriv ((Z a).donorStep G I f.total i) 0 = (Z a).donorBase G I i f.total :=
      ((Z a).donorNumerator tp i I ((reg.positive l hu up).bp a i) g.support g.smooth g.ray
        (fun x => (abs_of_nonneg (g.bound x).1).trans_le (g.bound x).2)).deriv
    rw [← eq]
    rfl
  unfold Selection.extraSlot
  rw [← Finset.mul_sum]
  change _ = outerWeight δ (f.mean T.T G I) * ∑ a, f.p a * ∑ i, v a i
  refine congrArg (outerWeight δ (f.mean T.T G I) * ·) ?_
  simp_rw [Fintype.sum_sigma,b,Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

end SpatialBarrier.Network

end


/-! ### SlotEleven (Part16) -/


section

open Real Set Filter Topology MeasureTheory
namespace SpatialBarrier.Frame.OutputSlot
open ScaleData
variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] {G : (Fin n → ℝ) → ℝ} {L D H A M β a d y z p δ : ℝ}
    {S : ∀ i, ScaleData n (ι i)} (U : OutputSlot S A β) {I : Finset (Fin n)}

theorem slotRestore (v : ValidPrice G L D H M) (kp : ∀ i j, 0 < (S i).K j)
    (ap : 0 < A) (h : U.Ready G I D H a d) (hy : 0 < y)
    (ym : y ∈ Icc a d) (zm : z ∈ Icc a d) (yz : y ≤ z)
    (pp : 0 < p) (big : p ≤ A*(U.total y)^2) (alt : z = y ∨ z ≤ β*p/U.total y) :
    RestoredAt (U.output G I hy p) (deriv (U.line G I) z)
      p y z (U.total y) (U.total z) (U.selected I y)
      (2*√A*(L+7)) (U.ref L H) U.credits := by
  have f := (h.1 y ym).self_of_nhds
  have e := (h.1 z zm).self_of_nhds
  have j := mixRestore S I U.k (U.atValue y) (U.atValue z) (U.atPos hy) (U.atPos e.1)
    U.b U.bp U.o U.w U.wp U.wm U.slot v.smooth v.ray v.support v.lp v.dp v.bound kp ap
    U.cover U.small (U.totalPos hy) (by
      by_contra! u
      linarith only [log_pos u,f.2.2.1]) f.2.2.1 (h.2 y ym) (h.2 z zm)
    pp big (add_le_add le_rfl yz) (by rw [U.atSlot,U.atSlot]; unfold total; ring)
    (U.atMass z) (by rwa [U.atSlot,U.atSlot])
    (fun i hi => by simp [atValue,stepPoint,hi]) (by rwa [U.atSlot,U.atSlot])
  have w := (unshift e.2.2.2.1.2.1).deriv
  unfold line at w
  rw [mixTranslate S I U.x U.b U.k U.w z (U.atPos e.1) U.bp] at w
  rw [U.atSlot,U.atSlot] at j
  unfold line
  rw [w]
  exact j

theorem slotEleven {ι' : Type*} [Fintype ι'] (v : ValidPrice G L D H M)
    (kp : ∀ i j, 0 < (S i).K j) (ap : 0 < A) (be : 0 < β)
    (h : U.Ready G I D H a d) (ad : a ≤ d) (r : 0 < δ)
    (J' : ι' → ι' → ℝ) (Y : ι' → ℝ)
    (mem : ∀ i, Y i ∈ Icc a d) (pos : ∀ i j, 0 ≤ J' i j)
    {κ : ℝ} (k0 : 0 < κ) (path : ℕ → ι') (N : ℕ)
    (edges : ∀ n < N, κ ≤ J' (path n) (path (n+1)))
    (ym : y ∈ Icc (Y (path N)) (Y (path 0))) (hy : 0 < y)
    (zm : z ∈ Icc (Y (path N)) (Y (path 0)))
    {b₀ l : ℝ} (lp : 0 ≤ l) (lb : l ≤ b₀) (big : l ≤ A*(U.total y)^2) :
    (∫ p in (0:ℝ)..l, outerWeight δ (U.line G I y)*U.output G I hy p) ≤
      b₀*(-deriv (outer δ ∘ U.line G I) z) +
      l*(160*U.ref L H+8*U.credits+4*outerWeight δ (U.line G I y)*U.selected I y/U.total y) +
      2*transferCost (2*√A*(L+7)) A (ScaleData.mixCost S D U.w) β*√l*(N * √(exchangeCost J'
        ((outer δ ∘ U.line G I) ∘ Y) (deriv (outer δ ∘ U.line G I) ∘ Y) Y / κ)) := by
  have sub : Icc (Y (path N)) (Y (path 0)) ⊆ Icc a d :=
    Icc_subset_Icc (mem _).1 (mem _).2
  have f := (h.1 y (sub ym)).self_of_nhds
  have tu : U.total y ≤ 1 := by
    by_contra! u
    linarith only [log_pos u,f.2.2.1]
  have c : 0 ≤ ScaleData.mixCost S D U.w := Finset.sum_nonneg fun i _ =>
    mul_nonneg (U.wp i) (add_nonneg (abs_nonneg _) zero_le_one)
  have anti := mixDemandMono S I _ (U.atPos hy) U.b U.bp U.o U.w U.wp (U.totalPos hy)
    tu v.smooth v.ray v.support
  have l0 := v.lp
  refine integratedEleven J' Y ad h.1 c r mem pos k0 path N edges ym zm
    (fun _ _ le => add_le_add le_rfl le) _ anti ap be
    (Finset.sum_nonneg fun j _ => (U.atPos hy j).le) (by positivity)
    (Finset.sum_nonneg fun i _ => mul_nonneg (U.wp i) ((S i).refCostPos v.lp))
    (Finset.sum_nonneg fun i _ => mul_nonneg (U.wp i) (S i).creditNonneg) lp lb big ?_
  intro p hp u yu zu alt
  have um : u ∈ Icc a d := ⟨(sub ym).1.trans yu,zu.trans (max_le (sub ym).2 (sub zm).2)⟩
  exact U.slotRestore v kp ap h hy (sub ym) um yu hp.1 (hp.2.le.trans big) alt

end SpatialBarrier.Frame.OutputSlot

end


/-! ### OutputBill (Part16) -/


section

open Real MeasureTheory Set
namespace SpatialBarrier

theorem primitiveClip {D : ℝ → ℝ} (h : Antitone D) {b c : ℝ}
    (e : ∀ p, c ≤ p → D p = 0) :
    pricePrimitive D b = pricePrimitive D (min b c) := by
  rcases le_total b c with w | w
  · rw [min_eq_left w]
  rw [min_eq_right w]
  unfold pricePrimitive
  have z : (∫ p in c..b, D p) = 0 := by
    rw [← intervalIntegral.integral_zero (a := c) (b := b) (μ := volume)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le w]
    exact fun p hp => e p hp.1
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (a := 0) (b := c)) (h.intervalIntegrable (b := b)),z,add_zero]

namespace Frame.OutputSlot
open ScaleData
variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    {G : (Fin n → ℝ) → ℝ} {L D H A M β y : ℝ}
    {S : ∀ i, ScaleData n (ι i)} (U : OutputSlot S A β)

noncomputable def bill (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    {y : ℝ} (hy : 0 < y) (i : J) :=
  pricePrimitive (((S i).input (U.atValue y) (U.b i) (U.atPos hy) (U.bp i)).demand
    G I (U.o i) (U.total y)) (U.b i (U.o i))

theorem outputBill (v : ValidPrice G L D H M) (I : Finset (Fin n)) (hy : 0 < y)
    (tu : U.total y ≤ 1) {b : ℝ} (same : ∀ i, U.b i (U.o i) = b)
    (cover : ∀ i, 4*(S i).B (U.o i) ≤ A) (W : ℝ) :
    (∫ p in (0:ℝ)..min b (A*(U.total y)^2), W*U.output G I hy p) =
      W*∑ i, U.w i*U.bill G I hy i := by
  let R i := (S i).input (U.atValue y) (U.b i) (U.atPos hy) (U.bp i)
  let f i := (R i).demand G I (U.o i) (U.total y)
  have m i : Antitone (f i) := (R i).demandMono (U.totalPos hy) tu v.smooth v.ray v.support I _
  have e (i) (p : ℝ) (h : A*(U.total y)^2 ≤ p) : f i p = 0 := by
    apply (R i).demandZero (U.totalPos hy)
    change (S i).B (U.o i)*(2*U.total y)^2 ≤ p
    linarith only [h,mul_le_mul_of_nonneg_right (cover i) (sq_nonneg (U.total y))]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  let d := min b (A*(U.total y)^2)
  have w (i : J) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (fun p => U.w i*f i p) volume 0 d :=
    (m i).intervalIntegrable.const_mul _
  change (∫ p in (0:ℝ)..d, ∑ i, U.w i*f i p) = _
  rw [intervalIntegral.integral_finsetSum w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul]
  change U.w i*pricePrimitive (f i) d = U.w i*pricePrimitive (f i) (U.b i (U.o i))
  rw [same i,primitiveClip (m i) (b := b) (e i)]

end Frame.OutputSlot
end SpatialBarrier

end


/-! ### MemberOutput (Part16) -/


section

open Real Set SpatialBarrier.Frame.ScaleData
namespace SpatialBarrier.Frame.Profile
variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    (S : ∀ i, ScaleData n (ι i)) {G : (Fin n → ℝ) → ℝ} {L D H M A β : ℝ}
    (P : Profile n ι) (p : P.Positive) (k : Fin n) (o : ∀ i, ι i)
    (wp : ∀ i, 0 ≤ P.p i) (wm : ∑ i, P.p i = 1)
    (slot : ∀ i, (S i).slot (o i) = k)
    (cov : ∀ i, 2*((S i).K (o i)+(S i).P (o i)) ≤ A)
    (small : ∀ i, 2*((S i).K (o i)+2*(S i).P (o i))*β ≤ 1)

noncomputable def outlet (p : P.Positive) (wp : ∀ i, 0 ≤ P.p i) (wm : ∑ i, P.p i = 1)
    (slot : ∀ i, (S i).slot (o i) = k)
    (cov : ∀ i, 2*((S i).K (o i)+(S i).P (o i)) ≤ A)
    (small : ∀ i, 2*((S i).K (o i)+2*(S i).P (o i))*β ≤ 1) :
    OutputSlot (P.atPoint S p) A β where
  k := k
  x := (P.reset k 0).x
  b := P.b
  o := o
  w := P.p
  xk := by simp [reset]
  xp := fun j ne => by simpa [reset,ne] using! p.xp j
  bp := fun i j => (p.bp i j).le
  wp := wp
  wm := wm
  slot := slot
  cover := cov
  small := small

theorem outletBill (I : Finset (Fin n)) (i : J) :
    (P.outlet S k o p wp wm slot cov small).bill G I (p.xp k) i =
      pricePrimitive ((P.atPoint S p i).demand G I (o i) P.total) (P.b i (o i)) := by
  let U := P.outlet S k o p wp wm slot cov small
  have ex : U.atValue (P.x k) = P.x := by
    change stepPoint (P.reset k 0).x k (P.x k) = _
    rw [resetStep]
    simp [reset]
  have et : U.total (P.x k) = P.total := by rw [← U.atMass,ex]; rfl
  have h : (P.atPoint S p i).input (U.atValue (P.x k)) (P.b i) (U.atPos (p.xp k)) (U.bp i) =
      P.atPoint S p i := by
    have aux (x : Fin n → ℝ) (a : x ∈ positiveCone (Fin n)) (hx : x = P.x) :
        (P.atPoint S p i).input x (P.b i) a (U.bp i) = P.atPoint S p i := by
      subst x
      rfl
    exact aux _ _ ex
  change pricePrimitive (((P.atPoint S p i).input _ _ _ _).demand G I (o i)
    (U.total (P.x k))) _ = _
  rw [et]
  exact congrArg (fun Z : ScaleData n (ι i) => pricePrimitive (Z.demand G I (o i) P.total)
    (P.b i (o i))) h

end SpatialBarrier.Frame.Profile

end


/-! ### ProfileEleven (Part16) -/


section

open Real Set SpatialBarrier.Frame.ScaleData
namespace SpatialBarrier.Frame.Profile
variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    (S : ∀ i, ScaleData n (ι i)) {G : (Fin n → ℝ) → ℝ} {L D H M A β : ℝ}
    (P : Profile n ι) (p : P.Positive) (k : Fin n) (o : ∀ i, ι i)
    (wp : ∀ i, 0 ≤ P.p i) (wm : ∑ i, P.p i = 1)
    (slot : ∀ i, (S i).slot (o i) = k)
    (cov : ∀ i, 2*((S i).K (o i)+(S i).P (o i)) ≤ A)
    (small : ∀ i, 2*((S i).K (o i)+2*(S i).P (o i))*β ≤ 1)

variable [∀ i, DecidableEq (ι i)]
include wp wm slot cov small

theorem profileEleven {α : Type*} [Fintype α] {δ κ b : ℝ} (I : Finset (Fin n))
    (g : ValidPrice G L D H M) (kp : ∀ i j, 0 < (S i).K j)
    (ap : 0 < A) (be : 0 < β) (dp : 0 < δ) (rp : 0 < κ)
    (cover : ∀ i, 4*(S i).B (o i) ≤ A) (same : ∀ i, P.b i (o i) = b)
    (w : ∀ i j, P.w i j ≤ (S i).w j)
    (R : α → α → ℝ) (Y : α → ℝ) (pos : ∀ i j, 0 ≤ R i j)
    (path : ℕ → α) (m : ℕ) (edges : ∀ i < m, κ ≤ R (path i) (path (i+1)))
    (mem : ∀ i, Y i ∈ Icc (Y (path m)) (Y (path 0))) (u j : α) (eq : P.x k = Y u)
    (line : LineData (P.slice S G I k) (P.slotTime k) (ScaleData.mixCost S D P.p) (Y (path m)) (Y (path 0)))
    (sc : ∀ y ∈ Icc (Y (path m)) (Y (path 0)), ∀ i, (S i).SmallScale G H (P.slotTime k y)) :
    outerWeight δ (P.mean S G I) *
        (∑ i, P.p i * pricePrimitive ((P.atPoint S p i).demand G I (o i) P.total) (P.b i (o i))) ≤
      b*(-deriv (outer δ ∘ P.slice S G I k) (Y j)) +
      min b (A*P.total^2)*(160*(∑ i, P.p i*(P.atPoint S p i).refCost L H) +
        8*(∑ i, P.p i*(P.atPoint S p i).creditBound) +
        4*outerWeight δ (P.mean S G I)*(∑ a ∈ I, P.x a)/P.total) +
      2*transferCost (2*√A*(L+7)) A (ScaleData.mixCost S D P.p) β*√(min b (A*P.total^2))*
        (m*√(exchangeCost R ((outer δ ∘ P.slice S G I k) ∘ Y)
          (deriv (outer δ ∘ P.slice S G I k) ∘ Y) Y / κ)) := by
  let U := P.outlet S k o p wp wm slot cov small
  have ex : U.atValue (P.x k) = P.x := by
    change stepPoint (P.reset k 0).x k (P.x k) = _
    rw [resetStep]
    simp [reset]
  have et : U.total (P.x k) = P.total := by rw [← U.atMass,ex]; rfl
  have es : U.selected I (P.x k) = ∑ i ∈ I, P.x i := by rw [OutputSlot.selected,ex]
  have el : U.line G I = P.slice S G I k := (P.sliceLine S k p G I).symm
  have ec : ScaleData.mixCost (P.atPoint S p) D U.w = ScaleData.mixCost S D P.p :=
    Finset.sum_congr rfl fun i _ => congrArg (P.p i * ·) ((P.cover S p w i).maxEq)
  have ready : U.Ready G I D H (Y (path m)) (Y (path 0)) := by
    refine ⟨?_,fun y hy i => (P.cover S p w i).small (sc y hy i)⟩
    rw [el,ec]
    exact line
  have em : U.line G I (P.x k) = P.mean S G I := by
    rw [el,slice,show P.reset k (P.x k) = P by simp [reset]]
  have ym : P.x k ∈ Icc (Y (path m)) (Y (path 0)) := eq.symm ▸ mem u
  have nonempty : Nonempty J := by
    by_contra! empty
    simp at wm
  obtain ⟨i⟩ := nonempty
  have bp := (p.bp i (o i)).trans_eq (same i)
  have tu : U.total (P.x k) ≤ 1 := (sc _ ym i).2.1
  have a := U.slotEleven g kp ap be ready (mem (path m)).2 dp R Y mem pos rp path m edges
    ym (p.xp k) (mem j) (le_min bp.le (mul_nonneg ap.le (sq_nonneg (U.total (P.x k))))) (min_le_left _ _)
    (min_le_right _ _)
  rw [U.outputBill g I (p.xp k) tu same cover,em,et,es,el,ec] at a
  have f (i : J) : U.bill G I (p.xp k) i =
      pricePrimitive ((P.atPoint S p i).demand G I (o i) P.total) (P.b i (o i)) :=
    P.outletBill S p k o wp wm slot cov small I i
  simp_rw [f] at a
  exact a

end SpatialBarrier.Frame.Profile

end


/-! ### ElevenCost (Part16) -/


section

open Real
namespace SpatialBarrier

noncomputable def outletRate (A U V C T κ η : ℝ) :=
  C*U + 4*A*V*C + T^2/(η*κ)*C

theorem elevenCost {A U V C t W Z T b J Q κ η R y z : ℝ}
    (ap : 0 ≤ A) (up : 0 ≤ U) (tp : 0 < t) (wp : 0 ≤ W)
    (zp : 0 ≤ Z) (bp : 0 ≤ b) (qp : 0 ≤ Q) (kp : 0 < κ) (ep : 0 < η)
    (cost : R ≤ U) (wt : W*t ≤ V) (sel : Z ≤ C*J) (src : b ≤ C*J)
    (h : y ≤ z + min b (A*t^2)*(R+4*W*Z/t) + 2*T*√(min b (A*t^2))*√(Q/κ)) :
    y ≤ z + (outletRate A U V C T κ η*J + η*Q) := by
  let d := min b (A*t^2)
  have dp : 0 ≤ d := le_min bp (by positivity)
  have du : d ≤ C*J := (min_le_left _ _).trans src
  have vp := (mul_nonneg wp tp.le).trans wt
  have a := mul_le_mul_of_nonneg_left cost dp
  have l := mul_le_mul_of_nonneg_right du up
  have v : d*(4*W*Z/t) ≤ 4*A*V*(C*J) := by
    calc
      _ ≤ A*t^2*(4*W*Z/t) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = 4*A*(W*t)*Z := by field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left wt (by positivity)) sel zp (by positivity)
  have b₁ : 2*T*√d*√(Q/κ) ≤ T^2/(η*κ)*(C*J)+η*Q := by
    have r := sq_nonneg (T*√d-η*κ*√(Q/κ))
    rw [sub_sq,mul_pow,mul_pow (η*κ),sq_sqrt dp,sq_sqrt (by positivity : 0 ≤ Q/κ)] at r
    have x : (η*κ)^2*(Q/κ) = η^2*κ*Q := by field_simp
    rw [x] at r
    rw [← sub_le_iff_le_add,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [r,mul_le_mul_of_nonneg_left du (sq_nonneg T)]
  unfold outletRate
  change y ≤ z + d*(R+4*W*Z/t) + 2*T*√d*√(Q/κ) at h
  linarith only [h,a,l,v,b₁]

end SpatialBarrier

end


/-! ### UnitOutput (Part16) -/


section

namespace SpatialBarrier.Network
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u M : S → ℝ}

theorem unitOutput (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (k : F) (i : donors A F) (s : ↥k.val → ℝ) {b z : ℝ}
    (cost : ∀ j, b ≤ u i.val*s j + z) :
    N.rowOutput A F u M n k i.val * b ≤
      (∑ j : ↥k.val, s j * N.unitDrift A u j.val.val i.val) +
      N.rowOutput A F u M n k i.val * z := by
  have h := N.physicalRouting A (donors A F) p ub
  rw [rowOutput,tagSum,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have ne := (Finset.mem_filter.mp i.property).2 k j.val j.property
  have c := mul_le_mul_of_nonneg_left (cost j) (h.metzler n _ _ ne)
  unfold unitDrift faceMatrix
  rw [h.column n i.property,ite_eq_right ne,sub_zero] at c ⊢
  linarith only [c]

end SpatialBarrier.Network

end


/-! ### PhysicalEleven (Part16) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)
    (k : Fin n) (l : ∀ i, ↥(e i).val) (p : (D.raw l u).Positive)
    {L X H M B Z C J V U T κ η : ℝ} {R : ℕ}

noncomputable def outputPrice (j : N.capableRow A F (e k)) :=
  outerWeight δ ((D.raw l u).mean D.T G I) *
    ∑ i, (D.raw l u).p i * pricePrimitive (((D.raw l u).atPoint D.T p i).demand G I
      ⟨k,j⟩ (D.raw l u).total) ((D.raw l u).b i ⟨k,j⟩)

set_option maxHeartbeats 700000 in
theorem physicalEleven {Q : Set (S → ℝ)} (d : D.Regular Q) (hu : ∀ i, u i ∈ Q)
    (up : ∀ i j, 0 < u i j) (ub : ∀ j, j ∉ A → u k j ≤ D.cap j)
    (g : ValidPrice G L X H M) (kp : ∀ i j, 0 < (D.T i).K j)
    (bp : 0 < B) (zp : 0 < Z) (dp : 0 < δ) (rp : 0 < κ) (ep : 0 < η)
    (slot : ∀ i j, (D.T i).slot j = j.1) (donor : ∀ i j, D.donor i j = j.2.val)
    (cov : ∀ i j, 2*((D.T i).K j+(D.T i).P j) ≤ B)
    (small : ∀ i j, 2*((D.T i).K j+2*(D.T i).P j)*Z ≤ 1)
    (cover : ∀ i j, 4*(D.T i).B j ≤ B)
    (line : D.PaidLine u 0 δ G I X κ R k l)
    (sc : ∀ t, 0 < t → (∃ l, t ≤ (D.raw l u).total) → ∀ i, (D.T i).SmallScale G H t)
    (upo : 0 ≤ U)
    (sel : ∑ a ∈ I, (D.raw l u).x a ≤ C*J)
    (wt : outerWeight δ ((D.raw l u).mean D.T G I)*(D.raw l u).total ≤ V)
    (cost : 160*(∑ i, (D.raw l u).p i*((D.raw l u).atPoint D.T p i).refCost L H) +
        8*(∑ i, (D.raw l u).p i*((D.raw l u).atPoint D.T p i).creditBound) ≤ U)
    (tr : ∀ m : ℕ, m ≤ R →
      transferCost (2*√B*(L+7)) B (ScaleData.mixCost D.T X (D.raw l u).p) Z*m ≤ T)
    (j : N.capableRow A F (e k)) (src : u k j.val ≤ C*J) :
    N.rowOutput A F (u k) D.cap D.level (e k) j.val * D.outputPrice u G I δ k l p j ≤
      (∑ i : (e k).val, D.memberSlope u k l G I δ i * N.unitDrift A (u k) i.val.val j.val) +
      N.rowOutput A F (u k) D.cap D.level (e k) j.val *
        (outletRate B U V C T κ η*J + η*D.exchange u 0 k l G I δ) := by
  classical
  have b := (Finset.mem_filter.mp j.property).1
  apply unitOutput (fun i _ => up k i) ub D.level (e k) (⟨j.val,b⟩ : donors A F)
  intro i
  obtain ⟨_,_,qp,pos,path,m,mr,edges,lo,_,mem,h⟩ := line
  have z := d.closed l hu (fun i j => (up i j).le)
  let P := D.raw l u
  let y := D.memberInput u 0 k
  have w : P.x k = y (l k) := by simp [P,raw,y,memberInput]
  have same (a) : P.b a ⟨k,j⟩ = u k j.val := by
    change u ((D.T a).slot ⟨k,j⟩) (D.donor a ⟨k,j⟩) = _
    rw [slot,donor]
  have s (x) (hx : x ∈ Icc (y (path m)) (y (path 0))) :=
    sc (P.slotTime k x) (add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg (fun a _ => by
        by_cases eq : a = k
        · simp [Profile.reset,eq]
        simpa [Profile.reset,eq] using! (p.xp a).le)) (lo.trans_le hx.1))
      ⟨Function.update l k (path 0),by
        rw [← D.rawTime u k l (path 0),translateZero]
        exact add_le_add le_rfl hx.2⟩
  simp only [response,translateZero] at h
  have a := P.profileEleven D.T p k (fun _ => ⟨k,j⟩) z.prob z.mass
    (fun x => slot x _) (fun x => cov x _) (fun x => small x _) I g kp bp zp dp rp
    (fun x => cover x _) same z.cover _ _ pos path m edges mem (l k) i w h s
  have tp : 0 < P.total := (p.xp k).trans_le
    (Finset.single_le_sum (fun a _ => (p.xp a).le) (Finset.mem_univ _))
  refine elevenCost bp.le upo tp (by unfold outerWeight; positivity)
    (Finset.sum_nonneg (fun a _ => (p.xp a).le)) (up k j.val).le qp rp ep cost wt sel src ?_
  simp only [memberSlope,exchange,signedCost,response,translateZero,outputPrice]
  refine a.trans (add_le_add le_rfl ?_)
  have sq : 0 ≤ min (u k j.val) (B*P.total^2) :=
    le_min (up _ _).le (by positivity)
  have q := mul_le_mul_of_nonneg_right (tr m mr)
    (show 0 ≤ 2*√(min (u k j.val) (B*P.total^2))*√(D.exchange u 0 k l G I δ/κ) by positivity)
  simp only [exchange,signedCost,response,translateZero] at q
  unfold P at *
  linarith only [q]

end SpatialBarrier.Network.Selection

end


/-! ### SingletonWork (Part16) -/


section

namespace SpatialBarrier.Network
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u M : S → ℝ}

theorem remainingRow (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (k : F) (D : Finset ↥(N.highClasses A)) [DecidablePred (captured D)]
    (j : S) (mem : j ∈ N.capableRow A F k ∨ ∃ l ∈ k.val, Subtype.val l = j) :
    N.remainingField A F D u M n j =
      ∑ i : N.capableRow A F k, if captured D i.val then 0 else N.paidUnit A F u M n i.val j := by
  classical
  let f := fun i => if captured D i then 0 else N.paidUnit A F u M n i j
  have eq : N.remainingField A F D u M n j = ∑ i : donors A F, f i.val := by
    unfold remainingField f
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases z : captured D i.val <;> simp [z]
  rw [eq]
  refine (Finset.sum_attach (donors A F) f).trans (Eq.trans ?_ (Finset.sum_attach (N.capableRow A F k) f).symm)
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro i b t
  have z : N.faceMatrix A F u M n j i = 0 := by
    rcases mem with m|⟨l,w,rfl⟩
    · exact (rowAbsent (N := N) p ub n k b t).2 _ m
    have a := (rowAbsent (N := N) p ub n k b t).1
    rw [rowOutput,tagSum] at a
    have pos (y : k.val) (_ : y ∈ Finset.univ) : 0 ≤ N.faceMatrix A F u M n y.val.val i :=
      (N.physicalRouting A (donors A F) p ub).metzler n _ _
        ((Finset.mem_filter.mp b).2 k _ y.property)
    exact (Finset.sum_eq_zero_iff_of_nonneg pos).mp a ⟨l,w⟩ (Finset.mem_univ _)
  simp [f,paidUnit,z]

end SpatialBarrier.Network

end


/-! ### InactiveColumn (Part16) -/


section

open MeasureTheory Real
namespace SpatialBarrier.Frame.ScaleData
variable {n : ℕ} {ι : Type*} [Fintype ι] (S : ScaleData n ι)
    {G : (Fin n → ℝ) → ℝ} {L D H M t : ℝ}

theorem inactiveDemand (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (i : ι)
    (tp : 0 < t) (short : S.x (S.slot i) ≤ t) (off : S.b i ≤ S.initialCap t i) :
    S.demand G I i t (S.b i) = S.demand G I i t 0 := by
  apply integral_congr_ae
  filter_upwards [doubleSupport] with r hr
  have tr := (windowScale tp hr (mem_of_mem_nhds (bandMem tp))).1
  have kp := S.kp i
  have xp := S.pos (S.slot i)
  have y := off.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left tr.le kp) xp.le)
  have z : S.b i ≤ S.B i*(r*t)^2 := by
    refine y.trans ?_
    rw [sq,← mul_assoc (S.B i)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (S.big i).le (tp.trans tr).le)
      (short.trans tr.le) xp.le (mul_nonneg (kp.trans (S.big i).le) (tp.trans tr).le)
  simp only [demandAt,ite_eq_left z,ite_eq_left ((S.bp i).trans z),offered,probe,
    max_eq_right (sub_nonpos.mpr y),max_eq_right (sub_nonpos.mpr ((S.bp i).trans y))]

theorem inactiveColumn [DecidableEq ι] {α : Type*} [Fintype α]
    (g : ValidPrice G L D H M) (tp : 0 < t) (tu : t ≤ 1) (I : Finset (Fin n))
    {k : Fin n} (o : α → ι) (l : α → ℝ) {B K P : ℝ}
    (rows : ∀ i, S.InRow (o i) k B K P (l i)) (bp : ∀ i, 0 < S.b (o i))
    (j : α) (A : α → ℝ) (T : ℝ) (out : 0 ≤ T) (pos : ∀ i, i ≠ j → 0 ≤ A i)
    (col : ∑ i, S.w (o i)*A i = -T)
    (short : S.x k ≤ t) (off : S.b (o j) ≤ S.initialCap t (o j)) :
    (∑ i, deriv (S.donorStep G I t (o i)) 0 * (A i*S.b (o j))) +
      T*pricePrimitive (S.demand G I (o j) t) (S.b (o j)) ≤ 0 := by
  let v := S.demand G I (o j) t 0
  have mono i := S.demandMono tp tu g.smooth g.ray g.support I (o i)
  have upper (i) : S.demand G I (o i) t (S.b (o i)) ≤ v := by
    refine (mono i (bp i).le).trans_eq ?_
    unfold v
    have a := S.demandRow G I (rows i) t 0
    have b := S.demandRow G I (rows j) t 0
    rw [mul_zero] at a b
    exact a.trans b.symm
  have a (i : α) (_ : i ∈ Finset.univ) :
      deriv (S.donorStep G I t (o i)) 0 * (A i*S.b (o j)) ≤
        S.w (o i)*A i*(v*S.b (o j)) := by
    rw [(S.donorDemand tp (o i) I (bp i) g.support g.smooth g.ray
      (fun x => (abs_of_nonneg (g.bound x).1).trans_le (g.bound x).2)).deriv]
    by_cases e : i = j
    · subst i
      rw [S.inactiveDemand G I _ tp (by rw [(rows j).2.1];exact short) off]
      unfold v
      exact le_of_eq (by ring)
    rw [← mul_assoc,mul_right_comm _ _ (A i),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (upper i) (bp j).le)
      (mul_nonneg (S.wp _) (pos i e))
  have b := priceSupport _ (mono j) 0 (S.b (o j))
  rw [show pricePrimitive (S.demand G I (o j) t) 0 = 0 by simp [pricePrimitive],
    zero_add,sub_zero] at b
  refine (add_le_add (Finset.sum_le_sum a) (mul_le_mul_of_nonneg_left b out)).trans ?_
  rw [← Finset.sum_mul,col]
  unfold v
  exact le_of_eq (by ring)

end SpatialBarrier.Frame.ScaleData

end


/-! ### RowRestriction (Part16) -/


section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {M u : S → ℝ} {n : ℕ}

theorem restrictLength (p : ∀ j, j ∉ A → 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (l : S → ℝ) (lp : ∀ i, 0 < l i)
    (len : ∀ i, ∑ j, N.faceMatrix A F u M n i j * l j ≤ -1)
    (T : Finset S) (i : T) : ∑ j : T, N.faceMatrix A F u M n i.val j.val * l j.val ≤ -1 := by
  let f := fun j => N.faceMatrix A F u M n i.val j * l j
  have h := N.physicalRouting A (donors A F) p ub
  refine (Finset.sum_attach T f).trans_le ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ T) ?_).trans (len i.val))
  intro j _ m
  exact mul_nonneg (h.metzler n _ _ (fun q => m (q ▸ i.property))) (lp j).le

theorem restrictColumn {Y : A → F → ℕ}
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) j (Y j))
    (p : ∀ j, j ∉ A → 0 < u j) (ub : ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (k : F) (i : N.capableRow A F k) :
    ∑ j : N.capableRow A F k, N.faceYield A F u M n j.val k *
      N.faceMatrix A F u M n j.val i.val = -N.rowOutput A F u M n k i.val := by
  classical
  have b : i.val ∈ donors A F := (Finset.mem_filter.mp i.property).1
  exact (Finset.sum_attach _ (fun j => N.faceYield A F u M n j k *
    N.faceMatrix A F u M n j i.val)).trans (capableColumn c p ub n k i.val b)

end SpatialBarrier.Network

end


/-! ### PhysicalBudget (Part16) -/


section

open SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    [Fintype ι] [DecidableEq ι] {N : Network S E} {A : Finset S}
    {F : Finset (Finset A)} {M : S → ℝ} {m : ℕ}

theorem physicalBudget {Y : A → F → ℕ}
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) j (Y j))
    (u : Fin m → S → ℝ) (p : ∀ k j, j ∉ A → 0 < u k j)
    (ub : ∀ k j, j ∉ A → u k j ≤ M j)
    (n : ℕ) (k : Fin m → F) (l : Fin m → S → ℝ) (lp : ∀ a i, 0 < l a i)
    (len : ∀ a i, ∑ j, N.faceMatrix A F (u a) M n i j * l a j ≤ -1)
    (X : ScaleData m ι) (e : (Σ a, ↥(N.capableRow A F (k a))) ≃ ι)
    (w : ∀ a i, X.w (e ⟨a,i⟩) = N.faceYield A F (u a) M n i.val (k a))
    (B K P : Fin m → ℝ)
    (rows : ∀ a i, X.InRow (e ⟨a,i⟩) a (B a) (K a) (P a) (l a i.val))
    (bp : ∀ i, 0 < X.b i) {r : ℝ} (pay : ∀ a i, r*l a i ≤ 1)
    {G : (Fin m → ℝ) → ℝ} {L D H W t : ℝ}
    (g : ValidPrice G L D H W) (tp : 0 < t) (tu : t ≤ 1) (I : Finset (Fin m)) :
    r*(∑ i, X.w i*X.reserve G I i t) ≤
      ∑ a, ((∑ i : N.capableRow A F (k a), deriv (X.donorStep G I t (e ⟨a,i⟩)) 0 *
        ∑ j : N.capableRow A F (k a), N.faceMatrix A F (u a) M n i.val j.val * X.b (e ⟨a,j⟩)) +
        ∑ j : N.capableRow A F (k a), N.rowOutput A F (u a) M n (k a) j.val *
          pricePrimitive (X.demand G I (e ⟨a,j⟩) t) (X.b (e ⟨a,j⟩))) := by
  let T := fun a => N.capableRow A F (k a)
  let R := fun a (i j : T a) => N.faceMatrix A F (u a) M n i.val j.val
  let h := fun a (i : T a) => -(∑ j : T a, R a i j*l a j.val)
  refine X.combinedBudget g tp tu I e id B K P (fun a i => l a i.val)
    (fun a j => N.rowOutput A F (u a) M n (k a) j.val) h R rows ?_ ?_ ?_ bp r ?_
  · intro a i j z
    exact (N.physicalRouting A (donors A F) (p a) (ub a)).metzler n _ _
      (fun b => z (Subtype.ext b))
  · intro a i
    exact (neg_neg _).symm
  · intro a i
    simp only [w]
    exact restrictColumn c (p a) (ub a) n (k a) i
  · intro a i
    exact (pay a i.val).trans (le_neg.mpr (restrictLength (p a) (ub a) (l a)
      (lp a) (len a) (T a) i))

end SpatialBarrier.Network

end


/-! ### RemainingBudget (Part16) -/


section

open SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    [Fintype ι] [DecidableEq ι] {N : Network S E} {A : Finset S}
    {F : Finset (Finset A)} {M : S → ℝ} {m : ℕ}

theorem remainingBudget {Y : A → F → ℕ}
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) j (Y j))
    (u : Fin m → S → ℝ) (p : ∀ k j, j ∉ A → 0 < u k j)
    (ub : ∀ k j, j ∉ A → u k j ≤ M j)
    (n : ℕ) (k : Fin m → F) (l : Fin m → S → ℝ) (lp : ∀ a i, 0 < l a i)
    (len : ∀ a i, ∑ j, N.faceMatrix A F (u a) M n i j * l a j ≤ -1)
    (X : ScaleData m ι) (e : (Σ a, ↥(N.capableRow A F (k a))) ≃ ι)
    (w : ∀ a i, X.w (e ⟨a,i⟩) = N.faceYield A F (u a) M n i.val (k a))
    (B K P : Fin m → ℝ)
    (rows : ∀ a i, X.InRow (e ⟨a,i⟩) a (B a) (K a) (P a) (l a i.val))
    (bp : ∀ i, 0 < X.b i) {r : ℝ} (pay : ∀ a i, r*l a i ≤ 1)
    {G : (Fin m → ℝ) → ℝ} {L D H W t : ℝ}
    (g : ValidPrice G L D H W) (tp : 0 < t) (tu : t ≤ 1) (I : Finset (Fin m))
    (short : ∀ a, X.x a ≤ t)
    (skip : S → Prop) [DecidablePred skip]
    (off : ∀ a (i : N.capableRow A F (k a)), skip i.val → X.b (e ⟨a,i⟩) ≤ X.initialCap t (e ⟨a,i⟩)) :
    r*(∑ i, X.w i*X.reserve G I i t) ≤
      ∑ a, ∑ j : N.capableRow A F (k a), if skip j.val then 0 else
        (∑ i : N.capableRow A F (k a), deriv (X.donorStep G I t (e ⟨a,i⟩)) 0 *
          (N.faceMatrix A F (u a) M n i.val j.val * X.b (e ⟨a,j⟩))) +
        N.rowOutput A F (u a) M n (k a) j.val *
          pricePrimitive (X.demand G I (e ⟨a,j⟩) t) (X.b (e ⟨a,j⟩)) := by
  classical
  refine (physicalBudget c u p ub n k l lp len X e w B K P rows bp pay g tp tu I).trans ?_
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · rename_i b
    have h := N.physicalRouting A (donors A F) (p a) (ub a)
    refine X.inactiveColumn g tp tu I (fun i => e ⟨a,i⟩) (fun i => l a i.val)
      (rows a) (fun i => bp _) j (fun i => N.faceMatrix A F (u a) M n i.val j.val)
      _ ?_ ?_ ?_ (short a) (off a j b)
    · unfold rowOutput
      refine Finset.sum_nonneg fun i _ => ?_
      by_cases z : i = j.val
      · rw [z,tagOff _ (Finset.mem_filter.mp j.property).1,zero_mul]
      exact mul_nonneg (by unfold tag; split <;> norm_num) (h.metzler n _ _ z)
    · exact fun i ne => h.metzler n _ _ (fun z => ne (Subtype.ext z))
    simp only [w]
    exact restrictColumn c (p a) (ub a) n (k a) j
  exact le_rfl

end SpatialBarrier.Network

end


/-! ### BudgetWork (Part16) -/


section

open SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    [Fintype ι] [DecidableEq ι] {N : Network S E} {A : Finset S}
    {F : Finset (Finset A)} {M : S → ℝ} {m : ℕ}

theorem budgetWork {Y : A → F → ℕ}
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) j (Y j))
    (u : Fin m → S → ℝ) (p : ∀ k j, j ∉ A → 0 < u k j)
    (ub : ∀ k j, j ∉ A → u k j ≤ M j)
    (n : ℕ) (k : Fin m → F) (l : Fin m → S → ℝ) (lp : ∀ a i, 0 < l a i)
    (len : ∀ a i, ∑ j, N.faceMatrix A F (u a) M n i j * l a j ≤ -1)
    (X : ScaleData m ι) (e : (Σ a, ↥(N.capableRow A F (k a))) ≃ ι)
    (w : ∀ a i, X.w (e ⟨a,i⟩) = N.faceYield A F (u a) M n i.val (k a))
    (B K P : Fin m → ℝ)
    (rows : ∀ a i, X.InRow (e ⟨a,i⟩) a (B a) (K a) (P a) (l a i.val))
    (bp : ∀ i, 0 < X.b i) {r : ℝ} (pay : ∀ a i, r*l a i ≤ 1)
    {G : (Fin m → ℝ) → ℝ} {L D H W t : ℝ}
    (g : ValidPrice G L D H W) (tp : 0 < t) (tu : t ≤ 1) (I : Finset (Fin m))
    (short : ∀ a, X.x a ≤ t)
    (D₀ : Finset ↥(N.highClasses A)) [DecidablePred (captured D₀)]
    (b : ∀ a (i : N.capableRow A F (k a)), X.b (e ⟨a,i⟩) = u a i.val)
    (off : ∀ a (i : N.capableRow A F (k a)), captured D₀ i.val → X.b (e ⟨a,i⟩) ≤ X.initialCap t (e ⟨a,i⟩)) :
    r*(∑ i, X.w i*X.reserve G I i t) ≤
      ∑ a, ((∑ i : N.capableRow A F (k a), X.donorBase G I (e ⟨a,i⟩) t *
        N.remainingField A F D₀ (u a) M n i.val) +
        ∑ j : N.capableRow A F (k a), if captured D₀ j.val then 0 else
          N.rowOutput A F (u a) M n (k a) j.val *
            pricePrimitive (X.demand G I (e ⟨a,j⟩) t) (X.b (e ⟨a,j⟩))) := by
  classical
  refine (remainingBudget c u p ub n k l lp len X e w B K P rows bp pay g tp tu I
    short (captured D₀) off).trans_eq ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  have eq (i : N.capableRow A F (k a)) :=
    remainingRow (N := N) (p a) (ub a) n (k a) D₀ i.val (.inl i.property)
  have base (i) : deriv (X.donorStep G I t i) 0 = X.donorBase G I i t :=
    (X.donorNumerator tp i I (bp _) g.support g.smooth g.ray
      (fun x => (abs_of_nonneg (g.bound x).1).trans_le (g.bound x).2)).deriv
  simp_rw [eq,Finset.mul_sum,base]
  rw [Finset.sum_comm (f := fun i j : N.capableRow A F (k a) =>
    X.donorBase G I (e ⟨a,i⟩) t * (if captured D₀ j.val then 0
      else N.paidUnit A F (u a) M n j.val i.val)),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases z : captured D₀ j.val <;> simp [z,paidUnit,b]

end SpatialBarrier.Network

end


/-! ### PatchBudget (Part16) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network
variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P) (χ : (S → ℝ) → ℝ)
    {G : (Fin n → ℝ) → ℝ} {L X H W γ : ℝ}
    (u : Fin n → S → ℝ) (l : ∀ k, (e k).val)

def PatchData.PatchBill (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (D : Finset ↥(N.highClasses A)) [DecidablePred (captured D)] (γ : ℝ) (a : Fin n → β) : Prop :=
    let T := d.selection e p r kp big pp χ
    let f := T.raw l u
    ∀ h : f.Positive, f.p a ≠ 0 → f.total ≤ 1 →
      let Z := f.atPoint T.T h a
      (∀ j : PatchColumns N A F e, captured D j.2.val → Z.b j ≤ Z.initialCap f.total j) →
      γ*(∑ i, Z.w i*Z.reserve G I i f.total) ≤
      ∑ k, ((∑ i : N.capableRow A F (e k), Z.donorBase G I ⟨k,i⟩ f.total *
        N.remainingField A F D (u k) M m i.val) +
        ∑ j : N.capableRow A F (e k), if captured D j.val then 0 else
          N.rowOutput A F (u k) M m (e k) j.val *
            pricePrimitive (Z.demand G I ⟨k,j⟩ f.total) (Z.b ⟨k,j⟩))

theorem PatchData.patchBudget [Nonempty (Fin n)] {Y : A → F → ℕ}
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun x (k : F) => x ∈ k.val) j (Y j))
    (up : ∀ a i, 0 < u a i) (ub : ∀ a i, i ∉ A → u a i ≤ M i)
    (g : ValidPrice G L X H W) (I : Finset (Fin n))
    (D : Finset ↥(N.highClasses A)) [DecidablePred (captured D)]
    (pay : ∀ y i, γ*d.length y i ≤ 1) (a : Fin n → β) :
    d.PatchBill e p r kp big pp χ u l G I D γ a := by
  unfold PatchBill
  intro T f h pos tu Z off
  change (∏ k, d.weight (a k) (u k)) ≠ 0 at pos
  have len (k : Fin n) := d.paid (a k) (u k) (fun z => pos
    (Finset.prod_eq_zero (Finset.mem_univ k) z))
  have tp : 0 < f.total := by
    obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
    exact (h.xp i).trans_le (Finset.single_le_sum (fun j _ => (h.xp j).le) (Finset.mem_univ _))
  refine budgetWork c u (fun a i _ => up a i) ub m e (fun k => d.length (a k))
    (fun k => d.lp (a k)) len Z (Equiv.refl _) (fun _ _ => rfl) (fun _ => B)
    (fun _ => K) (fun _ => P) ?_ (fun i => h.bp a i) (fun k => pay (a k)) g tp tu I
    (fun i => Finset.single_le_sum (fun j _ => (h.xp j).le) (Finset.mem_univ i))
    D (fun _ _ => rfl) (fun k j => off ⟨k,j⟩)
  intro k i
  exact ⟨d.lp _ _,rfl,mul_comm B _,mul_comm K _,mul_comm P _⟩

end SpatialBarrier.Network

end


/-! ### WeightedBudget (Part16) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network
variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P) (χ : (S → ℝ) → ℝ)
    {G : (Fin n → ℝ) → ℝ} {L X H W γ : ℝ}
    (u : Fin n → S → ℝ) (l : ∀ k, (e k).val)

def PatchData.WeightedBill (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (D : Finset ↥(N.highClasses A)) [DecidablePred (captured D)] (γ : ℝ) (δ : ℝ) : Prop :=
    let T := d.selection e p r kp big pp χ
    let f := T.raw l u
    ∀ h : f.Positive, f.total ≤ 1 →
      (∀ a (j : PatchColumns N A F e), captured D j.2.val →
        f.b a j ≤ (f.atPoint T.T h a).initialCap f.total j) →
      γ*(∑ k, T.slotReserve u G I δ k l h) +
        (∑ k, T.slopeAt u G I 0 δ k l *
          (N.remainingField A F D (u k) M m (l k).val.val / T.prob k (u k) (l k))) ≤
        (∑ k, T.slotDrift u G I δ k l h (N.remainingField A F D (u k) M m)) +
        ∑ k, ∑ j : N.capableRow A F (e k), if captured D j.val then 0 else
          N.rowOutput A F (u k) M m (e k) j.val * T.outputPrice u G I δ k l h j

set_option maxHeartbeats 900000 in
theorem PatchData.weightedBudget [Nonempty (Fin n)] {Y : A → F → ℕ}
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun x (k : F) => x ∈ k.val) j (Y j))
    (up : ∀ a i, 0 < u a i) (ub : ∀ a i, i ∉ A → u a i ≤ M i)
    (g : ValidPrice G L X H W) (I : Finset (Fin n))
    (D : Finset ↥(N.highClasses A)) [DecidablePred (captured D)]
    (pay : ∀ y i, γ*d.length y i ≤ 1) (δ : ℝ) :
    d.WeightedBill e p r kp big pp χ u l G I D γ δ := by
  unfold WeightedBill
  intro T f h tu off
  let Z := f.atPoint T.T h
  let w := outerWeight δ (f.mean T.T G I)
  let S := fun (a : Fin n → β) (k : Fin n) => ∑ j : N.capableRow A F (e k),
    (Z a).w ⟨k,j⟩ * (Z a).reserve G I ⟨k,j⟩ f.total
  let B₀ := fun (a : Fin n → β) (k : Fin n) => ∑ j : N.capableRow A F (e k),
    (Z a).donorBase G I ⟨k,j⟩ f.total * N.remainingField A F D (u k) M m j.val
  let C := fun (a : Fin n → β) (k : Fin n) => ∑ j : N.capableRow A F (e k),
    if captured D j.val then 0 else N.rowOutput A F (u k) M m (e k) j.val *
      pricePrimitive ((Z a).demand G I ⟨k,j⟩ f.total) ((Z a).b ⟨k,j⟩)
  have total : (∑ a, f.p a*(γ*∑ k, S a k)) ≤
      ∑ a, f.p a*(∑ k, (B₀ a k+C a k)) := by
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases b : f.p a = 0
    · simp [b]
    have t := d.patchBudget e p r kp big pp χ u l c up ub g I D pay a h b tu (off a)
    rw [Fintype.sum_sigma] at t
    exact mul_le_mul_of_nonneg_left t (show 0 ≤ ∏ i, d.weight (a i) (u i) from Finset.prod_nonneg fun i _ => d.wp (a i) (u i))
  have sw (v : (Fin n → β) → Fin n → ℝ) :
      (∑ a, f.p a*(∑ k, v a k)) = ∑ k, ∑ a, f.p a*v a k := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  have cost (k : Fin n) :
      (∑ j : N.capableRow A F (e k), if captured D j.val then 0 else
        N.rowOutput A F (u k) M m (e k) j.val * T.outputPrice u G I δ k l h j) =
        w * ∑ a, f.p a*C a k := by
    unfold C
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases b : captured D j.val
    · simp [b]
    simp only [ite_eq_right b,Selection.outputPrice,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold w Z f
    ring_nf
    rfl
  simp only [Finset.sum_add_distrib,mul_left_comm (f.p _) γ,← Finset.mul_sum _ _ γ,
    mul_add] at total
  rw [sw S,sw B₀,sw C] at total
  have z := mul_le_mul_of_nonneg_left total (show 0 ≤ w by unfold w outerWeight; positivity)
  rw [mul_left_comm w γ,mul_add,Finset.mul_sum _ _ w,Finset.mul_sum _ _ w,Finset.mul_sum _ _ w] at z
  simp only [Selection.slotDrift,Finset.sum_add_distrib,cost]
  rw [add_comm (γ*_ ),add_assoc]
  exact add_le_add le_rfl z

end SpatialBarrier.Network

end


/-! ### TerminalResample (Part16) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection
variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)
    (k : Fin n) (l : ∀ i, ↥(e i).val)
    {U : Set (S → ℝ)}

theorem terminalResample (d : D.Regular U) (hu : ∀ i, u i ∈ U)
    (up : ∀ i, i ∉ A → 0 < u k i) (ub : ∀ i, i ∉ A → u k i ≤ D.cap i)
    (T : Finset ↥(N.highClasses A)) [DecidablePred (captured T)] :
    (independent (D.shares u d hu)).avg (fun l =>
      D.slopeAt u G I 0 δ k l *
        (N.remainingField A F T (u k) D.cap D.level (l k).val.val/D.prob k (u k) (l k))) =
    (independent (D.shares u d hu)).avg (fun l =>
      ∑ j : N.capableRow A F (e k), if captured T j.val then 0 else
        ∑ i : (e k).val, D.memberSlope u k l G I δ i * N.unitDrift A (u k) i.val.val j.val) := by
  classical
  rw [← resample (D.shares u d hu) k]
  refine Finset.sum_congr rfl fun l _ => congrArg ((independent (D.shares u d hu)).w l * ·) ?_
  have b (i : (e k).val) : D.slopeAt u G I 0 δ k (Function.update l k i) =
      D.memberSlope u k l G I δ i := by
    simp only [slopeAt,Function.update_self,memberSlope]
    rw [D.responseFixed u 0 k (Function.update l k i) G I l
      (fun j ne => Function.update_of_ne ne _ _)]
  have a (i : (e k).val) : (D.shares u d hu k).w i *
      (D.memberSlope u k l G I δ i *
        (N.remainingField A F T (u k) D.cap D.level i.val.val / D.prob k (u k) i)) =
      ∑ j : N.capableRow A F (e k), if captured T j.val then 0 else
        D.memberSlope u k l G I δ i * N.unitDrift A (u k) i.val.val j.val := by
    rw [mul_left_comm,show (D.shares u d hu k).w i = D.prob k (u k) i from rfl,
      mul_div_cancel₀ _ (d.share k _ (hu k) i).1.ne',
      remainingRow up ub D.level (e k) T _ (.inr ⟨i.val,i.property,rfl⟩),Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have m := (Finset.mem_filter.mp j.property).1
    have ne := (Finset.mem_filter.mp m).2 (e k) i.val i.property
    rw [paidUnit,faceMatrix,(N.physicalRouting A (donors A F) up ub).column D.level m,ite_eq_right ne,
      sub_zero,unitDrift]
    split <;> simp
  simp only [avg,Function.update_self,b,a]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases z : captured T j.val <;> simp [z]

end SpatialBarrier.Network.Selection

end


/-! ### RowError (Part16) -/


section

namespace SpatialBarrier.Network
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u M : S → ℝ}

theorem outputRange (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (k : F) (i : N.capableRow A F k) :
    0 ≤ N.rowOutput A F u M n k i.val ∧
      N.rowOutput A F u M n k i.val ≤ N.rowOutput A F M M n k i.val := by
  classical
  have mp := fun i b => (p i b).trans_le (ub i b)
  have a := (Finset.mem_filter.mp i.property).1
  rw [rowSupply p ub n k a,rowSupply mp (fun _ _ => le_rfl) n k a]
  have pos (e : E) : 0 ≤ charge (projection A (N.dst e)) (fun j => tag A F j k) := by
    apply Finset.sum_nonneg
    intro j _
    simp only [tag]
    split <;> simp
  constructor
  · refine Finset.sum_nonneg fun e _ => mul_nonneg ?_ (pos e)
    unfold singletonRates
    split
    · exact (N.fluxPos (residentPos A p) e).le
    exact le_rfl
  refine Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right ?_ (pos e)
  unfold singletonRates
  split
  · apply mul_le_mul_of_nonneg_left _ (N.positive e).le
    refine Finset.prod_le_prod₀ (fun j _ => pow_nonneg (residentPos A p j).le _)
      (fun j _ => pow_le_pow_left₀ (residentPos A p j).le ?_ _)
    by_cases h : j ∈ A
    · simp [residentPart,h]
    simpa [residentPart,h] using! ub j h
  exact le_rfl

noncomputable def outputMax (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (M : S → ℝ) (n : ℕ) :=
  ∑ k : F, ∑ i : N.capableRow A F k, |N.rowOutput A F M M n k i.val|

theorem rowError (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (k : F) (skip : S → Prop) [DecidablePred skip]
    (v w : N.capableRow A F k → ℝ) {R : ℝ} (rp : 0 ≤ R)
    (each : ∀ i : N.capableRow A F k, ¬ skip i.val →
      N.rowOutput A F u M n k i.val*v i ≤ w i + N.rowOutput A F u M n k i.val*R) :
    (∑ i : N.capableRow A F k, if skip i.val then 0 else N.rowOutput A F u M n k i.val*v i) ≤
      (∑ i : N.capableRow A F k, if skip i.val then 0 else w i) + N.outputMax A F M n * R := by
  classical
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun k : F => ∑ i : N.capableRow A F k,
      |N.rowOutput A F M M n k i.val|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)) rp))
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact le_add_of_nonneg_right (by positivity)
  rename_i b
  exact (each i b).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((outputRange p ub n k i).2.trans (le_abs_self _)) rp))

end SpatialBarrier.Network

end


/-! ### AverageBudget (Part16) -/


section

open SpatialBarrier.FinLaw
open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network
variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P) (χ : (S → ℝ) → ℝ)
    {G : (Fin n → ℝ) → ℝ} {L X H W γ : ℝ}
    (u : Fin n → S → ℝ) (l : ∀ k, (e k).val)


set_option maxHeartbeats 1100000 in
theorem PatchData.averageBudget (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (D : Finset ↥(N.highClasses A)) [DecidablePred (captured D)]
    (γ δ η Z : ℝ)
    (up : ∀ a i, 0 < u a i) (ub : ∀ a i, i ∉ A → u a i ≤ M i)
    (hu : ∀ i, u i ∈ U)
    {T : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    (eq : T = d.selection e p r kp big pp χ)
    (reg : T.Regular U) (ppos : ∀ l, (T.raw l u).Positive)
    (tu : ∀ l, (T.raw l u).total ≤ 1)
    (off : ∀ l a (j : PatchColumns N A F e), captured D j.2.val →
        (T.raw l u).b a j ≤ ((T.raw l u).atPoint T.T (ppos l) a).initialCap (T.raw l u).total j)
    (budget : ∀ l, d.WeightedBill e p r kp big pp χ u l G I D γ δ)
    (pos : ∀ k l, 0 ≤ Z + η*T.exchange u 0 k l G I δ)
    (out : ∀ k l (j : N.capableRow A F (e k)), ¬captured D j.val →
      N.rowOutput A F (u k) M m (e k) j.val * T.outputPrice u G I δ k l (ppos l) j ≤
        (∑ i : (e k).val, T.memberSlope u k l G I δ i * N.unitDrift A (u k) i.val.val j.val) +
        N.rowOutput A F (u k) M m (e k) j.val * (Z + η*T.exchange u 0 k l G I δ)) :
    γ*(independent (T.shares u reg hu)).avg (fun l => ∑ k, T.slotReserve u G I δ k l (ppos l)) ≤
      (independent (T.shares u reg hu)).avg (fun l =>
        ∑ k, T.slotDrift u G I δ k l (ppos l) (N.remainingField A F D (u k) M m)) +
      N.outputMax A F M m * (n*Z + η*(independent (T.shares u reg hu)).avg
        (T.commonCost u 0 δ G I)) := by
  subst T
  let T := d.selection e p r kp big pp χ
  let law := independent (T.shares u reg hu)
  let V := fun l (k : Fin n) => ∑ j : N.capableRow A F (e k), if captured D j.val then 0 else
    ∑ i : (e k).val, T.memberSlope u k l G I δ i * N.unitDrift A (u k) i.val.val j.val
  let L₀ := fun (l : ∀ k, (e k).val) (k : Fin n) => T.slopeAt u G I 0 δ k l *
    (N.remainingField A F D (u k) M m (l k).val.val / T.prob k (u k) (l k))
  have same : law.avg (fun l => ∑ k, L₀ l k) = law.avg (fun l => ∑ k, V l k) := by
    rw [sumAvg,sumAvg]
    exact Finset.sum_congr rfl fun k _ =>
      T.terminalResample u G I δ k reg hu (fun i _ => up k i) (ub k) D
  have one (l) : γ*(∑ k, T.slotReserve u G I δ k l (ppos l)) + (∑ k, L₀ l k) ≤
      (∑ k, T.slotDrift u G I δ k l (ppos l) (N.remainingField A F D (u k) M m)) +
      ((∑ k, V l k) + N.outputMax A F M m * (n*Z + η*T.commonCost u 0 δ G I l)) := by
    refine (budget l (ppos l) (tu l) (off l)).trans (add_le_add le_rfl ?_)
    have a := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
      rowError (N := N) (fun i _ => up k i) (ub k) m (e k) (captured D)
        (T.outputPrice u G I δ k l (ppos l)) (fun j =>
          ∑ i : (e k).val, T.memberSlope u k l G I δ i * N.unitDrift A (u k) i.val.val j.val)
        (pos k l) (out k l)
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a
    exact a
  have z := law.mono one
  rw [law.add,law.mul,same,law.add,law.add,law.mul,law.add,law.const,law.mul] at z
  change γ*law.avg _ ≤ law.avg _ + _ * (_ + η*law.avg _)
  linarith only [z]

end SpatialBarrier.Network

end


/-! ### OutputCeiling (Part16) -/


section

open Real Set
namespace SpatialBarrier.Frame
variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    (S : ∀ i, ScaleData n (ι i)) {L H X B Z : ℝ}

noncomputable def refCeiling (L H : ℝ) :=
  160*(∑ i, (S i).refCost L H) + 8*(∑ i, (S i).creditBound)

theorem refLimit (lp : 0 ≤ L) (P : Profile n ι) (p : P.Positive)
    (w : ∀ i j, P.w i j ≤ (S i).w j) (pos : ∀ i, 0 ≤ P.p i) (mass : ∑ i, P.p i = 1) :
    0 ≤ refCeiling S L H ∧
    160*(∑ i, P.p i*(P.atPoint S p i).refCost L H) +
      8*(∑ i, P.p i*(P.atPoint S p i).creditBound) ≤ refCeiling S L H := by
  have pu (i) : P.p i ≤ 1 := (Finset.single_le_sum (fun i _ => pos i)
    (Finset.mem_univ i)).trans_eq mass
  unfold refCeiling
  constructor
  · exact add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ =>
      (S i).refCostPos lp)) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ => (S i).creditNonneg))
  exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      (mul_le_of_le_one_left ((P.atPoint S p i).refCostPos lp) (pu i)).trans
        ((P.cover S p w i).reference lp)) (by norm_num))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
      (mul_le_of_le_one_left ((P.atPoint S p i).creditNonneg) (pu i)).trans
        (P.cover S p w i).credit) (by norm_num))

noncomputable def pathCeiling (B Z L X : ℝ) (R : ℕ) :=
  transferCost (2*√B*(L+7)) B (∑ i, (S i).curveMax X) Z*R

theorem pathLimit (lp : 0 ≤ L) (zp : 0 < Z) {w : J → ℝ} {R m : ℕ} (mr : m ≤ R)
    (bound : ScaleData.mixCost S X w ≤ ∑ i, (S i).curveMax X) :
    transferCost (2*√B*(L+7)) B (ScaleData.mixCost S X w) Z*m ≤ pathCeiling S B Z L X R := by
  unfold pathCeiling transferCost
  refine (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg m)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr mr) (by positivity))
  gcongr

end SpatialBarrier.Frame

end


/-! ### SingletonBudget (Part16) -/


section

open SpatialBarrier.FinLaw
open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network
variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P) (χ : (S → ℝ) → ℝ)
    {G : (Fin n → ℝ) → ℝ} {L X H W γ : ℝ}
    (u : Fin n → S → ℝ) (l : ∀ k, (e k).val)


set_option maxHeartbeats 1300000 in
theorem PatchData.singletonBudget [Nonempty (Fin n)] {Y : A → F → ℕ}
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun x (k : F) => x ∈ k.val) j (Y j)) (g : ValidPrice G L X H W) (I : Finset (Fin n))
    (D : Finset ↥(N.highClasses A)) [DecidablePred (captured D)]
    (γ δ η Z : ℝ) {J C V A₀ β₀ κ : ℝ} {R : ℕ}
    (pay : ∀ y i, γ*d.length y i ≤ 1)
    (up : ∀ a i, 0 < u a i) (ub : ∀ a i, i ∉ A → u a i ≤ M i)
    (hu : ∀ i, u i ∈ U)
    {T : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    (eq : T = d.selection e p r kp big pp χ)
    (reg : T.Regular U) (ppos : ∀ l, (T.raw l u).Positive)
    (tu : ∀ l, (T.raw l u).total ≤ 1)
    (off : ∀ l a (j : PatchColumns N A F e), captured D j.2.val →
        (T.raw l u).b a j ≤ ((T.raw l u).atPoint T.T (ppos l) a).initialCap (T.raw l u).total j)
    (ap : 0 < A₀) (bp : 0 < β₀) (dp : 0 < δ) (rp : 0 < κ) (ep : 0 < η)
    (cp : 0 ≤ C) (vp : 0 ≤ V) (jp : 0 ≤ J)
    (cov : ∀ i j, 2*((T.T i).K j+(T.T i).P j) ≤ A₀)
    (small : ∀ i j, 2*((T.T i).K j+2*(T.T i).P j)*β₀ ≤ 1)
    (cover : ∀ i j, 4*(T.T i).B j ≤ A₀)
    (line : ∀ k l, T.PaidLine u 0 δ G I X κ R k l)
    (sc : ∀ t, 0 < t → (∃ l, t ≤ (T.raw l u).total) → ∀ i, (T.T i).SmallScale G H t)
    (sel : ∀ l, ∑ a ∈ I, (T.raw l u).x a ≤ C*J)
    (wt : ∀ l, outerWeight δ ((T.raw l u).mean T.T G I)*(T.raw l u).total ≤ V)
    (src : ∀ k (j : N.capableRow A F (e k)), ¬captured D j.val → u k j.val ≤ C*J)
    (cost : Z = outletRate A₀ (refCeiling T.T L H) V C (pathCeiling T.T A₀ β₀ L X R) κ η*J) :
    γ*(independent (T.shares u reg hu)).avg (fun l => ∑ k, T.slotReserve u G I δ k l (ppos l)) ≤
      (independent (T.shares u reg hu)).avg (fun l =>
        ∑ k, T.slotDrift u G I δ k l (ppos l) (N.remainingField A F D (u k) M m)) +
      N.outputMax A F M m * (n*Z + η*(independent (T.shares u reg hu)).avg
        (T.commonCost u 0 δ G I)) := by
  subst Z
  have ref (l) := refLimit T.T (H := H) g.lp (T.raw l u) (ppos l)
    (reg.closed l hu (fun i j => (up i j).le)).cover
    (reg.closed l hu (fun i j => (up i j).le)).prob
    (reg.closed l hu (fun i j => (up i j).le)).mass
  refine d.averageBudget e p r kp big pp χ u G I D γ δ η _ up ub hu eq reg ppos tu off ?_ ?_ ?_
  · exact fun l => d.weightedBudget e p r kp big pp χ u l c up ub g I D pay δ
  · intro k l
    have a := (ref l).1
    have b := (line k l).2.2.1
    unfold outletRate
    positivity
  intro k l j b
  have a := line k l
  subst T
  exact (d.selection e p r kp big pp χ).physicalEleven u G I δ k l (ppos l)
    reg hu up (ub k) g (d.kpos e kp big pp) ap bp dp rp ep (fun _ _ => rfl) (fun _ _ => rfl)
    cov small cover a sc (ref l).1 (sel l) (wt l) (ref l).2
    (fun _ mr => pathLimit _ g.lp bp mr a.2.1) j (src k j b)

end SpatialBarrier.Network

end

/-! ### SamplePayment (Part17) -/


section

open SpatialBarrier.FinLaw SpatialBarrier.Entry
open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network
variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    {G : (Fin n → ℝ) → ℝ} {L X H W γ κ ρ B₀ C : ℝ} {R : ℕ} {q : S → ℝ}

def PatchData.SamplePayment (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (q : S → ℝ) (κ L X H ρ W B₀ : ℝ) (R : ℕ) (C γ : ℝ) : Prop :=
  let D := d.selection e p r kp big pp (fun _ => 1)
  ∃ Z ≥ (0:ℝ), ∀ (reg : D.Regular U) (u : Fin n → S → ℝ) (z : S → ℝ)
    (s δ : ℝ) (a₀ : Fin n → β) (T : Finset ↥(N.highClasses A)),
    0 < δ → D.PlateauData U q M κ s G I L X H ρ W B₀ R δ u →
    ∀ (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j),
    (∀ c ∈ T, ∀ x, N.linked A (highRoot c) x → 2 ≤ ∑ i ∈ A, x i →
      ∀ j, 0 < x j → ¬ N.Marked A j) →
    (∀ l a (j : PatchColumns N A F e), captured T j.2.val →
      (D.raw l u).b a j ≤ ((D.raw l u).atPoint D.T (reg.positive l hu up) a).initialCap
        (D.raw l u).total j) →
    (∀ l, ∑ i ∈ I, (D.raw l u).x i ≤ C*joint N q z u) →
    (∀ k (j : N.capableRow A F (e k)), ¬captured T j.val → u k j.val ≤ C*joint N q z u) →
    let law := independent (D.shares u reg hu)
    (∑ l, fderiv ℝ (fun y => (D.raw l y).kernel D.T G I δ) u (N.field ∘ u)) ≤
      Z*joint N q z u - (1/2)*law.avg (D.commonCost u 0 δ G I) -
        γ*law.avg (fun l => ∑ k, D.slotReserve u G I δ k l (reg.positive l hu up)) -
        law.avg (fun l => d.extraPrice e p r kp big pp (fun _ => 1) reg u hu up l G I δ a₀) -
        law.avg (fun l => ∑ k, (D.slotDrift u G I δ k l (reg.positive l hu up)
          (N.signedPart A T (u k)) + D.slotExtra u G I δ k l))

end SpatialBarrier.Network

end


/-! ### EntryPrepared (Part17) -/


section

open Filter Topology Set Real MeasureTheory
namespace SpatialBarrier.Entry
open SpatialBarrier.Frame Correction Network

universe us uo
variable {S : Type us} {E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M q d : S → ℝ} {m : ℕ} {κ : ℝ}
    (C : PatchData N A F (fun i => M i+2) m (residentBox A M κ) β)
    (e : Fin n ≃ ↥F) (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (J : ℝ)

/-- A cofinal family of good cuts suffices. The tube used to estimate
the rates can be made smaller after selecting the endpoint tests. -/
def RatePlan (a : Fin n → ℝ) (q : S → ℝ) : Prop :=
  ∀ τ > (0:ℝ), ∃ s > (0:ℝ), s ≤ τ ∧ ∃ χ, PhysicalCut A M κ s χ ∧
    ∃ t > (0:ℝ),
      let D := C.selection e p r kp big pp χ
      Rates D q (2*κ) t a G I
        (localCorrection χ (N.inverseField A F D.cap m)
          (N.yieldField A F D.cap m) J A (terminalSet A F) Subtype.val)

end SpatialBarrier.Entry
end

/-! ### EntryEntropyMove (Part17) -/


section

open Real Set Filter Topology
open SpatialBarrier.Network
namespace SpatialBarrier.Entry

theorem moveScalar {x q h a b C L K : ℝ} (xp : 0 < x) (qp : 0 < q) (hp : 0 ≤ h) (hu : h ≤ 1)
    (cp : 0 ≤ C) (lp : 0 ≤ L) (loss : -a ≤ C*x) (step : |a-b| ≤ L*h)
    (ub : |(x+h)*log ((x+h)/q)| ≤ K) :
    log (x/q)*a - log ((x+h)/q)*b ≤ C + K*L := by
  have p : 0 < x+h := by positivity
  have u := log_le_log xp (le_add_of_nonneg_right hp)
  have l := log_le_sub_one_of_pos (div_pos p xp)
  rw [log_div p.ne' xp.ne'] at l
  have m : (log (x+h)-log x)*(-a) ≤ C := by
    refine (mul_le_mul_of_nonneg_left loss (sub_nonneg.mpr u)).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left ?_ cp).trans (mul_le_of_le_one_right cp hu)
    have z := mul_le_mul_of_nonneg_right l xp.le
    rw [sub_mul ((x+h)/x) 1 x,div_mul_cancel₀ _ xp.ne',one_mul,add_sub_cancel_left] at z
    exact z
  have n : log ((x+h)/q)*(a-b) ≤ K*L := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (step.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left xp.le) lp)) (abs_nonneg _)).trans ?_
    rw [abs_mul,abs_of_pos p] at ub
    nlinarith only [mul_le_mul_of_nonneg_right ub lp]
  rw [log_div xp.ne' qp.ne',log_div p.ne' qp.ne']
  rw [log_div p.ne' qp.ne'] at n
  linarith only [m,n]

variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {B x q : S → ℝ}
    {h : ℝ}

theorem fieldMove (N : Network S E) (B : S → ℝ) :
    ∃ L ≥ (0:ℝ), ∀ (x y : S → ℝ), y ∈ Icc 0 B → x ∈ Icc 0 B →
      ‖N.field x - N.field y‖ ≤ L*‖x-y‖ := by
  have sm : ContDiff ℝ 1 N.field := by
    unfold Network.field Network.flux monomial
    fun_prop
  have a : LocallyLipschitzOn (Icc 0 B) N.field := by
    intro z _
    obtain ⟨C,t,b,c⟩ := (sm.contDiffAt (x := z)).exists_lipschitzOnWith
    exact ⟨C,t,mem_nhdsWithin_of_mem_nhds b,c⟩
  obtain ⟨C,d⟩ := a.exists_lipschitzOnWith_of_compact isCompact_Icc
  refine ⟨C,C.coe_nonneg,?_⟩
  intro x y hy hx
  simpa only [dist_eq_norm] using! d.dist_le_mul x hx y hy

omit [Fintype E] in
theorem moveBox (p : ∀ i, 0 < x i) (hp : 0 ≤ h) (ub : x+(fun _ => h) ≤ B) :
    x ∈ Icc 0 B ∧ (x+(fun _ => h)) ∈ Icc 0 B ∧ ‖x-(x+(fun _ => h))‖ ≤ h := by
  have a : 0 ≤ x := fun i => (p i).le
  have s : x ≤ x+(fun _ => h) := fun _ => le_add_of_nonneg_right hp
  refine ⟨⟨a,s.trans ub⟩,⟨a.trans s,ub⟩,?_⟩
  rw [sub_add_cancel_left,norm_neg]
  exact (pi_norm_le_iff_of_nonneg hp).mpr fun _ => (norm_eq_abs _).trans_le (abs_of_nonneg hp).le

end SpatialBarrier.Entry

end


/-! ### EntryEntropyShift (Part17) -/


section

open Real Set Filter Topology
open SpatialBarrier.Network
namespace SpatialBarrier.Entry

variable {S E : Type*} [Fintype S] [Fintype E] {N : Network S E} {q B : S → ℝ}

theorem entropyMove (hq : N.Balanced q) (B : S → ℝ) :
    ∃ H ≥ (0:ℝ), ∀ (x : S → ℝ) (h : ℝ), (∀ i, 0 < x i) → 0 ≤ h → h ≤ 1 →
      x+(fun _ => h) ≤ B → N.dissipation (x+(fun _ => h)) q ≤ H+N.dissipation x q := by
  obtain ⟨L,lp,d⟩ := fieldMove N B
  choose C cp own using fun i => ownLoss N i B
  have a (i : S) : ∃ K ≥ (0:ℝ), ∀ z ∈ Icc 0 (B i), |z*log (z/q i)| ≤ K := by
    have c : Continuous (fun z => z*log (z/q i)) := by
      have e : (fun z => z*log (z/q i)) = fun z => q i * ((z/q i)*log (z/q i)) := by
        ext z
        rw [← mul_assoc,mul_div_cancel₀ _ (hq.1 i).ne']
      rw [e]
      exact continuous_const.mul (continuous_mul_log.comp (continuous_id.div_const _))
    obtain ⟨K,b⟩ := (isCompact_Icc (a := 0) (b := B i)).exists_bound_of_continuousOn c.continuousOn
    exact ⟨|K|,abs_nonneg _,fun z m => (norm_eq_abs _).symm.trans_le ((b z m).trans (le_abs_self K))⟩
  choose K kp b using a
  refine ⟨∑ i, (C i+K i*L),Finset.sum_nonneg (fun i _ => add_nonneg (cp i) (mul_nonneg (kp i) lp)),?_⟩
  intro x h xp hp hu ub
  let y := x+(fun _ => h)
  have yp : ∀ i, 0 < y i := fun i => add_pos_of_pos_of_nonneg (xp i) hp
  obtain ⟨mx,my,v⟩ := moveBox xp hp ub
  have s : ‖N.field x-N.field y‖ ≤ L*h :=
    (d x y my mx).trans (mul_le_mul_of_nonneg_left v lp)
  have m (i) : log (x i/q i)*N.field x i - log (y i/q i)*N.field y i ≤ C i+K i*L := by
    have ri : |N.field x i-N.field y i| ≤ L*h :=
      (norm_eq_abs _).symm.trans_le ((norm_le_pi_norm (N.field x-N.field y) i).trans s)
    exact moveScalar (xp i) (hq.1 i) hp hu (cp i) lp (own i _ mx.1 mx.2) ri
      (b i (y i) ⟨my.1 i,my.2 i⟩)
  have t := Finset.sum_le_sum (s := Finset.univ) fun i _ => m i
  rw [Finset.sum_sub_distrib,N.entropyProduction xp hq,N.entropyProduction yp hq] at t
  change N.dissipation y q ≤ _
  linarith only [t]

end SpatialBarrier.Entry

end


/-! ### EntryShiftCorrection (Part17) -/


section

open Real Filter Topology Set
open SpatialBarrier.Network SpatialBarrier.Correction
namespace SpatialBarrier.Entry

variable {S E O Z : Type*} [Fintype S] [Fintype E] [Fintype O] [Fintype Z]
  {N : Network S E} {q : S → ℝ} {A : Finset S} {B : S → ℝ}
  {o : O → S} {I : Z → Finset S}
  {χ : (S → ℝ) → ℝ} {R : (S → ℝ) → O → O → ℝ} {W : (S → ℝ) → O → Z → ℝ}

theorem shiftedCorrection (hq : N.Balanced q) (J : ℝ)
    (k : HasCompactSupport χ) (sm : ∀ y ∈ tsupport χ, SmoothNear χ y)
    (ub : ∀ y ∈ tsupport χ, 0 ≤ y → y ≤ B) (small : ∀ y ∈ tsupport χ, missing A y ≤ 1)
    (r : ∀ j i, ∀ y ∈ tsupport χ, SmoothNear (fun u => R u j i) y)
    (w : ∀ j z, ∀ y ∈ tsupport χ, SmoothNear (fun u => W u j z) y)
    (sub : ∀ z, I z ⊆ A) (mem : ∀ i, o i ∈ A) (out : ∀ i z, o i ∉ I z)
    {H : ℝ} (hp : 0 ≤ H)
    (rate : ∀ y, (∀ i, 0 < y i) →
      fderiv ℝ (localCorrection χ R W J A I o) y (N.field y) ≤ H*(missing A y+N.dissipation y q)) :
    ∃ C ≥ (0:ℝ), ∀ h ≥ (0:ℝ), h ≤ 1 → ∀ x, (∀ i, 0 < x i) →
      fderiv ℝ (localCorrection χ R W J A I o) (x+(fun _ => h)) (N.field x)
        ≤ C*(1+N.dissipation x q) := by
  obtain ⟨L,lp,f⟩ := fieldMove N B
  obtain ⟨D,dp,b⟩ := entropyMove hq B
  obtain ⟨M,mp,jet⟩ := uniformJet J L lp k r w sm sub mem out
  let C := M+H*(1+D)
  have cp : 0 ≤ C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro h p u x xp
  let y := x+(fun _ => h)
  let g := localCorrection χ R W J A I o
  have d := N.entropyPositive hq.1 xp
  by_cases hy : y ∈ tsupport χ
  · have yp : ∀ i, 0 < y i := fun i => add_pos_of_pos_of_nonneg (xp i) p
    have z := ub y hy (fun i => (yp i).le)
    obtain ⟨mx,my,e⟩ := moveBox xp p z
    let v := N.field x-N.field y
    have l : ‖v‖ ≤ L*h := (f x y my mx).trans (mul_le_mul_of_nonneg_left e lp)
    have a := l.trans (mul_le_of_le_one_right lp u)
    have s (i : S) (_ : i ∈ A) : |v i| ≤ L*√(y i) := by
      have t : h ≤ √(y i) := by
        rw [← sqrt_sq p]
        exact sqrt_le_sqrt (show h^2 ≤ x i + h by nlinarith [xp i])
      exact (norm_eq_abs _).symm.trans_le ((norm_le_pi_norm v i).trans
        (l.trans (mul_le_mul_of_nonneg_left t lp)))
    have j := (jet y hy (fun i _ => yp i) (small _ hy) v v a a s s).first
    have one : fderiv ℝ g y (N.field x) - fderiv ℝ g y (N.field y) ≤ M := by
      rw [← map_sub]
      exact (le_abs_self _).trans (by simpa only [one_mul] using! j)
    have two := (rate y yp).trans (mul_le_mul_of_nonneg_left
      (add_le_add (small _ hy) (b x h xp p u z)) hp)
    change fderiv ℝ g y (N.field x) ≤ C*(1+N.dissipation x q)
    change fderiv ℝ g y (N.field y) ≤ _ at two
    unfold C
    linarith only [one,two,mul_nonneg mp d,mul_nonneg (mul_nonneg hp dp) d]
  have eq : g =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z m
    have a : χ z = 0 := Classical.byContradiction fun b => m (subset_tsupport _ b)
    simp [g,localCorrection,a]
  change fderiv ℝ g y _ ≤ _
  rw [eq.fderiv_eq]
  simp only [fderiv_const_apply,zero_apply]
  positivity

end SpatialBarrier.Entry

end


/-! ### ChartBridgeJoint (Part17) -/


section

open Real
namespace SpatialBarrier.Entry
open Network

variable {S E Y : Type*} [Fintype S] [Fintype E] [Fintype Y]
    {N : Network S E} {A : Finset S} {q m u : S → ℝ} {v : Y → S → ℝ}

theorem missingDeviation (hq : ∀ i, 0 < q i) (A : Finset S) (mp : ∀ i, 0 < m i)
    (up : ∀ i, 0 < u i) :
    missing A u + N.dissipation u q ≤ 2*(missing A m + deviation N q m u) := by
  classical
  have h (i) : u i ≤ 2*(m i + (√(u i) - √(m i))^2) := by
    nlinarith only [sq_sqrt (up i).le,sq_sqrt (mp i).le,sq_nonneg (√(u i) - 2*√(m i))]
  have z := Finset.sum_le_sum (s := A) (fun i _ => h i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at z
  have b := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i => (√(u i) - √(m i))^2) (Finset.subset_univ A) (fun _ _ _ => sq_nonneg _)
  unfold deviation missing
  linarith only [z,b,N.entropyPositive hq up]

theorem missingJoint (hq : ∀ i, 0 < q i) (A : Finset S) (mp : ∀ i, 0 < m i)
    (vp : ∀ j i, 0 < v j i) {a : ℝ} (ap : 0 < a)
    (outside : a*missing A m ≤ joint N q m v) (j : Y) :
    missing A (v j) + N.dissipation (v j) q ≤ 2*(1/a+1)*joint N q m v := by
  have h : deviation N q m (v j) ≤ joint N q m v :=
    Finset.single_le_sum (f := fun i => deviation N q m (v i))
      (fun i _ => add_nonneg (N.entropyPositive hq (vp i))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (Finset.mem_univ j)
  have w : missing A m ≤ 1/a*joint N q m v := by
    rw [one_div,inv_mul_eq_div]
    exact (le_div_iff₀' ap).mpr outside
  apply (missingDeviation hq A mp (vp j)).trans
  rw [mul_assoc,add_mul,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add w h) (by norm_num)

theorem donorJoint (hq : ∀ i, 0 < q i) (A : Finset S) (mp : ∀ i, 0 < m i)
    (vp : ∀ j i, 0 < v j i) {a H : ℝ} (ap : 0 < a) (hp : 0 ≤ H)
    (outside : a*missing A m ≤ joint N q m v) (g : (S → ℝ) → ℝ)
    (p : ∀ u, (∀ i, 0 < u i) → fderiv ℝ g u (N.field u) ≤ H*(missing A u + N.dissipation u q))
    (b : Y → ℝ) (bp : ∀ j, 0 ≤ b j) (mass : ∑ j, b j = 1) :
    ∑ j, b j * fderiv ℝ g (v j) (N.field (v j)) ≤ H*(2*(1/a+1))*joint N q m v := by
  have h (j) := (p _ (vp j)).trans (mul_le_mul_of_nonneg_left
    (missingJoint hq A mp vp ap outside j) hp)
  apply (Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (bp j))).trans
  rw [← Finset.sum_mul,mass,one_mul,mul_assoc H]

end SpatialBarrier.Entry

end


/-! ### ChartBridgeTwelve (Part17) -/


section

open Filter Topology
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


set_option maxHeartbeats 600000 in
theorem donorTwelve {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (hq : ∀ i, 0 < q i) {J C D s : ℝ} (jp : 1 ≤ J)
    (w : N.DriftBounds A F q L M n J C s) (box : DriftBox A L M s u)
    (ub : ∀ i, i ∉ A → u i < M i) (expense : N.donorExpense A F u M n C ≤ D) :
    ∃ z, HasDerivAt (fun t : ℝ => N.donorCore A F M n J (u+t • N.field u)) z 0 ∧
      z ≤ N.donorBill A F u q M n J (C*C) D := by
  let v := N.field u
  let x (t : ℝ) := u+t • v
  have x0 : x 0 = u := by simp [x]
  let R := N.inverseField A F M n
  let W := N.yieldField A F M n
  let X := totals A F
  let T := feeLevel A J
  have h (i) (b : i ∉ A) := And.intro (box.pos i) (ub i b)
  have p := N.entropyPositive hq box.pos
  have a := correctionSmoothNear c n h
  obtain ⟨b,d⟩ := w.rates u box.shelfMem box.pos
  obtain ⟨tp,late,small⟩ := feeSmall jp w.cp w.small box w.su
  obtain ⟨_,inv,off⟩ := principalFace c (fun i _ => box.pos i) (fun i _ => box.upper i) n
  have tot (k : F) : 0 ≤ X u k := Finset.sum_nonneg fun _ _ => (box.pos _).le
  have act (j i : donors A F) (pos : 0 < R u j i)
      (score : 0 < score (X u) (W u j) (T u) (u i.val)) :=
    (w.active i j u box n pos (T u) (u i.val) (box.pos _) score).2 rfl late
  have flat (j i : donors A F) (z : R u j i = 0) :
      fderiv ℝ (fun y => R y j i) u v = 0 := by
    rw [show fderiv ℝ (fun y => R y j i) u = 0 from inverseFlat c h n j i z]
    rfl
  have loss (k : F) : -(C*X u k) ≤ X v k := by
    unfold X
    rw [totalsEq,totalsEq]
    exact w.lower u box.pos box.upper _
  have both (i : donors A F) (k : F) : X u k + u i.val ≤ 1 :=
    (totalDonor box.pos k i).trans (box.tiny.trans w.su)
  have tiny (i : donors A F) : u i.val ≤ 1 :=
    (box.point i.val (Finset.mem_filter.mp i.property).1).trans w.su
  have result := twelve (N := fun t => R (x t)) (X := fun t => X (x t))
    (w := fun t => W (x t)) (T := fun t => T (x t))
    (b := fun t (i : donors A F) => x t i.val) (t := 0)
    (dN := fun j i => fderiv ℝ (fun y => R y j i) u v)
    (dw := fun j k => fderiv ℝ (fun y => W y j k) u v)
    (dX := X v) (db := fun i => v i.val)
    (A := fun j i => N.faceMatrix A F u M n j.val i.val)
    (zero_le_one.trans w.cp) p
    (fun j i => alongSmooth u v _ (a.1 j i)) (totalsAlong A F u v)
    (fun j k => alongSmooth u v _ (a.2 j k)) (feeLevelAlong (J := J) box.nonempty v)
    (fun i => alongCoord u v i.val)
    (by simp only [x0]; exact fun i => box.pos _) (by simp only [x0]; exact tiny)
    (by simp only [x0]; exact tp) (w.slow u box)
    (by simp only [x0]; exact fun j i => (b j i).1) (by simp only [x0]; exact flat)
    (fun j i => (b j i).2) (by simp only [x0]; exact tot) (by simp only [x0]; exact both)
    (by simp only [x0]; exact fun j k => (d j k).1) (by simp only [x0]; exact loss)
    (fun j k => (d j k).2) (by simp only [x0]; exact act) (by simp only [x0]; exact inv) off
    (N.extraInput A F u M n) (fun o : N.hitAtoms A F => o.2.val)
    (hitCoeff u) (hitMass u) (fun o => w.hit o u box.shelfMem) (hitMassPos box.pos)
    (by simp only [x0]; exact splitInput cut box.pos (fun i _ => box.upper i) n)
    (exp_pos (-(T u))).le small
    (by simp only [x0]; exact w.arrive.off box n (T u))
    (by simp only [x0]; exact fun o => w.arrive u box n (T u) o.1.val o.2.val (hitPositive o))
  obtain ⟨z,dz,bz⟩ := result
  simp only [x0] at bz
  refine ⟨z,dz,bz.trans ?_⟩
  unfold donorBill
  rw [← hitBill]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right expense p)) le_rfl

end SpatialBarrier.Network

end


/-! ### ChartBridgeLocalRate (Part17) -/


section

open Filter Topology
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


noncomputable def localDonor (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (M : S → ℝ) (n : ℕ) (J : ℝ) (χ : (S → ℝ) → ℝ) :=
  localCorrection χ (N.inverseField A F M n) (N.yieldField A F M n)
    J A (terminalSet A F) Subtype.val

variable {χ : (S → ℝ) → ℝ} {κ s r J : ℝ}

theorem localOff (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (M : S → ℝ) (n : ℕ) (J : ℝ) (out : u ∉ tsupport χ) :
    fderiv ℝ (N.localDonor A F M n J χ) u = 0 := by
  apply fderiv_of_notMem_tsupport
  have h : tsupport (N.localDonor A F M n J χ) ⊆ tsupport χ := by
    refine closure_mono fun x hx => ?_
    exact fun e => hx (by simp [localDonor,localCorrection,e])
  exact fun k => out (h k)

theorem localBox (ne : A.Nonempty) (x : PhysicalCut A M κ s χ)
    (sr : s ≤ r) (hx : u ∈ tsupport χ) (up : ∀ i, 0 < u i) :
    DriftBox A (fun _ => κ/4) (fun i => M i+2) r u := by
  obtain ⟨a,b⟩ := x.cover u hx (fun i => (up i).le)
  refine ⟨up,?_,a.2,b.trans sr,Finset.sum_pos (fun i _ => up i) ne⟩
  exact fun i t => by simpa [t] using! a.1 i

theorem localTransfer {Y : A → F → ℕ}
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (x : PhysicalCut A M κ s χ) (su : s ≤ 1)
    (hx : u ∈ tsupport χ) (up : ∀ i, 0 < u i)
    {z B : ℝ} (d : HasDerivAt
      (fun t : ℝ => N.donorCore A F (fun i => M i+2) n J (u+t • N.field u)) z 0)
    (zb : z ≤ B) :
    fderiv ℝ (N.localDonor A F (fun i => M i+2) n J χ) u (N.field u) ≤
      fderiv ℝ χ u (N.field u) * N.donorCore A F (fun i => M i+2) n J u + χ u * B := by
  obtain ⟨sub,mem,out⟩ := PatchData.terminalFacts A F
  have pc (y) (hy : y ∈ tsupport χ) := correctionSmoothNear c n (x.resident y hy)
  obtain ⟨W,_,jet⟩ := uniformJet (χ := χ) (N := N.inverseField A F (fun i => M i+2) n)
    (W := N.yieldField A F (fun i => M i+2) n) J 0 le_rfl x.compact
    (fun j i y hy => (pc y hy).1 j i) (fun j k y hy => (pc y hy).2 j k)
    (fun y _ => x.smooth y) sub mem out
  have sm := (jet u hx (fun i _ => up i) ((x.total u hx).trans su)
    0 0 (by simp) (by simp) (by simp) (by simp)).smooth
  have f := alongSmooth u (N.field u) _ sm
  have m := (alongSmooth u (N.field u) χ (x.smooth u)).mul d
  simp only [zero_smul,add_zero] at m
  rw [donorCoreEq] at m
  have eq := f.unique m
  rw [localDonor,eq,donorCoreEq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left zb (x.bound u).1)

end SpatialBarrier.Network

end


/-! ### ChartBridgeLocalized (Part17) -/


section

open Filter Topology
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


theorem localizedTwelve {Y : A → F → ℕ} (ne : A.Nonempty)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (h : N.Balanced q) {κ : ℝ} (kp : 0 < κ) (mp : ∀ i, 0 < M i)
    (n : ℕ) {J : ℝ} (jp : 1 ≤ J) :
    ∃ B ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∃ r > (0:ℝ), ∀ s ≤ r, ∀ χ, PhysicalCut A M κ s χ →
      ∀ u, (∀ i, 0 < u i) →
        fderiv ℝ (N.localDonor A F (fun i => M i+2) n J χ) u (N.field u) ≤
          fderiv ℝ χ u (N.field u) * N.donorCore A F (fun i => M i+2) n J u +
          χ u * N.donorBill A F u q (fun i => M i+2) n J B D := by
  let L := fun _ : S => κ/4
  let U := fun i => M i+2
  have lp : ∀ i, i ∉ A → 0 < L i := fun _ _ => by unfold L; positivity
  have up : ∀ i, i ∉ A → 0 < U i := fun i _ => by unfold U; linarith [mp i]
  obtain ⟨C,b⟩ := (driftBoundsLate fam c cut h lp up n jp).exists
  obtain ⟨r,w,rp⟩ := (b.and self_mem_nhdsWithin).exists
  obtain ⟨D,dp,t⟩ := expenseBound c lp U n C
  refine ⟨C*C,mul_self_nonneg _,D,dp,r,rp,?_⟩
  intro s sr χ x v vp
  by_cases hx : v ∈ tsupport χ
  · have box := localBox ne x sr hx vp
    obtain ⟨z,d,f⟩ := donorTwelve c cut h.1 jp w box (fun i a => (x.resident v hx i a).2)
      (t v box.shelfMem)
    exact localTransfer c x (sr.trans w.su) hx vp d f
  have off : χ v = 0 := Classical.byContradiction fun a => hx (subset_tsupport χ a)
  rw [localOff N A F U n J hx,fderiv_of_notMem_tsupport ℝ hx,off]
  simp

end SpatialBarrier.Network

end


/-! ### ChartBridgeOutside (Part17) -/


section

open Filter Topology Set
open Real Relation
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u q L M : S → ℝ} {n : ℕ}


variable {χ : (S → ℝ) → ℝ} {κ s r J B D C : ℝ}

theorem cutSlope (N : Network S E) (x : PhysicalCut A M κ s χ) :
    ∃ P ≥ (0:ℝ), ∀ u ∈ tsupport χ, fderiv ℝ χ u (N.field u) ≤ P := by
  have b : ContinuousOn (fun u => fderiv ℝ χ u (N.field u)) (tsupport χ) := by
    intro u _
    exact (((x.smooth u).self_of_nhds.continuousAt_fderiv (by decide)).clm_apply
      N.continuousField.continuousAt).continuousWithinAt
  obtain ⟨P,t⟩ := x.compact.exists_bound_of_continuousOn b
  refine ⟨|P|,abs_nonneg _,fun u h => (le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs]
  exact (t u h).trans (le_abs_self _)

theorem SparseBounds.exterior (ne : A.Nonempty) (x : PhysicalCut A M κ s χ) (sr : s ≤ r)
    (w : N.SparseBounds A F q (fun _ => κ/4) (fun i => M i+2) n J C r)
    (bp : 0 ≤ B) (dp : 0 ≤ D)
    (pay : ∀ u, (∀ i, 0 < u i) →
        fderiv ℝ (N.localDonor A F (fun i => M i+2) n J χ) u (N.field u) ≤
          fderiv ℝ χ u (N.field u) * N.donorCore A F (fun i => M i+2) n J u +
          χ u * N.donorBill A F u q (fun i => M i+2) n J B D) :
    ∃ H ≥ (0:ℝ), ∀ u, (∀ i, 0 < u i) →
      fderiv ℝ (N.localDonor A F (fun i => M i+2) n J χ) u (N.field u) ≤
        H*(missing A u + N.dissipation u q) := by
  obtain ⟨P,pp,b⟩ := cutSlope N x
  let R := Fintype.card ↥(donors A F)*(C*(Fintype.card ↥(donors A F)*J))
  have jp := zero_le_one.trans w.jp
  have cp := zero_le_one.trans w.cp
  have rp : 0 ≤ R := by unfold R; positivity
  have z := N.billCapPos A F jp cp bp dp
  have hp := add_nonneg (mul_nonneg pp rp) z
  refine ⟨_,hp,?_⟩
  intro v vp
  have d := N.entropyPositive w.qp vp
  have m : 0 ≤ missing A v := Finset.sum_nonneg fun i _ => (vp i).le
  by_cases hx : v ∈ tsupport χ
  · have box := localBox ne x sr hx vp
    obtain ⟨p,t⟩ := w.coreCap box
    apply (pay v vp).trans
    rw [add_mul]
    refine add_le_add ((mul_le_mul (b v hx) t p pp).trans ?_) ?_
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right d) (mul_nonneg pp rp)
    apply (mul_le_mul_of_nonneg_left (w.bill box bp dp) (x.bound v).1).trans
    exact mul_le_of_le_one_left (mul_nonneg z (add_nonneg m d)) (x.bound v).2
  rw [localOff N A F _ n J hx,zero_apply]
  exact mul_nonneg hp (add_nonneg m d)

theorem primaryCut (x : PhysicalCut A M κ s χ) (one : χ u = 1) :
    fderiv ℝ χ u = 0 := by
  have h : IsLocalMax χ u := Eventually.of_forall fun y => (x.bound y).2.trans_eq one.symm
  exact h.fderiv_eq_zero


theorem physicalCorrection {Y : A → F → ℕ} (ne : A.Nonempty)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (cut : ∀ e, touches A (N.src e) ↔ touches A (N.dst e))
    (h : N.Balanced q) {κ : ℝ} (kp : 0 < κ) (mp : ∀ i, 0 < M i) (n : ℕ) :
    ∀ᶠ J in atTop, ∃ B ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∃ r > (0:ℝ),
      ∀ s ≤ r, ∀ χ, PhysicalCut A M κ s χ →
      let g := N.localDonor A F (fun i => M i+2) n J χ
      (∀ u, (∀ i, 0 < u i) → χ u = 1 →
        fderiv ℝ g u (N.field u) ≤ N.donorBill A F u q (fun i => M i+2) n J B D) ∧
      ∃ H ≥ (0:ℝ), ∀ u, (∀ i, 0 < u i) →
        fderiv ℝ g u (N.field u) ≤ H*(missing A u + N.dissipation u q) := by
  let L := fun _ : S => κ/4
  let U := fun i => M i+2
  have lp : ∀ i, i ∉ A → 0 < L i := fun _ _ => by unfold L; positivity
  have up : ∀ i, i ∉ A → 0 < U i := fun i _ => by unfold U; linarith [mp i]
  filter_upwards [eventually_ge_atTop (1:ℝ),sparseLate fam c cut h lp up n] with J jp g
  obtain ⟨C,t⟩ := g.exists
  obtain ⟨r,w,rp⟩ := (t.and self_mem_nhdsWithin).exists
  obtain ⟨B,bp,D,dp,v,vp,l⟩ := localizedTwelve ne fam c cut h kp mp n jp
  refine ⟨B,bp,D,dp,min v r,lt_min vp rp,?_⟩
  intro s sr χ x
  have pay := l s (sr.trans (min_le_left _ _)) χ x
  refine ⟨?_,w.exterior ne x (sr.trans (min_le_right _ _)) bp dp pay⟩
  intro u a b
  simpa only [primaryCut x b,zero_apply,zero_mul,zero_add,b,one_mul] using! pay u a

end SpatialBarrier.Network

end


/-! ### EntryPlateauCut (Part17) -/


section

open Filter Topology Set Real MeasureTheory
namespace SpatialBarrier.Entry
open SpatialBarrier.Frame Correction Network

universe us uo
variable {S : Type us} {E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M q d : S → ℝ} {m : ℕ} {κ : ℝ}
    (C : PatchData N A F (fun i => M i+2) m (residentBox A M κ) β)
    (e : Fin n ≃ ↥F) (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (J : ℝ)


theorem transferCut {a : Fin n → ℝ} {s t : ℝ} {χ : (S → ℝ) → ℝ}
    (x : PhysicalCut A M κ s χ) (st : s ≤ t)
    (h : PlateauRate (C.selection e p r kp big pp (fun _ => 1)) q M κ t a G I
      (N.localDonor A F (fun i => M i+2) m J (fun _ => 1))) :
    PlateauRate (C.selection e p r kp big pp χ) q M κ s a G I
      (N.localDonor A F (fun i => M i+2) m J χ) := by
  let D := fun f => C.selection e p r kp big pp f
  let b := fun f => N.localDonor A F (fun i => M i+2) m J f
  let ξ := fun _ : S → ℝ => (1:ℝ)
  obtain ⟨B,bp,ε,ep,w⟩ := h
  refine ⟨B,bp,ε,ep,?_⟩
  intro δ dp du one f z pm cl tube v pv pl j
  let g := fun i y => ((D ξ).raw i y).kernel (D ξ).T G I δ
  have ht : Plateau A M κ t v :=
    fun i => ⟨(pl i).1.trans_le (by linarith),(pl i).2⟩
  refine le_trans (le_of_eq ?_) (w δ dp du one z pm cl tube v pv ht j)
  unfold orbit
  refine Finset.sum_congr rfl fun σ _ => congrArg (uniform σ * ·) ?_
  have atSlot (i : Fin n) : χ =ᶠ[𝓝 ((v ∘ σ) i)] ξ := pl.localOne x pv (σ i)
  have e₀ (l) : f l =ᶠ[𝓝 (v ∘ σ)] g l := by
    have a : ∀ᶠ y in 𝓝 (v ∘ σ), ∀ i, χ (y i) = ξ (y i) :=
      eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually (atSlot i)
    filter_upwards [a] with y hy
    have eq : (D χ).raw l y = (D ξ).raw l y := by
      simp only [D,PatchData.selection,Selection.raw,Selection.prob,hy]
    change ((D χ).raw l y).kernel (D ξ).T G I δ = _
    rw [eq]
  have e₁ (i) : b χ =ᶠ[𝓝 ((v ∘ σ) i)] b ξ := by
    filter_upwards [atSlot i] with y hy
    unfold b localDonor localCorrection
    rw [hy]
  change drift N a f (b χ) (v ∘ σ) = drift N a g (b ξ) (v ∘ σ)
  unfold drift assemble
  simp only [fun l => (e₀ l).fderiv_eq (𝕜 := ℝ),fun i => (e₁ i).fderiv_eq (𝕜 := ℝ)]

def PlateauPlan (a : Fin n → ℝ) (q : S → ℝ) : Prop :=
  ∃ t > (0:ℝ), PlateauRate (C.selection e p r kp big pp (fun _ => 1)) q M κ t a G I
      (N.localDonor A F (fun i => M i+2) m J (fun _ => 1))

end SpatialBarrier.Entry

end


/-! ### EntryPlateauPlan (Part17) -/


section

open Filter Topology Set Real MeasureTheory
namespace SpatialBarrier.Entry
open SpatialBarrier.Frame Correction Network Network.PatchData

universe us uo
variable {S : Type us} {E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M q d : S → ℝ} {m : ℕ} {κ : ℝ}
    (C : PatchData N A F (fun i => M i+2) m (residentBox A M κ) β)
    (e : Fin n ≃ ↥F) (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (J : ℝ)



theorem PlateauPlan.toRatePlan {Y : A → F → ℕ} (a : Fin n → ℝ)
    (h : N.Balanced q) (ap : ∀ i, 0 ≤ a i) (mass : ∑ i, a i = 1)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (pk : ∀ k : F, N.Picks A k.val (p k)) (kpos : 0 < κ)
    {L R H Z : ℝ} (g : ValidPrice G L R H Z)
    (k : Fin n) (hp : 0 ≤ H)
    (ext : ∃ r > (0:ℝ), ∀ s ≤ r, ∀ χ, PhysicalCut A M κ s χ →
      ∃ H ≥ (0:ℝ), ∀ u, (∀ i, 0 < u i) →
        fderiv ℝ (N.localDonor A F (fun i => M i+2) m J χ) u (N.field u)
          ≤ H*(missing A u + N.dissipation u q))
    (ceiling : ∀ i, 1/(2*κ) < M i)
    (pl : PlateauPlan C e p r kp big pp G I J a q) :
    RatePlan C e p r kp big pp G I J a q := by
  let U := residentBox A M κ
  let D := C.selection e p r kp big pp (fun _ => 1)
  have pos := fun x (h : x ∈ U) => residentBoxPos kpos h
  have ub := fun x (h : x ∈ U) (i : S) (_ : i ∉ A) => h.2 i
  obtain ⟨ε,ep,main⟩ := mainUpper D g I hp (C.kpos e kp big pp) k
  obtain ⟨δ,dp,su⟩ := D.supportSize fam pk M kpos ep
  obtain ⟨r₀,rp,ex⟩ := ext
  intro τ tp
  obtain ⟨t₁,pt₁,plan⟩ := pl
  let s := min t₁ (min τ (min 1 (min δ r₀)))
  have sp : 0 < s := lt_min pt₁ (lt_min tp (lt_min one_pos (lt_min dp rp)))
  have sm : s ≤ min τ (min 1 (min δ r₀)) := min_le_right _ _
  obtain ⟨χ,x⟩ := physicalCut A M kpos sp
  have pr := transferCut C e p r kp big pp G I J x (min_le_left _ _) plan
  obtain ⟨st,ss⟩ := le_min_iff.mp sm
  obtain ⟨one,sd,sr⟩ := le_min_iff.mp ss |>.imp_right le_min_iff.mp
  let D₀ := C.selection e p r kp big pp χ
  have reg : D₀.Regular U := C.ready e p r kp big pp χ fam c pk pos ub
    (fun y _ => ⟨(x.bound y).1,(x.bound y).2,(x.smooth y).self_of_nhds⟩)
  obtain ⟨L,lp,b⟩ := main χ U (fun i => M i+2) reg isCompact_Icc (fun _ hy => hy.2)
    (fun v m p => x.interior v m (fun i => by linarith [show 0 ≤ v i from p i])) (su s χ sd x)
  obtain ⟨H,hp₀,z⟩ := ex s sr χ x
  have pc (z) (hz : z ∈ tsupport D₀.cut) := correctionSmoothNear (M := D₀.cap) c m
    (x := z) (x.resident z hz)
  obtain ⟨sub,mem,out⟩ := terminalFacts A F
  obtain ⟨W,wp,d⟩ := shiftedCorrection (B := fun i => M i+2)
    (o := fun i : donors A F => i.val) (I := terminalSet A F)
    (R := N.inverseField A F D₀.cap m) (W := N.yieldField A F D₀.cap m) h J x.compact
    (fun z _ => x.smooth z) (fun z hz p => (x.cover z hz p).1.2)
    (fun z hz => (x.total z hz).trans one)
    (fun j i z hz => (pc z hz).1 j i) (fun j i z hz => (pc z hz).2 j i) sub mem out hp₀ z
  obtain ⟨t,tp₀,rate⟩ := pr.endpoint h ap mass kpos sp ceiling lp wp
    (fun δ dp du => by
      simpa only [translateZero] using! b δ dp du 0 le_rfl (by simpa using! ep.le))
    (fun y py => by
      simpa only [show (fun _ : S => (0:ℝ)) = 0 by rfl,add_zero] using! d 0 le_rfl zero_le_one y py)
  exact ⟨s,sp,st,χ,x,t,tp₀,EndpointRate.rates rate h ap mass lp ep b d wp⟩

end SpatialBarrier.Entry

end


/-! ### EntryExteriorMain (Part17) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Entry FinLaw Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {L X H Z Y ρ W B₀ κ J : ℝ} {R : ℕ}

theorem PatchData.exteriorMain (g : ValidPrice G L X H Z) (hp : 0 ≤ H)
    (h : N.Balanced q) (reg : (d.selection e p r kp big pp (fun _ => 1)).Regular U)
    (c : IsCompact U) (yp : 0 ≤ Y) (wp : 1 ≤ W)
    (a₀ : Fin n → β)
    (pay : d.SamplePayment e p r kp big pp G I q κ L X H ρ W B₀ R (tailFactor n W Y) 0) :
    let D := d.selection e p r kp big pp (fun _ => 1)
    ∃ C ≥ (0:ℝ), ∀ z u, (∀ i, missing A (u i) ≤ Y*joint N q z u) →
      joint N q z u ≤ 1 → ∀ s ≤ (1:ℝ), ∀ δ > (0:ℝ),
        D.PlateauData U q M κ s G I L X H ρ W B₀ R δ u →
        (∑ l, fderiv ℝ (fun y => (D.raw l y).kernel D.T G I δ) u (N.field ∘ u))
          ≤ C*joint N q z u := by
  intro D
  obtain ⟨C,cp,b⟩ := d.exterior e p r kp big pp g hp h reg c (tailFactorPos wp yp n)
  obtain ⟨A₀,ap,ec⟩ := pay
  refine ⟨A₀+n*C,by positivity,?_⟩
  intro z u out j s su δ dp x
  have hu : ∀ i, u i ∈ U := interior_subset x.mem
  have up := fun i => (x.box i).pos
  have jp : 0 ≤ joint N q z u := Finset.sum_nonneg fun i _ =>
    add_nonneg (N.entropyPositive h.1 (up i)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨mi,to₀,sel,src⟩ := x.outerData reg wp yp jp out
  have a := ec reg u z s δ a₀ ∅ dp x hu up (by simp) (by simp [captured]) sel
    (fun k i _ => src k i)
  let law := independent (D.shares u reg hu)
  have nn (l) := x.payment g hp (d.kpos e kp big pp) dp le_rfl l
  have q₁ : 0 ≤ law.avg (D.commonCost u 0 δ G I) :=
    (law.const 0).symm.trans_le (law.mono fun l => (nn l).1)
  have q₂ : 0 ≤ law.avg (fun l => d.extraPrice e p r kp big pp (fun _ => 1) reg u hu up l G I δ a₀) := by
    refine (law.const 0).symm.trans_le (law.mono fun l => ?_)
    rw [← d.slotCorrection e p r kp big pp (fun _ => 1) u l reg hu up g I δ a₀ (x.act l).tp]
    exact (nn l).2.2
  have y : -(n*C*joint N q z u) ≤ law.avg (fun l => ∑ k,
      (D.slotDrift u G I δ k l (reg.positive l hu up)
        (N.signedPart A ∅ (u k)) + D.slotExtra u G I δ k l)) := by
    refine (law.const _).symm.trans_le (law.mono fun l => ?_)
    have e₀ : -(n*C*joint N q z u) = ∑ _k : Fin n, -(C*joint N q z u) := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    rw [e₀]
    exact Finset.sum_le_sum fun k _ => neg_le.mp (b u x.mem up
      (fun i v _ => (x.box i).upper v) z j (fun i => (x.box i).tiny.trans su) mi
      l (to₀ l) k I δ dp (x.act l) (x.profile l) (x.threshold l))
  refine a.trans ?_
  rw [zero_mul,sub_zero]
  linarith only [q₁,q₂,y]

end SpatialBarrier.Network

end

