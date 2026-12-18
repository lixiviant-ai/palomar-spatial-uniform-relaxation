module

public import SpatialRelaxation.PresenceCutoff
public import SpatialRelaxation.PresenceDiagonal
public import SpatialRelaxation.ShellCutRate
public import SpatialRelaxation.PresenceDebit

@[expose] public section

open Real Filter Topology Set MeasureTheory
open scoped ContDiff
namespace SpatialRDAttractor.Entry

variable {n : ℕ} {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {i : S} {lo hi : ℝ}

/-- Paired tests used for the spatial and temporal estimates, respectively.
All choices precede the choice of solution and of regular endpoints. -/
structure PresenceFamily (N : Network S E) (n : ℕ) (hi : ℝ) (i : S) where
  H : ℕ → ℝ
  top : Tendsto H atTop atTop
  pos : ∀ j, 0 < H j
  C : ℝ
  D : ℝ
  dpos : 0 < D
  K : ℕ → ℝ
  kpos : ∀ j, 0 < K j
  M : ℕ → ℝ
  mpos : ∀ j, 1 ≤ M j
  δ : ℕ → ℝ
  d : ∀ j, 0 < δ j
  cost : ∀ j : ℕ, ((j:ℝ)+1) * M j ≤ logLevel (K j) (δ j)
  small : ∀ j : ℕ, δ j * logLevel (K j) (δ j) ≤ 1 / ((j:ℝ)+1)
  X : ℕ → (S → ℝ) → ℝ
  smoothX : ∀ j, ContDiff ℝ ∞ (X j)
  exhaust : ∀ z : S → ℝ, (∀ k, 0 ≤ z k) → ∀ᶠ j in atTop, X j z = 1
  box : ∀ j z, (∀ k, 0 ≤ z k) → X j z ∈ Icc (0:ℝ) 1 ∧
    (z i ≤ K j ∨ X j =ᶠ[𝓝 z] fun _ => 0) ∧
    (X j z ≠ 0 → N.consumption z i ≤ M j * z i)
  shell : ∀ j {lo : ℝ} {z : S → ℝ} {A : S → Fin n → Fin n → ℝ},
    Elliptic lo hi A → (∀ k, 0 ≤ z k) → ∀ p : Fin n → S → ℝ,
    shellFirst (X j) z (gradient z p) + shellFirst (X j) z (diffusion A (gradient z p)) ≤
      C * (log (H j) / H j) * ‖p‖^2 ∧
    -D / H j - C * (log (H j) / H j) * ‖p‖^2 ≤ rate N (X j) z p A
  f : ℕ → (S → ℝ) → ℝ
  g : ℕ → (S → ℝ) → ℝ
  sf : ∀ j, ContDiff ℝ ∞ (f j)
  kf : ∀ j, HasCompactSupport (f j)
  sg : ∀ j, ContDiff ℝ ∞ (g j)
  kg : ∀ j, HasCompactSupport (g j)
  agree : ∀ j z, (∀ k, 0 ≤ z k) →
    f j =ᶠ[𝓝 z] (fun u => X j u * logPresence (K j) (δ j) (u i)) ∧
    g j =ᶠ[𝓝 z] (fun u => X j u ^ 2 * logPresence (K j) (δ j) (u i)) ∧
    f j z ∈ Icc (0:ℝ) 1 ∧ g j z ∈ Icc (0:ℝ) 1
  lim : ∀ z : S → ℝ, (∀ k, 0 ≤ z k) →
    Tendsto (fun j => logPresence (K j) (δ j) (z i)) atTop (𝓝 (if 0 < z i then 1 else 0))

/-- Uniformity on every bounded box, for families of solutions. -/
def PresenceFamily.coversBoxes (w : PresenceFamily N n hi i) : Prop :=
  ∀ B : ℝ, ∀ᶠ j in atTop, ∀ z : S → ℝ, (∀ k, 0 ≤ z k) → (∀ k, z k ≤ B) → w.X j z = 1

theorem presenceFamily_boxes {q : S → ℝ} (hq : N.Balanced q) (n : ℕ) (hi : ℝ) (i : S) :
    ∃ w : PresenceFamily N n hi i, w.coversBoxes := by
  let H := fun j : ℕ => (j:ℝ) + exp 1
  have hh (j) : exp 1 ≤ H j := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hp (j) := (exp_pos _).trans_le (hh j)
  have ht : Tendsto H atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (exp_pos 1).le)
      tendsto_natCast_atTop_atTop
  obtain ⟨C,D,hC,hD,sh⟩ := shell_rate hq n hi
  choose ε he he1 heH shell using fun j => sh (H j) (hh j)
  have et : Tendsto ε atTop (𝓝 0) :=
    squeeze_zero (fun j => (he j).le) heH (tendsto_inv_atTop_zero.comp ht)
  choose K X hk sx _kx bx tests using fun j => presence_cutoff hq.1 (hp j) (he j)
  choose m _hm bound using fun j => N.consumption_uniform (hk j)
  let M := fun j => max 1 (m j)
  have hm (j) : 1 ≤ M j := le_max_left _ _
  obtain ⟨δ,hd,_,cost,_,small,lim⟩ := presenceDiagonal hk hm
  choose f g sf kf sg kg agree using fun j => tests j i (δ j) (hd j)
  refine ⟨⟨H,ht,hp,C,D,hD,K,fun j => zero_lt_one.trans_le (hk j),M,hm,δ,hd,cost,small,
    X,sx,?_,?_,?_,f,g,sf,kf,sg,kg,agree,fun z hz => lim _ (hz i)⟩,?_⟩
  · intro z hz
    filter_upwards [presence_exhaust hq.1 ht et z] with j hj
    exact (bx j z hz).1.eq_of_nhds.trans hj
  · intro j z hz
    obtain ⟨_,hx,b|b⟩ := bx j z hz
    · exact ⟨hx,Or.inl (b i),fun _ => (bound j z hz b i).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (hz i))⟩
    exact ⟨hx,Or.inr b,fun h => (h b.eq_of_nhds).elim⟩
  · intro j l z A ha hz p
    obtain ⟨_,h₁,h₂⟩ := shell j ha hz (sx j) (bx j z hz).1 p
    have hn := log_nonneg ((one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans (hh j))
    have h0 : 0 ≤ C * (log (H j) / H j) * ‖p‖^2 :=
      mul_nonneg (mul_nonneg hC (div_nonneg hn (hp j).le)) (sq_nonneg _)
    have hb : (if shiftedH q z (ε j) ∈ Icc (H j) (2*H j)
        then C * (log (H j) / H j) * ‖p‖^2 else 0) ≤ C * (log (H j) / H j) * ‖p‖^2 := by
      split
      · exact le_rfl
      exact h0
    exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (h₁.trans hb),
      (sub_le_sub_left hb _).trans h₂⟩

  · intro B
    have ct : Continuous (entropy q) :=
      continuous_finsetSum _ fun k _ => (continuous_rel (hq.1 k)).comp (continuous_apply k)
    obtain ⟨L,bL⟩ := (isCompact_Icc (a := (0 : S → ℝ)) (b := fun _ => B+1)).exists_bound_of_continuousOn
      ct.continuousOn
    filter_upwards [ht.eventually (eventually_ge_atTop L)] with j hj
    intro z hz bz

    rw [(bx j z hz).1.eq_of_nhds]
    apply EntropyCutoff.chi_one
    rw [div_le_iff₀ (hp j),one_mul]
    have hb := bL (fun k => z k + ε j) ⟨fun k => add_nonneg (hz k) (he j).le,
      fun k => add_le_add (bz k) (he1 j)⟩
    rw [Real.norm_eq_abs] at hb
    exact (le_abs_self _).trans (hb.trans hj)

theorem presenceFamily_exists {q : S → ℝ} (hq : N.Balanced q) (n : ℕ) (hi : ℝ) (i : S) :
    Nonempty (PresenceFamily N n hi i) :=
  (presenceFamily_boxes hq n hi i).nonempty

end SpatialRDAttractor.Entry




