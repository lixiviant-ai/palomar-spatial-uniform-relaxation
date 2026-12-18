module

public import SpatialRelaxation.SelectorPrimary

/- Adapted from Spatial.Parts 17–21 of spatial-global-attractor (Apache-2.0).
Only finite-dimensional rate estimates are used. The scalable plan is
independent of the existence of a boundary equilibrium and of any upper
bound for the whole compatibility class. -/
@[expose] public section

/-! ### FeePositive (Part19) -/


section

open Real SpatialBarrier.FinLaw
namespace SpatialBarrier.Network
open Correction

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n m : ℕ}
    {M : S → ℝ} {u : Fin n → S → ℝ} {H : ℝ} [Nonempty (Fin n)]

theorem feeMean_nonneg (up : ∀ i j, 0 < u i j) : 0 ≤ N.feeMean A F u M m H := by
  unfold feeMean avg feeTotal fee
  exact Finset.sum_nonneg fun i _ => mul_nonneg ((uniform (Fin n)).pos i)
    (Finset.sum_nonneg fun j _ => mul_nonneg (up i j.val).le (rampRange _).1)

theorem inletMean_nonneg (up : ∀ i j, 0 < u i j) (a : N.highClasses A) :
    0 ≤ N.inletMean A F u M m H a := by
  unfold inletMean avg inlet incomingBill
  refine Finset.sum_nonneg fun i _ => mul_nonneg ((uniform (Fin n)).pos i)
    (Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun j _ => mul_nonneg ?_ ?_)
  · apply le_of_lt
    apply monomialPos
    intro l
    unfold missingPart
    split
    · exact up _ _
    exact one_pos
  · refine Finset.sum_nonneg fun k _ => ?_
    split
    · exact (rampRange _).1
    exact le_rfl

end SpatialBarrier.Network

end


/-! ### ClassChoice (Part19) -/


section

namespace SpatialBarrier.Network
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {n : ℕ} {u : Fin n → S → ℝ}
    {B C C₀ J K a c η g r e : ℝ} {x : S → ℕ}

def ClassChoice (N : Network S E) (A : Finset S) (u : Fin n → S → ℝ)
    (J C₀ C : ℝ) (x : S → ℕ) (w : Bool → ℝ) (cost : ℝ) : Prop :=
  ∃ b : Bool,
    (b = true → (∀ y, N.linked A x y → 2 ≤ ∑ i ∈ A, y i → ∀ j, 0 < y j → ¬ N.Marked A j) ∧
      ∀ i ∈ A, unitCount i ∈ N.linkage A x → ∀ k, C₀*J < u k i) ∧
    (b = false → ∀ i ∈ A, unitCount i ∈ N.linkage A x → ∀ k, u k i ≤ C*J) ∧
    cost ≤ w b

theorem ClassChoice.mono {w v : Bool → ℝ} {z C' : ℝ}
    (h : N.ClassChoice A u J C₀ C x w z) (jp : 0 ≤ J) (l : C ≤ C') (b : ∀ i, w i ≤ v i) :
    N.ClassChoice A u J C₀ C' x v z := by
  obtain ⟨i,f,t,p⟩ := h
  exact ⟨i,f,fun m j d y k => (t m j d y k).trans (mul_le_mul_of_nonneg_right l jp),
    p.trans (b i)⟩

theorem classChoiceSet (w : ↥(N.highClasses A) → Bool → ℝ) (z : ↥(N.highClasses A) → ℝ)
    (h : ∀ t, N.ClassChoice A u J C₀ C (highRoot t) (w t) (z t)) :
    ∃ T : Finset ↥(N.highClasses A),
    (∀ t ∈ T, ∀ y, N.linked A (highRoot t) y → 2 ≤ ∑ i ∈ A, y i → ∀ j, 0 < y j → ¬ N.Marked A j) ∧
    (∀ t ∈ T, ∀ i ∈ A, unitCount i ∈ N.linkage A (highRoot t) → ∀ k, C₀*J < u k i) ∧
    (∀ t ∉ T, ∀ i ∈ A, unitCount i ∈ N.linkage A (highRoot t) → ∀ k, u k i ≤ C*J) ∧
    ∀ t, z t ≤ w t (decide (t ∈ T)) := by
  classical
  unfold ClassChoice at h
  choose b p q l using h
  let T := Finset.univ.filter fun t => b t = true
  have y (t) : t ∈ T ↔ b t = true := by simp [T]
  refine ⟨T,fun t m => (p t ((y t).mp m)).1,fun t m => (p t ((y t).mp m)).2,
    fun t m => q t (Bool.eq_false_iff.mpr (mt (y t).mpr m)),?_⟩
  intro t
  simpa [T] using! l t

end SpatialBarrier.Network

end


/-! ### NonexactRate (Part19) -/


section

open Real
namespace SpatialBarrier.Network

theorem nonexactRate {T L J w V O X D B γ a g i m K : ℝ}
    (jp : 0 ≤ J) (gp : 0 ≤ g) (ip : 0 ≤ i) (op : 0 ≤ O) (xp : 0 ≤ X)
    (dp : 0 ≤ D) (yp : 0 < γ) (ap : 0 ≤ a)
    (lo : B/γ ≤ w) (hi : w*T ≤ a/(3*O+1)) (cap : w*(T*L) ≤ 22*V)
    (pay : w*(γ*i) ≤ m + w*(3*O*T*g+(O*(1+3*(D*L))+X)*T*J)+K*J) :
    B*i ≤ m + a*g + ((O+X)*(a/(3*O+1)) + 3*O*D*(22*V) + K)*J := by
  have low := mul_le_mul_of_nonneg_right ((div_le_iff₀ yp).mp lo) ip
  have q : 3*O*(w*T) ≤ a := by
    have y := (le_div_iff₀ (by positivity : 0 < 3*O+1)).mp hi
    have z : 0 ≤ w*T ∨ w*T ≤ 0 := le_total _ _
    rcases z with h|h
    · linarith
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans ap
  have h := mul_le_mul_of_nonneg_right q gp
  have e := mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left hi (add_nonneg op xp))
      (mul_le_mul_of_nonneg_left cap (show 0 ≤ 3*O*D by positivity))) jp
  linarith only [low,h,e,pay]

end SpatialBarrier.Network

end


/-! ### TraceHighPatchSample (Part19) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry MeasureTheory
namespace SpatialBarrier.Network.Selection

theorem lowerSample {X : Type*} [Fintype X] (p : FinLaw X) (f : X → ℝ) :
    ∃ x, f x ≤ p.avg f := by
  have pos : 0 < ∑ i, p.w i := by rw [p.mass]; exact one_pos
  obtain ⟨i,w⟩ : ∃ i, 0 < p.w i := by
    by_contra! no
    exact pos.not_ge (Finset.sum_nonpos fun j _ => no j)
  by_contra! no
  have t : p.avg (fun _ => p.avg f) < p.avg f :=
    Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (no j).le (p.pos j))
      ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (no i) w⟩
  rw [p.const] at t
  exact lt_irrefl _ t

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ} [Nonempty (Fin n)]
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} (d : D.Regular U)
    (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    {G : (Fin n → ℝ) → ℝ} (I : Finset (Fin n)) (δ : ℝ) {L X H M : ℝ}

theorem patchSample (g : ValidPrice G L X H M) (v : Fin n → ℝ) (l : ∀ i, ↥(e i).val) :
    ∃ a : Fin n → β, (∫ x, ∑ i, D.samplePrice d u hu up l a x G I δ i * v i ∂doubleLaw) ≤
      ∑ i, D.rowCount d u hu up i l G I δ * v i := by
  have t : 0 < (D.raw l u).total :=
    Finset.sum_pos (fun i _ => (d.positive l hu up).xp i) Finset.univ_nonempty
  have b (a : Fin n → β) (i : Fin n) :
      Integrable (fun x => D.samplePrice d u hu up l a x G I δ i) doubleLaw := by
    let P := (D.raw l u).atPoint D.T (d.positive l hu up) a
    have z : Integrable (fun r => P.meanPrice G (r*(D.raw l u).total) P.x P.b i) doubleLaw :=
      windowInt doubleSupport t ((P.meanContinuous g.smooth g.ray _ id).mono
        (fun _ w => t.trans_le w.1)) (mem_of_mem_nhds (bandMem t))
    exact z.const_mul _
  have m := d.closed l hu (fun i j => (up i j).le)
  let p : FinLaw (Fin n → β) := ⟨(D.raw l u).p,m.prob,m.mass⟩
  let f := fun a : Fin n → β => ∫ x, ∑ i, D.samplePrice d u hu up l a x G I δ i * v i ∂doubleLaw
  obtain ⟨a,h⟩ := lowerSample p f
  refine ⟨a,h.trans_eq ?_⟩
  have e' (a) : f a = ∑ i, (∫ x, D.samplePrice d u hu up l a x G I δ i ∂doubleLaw) * v i := by
    unfold f
    rw [integral_finsetSum _ (fun i _ => (b a i).mul_const (v i))]
    simp only [integral_mul_const]
  simp only [FinLaw.avg,e',rowCount,Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighRowAverage (Part19) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw MeasureTheory Equiv
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ} [Nonempty (Fin n)]
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} (d : D.Regular U)
    (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    {G : (Fin n → ℝ) → ℝ} (I : Finset (Fin n)) (δ : ℝ) {L X H M : ℝ}

noncomputable def rowAverage (G : (Fin n → ℝ) → ℝ) (r : S → ℕ) (i : Fin n) :=
  (independent (D.shares u d hu)).avg (fun l => D.rowCount d u hu up i l G I δ *
    N.linkField A r F (u i) D.cap D.level (e i))

theorem lowerRows (g : ValidPrice G L X H M) (r : S → ℕ) :
    ∃ (l : ∀ i, ↥(e i).val) (a : Fin n → β),
      (∫ x, ∑ i, D.samplePrice d u hu up l a x G I δ i *
        N.linkField A r F (u i) D.cap D.level (e i) ∂doubleLaw) ≤
      ∑ i, D.rowAverage d u hu up I δ G r i := by
  let p := independent (D.shares u d hu)
  let v := fun i => N.linkField A r F (u i) D.cap D.level (e i)
  let f := fun l i => D.rowCount d u hu up i l G I δ * v i
  obtain ⟨l,b⟩ := lowerSample p (fun l => ∑ i, f l i)
  rw [p.sumAvg f] at b
  obtain ⟨a,c⟩ := D.patchSample d u hu up I δ g v l
  exact ⟨l,a,c.trans b⟩

theorem assignmentCount (g : ValidPrice G L X H M) (r : S → ℕ) {C : ℝ}
    (h : ∀ (l : Perm (Fin n) → ∀ i, ↥(e i).val) (a : Perm (Fin n) → Fin n → β),
      0 ≤ (uniform (Perm (Fin n))).avg (fun σ => ∫ x,
        ∑ i, D.samplePrice d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j))
          (l σ) (a σ) x G I δ i * N.linkField A r F (u (σ i)) D.cap D.level (e i) ∂doubleLaw) + C) :
    0 ≤ (uniform (Perm (Fin n))).avg (fun σ => ∑ i,
      D.rowAverage d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j)) I δ G r i) + C := by
  choose l a b using fun σ : Perm (Fin n) => D.lowerRows d (u ∘ σ)
    (fun j => hu (σ j)) (fun j => up (σ j)) I δ g r
  exact (h l a).trans (add_le_add ((FinLaw.uniform _).mono b) le_rfl)

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighSum (Part19) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} (d : D.Regular U)
    (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)

noncomputable def driftCost (v : (S → ℝ) → S → ℝ) :=
  (independent (D.shares u d hu)).avg
    (fun l => ∑ k, D.slotDrift u G I δ k l (d.positive l hu up) (v (u k)))

noncomputable def reserveCost :=
  (independent (D.shares u d hu)).avg
    (fun l => ∑ k, D.slotReserve u G I δ k l (d.positive l hu up))

noncomputable def exchangeCost :=
  (independent (D.shares u d hu)).avg (D.commonCost u 0 δ G I)

theorem sumIndependent {r : S → ℕ} {c η J : ℝ} {L : Fin n → ℝ}
    {v : (S → ℝ) → S → ℝ}
    (p : ∀ k, D.IndependentRow u G I δ k d hu up r (v (u k)) c η (L k) J) :
    (∑ k, D.rowAverage d u hu up I δ G r k) ≤
      D.driftCost d u hu up G I δ v + c*D.reserveCost d u hu up G I δ +
      (η*D.exchangeCost d u hu G I δ + (∑ k, L k)*J) := by
  have b := Finset.sum_le_sum (s := Finset.univ) fun k _ => p k
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at b
  unfold driftCost reserveCost exchangeCost commonCost rowAverage
  simp only [sumAvg]
  exact b

end SpatialBarrier.Network.Selection

end


/-! ### ChartBridgeBandPrice (Part19) -/


section

open Real Set Filter Topology Equiv SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (W : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} (reg : W.Regular U)
    (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)


noncomputable def sampleW (σ : Perm (Fin n)) (l : ∀ i, ↥(e i).val) :=
  outerWeight δ ((W.raw l (u ∘ σ)).mean W.T G I)

noncomputable def permLaw (σ : Perm (Fin n)) :=
  independent (W.shares (u ∘ σ) reg (fun i => hu (σ i)))

noncomputable def orbitWeight :=
  (uniform (Perm (Fin n))).avg (fun σ =>
    (W.permLaw reg u hu σ).avg (W.sampleW u G I δ σ))

noncomputable def orbitExchange :=
  (uniform (Perm (Fin n))).avg (fun σ =>
    W.exchangeCost reg (u ∘ σ) (fun i => hu (σ i)) G I δ)

noncomputable def orbitDrift (f : (S → ℝ) → S → ℝ) :=
  (uniform (Perm (Fin n))).avg (fun σ =>
    W.driftCost reg (u ∘ σ) (fun i => hu (σ i)) (fun i => up (σ i)) G I δ f)

noncomputable def orbitReserve :=
  (uniform (Perm (Fin n))).avg (fun σ =>
    W.reserveCost reg (u ∘ σ) (fun i => hu (σ i)) (fun i => up (σ i)) G I δ)

structure PriceBand (T J V C : ℝ) : Prop where
  low : ∀ σ, outerWeight δ (T*(-log T)) ≤
    22*V*(W.permLaw reg u hu σ).avg (W.sampleW u G I δ σ)
  high : ∀ σ l, 0 < W.sampleW u G I δ σ l ∧
    W.sampleW u G I δ σ l ≤ 22*V*outerWeight δ (T*(-log T)) ∧
    W.sampleW u G I δ σ l / ((W.raw l (u ∘ σ)).mean W.T G I) ≤
      (22*V)^2*(outerWeight δ (T*(-log T))/(T*(-log T)))
  shift : ∀ σ τ,
    |(W.permLaw reg u hu σ).avg (W.sampleW u G I δ σ) -
      (W.permLaw reg u hu τ).avg (W.sampleW u G I δ τ)| ≤
        C*outerWeight δ (T*(-log T))*√(J/T)

variable {W reg u hu G I δ} {T J V C : ℝ}

theorem PriceBand.floor (h : W.PriceBand reg u hu G I δ T J V C) :
    outerWeight δ (T*(-log T)) ≤ 22*V*W.orbitWeight reg u hu G I δ := by
  have b := (uniform (Perm (Fin n))).mono (f := fun _ => outerWeight δ (T*(-log T))) h.low
  rw [FinLaw.const,FinLaw.mul] at b
  exact b

variable (W G I)
theorem PriceBand.choice {κ Y₀ V : ℝ} (wp : 1 ≤ Y₀) (kp : 0 < κ)
    (vp : 0 ≤ V) (m : ℕ) (X : ℝ) :
    ∃ B ≥ (0:ℝ), ∀ (reg : W.Regular U) (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U)
      (δ T J C : ℝ), 0 < δ → 0 < T → 1 ≤ -log T →
      W.PriceBand reg u hu G I δ T J V C →
      (∀ (σ : Perm (Fin n)) i j, 1 ≤ Y₀*W.prob i (u (σ i)) j) →
      (∀ (σ : Perm (Fin n)) k l, W.PaidLine (u ∘ σ) 0 δ G I X κ m k l) →
      ∀ σ l l', |W.sampleW u G I δ σ l-W.sampleW u G I δ σ l'| ≤
        B*√(W.orbitExchange reg u hu G I δ * outerWeight δ (T*(-log T))/(T*(-log T))) := by
  obtain ⟨B,bp,b⟩ := W.choiceOscillation G I wp kp (H := 22*V) (by positivity) m
  refine ⟨B,bp,?_⟩
  intro r x hx y t j c dp tp late price floor line
  have p := mul_pos tp (one_pos.trans_le late)
  have w := (outerBounds dp p).1
  exact b x y _ _ X (fun σ => W.shares (x ∘ σ) r (fun i => hx (σ i))) dp
    (div_nonneg w.le p.le) floor line (fun σ l => (price.high σ l).2.2)

end SpatialBarrier.Network.Selection

end


/-! ### RowDirect (Part19) -/


section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u M : S → ℝ} {Y : A → F → ℕ}

theorem rowDirect
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (e : E) (k : F) (g : ℝ) :
    (∑ j : k.val, N.direct e u j.val.val g) +
      ∑ j : N.capableRow A F k, N.faceYield A F u M n j.val k * N.direct e u j.val g =
      g*(N.linkMultiplier A F M n k e u*monomial (missingPart A u) (N.src e)) := by
  classical
  rw [← rowPriceSum c p ub n k (fun i => N.direct e u i g)]
  unfold linkMultiplier
  rw [mul_right_comm (N.flux (residentPart A u) e),factorFlux]
  simp only [charge,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases m : i ∈ A
  · simp only [projection,ite_eq_left m,direct]
    ring
  have w : i ∉ donors A F := fun b => m (Finset.mem_filter.mp b).1
  have d : tag A F i k = 0 := by
    unfold tag
    apply ite_eq_right
    rintro ⟨j,_,rfl⟩
    exact m j.property
  simp [projection,m,linkCoeff,w,d]

end SpatialBarrier.Network

end


/-! ### AssignedPrice (Part19) -/


section

open SpatialBarrier.Frame SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M : S → ℝ} {Y : A → F → ℕ} {d : ℕ} [Fintype ι]

theorem assignedPrice
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (u : Fin d → S → ℝ) (up : ∀ l i, i ∉ A → 0 < u l i)
    (ub : ∀ l i, i ∉ A → u l i ≤ M i)
    (n : ℕ) (e : E) (f : Fin d ≃ ↥F) (I : Finset (Fin d)) (Z : Fin d → ℝ) (s R : ℝ)
    (o : ι → S) (a : (Σ k, ↥(N.capableRow A F (f k))) ≃ ι)
    (idx : ∀ k j, o (a ⟨k,j⟩) = j.val)
    (p : ∀ k, FinLaw ↥(f k).val) (pos : ∀ k b, 0 < (p k).w b)
    (P : (∀ k, ↥(f k).val) → ScaleData d ι)
    (slot : ∀ x k j, (P x).slot (a ⟨k,j⟩) = k)
    (weight : ∀ x k j, (P x).w (a ⟨k,j⟩) = N.faceYield A F (u k) M n j.val (f k)) :
    (independent p).avg (fun x =>
      (P x).commonArrow I s (N.sampledArrow (P x) A u
        (fun k => (x k).val.val) (fun k => (p k).w (x k)) o e Z R)) =
      ∑ k, localPrice I k (Z k) s *
        (N.linkMultiplier A F M n (f k) e (u k)*monomial (missingPart A (u k)) (N.src e)) := by
  classical
  let b := fun k (j : ↥(f k).val) => N.direct e (u k) j.val.val (localPrice I k (Z k) s)
  let v := fun k => ∑ j : N.capableRow A F (f k), N.faceYield A F (u k) M n j.val (f k) *
      N.direct e (u k) j.val (localPrice I k (Z k) s)
  refine Eq.trans (b := (independent p).avg (fun x =>
    (∑ k, b k (x k)/(p k).w (x k)) + ∑ k, v k)) ?_ ?_
  · apply congrArg (independent p).avg
    funext x
    rw [N.commonPhysical _ _ _ _ _ _ _ _ _ _ _ a (slot x)]
    simp only [weight,idx,b,v]
  rw [FinLaw.add,FinLaw.const,cancelMember p pos b,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => rowDirect c (up k) (ub k) n e (f k) _

end SpatialBarrier.Network

end


/-! ### HighPriceRange (Part19) -/


section

open Real
namespace SpatialBarrier.Frame

variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem highPriceRange (I : Finset (Fin n)) (k : Fin n) {d s C M : ℝ}
    (sp : 0 < s) (su : s ≤ 1) (dp : 0 < d) (du : d ≤ 1) (mp : 0 < M)
    (high : M ≤ C*s*s) (floor : M ≤ C*s*d) :
    |localPrice I k d s| ≤ 5*log (C*s/M) := by
  have h (x : ℝ) (xp : 0 < x) (e : M ≤ C*s*x) : -log x ≤ log (C*s/M) := by
    rw [← log_inv]
    apply log_le_log (inv_pos.mpr xp)
    rw [← one_div,div_le_div_iff₀ xp mp,one_mul]
    exact e
  have a := h s sp high
  have b := h d dp floor
  have l := log_nonpos sp.le su
  have r := log_nonpos dp.le du
  unfold localPrice
  split <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

namespace ScaleData

theorem commonSize (S : ScaleData n ι) (I : Finset (Fin n)) (e : HighArrow n ι)
    {s C M : ℝ} (sp : 0 < s) (su : s ≤ 1) (mp : 0 < M)
    (high : M ≤ C*s*s) (floor : ∀ i, M ≤ C*s*e.d i)
    (dp : ∀ i, 0 < e.d i) (du : ∀ i, e.d i ≤ 1)
    (pos : ∀ i, 0 ≤ e.m i) (bound : ∀ i, e.m i ≤ M)
    (term : ∀ k, 0 ≤ e.gain k ∧ 0 ≤ e.loss k)
    (don : ∀ i, 0 ≤ e.input i ∧ 0 ≤ e.output i) :
    |S.commonArrow I s e| ≤ S.totalCoeff e*(M*(5*log (C*s/M))) := by
  have one (k) (a b : ℝ) (p : 0 ≤ a ∧ 0 ≤ b) :
      |(a-b)*(e.m k*localPrice I k (e.d k) s)| ≤ (a+b)*(M*(5*log (C*s/M))) := by
    rw [abs_mul,abs_mul]
    have u := highPriceRange I k sp su (dp k) (du k) mp high (floor k)
    exact mul_le_mul (abs_le.mpr ⟨by linarith [p.1,p.2],by linarith [p.1,p.2]⟩)
      (mul_le_mul ((abs_of_nonneg (pos k)).trans_le (bound k)) u (abs_nonneg _) mp.le)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (add_nonneg p.1 p.2)
  unfold commonArrow totalCoeff
  rw [add_mul,Finset.sum_mul,Finset.sum_mul]
  refine (abs_add_le _ _).trans (add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => one k _ _ (term k)))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
  rw [abs_mul,abs_of_nonneg (S.wp i),mul_assoc (S.w i)]
  exact mul_le_mul_of_nonneg_left (one _ _ _ (don i)) (S.wp i)

end ScaleData
end SpatialBarrier.Frame

end


/-! ### PermutationRates (Part19) -/


section

open Real
namespace SpatialBarrier.Network

variable {S : Type*} [Fintype S] {n : ℕ}

theorem permutationRates (A : Finset S) (a : S → ℕ) (x y : Fin n → S → ℝ)
    (p c d : Fin n → ℝ) {J H K s M L : ℝ}
    (xp : ∀ k, ∀ i ∈ A, 0 ≤ x k i) (yp : ∀ k, ∀ i ∈ A, 0 ≤ y k i)
    (xt : ∀ k, ∀ i ∈ A, x k i ≤ H*s) (yt : ∀ k, ∀ i ∈ A, y k i ≤ H*s)
    (dist : ∀ k, ∀ i ∈ A, |√(x k i)-√(y k i)| ≤ √J)
    (high : 2 ≤ ∑ i ∈ A, a i) (tu : H*s ≤ 1) (mt : M ≤ H*s)
    (hp : 0 ≤ H)
    (xm : ∀ k, monomial (missingPart A (x k)) a ≤ M)
    (ym : ∀ k, monomial (missingPart A (y k)) a ≤ M)
    (price : ∀ k, |p k| ≤ 5*L)
    (cap : ∀ k, |c k| ≤ K) (diff : ∀ k, |c k-d k| ≤ K*√J) :
    |(∑ k, p k*(c k*monomial (missingPart A (x k)) a))-
      ∑ k, p k*(d k*monomial (missingPart A (y k)) a)| ≤
      (n*5*K*(2*((∑ i ∈ A, a i : ℕ) : ℝ)+1)*√H)*L*√(s*M*J) := by
  classical
  let D : ℝ := ((∑ i ∈ A, a i : ℕ) : ℝ)
  have pos (u : S → ℝ) (h : ∀ i ∈ A, 0 ≤ u i) : 0 ≤ monomial (missingPart A u) a := by
    refine Finset.prod_nonneg fun i _ => pow_nonneg ?_ _
    unfold missingPart
    split
    next hi => exact h i hi
    exact zero_le_one
  have b (k) :
      |p k*(c k*monomial (missingPart A (x k)) a)-p k*(d k*monomial (missingPart A (y k)) a)| ≤
        5*L*(K*(2*D+1)*√(H*s*M*J)) := by
    have o := slotOscillation A a (x k) (y k) (xp k) (yp k) (xt k) (yt k) (dist k) high tu
    have h := highRateVariation (pos _ (xp k)) (pos _ (yp k)) (xm k) (ym k) mt
      (Nat.cast_nonneg _) o (cap k) (diff k)
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (price k) h (abs_nonneg _) ((abs_nonneg _).trans (price k))
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => b k).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    show H*s*M*J = H*(s*M*J) by ring,sqrt_mul hp]
  unfold D
  ring

end SpatialBarrier.Network

end


/-! ### ProxyOscillation (Part19) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M : S → ℝ} {Y : A → F → ℕ} {d : ℕ}

noncomputable def assignedRow (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (M : S → ℝ) (n : ℕ) (e : E) (f : Fin d ≃ ↥F) (I : Finset (Fin d))
    (Z : Fin d → ℝ) (s : ℝ) (u : Fin d → S → ℝ) :=
  ∑ k, localPrice I k (Z k) s *
    (N.linkMultiplier A F M n (f k) e (u k)*monomial (missingPart A (u k)) (N.src e))

theorem proxyOscillation
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    {U : Set (S → ℝ)} (compact : IsCompact U) (p : ∀ u ∈ U, ∀ j, j ∉ A → 0 < u j)
    (ub : ∀ u ∈ U, ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (e : E) (f : Fin d ≃ ↥F) (I : Finset (Fin d))
    (high : 2 ≤ ∑ i ∈ A, N.src e i) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (u v : Fin d → S → ℝ) (Z : Fin d → ℝ) (s J C b : ℝ),
    (∀ i, u i ∈ U) → (∀ i, v i ∈ U) →
    (∀ i j, 0 < u i j) → (∀ i j, 0 < v i j) →
    (∀ i j, j ∈ A → u i j ≤ s) → (∀ i j, j ∈ A → v i j ≤ s) →
    (∀ i j, |√(u i j)-√(v i j)| ≤ √J) →
    0 < s → s ≤ 1 → 0 < b → b ≤ s → b ≤ C*s*s →
    (∀ i, monomial (missingPart A (u i)) (N.src e) ≤ b) →
    (∀ i, monomial (missingPart A (v i)) (N.src e) ≤ b) →
    (∀ i, 0 < Z i) → (∀ i, Z i ≤ 1) → (∀ i, b ≤ C*s*Z i) →
    |N.assignedRow A F M n e f I Z s u - N.assignedRow A F M n e f I Z s v| ≤
      V*log (C*s/b)*√(s*b*J) := by
  choose L lp z using fun k : Fin d => rootBoxLipschitz compact (N.linkMultiplier A F M n (f k) e)
    (fun x a => linkMultiplierSmooth c (p x a) (ub x a) n (f k) e)
  let K := ∑ k, L k
  have kp : 0 ≤ K := Finset.sum_nonneg fun k _ => lp k
  have l (k) : L k ≤ K := Finset.single_le_sum (fun i _ => lp i) (Finset.mem_univ k)
  refine ⟨d*5*K*(2*((∑ i ∈ A, N.src e i : ℕ) : ℝ)+1)*√1,by positivity,?_⟩
  intro u v Z s J C b cu cv up vp ux vx osc sp su bp bs bys hu hv zp zu floor
  exact permutationRates A (N.src e) u v (fun k => localPrice I k (Z k) s)
    (fun k => N.linkMultiplier A F M n (f k) e (u k))
    (fun k => N.linkMultiplier A F M n (f k) e (v k)) (H := 1)
    (fun k i _ => (up k i).le) (fun k i _ => (vp k i).le)
    (by simpa using! ux) (by simpa using! vx) (fun k i _ => osc k i) high (by simpa using! su)
    (by simpa using! bs) zero_le_one hu hv
    (fun k => highPriceRange I k sp su (zp k) (zu k) bp bys (floor k))
    (fun k => (z k _ (cu k)).1.trans (l k))
    (fun k => ((z k _ (cu k)).2 _ (cv k) J (up k) (vp k) (osc k)).trans
      (mul_le_mul_of_nonneg_right (l k) (sqrt_nonneg _)))

end SpatialBarrier.Network

end


/-! ### DirectPrice (Part19) -/


section

namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {u M : S → ℝ} {Y : A → F → ℕ}

theorem directPrice
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (p : ∀ i, i ∉ A → 0 < u i) (ub : ∀ i, i ∉ A → u i ≤ M i)
    (n : ℕ) (e : E) (g : F → ℝ) :
    (∑ k : F, ((∑ j : k.val, N.direct e u j.val.val (g k)) +
      ∑ j : N.capableRow A F k, N.faceYield A F u M n j.val k *
        N.direct e u j.val (g k))) =
    N.flux u e*(charge (projection A (N.dst e))
      (N.donorPrice A (donors A F) u M n (terminalBill A F g)) -
      charge (projection A (N.src e)) (N.donorPrice A (donors A F) u M n (terminalBill A F g))) := by
  classical
  have t (k : F) := rowPriceSum c p ub n k (fun i => N.direct e u i (g k))
  simp_rw [← t]
  rw [Finset.sum_comm]
  simp only [charge,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : N.donorPrice A (donors A F) u M n (terminalBill A F g) i =
      ∑ k, N.linkCoeff A F u M n k i * g k := by
    by_cases b : i ∈ donors A F
    · rw [yieldBill c p ub n g i b]
      simp only [linkCoeff,ite_eq_left b]
    rw [pricedLeaf c p ub n _ i b]
    simp only [linkCoeff,ite_eq_right b,terminalBill]
  rw [eq,← sub_mul,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases m : i ∈ A
  · simp only [projection,ite_eq_left m,direct]
    ring
  have w : i ∉ donors A F := fun b => m (Finset.mem_filter.mp b).1
  have d : tag A F i k = 0 := by
    unfold tag
    apply ite_eq_right
    rintro ⟨j,_,rfl⟩
    exact m j.property
  simp [projection,m,linkCoeff,w,d]

end SpatialBarrier.Network

end


/-! ### BillMean (Part19) -/


section

open SpatialBarrier.Frame SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M : S → ℝ} {Y : A → F → ℕ} {d : ℕ} [NeZero d] [Fintype ι]

theorem billMean
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    (u : Fin d → S → ℝ) (up : ∀ l i, i ∉ A → 0 < u l i)
    (ub : ∀ l i, i ∉ A → u l i ≤ M i)
    (n : ℕ) (e : E) (f : Fin d ≃ ↥F) (I : Finset (Fin d)) (Z : F → ℝ) (h s R : ℝ)
    (o : ι → S) (a : (Σ k, ↥(N.capableRow A F (f k))) ≃ ι)
    (idx : ∀ k j, o (a ⟨k,j⟩) = j.val)
    (p : Perm (Fin d) → ∀ k, FinLaw ↥(f k).val) (pos : ∀ σ k b, 0 < (p σ k).w b)
    (P : Perm (Fin d) → (∀ k, ↥(f k).val) → ScaleData d ι)
    (slot : ∀ σ x k j, (P σ x).slot (a ⟨k,j⟩) = k)
    (weight : ∀ σ x k j, (P σ x).w (a ⟨k,j⟩) = N.faceYield A F (u (σ k)) M n j.val (f k)) :
    (uniform (Perm (Fin d))).avg (fun σ => (independent (p σ)).avg (fun x =>
      (P σ x).commonArrow I s (N.sampledArrow (P σ x) A (u ∘ σ)
        (fun k => (x k).val.val) (fun k => (p σ k).w (x k)) o e (fun k => Z (f k)+h) R))) =
      (uniform (Fin d)).avg (fun l => N.flux (u l) e *
        (charge (projection A (N.dst e)) (N.billPrice A F (u l) M n f I Z h s) -
        charge (projection A (N.src e)) (N.billPrice A F (u l) M n f I Z h s))) := by
  rw [N.physicalMean A u e o (fun k (b : ↥(f k).val) => b.val.val) a _ I s R p pos P
    (fun k l j => N.faceYield A F (u l) M n j.val (f k)) slot weight]
  apply congrArg (uniform (Fin d)).avg
  funext l
  unfold billPrice proxyBill
  rw [← directPrice c (up l) (ub l) n e,← Equiv.sum_comp f (fun k : F => ((∑ j : k.val, N.direct e (u l) j.val.val (localPrice I (f.symm k) (Z k+h) s)) +
      ∑ j : N.capableRow A F k, N.faceYield A F (u l) M n j.val k *
        N.direct e (u l) j.val (localPrice I (f.symm k) (Z k+h) s)))]
  simp only [idx,Equiv.symm_apply_apply]

end SpatialBarrier.Network

end


/-! ### ProxyVariation (Part19) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M : S → ℝ} {Y : A → F → ℕ} {d : ℕ} [Fintype ι]

theorem proxyVariation
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    {U : Set (S → ℝ)} (compact : IsCompact U) (res : ∀ u ∈ U, ∀ j, j ∉ A → 0 < u j)
    (ub : ∀ u ∈ U, ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (e : E) (f : Fin d ≃ ↥F) (I : Finset (Fin d))
    (high : 2 ≤ ∑ i ∈ A, N.src e i) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ (u : Fin d → S → ℝ) (Z : F → ℝ) (h s R J C b : ℝ)
    (o : ι → S) (a : (Σ k, ↥(N.capableRow A F (f k))) ≃ ι)
    (_idx : ∀ k j, o (a ⟨k,j⟩) = j.val)
    (p : Perm (Fin d) → ∀ k, FinLaw ↥(f k).val) (_pos : ∀ σ k b, 0 < (p σ k).w b)
    (P : Perm (Fin d) → (∀ k, ↥(f k).val) → ScaleData d ι)
    (_slot : ∀ σ x k j, (P σ x).slot (a ⟨k,j⟩) = k)
    (_weight : ∀ σ x k j, (P σ x).w (a ⟨k,j⟩) = N.faceYield A F (u (σ k)) M n j.val (f k)),
    (∀ i, u i ∈ U) → (∀ i j, 0 < u i j) → (∀ i j, j ∈ A → u i j ≤ s) →
    (∀ i j l, |√(u i l)-√(u j l)| ≤ √J) →
    0 < s → s ≤ 1 → 0 < b → b ≤ s → b ≤ C*s*s →
    (∀ i, monomial (missingPart A (u i)) (N.src e) ≤ b) →
    (∀ i, 0 < Z i+h) → (∀ i, Z i+h ≤ 1) → (∀ i, b ≤ C*s*(Z i+h)) →
    ∀ σ τ, |(independent (p σ)).avg (fun x =>
      (P σ x).commonArrow I s (N.sampledArrow (P σ x) A (u ∘ σ)
        (fun k => (x k).val.val) (fun k => (p σ k).w (x k)) o e (fun k => Z (f k)+h) R)) -
      (independent (p τ)).avg (fun x =>
      (P τ x).commonArrow I s (N.sampledArrow (P τ x) A (u ∘ τ)
        (fun k => (x k).val.val) (fun k => (p τ k).w (x k)) o e (fun k => Z (f k)+h) R))| ≤
      V*log (C*s/b)*√(s*b*J) := by
  obtain ⟨V,vp,w⟩ := proxyOscillation c compact res ub n e f I high
  refine ⟨V,vp,?_⟩
  intro u Z h s R J C b o a idx p pos P slot weight loc up tube osc sp su bp bs bys hu zp zu floor σ τ
  have y (l : Perm (Fin d)) := assignedPrice c (u ∘ l) (fun k => res _ (loc (l k)))
    (fun k => ub _ (loc (l k))) n e f I (fun k => Z (f k)+h) s R o a idx (p l) (pos l)
    (P l) (slot l) (weight l)
  rw [y σ,y τ]
  exact w (u ∘ σ) (u ∘ τ) (fun k => Z (f k)+h) s J C b
    (fun _ => loc _) (fun _ => loc _) (fun _ => up _) (fun _ => up _)
    (fun _ => tube _) (fun _ => tube _) (fun k => osc (σ k) (τ k)) sp su bp bs bys
    (fun _ => hu _) (fun _ => hu _) (fun _ => zp _) (fun _ => zu _) (fun _ => floor _)

end SpatialBarrier.Network

end


/-! ### ArrowAllowance (Part19) -/


section

open Real
namespace SpatialBarrier.Frame.ScaleData

variable {ι : Type*} [Fintype ι] {n : ℕ} {S : ScaleData n ι} {e : HighArrow n ι}
    {C B t q ρ s M D K L U W V H : ℝ}

theorem WithinProxy.allowance (p : S.WithinProxy e C B t q ρ)
    (I : Finset (Fin n)) (sp : 0 < s) (su : s ≤ 1) (mp : 0 < M)
    (high : M ≤ D*s*s) (floor : ∀ i, M ≤ D*s*e.d i)
    (bound : ∀ i, e.m i ≤ M) (coeff : S.totalCoeff e ≤ K)
    (hp : 0 ≤ H) (lp : 0 ≤ L) (osc : |log t-log s| ≤ L)
    (u : U+4*L ≤ H) (w : W+4*L ≤ H) (v : V+4*L ≤ H) :
    |S.commonArrow I s e| ≤ K*(M*(5*log (D*s/M))) ∧
    S.commonArrow I s e ≤ S.pricedArrow I t U W V e + K*(M*H+e.R) := by
  have a : 0 ≤ log (D*s/M) := by
    apply log_nonneg
    exact (one_le_div mp).mpr (high.trans (mul_le_of_le_one_right
      (nonneg_of_mul_nonneg_left (mp.le.trans high) sp) su))
  refine ⟨(S.commonSize I e sp su mp high floor p.dp p.du p.mp bound p.tp p.bp).trans
    (mul_le_mul_of_nonneg_right coeff (by positivity)),?_⟩
  exact (S.commonBound I e p.mp bound p.tp p.bp hp p.rp lp osc u w v).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right coeff
      (add_nonneg (mul_nonneg mp.le hp) p.rp)))

end SpatialBarrier.Frame.ScaleData

end


/-! ### ChoiceCost (Part19) -/


section

open Real
namespace SpatialBarrier

theorem choiceCost {M Q A B W Y H T η : ℝ} (tp : 0 < T) (mp : 0 ≤ M) (qp : 0 ≤ Q)
    (wp : 0 ≤ W) (yp : 0 ≤ Y) (ep : 0 ≤ η)
    (price : √M*Y ≤ H*T) (late : (A*B*H)^2*T ≤ 4*η) :
    A*√(Q*W/T)*(B*M*Y) ≤ η*Q+W*M := by
  have y : M*Y^2 ≤ (H*T)^2 := by
    simpa [mul_pow,sq_sqrt mp] using! pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg M) yp) price 2
  have z : (A*B)^2*(M*Y^2) ≤ 4*η*T := by
    refine (mul_le_mul_of_nonneg_left y (sq_nonneg _)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right late tp.le]
  have e : (A*√(Q*W/T)*(B*M*Y))^2 =
      Q*W*M*((A*B)^2*(M*Y^2))/T := by
    simp only [mul_pow,sq_sqrt (div_nonneg (mul_nonneg qp wp) tp.le)]
    field_simp
  have r : (A*√(Q*W/T)*(B*M*Y))^2 ≤ (η*Q+W*M)^2 := by
    rw [e,div_le_iff₀ tp]
    linarith only [mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ Q*W*M),
      mul_nonneg (sq_nonneg (η*Q-W*M)) tp.le]
  exact le_of_sq_le_sq r (by positivity)

end SpatialBarrier

end


/-! ### AssignmentCost (Part19) -/


section

open Real
namespace SpatialBarrier.FinLaw

variable {A B : Type*} [Fintype A] [Fintype B]

theorem assignmentCost (p : FinLaw A) (q : A → FinLaw B) (W R : A → B → ℝ)
    {s M C H J Q X Y U V W₀ η : ℝ}
    (sp : 0 < s) (mp : 0 < M) (cp : 0 < C) (late : 1 ≤ -log s)
    (high : √M ≤ H*s) (hp : 0 ≤ H) (jp : 0 ≤ J) (qp : 0 ≤ Q) (ep : 0 ≤ η)
    (xp : 0 ≤ X) (up : 0 ≤ U) (vp : 0 ≤ V)
    (wp : 0 ≤ W₀) (small : W₀*(s*(-log s)) ≤ 1) (logp : 0 ≤ log (C*s/M))
    (tiny : (X*Y*(H*(1+|log C|)+2))^2*(s*(-log s)) ≤ 4*η)
    (members : ∀ i a b, |W i a-W i b| ≤ X*√(Q*W₀/(s*(-log s))))
    (price : ∀ i a b, |R i a-R i b| ≤ Y*M*log (C*s/M))
    (weights : ∀ i j, |(q i).avg (W i)-(q j).avg (W j)| ≤ U*W₀*√(J/s))
    (rates : ∀ i j, |(q i).avg (R i)-(q j).avg (R j)| ≤ V*log (C*s/M)*√(s*M*J)) :
    p.avg (fun i => (q i).avg (W i)) * p.avg (fun i => (q i).avg (R i)) ≤
      p.avg (fun i => (q i).avg (fun j => W i j*R i j)) +
      (η*Q+W₀*M)+U*V*(H*(1+|log C|)+2)*J := by
  have z := highLogCost sp mp cp late high
  have tp := mul_pos sp (zero_lt_one.trans_le late)
  let I := η*Q+W₀*M
  let D := U*V*(H*(1+|log C|)+2)*J
  have ip : 0 ≤ I := by unfold I; positivity
  have dp : 0 ≤ D := by unfold D; positivity
  have ineq (i a b) : (W i a-W i b)*(R i b-R i a) ≤ I+I := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul (members i a b) (price i b a) (abs_nonneg _) (by positivity)).trans
      ((choiceCost tp mp.le qp wp logp ep z tiny).trans (le_add_of_nonneg_right ip))
  have out (i j) : ((q i).avg (W i)-(q j).avg (W j))*
      ((q j).avg (R j)-(q i).avg (R i)) ≤ D+D := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_mul (weights i j) (rates j i) (abs_nonneg _) (by positivity)).trans
      ((permCost sp mp.le jp wp up vp z small (by positivity)).trans (le_add_of_nonneg_right dp))
  have h := p.nested q W R (fun _ _ => I) (fun _ => D) ineq out
  simpa only [add,const,I,D] using! h

end SpatialBarrier.FinLaw

end


/-! ### PriceAllowance (Part19) -/


section

namespace SpatialBarrier

theorem priceAllowance {W W₀ K R F A B M C T J ε : ℝ}
    (wp : 0 ≤ W) (cap : W ≤ K*W₀) (kp : 0 ≤ K)
    (ap : 0 ≤ A) (bp : 0 ≤ B) (mp : 0 ≤ M) (cp : 0 ≤ C)
    (tp : 0 ≤ T) (jp : 0 ≤ J) (small : W₀*T ≤ K) (ep : ε ≤ 1)
    (h : R ≤ F+A*(M*B+C*(T*J+ε*M))) :
    W*R ≤ W*F + (K*A*(B+C)*(W₀*M) + K*A*C*K*J) := by
  have em : ε*M ≤ M := (mul_le_mul_of_nonneg_right ep mp).trans_eq (one_mul _)
  have h₁ := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl em) cp)) ap))
  calc
    _ ≤ W*(F+A*(M*B+C*(T*J+M))) := mul_le_mul_of_nonneg_left h₁ wp
    _ = W*F + W*(A*(M*B+C*(T*J+M))) := mul_add _ _ _
    _ ≤ W*F + K*W₀*(A*(M*B+C*(T*J+M))) := by
      gcongr
    _ = W*F + (K*A*(B+C)*(W₀*M) + K*A*C*(W₀*T)*J) := by ring
    _ ≤ _ := by gcongr

end SpatialBarrier

end


/-! ### Fourteen (Part19) -/


section

open Real
namespace SpatialBarrier.FinLaw

variable {A B : Type*} [Fintype A] [Fintype B]

theorem fourteen (p : FinLaw A) (q : A → FinLaw B) (W R F : A → B → ℝ)
    {s M C H J Q X Y U V W₀ η K Z D T ε phys : ℝ}
    (sp : 0 < s) (mp : 0 < M) (cp : 0 < C) (late : 1 ≤ -log s)
    (high : √M ≤ H*s) (hp : 0 ≤ H) (jp : 0 ≤ J) (qp : 0 ≤ Q) (ep : 0 ≤ η)
    (xp : 0 ≤ X) (up : 0 ≤ U) (vp : 0 ≤ V)
    (wp : 0 ≤ W₀) (small : W₀*(s*(-log s)) ≤ 1) (logp : 0 ≤ log (C*s/M))
    (tiny : (X*Y*(H*(1+|log C|)+2))^2*(s*(-log s)) ≤ 4*η)
    (members : ∀ i a b, |W i a-W i b| ≤ X*√(Q*W₀/(s*(-log s))))
    (price : ∀ i a b, |R i a-R i b| ≤ Y*M*log (C*s/M))
    (weights : ∀ i j, |(q i).avg (W i)-(q j).avg (W j)| ≤ U*W₀*√(J/s))
    (rates : ∀ i j, |(q i).avg (R i)-(q j).avg (R j)| ≤ V*log (C*s/M)*√(s*M*J))
    (mean : p.avg (fun i => (q i).avg (R i)) = phys)
    (kp : 0 ≤ K) (zp : 0 ≤ Z) (dp : 0 ≤ D) (tp : 0 ≤ T) (eps : ε ≤ 1)
    (scaled : W₀*T ≤ K) (positive : ∀ i j, 0 ≤ W i j) (cap : ∀ i j, W i j ≤ K*W₀)
    (paid : ∀ i j, R i j ≤ F i j+Z*(M*D+K*(T*J+ε*M))) :
    p.avg (fun i => (q i).avg (W i))*phys ≤
      p.avg (fun i => (q i).avg (fun j => W i j*F i j)) +
        ((K*Z*(D+K)+1)*(W₀*M) + (K*Z*K*K+U*V*(H*(1+|log C|)+2))*J + η*Q) := by
  have h := p.assignmentCost q W R sp mp cp late high hp jp qp ep xp up vp wp small logp tiny
    members price weights rates
  rw [mean] at h
  let E := K*Z*(D+K)*(W₀*M)+K*Z*K*K*J
  have bound (i) : (q i).avg (fun j => W i j*R i j) ≤ (q i).avg (fun j => W i j*F i j)+E := by
    rw [← (q i).const E,← add]
    exact (q i).mono fun j => priceAllowance (positive i j) (cap i j) kp zp dp mp.le kp tp jp
      scaled eps (paid i j)
  have v := p.mono bound
  rw [add,const] at v
  unfold E at v
  linarith only [h,v]

end SpatialBarrier.FinLaw

end


/-! ### SampledCovariance (Part19) -/


section

open Real SpatialBarrier.Frame
namespace SpatialBarrier.FinLaw

variable {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι] {n : ℕ}

theorem sampledCovariance (p : FinLaw A) (q : A → FinLaw B)
    (W : A → B → ℝ) (P : A → B → ScaleData n ι) (a : A → B → ScaleData.HighArrow n ι)
    (I : Finset (Fin n)) (t : A → B → ℝ)
    {s M C H J Q X U V W₀ η K Z D ε phys : ℝ}
    {L₁ L₂ L₃ L C₀ B₀ q₀ ρ : ℝ}
    (sp : 0 < s) (su : s ≤ 1) (mp : 0 < M) (cp : 0 < C) (late : 1 ≤ -log s)
    (high : √M ≤ H*s) (hp : 0 ≤ H) (jp : 0 ≤ J) (qp : 0 ≤ Q) (ep : 0 ≤ η)
    (xp : 0 ≤ X) (up : 0 ≤ U) (vp : 0 ≤ V)
    (wp : 0 ≤ W₀) (small : W₀*(s*(-log s)) ≤ 1) (logp : 0 ≤ log (C*s/M))
    (tiny : (X*(10*Z)*(H*(1+|log C|)+2))^2*(s*(-log s)) ≤ 4*η)
    (members : ∀ i x y, |W i x-W i y| ≤ X*√(Q*W₀/(s*(-log s))))
    (weights : ∀ i j, |(q i).avg (W i)-(q j).avg (W j)| ≤ U*W₀*√(J/s))
    (rates : ∀ i j, |(q i).avg (fun x => (P i x).commonArrow I s (a i x))-
      (q j).avg (fun x => (P j x).commonArrow I s (a j x))| ≤ V*log (C*s/M)*√(s*M*J))
    (mean : p.avg (fun i => (q i).avg (fun x => (P i x).commonArrow I s (a i x))) = phys)
    (kp : 0 ≤ K) (zp : 0 ≤ Z) (dp : 0 ≤ D) (eps : ε ≤ 1)
    (scaled : W₀*s ≤ K) (positive : ∀ i j, 0 ≤ W i j) (cap : ∀ i j, W i j ≤ K*W₀)
    (within : ∀ i x, (P i x).WithinProxy (a i x) C₀ B₀ (t i x) q₀ ρ)
    (tube : M ≤ C*s*s) (floor : ∀ i x k, M ≤ C*s*(a i x).d k)
    (bound : ∀ i x k, (a i x).m k ≤ M)
    (coeff : ∀ i x, (P i x).totalCoeff (a i x) ≤ Z)
    (lp : 0 ≤ L) (osc : ∀ i x, |log (t i x)-log s| ≤ L)
    (u : L₁+4*L ≤ D) (w : L₂+4*L ≤ D) (v : L₃+4*L ≤ D)
    (pay : ∀ i x, (a i x).R ≤ K*(s*J+ε*M)) :
    p.avg (fun i => (q i).avg (W i))*phys ≤
      p.avg (fun i => (q i).avg (fun x => W i x*(P i x).pricedArrow I (t i x) L₁ L₂ L₃ (a i x))) +
        ((K*Z*(D+K)+1)*(W₀*M) + (K*Z*K*K+U*V*(H*(1+|log C|)+2))*J + η*Q) := by
  have c (i x) := (within i x).allowance I sp su mp tube (floor i x) (bound i x)
    (coeff i x) dp lp (osc i x) u w v
  refine fourteen p q W (fun i x => (P i x).commonArrow I s (a i x))
    (fun i x => (P i x).pricedArrow I (t i x) L₁ L₂ L₃ (a i x))
    sp mp cp late high hp jp qp ep xp up vp wp small logp tiny members ?_ weights rates mean
    kp zp dp sp.le eps scaled positive cap ?_
  · intro i x y
    refine (abs_sub _ _).trans ?_
    linarith only [(c i x).1,(c i y).1]
  intro i x
  exact (c i x).2.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (pay i x)) zp))

end SpatialBarrier.FinLaw

end


/-! ### ArrowControl (Part19) -/


section

open Real SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype ι] {n : ℕ} {M : S → ℝ} {A : Finset S}

theorem arrowControl (N : Network S E) (e : E) (mp : ∀ i, i ∉ A → 0 < M i)
    {W : ℝ} (wp : 0 ≤ W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : ScaleData n ι) (u : Fin n → S → ℝ)
      (i : Fin n → S) (p : Fin n → ℝ) (o : ι → S) (z : Fin n → ℝ) (R : ℝ),
      (∀ k j, 0 < u k j) → (∀ k j, j ∉ A → u k j ≤ M j) →
      (∀ k, 0 < p k) → (∀ k, 1 ≤ W*p k) → (∑ j, P.w j) ≤ W →
      P.totalCoeff (N.sampledArrow P A u i p o e z R) ≤ K := by
  let D := ∑ i, ((N.dst e i : ℝ)+N.src e i)
  let C := N.flux (residentPart A M) e * D
  have np (i : S) (_ : i ∈ Finset.univ) :
      0 ≤ (N.dst e i : ℝ)+N.src e i := by positivity
  have cp : 0 ≤ C := mul_nonneg (N.fluxPos (residentPos A mp) _).le (Finset.sum_nonneg np)
  refine ⟨n*(C*W)+W*C,by positivity,?_⟩
  intro P u i p o z R up ub pp pw w
  have b (k) (j) : N.flux (residentPart A (u k)) e*N.dst e j +
      N.flux (residentPart A (u k)) e*N.src e j ≤ C := by
    rw [← mul_add]
    exact mul_le_mul (N.residentMono e (fun l _ => up k l) (ub k))
      (Finset.single_le_sum np (Finset.mem_univ j)) (np j (Finset.mem_univ j))
      (N.fluxPos (residentPos A mp) _).le
  simp only [ScaleData.totalCoeff,sampledArrow]
  apply add_le_add
  · refine le_trans (b := ∑ _ : Fin n, C*W) (Finset.sum_le_sum fun k _ => ?_) (by simp)
    rw [← add_div,div_le_iff₀ (pp k),mul_assoc]
    exact (b k (i k)).trans (le_mul_of_one_le_right cp (pw k))
  refine le_trans (b := ∑ j, P.w j*C)
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (b _ _) (P.wp j)) ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right w cp

end SpatialBarrier.Network

end


/-! ### PricedAverage (Part19) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M : S → ℝ} {Y : A → F → ℕ} {d : ℕ} [NeZero d] [Fintype ι]

theorem pricedAverage
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    {U : Set (S → ℝ)} (compact : IsCompact U) (res : ∀ u ∈ U, ∀ j, j ∉ A → 0 < u j)
    (ub : ∀ u ∈ U, ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (e : E) (f : Fin d ≃ ↥F) (I : Finset (Fin d))
    (high : 2 ≤ ∑ i ∈ A, N.src e i)
    (mp : ∀ i, i ∉ A → 0 < M i) {Y₀ : ℝ} (yp : 0 ≤ Y₀) :
    ∃ V Z₀ : ℝ, 0 ≤ V ∧ 0 ≤ Z₀ ∧
    ∀ (u : Fin d → S → ℝ) (Z : F → ℝ) (h s R J C b : ℝ)
    (o : ι → S) (a : (Σ k, ↥(N.capableRow A F (f k))) ≃ ι)
    (_idx : ∀ k j, o (a ⟨k,j⟩) = j.val)
    (p : Perm (Fin d) → ∀ k, FinLaw ↥(f k).val) (_pos : ∀ σ k b, 0 < (p σ k).w b)
    (P : Perm (Fin d) → (∀ k, ↥(f k).val) → ScaleData d ι)
    (_slot : ∀ σ x k j, (P σ x).slot (a ⟨k,j⟩) = k)
    (_weight : ∀ σ x k j, (P σ x).w (a ⟨k,j⟩) = N.faceYield A F (u (σ k)) M n j.val (f k))
    (W t : Perm (Fin d) → (∀ k, ↥(f k).val) → ℝ)
    (Q X U₀ W₀ η K D ε L₁ L₂ L₃ L C₀ B₀ q₀ ρ : ℝ),
    (∀ i, u i ∈ U) → (∀ i j, 0 < u i j) → (∀ i j, j ∈ A → u i j ≤ s) →
    (∀ i j l, |√(u i l)-√(u j l)| ≤ √J) →
    0 < s → s ≤ 1 → 0 < b → b ≤ s → b ≤ C*s*s →
    (∀ i, monomial (missingPart A (u i)) (N.src e) ≤ b) →
    (∀ i, 0 < Z i+h) → (∀ i, Z i+h ≤ 1) → (∀ i, b ≤ C*s*(Z i+h)) →
    (∀ σ k j, 1 ≤ Y₀*(p σ k).w j) → (∀ σ x, (∑ j, (P σ x).w j) ≤ Y₀) →
    0 < C → 1 ≤ -log s → √b ≤ s → 0 ≤ J → 0 ≤ Q → 0 ≤ η → 0 ≤ X → 0 ≤ U₀ →
    0 ≤ W₀ → W₀*(s*(-log s)) ≤ 1 → 0 ≤ log (C*s/b) →
    (X*(10*Z₀)*(1*(1+|log C|)+2))^2*(s*(-log s)) ≤ 4*η →
    (∀ σ x y, |W σ x-W σ y| ≤ X*√(Q*W₀/(s*(-log s)))) →
    (∀ σ τ, |(independent (p σ)).avg (W σ)-(independent (p τ)).avg (W τ)| ≤ U₀*W₀*√(J/s)) →
    0 ≤ K → 0 ≤ D → ε ≤ 1 → W₀*s ≤ K → (∀ i j, 0 ≤ W i j) → (∀ i j, W i j ≤ K*W₀) →
    (∀ σ x, (P σ x).WithinProxy (N.sampledArrow (P σ x) A (u ∘ σ)
      (fun k => (x k).val.val) (fun k => (p σ k).w (x k)) o e (fun k => Z (f k)+h) R)
      C₀ B₀ (t σ x) q₀ ρ) →
    0 ≤ L → (∀ σ x, |log (t σ x)-log s| ≤ L) →
    L₁+4*L ≤ D → L₂+4*L ≤ D → L₃+4*L ≤ D → R ≤ K*(s*J+ε*b) →
    (uniform (Perm (Fin d))).avg (fun σ => (independent (p σ)).avg (W σ)) *
      (uniform (Fin d)).avg (fun l => N.priceChange A (u l) (N.billPrice A F (u l) M n f I Z h s) e) ≤
      (uniform (Perm (Fin d))).avg (fun σ => (independent (p σ)).avg (fun x =>
        W σ x*(P σ x).pricedArrow I (t σ x) L₁ L₂ L₃
          (N.sampledArrow (P σ x) A (u ∘ σ) (fun k => (x k).val.val)
            (fun k => (p σ k).w (x k)) o e (fun k => Z (f k)+h) R))) +
        ((K*Z₀*(D+K)+1)*(W₀*b) + (K*Z₀*K*K+U₀*V*(1*(1+|log C|)+2))*J + η*Q) := by
  obtain ⟨V,vp,rates⟩ := proxyVariation (ι := ι) c compact res ub n e f I high
  obtain ⟨Z₀,zp,control⟩ := N.arrowControl (ι := ι) (n := d) e mp yp
  refine ⟨V,Z₀,vp,zp,?_⟩
  intro u Z h s R J C b o a idx p pos P slot weight W t Q X U₀ W₀ η K D ε L₁ L₂ L₃ L C₀ B₀ q₀ ρ
    loc up tube osc sp su bp bs bys hu zp' zu floor pw wt cp late small jp qp ep xp un wp low logp
    tiny members weights kp dp eps scaled positive cap within lp shift l₁ l₂ l₃ pay
  let ar := fun (σ : Perm (Fin d)) (x : ∀ k, ↥(f k).val) => N.sampledArrow (P σ x) A (u ∘ σ)
    (fun k => (x k).val.val) (fun k => (p σ k).w (x k)) o e (fun k => Z (f k)+h) R
  exact sampledCovariance (uniform _) (fun σ => independent (p σ)) W P ar I t
    sp su bp cp late (H := 1) (by simpa using! small) zero_le_one jp qp ep xp un vp wp low logp
    tiny members weights (rates u Z h s R J C b o a idx p pos P slot weight loc up tube osc
      sp su bp bs bys hu zp' zu floor)
    (billMean c u (fun j => res _ (loc j)) (fun j => ub _ (loc j)) n e f I Z h s R o a idx p pos
      P slot weight)
    kp zp dp eps scaled positive cap within bys (fun _ _ k => floor (f k))
    (fun σ _ k => hu (σ k)) (fun σ x => control (P σ x) (u ∘ σ)
      (fun k => (x k).val.val) (fun k => (p σ k).w (x k)) o _ R (fun k => up (σ k))
      (fun k => ub _ (loc (σ k))) (fun k => pos σ k _) (fun k => pw σ k _) (wt σ x))
    lp shift l₁ l₂ l₃ (fun _ _ => pay)

end SpatialBarrier.Network

end


/-! ### AverageFamily (Part19) -/


section

open SpatialBarrier.FinLaw
namespace SpatialBarrier.Network

variable {S E X D Y : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype X] [Nonempty X]
    [Fintype D] [Fintype Y] {N : Network S E} {A : Finset S} {r : S → ℕ}

private theorem swap (N : Network S E) (A : Finset S) (r : S → ℕ) {T : Type*} [Fintype T] (l : FinLaw T) (f : E → T → ℝ) :
      (∑ e ∈ N.linkHigh A r, l.avg (f e)) = l.avg (fun x => ∑ e ∈ N.linkHigh A r, f e x) := by
    simp only [avg,Finset.mul_sum]
    exact Finset.sum_comm

theorem averageFamily (p : FinLaw D) (q : D → FinLaw Y) (u V : X → S → ℝ)
    (W : D → Y → ℝ) (cost : E → D → Y → ℝ) (C R : E → ℝ)
    (b J η Q B W₀ inlet rest : ℝ)
    (pos : ∀ i j, 0 ≤ W i j) (bp : 0 ≤ b)
    (mean : (∑ e ∈ N.linkHigh A r, C e)*W₀ ≤ B*p.avg (fun i => (q i).avg (W i)))
    (price : B*b + inlet ≤ (uniform X).avg (fun x => N.linkPair A r (u x) (V x)) + rest)
    (arrow : ∀ e ∈ N.linkHigh A r, p.avg (fun i => (q i).avg (W i)) *
      (uniform X).avg (fun x => N.priceChange A (u x) (V x) e) ≤
      p.avg (fun i => (q i).avg (fun j => W i j*cost e i j)) +
      (C e*(W₀*b)+R e*J+η*Q)) :
    p.avg (fun i => (q i).avg (W i))*inlet ≤
      p.avg (fun i => (q i).avg (fun j => W i j*(∑ e ∈ N.linkHigh A r, cost e i j))) +
      p.avg (fun i => (q i).avg (W i))*rest +
      (∑ e ∈ N.linkHigh A r, R e)*J + ((N.linkHigh A r).card : ℝ)*(η*Q) := by
  let w := p.avg (fun i => (q i).avg (W i))
  have wp : 0 ≤ w := Finset.sum_nonneg fun i _ => mul_nonneg (p.pos i)
    (Finset.sum_nonneg fun j _ => mul_nonneg ((q i).pos j) (pos i j))
  have h := Finset.sum_le_sum arrow
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    Finset.sum_const,nsmul_eq_mul] at h
  rw [swap N A r (uniform X) (fun e x => N.priceChange A (u x) (V x) e),
    swap N A r p (fun e i => (q i).avg (fun j => W i j * cost e i j))] at h
  have eq (i) := swap N A r (q i) (fun e j => W i j * cost e i j)
  simp only [← Finset.mul_sum] at eq
  simp_rw [eq] at h
  change w * (uniform X).avg (fun x => N.linkPair A r (u x) (V x)) ≤ _ at h
  unfold w at wp h
  linarith only [h,mul_le_mul_of_nonneg_right mean bp,mul_le_mul_of_nonneg_left price wp]

end SpatialBarrier.Network

end


/-! ### LinkAverage (Part19) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M : S → ℝ} {Y : A → F → ℕ} {d : ℕ} [NeZero d] [Fintype ι]

set_option maxHeartbeats 800000 in
theorem linkAverage
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    {U : Set (S → ℝ)} (compact : IsCompact U) (res : ∀ u ∈ U, ∀ j, j ∉ A → 0 < u j)
    (ub : ∀ u ∈ U, ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (r : S → ℕ) (f : Fin d ≃ ↥F) (I : Finset (Fin d))
    (mp : ∀ i, i ∉ A → 0 < M i) {Y₀ : ℝ} (yp : 0 ≤ Y₀) :
    ∃ V Z₀ : E → ℝ, (∀ e ∈ N.linkHigh A r, 0 ≤ V e ∧ 0 ≤ Z₀ e) ∧
    ∀ (u : Fin d → S → ℝ) (Z : F → ℝ) (h s R J C b : ℝ)
    (o : ι → S) (a : (Σ k, ↥(N.capableRow A F (f k))) ≃ ι)
    (_idx : ∀ k j, o (a ⟨k,j⟩) = j.val)
    (p : Perm (Fin d) → ∀ k, FinLaw ↥(f k).val) (_pos : ∀ σ k b, 0 < (p σ k).w b)
    (P : Perm (Fin d) → (∀ k, ↥(f k).val) → ScaleData d ι)
    (_slot : ∀ σ x k j, (P σ x).slot (a ⟨k,j⟩) = k)
    (_weight : ∀ σ x k j, (P σ x).w (a ⟨k,j⟩) = N.faceYield A F (u (σ k)) M n j.val (f k))
    (W t : Perm (Fin d) → (∀ k, ↥(f k).val) → ℝ)
    (Q X U₀ W₀ η K D ε L₁ L₂ L₃ L C₀ B₀ q₀ ρ B gain rest : ℝ),
    (∀ i, u i ∈ U) → (∀ i j, 0 < u i j) → (∀ i j, j ∈ A → u i j ≤ s) →
    (∀ i j l, |√(u i l)-√(u j l)| ≤ √J) →
    0 < s → s ≤ 1 → 0 < b → b ≤ s → b ≤ C*s*s →
    (∀ e ∈ N.linkHigh A r, ∀ i, monomial (missingPart A (u i)) (N.src e) ≤ b) →
    (∀ i, 0 < Z i+h) → (∀ i, Z i+h ≤ 1) → (∀ i, b ≤ C*s*(Z i+h)) →
    (∀ σ k j, 1 ≤ Y₀*(p σ k).w j) → (∀ σ x, (∑ j, (P σ x).w j) ≤ Y₀) →
    0 < C → 1 ≤ -log s → √b ≤ s → 0 ≤ J → 0 ≤ Q → 0 ≤ η → 0 ≤ X → 0 ≤ U₀ →
    0 ≤ W₀ → W₀*(s*(-log s)) ≤ 1 → 0 ≤ log (C*s/b) →
    (∀ e ∈ N.linkHigh A r, (X*(10*Z₀ e)*(1*(1+|log C|)+2))^2*(s*(-log s)) ≤ 4*η) →
    (∀ σ x y, |W σ x-W σ y| ≤ X*√(Q*W₀/(s*(-log s)))) →
    (∀ σ τ, |(independent (p σ)).avg (W σ)-(independent (p τ)).avg (W τ)| ≤ U₀*W₀*√(J/s)) →
    0 ≤ K → 0 ≤ D → ε ≤ 1 → W₀*s ≤ K → (∀ i j, 0 ≤ W i j) → (∀ i j, W i j ≤ K*W₀) →
    (∀ e ∈ N.linkHigh A r, ∀ σ x, (P σ x).WithinProxy (N.sampledArrow (P σ x) A (u ∘ σ)
      (fun k => (x k).val.val) (fun k => (p σ k).w (x k)) o e (fun k => Z (f k)+h) R)
      C₀ B₀ (t σ x) q₀ ρ) →
    0 ≤ L → (∀ σ x, |log (t σ x)-log s| ≤ L) →
    L₁+4*L ≤ D → L₂+4*L ≤ D → L₃+4*L ≤ D → R ≤ K*(s*J+ε*b) →
    (∑ e ∈ N.linkHigh A r, (K*Z₀ e*(D+K)+1))*W₀ ≤
      B*(uniform (Perm (Fin d))).avg (fun σ => (independent (p σ)).avg (W σ)) →
    B*b + gain ≤ (uniform (Fin d)).avg (fun l =>
      N.linkPair A r (u l) (N.billPrice A F (u l) M n f I Z h s)) + rest →
    (uniform (Perm (Fin d))).avg (fun σ => (independent (p σ)).avg (W σ)) * gain ≤
      (uniform (Perm (Fin d))).avg (fun σ => (independent (p σ)).avg (fun x =>
        W σ x*(∑ e ∈ N.linkHigh A r, (P σ x).pricedArrow I (t σ x) L₁ L₂ L₃
          (N.sampledArrow (P σ x) A (u ∘ σ) (fun k => (x k).val.val)
            (fun k => (p σ k).w (x k)) o e (fun k => Z (f k)+h) R)))) +
      (uniform (Perm (Fin d))).avg (fun σ => (independent (p σ)).avg (W σ))*rest +
      (∑ e ∈ N.linkHigh A r, (K*Z₀ e*K*K+U₀*V e*(1*(1+|log C|)+2)))*J +
      ((N.linkHigh A r).card : ℝ)*(η*Q) := by
  classical
  have high (e : E) (h : e ∈ N.linkHigh A r) : 2 ≤ ∑ i ∈ A, N.src e i :=
    (Finset.mem_filter.mp h).2.2
  choose! V Z₀ vp zp hcost using fun e m =>
    pricedAverage (ι := ι) c compact res ub n e f I (high e m) mp yp
  refine ⟨V,Z₀,fun e m => ⟨vp e m,zp e m⟩,?_⟩
  intro u Z h s R J C b o a idx p pos P slot weight W t Q X U₀ W₀ η K D ε L₁ L₂ L₃ L C₀ B₀ q₀ ρ B gain rest
    loc up tube osc sp su bp bs bys hu zp' zu floor pw wt cp late small jp qp ep xp un wp low logp
    tiny members weights kp dp eps scaled positive cap within lp shift l₁ l₂ l₃ pay mean price
  let cost := fun e (σ : Perm (Fin d)) (x : ∀ k, ↥(f k).val) =>
    (P σ x).pricedArrow I (t σ x) L₁ L₂ L₃ (N.sampledArrow (P σ x) A (u ∘ σ)
      (fun k => (x k).val.val) (fun k => (p σ k).w (x k)) o e (fun k => Z (f k)+h) R)
  refine averageFamily (N := N) (A := A) (r := r) (uniform _) (fun σ => independent (p σ))
    u (fun l => N.billPrice A F (u l) M n f I Z h s) W cost
    (fun e => K*Z₀ e*(D+K)+1) (fun e => K*Z₀ e*K*K+U₀*V e*(1*(1+|log C|)+2))
    b J η Q B W₀ gain rest positive bp.le mean price ?_
  intro e m
  exact hcost e m u Z h s R J C b o a idx p pos P slot weight W t Q X U₀ W₀ η K D ε L₁ L₂ L₃ L
    C₀ B₀ q₀ ρ loc up tube osc sp su bp bs bys (hu e m) zp' zu floor pw wt cp late small jp qp ep
    xp un wp low logp (tiny e m) members weights kp dp eps scaled positive cap (within e m)
    lp shift l₁ l₂ l₃ pay

end SpatialBarrier.Network

end


/-! ### ChartBridgeLinkLaw (Part19) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M : S → ℝ} {Y : A → F → ℕ} {d : ℕ} [NeZero d] [Fintype ι]

def LinkLaw (N : Network S E) (ι : Type*) [Fintype ι] (A : Finset S) (F : Finset (Finset A))
    (U : Set (S → ℝ)) (M : S → ℝ) (n : ℕ) (r : S → ℕ)
    (f : Fin d ≃ ↥F) (I : Finset (Fin d)) (Y₀ : ℝ) (V Z₀ : E → ℝ) : Prop :=
    ∀ (u : Fin d → S → ℝ) (Z : F → ℝ) (h s R J C b : ℝ)
    (o : ι → S) (a : (Σ k, ↥(N.capableRow A F (f k))) ≃ ι)
    (_idx : ∀ k j, o (a ⟨k,j⟩) = j.val)
    (p : Perm (Fin d) → ∀ k, FinLaw ↥(f k).val) (_pos : ∀ σ k b, 0 < (p σ k).w b)
    (P : Perm (Fin d) → (∀ k, ↥(f k).val) → ScaleData d ι)
    (_slot : ∀ σ x k j, (P σ x).slot (a ⟨k,j⟩) = k)
    (_weight : ∀ σ x k j, (P σ x).w (a ⟨k,j⟩) = N.faceYield A F (u (σ k)) M n j.val (f k))
    (W t : Perm (Fin d) → (∀ k, ↥(f k).val) → ℝ)
    (Q X U₀ W₀ η K D ε L₁ L₂ L₃ L C₀ B₀ q₀ ρ B gain rest : ℝ),
    (∀ i, u i ∈ U) → (∀ i j, 0 < u i j) → (∀ i j, j ∈ A → u i j ≤ s) →
    (∀ i j l, |√(u i l)-√(u j l)| ≤ √J) →
    0 < s → s ≤ 1 → 0 < b → b ≤ s → b ≤ C*s*s →
    (∀ e ∈ N.linkHigh A r, ∀ i, monomial (missingPart A (u i)) (N.src e) ≤ b) →
    (∀ i, 0 < Z i+h) → (∀ i, Z i+h ≤ 1) → (∀ i, b ≤ C*s*(Z i+h)) →
    (∀ σ k j, 1 ≤ Y₀*(p σ k).w j) → (∀ σ x, (∑ j, (P σ x).w j) ≤ Y₀) →
    0 < C → 1 ≤ -log s → √b ≤ s → 0 ≤ J → 0 ≤ Q → 0 ≤ η → 0 ≤ X → 0 ≤ U₀ →
    0 ≤ W₀ → W₀*(s*(-log s)) ≤ 1 → 0 ≤ log (C*s/b) →
    (∀ e ∈ N.linkHigh A r, (X*(10*Z₀ e)*(1*(1+|log C|)+2))^2*(s*(-log s)) ≤ 4*η) →
    (∀ σ x y, |W σ x-W σ y| ≤ X*√(Q*W₀/(s*(-log s)))) →
    (∀ σ τ, |(independent (p σ)).avg (W σ)-(independent (p τ)).avg (W τ)| ≤ U₀*W₀*√(J/s)) →
    0 ≤ K → 0 ≤ D → ε ≤ 1 → W₀*s ≤ K → (∀ i j, 0 ≤ W i j) → (∀ i j, W i j ≤ K*W₀) →
    (∀ e ∈ N.linkHigh A r, ∀ σ x, (P σ x).WithinProxy (N.sampledArrow (P σ x) A (u ∘ σ)
      (fun k => (x k).val.val) (fun k => (p σ k).w (x k)) o e (fun k => Z (f k)+h) R)
      C₀ B₀ (t σ x) q₀ ρ) →
    0 ≤ L → (∀ σ x, |log (t σ x)-log s| ≤ L) →
    L₁+4*L ≤ D → L₂+4*L ≤ D → L₃+4*L ≤ D → R ≤ K*(s*J+ε*b) →
    (∑ e ∈ N.linkHigh A r, (K*Z₀ e*(D+K)+1))*W₀ ≤
      B*(uniform (Perm (Fin d))).avg (fun σ => (independent (p σ)).avg (W σ)) →
    B*b + gain ≤ (uniform (Fin d)).avg (fun l =>
      N.linkPair A r (u l) (N.billPrice A F (u l) M n f I Z h s)) + rest →
    (uniform (Perm (Fin d))).avg (fun σ => (independent (p σ)).avg (W σ)) * gain ≤
      (uniform (Perm (Fin d))).avg (fun σ => (independent (p σ)).avg (fun x =>
        W σ x*(∑ e ∈ N.linkHigh A r, (P σ x).pricedArrow I (t σ x) L₁ L₂ L₃
          (N.sampledArrow (P σ x) A (u ∘ σ) (fun k => (x k).val.val)
            (fun k => (p σ k).w (x k)) o e (fun k => Z (f k)+h) R)))) +
      (uniform (Perm (Fin d))).avg (fun σ => (independent (p σ)).avg (W σ))*rest +
      (∑ e ∈ N.linkHigh A r, (K*Z₀ e*K*K+U₀*V e*(1*(1+|log C|)+2)))*J +
      ((N.linkHigh A r).card : ℝ)*(η*Q)

theorem linkLaw
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun j (k : F) => j ∈ k.val) a (Y a))
    {U : Set (S → ℝ)} (compact : IsCompact U) (res : ∀ u ∈ U, ∀ j, j ∉ A → 0 < u j)
    (ub : ∀ u ∈ U, ∀ j, j ∉ A → u j ≤ M j)
    (n : ℕ) (r : S → ℕ) (f : Fin d ≃ ↥F) (I : Finset (Fin d))
    (mp : ∀ i, i ∉ A → 0 < M i) {Y₀ : ℝ} (yp : 0 ≤ Y₀) :
    ∃ V Z₀ : E → ℝ, (∀ e ∈ N.linkHigh A r, 0 ≤ V e ∧ 0 ≤ Z₀ e) ∧
    N.LinkLaw ι A F U M n r f I Y₀ V Z₀ :=
  linkAverage c compact res ub n r f I mp yp

end SpatialBarrier.Network

end


/-! ### ChartBridgeProxyWork (Part19) -/


section

open Real Set Filter Topology Equiv SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (W : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} (reg : W.Regular U)
    (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)


noncomputable def chosen (a : Fin n → β) (σ : Perm (Fin n)) (l : ∀ i, ↥(e i).val) :=
  (W.raw l (u ∘ σ)).atPoint W.T
    (reg.positive l (fun j => hu (σ j)) (fun j => up (σ j))) a

noncomputable def proxyWork (a : Fin n → β) (r : S → ℕ) (z : F → ℝ)
    (h R L₁ L₂ L₃ : ℝ) (σ : Perm (Fin n)) (l : ∀ i, ↥(e i).val) :=
  let P := W.chosen reg u hu up a σ l
  let t := (W.raw l (u ∘ σ)).total
  W.sampleW u G I δ σ l * ∑ f ∈ N.linkHigh A r,
    P.pricedArrow I t L₁ L₂ L₃ (N.sampledArrow P A (u ∘ σ)
      (fun k => (l k).val.val) (fun k => W.prob k (u (σ k)) (l k))
      (fun j => j.2.val) f (fun k => z (e k)+h) R)

noncomputable def proxyMean (a : Fin n → β) (r : S → ℕ) (z : F → ℝ)
    (h R L₁ L₂ L₃ : ℝ) :=
  (uniform (Perm (Fin n))).avg (fun σ => (W.permLaw reg u hu σ).avg
    (W.proxyWork reg u hu up G I δ a r z h R L₁ L₂ L₃ σ))

theorem averageProxy (a : Fin n → β) (r : S → ℕ) (z : F → ℝ)
    (h R L₁ L₂ L₃ c K : ℝ)
    (localBound : ∀ (σ : Perm (Fin n)) l,
      let x := u ∘ σ
      let y := reg.positive l (fun i => hu (σ i)) (fun i => up (σ i))
      W.proxyWork reg u hu up G I δ a r z h R L₁ L₂ L₃ σ l ≤
      (∑ k, W.slotDrift x G I δ k l y (N.upperDrift A r (x k))) +
      c*(∑ k, W.slotReserve x G I δ k l y) + K) :
    W.proxyMean reg u hu up G I δ a r z h R L₁ L₂ L₃ ≤
      W.orbitDrift reg u hu up G I δ (N.upperDrift A r) +
      c*W.orbitReserve reg u hu up G I δ + K := by
  have y (σ : Perm (Fin n)) := (W.permLaw reg u hu σ).mono (localBound σ)
  simp only [FinLaw.add,FinLaw.const,FinLaw.mul] at y
  have b := (uniform (Perm (Fin n))).mono y
  rw [FinLaw.add,FinLaw.add,FinLaw.mul,FinLaw.const] at b
  exact b

theorem exchangePos {κ X : ℝ} {m : ℕ}
    (lines : ∀ (σ : Perm (Fin n)) k l, W.PaidLine (u ∘ σ) 0 δ G I X κ m k l) :
    0 ≤ W.orbitExchange reg u hu G I δ := by
  unfold orbitExchange exchangeCost commonCost FinLaw.avg
  exact Finset.sum_nonneg fun σ _ => mul_nonneg ((FinLaw.uniform _).pos σ)
    (Finset.sum_nonneg fun l _ => mul_nonneg ((W.permLaw reg u hu σ).pos l)
      (Finset.sum_nonneg fun k _ => (lines σ k l).2.2.1))

end SpatialBarrier.Network.Selection

end


/-! ### ChartBridgeProxyScale (Part19) -/


section

open Real
namespace SpatialBarrier.Network
variable {t T V b δ ε J z : ℝ}

theorem scaleRatio (tp : 0 < t) (sp : 0 < T) (vp : 1 ≤ V)
    (lo : T ≤ V*t) (hi : t ≤ V*T) : |log t-log T| ≤ log V := by
  have a := log_le_log sp lo
  have c := log_le_log tp hi
  have p := one_pos.trans_le vp
  rw [log_mul p.ne' tp.ne'] at a
  rw [log_mul p.ne' sp.ne'] at c
  exact abs_le.mpr ⟨by linarith only [a],by linarith only [c]⟩

theorem floorShift (tp : 0 < T) (tu : T ≤ 1) (ep : 0 < ε) (eu : ε ≤ 1)
    (bp : 0 < b) (bu : b ≤ T^2) :
    b ≤ T ∧ b ≤ ε⁻¹*T*T ∧ √b ≤ T ∧ 0 ≤ log (ε⁻¹*T/b) ∧
      ∀ z J : ℝ, 0 ≤ z → 0 ≤ J →
        0 < z+(J+ε*b/T) ∧ z+(J+ε*b/T) ≤ z+(J+ε*T) ∧
        b ≤ ε⁻¹*T*(z+(J+ε*b/T)) := by
  have p : 1 ≤ ε⁻¹ := (one_le_inv₀ ep).mpr eu
  have l : b ≤ T := bu.trans (pow_le_of_le_one tp.le tu (by norm_num))
  refine ⟨l,?_,sqrt_le_iff.mpr ⟨tp.le,bu⟩,
    log_nonneg ((one_le_div bp).mpr (l.trans (le_mul_of_one_le_left tp.le p))),?_⟩
  · rw [mul_assoc,← sq]
    exact bu.trans (le_mul_of_one_le_left (sq_nonneg _) p)
  intro z j zp jp
  have v : ε*b/T ≤ ε*T := by
    rw [div_le_iff₀ tp,mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left bu ep.le
  refine ⟨by positivity,add_le_add le_rfl (add_le_add le_rfl v),?_⟩
  have y : ε*b/T ≤ z+(j+ε*b/T) :=
    (le_add_of_nonneg_left jp).trans (le_add_of_nonneg_left zp)
  apply le_trans _ (mul_le_mul_of_nonneg_left y (show 0 ≤ ε⁻¹*T by positivity))
  exact le_of_eq (by field_simp)

theorem weightScaled (dp : 0 < δ) (tp : 0 < T) (late : 1 ≤ -log T) :
    0 ≤ outerWeight δ (T*(-log T)) ∧
    outerWeight δ (T*(-log T))*(T*(-log T)) ≤ 1 ∧
    outerWeight δ (T*(-log T))*T ≤ 1 := by
  have p := mul_pos tp (one_pos.trans_le late)
  have w := outerBounds dp p
  have h := (le_div_iff₀ p).mp w.2.1
  exact ⟨w.1.le,h,(mul_le_mul_of_nonneg_left (le_mul_of_one_le_right tp.le late) w.1.le).trans h⟩

end SpatialBarrier.Network

end


/-! ### ChartBridgeInvoice (Part19) -/


section

open Real Set Filter Topology Equiv SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (W : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} (reg : W.Regular U)
    (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)


variable [NeZero n]

noncomputable def baseCost (N : Network S E) (A : Finset S) (r : S → ℕ)
    (Z₀ : E → ℝ) (V K D : ℝ) :=
  (∑ j ∈ N.linkHigh A r, (K*Z₀ j*(D+K)+1))*(22*V)

noncomputable def fluctCost (N : Network S E) (A : Finset S) (r : S → ℕ)
    (V₀ Z₀ : E → ℝ) (K U₀ ε : ℝ) :=
  ∑ j ∈ N.linkHigh A r, (K*Z₀ j*K*K + U₀*V₀ j*(1*(1+|log ε⁻¹|)+2))

variable {W reg u hu up G I δ} {T J V C Y₀ X K D η ε b B₀ C₀ q₀ ρ : ℝ}
    {r : S → ℕ} {V₀ Z₀ : E → ℝ}

set_option maxHeartbeats 1400000 in
theorem invoice
    (law : N.LinkLaw (PatchColumns N A F e) A F U W.cap W.level r e I Y₀ V₀ Z₀)
    (nonneg : ∀ j ∈ N.linkHigh A r, 0 ≤ V₀ j ∧ 0 ≤ Z₀ j)
    (band : W.PriceBand reg u hu G I δ T J V C)
    (slot : ∀ a (j : PatchColumns N A F e), (W.T a).slot j = j.1)
    (don : ∀ a (j : PatchColumns N A F e), W.donor a j = j.2.val)
    (z : F → ℝ) (a₀ : Fin n → β)
    (L₁ L₂ L₃ gain rest : ℝ)
    (tp : 0 < T) (tu : T ≤ 1) (late : 1 ≤ -log T) (dp : 0 < δ)
    (jp : 0 ≤ J) (ex : 0 ≤ W.orbitExchange reg u hu G I δ)
    (ep : 0 < ε) (eu : ε ≤ 1) (bp : 0 < b) (bu : b ≤ T^2)
    (vp : 1 ≤ V) (cp : 0 ≤ C) (xp : 0 ≤ X) (yp : 0 ≤ η)
    (tube : ∀ i j, j ∈ A → u i j ≤ T) (osc : ∀ i j k, |√(u i k)-√(u j k)| ≤ √J)
    (mass : ∀ j ∈ N.linkHigh A r, ∀ i, monomial (missingPart A (u i)) (N.src j) ≤ b)
    (zp : ∀ i, 0 ≤ z i) (sz : ∀ i, z i+(J+ε*T) ≤ 1)
    (floor : ∀ (σ : Perm (Fin n)) k j, 1 ≤ Y₀*W.prob k (u (σ k)) j)
    (weights : ∀ σ l, ∑ i, (W.chosen reg u hu up a₀ σ l).w i ≤ Y₀)
    (ub : ∀ (σ : Perm (Fin n)) l, T ≤ V*(W.raw l (u ∘ σ)).total ∧ (W.raw l (u ∘ σ)).total ≤ V*T ∧
      0 < (W.raw l (u ∘ σ)).total)
    (tiny : ∀ j ∈ N.linkHigh A r, (X*(10*Z₀ j)*(1*(1+|log ε⁻¹|)+2))^2*(T*(-log T)) ≤ 4*η)
    (member : ∀ σ l l', |W.sampleW u G I δ σ l-W.sampleW u G I δ σ l'| ≤
      X*√(W.orbitExchange reg u hu G I δ*outerWeight δ (T*(-log T))/(T*(-log T))))
    (kb : 22*V ≤ K) (kc : 2*C₀ ≤ K) (d : 0 ≤ D)
    (within : ∀ j ∈ N.linkHigh A r, ∀ σ l,
      let P := W.chosen reg u hu up a₀ σ l
      P.WithinProxy (N.sampledArrow P A (u ∘ σ)
        (fun k => (l k).val.val) (fun k => W.prob k (u (σ k)) (l k))
        (fun i => i.2.val) j (fun k => z (e k)+(J+ε*b/T)) (2*C₀*(T*J+ε*b)))
        C₀ B₀ (W.raw l (u ∘ σ)).total q₀ ρ)
    (l₁ : L₁+4*log V ≤ D) (l₂ : L₂+4*log V ≤ D) (l₃ : L₃+4*log V ≤ D)
    (price : baseCost N A r Z₀ V K D*b + gain ≤ (uniform (Fin n)).avg (fun i =>
      N.linkPair A r (u i) (N.billPrice A F (u i) W.cap W.level e I z (J+ε*b/T) T)) + rest) :
    W.orbitWeight reg u hu G I δ*gain ≤
      W.proxyMean reg u hu up G I δ a₀ r z (J+ε*b/T) (2*C₀*(T*J+ε*b)) L₁ L₂ L₃ +
      W.orbitWeight reg u hu G I δ*rest + fluctCost N A r V₀ Z₀ K C ε*J +
      (N.linkHigh A r).card*(η*W.orbitExchange reg u hu G I δ) := by
  let o := fun i : PatchColumns N A F e => i.2.val
  let p := fun σ : Perm (Fin n) => W.shares (u ∘ σ) reg (fun i => hu (σ i))
  let P := W.chosen reg u hu up a₀
  let t := fun (σ : Perm (Fin n)) l => (W.raw l (u ∘ σ)).total
  have s (σ l k j) : (P σ l).w ⟨k,j⟩ = N.faceYield A F (u (σ k)) W.cap W.level j.val (e k) := by
    simp only [P,chosen,Profile.atPoint,raw,slot,don,Function.comp_apply]
  have kp : 1 ≤ K := by linarith only [vp,kb]
  have k₀ := zero_le_one.trans kp
  obtain ⟨b₁,b₂,b₃,b₄,b₅⟩ := floorShift tp tu ep eu bp bu
  obtain ⟨ω,scale,base⟩ := weightScaled dp tp late
  refine law u z (J+ε*b/T) T (2*C₀*(T*J+ε*b)) J ε⁻¹ b o (Equiv.refl _)
    (fun _ _ => rfl) p (fun σ k j => (reg.share k _ (hu (σ k)) j).1) P
    (fun _ _ _ _ => slot _ _) s (W.sampleW u G I δ) t (W.orbitExchange reg u hu G I δ)
    X C (outerWeight δ (T*(-log T))) η K D ε L₁ L₂ L₃ (log V) C₀ B₀ q₀ ρ
    (baseCost N A r Z₀ V K D) gain rest hu up tube osc tp tu bp b₁ b₂ mass
    (fun i => (b₅ _ _ (zp i) jp).1) (fun i => (b₅ _ _ (zp i) jp).2.1.trans (sz i))
    (fun i => (b₅ _ _ (zp i) jp).2.2) floor weights (inv_pos.mpr ep) late b₃ jp ex yp xp cp
    ω scale b₄ tiny member band.shift k₀ d eu (base.trans kp) (fun σ l => (band.high σ l).1.le)
    (fun σ l => (band.high σ l).2.1.trans (mul_le_mul_of_nonneg_right kb ω))
    within (log_nonneg vp)
    (fun σ l => scaleRatio (ub σ l).2.2 tp vp (ub σ l).1 (ub σ l).2.1)
    l₁ l₂ l₃ (mul_le_mul_of_nonneg_right kc (by positivity)) ?_ price
  unfold baseCost
  rw [mul_assoc (∑ j ∈ N.linkHigh A r, (K*Z₀ j*(D+K)+1))]
  refine mul_le_mul_of_nonneg_left band.floor (Finset.sum_nonneg fun j hj => ?_)
  have := (nonneg j hj).2
  positivity

end SpatialBarrier.Network.Selection

end


/-! ### ChartBridgeBand (Part19) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M L q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)


variable {χ : (S → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {X D H Z R : ℝ}
    {u : Fin n → S → ℝ}

variable {T J A' V Y Z' L' D' : ℝ} {I : Finset (Fin n)}

theorem Selection.Prepared.draw {e : Fin n ≃ ↥F}
    {W : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    {reg : W.Regular U} {hu : ∀ i, u i ∈ U} {up : ∀ i j, 0 < u i j}
    (s : W.Prepared reg u hu up q L I T J R V A' X Y Z' L' D')
    (l : ∀ k, (e k).val) (i : Fin n → β) :
    N.DrawBand e (fun j : PatchColumns N A F e => j.2.val)
      (fun j => W.pick (e j)) (fun j => W.root (e j)) U q L W.cap W.level u
      ((W.raw l u).atPoint W.T (reg.positive l hu up) i)
      (W.raw l u).total T J R V A' :=
  (s.band l i (3/2) (by norm_num [scaleWindow,Set.mem_Icc])).data i

theorem PatchData.memberActive [Nonempty (Fin n)] (g : ValidPrice G X D H Z)
    (hp : 0 ≤ H) (I : Finset (Fin n)) :
    ∃ ε > (0:ℝ), ∀ χ (_reg : (d.selection e p r kp big pp χ).Regular U)
      (u : Fin n → S → ℝ), (∀ i, u i ∈ U) → (∀ i j, 0 < u i j) →
      ∀ l, let W := d.selection e p r kp big pp χ
      let f := W.raw l u
      f.total < ε → Active W.T G I f ∧ ProfileBounds W.T f ∧
        ∀ i, (W.T i).Threshold G I X D H f.total := by
  classical
  obtain ⟨ε,ep,m⟩ := activeThreshold (d.template e kp big pp) g I hp
    (d.kpos e kp big pp) (Classical.arbitrary _)
  refine ⟨ε,ep,?_⟩
  intro χ reg v hv vp l W f z
  have w := shiftedBounds W l reg hv vp (le_refl 0)
  rw [translateZero] at w
  obtain ⟨a,b⟩ := m f w.1 w.2.1 z
  exact ⟨a,w.2.1,b⟩

end SpatialBarrier.Network

end


/-! ### DrawProxy (Part19) -/


section

open Real Set SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L : S → ℝ} {Y : A → F → ℕ}
    {m n : ℕ} {T J a b : ℝ}
    {e : Fin m ≃ ↥F} {o : ι → S} {p : ∀ i, E → ↥(e i).val} {r : ∀ i, ↥(e i).val}
    {U : Set (S → ℝ)} {P Q : ScaleData m ι} {u v : Fin m → S → ℝ}


theorem Balanced.drawProxy (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ i, N.Picks A (e i).val (p i))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i) :
    ∃ ε K B : ℝ, 0 < ε ∧ 0 ≤ K ∧ 0 ≤ B ∧
    ∀ (u : Fin m → S → ℝ) (P : ScaleData m ι) (a T J : ℝ) (Z : F → ℝ),
    N.LinkDraw e o p r U q L M n u P a T J → 0 ≤ T → T ≤ ε → 0 ≤ J →
    (∀ i j l, |√(u i l)-√(u j l)| ≤ √J) →
    (∀ k, ∃ i, Z k = totals A F (u i) k) →
    (∀ j, B*T ≤ P.K j*a) →
    (∀ i, (√(P.x i)-√(totals A F (u i) (e i)))^2 ≤ K*J) ∧
    (∀ i, (√(Z (e i))-√(totals A F (u i) (e i)))^2 ≤ K*J) ∧
    (∀ j, P.b j ≤ P.K j*a*P.x (P.slot j)/2+B*J/2) := by
  classical
  obtain ⟨ε,K,ep,kp,sel⟩ := h.selectedDraw (ι := ι) (n := n) (o := o) (r := r)
    fam pick lp mp compact pos
  let X := Σ k : F, ↥k.val × {i : S // i ∈ donors A F ∧ N.reachesGroup A F i k}
  choose δ B dp bp cost using fun v : X => h.memberSmall lp mp fam v.1 v.2.2.property.1
    v.2.1 v.2.2.property.2
  obtain ⟨τ,tp,ts⟩ := Frame.commonSmall δ dp
  let D := ∑ v, B v
  have dn : 0 ≤ D := Finset.sum_nonneg fun v _ => bp v
  let C := ∑ i : Fin m, (Fintype.card ↥(e i).val : ℝ)^2
  have cn : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨min ε τ,K^2+C,2*D,lt_min ep tp,by positivity,by positivity,?_⟩
  intro u P a T J Z z tn sm jp osc rep cap
  obtain ⟨te,tτ⟩ := le_min_iff.mp sm
  refine ⟨?_,?_,?_⟩
  · intro i
    have b := pow_le_pow_left₀ (abs_nonneg _) (sel _ _ _ _ _ z te i) 2
    rw [sq_abs,mul_pow,sq_sqrt jp] at b
    exact b.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right cn) jp)
  · intro i
    obtain ⟨j,jh⟩ := rep (e i)
    rw [jh]
    have b := pow_le_pow_left₀ (abs_nonneg _) (drawTotal (B := (e i).val)
      (z.pos j) (z.pos i) (osc j i)) 2
    rw [sq_abs,mul_pow,sq_sqrt jp] at b
    have le : (Fintype.card ↥(e i).val : ℝ)^2 ≤ C :=
      Finset.single_le_sum (f := fun k => (Fintype.card ↥(e k).val : ℝ)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact b.trans (mul_le_mul_of_nonneg_right (le.trans (le_add_of_nonneg_left (sq_nonneg _))) jp)
  intro j
  let k := P.slot j
  obtain ⟨l,mem,le⟩ := z.base fam pick k
  let v : X := ⟨e k,⟨l,mem⟩,⟨o j,z.row j⟩⟩
  have b : B v ≤ D := Finset.single_le_sum (fun x _ => bp x) (Finset.mem_univ v)
  have h₀ : u k (o j) ≤ B v*(T*(u k l.val/1)+N.dissipation (u k) q) :=
    cost v _ T 1 (z.pos k) (z.lower k) (fun i _ => z.upper k i) (z.tube k)
      (tτ.trans (ts v).le) one_pos le_rfl
  rw [div_one] at h₀
  have h₁ := h₀.trans ((mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left le tn) (z.paid k)) (bp v)).trans
    (mul_le_mul_of_nonneg_right b (add_nonneg (mul_nonneg tn (P.pos k).le) jp)))
  rw [z.amount]
  change u k (o j) ≤ P.K j*a*P.x k/2+2*D*J/2
  linarith only [h₁,mul_le_mul_of_nonneg_right (cap j) (P.pos k).le]

end SpatialBarrier.Network

end


/-! ### ChartBridgeProxyLaw (Part19) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M L q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)


variable {χ : (S → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)} {X D H Z R : ℝ}
    {u : Fin n → S → ℝ}

variable {T J V A' R' C' E' B' ρ Y Y' C₀ B₀ q₀ U₀ Y₀ c δ : ℝ}
    {W : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    {reg : W.Regular U} {hu : ∀ i, u i ∈ U} {up : ∀ i j, 0 < u i j}


def ProxyControl (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (e : Fin n ≃ ↥F) (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    (U : Set (S → ℝ)) (q L M : S → ℝ) (m : ℕ) (η D B : ℝ) : Prop :=
    0 < η ∧ 0 ≤ D ∧ 0 ≤ B ∧
    ∀ (v : Fin n → S → ℝ) (Q : ScaleData n (PatchColumns N A F e)) (a t j : ℝ) (z : F → ℝ),
      N.LinkDraw e (fun i : PatchColumns N A F e => i.2.val) (fun i => p (e i)) (fun i => r (e i)) U q L M m v Q a t j →
      0 ≤ t → t ≤ η → 0 ≤ j →
      (∀ i k l, |√(v i l)-√(v k l)| ≤ √j) →
      (∀ k, ∃ i, z k = totals A F (v i) k) →
      (∀ i, B*t ≤ Q.K i*a) →
      (∀ i, (√(Q.x i)-√(totals A F (v i) (e i)))^2 ≤ D*j) ∧
      (∀ i, (√(z (e i))-√(totals A F (v i) (e i)))^2 ≤ D*j) ∧
      (∀ i, Q.b i ≤ Q.K i*a*Q.x (Q.slot i)/2+B*j/2)

theorem Balanced.proxyControl (hq : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (pick : ∀ k : F, N.Picks A k.val (p k))
    (lp : ∀ i, i ∉ A → 0 < L i) (mp : ∀ i, i ∉ A → 0 < M i)
    (compact : IsCompact U) (pos : ∀ v ∈ U, ∀ i, i ∉ A → 0 < v i) (m : ℕ) :
    ∃ η D B, N.ProxyControl A F e p r U q L M m η D B :=
  hq.drawProxy (o := fun i : PatchColumns N A F e => i.2.val)
    (e := e) (p := fun i => p (e i)) (r := fun i => r (e i)) (n := m) fam (fun i => pick (e i)) lp mp compact pos

end SpatialBarrier.Network

end


/-! ### MemberBill (Part19) -/


section

open SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [DecidableEq S] {n : ℕ}
    {N : Network S E} {P : ScaleData n ι} {A : Finset S} {u : Fin n → S → ℝ}
    {i : Fin n → S} {p : Fin n → ℝ} {o : ι → S}

theorem memberBill {e : E} {T U : ℝ} (tp : 0 < T) (tu : T ≤ 1) (up : 0 ≤ U)
    (hu : ∀ k j, 0 < u k j) (tube : ∀ k j, j ∈ A → u k j ≤ T)
    (high : 2 ≤ ∑ j ∈ A, N.src e j) (mem : ∀ k, i k ∈ A) (pp : ∀ k, 0 < p k)
    (member : ∀ k, P.x k = u k (i k)/p k)
    (coeff : ∀ k, N.flux (residentPart A (u k)) e * (N.src e (i k) : ℝ) ≤ U)
    (d : Fin n → ℝ) (R : ℝ) :
    P.terminalBill (N.sampledArrow P A u i p o e d R) ≤ (n:ℝ)*(2*U*T) := by
  refine le_trans (b := ∑ _ : Fin n, 2*U*T) (Finset.sum_le_sum fun k _ => ?_) (by simp)
  simp only [sampledArrow,member]
  by_cases z : N.src e (i k) = 0
  · simp [z]
    positivity
  have sp := spareFactor (hu k) (fun j h => (tube k j h).trans tu)
    (tube k) high (mem k) (Nat.pos_of_ne_zero z)
  have r : 0 < N.flux (residentPart A (u k)) e :=
    mul_pos (N.positive e) (monomialPos (residentPos A (fun j _ => hu k j)) _)
  have l := mul_le_mul_of_nonneg_left sp (mul_nonneg r.le
    (Nat.cast_nonneg (α := ℝ) (N.src e (i k))))
  have b := mul_le_mul_of_nonneg_right (coeff k) (mul_pos (hu k (i k)) tp).le
  have a := pp k
  have v := hu k (i k)
  field_simp
  linarith only [l,b]

end SpatialBarrier.Network

end


/-! ### TotalBill (Part19) -/


section

open SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {S E ι F : Type*} [Fintype S] [DecidableEq S] [Fintype F] {n : ℕ}
    {N : Network S E} {P : ScaleData n ι} {A : Finset S} {u : Fin n → S → ℝ}
    {i : Fin n → S} {p : Fin n → ℝ} {o : ι → S}

theorem totalBill (f : F → E) {T U q c : ℝ} (tp : 0 < T) (tu : T ≤ 1) (up : 0 ≤ U)
    (qp : 0 < q) (hu : ∀ k j, 0 < u k j) (tube : ∀ k j, j ∈ A → u k j ≤ T)
    (high : ∀ r, 2 ≤ ∑ j ∈ A, N.src (f r) j) (mem : ∀ k, i k ∈ A) (pp : ∀ k, 0 < p k)
    (member : ∀ k, P.x k = u k (i k)/p k)
    (coeff : ∀ r k, N.flux (residentPart A (u k)) (f r) * (N.src (f r) (i k) : ℝ) ≤ U)
    (inc : ∀ r j, N.flux (residentPart A (u (P.slot j))) (f r) * (N.dst (f r) (o j) : ℝ) ≤ U)
    (room : (Fintype.card F : ℝ)*(n*(2*U*T)+U/q) ≤ c) (d : F → Fin n → ℝ) (R : F → ℝ) :
    ∀ j, ∑ r, (P.terminalBill (N.sampledArrow P A u i p o (f r) (d r) (R r))+
      (N.sampledArrow P A u i p o (f r) (d r) (R r)).input j/q) ≤ c := by
  intro j
  refine le_trans (b := ∑ _ : F, ((n:ℝ)*(2*U*T)+U/q)) (Finset.sum_le_sum fun r _ => ?_)
    (by simpa [mul_add] using! room)
  exact add_le_add (memberBill tp tu up hu tube (high r) mem pp member (coeff r) _ _)
    (div_le_div_of_nonneg_right (inc r j) qp.le)

end SpatialBarrier.Network

end


/-! ### ArrowReserve (Part19) -/


section

open SpatialBarrier.Frame Real
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [DecidableEq S]
    [Fintype ι] [DecidableEq ι] {n : ℕ}
    {G : (Fin n → ℝ) → ℝ} {L D H W : ℝ}

theorem arrowReserve (N : Network S E) (g : ValidPrice G L D H W) :
    ∃ ρ Y Z : ℝ, 0 < ρ ∧ 0 ≤ Y ∧ 0 ≤ Z ∧
      ∀ (P : ScaleData n ι) (A : Finset S) (I : Finset (Fin n)) (u : Fin n → S → ℝ)
      (i : Fin n → S) (p : Fin n → ℝ) (o : ι → S)
      (T t q B C U c : ℝ) (e : E) (z : Fin n → ℝ) (R : ℝ),
      0 < T → T ≤ 1 → 0 < q → 0 ≤ C → 0 ≤ B → 0 < t → t ≤ 1 → 0 ≤ U →
      (∀ k j, 0 < u k j) → (∀ k j, j ∈ A → u k j ≤ T) →
      2 ≤ ∑ j ∈ A, N.src e j → (∀ k, i k ∈ A) → (∀ k, 0 < p k) →
      (∀ k, P.x k = u k (i k)/p k) →
      (∀ j, P.b j = u (P.slot j) (o j)) → (∀ k, P.x k ≤ t) →
      (∑ j, P.w j)*B ≤ 2*C+1 → (∑ j, P.w j*(P.K j*(2*t))) ≤ 1 →
      (∀ j, P.K j*(2*t) ≤ 1) → (∀ j, P.P j*(2*t) ≤ 1) →
      (∀ k, N.flux (residentPart A (u k)) e * (N.src e (i k) : ℝ) ≤ U) →
      (∀ j, N.flux (residentPart A (u (P.slot j))) e * (N.dst e (o j) : ℝ) ≤ U) →
      n*(2*U*T)+U/q ≤ c →
      P.WithinProxy (N.sampledArrow P A u i p o e z R) C B t q ρ →
      P.pricedArrow I t (L+(2*C+1)+Y*(2*C+1)) (L+(2*C+1)+Z*(2*C+1)) (L+2+C)
        (N.sampledArrow P A u i p o e z R) ≤
        ((∑ k, N.flux (u k) e*((N.dst e (i k) : ℝ)-N.src e (i k))/p k *
          P.selectedBase G I k t) + ∑ j, N.flux (u (P.slot j)) e*
            ((N.dst e (o j) : ℝ)-N.src e (o j))*deriv (P.donorStep G I t j) 0)+
        c*(∑ j, P.w j*P.reserve G I j t) := by
  obtain ⟨ρ,Y,Z,rp,yp,zp,h⟩ := ScaleData.highComparison (ι := ι) (E := Unit) g
  refine ⟨ρ,Y,Z,rp,yp,zp,?_⟩
  intro P A I u i p o T t q B C U c e z R tp tu qp cp bp time small up hu tube high mem pp
    member amount xt weight load ka pa coeff inc room within
  have charge := totalBill (fun _ : Unit => e) tp tu up qp hu tube (fun _ => high) mem pp member
    (fun _ => coeff) (fun _ => inc) (c := c) (by simpa using! room) (fun _ => z) (fun _ => R)
  have gain := h P I C B t q c _ (fun _ => N.sampledArrow P A u i p o e z R)
    cp bp time small qp weight load xt (fun j => (hu _ _).trans_eq (amount j).symm)
    ka pa (fun _ => within) charge le_rfl
  simpa only [Fintype.sum_unique,N.sampledPhysical] using! gain

end SpatialBarrier.Network

end


/-! ### ChartBridgeTotals (Part19) -/


section

namespace SpatialBarrier.Network
variable {S E ι : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype ι]
    (N : Network S E) (A : Finset S) (r : S → ℕ) {n : ℕ}

theorem upperSums (u : Fin n → S → ℝ) (i : Fin n → S) (p : Fin n → ℝ)
    (s : ι → Fin n) (o : ι → S) (a : Fin n → ℝ) (b : ι → ℝ) (c z : ℝ) :
    (∑ e ∈ N.linkHigh A r, (((∑ k, N.flux (u k) e*((N.dst e (i k) : ℝ)-N.src e (i k))/p k *
      a k) + ∑ j, N.flux (u (s j)) e*((N.dst e (o j) : ℝ)-N.src e (o j))*b j)+c*z)) =
    (∑ k, N.upperDrift A r (u k) (i k)/p k*a k) +
    (∑ j, b j*N.upperDrift A r (u (s j)) (o j)) + (N.linkHigh A r).card*c*z := by
  simp only [upperDrift,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    Finset.sum_div,Finset.sum_mul,Finset.mul_sum,mul_assoc (↑(N.linkHigh A r).card : ℝ)]
  rw [Finset.sum_comm,Finset.sum_comm (s := N.linkHigh A r) (t := Finset.univ (α := ι))]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

end SpatialBarrier.Network

end


/-! ### ChartBridgeArrow (Part19) -/


section

open SpatialBarrier.Frame Real
namespace SpatialBarrier.Network

variable {S E ι : Type*} [Fintype S] [DecidableEq S]
    [Fintype ι] [DecidableEq ι] {n : ℕ}
    {G : (Fin n → ℝ) → ℝ} {L D H W ρ Y Z : ℝ} {N : Network S E}

def ArrowLaw (N : Network S E) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (G : (Fin n → ℝ) → ℝ) (L ρ Y Z : ℝ) : Prop :=
      ∀ (P : ScaleData n ι) (A : Finset S) (I : Finset (Fin n)) (u : Fin n → S → ℝ)
      (i : Fin n → S) (p : Fin n → ℝ) (o : ι → S)
      (T t q B C U c : ℝ) (e : E) (z : Fin n → ℝ) (R : ℝ),
      0 < T → T ≤ 1 → 0 < q → 0 ≤ C → 0 ≤ B → 0 < t → t ≤ 1 → 0 ≤ U →
      (∀ k j, 0 < u k j) → (∀ k j, j ∈ A → u k j ≤ T) →
      2 ≤ ∑ j ∈ A, N.src e j → (∀ k, i k ∈ A) → (∀ k, 0 < p k) →
      (∀ k, P.x k = u k (i k)/p k) →
      (∀ j, P.b j = u (P.slot j) (o j)) → (∀ k, P.x k ≤ t) →
      (∑ j, P.w j)*B ≤ 2*C+1 → (∑ j, P.w j*(P.K j*(2*t))) ≤ 1 →
      (∀ j, P.K j*(2*t) ≤ 1) → (∀ j, P.P j*(2*t) ≤ 1) →
      (∀ k, N.flux (residentPart A (u k)) e * (N.src e (i k) : ℝ) ≤ U) →
      (∀ j, N.flux (residentPart A (u (P.slot j))) e * (N.dst e (o j) : ℝ) ≤ U) →
      n*(2*U*T)+U/q ≤ c →
      P.WithinProxy (N.sampledArrow P A u i p o e z R) C B t q ρ →
      P.pricedArrow I t (L+(2*C+1)+Y*(2*C+1)) (L+(2*C+1)+Z*(2*C+1)) (L+2+C)
        (N.sampledArrow P A u i p o e z R) ≤
        ((∑ k, N.flux (u k) e*((N.dst e (i k) : ℝ)-N.src e (i k))/p k *
          P.selectedBase G I k t) + ∑ j, N.flux (u (P.slot j)) e*
            ((N.dst e (o j) : ℝ)-N.src e (o j))*deriv (P.donorStep G I t j) 0)+
        c*(∑ j, P.w j*P.reserve G I j t)

theorem arrowLaw (N : Network S E) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (g : ValidPrice G L D H W) :
    ∃ ρ Y Z : ℝ, 0 < ρ ∧ 0 ≤ Y ∧ 0 ≤ Z ∧ N.ArrowLaw ι G L ρ Y Z :=
  N.arrowReserve g

variable [Fintype E]

theorem ArrowLaw.sum (law : N.ArrowLaw ι G L ρ Y Z) (r : S → ℕ)
    (P : ScaleData n ι) (A : Finset S) (I : Finset (Fin n)) (u : Fin n → S → ℝ)
    (i : Fin n → S) (p : Fin n → ℝ) (o : ι → S)
    (T t q B C U c : ℝ) (z : Fin n → ℝ) (R : ℝ)
    (tp : 0 < T) (tu : T ≤ 1) (qp : 0 < q) (cp : 0 ≤ C) (bp : 0 ≤ B)
    (time : 0 < t) (small : t ≤ 1) (up : 0 ≤ U)
    (hu : ∀ k j, 0 < u k j) (tube : ∀ k j, j ∈ A → u k j ≤ T)
    (mem : ∀ k, i k ∈ A) (pp : ∀ k, 0 < p k)
    (member : ∀ k, P.x k = u k (i k)/p k)
    (amount : ∀ j, P.b j = u (P.slot j) (o j)) (xt : ∀ k, P.x k ≤ t)
    (weight : (∑ j, P.w j)*B ≤ 2*C+1) (load : (∑ j, P.w j*(P.K j*(2*t))) ≤ 1)
    (ka : ∀ j, P.K j*(2*t) ≤ 1) (pa : ∀ j, P.P j*(2*t) ≤ 1)
    (coeff : ∀ e ∈ N.linkHigh A r, ∀ k, N.flux (residentPart A (u k)) e * (N.src e (i k) : ℝ) ≤ U)
    (inc : ∀ e ∈ N.linkHigh A r, ∀ j, N.flux (residentPart A (u (P.slot j))) e * (N.dst e (o j) : ℝ) ≤ U)
    (room : n*(2*U*T)+U/q ≤ c)
    (within : ∀ e ∈ N.linkHigh A r,
      P.WithinProxy (N.sampledArrow P A u i p o e z R) C B t q ρ) :
    (∑ e ∈ N.linkHigh A r,
      P.pricedArrow I t (L+(2*C+1)+Y*(2*C+1)) (L+(2*C+1)+Z*(2*C+1)) (L+2+C)
        (N.sampledArrow P A u i p o e z R)) ≤
    (∑ k, N.upperDrift A r (u k) (i k)/p k*P.selectedBase G I k t) +
      (∑ j, deriv (P.donorStep G I t j) 0*N.upperDrift A r (u (P.slot j)) (o j)) +
      (N.linkHigh A r).card*c*(∑ j, P.w j*P.reserve G I j t) := by
  rw [← N.upperSums A r u i p P.slot o (fun k => P.selectedBase G I k t)
    (fun j => deriv (P.donorStep G I t j) 0) c (∑ j, P.w j*P.reserve G I j t)]
  exact Finset.sum_le_sum fun e h => law P A I u i p o T t q B C U c e z R
    tp tu qp cp bp time small up hu tube (Finset.mem_filter.mp h).2.2 mem pp member amount xt
    weight load ka pa (coeff e h) (inc e h) room (within e h)

end SpatialBarrier.Network

end


/-! ### ChartBridgePeak (Part19) -/


section

open Real Filter
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {M u : S → ℝ} {U T t H Y p : ℝ}

def PeakBounds (N : Network S E) (A : Finset S) (M : S → ℝ) (U : ℝ) : Prop :=
  0 ≤ U ∧ ∀ u : S → ℝ, (∀ i, 0 < u i) → (∀ i, i ∉ A → u i ≤ M i) →
    (∀ e i, N.flux (residentPart A u) e * (N.src e i : ℝ) ≤ U ∧
      N.flux (residentPart A u) e * (N.dst e i : ℝ) ≤ U) ∧
    ∀ (r : S → ℕ) (T : ℝ), 0 < T → T ≤ 1 → (∀ i ∈ A, u i ≤ T) →
      ∀ i, |N.upperDrift A r u i| ≤ U*T^2

theorem peakLate (N : Network S E) (A : Finset S) (M : S → ℝ) :
    ∀ᶠ U in atTop, N.PeakBounds A M U := by
  let v := fun e i => |N.flux (residentPart A M) e| *
    ((N.src e i : ℝ)+N.dst e i+|(N.dst e i : ℝ)-N.src e i|)
  have vp (e i) : 0 ≤ v e i := by unfold v; positivity
  filter_upwards [eventually_ge_atTop (∑ e, ∑ i, v e i)] with U big
  refine ⟨(Finset.sum_nonneg (fun e _ => Finset.sum_nonneg fun i _ => vp e i)).trans big,?_⟩
  intro x xp xu
  have p (e) := (N.fluxPos (residentPos A (fun i _ => xp i)) e).le
  have b (e) := (N.residentMono e (A := A) (fun i _ => xp i) xu).trans (le_abs_self _)
  have w (e i) : v e i ≤ ∑ i, v e i :=
    Finset.single_le_sum (fun j _ => vp e j) (Finset.mem_univ i)
  constructor
  · intro e i
    have a := (w e i).trans ((Finset.single_le_sum
      (fun l _ => Finset.sum_nonneg fun j _ => vp l j) (Finset.mem_univ e)).trans big)
    constructor
    · exact le_trans (mul_le_mul (b e) ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_right (abs_nonneg _))) (Nat.cast_nonneg _) (abs_nonneg _)) a
    exact le_trans (mul_le_mul (b e) ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_right (abs_nonneg _))) (Nat.cast_nonneg _) (abs_nonneg _)) a
  intro r t tp tu tube i
  have l : (∑ e ∈ N.linkHigh A r, ∑ i, v e i) ≤ U :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun e _ _ => Finset.sum_nonneg fun j _ => vp e j)).trans big
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right l (sq_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun e he => ?_
  have f := highSmall (a := N.src e) xp tp tu tube (Finset.mem_filter.mp he).2.2
  rw [abs_mul,abs_of_pos (N.fluxPos xp e),← N.factorFlux A e x,mul_right_comm]
  refine (mul_le_mul_of_nonneg_left f (mul_nonneg (p e) (abs_nonneg _))).trans ?_
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (w e i)) (sq_nonneg _)
  exact mul_le_mul (b e) (le_add_of_nonneg_left (by positivity)) (abs_nonneg _) (abs_nonneg _)

theorem PeakBounds.drift (h : N.PeakBounds A M U)
    (xp : ∀ i, 0 < u i) (xu : ∀ i, i ∉ A → u i ≤ M i)
    (r : S → ℕ) (tp : 0 < T) (tu : T ≤ 1) (tube : ∀ i ∈ A, u i ≤ T)
    (scale : T ≤ H*t) (pp : 0 < p) (py : 1 ≤ Y*p) (i : S) :
    |N.upperDrift A r u i/p| ≤ U*H^2*Y*t^2 := by
  rw [abs_div,abs_of_pos pp,div_le_iff₀ pp]
  have up := h.1
  apply ((h.2 u xp xu).2 r T tp tu tube i).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le scale 2) up).trans
  rw [mul_pow]
  linarith only [mul_le_mul_of_nonneg_left py (show 0 ≤ U*H^2*t^2 by positivity)]

end SpatialBarrier.Network

end


/-! ### ChartBridgeDriftIdentity (Part19) -/


section

open Real Set Filter Topology SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) {G : (Fin n → ℝ) → ℝ} (I : Finset (Fin n)) {δ : ℝ}
    (l : ∀ i, ↥(e i).val) {L X H M : ℝ}


theorem driftIdentity (g : ValidPrice G L X H M) (dp : 0 < δ)
    (a : Active D.T G I (D.raw l u)) (v : (S → ℝ) → S → ℝ) :
    (∑ k, D.slotDrift u G I δ k l a.pos (v (u k))) =
    outerWeight δ ((D.raw l u).mean D.T G I) * ∑ i, (D.raw l u).p i *
      ((∑ k, a.sel i k * (v (u k) (l k).val.val/D.prob k (u k) (l k))) +
        ∑ j : PatchColumns N A F e, a.don i j * v (u j.1) j.2.val) := by
  let f := D.raw l u
  let W := outerWeight δ (f.mean D.T G I)
  have d (k) : D.slopeAt u G I 0 δ k l = W*∑ i, f.p i*a.sel i k := by
    unfold slopeAt response memberInput
    rw [translateZero,add_zero]
    exact a.sliceRate g dp k
  unfold slotDrift
  simp only [d,f,W,a.donBase g,Fintype.sum_sigma,mul_add,Finset.sum_add_distrib,
    mul_assoc,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin n → β)) (t := Finset.univ (α := Fin n))]
  congr 1
  rw [Finset.sum_comm]

theorem reserveIdentity (G : (Fin n → ℝ) → ℝ) (δ : ℝ) (p : (D.raw l u).Positive) :
    (∑ k, D.slotReserve u G I δ k l p) =
    outerWeight δ ((D.raw l u).mean D.T G I) * ∑ i, (D.raw l u).p i *
      ∑ j : PatchColumns N A F e, (D.raw l u).w i j *
        ((D.raw l u).atPoint D.T p i).reserve G I j (D.raw l u).total := by
  simp only [slotReserve,Fintype.sum_sigma,Finset.mul_sum]
  rw [Finset.sum_comm]
  rfl

end SpatialBarrier.Network.Selection

end


/-! ### ChartBridgeStep (Part19) -/


section

open Real MeasureTheory SpatialBarrier.Frame
namespace SpatialBarrier.Network.Selection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {t L D H M R C J E B : ℝ} {G : (Fin n → ℝ) → ℝ}
    {P : ScaleData n ι} {I : Finset (Fin n)}

noncomputable def stepCharge (D R E C B : ℝ) :=
  B*(2*(1+R)*D+8*E+32)*C+4*C

theorem StepBand.stepError (h : StepBand P I t L R C J E B)
    (g : ValidPrice G L D H M) (k : Fin n) :
    t*|P.selectedBase G I k t - deriv (P.selectedStep G I t k) 0| ≤
      stepCharge D R E C B*J*(-log t) := by
  rcases h with ⟨tp,tu,late,short,kp,rp,amp,cp,jp,active,credit,weights,ep,
    τ,tau,one,floor,budget⟩
  have y (i) := short (P.slot i)
  have b (v) := (abs_of_nonneg (g.bound v).1).trans_le (g.bound v).2
  have a := ScaleData.scaleSeven doubleSupport tp y kp tau one floor g.support g.ray.1 b g.smooth
    (fun v hv => (g.ray.2 v hv).2) g.lp g.dp
  have z := ScaleData.numeratorDerivative I doubleSupport tp tu y kp tau one floor g.support
    g.ray.1 b g.smooth (fun v hv => (g.ray.2 v hv).2) g.lp g.dp
  have f := P.jointNumerator tp k I g.support g.smooth g.ray b g.dp a.1 z.1
  have d := activeScale P tp y rp amp g.dp cp jp active late ep budget I
  have l := zero_le_one.trans late
  have dp := g.dp
  have w : 0 ≤ ∑ i, P.w i := Finset.sum_nonneg fun i _ => P.wp i
  have bp := w.trans weights
  have main : t * |deriv (P.numerator G I doubleLaw) t| ≤
      (B*(2*(1+R)*D+8*E+32)*C+4*C)*J*(-log t) := by
    conv_lhs => lhs; rw [← abs_of_pos tp]
    rw [← abs_mul,abs_le]
    have eq := mul_div_cancel₀ (4*P.controlled I doubleLaw t) tp.ne'
    have c := mul_le_mul_of_nonneg_left late (mul_nonneg cp jp)
    have u := mul_le_mul_of_nonneg_right weights
      (show 0 ≤ (2*(1+R)*D+8*E+32)*(C*J)*(-log t) by positivity)
    constructor
    · linarith only [mul_le_mul_of_nonneg_left z.2.1 tp.le,eq,c,credit.2,
        show 0 ≤ B*(2*(1+R)*D+8*E+32)*(C*J)*(-log t) by positivity]
    linarith only [mul_le_mul_of_nonneg_left z.2.2 tp.le,eq,d,u,credit.1,mul_nonneg cp jp,c]

  rw [f.deriv,add_assoc,ScaleData.selectedBase]
  rw [show ∀ (x y : ℝ), x-(y+x) = -y from fun x y => by ring,abs_neg]
  exact main

end SpatialBarrier.Network.Selection

end


/-! ### ChartBridgeStepSum (Part19) -/


section

open Real SpatialBarrier.Frame
namespace SpatialBarrier.Network.Selection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {t L D H M R C J E B U : ℝ} {G : (Fin n → ℝ) → ℝ}
    {P : ScaleData n ι} {I : Finset (Fin n)}

omit [DecidableEq ι] in
theorem StepBand.stepPositive (h : StepBand P I t L R C J E B) (dp : 0 ≤ D) :
    0 ≤ stepCharge D R E C B := by
  have bp := (Finset.sum_nonneg fun i _ => P.wp i).trans h.weights
  have cp := h.cp
  have ep := h.ep
  have rp := h.rp
  unfold stepCharge
  positivity

theorem StepBand.restoreTerms (h : StepBand P I t L R C J E B)
    (g : ValidPrice G L D H M) (u : Fin n → ℝ) (up : 0 ≤ U)
    (ub : ∀ k, |u k| ≤ U*t^2) :
    (∑ k, u k * P.selectedBase G I k t) ≤
      (∑ k, deriv (P.selectedStep G I t k) 0 * u k) +
        n*U*stepCharge D R E C B*J*(t*(-log t)) := by
  have eq (a : ℝ) : n*a = ∑ _ : Fin n, a := by simp
  rw [mul_assoc (n : ℝ),mul_assoc (n : ℝ),mul_assoc (n : ℝ),eq,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← sub_le_iff_le_add',mul_comm (deriv _ _),← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_right (ub k) (abs_nonneg _)).trans
  have tp := h.tp
  linarith only [mul_le_mul_of_nonneg_left (h.stepError g k)
    (show 0 ≤ U*t by positivity)]

end SpatialBarrier.Network.Selection

end


/-! ### ChartBridgePatchRestore (Part19) -/


section

open Real Set Filter Topology SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) {G : (Fin n → ℝ) → ℝ} (I : Finset (Fin n)) {δ : ℝ}
    (l : ∀ i, ↥(e i).val) {L X H M : ℝ}


variable {R C J E' B U c b : ℝ}

set_option maxHeartbeats 750000 in
theorem patchRestore (g : ValidPrice G L X H M) (dp : 0 < δ)
    (a : Active D.T G I (D.raw l u))
    (bd : ProfileBounds D.T (D.raw l u)) (v : (S → ℝ) → S → ℝ)
    (jp : 0 ≤ J) (up : 0 ≤ U) (factor : 0 ≤ stepCharge X R E' C B)
    (cap : outerWeight δ ((D.raw l u).mean D.T G I) *
      ((D.raw l u).total*(-log (D.raw l u).total)) ≤ 2)
    (band : ∀ i, StepBand ((D.raw l u).atPoint D.T a.pos i) I
      (D.raw l u).total L R C J E' B)
    (size : ∀ k, |v (u k) (l k).val.val/D.prob k (u k) (l k)| ≤ U*(D.raw l u).total^2)
    (price : ∀ i, let f := D.raw l u
      let Z := f.atPoint D.T a.pos i
      b ≤ (∑ k, v (u k) (l k).val.val/D.prob k (u k) (l k)*Z.selectedBase G I k f.total) +
        (∑ j : PatchColumns N A F e, a.don i j*v (u j.1) j.2.val) +
        c*(∑ j, Z.w j*Z.reserve G I j f.total)) :
    outerWeight δ ((D.raw l u).mean D.T G I)*b ≤
      (∑ k, D.slotDrift u G I δ k l a.pos (v (u k))) +
        c*(∑ k, D.slotReserve u G I δ k l a.pos) +
        2*(n*U*stepCharge X R E' C B)*J := by
  let f := D.raw l u
  let W := outerWeight δ (f.mean D.T G I)
  let K := n*U*stepCharge X R E' C B*J
  let Y := fun k => v (u k) (l k).val.val/D.prob k (u k) (l k)
  let A₀ := fun i => (∑ k, a.sel i k * Y k) +
    (∑ j : PatchColumns N A F e, a.don i j*v (u j.1) j.2.val)
  let R₀ := fun i => ∑ j, f.w i j*(f.atPoint D.T a.pos i).reserve G I j f.total
  have cost (i) : b ≤ A₀ i + c*R₀ i + K*(f.total*(-log f.total)) := by
    have h := (band i).restoreTerms g Y up size
    refine (price i).trans ?_
    apply le_trans (add_le_add (add_le_add h le_rfl) le_rfl)
    unfold A₀ K R₀
    change ((∑ k, a.sel i k*Y k) + _ + _) + _ ≤ _
    rw [add_right_comm (∑ k, a.sel i k * Y k),add_right_comm ((∑ k, a.sel i k * Y k)+_)]
    exact le_rfl
  let μ : FinLaw (Fin n → β) := ⟨f.p,bd.prob,bd.mass⟩
  have z := μ.mono (f := fun _ => b) cost
  rw [μ.const,μ.add,μ.add,μ.mul,μ.const] at z
  have kw : 0 ≤ K := by unfold K; positivity
  have y := mul_le_mul_of_nonneg_left cap kw
  rw [D.driftIdentity u I l g dp a v,D.reserveIdentity u I l G δ a.pos]
  change W*b ≤ W*μ.avg A₀ + c*(W*μ.avg R₀) + _
  refine (mul_le_mul_of_nonneg_left z (outerBounds dp a.value).1.le).trans ?_
  change _ ≤ _ + 2*(n*U*stepCharge X R E' C B)*J
  change K*(W*(f.total*(-log f.total))) ≤ K*2 at y
  unfold K at y ⊢
  linarith only [y]

end SpatialBarrier.Network.Selection

end

/-! ### ChartBridgeTransfer (Part20) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M L q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)


variable {χ : (S → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)} {X D H Z R : ℝ}
    {u : Fin n → S → ℝ}

variable {T J V A' R' C' E' B' ρ Y Y' C₀ B₀ q₀ U₀ Y₀ c δ : ℝ}
    {W : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    {reg : W.Regular U} {hu : ∀ i, u i ∈ U} {up : ∀ i j, 0 < u i j}


set_option maxHeartbeats 1150000 in
theorem PatchData.upperTransfer [Nonempty (Fin n)]
    (eq : W = d.selection e p r kp big pp χ)
    (g : ValidPrice G X D H Z) (hp : 0 ≤ H) (dp : 0 < δ)
    (law : N.ArrowLaw (PatchColumns N A F e) G X ρ Y Y')
    (peak : N.PeakBounds A M U₀)
    (s : W.Prepared reg u hu up q L I T J R V A' X R' C' E' B')
    (l : ∀ k, (e k).val) (a₀ : Fin n → β) (r₀ : S → ℕ)
    (z : Fin n → ℝ) (rm : ℝ)
    (tp : 0 < T) (tu : T ≤ 1) (jp : 0 ≤ J) (qp : 0 < q₀)
    (ap : 0 ≤ A') (cp : 0 ≤ C₀) (bp : 0 ≤ B₀) (yp : 0 ≤ Y₀)
    (share : ∀ k, 1 ≤ Y₀*W.prob k (u k) (l k))
    (weight : B'*B₀ ≤ 2*C₀+1)
    (load : B'*(A'*(2*(W.raw l u).total)) ≤ 1)
    (ka : A'*(2*(W.raw l u).total) ≤ 1)
    (room : n*(2*U₀*T)+U₀/q₀ ≤ c)
    (a : Active W.T G I (W.raw l u)) (bd : ProfileBounds W.T (W.raw l u))
    (th : ∀ i, (W.T i).Threshold G I X D H (W.raw l u).total)
    (within : ∀ i, ∀ j ∈ N.linkHigh A r₀,
      let P₀ := (W.raw l u).atPoint W.T a.pos i
      P₀.WithinProxy (N.sampledArrow P₀ A u (fun k => (l k).val.val)
        (fun k => W.prob k (u k) (l k)) (fun j => j.2.val) j z rm)
        C₀ B₀ (W.raw l u).total q₀ ρ) :
    let f := W.raw l u
    let P₀ := f.atPoint W.T a.pos a₀
    outerWeight δ (f.mean W.T G I) *
      (∑ j ∈ N.linkHigh A r₀, P₀.pricedArrow I f.total (X+(2*C₀+1)+Y*(2*C₀+1))
        (X+(2*C₀+1)+Y'*(2*C₀+1)) (X+2+C₀) (N.sampledArrow P₀ A u (fun k => (l k).val.val)
          (fun k => W.prob k (u k) (l k)) (fun j => j.2.val) j z rm)) ≤
      (∑ k, W.slotDrift u G I δ k l a.pos (N.upperDrift A r₀ (u k))) +
        (N.linkHigh A r₀).card*c*(∑ k, W.slotReserve u G I δ k l a.pos) +
        2*(n*(U₀*V^2*Y₀)*Selection.stepCharge D R' E' C' B')*J := by
  subst W
  let W := d.selection e p r kp big pp χ
  let f := W.raw l u
  intro _ _
  have ug := peak.1
  have prob (k) := (reg.share k _ (hu k) (l k)).1
  have t₀ := (s.draw l a₀).physical
  have p₀ := (s.step l a₀).stepPositive g.dp
  have cap := a.outerCap g hp (d.kpos e kp big pp) bd th (Classical.arbitrary _) dp
  refine W.patchRestore u I l g dp a bd (N.upperDrift A r₀) jp
    (U := U₀*V^2*Y₀) (by positivity) p₀ cap (s.step l) ?_ ?_
  · intro k
    exact peak.drift (up k) (fun j _ => t₀.upper k j) r₀ tp tu (t₀.tube k)
      (s.lower l) (prob k) (share k) _
  intro i
  let Z₀ := f.atPoint W.T a.pos i
  have m := s.draw l i
  have b := s.step l i
  have wt := (mul_le_mul_of_nonneg_right b.weights bp).trans weight
  have act (j) : Z₀.K j*(2*f.total) ≤ A'*(2*f.total) :=
    mul_le_mul_of_nonneg_right ((Z₀.big j).le.trans (m.cap j)) (mul_nonneg (by norm_num) a.tp.le)
  have load₀ : (∑ j, Z₀.w j*(Z₀.K j*(2*f.total))) ≤ 1 := by
    have le := (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_left (act j) (Z₀.wp j))
    rw [← Finset.sum_mul] at le
    exact le.trans ((mul_le_mul_of_nonneg_right b.weights
      (mul_nonneg ap (mul_nonneg (by norm_num) a.tp.le))).trans load)
  have coef (k) := (peak.2 _ (up k) (fun j _ => t₀.upper k j)).1
  exact law.sum r₀ Z₀ A I u (fun k => (l k).val.val) (fun k => W.prob k (u k) (l k))
    (fun j => j.2.val) T f.total q₀ B₀ C₀ U₀ c z rm tp tu qp cp bp a.tp (s.small l) ug
    up t₀.tube (fun k => (l k).val.property) prob (fun _ => rfl) (fun _ => rfl) b.short wt
    load₀ (fun j => (act j).trans ka)
    (fun j => (mul_le_mul_of_nonneg_right (m.amp j) (mul_nonneg (by norm_num) a.tp.le)).trans ka)
    (fun j _ k => (coef k j (l k).val.val).1) (fun j _ i => (coef i.1 j i.2.val).2) (within := within i)
    (room := room)

end SpatialBarrier.Network

end


/-! ### ChartBridgeWithin (Part20) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M L q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)


variable {χ : (S → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)} {X D H Z R : ℝ}
    {u : Fin n → S → ℝ}

variable {T J V A' R' C' E' B' ρ Y Y' C₀ B₀ q₀ U₀ Y₀ c δ : ℝ}
    {W : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    {reg : W.Regular U} {hu : ∀ i, u i ∈ U} {up : ∀ i j, 0 < u i j}


variable {η X₀ ε b : ℝ}

set_option maxHeartbeats 900000 in
theorem PatchData.within
    (eq : W = d.selection e p r kp big pp χ)
    (ctrl : N.ProxyControl A F e p r U q L M m η X₀ B₀)
    (s : W.Prepared reg u hu up q L I T J R V A' X R' C' E' B')
    (root : S → ℕ) (z : F → ℝ)
    (tp : 0 < T) (tu : T ≤ 1) (te : T ≤ η) (jp : 0 ≤ J)
    (qp : 0 < q₀) (ep : 0 ≤ ε) (bp : 0 ≤ b) (bu : b ≤ T^2)
    (cb : 2*(8*X₀+4) ≤ C₀) (tune : B₀ ≤ R)
    (cap : ∀ a i, q₀*V^2 ≤ (W.T a).B i)
    (jump : ∀ a i, q₀*V ≤ ε*(W.T a).P i)
    (osc : ∀ i j k, |√(u i k)-√(u j k)| ≤ √J)
    (rep : ∀ j, ∃ i, z j = totals A F (u i) j)
    (sz : ∀ j, z j+(J+ε*T) ≤ 1) (near : ∀ j, 2*(V*T)+(z j+(J+ε*T)) ≤ ρ)
    (high : ∀ f ∈ N.linkHigh A root, ∀ j, monomial (missingPart A (u j)) (N.src f) ≤ b)
    (l : ∀ k, (e k).val) (a : Fin n → β) (f : E) (hf : f ∈ N.linkHigh A root) :
    let t := (W.raw l u).total
    let Q := (W.raw l u).atPoint W.T (reg.positive l hu up) a
    Q.WithinProxy (N.sampledArrow Q A u (fun k => (l k).val.val)
      (fun k => W.prob k (u k) (l k)) (fun i => i.2.val) f
      (fun k => z (e k)+(J+ε*b/T)) (2*C₀*(T*J+ε*b))) C₀ B₀ t q₀ ρ := by
  subst W
  let W := d.selection e p r kp big pp χ
  intro t Q
  have m := s.draw l a
  have ap := s.pos l
  have c := ctrl.2.2.1
  have adj (i) : B₀*T ≤ Q.K i*t := by
    apply (mul_le_mul_of_nonneg_left m.lower c).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right tune
      (nonneg_of_mul_nonneg_left (tp.le.trans m.lower) ap)).trans (m.tuning i)) ap.le
  obtain ⟨rx,rz,active⟩ := ctrl.2.2.2 _ _ _ _ _ z m.physical tp.le te jp osc rep adj
  have p₀ (k) := reg.share k _ (hu k) (l k)
  have md : ε*b/T ≤ ε*T := by
    rw [div_le_iff₀ tp,mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left bu ep
  have d₀ (k) : z (e k)+J+ε*b/T ≤ z (e k)+(J+ε*T) := by
    rw [add_assoc]
    exact add_le_add le_rfl (add_le_add le_rfl md)
  simp only [← add_assoc (z _) J]
  refine proxyInputs (i := fun k => (l k).val.val) (p := fun k => W.prob k (u k) (l k))
    (o := fun i : PatchColumns N A F e => i.2.val)
    (z := fun k => z (e k)) (y := fun k => totals A F (u k) (e k))
    tp tu qp ctrl.2.1 jp bp ep ap (s.small l) up m.physical.tube
    (Finset.mem_filter.mp hf).2.2 (high f hf) (fun k => (l k).val.property)
    (fun k => (p₀ k).1) (fun k => (p₀ k).2) (fun _ => rfl)
    (fun i => (Finset.mem_filter.mp (m.physical.row i).1).1)
    (fun _ => rfl) m.physical.short ?_ rx rz cb c active ?_ ?_
    (fun k => (add_le_add (mul_le_mul_of_nonneg_left (s.upper l) (by norm_num : (0:ℝ) ≤ 2))
      (d₀ k)).trans (near _))
    (fun k => (d₀ k).trans (sz _))
  · intro k
    obtain ⟨j,h⟩ := rep (e k)

    rw [h]
    exact (up j _).trans_le (memberTotal (up j) (e k) (l k).val (l k).property)
  · intro i
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le m.lower 2) qp.le).trans
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (cap a i) (sq_nonneg _)
  intro i
  apply (mul_le_mul_of_nonneg_left m.lower qp.le).trans
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (jump a i) ap.le

end SpatialBarrier.Network

end


/-! ### ChartBridgeProxyBound (Part20) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M L q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)


variable {χ : (S → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)} {X D H Z R : ℝ}
    {u : Fin n → S → ℝ}

variable {T J V A' R' C' E' B' ρ Y Y' C₀ B₀ q₀ U₀ Y₀ c δ : ℝ}
    {W : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    {reg : W.Regular U} {hu : ∀ i, u i ∈ U} {up : ∀ i j, 0 < u i j}


open Equiv

variable {κ s ρ' W' U' : ℝ} {m' : ℕ}

set_option maxHeartbeats 1300000 in
theorem PatchData.proxyBound [Nonempty (Fin n)]
    (eq : W = d.selection e p r kp big pp χ)
    (g : ValidPrice G X D H Z) (hp : 0 ≤ H) (dp : 0 < δ)
    (law : N.ArrowLaw (PatchColumns N A F e) G X ρ Y Y')
    (peak : N.PeakBounds A M U₀)
    (pre : ∀ σ : Perm (Fin n), W.Prepared reg (u ∘ σ) (fun i => hu (σ i))
      (fun i => up (σ i)) q L I T J R V A' X R' C' E' B')
    (plat : ∀ σ : Perm (Fin n), W.PlateauData U q M κ s G I X D H ρ' W' U' m' δ (u ∘ σ))
    (a₀ : Fin n → β) (root : S → ℕ) (z : F → ℝ) (h rm : ℝ)
    (tp : 0 < T) (tu : T ≤ 1) (jp : 0 ≤ J) (qp : 0 < q₀)
    (ap : 0 ≤ A') (cp : 0 ≤ C₀) (bp : 0 ≤ B₀) (yp : 0 ≤ Y₀) (wt : 0 ≤ B')
    (share : ∀ (σ : Perm (Fin n)) k j, 1 ≤ Y₀*W.prob k (u (σ k)) j)
    (weight : B'*B₀ ≤ 2*C₀+1)
    (load : B'*(A'*(2*(V*T))) ≤ 1) (ka : A'*(2*(V*T)) ≤ 1)
    (room : n*(2*U₀*T)+U₀/q₀ ≤ c)
    (within : ∀ σ l a, ∀ j ∈ N.linkHigh A root,
      let P₀ := W.chosen reg u hu up a σ l
      P₀.WithinProxy (N.sampledArrow P₀ A (u ∘ σ) (fun k => (l k).val.val)
        (fun k => W.prob k (u (σ k)) (l k)) (fun i => i.2.val) j (fun k => z (e k)+h) rm)
        C₀ B₀ (W.raw l (u ∘ σ)).total q₀ ρ) :
    W.proxyMean reg u hu up G I δ a₀ root z h rm
      (X+(2*C₀+1)+Y*(2*C₀+1)) (X+(2*C₀+1)+Y'*(2*C₀+1)) (X+2+C₀) ≤
      W.orbitDrift reg u hu up G I δ (N.upperDrift A root) +
      (N.linkHigh A root).card*c*W.orbitReserve reg u hu up G I δ +
      2*(n*(U₀*V^2*Y₀)*Selection.stepCharge D R' E' C' B')*J := by
  refine W.averageProxy reg u hu up G I δ a₀ root z h rm _ _ _ _ _ ?_
  intro σ l
  have w := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((pre σ).upper l) (by norm_num : (0:ℝ) ≤ 2)) ap
  exact d.upperTransfer e p r kp big pp eq g hp dp law peak (pre σ) l a₀ root
    (fun k => z (e k)+h) rm tp tu jp qp ap cp bp yp (fun k => share σ k (l k)) weight
    ((mul_le_mul_of_nonneg_left w wt).trans load) (w.trans ka) room ((plat σ).act l)
    ((plat σ).profile l) ((plat σ).threshold l) (within σ l)

end SpatialBarrier.Network

end


/-! ### ChartBridgePayUpper (Part20) -/


section

open Filter Topology Set Real
namespace SpatialBarrier.Network
open SpatialBarrier.Frame Entry

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {M L q : S → ℝ} {m : ℕ} {U : Set (S → ℝ)}
    (d : PatchData N A F M m U β) (e : Fin n ≃ ↥F)
    (p : ∀ k : F, E → k.val) (r : ∀ k : F, k.val)
    {K B P : ℝ} (kp : 0 < K) (big : K < B) (pp : 0 < P)


variable {χ : (S → ℝ) → ℝ} {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)} {X D H Z R : ℝ}
    {u : Fin n → S → ℝ}

variable {T J V A' R' C' E' B' ρ Y Y' C₀ B₀ q₀ U₀ Y₀ c δ : ℝ}
    {W : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    {reg : W.Regular U} {hu : ∀ i, u i ∈ U} {up : ∀ i j, 0 < u i j}


open Equiv FinLaw Selection
variable [NeZero n]
variable {κ s ρ' W' U' : ℝ} {m' : ℕ} {η X₀ ε b : ℝ}
    {w₀ z₀ : ℝ} {V₀ Z₀ : E → ℝ} {C X₁ K₀ D₀ θ : ℝ}


set_option maxHeartbeats 2200000 in
theorem PatchData.payUpper
    (eq : W = d.selection e p r kp big pp χ)
    (g : ValidPrice G X D H Z) (hp : 0 ≤ H) (dp : 0 < δ)
    (law : N.ArrowLaw (PatchColumns N A F e) G X ρ Y Y')
    (peak : N.PeakBounds A M U₀)
    (ctrl : N.ProxyControl A F e p r U q L M m η X₀ B₀)
    (pre : ∀ σ : Perm (Fin n), W.Prepared reg (u ∘ σ) (fun i => hu (σ i))
      (fun i => up (σ i)) q L I T J R V A' X R' C' E' B')
    (plat : ∀ σ : Perm (Fin n), W.PlateauData U q M κ s G I X D H ρ' W' U' m' δ (u ∘ σ))
    (primary : Primary N A q L M u w₀ z₀ T J) (wp : 1 ≤ w₀)
    (band : W.PriceBand reg u hu G I δ T J V C)
    (a₀ : Fin n → β) (root : S → ℕ)
    (link : N.LinkLaw (PatchColumns N A F e) A F U M m root e I Y₀ V₀ Z₀)
    (nonneg : ∀ j ∈ N.linkHigh A root, 0 ≤ V₀ j ∧ 0 ≤ Z₀ j)
    (z : F → ℝ) (gain rest : ℝ)
    (small : T ≤ η) (late : 1 ≤ -log T) (qp : 0 < q₀)
    (ap : 0 ≤ A') (cp : 0 ≤ C₀) (yp : 0 ≤ Y₀) (wt : 0 ≤ B')
    (vp : 1 ≤ V) (nc : 0 ≤ C) (xp : 0 ≤ X₁) (th : 0 ≤ θ)
    (share : ∀ (σ : Perm (Fin n)) k j, 1 ≤ Y₀*W.prob k (u (σ k)) j)
    (weight : B'*B₀ ≤ 2*C₀+1) (wb : B' ≤ Y₀)
    (load : B'*(A'*(2*(V*T))) ≤ 1) (ka : A'*(2*(V*T)) ≤ 1)
    (room : n*(2*U₀*T)+U₀/q₀ ≤ c)
    (ep : 0 < ε) (eu : ε ≤ 1) (bp : 0 < b) (bu : b ≤ T^2)
    (cb : 2*(8*X₀+4) ≤ C₀) (tune : B₀ ≤ R)
    (cap : ∀ a i, q₀*V^2 ≤ (W.T a).B i)
    (jump : ∀ a i, q₀*V ≤ ε*(W.T a).P i)
    (rep : ∀ j, ∃ i, z j = totals A F (u i) j)
    (sz : ∀ j, z j+(J+ε*T) ≤ 1) (near : ∀ j, 2*(V*T)+(z j+(J+ε*T)) ≤ ρ)
    (high : ∀ f ∈ N.linkHigh A root, ∀ j, monomial (missingPart A (u j)) (N.src f) ≤ b)
    (tiny : ∀ j ∈ N.linkHigh A root, (X₁*(10*Z₀ j)*(1*(1+|log ε⁻¹|)+2))^2*(T*(-log T)) ≤ 4*θ)
    (member : ∀ σ l l', |W.sampleW u G I δ σ l-W.sampleW u G I δ σ l'| ≤
      X₁*√(W.orbitExchange reg u hu G I δ*outerWeight δ (T*(-log T))/(T*(-log T))))
    (kb : 22*V ≤ K₀) (kc : 2*C₀ ≤ K₀) (dd : 0 ≤ D₀)
    (l₁ : X+(2*C₀+1)+Y*(2*C₀+1)+4*log V ≤ D₀)
    (l₂ : X+(2*C₀+1)+Y'*(2*C₀+1)+4*log V ≤ D₀)
    (l₃ : X+2+C₀+4*log V ≤ D₀)
    (price : baseCost N A root Z₀ V K₀ D₀*b + gain ≤ (FinLaw.uniform (Fin n)).avg (fun i =>
      N.linkPair A root (u i) (N.billPrice A F (u i) M m e I z (J+ε*b/T) T)) + rest) :
    W.orbitWeight reg u hu G I δ*gain ≤
      W.orbitDrift reg u hu up G I δ (N.upperDrift A root) +
      (N.linkHigh A root).card*c*W.orbitReserve reg u hu up G I δ +
      W.orbitWeight reg u hu G I δ*rest +
      (2*(n*(U₀*V^2*Y₀)*stepCharge D R' E' C' B')+fluctCost N A root V₀ Z₀ K₀ C ε)*J +
      (N.linkHigh A root).card*(θ*W.orbitExchange reg u hu G I δ) := by
  have tp := primary.tp
  have tu := primary.tu
  have jp := primary.jp
  have ex := W.exchangePos reg u hu G I δ (fun σ => (plat σ).lines)
  have zpos (j : F) : 0 ≤ z j := by
    obtain ⟨i,h⟩ := rep j
    rw [h]
    exact Finset.sum_nonneg fun _ _ => (up i _).le
  have proxy (σ : Perm (Fin n)) (l : ∀ k, (e k).val) (a : Fin n → β)
      (j) (hj : j ∈ N.linkHigh A root) :=
    d.within e p r kp big pp eq ctrl (pre σ) root z tp tu small jp qp ep.le bp.le bu cb tune
      cap jump (fun i k => primary.dist (σ i) (σ k)) (fun i => by
        obtain ⟨k,h⟩ := rep i
        exact ⟨σ.symm k,by simpa only [Function.comp_apply,σ.apply_symm_apply] using! h⟩)
      sz near (fun f hf k => high f hf (σ k)) l a j hj
  have pay := d.proxyBound e p r kp big pp eq g hp dp law peak pre plat a₀ root z
    (J+ε*b/T) (2*C₀*(T*J+ε*b)) tp tu jp qp ap cp ctrl.2.2.1 yp wt share weight load ka room proxy
  have lnk : N.LinkLaw (PatchColumns N A F e) A F U W.cap W.level root e I Y₀ V₀ Z₀ := by
    rw [eq]
    exact link
  have raw : baseCost N A root Z₀ V K₀ D₀*b + gain ≤
      (FinLaw.uniform (Fin n)).avg (fun i =>
        N.linkPair A root (u i) (N.billPrice A F (u i) W.cap W.level e I z (J+ε*b/T) T)) + rest := by
    rw [eq]
    exact price
  have y := invoice (up := up) lnk nonneg band (by rw [eq]; exact fun _ _ => rfl)
    (by rw [eq]; exact fun _ _ => rfl) z a₀ _ _ _ gain rest tp tu late dp jp ex ep eu bp bu
    vp nc xp th (primary.localBound wp up) primary.dist high zpos sz share
    (fun σ l => ((pre σ).step l a₀).weights.trans wb)
    (fun σ l => ⟨(pre σ).lower l,(pre σ).upper l,(pre σ).pos l⟩)
    tiny member kb kc dd (fun j hj σ l => proxy σ l a₀ j hj) l₁ l₂ l₃ raw
  linarith only [pay,y]

end SpatialBarrier.Network

end


/-! ### TraceHighVelocity (Part20) -/


section

open Real Set Filter Topology SpatialBarrier.Entry
namespace SpatialBarrier.Network

variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)}
    {M q L u : S → ℝ} {Y : A → F → ℕ} {r : S → ℕ}
    {U : Set (S → ℝ)}

noncomputable def yieldMotion (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (M : S → ℝ) (n : ℕ) (u b : S → ℝ) (k : F) :=
  ∑ i ∈ donors A F, b i * fderiv ℝ (fun y => N.faceYield A F y M n i k) u (N.field u)

noncomputable def linkMotion (N : Network S E) (A : Finset S) (F : Finset (Finset A))
    (M : S → ℝ) (n : ℕ) (r : S → ℕ) (u : S → ℝ) (k : F) : ℝ := by
  classical
  exact N.yieldMotion A F M n u (fun i => if unitCount i ∈ N.linkage A r then u i else 0) k

theorem yieldDerivativeOff
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) j (Y j))
    (p : ∀ j, j ∉ A → 0 < u j) (ub : ∀ j, j ∉ A → u j < M j)
    (n : ℕ) {i : S} (hi : i ∈ donors A F) {k : F} (no : ¬ N.reachesGroup A F i k) :
    fderiv ℝ (fun y => N.faceYield A F y M n i k) u = 0 := by
  have z : ∀ᶠ y : S → ℝ in 𝓝 u, ∀ j, j ∉ A → 0 < y j ∧ y j ≤ M j := by
    refine eventually_all.mpr fun j => ?_
    by_cases b : j ∈ A
    · exact Eventually.of_forall fun _ t => False.elim (t b)
    have t := (continuous_apply j : Continuous (fun y : S → ℝ => y j)).continuousAt (x := u)
    filter_upwards [t.eventually (lt_mem_nhds (p j b)),t.eventually (ge_mem_nhds (ub j b))]
      with y a h
    exact fun _ => ⟨a,h⟩
  have e : (fun y => N.faceYield A F y M n i k) =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [z] with y hy
    exact (yieldSupport c (fun j b => (hy j b).1) (fun j b => (hy j b).2) n hi k).2 no
  rw [e.fderiv_eq (𝕜 := ℝ),fderiv_const_apply]

theorem yieldMotionCapable (N : Network S E)
    (c : ∀ j, Completion (donorSteps (N.departure A) F)
      (fun l (k : F) => l ∈ k.val) j (Y j))
    (p : ∀ j, j ∉ A → 0 < u j) (ub : ∀ j, j ∉ A → u j < M j)
    (n : ℕ) (b : S → ℝ) (k : F) :
    N.yieldMotion A F M n u b k = ∑ i : N.capableRow A F k,
      b i.val * fderiv ℝ (fun y => N.faceYield A F y M n i.val k) u (N.field u) := by
  classical
  rw [yieldMotion]
  refine Eq.trans ?_ (Finset.sum_attach (N.capableRow A F k)
    (fun i => b i * fderiv ℝ (fun y => N.faceYield A F y M n i k) u (N.field u))).symm
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi no => ?_
  have v : ¬ N.reachesGroup A F i k := fun a => no (Finset.mem_filter.mpr ⟨hi,a⟩)
  rw [yieldDerivativeOff c p ub n hi v]
  simp

end SpatialBarrier.Network

end


/-! ### TraceHighMotionAverage (Part20) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw MeasureTheory Equiv
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ} [Nonempty (Fin n)]
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} (d : D.Regular U)
    (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    {G : (Fin n → ℝ) → ℝ} (I : Finset (Fin n)) (δ : ℝ) {L X H M : ℝ}

noncomputable def motionAverage (G : (Fin n → ℝ) → ℝ) (v : Fin n → ℝ) :=
  (independent (D.shares u d hu)).avg (fun l => ∑ i,
    D.rowCount d u hu up i l G I δ * v i)

theorem motionMember (g : ValidPrice G L X H M) (v p : Fin n → ℝ) {K : ℝ}
    (w : ∀ l a x, x ∈ scaleWindow → ∀ i,
      |(D.samplePrice d u hu up l a x G I δ i - p i)*v i| ≤ K) :
    ∑ i, p i * v i ≤ D.motionAverage d u hu up I δ G v + n*K := by
  let law := independent (D.shares u d hu)
  let f := fun l i => D.rowCount d u hu up i l G I δ * v i
  obtain ⟨l,b⟩ := lowerSample law (fun l => ∑ i, f l i)
  obtain ⟨a,c⟩ := D.patchSample d u hu up I δ g v l
  refine le_trans ?_ (add_le_add (c.trans b) le_rfl)
  have t : 0 < (D.raw l u).total :=
    Finset.sum_pos (fun i _ => (d.positive l hu up).xp i) Finset.univ_nonempty
  have z (i : Fin n) :
      Integrable (fun x => D.samplePrice d u hu up l a x G I δ i) doubleLaw := by
    let P := (D.raw l u).atPoint D.T (d.positive l hu up) a
    have h : Integrable (fun r => P.meanPrice G (r*(D.raw l u).total) P.x P.b i) doubleLaw :=
      windowInt doubleSupport t ((P.meanContinuous g.smooth g.ray _ id).mono
        (fun _ y => t.trans_le y.1)) (mem_of_mem_nhds (bandMem t))
    exact h.const_mul _
  rw [integral_finsetSum _ (fun i _ => (z i).mul_const (v i)),
    show (n:ℝ)*K = ∑ _ : Fin n, K by simp,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sub_le_iff_le_add]
  rw [show p i*v i-K = ∫ _ : ℝ, p i*v i-K ∂doubleLaw by simp]
  refine integral_mono_ae (integrable_const _) ((z i).mul_const (v i)) ?_
  filter_upwards [doubleSupport] with x hx
  linarith only [(abs_le.mp (w l a x hx i)).1]

theorem motionAverageBound (g : ValidPrice G L X H M) (v : Fin n → F → ℝ) (p : Fin n → ℝ)
    {K J : ℝ} (cancel : ∀ j, ∑ i, p i * v j (e i) = 0)
    (w : ∀ σ : Perm (Fin n), ∀ l a x, x ∈ scaleWindow → ∀ i,
      |(D.samplePrice d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j))
        l a x G I δ i - p i)*v (σ i) (e i)| ≤ K*J) :
    0 ≤ (uniform (Perm (Fin n))).avg (fun σ =>
      D.motionAverage d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j)) I δ G (fun i => v (σ i) (e i))) +
      (n*K)*J := by
  have a := (uniform (Perm (Fin n))).mono (fun σ => D.motionMember d (u ∘ σ)
    (fun j => hu (σ j)) (fun j => up (σ j)) I δ g (fun i => v (σ i) (e i)) p (w σ))
  rw [← slotAverage (fun j i => p i * v j (e i)),FinLaw.add,FinLaw.const] at a
  simp_rw [cancel] at a
  rwa [FinLaw.const,← mul_assoc] at a

end SpatialBarrier.Network.Selection

end


/-! ### TraceHighClassMean (Part20) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw Equiv
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} {q L : S → ℝ} {r : S → ℕ}
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {T J Z H R A' X P C E' B δ η κ Z' V L' : ℝ}
    {u : Fin n → S → ℝ} {m : ℕ}


noncomputable def classMean (d : D.Regular U) (u : Fin n → S → ℝ)
    (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ) (r : S → ℕ) (full : Bool) :=
  (uniform (Perm (Fin n))).avg (fun σ =>
    D.driftCost d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j)) G I δ
      (if full then N.linkDrift A r else N.upperDrift A r) +
    D.motionAverage d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j)) I δ G
      (fun i => if full then N.linkMotion A F D.cap D.level r (u (σ i)) (e i) else 0))

noncomputable def reserveMean (d : D.Regular U) (u : Fin n → S → ℝ)
    (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ) :=
  (uniform (Perm (Fin n))).avg (fun σ =>
    D.reserveCost d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j)) G I δ)

noncomputable def exchangeMean (d : D.Regular U) (u : Fin n → S → ℝ)
    (hu : ∀ i, u i ∈ U) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ) :=
  (uniform (Perm (Fin n))).avg (fun σ => D.exchangeCost d (u ∘ σ) (fun j => hu (σ j)) G I δ)

theorem reserveMean_nonneg (d : D.Regular U)
    (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (g : ValidPrice G L' X Z' V) (I : Finset (Fin n)) (δ : ℝ)
    (small : ∀ σ : Perm (Fin n), ∀ l, (D.raw l (u ∘ σ)).total ≤ 1) :
    0 ≤ D.reserveMean d u hu up G I δ := by
  unfold reserveMean
  rw [← (uniform (Perm (Fin n))).const 0]
  refine (FinLaw.uniform _).mono fun σ => ?_
  let a := fun j => hu (σ j)
  let b := fun j => up (σ j)
  unfold reserveCost
  rw [← (independent (D.shares (u ∘ σ) d a)).const 0]
  refine (independent _).mono fun l => Finset.sum_nonneg fun k _ => ?_
  have p := d.positive l a b
  have z := d.closed l a (fun i j => (b i j).le)
  have t : 0 < (D.raw l (u ∘ σ)).total :=
    (p.xp k).trans_le (Finset.single_le_sum (f := (D.raw l (u ∘ σ)).x)
      (fun i _ => (p.xp i).le) (Finset.mem_univ k))
  refine mul_nonneg (by unfold outerWeight; positivity) (Finset.sum_nonneg fun i _ => ?_)
  refine mul_nonneg (z.prob i) (Finset.sum_nonneg fun j _ => ?_)
  let P := (D.raw l (u ∘ σ)).atPoint D.T p i
  exact mul_nonneg (P.wp _) (P.reserveNonnegative g t (small σ l) I _)

end SpatialBarrier.Network.Selection

end


/-! ### ChartBridgeLinkPlan (Part20) -/


section

open Real Set Filter Topology Equiv SpatialBarrier.Frame SpatialBarrier.Entry SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (W : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    {U : Set (S → ℝ)} (reg : W.Regular U)
    (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)

variable [NeZero n]

structure Nonexact (M : S → ℝ) (m : ℕ) (T J V c θ ε Bstar c₀ Bcorr KJ : ℝ) : Prop where
  low : Bcorr ≤ W.orbitWeight reg u hu G I δ
  high : W.orbitWeight reg u hu G I δ*T ≤ c₀
  cap : W.orbitWeight reg u hu G I δ*(T*(-log T)) ≤ 22*V
  reserve : 0 ≤ W.reserveMean reg u hu up G I δ
  exchange : 0 ≤ W.exchangeMean reg u hu G I δ
  peaks : ∃ z : F → ℝ, (∀ j, ∃ i, z j = totals A F (u i) j) ∧
    (∀ i j, totals A F (u i) j ≤ z j) ∧ (∀ j, z j+(J+ε*T) ≤ 1) ∧
    ∀ a : N.highClasses A, let root := highRoot a
    ∀ b gain rest : ℝ, 0 < b → b ≤ T^2 →
      (∀ f ∈ N.linkHigh A root, ∀ j, monomial (missingPart A (u j)) (N.src f) ≤ b) →
      Bstar*b+gain ≤ (FinLaw.uniform (Fin n)).avg (fun i =>
        N.linkPair A root (u i) (N.billPrice A F (u i) M m e I z (J+ε*b/T) T)) + rest →
      W.orbitWeight reg u hu G I δ*gain ≤ W.classMean reg u hu up G I δ root false +
        c*W.reserveMean reg u hu up G I δ + θ*W.exchangeMean reg u hu G I δ +
        W.orbitWeight reg u hu G I δ*rest + KJ*J

omit [NeZero n] in
theorem classFalse (r : S → ℕ) :
    W.classMean reg u hu up G I δ r false =
      W.orbitDrift reg u hu up G I δ (N.upperDrift A r) := by
  simp [classMean,motionAverage,FinLaw.avg,orbitDrift]

theorem shrinkRate {x : ℝ} (p : 0 < x) (E : Type*) [Fintype E] :
    ∃ y > (0:ℝ), ∀ s : Finset E, s.card*y ≤ x := by
  let a : ℝ := Fintype.card E + 1
  have ap : 0 < a := by unfold a; positivity
  refine ⟨x/a,div_pos p ap,?_⟩
  intro s
  have h : (s.card : ℝ) ≤ a :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_univ s)) (le_add_of_nonneg_right zero_le_one)
  exact (mul_le_mul_of_nonneg_right h (div_pos p ap).le).trans (by rw [mul_div_cancel₀ _ ap.ne'])

theorem relaxRate {c θ γ σ a b R X J fee K w gain cost : ℝ}
    (jp : 0 ≤ J) (rp : 0 ≤ R) (xp : 0 ≤ X) (cr : a*γ ≤ c) (cx : a*σ ≤ θ)
    (hj : b ≤ K)
    (pay : w*gain ≤ cost + a*γ*R + w*fee + b*J + a*(σ*X)) :
    w*gain ≤ cost + c*R + θ*X + w*fee + K*J := by
  linarith only [pay,mul_le_mul_of_nonneg_right cr rp,mul_le_mul_of_nonneg_right cx xp,
    mul_le_mul_of_nonneg_right hj jp]

end SpatialBarrier.Network.Selection

end


/-! ### TrialFamily (Part20) -/


section

open Real Set Filter Topology Equiv SpatialBarrier.FinLaw
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ} [NeZero n]
    {e : Fin n ≃ ↥F}
    {D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e)}
    {U : Set (S → ℝ)} {q L : S → ℝ} {y : N.highClasses A}
    {G : (Fin n → ℝ) → ℝ} {I : Finset (Fin n)}
    {H R A' P C E' B η L' : ℝ} {m : ℕ} {W Z₀ H₀ : ℝ}
    {d : D.Regular U} {c t γ O P₀ Hfee Bstar ε ε₀ a Bcorr KJ : ℝ}

def BranchEstimate (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (d : D.Regular U) (q L : S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n))
    (W Z₀ R H A' L' P C E' B c η t Hfee Bcorr a ε Bstar c₀ b KJ : ℝ)
    (m : ℕ) (y : N.highClasses A) (s Y Csrc Ksrc : ℝ) : Prop :=
    ∀ (u : Fin n → S → ℝ) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
      (T J δ : ℝ), Primary N A q L D.cap u W Z₀ T J →
      T ≤ s → Y*J ≤ T → 0 < δ →
      (∀ σ : Perm (Fin n), D.Prepared d (u ∘ σ) (fun j => hu (σ j)) (fun j => up (σ j))
        q L I T J R H A' L' P C E' B) →
      D.Nonexact d u hu up G I δ D.cap m T J H c η ε Bstar c₀ b KJ →
      N.ClassChoice A u J t Csrc (highRoot y)
        (fun flag => D.classMean d u hu up G I δ (highRoot y) flag +
          c*D.reserveMean d u hu up G I δ + η*D.exchangeMean d u hu G I δ +
          a*N.feeMean A F u D.cap m Hfee + Ksrc*J)
        (Bcorr*N.inletMean A F u D.cap m Hfee y)

theorem trialFamily {c₀ b : ℝ}
    (h : ∀ y : N.highClasses A, ∃ s Y Csrc Ksrc : ℝ, 0 < s ∧ 1 ≤ Y ∧ 0 ≤ Csrc ∧ 0 ≤ Ksrc ∧
      D.BranchEstimate d q L G I W Z₀ R H A' L' P C E' B c η t Hfee Bcorr a ε Bstar
        c₀ b KJ m y s Y Csrc Ksrc) :
    ∃ s Y Csrc Ksrc : ℝ, 0 < s ∧ 1 ≤ Y ∧ 0 ≤ Csrc ∧ 0 ≤ Ksrc ∧
      ∀ y : N.highClasses A, D.BranchEstimate d q L G I W Z₀ R H A' L' P C E' B c η t Hfee Bcorr
        a ε Bstar c₀ b KJ m y s Y Csrc Ksrc := by
  classical
  choose s Y C₁ K₁ sp yp cp kp choice using h
  obtain ⟨τ,tp,sz⟩ := Frame.commonSmall s sp
  have yp' (j) := zero_le_one.trans (yp j)
  refine ⟨τ,1+∑ j, Y j,∑ j, C₁ j,∑ j, K₁ j,tp,
    le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => yp' j),
    Finset.sum_nonneg (fun j _ => cp j),Finset.sum_nonneg (fun j _ => kp j),?_⟩
  intro y u hu up T J δ prim st jt dp prep v
  have le : Y y ≤ 1+∑ j, Y j := (Finset.single_le_sum (fun j _ => yp' j)
    (Finset.mem_univ y)).trans (le_add_of_nonneg_left zero_le_one)
  have p := choice y u hu up T J δ prim (st.trans (sz y).le)
    ((mul_le_mul_of_nonneg_right le prim.jp).trans jt) dp prep v
  exact p.mono prim.jp (Finset.single_le_sum (fun j _ => cp j) (Finset.mem_univ y))
    (fun _ => add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => kp j) (Finset.mem_univ y)) prim.jp))

end SpatialBarrier.Network.Selection

end


/-! ### EntryMarked (Part20) -/


section

open Real Filter Topology Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection
variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F} {ι : (Fin n → β) → Type*}
    [∀ i, Fintype (ι i)] (D : Selection N A F e ι)
    {M q : S → ℝ} {κ s : ℝ}
    {G : (Fin n → ℝ) → ℝ} {L X H Z : ℝ}


theorem markedSum (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (kp : 0 < κ) (mp : ∀ i, i ∉ A → 0 < M i)
    (I : Finset (Fin n)) (mark : ∀ i ∈ I, ∃ j ∈ (e i).val, N.Marked A j.val)
    {U : Set (S → ℝ)} (reg : D.Regular U) {W : ℝ} (wp : 1 ≤ W) :
    ∃ ε > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ {G : (Fin n → ℝ) → ℝ} {L X H ρ B s δ J : ℝ}
      {R : ℕ} {u : Fin n → S → ℝ},
      D.PlateauData U q M κ s G I L X H ρ W B R δ u →
      s ≤ ε → 0 ≤ J → (∀ i, N.dissipation (u i) q ≤ J) →
      ∀ l, ∑ i ∈ I, (D.raw l u).x i ≤ C*J := by
  classical
  choose a b ap bp v using fun i : I =>
    h.markedTotal (fam.1 _ (e i.val).property) (mark i.val i.property)
      (L := fun _ => κ) (fun _ _ => kp) mp
  obtain ⟨ε,ep,sm⟩ := Frame.commonSmall a ap
  have w := zero_le_one.trans wp
  refine ⟨ε,ep,∑ i, W*b i,Finset.sum_nonneg (fun i _ => mul_nonneg w (bp i)),?_⟩
  intro G L X H ρ B s δ J R u data ss jp paid l
  have hu : u ∈ region n U := interior_subset data.mem
  rw [← Finset.sum_attach,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  let k := i.val
  have t := data.box k
  have u₀ : u k (l k).val.val ≤ b i*J :=
    (memberTotal t.pos (e k) _ (l k).property).trans
      ((v i _ t.pos t.lower (fun j _ => t.upper j)
        (fun j hj => (t.point j hj).trans (ss.trans (sm i).le))).trans
          (mul_le_mul_of_nonneg_left (paid k) (bp i)))
  change u k (l k).val.val / D.prob k (u k) (l k) ≤ _
  rw [div_le_iff₀ (reg.share k _ (hu k) _).1,mul_assoc W (b i),mul_right_comm]
  exact u₀.trans (le_mul_of_one_le_left (mul_nonneg (bp i) jp) (data.floor k (l k)))

end SpatialBarrier.Network.Selection

end


/-! ### CapableClass (Part20) -/


section

open Relation
namespace SpatialBarrier.Network
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {q : S → ℝ}

theorem Balanced.capableClass (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (k : F) (i : N.capableRow A F k) (free : ¬ N.Marked A i.val) :
    ∃ C : N.highClasses A, unitCount i.val ∈ N.linkage A (highRoot C) := by
  classical
  have m := (Finset.mem_filter.mp i.property).1
  obtain ⟨j,b,path⟩ := (Finset.mem_filter.mp i.property).2
  by_contra! no
  apply h.noUnary fam k m b (routeTransfer path) free
  suffices ∀ v, ReflTransGen (N.route A (donors A F)) i.val v →
      ReflTransGen (fun x y => projectedArrow N.src N.dst (projection A)
        (unitCount x) (unitCount y)) i.val v from this _ path
  intro v t
  induction t with
  | refl => exact .refl
  | @tail a v _ edge ih =>
    rcases edge with rfl|⟨_,e,u,w⟩
    · exact ih
    have l : N.linked A (unitCount i.val) (unitCount a) := by
      clear * - ih
      induction ih with
      | refl => exact .refl
      | tail _ e p => exact p.tail e
    have z : ¬ 2 ≤ ∑ x ∈ A, projection A (N.dst e) x := by
      intro hi
      have r := h.linkSymm (show N.linked A (unitCount i.val) (projection A (N.dst e)) from
        l.tail ⟨e,u,rfl⟩)
      have a₀ : N.linked A (projection A (N.dst e)) (projection A (N.src e)) :=
        h.linkSymm (.single ⟨e,rfl,rfl⟩)
      obtain ⟨f,p,t⟩ : ∃ f, 2 ≤ ∑ x ∈ A, N.src f x ∧
          projection A (N.src f) = projection A (N.dst e) := by
        by_cases eq : projection A (N.src e) = projection A (N.dst e)
        · exact ⟨e,by rwa [← projectedDegree A,eq],eq⟩
        cases ReflTransGen.cases_head a₀ with
        | inl q => exact (eq q.symm).elim
        | inr q =>
          obtain ⟨y,⟨f,z,_⟩,_⟩ := q
          exact ⟨f,by rwa [← projectedDegree A,z],z⟩
      let C : N.highClasses A := ⟨N.linkage A (projection A (N.src f)),
        Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,rfl⟩⟩
      apply no C
      rw [show N.linkage A (highRoot C) = N.linkage A (projection A (N.src f)) from
        (highWitness C).choose_spec.2.2,t]
      exact memLinkage.mpr r
    exact ih.tail ⟨e,u,lowUnit (fun x m => by simp [projection,m]) z w⟩

end SpatialBarrier.Network

end


/-! ### CleanClass (Part20) -/


section

namespace SpatialBarrier.Network
variable {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {q : S → ℝ}
    {n : ℕ} {e : Fin n ≃ ↥F} {I : Finset (Fin n)} {T : Finset ↥(N.highClasses A)}

theorem cleanClass (fam : terminalFamily (departureSupport (N.departure A)) F)
    (cut : ∀ t, touches A (N.src t) ↔ touches A (N.dst t))
    (mark : ∀ k : F, (∃ j ∈ k.val, N.Marked A j.val) ↔ e.symm k ∈ I)
    (free : ∀ c ∈ T, ∀ x, N.linked A (highRoot c) x → 2 ≤ ∑ i ∈ A, x i →
      ∀ j, 0 < x j → ¬ N.Marked A j)
    (k : Fin n) (i : N.capableRow A F (e k)) (hit : captured T i.val) : k ∉ I := by
  classical
  obtain ⟨C,b,w⟩ := hit
  obtain ⟨j,t,path⟩ := (Finset.mem_filter.mp i.property).2
  intro m
  obtain ⟨z,d,h⟩ := (mark (e k)).mpr (by simpa using! m)
  exact (memLinkage.mp w).unmarked cut (free C b) (h.predecessor ((routeTransfer path).trans
    (terminalTransfer (fam.1 _ (e k).property) j z t d)))

theorem Balanced.outsideClass (h : N.Balanced q)
    (fam : terminalFamily (departureSupport (N.departure A)) F)
    (u : Fin n → S → ℝ) (B : ℝ)
    (small : ∀ i ∈ A, N.Marked A i → ∀ k, u k i ≤ B)
    (low : ∀ C ∉ T, ∀ i ∈ A, unitCount i ∈ N.linkage A (highRoot C) → ∀ k, u k i ≤ B)
    (k : Fin n) (i : N.capableRow A F (e k)) (miss : ¬captured T i.val) : u k i.val ≤ B := by
  classical
  have b := (Finset.mem_filter.mp (Finset.mem_filter.mp i.property).1).1
  by_cases m : N.Marked A i.val
  · exact small i.val b m k
  obtain ⟨C,t⟩ := h.capableClass fam _ i m
  exact low C (fun j => miss ⟨C,j,t⟩) i.val b t k

end SpatialBarrier.Network

end


/-! ### ResidentAxis (Part20) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)
    (k : Fin n) (l : ∀ i, ↥(e i).val)
    {U : Set (S → ℝ)}

noncomputable def yieldAxis (i : S) :=
  fderiv ℝ (fun y => N.faceYield A F y D.cap D.level i (e k)) (u k) (N.field (u k))

theorem residentAxis (d : D.Regular U) (hu : ∀ i, u i ∈ U)
    (slot : ∀ a j, (D.T a).slot j = j.1) (donor : ∀ a j, D.donor a j = j.2.val)
    (a : Fin n → β) (j : PatchColumns N A F e) :
    (Entry.flow D l 1 u (Pi.single k (N.field (u k)))).w a j =
      if j.1 = k then D.yieldAxis u k j.2.val else 0 := by
  let v := (Pi.single k (N.field (u k)) : Fin n → S → ℝ)
  let f := fun y => N.faceYield A F y D.cap D.level j.2.val (e j.1)
  have b : DifferentiableAt ℝ f (u j.1) :=
    (contDiffAt_pi.mp (contDiffAt_pi.mp (d.motion _ (hu j.1)) j.2.val) (e j.1)).differentiableAt
      (by simp)
  have h : (fun x => (D.raw l x).w a j) = fun x => f (x j.1) := by
    funext x
    simp only [raw,slot,donor,f]
  have t := (contDiffAt_pi.mp ((d.smooth l hu).weight a) j).differentiableAt one_ne_zero
  rw [h] at t
  change fderiv ℝ (fun x => (D.raw l x).w a j) u v = _
  rw [h,(along u v t).unique (along (u j.1) (v j.1) b)]
  by_cases y : j.1 = k
  · subst k
    simp [v,f,yieldAxis]
  simp [v,y]

end SpatialBarrier.Network.Selection

end


/-! ### ResidentLinear (Part20) -/


section

open Real MeasureTheory SpatialBarrier.Frame
namespace SpatialBarrier.Network

variable {ι : Type*} [Fintype ι] {n : ℕ} {t L D H M : ℝ} {G : (Fin n → ℝ) → ℝ}

theorem residentLinear (P : ScaleData n ι) (g : ValidPrice G L D H M)
    (I : Finset (Fin n)) (k : Fin n) (tp : 0 < t) (tu : 2*t ≤ 1) (late : 1 ≤ -log t)
    (wp : ∀ i, 0 < P.w i) (short : P.x k ≤ t)
    (d : ι → ℝ) (live : ∀ i, d i ≠ 0 → P.slot i = k ∧ k ∉ I ∧ P.b i ≤ P.K i*P.x k*t) :
    P.freeDrift G I t P.x P.b P.w d =
      (∑ i, d i*P.b i)*unshiftedBase P G I k t := by
  have dp := Finset.sum_nonneg (s := Finset.univ) fun i _ => abs_nonneg (d i)
  rw [(P.freeDriftEq I g tp tu late dp _ _ wp (fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (d j)) (Finset.mem_univ i))).2]
  have bonus : P.bonusMove I t d = 0 := by
    refine Finset.sum_eq_zero fun i h => ?_
    have z : d i = 0 := by
      by_contra ne
      exact (live i ne).2.1 ((live i ne).1 ▸ (Finset.mem_filter.mp h).2)
    rw [z,zero_mul]
  rw [ScaleData.weightSlope,bonus,add_zero]
  by_cases b : k ∈ I
  · have z : d = 0 := funext fun i => Classical.byContradiction fun ne => (live i ne).2.1 b
    simp [z,ScaleData.velocityMean,ScaleData.liveVelocity]
  rw [unshiftedBase,ite_eq_right b,mul_zero,add_zero,ScaleData.velocityMean,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [doubleSupport] with r hr
  have y := (windowScale tp hr (mem_of_mem_nhds (bandMem tp))).1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases a : d i = 0
  · simp [a]
  obtain ⟨s,_,v⟩ := live i a
  have c : P.b i ≤ P.K i*P.x (P.slot i)*(r*t) := by
    rw [s]
    exact v.trans (mul_le_mul_of_nonneg_left y.le (mul_nonneg (P.kp _) (P.pos _).le))
  have h := c.trans (shortBelow P i (tp.trans y) (by rw [s]; exact short.trans y.le)).le
  have z : P.j (r*t) i = 0 := by
    simp [ScaleData.j,jumpSize,shortCap,fullCap,min_eq_left h,min_eq_left c]
  have w : P.short (r*t) i = P.b i := by
    simp [ScaleData.short,shortCap,fullCap,min_eq_left h,min_eq_left c]
  rw [mul_assoc]
  apply congrArg (d i * ·)
  rw [ScaleData.shifted,ScaleData.meanPrice,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with m
  simp only [ScaleData.weightField,z,w,s,scaleGain,stepPoint,zero_smul,add_zero,sub_self,
    mul_zero,zero_mul,zero_add]
  rfl

end SpatialBarrier.Network

end


/-! ### LargeMotion (Part20) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)
    (k : Fin n) (l : ∀ i, ↥(e i).val)
    {U : Set (S → ℝ)}


variable {L X H M : ℝ}
noncomputable def largeAxis (T : Finset ↥(N.highClasses A)) (j : PatchColumns N A F e) : ℝ := by
  classical
  exact if j.1 = k ∧ captured T j.2.val then D.yieldAxis u k j.2.val else 0

noncomputable def largeMotion (T : Finset ↥(N.highClasses A)) : ℝ := by
  classical
  exact ∑ i : N.capableRow A F (e k), if captured T i.val then
    u k i.val*D.yieldAxis u k i.val else 0

omit [Fintype β] in
theorem largeTotal (T : Finset ↥(N.highClasses A))
    (slot : ∀ a j, (D.T a).slot j = j.1) (donor : ∀ a j, D.donor a j = j.2.val)
    (a : Fin n → β) :
    (∑ j, D.largeAxis u k T j*(D.raw l u).b a j) = D.largeMotion u k T := by
  classical
  rw [Fintype.sum_sigma,Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [largeAxis,raw,slot,donor,true_and]
    split <;> simp [mul_comm]
  · intro y _ ne
    simp [largeAxis,ne]
  simp

theorem largeDrift (T : Finset ↥(N.highClasses A))
    (slot : ∀ a j, (D.T a).slot j = j.1) (donor : ∀ a j, D.donor a j = j.2.val)
    (g : ValidPrice G L X H M) (h : Active D.T G I (D.raw l u))
    (off : ∀ a (j : PatchColumns N A F e), captured T j.2.val →
      (D.raw l u).b a j ≤ ((D.raw l u).atPoint D.T h.pos a).initialCap (D.raw l u).total j)
    (clean : ∀ j : N.capableRow A F (e k), captured T j.val → k ∉ I) :
    outerWeight δ ((D.raw l u).mean D.T G I) * (∑ a, (D.raw l u).p a *
      (D.T a).freeDrift G I (D.raw l u).total (D.raw l u).x ((D.raw l u).b a)
        ((D.raw l u).w a) (D.largeAxis u k T)) =
      D.rawPrice u k l G I δ h.pos * D.largeMotion u k T := by
  classical
  rw [rawPrice,mul_assoc,Finset.sum_mul]
  refine congrArg (outerWeight δ ((D.raw l u).mean D.T G I) * ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [mul_assoc]
  refine congrArg ((D.raw l u).p a * ·) ?_
  let P := (D.raw l u).atPoint D.T h.pos a
  have short : P.x k ≤ (D.raw l u).total := Finset.single_le_sum
    (f := (D.raw l u).x) (fun j _ => (h.pos.xp j).le) (Finset.mem_univ k)
  change P.freeDrift G I _ P.x P.b P.w _ = _
  rw [residentLinear P g I k h.tp h.small.le h.late.le (h.pos.wp a) short]
  · exact (congrArg (· * unshiftedBase P G I k (D.raw l u).total)
      (D.largeTotal u k l T slot donor a)).trans (mul_comm _ _)
  rintro ⟨i,j⟩ nz
  have b : i = k ∧ captured T j.val := by
    by_contra ne
    exact nz (ite_eq_right ne)
  obtain ⟨rfl,c⟩ := b
  have e' : P.slot ⟨i,j⟩ = i := slot _ _
  refine ⟨e',clean j c,?_⟩
  rw [mul_right_comm _ (P.x i)]
  have z := off a ⟨i,j⟩ c
  change P.b _ ≤ P.K _ * _ * P.x (P.slot ⟨i,j⟩) at z
  rwa [e'] at z

end SpatialBarrier.Network.Selection

end


/-! ### LinkMotionSum (Part20) -/


section

open MeasureTheory
open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)
    (k : Fin n) (l : ∀ i, ↥(e i).val)
    {U : Set (S → ℝ)}



omit [Fintype β] in
theorem linkMotionSum {q : S → ℝ} {Y : A → F → ℕ} (h : N.Balanced q)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun x (j : F) => x ∈ j.val) a (Y a))
    (up : ∀ i, 0 < u k i) (ub : ∀ i, i ∉ A → u k i < D.cap i)
    (T : Finset ↥(N.highClasses A)) :
    D.largeMotion u k T = ∑ C ∈ T, N.linkMotion A F D.cap D.level (highRoot C) (u k) (e k) := by
  classical
  simp only [linkMotion,N.yieldMotionCapable c (fun i _ => up i) ub]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [ite_mul,zero_mul]
  exact (h.captureOnce T i.val _).symm

theorem rowMotion (d : D.Regular U) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)
    (T : Finset ↥(N.highClasses A))
    (clean : ∀ j : N.capableRow A F (e k), captured T j.val → k ∉ I) :
    D.rawPrice u k l G I δ (d.positive l hu up)*D.largeMotion u k T =
      D.rowCount d u hu up k l G I δ * D.largeMotion u k T := by
  classical
  by_cases b : k ∈ I
  · have a : D.largeMotion u k T = 0 := by
      exact Finset.sum_eq_zero fun i _ => ite_eq_right (fun w => clean i w b)
    simp [a]
  rw [rawPrice,Finset.mul_sum]
  refine congrArg (· * _) (Finset.sum_congr rfl fun i _ => ?_)
  rw [unshiftedBase,ite_eq_right b,mul_zero,add_zero]
  simp only [samplePrice,integral_const_mul]
  rw [mul_left_comm]
  rfl

end SpatialBarrier.Network.Selection

end


/-! ### LinkLedger (Part20) -/


section

open MeasureTheory
open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)
    (k : Fin n) (l : ∀ i, ↥(e i).val)
    {U : Set (S → ℝ)}




variable (d : D.Regular U) (hu : ∀ i, u i ∈ U) (up : ∀ i j, 0 < u i j)

noncomputable def classWork (C : N.highClasses A) (full : Bool) : ℝ :=
  D.slotDrift u G I δ k l (d.positive l hu up)
    (if full then N.linkDrift A (highRoot C) (u k) else N.upperDrift A (highRoot C) (u k)) +
  D.rowCount d u hu up k l G I δ *
    (if full then N.linkMotion A F D.cap D.level (highRoot C) (u k) (e k) else 0)

theorem linkLedger {q : S → ℝ} {Y : A → F → ℕ} (h : N.Balanced q)
    (c : ∀ a, Completion (donorSteps (N.departure A) F)
      (fun x (j : F) => x ∈ j.val) a (Y a))
    (ub : ∀ i, i ∉ A → u k i < D.cap i)
    (T : Finset ↥(N.highClasses A))
    (clean : ∀ j : N.capableRow A F (e k), captured T j.val → k ∉ I) :
    D.slotDrift u G I δ k l (d.positive l hu up) (N.signedPart A T (u k)) +
    D.rawPrice u k l G I δ (d.positive l hu up)*D.largeMotion u k T =
    ∑ C, D.classWork u G I δ k l d hu up C (decide (C ∈ T)) := by
  classical
  rw [D.rowMotion u G I δ k l d hu up T clean,D.linkMotionSum u k h c (up k) ub T]
  simp only [classWork,decide_eq_true_eq,Finset.sum_add_distrib,← Finset.mul_sum]
  congr 1
  · rw [← D.slotDrift_sum]
    congr 1
    funext i
    simp only [signedPart,ite_apply]
  · rw [← Finset.sum_filter,show Finset.univ.filter (· ∈ T) = T by ext; simp]

end SpatialBarrier.Network.Selection

end


/-! ### EntryGain (Part20) -/


section

open Real Set Filter Topology MeasureTheory
open SpatialBarrier.Frame
namespace SpatialBarrier.Entry

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} {L D H M : ℝ}
  {B b K a P t : ℝ}

noncomputable def gainSize (B K P L D : ℝ) :=
  (P+K)*D/P*(1+4*B) + (1+4*B)*(L+4) + (P+K)*D*2

theorem tinyCap (bp : 0 < b) (big : 0 ≤ B) (ap : 0 < a) (au : a ≤ 2*t) :
    fullCap B b a ≤ (1+4*B)*(min (√b) t)^2 := by
  rcases le_total (√b) t with e|e
  · rw [min_eq_left e,sq_sqrt bp.le]
    exact (min_le_left _ _).trans (le_mul_of_one_le_left bp.le (by linarith))
  rw [min_eq_right e]
  exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ap.le au 2)
    big).trans (by nlinarith only [sq_nonneg t]))

theorem tinyGain (g : ValidPrice G L D H M)
    (p : x ∈ positiveCone (Fin n)) (i : Fin n) {y : ℝ}
    (tp : 0 < t) (tu : t ≤ 1) (late : 1 ≤ -log t)
    (ap : 0 < a) (au : a ≤ 2*t) (bp : 0 < b) (big : 0 ≤ B)
    (kp : 0 ≤ K) (yp : 0 ≤ y) (le : y ≤ x i) (pp : 0 < P) :
    scaleGain G x i (jumpSize B b K y P a) (P*a) (shortCap B b K y a) 0 ∈
      Icc 0 (gainSize B K P L D * √b * (t*(-log t))) := by
  let τ := min (√b) t
  have rp : 0 < τ := lt_min (sqrt_pos.mpr bp) tp
  have rb : τ ≤ √b := min_le_left _ _
  have rt : τ ≤ t := min_le_right _ _
  have lp := g.lp
  have dp := g.dp
  have l : 0 ≤ -log t := zero_le_one.trans late
  have hp : 0 ≤ shortCap B b K y a := by unfold shortCap fullCap; positivity
  have jp : 0 ≤ jumpSize B b K y P a :=
    div_nonneg (sub_nonneg.mpr (min_le_left _ _)) (mul_pos pp ap).le
  have dm := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right kp : P ≤ P+K) ap.le
  have hm : shortCap B b K y a ≤ (P+K)*a*x i := by
    apply (min_le_right _ _).trans
    have h := mul_le_mul (le_add_of_nonneg_left pp.le : K ≤ P+K) le yp (by positivity)
    exact (mul_le_mul_of_nonneg_right h ap.le).trans_eq (by ring)
  have bal : shortCap B b K y a + P*a*jumpSize B b K y P a = fullCap B b a := by
    rw [jumpSize,mul_div_cancel₀ _ (mul_pos pp ap).ne']
    ring
  have w := weightGain g.support p i g.smooth (fun v hv => (g.ray.2 v hv).2)
    jp (mul_pos pp ap).le dm hp hm bal rp (rt.trans tu)
  have u : fullCap B b a ≤ (1+4*B)*τ^2 := tinyCap bp big ap au
  have z : τ ≤ t*(-log t) := rt.trans (le_mul_of_one_le_right tp.le late)
  have uu : fullCap B b a ≤ (1+4*B)*(√b * (t*(-log t))) :=
    u.trans (mul_le_mul_of_nonneg_left ((sq τ).trans_le (mul_le_mul rb z rp.le
      (sqrt_nonneg _))) (by positivity))
  have x₁ := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hp).trans_eq bal |>.trans uu)
    (by positivity : 0 ≤ (P+K)*D/P)
  have x₂ : τ * (L+2-log τ) ≤ (L+4)*(t*(-log t)) := by
    linarith only [shareLog rp rt late,mul_le_mul_of_nonneg_left z (show 0 ≤ L+2 by positivity)]
  have x₃ := mul_le_mul rb x₂ (mul_nonneg rp.le (by linarith [log_nonpos rp.le (rt.trans tu)]))
    (sqrt_nonneg _)
  have x₄ := mul_le_mul_of_nonneg_right u (show 0 ≤ L+2-log τ by
    linarith [log_nonpos rp.le (rt.trans tu)])
  have x₅ := mul_le_mul (au.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right tp.le late) (by norm_num))) rb rp.le (by positivity)
  refine ⟨w.1,w.2.trans ?_⟩
  have eq : (P+K)*D/P*(P*a*jumpSize B b K y P a) =
      (P+K)*a*(D*jumpSize B b K y P a) := by field_simp
  rw [eq] at x₁
  unfold gainSize
  linarith only [x₁,x₄,mul_le_mul_of_nonneg_left x₃ (show 0 ≤ 1+4*B by positivity),
    mul_le_mul_of_nonneg_left x₅ (show 0 ≤ (P+K)*D by positivity)]

end SpatialBarrier.Entry

end


/-! ### EntrySmallGain (Part20) -/


section

open Real Set Filter Topology MeasureTheory
open SpatialBarrier.Frame
namespace SpatialBarrier.Entry

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D H M V d a t : ℝ}
  {ι : Type*} [Fintype ι] (S : ScaleData n ι)

noncomputable def smallBudget (L D V : ℝ) :=
  (∑ i, V*|gainSize (S.B i) (S.K i) (S.P i) L D|) +
  (∑ i, V*(4*(1+4*S.B i)))

theorem smallCoefficient (g : ValidPrice G L D H M)
    (tp : 0 < t) (tu : t ≤ 1) (late : 1 ≤ -log t)
    (ap : 0 < a) (au : a ≤ 2*t) (i : ι) (bp : 0 < S.b i) :
    |S.coefficient G a i| ≤ |gainSize (S.B i) (S.K i) (S.P i) L D| *
      √(S.b i) * (t*(-log t)) := by
  let F := fun m => scaleGain G (S.cloud a S.x S.b m) (S.slot i) (S.j a i) (S.P i*a)
    (S.short a i) 0
  have l : 0 ≤ -log t := zero_le_one.trans late
  have z (m) : |F m| ≤ |gainSize (S.B i) (S.K i) (S.P i) L D| * √(S.b i) * (t*(-log t)) := by
    have h := S.cloudPos ap S.pos S.bp m
    have u := tinyGain g h.2 (S.slot i) tp tu late ap au bp ((S.kp i).trans (S.big i).le)
      (S.kp i) (S.pos _).le (h.1 _) (S.pp i)
    exact (abs_of_nonneg u.1).trans_le (u.2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (sqrt_nonneg _))
        (mul_nonneg tp.le l)))
  rw [← Real.norm_eq_abs]
  unfold ScaleData.coefficient
  refine le_trans (norm_integral_le_of_norm_le_const
    (C := |gainSize (S.B i) (S.K i) (S.P i) L D| * √(S.b i) * (t*(-log t))) ?_) (by simp)
  exact Eventually.of_forall fun m => by rw [Real.norm_eq_abs]; exact z m

theorem smallBonus {B b : ℝ} (tp : 0 < t) (late : 1 ≤ -log t) (bp : 0 < b) (big : 0 ≤ B) :
    |bonusCredit B b t| ≤ 4*(1+4*B) * √b * (t*(-log t)) := by
  have l : 0 ≤ -log t := zero_le_one.trans late
  have q : |capAverage doubleLaw B b t| ≤ (1+4*B)*(√b*t) := by
    unfold capAverage
    rw [← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_of_norm_le_const (C := (1+4*B)*(√b*t)) ?_) (by simp)
    filter_upwards [doubleSupport] with r hr
    have ap : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
    have a := windowScale tp hr (mem_of_mem_nhds (bandMem tp))
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold fullCap; positivity : 0 ≤ fullCap B b (r*t))]
    refine (tinyCap bp big (tp.trans a.1) a.2.le).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (min_le_left _ _) (min_le_right _ _)
      (by positivity) (sqrt_nonneg _)) (by positivity)
  rw [bonusCredit,abs_mul,abs_of_nonneg (show 0 ≤ 4*(-log t) by positivity)]
  exact (mul_le_mul_of_nonneg_left q (by positivity)).trans_eq (by ring)

end SpatialBarrier.Entry

end


/-! ### EntrySmallWeight (Part20) -/


section

open Real Set Filter Topology MeasureTheory
open SpatialBarrier.Frame
namespace SpatialBarrier.Entry

variable {n : ℕ} {G : (Fin n → ℝ) → ℝ} {L D H M V d a t : ℝ}
  {ι : Type*} [Fintype ι] (S : ScaleData n ι)


theorem smallPiece {v x C z : ℝ} (tp : 0 < t) (late : 1 ≤ -log t)
    (vp : 0 ≤ V) (zp : 0 ≤ z) (cp : 0 ≤ C) (b : ℝ)
    (bound : |x| ≤ C * √b * (t*(-log t))) (u : |v| ≤ V*z)
    (cut : v ≠ 0 → b ≤ d) :
    |v*x| ≤ V*C*(√d*z)*(t*(-log t)) := by
  have l := zero_le_one.trans late
  by_cases w : v = 0
  · rw [w,zero_mul,abs_zero]
    positivity
  rw [abs_mul]
  refine (mul_le_mul u (bound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (cut w)) cp) (by positivity))) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem smallWeight (g : ValidPrice G L D H M) (I : Finset (Fin n))
    (tp : 0 < t) (tu : 2*t ≤ 1) (late : 1 ≤ -log t) (bp : ∀ i, 0 < S.b i)
    {z : ℝ} (vp : 0 ≤ V) (zp : 0 ≤ z) (w : ι → ℝ)
    (bd : ∀ i, |w i| ≤ V*z) (cut : ∀ i, w i ≠ 0 → S.b i ≤ d) :
    |S.weightSlope G I t S.w w| ≤ smallBudget S L D V*(√d*z)*(t*(-log t)) := by
  have l := zero_le_one.trans late
  have big (i) : 0 ≤ S.B i := (S.kp i).trans (S.big i).le
  unfold ScaleData.weightSlope smallBudget
  rw [add_mul,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Real.norm_eq_abs,ScaleData.velocityMean]
    let C := (∑ i, V*|gainSize (S.B i) (S.K i) (S.P i) L D|)*(√d*z)*(t*(-log t))
    refine le_trans (norm_integral_le_of_norm_le_const (C := C) ?_) (by simp [C])
    filter_upwards [doubleSupport] with r hr
    have a := windowScale tp hr (mem_of_mem_nhds (bandMem tp))
    rw [Real.norm_eq_abs,ScaleData.liveVelocity]
    unfold C
    rw [Finset.sum_mul,Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact smallPiece tp late vp zp (abs_nonneg _) (S.b i)
      (smallCoefficient S g tp (by linarith) late (tp.trans a.1) a.2.le i (bp i)) (bd i) (cut i)
  rw [Finset.sum_mul,Finset.sum_mul]
  unfold ScaleData.bonusMove
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun _ _ _ => abs_nonneg _)).trans (Finset.sum_le_sum fun i _ => ?_))
  exact smallPiece tp late vp zp (by have := big i; positivity) (S.b i)
    (smallBonus tp late (bp i) (big i)) (bd i) (cut i)

end SpatialBarrier.Entry

end


/-! ### EntrySmallResident (Part20) -/


section

open Real Filter Topology Set
open SpatialBarrier.Frame SpatialBarrier.Frame.Profile
namespace SpatialBarrier.Entry

variable {n : ℕ} {J : Type*} [Fintype J] {ι : J → Type*} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] {D : ∀ i, ScaleData n (ι i)}
    {G : (Fin n → ℝ) → ℝ} {L D₀ H M δ : ℝ} {I : Finset (Fin n)}
    {P : Profile n ι}


namespace Active
variable (h : Active D G I P)

include h


omit [∀ i, DecidableEq (ι i)] in
theorem weightShort (g : ValidPrice G L D₀ H M) (i : J) {V d z : ℝ}
    (vp : 0 ≤ V) (zp : 0 ≤ z)
    (w : ι i → ℝ) (bd : ∀ j, |w j| ≤ V*z)
    (cut : ∀ j, w j ≠ 0 → P.b i j ≤ d) :
    |(D i).freeDrift G I P.total P.x (P.b i) (P.w i) w| ≤
      |smallBudget (D i) L D₀ V| * (√d*z) * (P.total*(-log P.total)) := by
  let A := P.atPoint D h.pos i
  have a := (A.freeDriftEq I g h.tp h.small.le h.late.le (mul_nonneg vp zp) (P.w i) w (h.pos.wp i) bd).2
  change |A.freeDrift G I P.total A.x A.b (P.w i) w| ≤ _
  rw [a]
  exact (smallWeight A g I h.tp h.small.le h.late.le (h.pos.bp i) vp zp w bd cut).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
      (mul_nonneg (sqrt_nonneg _) zp)) (mul_nonneg h.tp.le (zero_le_one.trans h.late.le)))

theorem weightSmall (g : ValidPrice G L D₀ H M)
    (hp : 0 ≤ H) (kp : ∀ i j, 0 < (D i).K j)
    (b : ProfileBounds D P)
    (s : ∀ i, (D i).Threshold G I L D₀ H P.total)
    (k : Fin n) (dp : 0 < δ) {V d z : ℝ} (vp : 0 ≤ V) (zp : 0 ≤ z)
    (w : ∀ i, ι i → ℝ) (bd : ∀ i j, |w i j| ≤ V*z)
    (cut : ∀ i j, w i j ≠ 0 → P.b i j ≤ d) :
    |outerWeight δ (P.mean D G I) * ∑ i, P.p i *
      (D i).freeDrift G I P.total P.x (P.b i) (P.w i) (w i)| ≤
      (∑ i, 2*|smallBudget (D i) L D₀ V|)*(√d*z) := by
  have a := (outerBounds dp h.value).1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have u := (Finset.single_le_sum (fun j _ => b.prob j) (Finset.mem_univ i)).trans_eq b.mass
  rw [abs_mul,abs_of_pos a,abs_mul,abs_of_nonneg (b.prob i)]
  refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) u).trans
    (h.weightShort g i vp zp _ (bd i) (cut i))) a.le).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left (h.outerCap g hp kp b s k dp)
    (mul_nonneg (abs_nonneg (smallBudget (D i) L D₀ V)) (mul_nonneg (sqrt_nonneg d) zp))]

end Active
end SpatialBarrier.Entry

end


/-! ### ResidentSplit (Part20) -/


section

open Real Set SpatialBarrier.Frame SpatialBarrier.Entry
namespace SpatialBarrier.Network.Selection

variable {S E β : Type*} [Fintype S] [Fintype E] [DecidableEq S] [Fintype β]
    {N : Network S E} {A : Finset S} {F : Finset (Finset A)} {n : ℕ}
    {e : Fin n ≃ ↥F}
    (D : Selection N A F e (fun _ : Fin n → β => PatchColumns N A F e))
    (u : Fin n → S → ℝ) (G : (Fin n → ℝ) → ℝ) (I : Finset (Fin n)) (δ : ℝ)
    (k : Fin n) (l : ∀ i, ↥(e i).val)
    {U : Set (S → ℝ)}


variable {L X H M : ℝ}

theorem residentSplit (T : Finset ↥(N.highClasses A))
    (d : D.Regular U) (hu : ∀ i, u i ∈ U)
    (slot : ∀ a j, (D.T a).slot j = j.1) (donor : ∀ a j, D.donor a j = j.2.val)
    (g : ValidPrice G L X H M) (h : Active D.T G I (D.raw l u))
    (off : ∀ a (j : PatchColumns N A F e), captured T j.2.val →
      (D.raw l u).b a j ≤ ((D.raw l u).atPoint D.T h.pos a).initialCap (D.raw l u).total j)
    (clean : ∀ j : N.capableRow A F (e k), captured T j.val → k ∉ I)
    (hp : 0 ≤ H) (kp : ∀ i j, 0 < (D.T i).K j)
    (b : ProfileBounds D.T (D.raw l u))
    (s : ∀ i, (D.T i).Threshold G I L X H (D.raw l u).total)
    (dp : 0 < δ) {V C J : ℝ} (vp : 0 ≤ V) (cp : 0 ≤ C) (jp : 0 ≤ J)
    (bd : ∀ i j, |(Entry.flow D l 1 u (Pi.single k (N.field (u k)))).w i j| ≤ V*√J)
    (small : ∀ j : N.capableRow A F (e k), ¬ captured T j.val → u k j.val ≤ C*J) :
    |D.slotResident u G I δ k l - D.rawPrice u k l G I δ h.pos * D.largeMotion u k T| ≤
      (∑ i, 2*|smallBudget (D.T i) L X V|)*√C*J := by
  classical
  let v := (Entry.flow D l 1 u (Pi.single k (N.field (u k)))).w
  let w := fun a => v a - D.largeAxis u k T
  have eq (a j) : w a j = if captured T j.2.val then 0 else v a j := by
    simp only [w,Pi.sub_apply,largeAxis,v,D.residentAxis u k l d hu slot donor]
    by_cases m : j.1 = k <;> by_cases t : captured T j.2.val <;> simp [m,t]
  have cap (a j) : |w a j| ≤ V*√J := by
    rw [eq]
    split
    · simp only [abs_zero]
      positivity
    exact bd a j
  have cost (a j) (nz : w a j ≠ 0) : (D.raw l u).b a j ≤ C*J := by
    rw [eq] at nz
    by_cases t : captured T j.2.val
    · exact (nz (ite_eq_left t)).elim
    rw [ite_eq_right t] at nz
    have y : j.1 = k := by
      by_contra ne
      exact nz ((D.residentAxis u k l d hu slot donor a j).trans (ite_eq_right ne))
    obtain ⟨i,j⟩ := j
    change i = k at y
    subst i
    change u ((D.T a).slot ⟨k,j⟩) (D.donor a ⟨k,j⟩) ≤ _
    rw [slot,donor]
    exact small j t
  have z := h.weightSmall g hp kp b s k dp vp (sqrt_nonneg J) w cap cost
  rw [sqrt_mul cp,mul_assoc (√C), mul_self_sqrt jp,← mul_assoc] at z
  rw [← D.largeDrift u G I δ k l T slot donor g h off clean,slotResident,← mul_sub,
    ← Finset.sum_sub_distrib]
  refine le_trans (le_of_eq ?_) z
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨f,t⟩ := h.weightLinear g i
  rw [← mul_sub,t,t,t,← map_sub]

end SpatialBarrier.Network.Selection

end

