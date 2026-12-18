module

public import SpatialRelaxation.NeumannProjected

@[expose] public section
open MeasureTheory Set Filter Topology
namespace SpatialRDAttractor.Entry
variable {n : ℕ} {U : Set (Fin n → ℝ)}
    {S E : Type*} [Fintype S] [Fintype E] {N : Network S E}
    {q d : S → ℝ} {lo hi B μ : ℝ} {f : SpatialFlow S n}

theorem ModePath.equation (y : ModePath S) (N : Network S E)
    (q d : S → ℝ) (μ : ℝ) :
    ∀ᵐ t : ℝ, 0 < t → ∀ i, HasDerivAt (fun s => y.value s i)
      (blockAction N q d μ (y.value t) i + y.forcing N q d μ i t) t := by
  have a (m : ℕ) (i : S) := (y.loc i ((m:ℝ)+1) (by positivity)).ae_hasDerivAt_integral
  filter_upwards [ae_all_iff.mpr (fun m => ae_all_iff.mpr (a m))] with t ht tp i
  obtain ⟨m,hm⟩ := exists_nat_gt t
  have mem : t ∈ uIcc (0:ℝ) ((m:ℝ)+1) := by
    rw [uIcc_of_le (by positivity)]
    exact ⟨tp.le,by linarith⟩
  unfold forcing
  rw [add_sub_cancel]
  exact (ht m i mem 0 (by simp)).const_add (y.start i)

theorem ModePath.forcing_local (y : ModePath S) (N : Network S E)
    (q d : S → ℝ) (μ : ℝ) (i : S) {T : ℝ} (ht : 0 < T) :
    IntervalIntegrable (y.forcing N q d μ i) volume 0 T := by
  have c (k) : ContinuousOn (fun t => y.value t k) (uIcc 0 T) := (y.ac k T ht).continuousOn
  have e : ContinuousOn (fun t => blockAction N q d μ (y.value t) i) (uIcc 0 T) := by
    unfold blockAction Network.reactionOp Network.complexPair
    refine ContinuousOn.sub (continuousOn_finsetSum _ fun _ _ => ?_) (continuousOn_const.mul (c i))
    exact (continuousOn_const.mul (continuousOn_finsetSum _ fun k _ =>
      continuousOn_const.mul (c k))).mul continuousOn_const
  exact (y.loc i T ht).sub e.intervalIntegrable

theorem ModePath.forcing_budget (y : ModePath S) (h : f.Admitted U N q lo hi B)
    (op : IsOpen U) (bd : Bornology.IsBounded U) (ne : U.Nonempty)
    (hq : N.Balanced q) (hl : 0 < lo) (hh : 0 < hi)
    {C : S → ℝ} (cp : ∀ i, 0 < C i)
    (force : ∀ᵐ t : ℝ, 0 < t → ∀ i, |y.forcing N q d μ i t| ≤ C i*f.modeCost U q t) :
    ∀ᵐ t : ℝ, 0 < t → ∀ i,
      (∫ s in Ioc t (t+1), |y.forcing N q d μ i s|) ≤
        C i*(1+1/(4*lo))*f.energy U q t := by
  filter_upwards [h.modeBudget op bd ne hq hl hh] with t ht tp i
  obtain ⟨integ,_,budget⟩ := ht tp
  have r : (∫ s in Ioc t (t+1), |y.forcing N q d μ i s|) ≤
      ∫ s in Ioc t (t+1), C i*f.modeCost U q s := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integ.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae force] with s hs a
    exact a (tp.trans hs.1) i
  rw [integral_const_mul] at r
  rw [mul_assoc]
  exact r.trans (mul_le_mul_of_nonneg_left budget (cp i).le)

end SpatialRDAttractor.Entry

