/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Internal.Semimartingales.MartingaleJumpSquares
public import Kallenberg.Internal.Semimartingales.Cutoffs
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.StoppedPaths
public import Kallenberg.Internal.Semimartingales.JumpSums

/-! # Truncation of the jumps of a local martingale (Lemma 20.5)

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.SemimartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus

namespace Kallenberg.Internal.Semimartingales

/-! ### Jumps of regular paths -/

section Paths

/-- The jumps of the opposite of a regular path are the opposites of the jumps. -/
theorem pathJump_fun_neg_of_isCadlag {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    pathJump (fun s ↦ -x s) t = -pathJump x t := by
  have h := pathJump_sub_of_isCadlag (IsCadlag.const (c := (0 : ℝ))) hx t
  have h0 : pathJump (fun _ : ℝ≥0 ↦ (0 : ℝ)) t = 0 := by
    have h1 := pathJump_sub_of_isCadlag hx hx t
    simpa using h1
  simpa [h0] using h

variable {f : ℝ≥0 → ℝ}

/-- The left limit at `t > 0` of the sums of a function with locally finite support is the value at
an earlier time. -/
private lemma exists_leftLim_tsum_Iic_eq (hf : ∀ t : ℝ≥0, {s : ℝ≥0 | s ≤ t ∧ f s ≠ 0}.Finite) {t : ℝ≥0} (ht : 0 < t) :
    ∃ u < t, Function.leftLim (fun t : ℝ≥0 ↦ ∑' s : Set.Iic t, f (s : ℝ≥0)) t = ∑' s : Set.Iic u, f (s : ℝ≥0) := by
  have hbound : ∃ u < t, ∀ s < t, f s ≠ 0 → s ≤ u := by
    let S : Finset ℝ≥0 := (hf t).toFinset.filter (fun s ↦ s < t)
    by_cases hS : S.Nonempty
    · obtain ⟨u, huS, hmax⟩ := Finset.exists_max_image S id hS
      exact ⟨u, (Finset.mem_filter.1 huS).2, fun s hs hfs ↦
        hmax s (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨hs.le, hfs⟩, hs⟩)⟩
    · exact ⟨0, ht, fun s hs hfs ↦
        absurd ⟨s, Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ⟨hs.le, hfs⟩, hs⟩⟩ hS⟩
  obtain ⟨u, hut, hu⟩ := hbound
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  refine ⟨u, hut, leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [Ioo_mem_nhdsLT hut] with s hs
  rw [tsum_subtype (Set.Iic s) f, tsum_subtype (Set.Iic u) f]
  refine tsum_congr fun r ↦ ?_
  by_cases hru : r ≤ u
  · rw [Set.indicator_of_mem (show r ∈ Set.Iic u from hru),
      Set.indicator_of_mem (show r ∈ Set.Iic s from hru.trans hs.1.le)]
  · rw [Set.indicator_of_notMem (show r ∉ Set.Iic u from hru)]
    by_cases hrs : r ≤ s
    · rw [Set.indicator_of_mem (show r ∈ Set.Iic s from hrs)]
      by_contra hne
      exact hru (hu r (hrs.trans_lt hs.2) (Ne.symm hne))
    · rw [Set.indicator_of_notMem (show r ∉ Set.Iic s from hrs)]

end Paths

/-! ### Jumps of local martingales at predictable times -/

section PredictableTimes

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- A regular local martingale cannot have an almost surely positive jump at a predictable time:
such a time is almost surely infinite. -/
theorem ae_eq_top_of_forall_pathJump_pos (h𝓕 : 𝓕.IsCompleteFor P) {N : ℝ≥0 → Ω → ℝ} (hN : IsLocalMartingale 𝓕 P N)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ N t ω) {T : Ω → WithTop ℝ≥0} (hT : IsStoppingTime 𝓕 T) (hTp : IsPredictableTime 𝓕 P T)
    (hpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, T ω = t → 0 < pathJump (fun s ↦ N s ω) t) : ∀ᵐ ω ∂P, T ω = ⊤ := by
  classical
  obtain ⟨σ, hσ⟩ := hTp
  obtain ⟨ρ, hρ, hρn, hmart, hsup⟩ := exists_isLocalizingSequence_integrable_iSup h𝓕 hN hcad
  have key (n : ℕ) : ∀ᵐ ω ∂P, ρ n ω < T ω := by
    set L : ℝ≥0 → Ω → ℝ := fun t ω ↦ stoppedProcess N (ρ n) t ω - N 0 ω with hL
    have hLm : Martingale L 𝓕 P := hmart n
    have hLrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ L t ω := by
      filter_upwards [hcad] with ω hω
      exact (isRightContinuous_stoppedProcess hω.isRightContinuous (ρ n)).fun_sub IsRightContinuous.const
    have hGm : AEMeasurable (fun ω ↦ totalSup L ω) P :=
      aemeasurable_totalSup L (fun t ↦ (hLm.integrable t).aestronglyMeasurable.aemeasurable) hLrc
    have hG : Integrable (fun ω ↦ (totalSup L ω).toReal) P := integrable_toReal_of_lintegral_ne_top hGm (hsup n).ne
    have hbd : ∀ᵐ ω ∂P, ∀ t, |L t ω| ≤ (totalSup L ω).toReal := by
      filter_upwards [ae_lt_top' hGm (hsup n).ne] with ω hω t
      have h1 := ENNReal.toReal_mono hω.ne (le_iSup (fun t ↦ ‖L t ω‖ₑ) t)
      rwa [toReal_enorm, Real.norm_eq_abs] at h1
    let a : ℝ≥0 := n
    let F : ℕ → Ω → ℝ := fun k ω ↦ stoppedProcess L T a ω - stoppedProcess L (σ k) a ω
    let J : Ω → ℝ := fun ω ↦ if T ω ≤ ρ n ω then pathJump (fun s ↦ N s ω) (T ω).untopA else 0
    have hint {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
        Integrable (stoppedProcess L τ a) P ∧ ∫ ω, stoppedProcess L τ a ω ∂P = ∫ ω, L 0 ω ∂P := by
      have h1 := martingale_stoppedProcess_of_rc h𝓕 hLm hLrc hτ
      refine ⟨h1.integrable a, ?_⟩
      have h2 := h1.setIntegral_eq (zero_le (a := a)) MeasurableSet.univ
      simp only [setIntegral_univ, stoppedProcess_zero_time] at h2
      exact h2.symm
    have hFint (k : ℕ) : Integrable (F k) P := (hint hT).1.sub (hint (hσ.isStoppingTime k)).1
    have hF0 (k : ℕ) : ∫ ω, F k ω ∂P = 0 := by
      have h1 := integral_sub (hint hT).1 (hint (hσ.isStoppingTime k)).1
      rw [(hint hT).2, (hint (hσ.isStoppingTime k)).2, sub_self] at h1
      exact h1
    have hFb (k : ℕ) : ∀ᵐ ω ∂P, ‖F k ω‖ ≤ 2 * (totalSup L ω).toReal := by
      filter_upwards [hbd] with ω hω
      have h1 := abs_sub (stoppedProcess L T a ω) (stoppedProcess L (σ k) a ω)
      have h2 : |stoppedProcess L T a ω| ≤ (totalSup L ω).toReal := hω _
      have h3 : |stoppedProcess L (σ k) a ω| ≤ (totalSup L ω).toReal := hω _
      rw [Real.norm_eq_abs]
      change |stoppedProcess L T a ω - stoppedProcess L (σ k) a ω| ≤ _
      linarith
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ F k ω) atTop (𝓝 (J ω)) := by
      filter_upwards [hcad, hσ.tendsto, hσ.lt, hpos] with ω h1 h2 h3 h4
      rcases lt_or_ge (a : WithTop ℝ≥0) (T ω) with haT | hTa
      · have hJ : J ω = 0 := ite_eq_right (not_le.2 ((hρn n ω).trans_lt haT))
        rw [hJ]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [h2.eventually (lt_mem_nhds haT)] with k hk
        change 0 = stoppedProcess L T a ω - stoppedProcess L (σ k) a ω
        rw [stoppedProcess_eq_of_le haT.le, stoppedProcess_eq_of_le hk.le, sub_self]
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hTa)
        have ht0 : 0 < t := by
          refine pos_iff_ne_zero.2 fun h0 ↦ ?_
          have h5 := h4 t ht.symm
          rw [h0, Kallenberg.Internal.Compensator.pathJump_zero] at h5
          exact lt_irrefl _ h5
        have hlt (k : ℕ) : σ k ω < t := by
          have h5 := h3 (by rw [← ht]; exact WithTop.coe_lt_coe.2 ht0) k
          rwa [← ht] at h5
        choose s hs using fun k ↦ WithTop.ne_top_iff_exists.1 (hlt k).ne_top
        have hst (k : ℕ) : s k < t := by
          have h5 := hlt k
          rw [← hs k] at h5
          exact WithTop.coe_lt_coe.1 h5
        have hs2 : Tendsto s atTop (𝓝[<] t) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hst⟩
          refine WithTop.isEmbedding_coe.tendsto_nhds_iff.2 ?_
          have h5 : (fun k ↦ σ k ω) = (fun r : ℝ≥0 ↦ (r : WithTop ℝ≥0)) ∘ s := funext fun k ↦ (hs k).symm
          rw [← h5, ht]
          exact h2
        have hta : t ≤ a := by
          rw [← ht] at hTa
          exact WithTop.coe_le_coe.1 hTa
        have hFk (k : ℕ) : F k ω = L t ω - L (s k) ω := by
          change stoppedProcess L T a ω - stoppedProcess L (σ k) a ω = _
          rw [stoppedProcess_eq_of_ge hTa, stoppedProcess_eq_of_ge ((hlt k).le.trans (WithTop.coe_le_coe.2 hta)), ← ht, ← hs k,
            WithTop.untopA_coe_nnreal, WithTop.untopA_coe_nnreal]
        simp only [hFk]
        by_cases hTρ : T ω ≤ ρ n ω
        · have hJ : J ω = pathJump (fun s ↦ N s ω) t := by
            change (if T ω ≤ ρ n ω then pathJump (fun s ↦ N s ω) (T ω).untopA else 0) = _
            rw [ite_eq_left hTρ, ← ht, WithTop.untopA_coe_nnreal]
          rw [hJ]
          have h5 (r : ℝ≥0) (hr : r ≤ t) : L r ω = N r ω - N 0 ω := by
            change stoppedProcess N (ρ n) r ω - N 0 ω = _
            rw [stoppedProcess_eq_of_le]
            refine (WithTop.coe_le_coe.2 hr).trans ?_
            rwa [ht]
          have h6 : Tendsto (fun k ↦ N t ω - N (s k) ω) atTop (𝓝 (N t ω - Function.leftLim (fun s ↦ N s ω) t)) :=
            tendsto_const_nhds.sub ((h1.tendsto_nhdsLT_leftLim t).comp hs2)
          refine h6.congr fun k ↦ ?_
          rw [h5 t le_rfl, h5 (s k) (hst k).le]
          ring
        · have hJ : J ω = 0 := ite_eq_right hTρ
          rw [hJ]
          have h5 := not_le.1 hTρ
          obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h5.ne_top
          have hrt : r < t := by
            rw [← hr, ← ht] at h5
            exact WithTop.coe_lt_coe.1 h5
          have h6 (q : ℝ≥0) (hq : r ≤ q) : L q ω = N r ω - N 0 ω := by
            change stoppedProcess N (ρ n) q ω - N 0 ω = _
            rw [stoppedProcess_eq_of_ge (by rw [← hr]; exact WithTop.coe_le_coe.2 hq), ← hr, WithTop.untopA_coe_nnreal]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hs2.eventually (Ioo_mem_nhdsLT hrt)] with k hk
          rw [h6 t hrt.le, h6 (s k) hk.1.le, sub_self]
    have hJ0 : ∫ ω, J ω ∂P = 0 := by
      have h1 := tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * (totalSup L ω).toReal)
        (fun k ↦ (hFint k).aestronglyMeasurable) (hG.const_mul 2) hFb hlim
      simp only [hF0] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hJint : Integrable J P := by
      refine (hG.const_mul 2).mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hFint k).aestronglyMeasurable) hlim) ?_
      filter_upwards [hlim, ae_all_iff.2 hFb] with ω h1 h2
      exact le_of_tendsto' h1.norm h2
    have hJpos : 0 ≤ᵐ[P] J := by
      filter_upwards [hpos] with ω h1
      by_cases hTρ : T ω ≤ ρ n ω
      · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1
          (ne_top_of_le_ne_top WithTop.coe_ne_top (hTρ.trans (hρn n ω)))
        change 0 ≤ if T ω ≤ ρ n ω then pathJump (fun s ↦ N s ω) (T ω).untopA else 0
        rw [ite_eq_left hTρ, ← ht, WithTop.untopA_coe_nnreal]
        exact (h1 t ht.symm).le
      · exact (ite_eq_right hTρ : J ω = 0).ge
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hJpos hJint).1 hJ0, hpos] with ω h1 h2
    refine not_le.1 fun hTρ ↦ ?_
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top (hTρ.trans (hρn n ω)))
    have h3 : (if T ω ≤ ρ n ω then pathJump (fun s ↦ N s ω) (T ω).untopA else 0) = 0 := h1
    rw [ite_eq_left hTρ, ← ht, WithTop.untopA_coe_nnreal] at h3
    exact (h2 t ht.symm).ne' h3
  filter_upwards [ae_all_iff.2 key, hρ.tendsto_top] with ω h1 h2
  exact top_le_iff.1 (le_of_tendsto' h2 fun n ↦ (h1 n).le)

/-- If the jumps of a predictable regular process `B` exceed those of a regular local martingale by
at most `d > 0`, then they are at most `d`. -/
theorem ae_forall_pathJump_le_of_isStronglyPredictable (h𝓕 : 𝓕.IsCompleteFor P) {B N : ℝ≥0 → Ω → ℝ}
    (hB : IsStronglyPredictable 𝓕 B) (hBc : ∀ ω, IsCadlag fun t ↦ B t ω) (hN : IsLocalMartingale 𝓕 P N)
    (hNc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ N t ω) {d : ℝ} (hd : 0 < d)
    (h : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ B s ω) t - d ≤ pathJump (fun s ↦ N s ω) t) :
    ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ B s ω) t ≤ d := by
  let g : ℝ → ℝ := fun x ↦ max 0 (x - d)
  have hg : Continuous g := by fun_prop
  have hgd {x : ℝ} (hx : x ≤ d) : g x = 0 := max_eq_left (sub_nonpos.2 hx)
  have hg0 : ∀ᶠ x in 𝓝 (0 : ℝ), g x = 0 := by
    filter_upwards [Iio_mem_nhds hd] with x hx using hgd (le_of_lt hx)
  have hBa : Adapted 𝓕 B := fun t ↦ (hB.stronglyAdapted t).measurable
  obtain ⟨hSa, hSc, -, hSj⟩ := adapted_tsum_comp_pathJump h𝓕 hBa (.of_forall hBc) hg hg0
  let f : Ω → ℝ≥0 → ℝ := fun ω s ↦ g (pathJump (fun r : ℝ≥0 ↦ B r ω) s)
  have hf (ω : Ω) (t : ℝ≥0) : {s : ℝ≥0 | s ≤ t ∧ f ω s ≠ 0}.Finite := by
    refine (finite_setOf_lt_abs_pathJump (hBc ω) hd (t := t)).subset fun s hs ↦ ⟨hs.1, ?_⟩
    by_contra hle
    exact hs.2 (hgd ((le_abs_self _).trans (not_lt.1 hle)))
  have hf0 (ω : Ω) (s : ℝ≥0) : 0 ≤ f ω s := le_max_left _ _
  have hz (ω : Ω) : ∑' s : Set.Iic (0 : ℝ≥0), f ω (s : ℝ≥0) = 0 :=
    tsum_Iic_zero (f := f ω) ((congrArg g (Kallenberg.Internal.Compensator.pathJump_zero _)).trans (hgd hd.le))
  obtain ⟨Y, hY, hYp, hSY⟩ := exists_indistinguishable_of_ae h𝓕 (fun t ↦ (hSa t).stronglyMeasurable)
    (p := fun x ↦ IsCadlag x ∧ Monotone x ∧ x 0 = 0) ⟨IsCadlag.const, monotone_const, rfl⟩
    (hSc.mono fun ω hω ↦ ⟨hω, monotone_tsum_Iic_of_nonneg (hf0 ω)
      fun t ↦ (summable_abs_of_finite_setOf_ne_zero (hf ω t)).of_abs, hz ω⟩)
  have hYrc (ω : Ω) := (hYp ω).1.isRightContinuous
  have hYj : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ Y s ω) t = g (pathJump (fun s ↦ B s ω) t) := by
    filter_upwards [hSj, hSY] with ω h1 h2 t
    rw [← h1 t]
    exact congrArg (fun x ↦ pathJump x t) (funext fun s ↦ (h2 s).symm)
  have hYl : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → ∃ u < t, Function.leftLim (fun s ↦ Y s ω) t = Y u ω := by
    filter_upwards [hSY] with ω h2 t ht
    obtain ⟨u, hu, h3⟩ := exists_leftLim_tsum_Iic_eq (hf ω) ht
    refine ⟨u, hu, ?_⟩
    rw [← h2 u]
    exact (congrArg (fun x ↦ Function.leftLim x t) (funext fun s ↦ (h2 s).symm)).trans h3
  -- the sum of the large jumps is predictable
  have hYpred : IsStronglyPredictable 𝓕 Y := by
    obtain ⟨V, hV, hYV⟩ := (isLocallyBoundedPredictable_leftLimProcess (P := P) h𝓕 (fun t ↦ (hY t).measurable)
      (.of_forall fun ω ↦ (hYp ω).1)).isPredictableProcess
    obtain ⟨W, hW, hBW⟩ := (isLocallyBoundedPredictable_leftLimProcess (P := P) h𝓕 hBa (.of_forall hBc)).isPredictableProcess
    have h1 : IsStronglyPredictable 𝓕 fun t ω ↦ V t ω + g (B t ω - W t ω) := by
      have h2 := StronglyMeasurable.add hV (hg.comp_stronglyMeasurable (Kallenberg.Internal.Compensator.isStronglyPredictable_sub hB hW))
      exact h2
    refine isStronglyPredictable_of_indistinguishable h𝓕 h1 ?_ hYrc
    filter_upwards [hYV, hBW, hYj] with ω h2 h3 h4 t
    rw [← h2 t, ← h3 t]
    have h5 := h4 t
    change Y t ω - leftLimProcess Y t ω = g (B t ω - leftLimProcess B t ω) at h5
    rw [← h5]
    ring
  have hlev (n : ℕ) : ∀ᵐ ω ∂P, debut {p : ℝ≥0 × Ω | 1 / ((n : ℝ) + 1) ≤ Y p.1 p.2} ω = ⊤ := by
    have hiff (ω : Ω) (t : ℝ≥0) := debut_level_le_iff (hYp ω).2.1 (hYrc ω) (1 / ((n : ℝ) + 1)) t
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    refine ae_eq_top_of_forall_pathJump_pos h𝓕 hN hNc (fun t ↦ ?_)
      (isPredictableTime_level h𝓕 hYpred (fun ω ↦ (hYp ω).2.1) hYrc (1 / ((n : ℝ) + 1))).1 ?_
    · simp only [hiff]
      exact (hY t).measurable measurableSet_Ici
    · filter_upwards [h, hYj, hYl] with ω h1 h2 h3 t ht
      have h4 : 1 / ((n : ℝ) + 1) ≤ Y t ω := (hiff ω t).1 ht.le
      have ht0 : 0 < t := by
        refine pos_iff_ne_zero.2 fun h0 ↦ ?_
        rw [h0, show Y 0 ω = 0 from (hYp ω).2.2] at h4
        exact absurd h4 (not_le.2 hn)
      obtain ⟨u, hu, h5⟩ := h3 t ht0
      have h6 : Y u ω < 1 / ((n : ℝ) + 1) := by
        refine not_le.1 fun h7 ↦ ?_
        have h8 := (hiff ω u).2 h7
        rw [ht] at h8
        exact absurd (WithTop.coe_le_coe.1 h8) (not_le.2 hu)
      have h7 : 0 < g (pathJump (fun s ↦ B s ω) t) := by
        rw [← h2 t, pathJump, h5]
        linarith
      have h8 : d < pathJump (fun s ↦ B s ω) t := not_le.1 fun h9 ↦ h7.ne' (hgd h9)
      linarith [h1 t]
  filter_upwards [ae_all_iff.2 hlev, hYj, hYl] with ω h1 h2 h3 t
  rcases eq_or_ne t 0 with rfl | ht
  · rw [Kallenberg.Internal.Compensator.pathJump_zero]
    exact hd.le
  · have h4 : Y t ω ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      rw [zero_add]
      refine lt_trans (not_le.1 fun h5 ↦ ?_) hn
      have h6 := (debut_level_le_iff (hYp ω).2.1 (hYrc ω) (1 / ((n : ℝ) + 1)) t).2 h5
      rw [h1 n] at h6
      exact absurd h6 (not_le.2 (WithTop.coe_lt_top t))
    obtain ⟨u, -, h5⟩ := h3 t (pos_iff_ne_zero.2 ht)
    have h6 : 0 ≤ Y u ω := (show Y 0 ω = 0 from (hYp ω).2.2).ge.trans ((hYp ω).2.1 (zero_le (a := u)))
    have h7 : g (pathJump (fun s ↦ B s ω) t) ≤ 0 := by
      rw [← h2 t, pathJump, h5]
      linarith
    have h8 : pathJump (fun s ↦ B s ω) t - d ≤ 0 := (le_max_right _ _).trans h7
    linarith

end PredictableTimes

/-! ### Truncation of the jumps -/

section Truncation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 20.5 (Doléans-Dade, Jacod and Mémin, Yan): for every `c > 0`, a regular
local martingale is a sum `M' + M''` of regular local martingales, where `M'` has locally integrable
variation and starts at `0`, and almost surely `|ΔM''| ≤ c` at all times. -/
theorem exists_isLocalMartingale_add_abs_pathJump_le (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) {c : ℝ} (hc : 0 < c) :
    ∃ M' M'' : ℝ≥0 → Ω → ℝ, (∀ t ω, M t ω = M' t ω + M'' t ω) ∧
      IsLocalMartingale 𝓕 P M' ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ M' t ω) ∧
      IsLocalMartingale 𝓕 P M'' ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ M'' t ω) ∧
      (∀ᵐ ω ∂P, M' 0 ω = 0) ∧ HasLocallyIntegrableVariation 𝓕 P M' ∧
      ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M'' s ω) t| ≤ c := by
  obtain ⟨hAa, hAc, hAv, hAj⟩ := adapted_tsum_comp_pathJump h𝓕 (fun t ↦ (hM.stronglyAdapted t).measurable) hcad
    (continuous_largePart c) (eventually_largePart_eq_zero hc)
  set A : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑' s : Set.Iic t, largePart c (pathJump (fun r : ℝ≥0 ↦ M r ω) (s : ℝ≥0)) with hA
  have hA0 (ω : Ω) : A 0 ω = 0 :=
    tsum_Iic_zero (f := fun s ↦ largePart c (pathJump (fun r ↦ M r ω) s)) (by simp [Kallenberg.Internal.Compensator.pathJump_zero, largePart])
  have hAi : HasLocallyIntegrableVariation 𝓕 P A := by
    refine hasLocallyIntegrableVariation_of_abs_pathJump_le h𝓕 hAa hAc hAv hM hcad (isLocalizingSequence_const_top 𝓕 P)
      (C := fun _ ↦ 1) ?_
    filter_upwards [hAj] with ω h1 n t _ _
    rw [h1 t]
    linarith [abs_largePart_le c (pathJump (fun s ↦ M s ω) t)]
  obtain ⟨B₀, hB₀⟩ := exists_isSignedCompensator h𝓕 hAa hAc hAi
  -- a version of the compensator with all paths regular
  obtain ⟨V, hV, hBV⟩ := hB₀.isPredictableProcess
  obtain ⟨B, -, hBc, hBB⟩ := exists_indistinguishable_of_ae h𝓕
    (stronglyAdapted_of_indistinguishable h𝓕 hV.stronglyAdapted hBV.symm) (p := fun x ↦ IsCadlag x) IsCadlag.const
      hB₀.isCadlag_compensator
  have hB : IsStronglyPredictable 𝓕 B :=
    isStronglyPredictable_of_indistinguishable h𝓕 hV (hBB.symm.trans hBV) fun ω ↦ (hBc ω).isRightContinuous
  have hM' : IsLocalMartingale 𝓕 P fun t ω ↦ A t ω - B t ω := by
    refine IsLocalMartingale.congr_indistinguishable h𝓕 hB₀.isLocalMartingale ?_
    filter_upwards [hBB] with ω h1 t
    rw [h1 t]
  have hM'c : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω - B t ω := hAc.mono fun ω h1 ↦ h1.fun_sub (hBc ω)
  have hM'' : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω - (A t ω - B t ω) :=
    IsLocalMartingale.sub h𝓕 hM hM' (hcad.mono fun ω h1 ↦ h1.isRightContinuous) (hM'c.mono fun ω h1 ↦ h1.isRightContinuous)
  have hM''c : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω - (A t ω - B t ω) := by
    filter_upwards [hcad, hM'c] with ω h1 h2 using h1.fun_sub h2
  have hj : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ M s ω - (A s ω - B s ω)) t =
      pathJump (fun s ↦ M s ω) t - largePart c (pathJump (fun s ↦ M s ω) t) + pathJump (fun s ↦ B s ω) t := by
    filter_upwards [hcad, hAc, hM'c, hAj] with ω h1 h2 h3 h4 t
    rw [pathJump_sub_of_isCadlag h1 h3, pathJump_sub_of_isCadlag h2 (hBc ω), h4 t]
    ring
  have hup : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ B s ω) t ≤ c / 2 := by
    refine ae_forall_pathJump_le_of_isStronglyPredictable h𝓕 hB hBc hM'' hM''c (half_pos hc) ?_
    filter_upwards [hj] with ω h1 t
    rw [h1 t]
    linarith [(abs_le.1 (abs_sub_largePart_le hc (pathJump (fun s ↦ M s ω) t))).1]
  have hlow : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ -B s ω) t ≤ c / 2 := by
    refine ae_forall_pathJump_le_of_isStronglyPredictable h𝓕 (B := fun t ω ↦ -B t ω) (StronglyMeasurable.neg hB)
      (fun ω ↦ (hBc ω).fun_continuous_comp continuous_neg) (IsLocalMartingale.neg hM'')
      (hM''c.mono fun ω h1 ↦ h1.fun_continuous_comp continuous_neg) (half_pos hc) ?_
    filter_upwards [hj, hM''c] with ω h1 h2 t
    rw [pathJump_fun_neg_of_isCadlag h2, pathJump_fun_neg_of_isCadlag (hBc ω), h1 t]
    linarith [(abs_le.1 (abs_sub_largePart_le hc (pathJump (fun s ↦ M s ω) t))).2]
  refine ⟨fun t ω ↦ A t ω - B t ω, fun t ω ↦ M t ω - (A t ω - B t ω), fun t ω ↦ by ring, hM', hM'c, hM'', hM''c, ?_, ?_, ?_⟩
  · filter_upwards [hB₀.zero, hBB] with ω h1 h2
    rw [hA0, ← h2 0, h1, sub_zero]
  · refine hasLocallyIntegrableVariation_of_abs_pathJump_le h𝓕 (fun t ↦ (hM'.stronglyAdapted t).measurable) hM'c ?_ hM' hM'c
      (isLocalizingSequence_const_top 𝓕 P) (C := fun _ ↦ 1) (.of_forall fun ω n t _ _ ↦ by linarith)
    filter_upwards [hAv, hB₀.hasLocallyIntegrableVariation.hasLocallyFiniteVariation, hBB] with ω h1 h2 h3
    have h4 := locallyBoundedVariationOn_add h1 (locallyBoundedVariationOn_const_mul h2 (-1))
    convert h4 using 2 with t
    rw [← h3 t]
    ring
  · filter_upwards [hj, hup, hlow] with ω h1 h2 h3 t
    have h4 := abs_le.1 (abs_sub_largePart_le hc (pathJump (fun s ↦ M s ω) t))
    have h5 := h3 t
    rw [pathJump_fun_neg_of_isCadlag (hBc ω)] at h5
    rw [h1 t, abs_le]
    constructor <;> linarith [h2 t]

end Truncation

end Kallenberg.Internal.Semimartingales
