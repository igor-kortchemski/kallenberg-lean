/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Kallenberg.Internal.StochasticIntegrators.IntegratorElementaryProcesses
public import Kallenberg.Internal.Semimartingales.GluedProcesses
public import Kallenberg.Internal.Semimartingales.LocalMartingales
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # The norm of elementary processes, and pasting of semi-martingales

Checks of the condition of [kallenberg2021], Theorem 20.22: the norm of an elementary process, and a
process with infinite supremum that satisfies the condition. Two steps for the proof of the theorem
and for its use: elementary processes with a bound that holds everywhere, and a process whose
stopped processes are semi-martingales. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-! ### The norm of an elementary process -/

/-- The essential supremum of a finite supremum is the supremum of the essential suprema. -/
private lemma essSup_iSup_finite {ι : Type*} [Finite ι] (f : ι → Ω → ℝ≥0∞) :
    essSup (fun ω ↦ ⨆ i, f i ω) P = ⨆ i, essSup (f i) P := by
  cases nonempty_fintype ι
  simp only [← Finset.sup_univ_eq_iSup]
  exact limsup_finset_sup

/-- If the times of a step process are fixed numbers `a_k`, its supremum over all times is at most
the supremum of the absolute values of the coefficients for which `a_k < a_{k+1}`. -/
private lemma totalSup_le_iSup_coeff_of_const {V : StepProcess 𝓕}
    {a : Fin (V.length + 1) → WithTop ℝ≥0} (ha : ∀ k ω, V.time k ω = a k) (ω : Ω) :
    totalSup V.toProcess ω ≤ ⨆ k : {k : Fin V.length // a k.castSucc < a k.succ}, ‖V.coeff k.1 ω‖ₑ := by
  refine iSup_le fun t ↦ ?_
  obtain h | ⟨k, hk, h⟩ := toProcess_eq_zero_or_exists_eq_coeff V t ω
  · simp [h]
  · rw [h]
    exact le_iSup (fun j : {k : Fin V.length // a k.castSucc < a k.succ} ↦ ‖V.coeff j.1 ω‖ₑ) ⟨k, by rwa [← ha _ ω, ← ha _ ω]⟩

/-- Check of the norm in [kallenberg2021], Theorem 20.22: for a process `V` of the class `𝓔`, the
essential supremum of `V* = sup_t |V_t|` is the supremum over `t` of the essential suprema of the
`|V_t|`. So it does not matter whether one null set serves for all times. -/
theorem essSup_totalSup_toProcess_eq_iSup_eLpNorm {V : StepProcess 𝓕} (hV : V.IsElementary) :
    essSup (totalSup V.toProcess) P = ⨆ t, eLpNorm (V.toProcess t) ∞ P := by
  choose a ha using hV.exists_time_eq
  let ι := {k : Fin V.length // a k.castSucc < a k.succ}
  apply le_antisymm
  · calc
      essSup (totalSup V.toProcess) P ≤ essSup
          (fun ω ↦ ⨆ k : ι, ‖V.coeff k.1 ω‖ₑ) P :=
        essSup_mono_ae (.of_forall fun ω ↦ totalSup_le_iSup_coeff_of_const ha ω)
      _ = ⨆ k : ι, essSup (fun ω ↦ ‖V.coeff k.1 ω‖ₑ) P := essSup_iSup_finite _
      _ = ⨆ k : ι, eLpNorm (V.coeff k.1) ∞ P := by
        apply iSup_congr
        intro k
        rw [eLpNorm_exponent_top (measurable_stepProcess_coeff V k.1).aestronglyMeasurable]
        rfl
      _ ≤ ⨆ t, eLpNorm (V.toProcess t) ∞ P := by
        refine iSup_le fun k ↦ ?_
        obtain ⟨t, ht⟩ := exists_forall_toProcess_eq_coeff ha k.1 k.2
        calc
          eLpNorm (V.coeff k.1) ∞ P = eLpNorm (V.toProcess t) ∞ P :=
            eLpNorm_congr_ae (.of_forall fun ω ↦ (ht ω).symm)
          _ ≤ ⨆ t, eLpNorm (V.toProcess t) ∞ P := le_iSup (fun t ↦ eLpNorm (V.toProcess t) ∞ P) t
  · refine iSup_le fun t ↦ ?_
    rw [eLpNorm_exponent_top (measurable_toProcess_apply V t).aestronglyMeasurable]
    exact essSup_mono_ae (.of_forall fun ω ↦ le_iSup (fun t ↦ ‖V.toProcess t ω‖ₑ) t)

/-! ### A process with infinite supremum that satisfies the condition of Theorem 20.22 -/

/-- For the process `X_t = t`, the elementary integral of `V` on `[0, t]` is at most
`t sup_s |V_s|`. -/
private lemma enorm_integral_time_le (V : StepProcess 𝓕) (t : ℝ≥0) (ω : Ω) :
    ‖V.integral (fun s _ ↦ (s : ℝ)) t ω‖ₑ ≤ (t : ℝ≥0∞) * totalSup V.toProcess ω := by
  let τ : Fin (V.length + 1) → ℝ≥0 := fun j ↦ (min (t : WithTop ℝ≥0) (V.time j ω)).untopA
  have hτmono : Monotone τ := by
    intro i j hij
    rw [← WithTop.coe_le_coe]
    exact (coe_untopA_min _ _).trans_le ((min_le_min_left _ (V.mono ω hij)).trans_eq (coe_untopA_min _ _).symm)
  have hτle (j : Fin (V.length + 1)) : τ j ≤ t := by
    rw [← WithTop.coe_le_coe, coe_untopA_min]
    exact min_le_left _ _
  have hdiff (k : Fin V.length) : 0 ≤ (τ k.succ : ℝ) - (τ k.castSucc : ℝ) :=
    sub_nonneg.2 (NNReal.coe_le_coe.2 (hτmono k.castSucc_le_succ))
  have hterm (k : Fin V.length) :
      ‖V.coeff k ω * ((τ k.succ : ℝ) - (τ k.castSucc : ℝ))‖ₑ ≤
        totalSup V.toProcess ω * ENNReal.ofReal ((τ k.succ : ℝ) - (τ k.castSucc : ℝ)) := by
    by_cases hk : V.time k.castSucc ω < V.time k.succ ω
    · obtain ⟨s, hs⟩ := Kallenberg.Internal.Semimartingales.exists_toProcess_eq_coeff V k hk
      rw [enorm_mul, Real.enorm_eq_ofReal (hdiff k)]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [← hs]
      exact le_iSup (fun s ↦ ‖V.toProcess s ω‖ₑ) s
    · have heq : V.time k.succ ω = V.time k.castSucc ω :=
        le_antisymm (le_of_not_gt hk) (V.mono ω k.castSucc_le_succ)
      have hzero : (τ k.succ : ℝ) - (τ k.castSucc : ℝ) = 0 := by
        simp [τ, heq]
      rw [hzero]
      simp
  have hint : V.integral (fun s _ ↦ (s : ℝ)) t ω =
      ∑ k : Fin V.length, V.coeff k ω * ((τ k.succ : ℝ) - (τ k.castSucc : ℝ)) := by
    rw [StepProcess.integral]
    rfl
  rw [hint, mul_comm]
  calc
    ‖∑ k : Fin V.length, V.coeff k ω * ((τ k.succ : ℝ) - (τ k.castSucc : ℝ))‖ₑ ≤
        ∑ k : Fin V.length, ‖V.coeff k ω * ((τ k.succ : ℝ) - (τ k.castSucc : ℝ))‖ₑ :=
      enorm_sum_le _ _
    _ ≤ ∑ k : Fin V.length,
        totalSup V.toProcess ω * ENNReal.ofReal ((τ k.succ : ℝ) - (τ k.castSucc : ℝ)) :=
      Finset.sum_le_sum fun k _ ↦ hterm k
    _ = totalSup V.toProcess ω * ∑ k : Fin V.length,
        ENNReal.ofReal ((τ k.succ : ℝ) - (τ k.castSucc : ℝ)) := by rw [Finset.mul_sum]
    _ = totalSup V.toProcess ω * ENNReal.ofReal
        (∑ k : Fin V.length, ((τ k.succ : ℝ) - (τ k.castSucc : ℝ))) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hdiff k]
    _ = totalSup V.toProcess ω * ENNReal.ofReal ((τ (Fin.last V.length) : ℝ) - (τ 0 : ℝ)) := by
      rw [Kallenberg.Internal.Exchangeability.sum_succ_sub_castSucc fun j ↦ (τ j : ℝ)]
    _ ≤ totalSup V.toProcess ω * (t : ℝ≥0∞) := by
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      have h₁ := NNReal.coe_le_coe.2 (hτle (Fin.last V.length))
      have h₀ := (τ 0).2
      exact (sub_le_self _ h₀).trans h₁

/-- The process `X_t = t` satisfies the condition of Theorem 20.22: its elementary integrals tend to
`0` in probability when the integrands tend uniformly to `0`. -/
private lemma tendstoInMeasure_integral_time (V : ℕ → StepProcess 𝓕)
    (hlim : Tendsto (fun n ↦ essSup (totalSup (V n).toProcess) P) atTop (𝓝 0)) (t : ℝ≥0) :
    TendstoInMeasure P (fun n ↦ (V n).integral (fun s _ ↦ (s : ℝ)) t) atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_enorm]
  intro ε hε _hε_top
  obtain ⟨δ, hδ, hδt⟩ := ENNReal.exists_pos_mul_lt (a := (t : ℝ≥0∞)) (b := ε) ENNReal.coe_ne_top hε.ne'
  have hev : ∀ᶠ n in atTop, essSup (totalSup (V n).toProcess) P < δ :=
    (tendsto_order.1 hlim).2 δ hδ
  apply tendsto_const_nhds.congr'
  filter_upwards [hev] with n hn
  symm
  refine (measure_eq_zero_iff_ae_notMem (μ := P)).2 ?_
  filter_upwards [ENNReal.ae_le_essSup (μ := P) (totalSup (V n).toProcess)] with ω hω hmem
  have hlt : ‖(V n).integral (fun s _ ↦ (s : ℝ)) t ω - (fun _ : Ω ↦ (0 : ℝ)) ω‖ₑ < ε := by
    simp only [sub_zero]
    calc
      ‖(V n).integral (fun s _ ↦ (s : ℝ)) t ω‖ₑ ≤ (t : ℝ≥0∞) * totalSup (V n).toProcess ω :=
        enorm_integral_time_le _ _ _
      _ ≤ (t : ℝ≥0∞) * essSup (totalSup (V n).toProcess) P := mul_le_mul_of_nonneg_left hω zero_le
      _ ≤ (t : ℝ≥0∞) * δ := mul_le_mul_of_nonneg_left hn.le zero_le
      _ = δ * (t : ℝ≥0∞) := mul_comm _ _
      _ < ε := hδt
  exact (not_le_of_gt hlt) hmem

/-- Remark on [kallenberg2021], Theorem 20.22: its condition does not imply that `sup_t |X_t| < ∞`,
over all `t ≥ 0`: the process `X_t = t` satisfies the condition, and its supremum is infinite. For
the theorem, the suprema on bounded intervals are enough. -/
theorem not_forall_totalSup_lt_top_of_tendstoInMeasure_integral :
    (∀ V : ℕ → StepProcess 𝓕, (∀ n, (V n).IsElementary) → Tendsto (fun n ↦ essSup (totalSup (V n).toProcess) P) atTop (𝓝 0) →
      ∀ t : ℝ≥0, 0 < t → TendstoInMeasure P (fun n ↦ (V n).integral (fun s _ ↦ (s : ℝ)) t) atTop fun _ ↦ 0) ∧
      ∀ ω : Ω, totalSup (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) ω = ∞ := by
  refine ⟨fun V _ hlim t _ ↦ tendstoInMeasure_integral_time V hlim t, fun ω ↦ ?_⟩
  rw [totalSup, iSup_eq_top]
  intro b hb
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hb.ne
  refine ⟨(n : ℝ≥0), ?_⟩
  simpa using hn

/-! ### Elementary processes with a bound that holds everywhere -/

/-- If an elementary process is bounded by `c` almost surely, at each time separately, then some
elementary process is bounded by `c` everywhere, and almost surely it has the same path and the same
elementary integrals. Its coefficients are those of the first process, cut at `-c` and `c`. -/
theorem exists_isElementary_clamped (V : StepProcess 𝓕) (hV : V.IsElementary) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, |V.toProcess t ω| ≤ c) :
    ∃ W : StepProcess 𝓕, W.IsElementary ∧ (∀ (t : ℝ≥0) (ω : Ω), |W.toProcess t ω| ≤ c) ∧
      ∀ᵐ ω ∂P, (∀ t, W.toProcess t ω = V.toProcess t ω) ∧
        ∀ (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0), W.integral X t ω = V.integral X t ω := by
  let W : StepProcess 𝓕 :=
    { length := V.length
      time := V.time
      coeff := fun k ω ↦ max (-c) (min c (V.coeff k ω))
      isStoppingTime := V.isStoppingTime
      mono := V.mono
      measurable_coeff := fun k ↦ measurable_const.max (measurable_const.min (V.measurable_coeff k)) }
  have hWcoef (k : Fin W.length) (ω : Ω) : |W.coeff k ω| ≤ c := by
    exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hWbounded (t : ℝ≥0) (ω : Ω) : |W.toProcess t ω| ≤ c :=
    abs_toProcess_le_of_abs_coeff_le W hc hWcoef t ω
  have hWelem : W.IsElementary := by
    refine ⟨fun k ↦ hV.exists_time_eq k, ⟨c, hWbounded⟩⟩
  refine ⟨W, hWelem, hWbounded, ?_⟩
  cases isEmpty_or_nonempty Ω with
  | inl hΩ =>
      exact .of_forall fun ω ↦ hΩ.elim ω
  | inr hΩ =>
      choose a ha using hV.exists_time_eq
      have hcoef (k : Fin V.length) : ∀ᵐ ω ∂P,
          V.time k.castSucc ω = V.time k.succ ω ∨ |V.coeff k ω| ≤ c := by
        by_cases hk : a k.castSucc = a k.succ
        · exact .of_forall fun ω ↦ Or.inl ((ha k.castSucc ω).trans (hk.trans (ha k.succ ω).symm))
        · have hle : a k.castSucc ≤ a k.succ := by
            let ω₀ : Ω := Classical.choice hΩ
            rw [← ha k.castSucc ω₀, ← ha k.succ ω₀]
            exact V.mono ω₀ k.castSucc_le_succ
          have hlt : a k.castSucc < a k.succ := lt_of_le_of_ne hle hk
          obtain ⟨t, ht⟩ := exists_forall_toProcess_eq_coeff ha k hlt
          filter_upwards [hbound t] with ω hω
          exact Or.inr (ht ω ▸ hω)
      have hpath : ∀ᵐ ω ∂P, ∀ k : Fin V.length,
          V.time k.castSucc ω = V.time k.succ ω ∨ W.coeff k ω = V.coeff k ω := by
        filter_upwards [ae_all_iff.2 hcoef] with ω hω k
        rcases hω k with hk | hk
        · exact Or.inl hk
        · refine Or.inr ?_
          change max (-c) (min c (V.coeff k ω)) = V.coeff k ω
          rw [min_eq_right (abs_le.1 hk).2, max_eq_right (abs_le.1 hk).1]
      filter_upwards [hpath] with ω hω
      have hWV : ∀ s, W.toProcess s ω = V.toProcess s ω := by
        intro s
        rw [Kallenberg.Internal.StochasticCalculus.toProcess_eq_sum_sub,
          Kallenberg.Internal.StochasticCalculus.toProcess_eq_sum_sub]
        change (∑ k : Fin V.length, max (-c) (min c (V.coeff k ω)) *
          ((if V.time k.castSucc ω < (s : WithTop ℝ≥0) then (1 : ℝ) else 0) -
            (if V.time k.succ ω < (s : WithTop ℝ≥0) then (1 : ℝ) else 0))) = _
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rcases hω k with hk | hk
        · rw [hk]
          simp
        · have hk' : max (-c) (min c (V.coeff k ω)) = V.coeff k ω := hk
          rw [hk']
      exact ⟨hWV, fun X t ↦ stepProcess_integral_congr W V X hWV t⟩

/-! ### Pasting of semi-martingales -/

/-- Step for [kallenberg2021], Theorem 20.22: an adapted process is a semi-martingale if the
processes stopped at the times `n ∈ ℕ` are semi-martingales. -/
theorem isSemimartingale_of_forall_stoppedProcess_nat [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hstopped : ∀ n : ℕ, IsSemimartingale 𝓕 P
      (stoppedProcess X (fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)))) : IsSemimartingale 𝓕 P X := by
  choose M A hdec using fun n : ℕ ↦ hstopped (n + 1)
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)
  have hρ : IsLocalizingSequence 𝓕 ρ P := Kallenberg.Internal.StochasticCalculus.isLocalizingSequence_natCast 𝓕 P
  let MG : ℝ≥0 → Ω → ℝ := Kallenberg.Internal.Semimartingales.gluedProcess ρ M
  let AG : ℝ≥0 → Ω → ℝ := Kallenberg.Internal.Semimartingales.gluedProcess ρ A
  have hMGcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ MG t ω :=
    Kallenberg.Internal.Semimartingales.ae_isCadlag_gluedProcess hρ fun k ↦ (hdec k).isCadlag_martingale
  have hMGloc : IsLocalMartingale 𝓕 P MG :=
    Kallenberg.Internal.Semimartingales.isLocalMartingale_gluedProcess h𝓕 hρ
      (fun k ↦ (hdec k).isLocalMartingale) (fun k ↦ (hdec k).isCadlag_martingale)
  have hAGcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ AG t ω :=
    Kallenberg.Internal.Semimartingales.ae_isCadlag_gluedProcess hρ fun k ↦ (hdec k).isCadlag_variation
  have hAGfv : HasLocallyFiniteVariation P AG :=
    Kallenberg.Internal.Semimartingales.hasLocallyFiniteVariation_gluedProcess hρ fun k ↦
      (hdec k).hasLocallyFiniteVariation
  have hsum : ∀ᵐ ω ∂P, ∀ t, MG t ω + AG t ω = X t ω - X 0 ω := by
    filter_upwards [hρ.mono, hρ.tendsto_top,
      ae_all_iff.2 (fun k ↦ (hdec k).indistinguishable)] with ω hmono htend hdecomp
    intro t
    have hstop (k : ℕ) (σ : Ω → WithTop ℝ≥0) :
        stoppedProcess (stoppedProcess X (ρ (k + 1))) σ t ω =
          stoppedProcess (M k) σ t ω + stoppedProcess (A k) σ t ω := hdecomp k _
    obtain ⟨j, hj⟩ := Kallenberg.Internal.Semimartingales.exists_coe_lt_of_tendsto_top htend t
    calc
      MG t ω + AG t ω =
          (∑ k ∈ Finset.range j, (stoppedProcess (M k) (ρ (k + 1)) t ω - stoppedProcess (M k) (ρ k) t ω)) +
          ∑ k ∈ Finset.range j, (stoppedProcess (A k) (ρ (k + 1)) t ω - stoppedProcess (A k) (ρ k) t ω) := by
        simp only [MG, AG]
        rw [Kallenberg.Internal.Semimartingales.gluedProcess_eq_sum hmono hj.le,
          Kallenberg.Internal.Semimartingales.gluedProcess_eq_sum hmono hj.le]
      _ = ∑ k ∈ Finset.range j, ((stoppedProcess (M k) (ρ (k + 1)) t ω - stoppedProcess (M k) (ρ k) t ω) +
          (stoppedProcess (A k) (ρ (k + 1)) t ω - stoppedProcess (A k) (ρ k) t ω)) := by
        rw [Finset.sum_add_distrib]
      _ = ∑ k ∈ Finset.range j, (stoppedProcess (stoppedProcess X (ρ (k + 1))) (ρ (k + 1)) t ω -
          stoppedProcess (stoppedProcess X (ρ (k + 1))) (ρ k) t ω) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hstop k (ρ (k + 1)), hstop k (ρ k)]
        ring
      _ = Kallenberg.Internal.Semimartingales.gluedProcess ρ (fun k ↦ stoppedProcess X (ρ (k + 1))) t ω :=
        (Kallenberg.Internal.Semimartingales.gluedProcess_eq_sum hmono hj.le).symm
      _ = X t ω - X 0 ω :=
        Kallenberg.Internal.Semimartingales.gluedProcess_stoppedProcess hmono htend (by simp [ρ]) X t
  let M' : ℝ≥0 → Ω → ℝ := fun t ω ↦ MG t ω + X 0 ω
  have hM'cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M' t ω := by
    filter_upwards [hMGcad] with ω hω
    exact hω.fun_add IsCadlag.const
  have hX0loc : IsLocalMartingale 𝓕 P (fun (_ : ℝ≥0) ω ↦ X 0 ω) :=
    Kallenberg.Internal.Semimartingales.isLocalMartingale_const_of_stronglyMeasurable (hX 0).stronglyMeasurable
  have hM'loc : IsLocalMartingale 𝓕 P M' :=
    IsLocalMartingale.add h𝓕 hMGloc hX0loc
      (hMGcad.mono fun _ h ↦ h.isRightContinuous) (.of_forall fun _ ↦ IsCadlag.const.isRightContinuous)
  have hAGeq : Indistinguishable P AG (fun t ω ↦ X t ω - M' t ω) := by
    filter_upwards [hsum] with ω hω t
    have h := hω t
    dsimp only [M']
    linear_combination h
  have hAGadapted : Adapted 𝓕 AG := by
    have hdiff : StronglyAdapted 𝓕 (fun t ω ↦ X t ω - M' t ω) := fun t ↦
      (hX t).stronglyMeasurable.sub (hM'loc.stronglyAdapted t)
    exact (stronglyAdapted_of_indistinguishable h𝓕 hdiff hAGeq.symm).adapted
  have hAGzero : ∀ᵐ ω ∂P, AG 0 ω = 0 := by
    refine .of_forall fun ω ↦ ?_
    simp only [AG, Kallenberg.Internal.Semimartingales.gluedProcess, stoppedProcess_zero_time, sub_self, tsum_zero]
  have hXeq : Indistinguishable P X (fun t ω ↦ M' t ω + AG t ω) := by
    filter_upwards [hsum] with ω hω t
    have h := hω t
    dsimp only [M']
    linear_combination -h
  exact ⟨M', AG, ⟨hX, hM'loc, hM'cad, hAGadapted, hAGcad, hAGzero, hAGfv, hXeq⟩⟩

end Kallenberg.Internal.StochasticIntegrators
