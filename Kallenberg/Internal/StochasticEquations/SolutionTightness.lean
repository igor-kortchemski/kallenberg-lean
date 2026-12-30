/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticEquations.WeakMartingaleSolutions
public import Kallenberg.Internal.StochasticEquations.BoundedSolutionsAndExplosion
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.FunctionalConvergence.ContinuousPathTightness
public import Kallenberg.FunctionalConvergence.ContinuousLimitTheorems
public import Kallenberg.StochasticCalculus.Inequalities
public import Kallenberg.Internal.StochasticCalculus.MartingaleExitEstimates

/-! # Tightness of the laws of solutions with bounded coefficients

The fourth moments of the increments of a solution with coefficients bounded by `K` are at most a
constant times `|t - s|²`, on every bounded interval. So the laws of a family of solutions with
coefficients bounded by `K` and tight initial laws are tight. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty BoundedContinuousFunction

universe u v

namespace Kallenberg.Internal.StochasticEquations

/-! ### Increments of a solution -/

private lemma setIntegral_Ioc_sub_eq {Ω : Type*} {f : ℝ≥0 → Ω → ℝ} {ω : Ω} {s t : ℝ≥0} (hst : s ≤ t)
    (hf_meas : Measurable fun u : ℝ≥0 => f u ω) {K : ℝ} (hf_bdd : ∀ u, |f u ω| ≤ K) :
    (∫ u in Set.Ioc 0 t, f u ω ∂lebesgueNNReal) - (∫ u in Set.Ioc 0 s, f u ω ∂lebesgueNNReal) =
      ∫ u in Set.Ioc s t, f u ω ∂lebesgueNNReal := by
  have hI0t_fin : lebesgueNNReal (Set.Ioc 0 t) ≠ ∞ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_ne_top
  have hI0t : IntegrableOn (fun u : ℝ≥0 => f u ω) (Set.Ioc 0 t) lebesgueNNReal :=
    Measure.integrableOn_of_bounded hI0t_fin hf_meas.aestronglyMeasurable
      (Eventually.of_forall hf_bdd)
  have hI0s : IntegrableOn (fun u : ℝ≥0 => f u ω) (Set.Ioc 0 s) lebesgueNNReal :=
    hI0t.mono_set (Set.Ioc_subset_Ioc_right hst)
  have hIst : IntegrableOn (fun u : ℝ≥0 => f u ω) (Set.Ioc s t) lebesgueNNReal :=
    hI0t.mono_set (by intro x hx; exact ⟨lt_of_le_of_lt bot_le hx.1, hx.2⟩)
  have hunion : Set.Ioc 0 s ∪ Set.Ioc s t = Set.Ioc (0 : ℝ≥0) t :=
    Set.Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ s from bot_le) hst
  have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) s) (Set.Ioc s t) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact (not_lt_of_ge hx1.2) hx2.1
  have hunion_int := setIntegral_union hdisj measurableSet_Ioc hI0s hIst (μ := lebesgueNNReal) (f := fun u : ℝ≥0 => f u ω)
  rw [hunion] at hunion_int
  linarith

private lemma isCovariation_congr_time_isCov {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M V J : ℝ≥0 → Ω → ℝ}
    (hJ : IsStochasticIntegral 𝓕 P M V J)
    (hMtime : IsCovariation 𝓕 P M M (fun t _ => (t : ℝ))) :
    IsCovariation 𝓕 P J J (fun u ω => ∫ r in Set.Ioc 0 u, V r ω * V r ω ∂lebesgueNNReal) := by
  have h0 := Kallenberg.Internal.StochasticCalculus.isCovariation_isStochasticIntegral h𝓕 hJ hJ hMtime
  refine Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 h0 (Indistinguishable.refl P J) (Indistinguishable.refl P J) ?_
  filter_upwards with ω u
  exact Kallenberg.Internal.BrownianCalculus.finiteVariationIntegral_time_eq_integral u ω

/-- The uniform fourth-moment increment constant for one coordinate. -/
private noncomputable def coordinateConstant (r : ℕ) (K : ℝ) (N : ℝ≥0) (c : ℝ≥0) : ℝ≥0 :=
  16 * ((r : ℝ≥0) ^ 4 * (c * (Real.toNNReal (K ^ 2)) ^ 2) + Real.toNNReal (K ^ 4) * N ^ 2)

/-- The uniform fourth-moment increment constant for the vector process. -/
private noncomputable def incrementConstant (d r : ℕ) (K : ℝ) (N : ℝ≥0) (c : ℝ≥0) : ℝ≥0 :=
  (d : ℝ≥0) ^ 4 * coordinateConstant r K N c

private lemma stochasticIntegral_increment_bound {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M V J : ℝ≥0 → Ω → ℝ}
    (hMtime : IsCovariation 𝓕 P M M (fun t _ => (t : ℝ)))
    (hJ : IsStochasticIntegral 𝓕 P M V J) (c : ℝ≥0)
    (hBDG : ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
      ∀ M Q : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P M →
        (∀ᵐ ω ∂P, M 0 ω = 0) → IsCovariation 𝓕 P M M Q →
          ∫⁻ ω, totalSup M ω ^ (4 : ℝ) ∂P ≤
            c * ∫⁻ ω, terminalValue Q ω ^ (4 / 2 : ℝ) ∂P)
    {K : ℝ} (hK : 0 ≤ K) (hVbdd : ∀ u ω, |V u ω| ≤ K) :
    ∀ s t : ℝ≥0, s ≤ t →
      ∫⁻ ω, ‖J t ω - J s ω‖ₑ ^ (4 : ℝ) ∂P ≤
        (c * (Real.toNNReal (K ^ 2)) ^ 2) * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) := by
  let Q : ℝ≥0 → Ω → ℝ := fun u ω => ∫ r in Set.Ioc 0 u, V r ω * V r ω ∂lebesgueNNReal
  have hQ : IsCovariation 𝓕 P J J Q := isCovariation_congr_time_isCov h𝓕 hJ hMtime
  have hVmeas (ω : Ω) : Measurable fun u : ℝ≥0 => V u ω := by
    have hm := ProbabilityTheory.IsStronglyProgressive.measurable_uncurry hJ.integrand.isStronglyProgressive
    exact hm.comp (measurable_id.prodMk measurable_const)
  have hQmono (ω : Ω) : Monotone fun u => Q u ω := by
    intro a b hab
    have hfmeas : Measurable fun u : ℝ≥0 => V u ω * V u ω := (hVmeas ω).mul (hVmeas ω)
    have hfbdd : ∀ u, |V u ω * V u ω| ≤ K ^ 2 := by
      intro u
      rw [abs_mul, sq]
      exact mul_le_mul (hVbdd u ω) (hVbdd u ω) (abs_nonneg _) hK
    have h := setIntegral_Ioc_sub_eq (f := fun u _ => V u ω * V u ω) (ω := ω) hab hfmeas hfbdd
    -- h: Q b - Q a = ∫ Ioc a b V^2
    have hnonneg : 0 ≤ ∫ u in Set.Ioc a b, V u ω * V u ω ∂lebesgueNNReal := by
      refine setIntegral_nonneg measurableSet_Ioc fun u _ => ?_
      exact mul_self_nonneg (V u ω)
    linarith
  have hQbound (ω : Ω) {a b : ℝ≥0} (hab : a ≤ b) : Q b ω - Q a ω ≤ K ^ 2 * ((b : ℝ) - (a : ℝ)) := by
    have hfmeas : Measurable fun u : ℝ≥0 => V u ω * V u ω := (hVmeas ω).mul (hVmeas ω)
    have hfbdd : ∀ u, |V u ω * V u ω| ≤ K ^ 2 := by
      intro u
      rw [abs_mul, sq]
      exact mul_le_mul (hVbdd u ω) (hVbdd u ω) (abs_nonneg _) hK
    have h := setIntegral_Ioc_sub_eq (f := fun u _ => V u ω * V u ω) (ω := ω) hab hfmeas hfbdd
    rw [h]
    have hfin : lebesgueNNReal (Set.Ioc a b) < ∞ := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      exact ENNReal.coe_lt_top
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal) (s := Set.Ioc a b)
      (f := fun u : ℝ≥0 => V u ω * V u ω) hfin (fun u _ => by rw [Real.norm_eq_abs]; exact hfbdd u)
    have hreal : Measure.real lebesgueNNReal (Set.Ioc a b) = (b : ℝ) - (a : ℝ) := by
      rw [measureReal_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc,
        ENNReal.toReal_sub_of_le (by exact_mod_cast hab) ENNReal.coe_ne_top,
        ENNReal.coe_toReal, ENNReal.coe_toReal]
    rw [hreal] at hnorm
    have hnonneg : 0 ≤ ∫ u in Set.Ioc a b, V u ω * V u ω ∂lebesgueNNReal := by
      refine setIntegral_nonneg measurableSet_Ioc fun u _ => ?_
      exact mul_self_nonneg (V u ω)
    exact (le_abs_self _).trans hnorm
  let C : ℝ≥0 := c * (Real.toNNReal (K ^ 2)) ^ (2 : ℕ)
  intro s t hst
  change ∫⁻ ω, ‖J t ω - J s ω‖ₑ ^ (4 : ℝ) ∂P ≤
    (C : ℝ≥0∞) * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ)
  let Qrest : ℝ≥0 → Ω → ℝ := fun u ω => Q u ω - stoppedProcess Q (fun _ : Ω => (s : WithTop ℝ≥0)) u ω
  have hQrest : IsCovariation 𝓕 P (fun u ω => J u ω - stoppedProcess J (fun _ : Ω => (s : WithTop ℝ≥0)) u ω)
      (fun u ω => J u ω - stoppedProcess J (fun _ : Ω => (s : WithTop ℝ≥0)) u ω) Qrest :=
    Kallenberg.Internal.StochasticCalculus.isCovariation_restart h𝓕 hJ.isContinuousLocalMartingale hQ
      (isStoppingTime_const 𝓕 s)
  let Kproc : ℝ≥0 → Ω → ℝ := fun u ω => J u ω - stoppedProcess J (fun _ : Ω => (s : WithTop ℝ≥0)) u ω
  have hKproc : IsContinuousLocalMartingale 𝓕 P Kproc :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.sub h𝓕 hJ.isContinuousLocalMartingale
      (Kallenberg.Internal.StochasticCalculus.isContinuousLocalMartingale_stoppedProcess h𝓕 hJ.isContinuousLocalMartingale
        (isStoppingTime_const 𝓕 s))
  have hStp := (Kallenberg.Internal.StochasticCalculus.isCovariation_stoppedProcess h𝓕 hKproc hKproc hQrest
    (isStoppingTime_const 𝓕 t)).2
  have hMcont : IsContinuousLocalMartingale 𝓕 P (stoppedProcess Kproc (fun _ : Ω => (t : WithTop ℝ≥0))) :=
    Kallenberg.Internal.StochasticCalculus.isContinuousLocalMartingale_stoppedProcess h𝓕 hKproc (isStoppingTime_const 𝓕 t)
  have hM0 : ∀ᵐ ω ∂P, stoppedProcess Kproc (fun _ : Ω => (t : WithTop ℝ≥0)) 0 ω = 0 := by
    filter_upwards [hJ.zero] with ω hω
    simp only [Kproc, Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time, hω, sub_self]
  have hbdg := hBDG Ω m P 𝓕 h𝓕 _ _ hMcont hM0 hStp
  -- bound terminalValue of stopped Qrest by ofReal (K^2 * (t-s))
  have hterm_bound : ∀ᵐ ω ∂P,
      terminalValue (stoppedProcess Qrest (fun _ : Ω => (t : WithTop ℝ≥0))) ω ≤
        ENNReal.ofReal (K ^ 2 * ((t : ℝ) - (s : ℝ))) := by
    filter_upwards with ω
    refine iSup_le fun u => ?_
    simp only [stoppedProcess, Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
    refine ENNReal.ofReal_le_ofReal ?_
    have hminle : min u t ≤ t := min_le_right _ _
    have hQrest_formula : Qrest (min u t) ω = Q (min u t) ω - Q (min (min u t) s) ω := by
      simp only [Qrest, stoppedProcess, Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
    rw [hQrest_formula]
    -- Qrest (min u t) ≤ Q t - Q s because Q monotone and min u t = u ≤? split
    have hmono := hQmono ω
    by_cases hus : u ≤ s
    · have hminu : min u t = u := min_eq_left (hus.trans hst)
      have hmins : min u s = u := min_eq_left hus
      rw [hminu, hmins, sub_self]
      exact mul_nonneg (sq_nonneg K) (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))
    · have hsu : s ≤ u := le_of_not_ge hus
      have hmin : min (min u t) s = s := by
        have : s ≤ min u t := le_min hsu hst
        exact min_eq_right this
      rw [hmin]
      have hle1 : Q (min u t) ω ≤ Q t ω := hmono hminle
      have hle2 : Q s ω ≤ Q (min u t) ω := hmono (le_min hsu hst)
      calc Q (min u t) ω - Q s ω ≤ Q t ω - Q s ω := by linarith
        _ ≤ K ^ 2 * ((t : ℝ) - (s : ℝ)) := hQbound ω hst
  have hIntTerm : ∫⁻ ω, terminalValue (stoppedProcess Qrest (fun _ : Ω => (t : WithTop ℝ≥0))) ω ^ (4 / 2 : ℝ) ∂P ≤
      (ENNReal.ofReal (K ^ 2 * ((t : ℝ) - (s : ℝ)))) ^ (2 : ℝ) := by
    rw [show (4 / 2 : ℝ) = 2 by norm_num]
    calc ∫⁻ ω, terminalValue (stoppedProcess Qrest (fun _ : Ω => (t : WithTop ℝ≥0))) ω ^ (2 : ℝ) ∂P
        ≤ ∫⁻ _, (ENNReal.ofReal (K ^ 2 * ((t : ℝ) - (s : ℝ)))) ^ (2 : ℝ) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hterm_bound] with ω hω
          gcongr
      _ = (ENNReal.ofReal (K ^ 2 * ((t : ℝ) - (s : ℝ)))) ^ (2 : ℝ) := by simp
  have hTot : ∫⁻ ω, totalSup (stoppedProcess Kproc (fun _ : Ω => (t : WithTop ℝ≥0))) ω ^ (4 : ℝ) ∂P ≤
      c * (ENNReal.ofReal (K ^ 2 * ((t : ℝ) - (s : ℝ)))) ^ (2 : ℝ) := by
    calc _ ≤ c * ∫⁻ ω, terminalValue (stoppedProcess Qrest (fun _ : Ω => (t : WithTop ℝ≥0))) ω ^ (4 / 2 : ℝ) ∂P := hbdg
      _ ≤ c * (ENNReal.ofReal (K ^ 2 * ((t : ℝ) - (s : ℝ)))) ^ (2 : ℝ) := by gcongr
  have hpoint : ∀ᵐ ω ∂P, ‖J t ω - J s ω‖ₑ ^ (4 : ℝ) ≤
      totalSup (stoppedProcess Kproc (fun _ : Ω => (t : WithTop ℝ≥0))) ω ^ (4 : ℝ) := by
    filter_upwards with ω
    have hEq : stoppedProcess Kproc (fun _ : Ω => (t : WithTop ℝ≥0)) t ω = J t ω - J s ω := by
      simp only [Kproc, stoppedProcess, Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
      simp only [min_self, min_eq_right hst]
    calc ‖J t ω - J s ω‖ₑ ^ (4 : ℝ)
        = ‖stoppedProcess Kproc (fun _ : Ω => (t : WithTop ℝ≥0)) t ω‖ₑ ^ (4 : ℝ) := by rw [hEq]
      _ ≤ totalSup (stoppedProcess Kproc (fun _ : Ω => (t : WithTop ℝ≥0))) ω ^ (4 : ℝ) := by
          gcongr
          exact le_iSup (fun r => ‖stoppedProcess Kproc (fun _ : Ω => (t : WithTop ℝ≥0)) r ω‖ₑ) t
  have hL : ∫⁻ ω, ‖J t ω - J s ω‖ₑ ^ (4 : ℝ) ∂P ≤
      c * (ENNReal.ofReal (K ^ 2 * ((t : ℝ) - (s : ℝ)))) ^ (2 : ℝ) := by
    calc _ ≤ ∫⁻ ω, totalSup (stoppedProcess Kproc (fun _ : Ω => (t : WithTop ℝ≥0))) ω ^ (4 : ℝ) ∂P :=
          lintegral_mono_ae hpoint
      _ ≤ _ := hTot
  have hreal_eq : ENNReal.ofReal (K ^ 2 * ((t - s : ℝ≥0) : ℝ)) =
      ENNReal.ofReal (K ^ 2) * ((t - s : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (sq_nonneg K)]
  have hsq : (ENNReal.ofReal (K ^ 2) * ((t - s : ℝ≥0) : ℝ≥0∞)) ^ (2 : ℝ) =
      (ENNReal.ofReal (K ^ 2)) ^ (2 : ℝ) * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  have hL' : ∫⁻ ω, ‖J t ω - J s ω‖ₑ ^ (4 : ℝ) ∂P ≤
      (c : ℝ≥0∞) * ((ENNReal.ofReal (K ^ 2)) ^ (2 : ℝ) * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ)) := by
    have htsR : ((t : ℝ) - (s : ℝ)) = ((t - s : ℝ≥0) : ℝ) := by rw [NNReal.coe_sub hst]
    rw [htsR] at hL
    rwa [hreal_eq, hsq] at hL
  have hCeq : (C : ℝ≥0∞) = (c : ℝ≥0∞) * (ENNReal.ofReal (K ^ 2)) ^ (2 : ℝ) := by
    have hcoeeq : ENNReal.ofReal (K ^ 2) = ((Real.toNNReal (K ^ 2) : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (sq_nonneg K)]
    dsimp [C]
    rw [hcoeeq]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  rw [hCeq]
  calc _ ≤ (c : ℝ≥0∞) * ((ENNReal.ofReal (K ^ 2)) ^ (2 : ℝ) * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ)) := hL'
    _ = (c : ℝ≥0∞) * (ENNReal.ofReal (K ^ 2)) ^ (2 : ℝ) * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) := by ring

private lemma lintegral_coordinate_increment_rpow_four_le {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {d r : ℕ} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hSol : IsSDESolution σ b 𝓕 P B X)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hKbdd : ∀ u x, (∀ a c, |σ u x a c| ≤ K) ∧ (∀ a, |b u x a| ≤ K))
    (c : ℝ≥0) (hBDG : ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
      ∀ M Q : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P M →
        (∀ᵐ ω ∂P, M 0 ω = 0) → IsCovariation 𝓕 P M M Q →
          ∫⁻ ω, totalSup M ω ^ (4 : ℝ) ∂P ≤
            c * ∫⁻ ω, terminalValue Q ω ^ (4 / 2 : ℝ) ∂P)
    (N : ℝ≥0) (i : Fin d) :
    ∀ s t : ℝ≥0, s ≤ t → t ≤ N →
      ∫⁻ ω, ‖X ω t i - X ω s i‖ₑ ^ (4 : ℝ) ∂P ≤
        (coordinateConstant r K N c : ℝ≥0∞) * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) := by
  obtain ⟨hRC, hComp, hB, hXad, hInt, J, hJ, hEq⟩ := (isSDESolution_iff hσ hb).1 hSol
  let K0 : ℝ := K
  let Cstoch : ℝ≥0 := c * (Real.toNNReal (K ^ 2)) ^ 2
  have hCij (j : Fin r) : ∀ s t : ℝ≥0, s ≤ t →
      ∫⁻ ω, ‖J i j t ω - J i j s ω‖ₑ ^ (4 : ℝ) ∂P ≤
        Cstoch * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) := by
    have hBcov := (Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec hComp hB).2 j j
    have hBcov' : IsCovariation 𝓕 P (fun t ω => (B ω) t j) (fun t ω => (B ω) t j)
        (fun t _ => (t : ℝ)) := by
      simpa using hBcov
    exact stochasticIntegral_increment_bound hComp hBcov' (hJ i j) c hBDG hK0
      (fun u ω => (hKbdd u (X ω)).1 i j)
  let Cσ : ℝ≥0 := Cstoch
  let Cd : ℝ≥0 := Real.toNNReal (K ^ 4) * N ^ 2
  have hCcoord : coordinateConstant r K N c = 16 * ((r : ℝ≥0) ^ 4 * Cσ + Cd) := by
    dsimp [coordinateConstant, Cσ, Cd, Cstoch]
  intro s t hst htN
  let dlt : ℝ≥0 := t - s
  have hd_le_N : dlt ≤ N := (tsub_le_self).trans htN
  have hdrift_ae : ∀ᵐ ω ∂P,
      ‖(∫ u in Set.Ioc 0 t, b u (X ω) i ∂lebesgueNNReal) -
        (∫ u in Set.Ioc 0 s, b u (X ω) i ∂lebesgueNNReal)‖ₑ ≤
        ENNReal.ofReal K0 * (dlt : ℝ≥0∞) := by
    filter_upwards with ω
    have hbmeas : Measurable fun u : ℝ≥0 => b u (X ω) i := by
      have hm : Measurable (Function.uncurry b) :=
        (IsProgressiveFunctional.stronglyMeasurable_uncurry hb).measurable
      exact (continuous_apply i).measurable.comp
        (hm.comp (measurable_id.prodMk measurable_const))
    have hdiff := setIntegral_Ioc_sub_eq (f := fun u _ => b u (X ω) i) (ω := ω) hst
      hbmeas (fun u => (hKbdd u (X ω)).2 i)
    rw [hdiff]
    have hfin : lebesgueNNReal (Set.Ioc s t) < ∞ := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      exact ENNReal.coe_lt_top
    have hnorm := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal) (s := Set.Ioc s t)
      (f := fun u : ℝ≥0 => b u (X ω) i) hfin
      (fun u _ => by rw [Real.norm_eq_abs]; exact (hKbdd u (X ω)).2 i)
    have hreal : Measure.real lebesgueNNReal (Set.Ioc s t) = (t : ℝ) - (s : ℝ) := by
      rw [measureReal_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc,
        ENNReal.toReal_sub_of_le (by exact_mod_cast hst) ENNReal.coe_ne_top,
        ENNReal.coe_toReal, ENNReal.coe_toReal]
    rw [hreal] at hnorm
    have hreal2 : ‖∫ u in Set.Ioc s t, b u (X ω) i ∂lebesgueNNReal‖ₑ ≤
        ENNReal.ofReal K0 * (dlt : ℝ≥0∞) := by
      rw [Real.enorm_eq_ofReal_abs]
      have hle : |∫ u in Set.Ioc s t, b u (X ω) i ∂lebesgueNNReal| ≤ K0 * ((t : ℝ) - (s : ℝ)) := by
        simpa [Real.norm_eq_abs] using hnorm
      have hd : (dlt : ℝ≥0∞) = ENNReal.ofReal ((t : ℝ) - (s : ℝ)) := by
        dsimp [dlt]
        have hsub : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - (s : ℝ) := NNReal.coe_sub hst
        rw [← hsub]
        exact (ENNReal.ofReal_coe_nnreal).symm
      rw [hd, ← ENNReal.ofReal_mul hK0]
      exact ENNReal.ofReal_le_ofReal hle
    exact hreal2
  have hpoint : ∀ᵐ ω ∂P,
      ‖X ω t i - X ω s i‖ₑ ≤
        (∑ j : Fin r, (‖J i j t ω - J i j s ω‖ₑ)) + ENNReal.ofReal K0 * (dlt : ℝ≥0∞) := by
    filter_upwards [hEq, hdrift_ae] with ω hω hωd
    have hdiff : X ω t i - X ω s i =
        (∑ j : Fin r, (J i j t ω - J i j s ω)) +
          ((∫ u in Set.Ioc 0 t, b u (X ω) i ∂lebesgueNNReal) -
            (∫ u in Set.Ioc 0 s, b u (X ω) i ∂lebesgueNNReal)) := by
      have ht := hω t i
      have hs := hω s i
      rw [ht, hs, Finset.sum_sub_distrib]
      ring
    rw [hdiff]
    calc ‖(∑ j : Fin r, (J i j t ω - J i j s ω)) +
          ((∫ u in Set.Ioc 0 t, b u (X ω) i ∂lebesgueNNReal) -
            (∫ u in Set.Ioc 0 s, b u (X ω) i ∂lebesgueNNReal))‖ₑ
        ≤ ‖∑ j : Fin r, (J i j t ω - J i j s ω)‖ₑ +
            ‖(∫ u in Set.Ioc 0 t, b u (X ω) i ∂lebesgueNNReal) -
              (∫ u in Set.Ioc 0 s, b u (X ω) i ∂lebesgueNNReal)‖ₑ := enorm_add_le _ _
      _ ≤ (∑ j : Fin r, (‖J i j t ω - J i j s ω‖ₑ)) + ENNReal.ofReal K0 * (dlt : ℝ≥0∞) := by
          exact add_le_add (enorm_sum_le _ _) hωd
  have hpow_bound : ∀ᵐ ω ∂P,
      ‖X ω t i - X ω s i‖ₑ ^ (4 : ℝ) ≤
        16 * ((r : ℝ≥0∞) ^ (3 : ℝ) * ∑ j : Fin r,
            ‖J i j t ω - J i j s ω‖ₑ ^ (4 : ℝ) +
          (ENNReal.ofReal K0 * (dlt : ℝ≥0∞)) ^ (4 : ℝ)) := by
    filter_upwards [hpoint] with ω hω
    have h1 := ENNReal.rpow_le_rpow hω (by norm_num : (0 : ℝ) ≤ 4)
    have h2 := ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow
      (∑ j : Fin r, (‖J i j t ω - J i j s ω‖ₑ)) (ENNReal.ofReal K0 * (dlt : ℝ≥0∞))
      (by norm_num : (0 : ℝ) ≤ 4)
    have h3 := ENNReal.rpow_sum_le_const_mul_sum_rpow
      (s := Finset.univ) (f := fun j : Fin r => ‖J i j t ω - J i j s ω‖ₑ)
      (p := 4) (by norm_num : (1 : ℝ) ≤ 4)
    have h2p : (2 : ℝ≥0∞) ^ (4 : ℝ) = 16 := by norm_num
    rw [h2p] at h2
    have hcard : ((Finset.univ : Finset (Fin r)).card : ℝ≥0∞) = (r : ℝ≥0∞) := by simp
    have h3' : (∑ j : Fin r, (‖J i j t ω - J i j s ω‖ₑ)) ^ (4 : ℝ) ≤
        (r : ℝ≥0∞) ^ (3 : ℝ) * ∑ j : Fin r, ‖J i j t ω - J i j s ω‖ₑ ^ (4 : ℝ) := by
      simpa [hcard, show (4 : ℝ) - 1 = 3 by norm_num] using h3
    calc ‖X ω t i - X ω s i‖ₑ ^ (4 : ℝ)
        ≤ ((∑ j : Fin r, (‖J i j t ω - J i j s ω‖ₑ)) +
            ENNReal.ofReal K0 * (dlt : ℝ≥0∞)) ^ (4 : ℝ) := h1
      _ ≤ 16 * ((∑ j : Fin r, (‖J i j t ω - J i j s ω‖ₑ)) ^ (4 : ℝ) +
            (ENNReal.ofReal K0 * (dlt : ℝ≥0∞)) ^ (4 : ℝ)) := h2
      _ ≤ 16 * ((r : ℝ≥0∞) ^ (3 : ℝ) * ∑ j : Fin r,
            ‖J i j t ω - J i j s ω‖ₑ ^ (4 : ℝ) +
          (ENNReal.ofReal K0 * (dlt : ℝ≥0∞)) ^ (4 : ℝ)) := by gcongr
  have hIntJ : ∀ j : Fin r,
      ∫⁻ ω, ‖J i j t ω - J i j s ω‖ₑ ^ (4 : ℝ) ∂P ≤
        Cstoch * (dlt : ℝ≥0∞) ^ (2 : ℝ) := by
    intro j
    have hle := hCij j s t hst
    have hd : ((t - s : ℝ≥0) : ℝ≥0∞) = (dlt : ℝ≥0∞) := rfl
    rwa [hd] at hle
  have hmeasTerm (j : Fin r) : Measurable fun ω => ‖J i j t ω - J i j s ω‖ₑ ^ (4 : ℝ) := by
    have hJt : Measurable fun ω => J i j t ω :=
      ((hJ i j).isContinuousLocalMartingale.stronglyAdapted t).measurable.mono (𝓕.le t) le_rfl
    have hJs : Measurable fun ω => J i j s ω :=
      ((hJ i j).isContinuousLocalMartingale.stronglyAdapted s).measurable.mono (𝓕.le s) le_rfl
    exact (hJt.sub hJs).enorm.pow_const (4 : ℝ)
  have hmeas_sum : AEMeasurable (fun ω => ∑ j : Fin r, ‖J i j t ω - J i j s ω‖ₑ ^ (4 : ℝ)) P :=
    (Finset.measurable_fun_sum (Finset.univ : Finset (Fin r)) fun j _ => hmeasTerm j).aemeasurable
  have hIntSum : ∫⁻ ω, (∑ j : Fin r, ‖J i j t ω - J i j s ω‖ₑ ^ (4 : ℝ)) ∂P ≤
      (r : ℝ≥0∞) * Cσ * (dlt : ℝ≥0∞) ^ (2 : ℝ) := by
    rw [lintegral_finsetSum Finset.univ (fun j _ => hmeasTerm j)]
    calc ∑ j : Fin r, ∫⁻ ω, ‖J i j t ω - J i j s ω‖ₑ ^ (4 : ℝ) ∂P
        ≤ ∑ j : Fin r, Cstoch * (dlt : ℝ≥0∞) ^ (2 : ℝ) := Finset.sum_le_sum fun j _ => hIntJ j
      _ = (r : ℝ≥0∞) * Cσ * (dlt : ℝ≥0∞) ^ (2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul]
          ring
  have hIntDrift : ∫⁻ ω, (ENNReal.ofReal K0 * (dlt : ℝ≥0∞)) ^ (4 : ℝ) ∂P ≤
      (Cd : ℝ≥0∞) * (dlt : ℝ≥0∞) ^ (2 : ℝ) := by
    have hconst : (fun ω : Ω => (ENNReal.ofReal K0 * (dlt : ℝ≥0∞)) ^ (4 : ℝ)) =
        fun _ => (ENNReal.ofReal K0 * (dlt : ℝ≥0∞)) ^ (4 : ℝ) := rfl
    rw [hconst, lintegral_const, measure_univ, mul_one]
    have h4 : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h4, h2, ENNReal.rpow_natCast, ENNReal.rpow_natCast]
    have htoNN : ((Real.toNNReal K0 : ℝ≥0) ^ 4 : ℝ≥0) = Real.toNNReal (K0 ^ 4) := by
      apply NNReal.eq
      rw [NNReal.coe_pow, Real.coe_toNNReal K0 hK0, Real.coe_toNNReal (K0 ^ 4) (by positivity)]
    have hKpow : (ENNReal.ofReal K0) ^ (4 : ℕ) = ((Real.toNNReal (K0 ^ 4)) : ℝ≥0∞) := by
      have hK4 : ENNReal.ofReal K0 = ((Real.toNNReal K0 : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal K0 hK0]
      rw [hK4, ← ENNReal.coe_pow, htoNN]
    rw [mul_pow, hKpow]
    have hCdcoe : ((Cd : ℝ≥0) : ℝ≥0∞) = ((Real.toNNReal (K0 ^ 4)) : ℝ≥0∞) * ((N : ℝ≥0) : ℝ≥0∞) ^ 2 := by
      dsimp [Cd]
    rw [hCdcoe]
    have hd2 : (dlt : ℝ≥0∞) ^ 4 = (dlt : ℝ≥0∞) ^ 2 * (dlt : ℝ≥0∞) ^ 2 := by ring
    rw [hd2]
    have hd2N : (dlt : ℝ≥0∞) ^ 2 ≤ (N : ℝ≥0∞) ^ 2 := by
      gcongr
    rw [mul_assoc ((Real.toNNReal (K0 ^ 4)) : ℝ≥0∞) ((N : ℝ≥0∞) ^ 2) ((dlt : ℝ≥0∞) ^ 2)]
    gcongr
  have hmeasF : AEMeasurable (fun ω => (r : ℝ≥0∞) ^ (3 : ℝ) * (∑ j : Fin r,
        ‖J i j t ω - J i j s ω‖ₑ ^ (4 : ℝ)) +
      (ENNReal.ofReal K0 * (dlt : ℝ≥0∞)) ^ (4 : ℝ)) P :=
    (AEMeasurable.const_mul hmeas_sum _).add aemeasurable_const
  calc ∫⁻ ω, ‖X ω t i - X ω s i‖ₑ ^ (4 : ℝ) ∂P
      ≤ ∫⁻ ω, 16 * ((r : ℝ≥0∞) ^ (3 : ℝ) * ∑ j : Fin r,
            ‖J i j t ω - J i j s ω‖ₑ ^ (4 : ℝ) +
          (ENNReal.ofReal K0 * (dlt : ℝ≥0∞)) ^ (4 : ℝ)) ∂P :=
        lintegral_mono_ae hpow_bound
    _ = 16 * ∫⁻ ω, ((r : ℝ≥0∞) ^ (3 : ℝ) * ∑ j : Fin r,
            ‖J i j t ω - J i j s ω‖ₑ ^ (4 : ℝ) +
          (ENNReal.ofReal K0 * (dlt : ℝ≥0∞)) ^ (4 : ℝ)) ∂P := by
        rw [lintegral_const_mul'' 16 hmeasF]
    _ = 16 * ((r : ℝ≥0∞) ^ (3 : ℝ) * ∫⁻ ω, (∑ j : Fin r,
            ‖J i j t ω - J i j s ω‖ₑ ^ (4 : ℝ)) ∂P +
          ∫⁻ ω, (ENNReal.ofReal K0 * (dlt : ℝ≥0∞)) ^ (4 : ℝ) ∂P) := by
        rw [lintegral_add_left' (AEMeasurable.const_mul hmeas_sum _),
          lintegral_const_mul'' _ hmeas_sum]
    _ ≤ 16 * ((r : ℝ≥0∞) ^ (3 : ℝ) * ((r : ℝ≥0∞) * Cσ * (dlt : ℝ≥0∞) ^ (2 : ℝ)) +
          (Cd : ℝ≥0∞) * (dlt : ℝ≥0∞) ^ (2 : ℝ)) := by gcongr
    _ = (coordinateConstant r K N c : ℝ≥0∞) * (dlt : ℝ≥0∞) ^ (2 : ℝ) := by
        rw [hCcoord]
        simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
        push_cast
        ring

private lemma enorm_pi_le_sum {d : ℕ} (v : Fin d → ℝ) :
    ‖v‖ₑ ≤ ∑ i : Fin d, ‖v i‖ₑ := by
  have hle : Finset.univ.sup (fun i : Fin d => ‖v i‖₊) ≤ ∑ i : Fin d, ‖v i‖₊ :=
    Finset.sup_le fun i _ =>
      Finset.single_le_sum_of_canonicallyOrdered (f := fun j : Fin d => ‖v j‖₊) (Finset.mem_univ i)
  calc ‖v‖ₑ = ((Finset.univ.sup fun i : Fin d => ‖v i‖₊ : ℝ≥0) : ℝ≥0∞) := by
        rw [enorm_eq_nnnorm, Pi.nnnorm_def (f := v)]
      _ ≤ ((∑ i : Fin d, ‖v i‖₊ : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hle
      _ = ∑ i : Fin d, ‖v i‖ₑ := by
        rw [ENNReal.ofNNReal_finsetSum]
        rfl

private lemma lintegral_edist_increment_rpow_four_le {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {d r : ℕ} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ} {X : Ω → C(ℝ≥0, Fin d → ℝ)}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hSol : IsSDESolution σ b 𝓕 P B X)
    (K : ℝ) (hK0 : 0 ≤ K)
    (hKbdd : ∀ u x, (∀ a c, |σ u x a c| ≤ K) ∧ (∀ a, |b u x a| ≤ K))
    (c : ℝ≥0) (hBDG : ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
      ∀ M Q : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P M →
        (∀ᵐ ω ∂P, M 0 ω = 0) → IsCovariation 𝓕 P M M Q →
          ∫⁻ ω, totalSup M ω ^ (4 : ℝ) ∂P ≤
            c * ∫⁻ ω, terminalValue Q ω ^ (4 / 2 : ℝ) ∂P)
    (N : ℝ≥0) :
    ∀ s t : ℝ≥0, s ≤ t → t ≤ N →
      ∫⁻ ω, edist (X ω s) (X ω t) ^ (4 : ℝ) ∂P ≤
        (incrementConstant d r K N c : ℝ≥0∞) * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) := by
  let Ccoord : ℝ≥0 := coordinateConstant r K N c
  have hCi (i : Fin d) : ∀ s t : ℝ≥0, s ≤ t → t ≤ N →
      ∫⁻ ω, ‖X ω t i - X ω s i‖ₑ ^ (4 : ℝ) ∂P ≤
        Ccoord * ((t - s : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) :=
    lintegral_coordinate_increment_rpow_four_le hσ hb hSol K hK0 hKbdd c hBDG N i
  let Cvec : ℝ≥0 := (d : ℝ≥0) ^ 4 * Ccoord
  intro s t hst htN
  let dlt : ℝ≥0 := t - s
  have hpoint : ∀ᵐ ω ∂P,
      edist (X ω s) (X ω t) ^ (4 : ℝ) ≤
        (d : ℝ≥0∞) ^ (3 : ℝ) * ∑ i : Fin d, ‖X ω t i - X ω s i‖ₑ ^ (4 : ℝ) := by
    filter_upwards with ω
    have hedist : edist (X ω s) (X ω t) = ‖X ω t - X ω s‖ₑ := by
      rw [edist_comm, edist_eq_enorm_sub]
    rw [hedist]
    have h1 := ENNReal.rpow_le_rpow (enorm_pi_le_sum (X ω t - X ω s)) (by norm_num : (0 : ℝ) ≤ 4)
    have h2 := ENNReal.rpow_sum_le_const_mul_sum_rpow
      (s := Finset.univ) (f := fun i : Fin d => ‖(X ω t - X ω s) i‖ₑ)
      (p := 4) (by norm_num : (1 : ℝ) ≤ 4)
    have hcard : ((Finset.univ : Finset (Fin d)).card : ℝ≥0∞) = (d : ℝ≥0∞) := by simp
    have h2' : (∑ i : Fin d, ‖(X ω t - X ω s) i‖ₑ) ^ (4 : ℝ) ≤
        (d : ℝ≥0∞) ^ (3 : ℝ) * ∑ i : Fin d, ‖(X ω t - X ω s) i‖ₑ ^ (4 : ℝ) := by
      simpa [hcard, show (4 : ℝ) - 1 = 3 by norm_num] using h2
    calc ‖X ω t - X ω s‖ₑ ^ (4 : ℝ)
        ≤ (∑ i : Fin d, ‖(X ω t - X ω s) i‖ₑ) ^ (4 : ℝ) := h1
      _ ≤ (d : ℝ≥0∞) ^ (3 : ℝ) * ∑ i : Fin d, ‖(X ω t - X ω s) i‖ₑ ^ (4 : ℝ) := h2'
      _ = (d : ℝ≥0∞) ^ (3 : ℝ) * ∑ i : Fin d, ‖X ω t i - X ω s i‖ₑ ^ (4 : ℝ) := by
          simp [Pi.sub_apply]
  have hmeas (i : Fin d) : Measurable fun ω => ‖X ω t i - X ω s i‖ₑ ^ (4 : ℝ) := by
    have hm := measurable_of_adapted_eval hSol.adapted
    have hcont_eval_t : Continuous fun x : C(ℝ≥0, Fin d → ℝ) => x t :=
      (continuous_eval (F := C(ℝ≥0, Fin d → ℝ)) (X := ℝ≥0) (Y := Fin d → ℝ)).comp
        ((continuous_id : Continuous fun x : C(ℝ≥0, Fin d → ℝ) => x).prodMk continuous_const)
    have hcont_eval_s : Continuous fun x : C(ℝ≥0, Fin d → ℝ) => x s :=
      (continuous_eval (F := C(ℝ≥0, Fin d → ℝ)) (X := ℝ≥0) (Y := Fin d → ℝ)).comp
        ((continuous_id : Continuous fun x : C(ℝ≥0, Fin d → ℝ) => x).prodMk continuous_const)
    have h1 : Measurable fun ω => X ω t i := (continuous_apply i).measurable.comp
      (hcont_eval_t.measurable.comp hm)
    have h2 : Measurable fun ω => X ω s i := (continuous_apply i).measurable.comp
      (hcont_eval_s.measurable.comp hm)
    exact (h1.sub h2).enorm.pow_const (4 : ℝ)
  have hIntSum : ∫⁻ ω, (∑ i : Fin d, ‖X ω t i - X ω s i‖ₑ ^ (4 : ℝ)) ∂P ≤
      (d : ℝ≥0∞) * Ccoord * (dlt : ℝ≥0∞) ^ (2 : ℝ) := by
    rw [lintegral_finsetSum Finset.univ (fun i _ => hmeas i)]
    calc ∑ i : Fin d, ∫⁻ ω, ‖X ω t i - X ω s i‖ₑ ^ (4 : ℝ) ∂P
        ≤ ∑ i : Fin d, Ccoord * (dlt : ℝ≥0∞) ^ (2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hle := hCi i s t hst htN
          have hdt : ((t - s : ℝ≥0) : ℝ≥0∞) = (dlt : ℝ≥0∞) := rfl
          rwa [hdt] at hle
      _ = (d : ℝ≥0∞) * Ccoord * (dlt : ℝ≥0∞) ^ (2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          simp only [nsmul_eq_mul]
          ring
  have hmeasSum : AEMeasurable (fun ω => ∑ i : Fin d, ‖X ω t i - X ω s i‖ₑ ^ (4 : ℝ)) P :=
    (Finset.measurable_fun_sum (Finset.univ : Finset (Fin d)) fun i _ => hmeas i).aemeasurable
  calc ∫⁻ ω, edist (X ω s) (X ω t) ^ (4 : ℝ) ∂P
      ≤ ∫⁻ ω, (d : ℝ≥0∞) ^ (3 : ℝ) * ∑ i : Fin d, ‖X ω t i - X ω s i‖ₑ ^ (4 : ℝ) ∂P :=
        lintegral_mono_ae hpoint
    _ = (d : ℝ≥0∞) ^ (3 : ℝ) * ∫⁻ ω, (∑ i : Fin d, ‖X ω t i - X ω s i‖ₑ ^ (4 : ℝ)) ∂P := by
        rw [lintegral_const_mul'' _ hmeasSum]
    _ ≤ (d : ℝ≥0∞) ^ (3 : ℝ) * ((d : ℝ≥0∞) * Ccoord * (dlt : ℝ≥0∞) ^ (2 : ℝ)) := by gcongr
    _ = (incrementConstant d r K N c : ℝ≥0∞) * (dlt : ℝ≥0∞) ^ (2 : ℝ) := by
        dsimp [incrementConstant, Cvec, Ccoord]
        simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
        ring

/-- The truncated norm map `s ↦ min ‖s‖ N` is `1`-Lipschitz. -/
private lemma sub_min_norm_le_dist {s t : EuclideanSpace ℝ (Fin 1)} {N : ℝ≥0}
    (h : min (Real.toNNReal ‖s‖) N ≤ min (Real.toNNReal ‖t‖) N) :
    ((min (Real.toNNReal ‖t‖) N - min (Real.toNNReal ‖s‖) N : ℝ≥0) : ℝ) ≤ dist s t := by
  have hcoesub : ((min (Real.toNNReal ‖t‖) N - min (Real.toNNReal ‖s‖) N : ℝ≥0) : ℝ) =
      min ‖t‖ (N : ℝ) - min ‖s‖ (N : ℝ) := by
    rw [NNReal.coe_sub h]
    simp [NNReal.coe_min]
  rw [hcoesub]
  have hle_abs : |min ‖t‖ (N : ℝ) - min ‖s‖ (N : ℝ)| ≤ dist s t := by
    have hm := abs_min_sub_min_le_max ‖s‖ (N : ℝ) ‖t‖ (N : ℝ)
    have hmax : |min ‖s‖ (N : ℝ) - min ‖t‖ (N : ℝ)| ≤ |‖s‖ - ‖t‖| := by
      simpa [sub_self, abs_zero] using hm
    rw [abs_sub_comm]
    refine hmax.trans ?_
    rw [dist_eq_norm]
    exact abs_norm_sub_norm_le s t
  exact (le_abs_self _).trans hle_abs

/-- Tightness of the laws of a family of SDE solutions with bounded coefficients and tight initial
laws. -/
theorem isTightMeasureSet_solutions {ι : Type v} {Ω : ι → Type u} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure[m i] (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {d r : ℕ}
    {σ : ι → ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ι → ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    {𝓕 : ∀ i, Filtration ℝ≥0 (m i)}
    {B : ∀ i, Ω i → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    {X : ∀ i, Ω i → C(ℝ≥0, Fin d → ℝ)}
    (hσ : ∀ i, IsProgressiveFunctional (σ i)) (hb : ∀ i, IsProgressiveFunctional (b i))
    {K : ℝ} (hK0 : 0 ≤ K)
    (hbdd : ∀ i t x, (∀ a c, |σ i t x a c| ≤ K) ∧ ∀ a, |b i t x a| ≤ K)
    (hSol : ∀ i, IsSDESolution (σ i) (b i) (𝓕 i) (P i) (B i) (X i))
    (htight : IsTightMeasureSet (Set.range fun i => (P i).map fun ω => X i ω 0)) :
    IsTightMeasureSet (Set.range fun i => (P i).map (X i)) := by
  classical
  obtain ⟨c, hc, hBDGall⟩ := Kallenberg.exists_lintegral_totalSup_rpow_le (p := 4) four_pos
  have hBDG : ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous], 𝓕.IsCompleteFor P →
      ∀ M Q : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P M →
        (∀ᵐ ω ∂P, M 0 ω = 0) → IsCovariation 𝓕 P M M Q →
          ∫⁻ ω, totalSup M ω ^ (4 : ℝ) ∂P ≤
            c * ∫⁻ ω, terminalValue Q ω ^ (4 / 2 : ℝ) ∂P := by
    intro Ω₀ m₀ P₀ _ 𝓕₀ _ h𝓕₀ M Q hM hM0 hQ
    exact (hBDGall Ω₀ m₀ P₀ 𝓕₀ h𝓕₀ M Q hM hM0 hQ).1
  let φ : ℝ≥0 → C(EuclideanSpace ℝ (Fin 1), ℝ≥0) := fun N =>
    ⟨fun s => min (Real.toNNReal ‖s‖) N,
      (continuous_real_toNNReal.comp continuous_norm).min continuous_const⟩
  let Y : ℝ≥0 → ∀ i, Ω i → C(EuclideanSpace ℝ (Fin 1), Fin d → ℝ) :=
    fun N i ω => (X i ω).comp (φ N)
  have hYmeas (N : ℝ≥0) (i : ι) : AEMeasurable (Y N i) (P i) := by
    have hm : Measurable (X i) := measurable_of_adapted_eval (hSol i).adapted
    exact ((ContinuousMap.continuous_precomp (φ N)).measurable.comp hm).aemeasurable
  have hYapply (N : ℝ≥0) (i : ι) (ω : Ω i) (s : EuclideanSpace ℝ (Fin 1)) :
      Y N i ω s = X i ω (min (Real.toNNReal ‖s‖) N) := rfl
  have hYtight (N : ℝ≥0) :
      IsTightMeasureSet (Set.range fun i => (P i).map (Y N i)) := by
    refine Kallenberg.isTightMeasureSet_continuousMap_of_lintegral_edist_rpow_le_of_properSpace
      (X := Y N) (P := P) (d := 1) (a := 4) (b := 1) (C := incrementConstant d r K N c)
      (hYmeas N) (by norm_num) (by norm_num) ?_ ?_
    · intro i s t
      let a : ℝ≥0 := min (Real.toNNReal ‖s‖) N
      let b : ℝ≥0 := min (Real.toNNReal ‖t‖) N
      have hrewrite : (fun ω : Ω i => edist (Y N i ω s) (Y N i ω t) ^ (4 : ℝ)) =
          fun ω : Ω i => edist (X i ω a) (X i ω b) ^ (4 : ℝ) := by
        funext ω
        rw [hYapply, hYapply]
      rw [hrewrite]
      have hRCi : (𝓕 i).IsRightContinuous := (hSol i).isRightContinuous
      have hbd := lintegral_edist_increment_rpow_four_le (hσ i) (hb i) (hSol i) K hK0 (hbdd i) c hBDG N
      have hexp : ((1 : ℕ) : ℝ) + 1 = (2 : ℝ) := by norm_num
      rw [hexp]
      rcases le_total a b with hab | hba
      · have hbN : b ≤ N := min_le_right _ _
        have h := hbd a b hab hbN
        refine h.trans ?_
        gcongr
        have hdist : ((b - a : ℝ≥0) : ℝ) ≤ dist s t := sub_min_norm_le_dist hab
        have hdist' : ((b - a : ℝ≥0) : ℝ≥0∞) ≤ edist s t := by
          rw [← ENNReal.ofReal_coe_nnreal, edist_dist]
          exact ENNReal.ofReal_le_ofReal hdist
        simpa [a, b, NNReal.coe_sub hab] using hdist'
      · have haN : a ≤ N := min_le_right _ _
        have h0 := hbd b a hba haN
        have h : ∫⁻ ω, edist (X i ω a) (X i ω b) ^ (4 : ℝ) ∂P i ≤
            (incrementConstant d r K N c : ℝ≥0∞) *
              ((a - b : ℝ≥0) : ℝ≥0∞) ^ (2 : ℝ) := by
          have heq : (fun ω : Ω i => edist (X i ω a) (X i ω b) ^ (4 : ℝ)) =
              fun ω : Ω i => edist (X i ω b) (X i ω a) ^ (4 : ℝ) := by
            funext ω
            rw [edist_comm]
          rw [heq]
          exact h0
        refine h.trans ?_
        gcongr
        have hdist : ((a - b : ℝ≥0) : ℝ) ≤ dist s t := by
          have h' := sub_min_norm_le_dist hba
          rwa [dist_comm] at h'
        have hdist' : ((a - b : ℝ≥0) : ℝ≥0∞) ≤ edist s t := by
          rw [← ENNReal.ofReal_coe_nnreal, edist_dist]
          exact ENNReal.ofReal_le_ofReal hdist
        simpa [a, b, NNReal.coe_sub hba] using hdist'
    · have hzero : ∀ (i : ι) (ω : Ω i), Y N i ω (0 : EuclideanSpace ℝ (Fin 1)) = X i ω 0 := by
        intro i ω
        rw [hYapply]
        simp
      have hrange_fun : (fun i => (P i).map fun ω => Y N i ω 0) =
          fun i => (P i).map fun ω => X i ω 0 := by
        funext i
        congr 1
        funext ω
        exact hzero i ω
      have hrange : (Set.range fun i => (P i).map fun ω => Y N i ω 0) =
          (Set.range fun i => (P i).map fun ω => X i ω 0) := by
        rw [hrange_fun]
      rw [hrange]
      exact htight
  rw [Kallenberg.isTightMeasureSet_continuousMap_iff (A := Set.univ) dense_univ
    (fun i => (measurable_of_adapted_eval (hSol i).adapted).aemeasurable)]
  constructor
  · intro t _
    let N : ℝ≥0 := t
    let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (t : ℝ)
    have hYcrit := (Kallenberg.isTightMeasureSet_continuousMap_iff (A := Set.univ) dense_univ
      (hYmeas N)).1 (hYtight N)
    have heval := hYcrit.1 u (Set.mem_univ u)
    have hevalX : IsTightMeasureSet (Set.range fun i => (P i).map fun ω => X i ω t) := by
      have hEq : ∀ i, (P i).map (fun ω => Y N i ω u) =
          (P i).map (fun ω => X i ω t) := by
        intro i
        congr 1
        funext ω
        rw [hYapply, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg t)]
        have hcoet : Real.toNNReal (t : ℝ) = t := Real.toNNReal_coe
        rw [hcoet, min_self]
      have hfun : (fun i => (P i).map fun ω => Y N i ω u) =
          fun i => (P i).map fun ω => X i ω t := funext hEq
      have hset : (Set.range fun i => (P i).map fun ω => Y N i ω u) =
          Set.range fun i => (P i).map fun ω => X i ω t := by rw [hfun]
      rwa [hset] at heval
    exact hevalX
  · intro Kc hKc
    obtain ⟨Nreal, hKNreal⟩ := hKc.isBounded.subset_closedBall (0 : ℝ≥0)
    let N : ℝ≥0 := Real.toNNReal (max Nreal 0)
    have hKNbound : ∀ s ∈ Kc, s ≤ N := by
      intro s hs
      have hd : dist s 0 ≤ Nreal := by simpa [Metric.mem_closedBall] using hKNreal hs
      have hd' : (s : ℝ) ≤ Nreal := by
        have hdist : dist s 0 = (s : ℝ) := by
          rw [NNReal.dist_eq]
          simp
        rwa [hdist] at hd
      have hN : Nreal ≤ (N : ℝ) := by
        dsimp [N]
        exact le_trans (le_max_left _ _) (le_max_left _ _)
      rw [← NNReal.coe_le_coe]
      exact hd'.trans hN
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) 1
    let incl : ℝ≥0 → EuclideanSpace ℝ (Fin 1) := fun t => (t : ℝ) • e0
    have hincl_cont : Continuous incl := by
      exact continuous_subtype_val.smul continuous_const
    have hincl_norm : ∀ t : ℝ≥0, ‖incl t‖ = (t : ℝ) := by
      intro t
      dsimp [incl, e0]
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (NNReal.coe_nonneg t)]
    have hincl_toNN : ∀ t : ℝ≥0, Real.toNNReal ‖incl t‖ = t := by
      intro t
      rw [hincl_norm, Real.toNNReal_coe]
    have hincl_dist : ∀ s t : ℝ≥0, dist (incl s) (incl t) = dist s t := by
      intro s t
      have hsub : incl s - incl t = ((s : ℝ) - (t : ℝ)) • e0 := by
        dsimp [incl]
        rw [← sub_smul]
      rw [dist_eq_norm, hsub, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_eq_abs, NNReal.dist_eq]
    let KE : Set (EuclideanSpace ℝ (Fin 1)) := incl '' Kc
    have hKE : IsCompact KE := hKc.image hincl_cont
    have hYcrit := (Kallenberg.isTightMeasureSet_continuousMap_iff (A := Set.univ) dense_univ
      (hYmeas N)).1 (hYtight N)
    have hYmod := hYcrit.2 KE hKE
    have hpoint : ∀ (h : ℝ),
        (⨆ i, ∫⁻ ω, min (modulusOfContinuityOn Kc (X i ω) h) 1 ∂P i) ≤
          (⨆ i, ∫⁻ ω, min (modulusOfContinuityOn KE (Y N i ω) h) 1 ∂P i) := by
      intro h
      refine iSup_le fun i => ?_
      refine le_iSup_of_le i ?_
      refine lintegral_mono fun ω => ?_
      have hmod : modulusOfContinuityOn Kc (X i ω) h ≤ modulusOfContinuityOn KE (Y N i ω) h := by
        unfold modulusOfContinuityOn
        refine iSup_le fun s => iSup_le fun hs => iSup_le fun t => iSup_le fun ht =>
          iSup_le fun hst => ?_
        have hsN : s ≤ N := hKNbound s hs
        have htN : t ≤ N := hKNbound t ht
        have hYs : Y N i ω (incl s) = X i ω s := by
          rw [hYapply, hincl_toNN, min_eq_left hsN]
        have hYt : Y N i ω (incl t) = X i ω t := by
          rw [hYapply, hincl_toNN, min_eq_left htN]
        have hdist : dist (incl s) (incl t) ≤ h := by
          rw [hincl_dist]
          exact hst
        have hle := Kallenberg.Internal.FunctionalConvergence.edist_le_modulusOfContinuityOn
          (x := Y N i ω) (K := KE) (s := incl s) (t := incl t) (h := h)
          ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ hdist
        simpa [hYs, hYt, modulusOfContinuityOn] using hle
      exact min_le_min hmod le_rfl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hYmod ?_ ?_
    · intro h
      exact zero_le
    · exact hpoint

end Kallenberg.Internal.StochasticEquations
