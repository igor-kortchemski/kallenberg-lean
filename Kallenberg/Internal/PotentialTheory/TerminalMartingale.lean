/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.StoppedClock
public import Kallenberg.Internal.PotentialTheory.DomainValues
public import Kallenberg.Internal.PotentialTheory.ExitAnnouncement
public import Kallenberg.Internal.PotentialTheory.LiveCompletion
import Kallenberg.Internal.LocalTime.RegularAdditiveVersions
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.PotentialTheory.ExcessiveSuperharmonicity
-- `import all` for the private `measurableSet_lt_domainExitTime_pathRightCont`
import all Kallenberg.Internal.PotentialTheory.ExcessiveSuperharmonicity
import Kallenberg.Internal.BrownianCalculus.Base
import Kallenberg.Internal.BrownianCalculus.CompletedFiltration
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.PotentialTheory.SuperharmonicFunctions
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Auxiliary results: The closed martingale of a killed clock

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.HarmonicMinorants`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.TerminalMartingale

variable {d : ℕ}
  {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}
  {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}

/-- The supremum of the values at the integer times, which equals the terminal value almost surely.
-/
private noncomputable def natSup (A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ)
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (A (n : ℝ≥0) ω)

/-- The supremum over the integer times is measurable. -/
private lemma measurable_natSup (hA : IsKilledAdditiveFunctional Q D A) : Measurable (natSup A) := by
  unfold natSup
  refine Measurable.iSup fun n => ?_
  exact ((hA.adapted (n : ℝ≥0)).mono ((Filtration.pathRightCont Continuous).le (n : ℝ≥0)) le_rfl).ennreal_ofReal

/-- The terminal value agrees with the integer-time supremum almost surely under `Q x`, for `x ∈ D`.
-/
private lemma terminalValue_eq_natSup_ae (hA : IsKilledAdditiveFunctional Q D A)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    terminalValue A =ᵐ[Q x] natSup A := by
  filter_upwards [hA.ae_monotone ⟨x, hx⟩] with ω hω
  exact Kallenberg.Internal.BrownianCalculus.terminalValue_eq_iSup_nat_of_monotone (fun _ => hω) ω

/-- The integral of the integer-time supremum is the zero-potential. -/
private lemma lintegral_natSup_eq_potential (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hA : IsKilledAdditiveFunctional Q D A) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∫⁻ ω, natSup A ω ∂Q x = additivePotential Q A 0 x := by
  rw [StoppedClock.total hQ hD hA hx]
  exact (lintegral_congr_ae (terminalValue_eq_natSup_ae hA hx)).symm

/-- On the surviving paths, the integer-time supremum splits at a fixed time by additivity. -/
private lemma natSup_eq_shift (hA : IsKilledAdditiveFunctional Q D A)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (t : ℝ≥0) :
    ∀ᵐ ω ∂Q x, (t : WithTop ℝ≥0) < domainExitTime D ω →
      natSup A ω = ENNReal.ofReal (A t ω) + natSup A (ω.shift t) := by
  filter_upwards [hA.ae_monotone ⟨x, hx⟩, hA.ae_zero ⟨x, hx⟩,
    Kallenberg.Internal.LocalTime.regular_shift hA ⟨x, hx⟩ t] with ω hmono hzero hreg ht
  obtain ⟨⟨hreg0, hregmono, _⟩, hregadd⟩ := hreg ht
  have hmonoθ : Monotone fun u : ℝ≥0 => A u (ω.shift t) := hregmono
  have htvω : terminalValue A ω = natSup A ω :=
    Kallenberg.Internal.BrownianCalculus.terminalValue_eq_iSup_nat_of_monotone (fun _ => hmono) ω
  have htvθ : terminalValue A (ω.shift t) = natSup A (ω.shift t) :=
    Kallenberg.Internal.BrownianCalculus.terminalValue_eq_iSup_nat_of_monotone (fun _ => hmonoθ) (ω.shift t)
  rw [← htvω, ← htvθ]
  have hnonneg_t : 0 ≤ A t ω := by
    rw [← hzero]
    exact hmono zero_le
  have hnonneg_u : ∀ u : ℝ≥0, 0 ≤ A u (ω.shift t) := by
    intro u
    rw [← hreg0]
    exact hmonoθ zero_le
  refine le_antisymm ?_ ?_
  · refine iSup_le fun s : ℝ≥0 => ?_
    by_cases hst : s ≤ t
    · exact le_trans (ENNReal.ofReal_le_ofReal (hmono hst)) le_self_add
    · have hst' : t < s := not_le.mp hst
      have hadd : A (t + (s - t)) ω = A t ω + A (s - t) (ω.shift t) := by
        have h := hregadd (s - t)
        linarith
      have hsub : t + (s - t) = s := add_tsub_cancel_of_le hst'.le
      rw [hsub] at hadd
      calc ENNReal.ofReal (A s ω)
          = ENNReal.ofReal (A t ω + A (s - t) (ω.shift t)) := by rw [hadd]
        _ = ENNReal.ofReal (A t ω) + ENNReal.ofReal (A (s - t) (ω.shift t)) :=
            ENNReal.ofReal_add hnonneg_t (hnonneg_u _)
        _ ≤ ENNReal.ofReal (A t ω) + terminalValue A (ω.shift t) :=
            add_le_add le_rfl
              (le_iSup (fun u : ℝ≥0 => ENNReal.ofReal (A u (ω.shift t))) (s - t))
  · unfold terminalValue
    rw [ENNReal.add_iSup]
    refine iSup_le fun u : ℝ≥0 => ?_
    have h := hregadd u
    have hadd : A (t + u) ω = A t ω + A u (ω.shift t) := by linarith
    rw [← ENNReal.ofReal_add hnonneg_t (hnonneg_u u), ← hadd]
    exact le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) (t + u)

/-- On the paths that have exited by time `t`, the integer-time supremum is the value at `t`. -/
private lemma natSup_eq_of_exit_le (hA : IsKilledAdditiveFunctional Q D A)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) {t : ℝ≥0} :
    ∀ᵐ ω ∂Q x, domainExitTime D ω ≤ (t : WithTop ℝ≥0) →
      natSup A ω = ENNReal.ofReal (A t ω) := by
  filter_upwards [hA.ae_monotone ⟨x, hx⟩, hA.ae_eq_of_lifetime_le ⟨x, hx⟩] with ω hmono hconst hζt
  have htv : terminalValue A ω = natSup A ω :=
    Kallenberg.Internal.BrownianCalculus.terminalValue_eq_iSup_nat_of_monotone (fun _ => hmono) ω
  rw [← htv]
  unfold terminalValue
  refine le_antisymm ?_ (le_iSup_of_le t le_rfl)
  refine iSup_le fun s : ℝ≥0 => ?_
  by_cases hst : s ≤ t
  · exact ENNReal.ofReal_le_ofReal (hmono hst)
  · have hst' : t < s := not_le.mp hst
    exact ENNReal.ofReal_le_ofReal (hconst t s hζt hst'.le).le

/-- At a fixed time, the integer-time supremum splits by additivity on survival and stays constant
after exit. -/
private lemma natSup_split_ae (hA : IsKilledAdditiveFunctional Q D A)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (t : ℝ≥0) :
    natSup A =ᵐ[Q x] fun ω =>
      ENNReal.ofReal (A t ω) +
        (if (t : WithTop ℝ≥0) < domainExitTime D ω then natSup A (ω.shift t) else 0) := by
  filter_upwards [natSup_eq_shift hA hx t, natSup_eq_of_exit_le hA hx (t := t)] with ω hshift hexit
  by_cases ht : (t : WithTop ℝ≥0) < domainExitTime D ω
  · rw [ite_eq_left ht, hshift ht]
  · rw [ite_eq_right ht, add_zero]
    exact hexit (not_lt.mp ht)

/-- At a fixed time `t`, the zero-potential satisfies `U_A(x) = E_x A_t + T_t^D U_A(x)` on `D`. -/
private lemma potential_eq_lintegral_add_killedTransition (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hA : IsKilledAdditiveFunctional Q D A) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (t : ℝ≥0) :
    additivePotential Q A 0 x =
      (∫⁻ ω, ENNReal.ofReal (A t ω) ∂Q x) +
        killedTransitionENNReal Q (fun s ω => ω.1 s) (domainExitTime D) t
          (additivePotential Q A 0) x := by
  let 𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}
  have hS_meas : MeasurableSet[𝓕 t] S := by
    have hEq : S = {ω | domainExitTime D ω ≤ (t : WithTop ℝ≥0)}ᶜ := by
      ext ω
      simp only [S, Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rw [hEq]
    exact (isStoppingTime_domainExitTime hD t).compl
  have hS_amb : MeasurableSet S := (𝓕.le t) S hS_meas
  have hAmeas : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      ENNReal.ofReal (A t ω) :=
    ((hA.adapted t).mono (𝓕.le t) le_rfl).ennreal_ofReal
  have hQtr := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  rw [← lintegral_natSup_eq_potential hQ hD hA hx]
  rw [lintegral_congr_ae (natSup_split_ae hA hx t)]
  rw [lintegral_add_left hAmeas]
  congr 1
  have hind : (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      if (t : WithTop ℝ≥0) < domainExitTime D ω then natSup A (ω.shift t) else 0) =
      S.indicator (fun ω => natSup A (ω.shift t)) := by
    funext ω
    by_cases h : (t : WithTop ℝ≥0) < domainExitTime D ω
    · rw [ite_eq_left h, Set.indicator_of_mem (show ω ∈ S from h)]
    · rw [ite_eq_right h, Set.indicator_of_notMem (show ω ∉ S from h)]
  rw [hind, lintegral_indicator hS_amb]
  rw [Kallenberg.Internal.LocalTime.IsTranslationFamily.setLIntegral_shift_const hQtr x t hS_meas
    (measurable_natSup hA)]
  refine setLIntegral_congr_fun_ae hS_amb ?_
  filter_upwards [hQtr.ae_eval_zero x] with ω hω0 hωS
  exact lintegral_natSup_eq_potential hQ hD hA
    ((lt_domainExitTime_iff hD (by rw [hω0]; exact hx) t).1 hωS t le_rfl)

/-- The zero-potential of a killed continuous additive functional with finite values on `D` is
excessive. -/
private lemma isExcessiveOn_potential (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hA : IsKilledAdditiveFunctional Q D A)
    (hf : ∀ x ∈ D, additivePotential Q A 0 x ≠ ∞) :
    IsExcessiveOn Q (additivePotential Q A 0) D := by
  have hle : ∀ t : ℝ≥0, ∀ x ∈ D,
      killedTransitionENNReal Q (fun s ω => ω.1 s) (domainExitTime D) t
        (additivePotential Q A 0) x ≤ additivePotential Q A 0 x := by
    intro t x hx
    rw [potential_eq_lintegral_add_killedTransition hQ hD hA hx t]
    exact le_add_self (α := ℝ≥0∞)
  refine ⟨?_, hle, ?_⟩
  · show Measurable (D.domRestrict (additivePotential Q A 0))
    exact Kallenberg.Internal.LocalTime.measurable_additivePotential hA 0
  · intro x hx
    have hdom : Tendsto (fun t : ℝ≥0 => ∫⁻ ω, ENNReal.ofReal (A t ω) ∂Q x)
        (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
      have hlim : ∀ᵐ ω ∂Q x, Tendsto (fun t : ℝ≥0 => ENNReal.ofReal (A t ω))
          (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
        filter_upwards [hA.ae_continuous ⟨x, hx⟩, hA.ae_zero ⟨x, hx⟩] with ω hcont hzero
        have h0 : Tendsto (fun t : ℝ≥0 => A t ω) (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ≥0 => A t ω) (𝓝 0) (𝓝 (A 0 ω)) := hcont.tendsto 0
          rw [hzero] at h1
          exact h1.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun t : ℝ≥0 => ENNReal.ofReal (A t ω)) (𝓝[>] (0 : ℝ≥0))
            (𝓝 (ENNReal.ofReal 0)) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0
        simpa using h2
      have hbound : ∀ᶠ t : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), ∀ᵐ ω ∂Q x, ENNReal.ofReal (A t ω) ≤ natSup A ω := by
        refine Filter.Eventually.of_forall fun t => ?_
        filter_upwards [hA.ae_monotone ⟨x, hx⟩] with ω hmono
        obtain ⟨n, hn⟩ := exists_nat_gt t
        refine le_trans (ENNReal.ofReal_le_ofReal (hmono hn.le)) ?_
        exact le_iSup (fun n : ℕ => ENNReal.ofReal (A (n : ℝ≥0) ω)) n
      have hmeas : ∀ᶠ t : ℝ≥0 in 𝓝[>] (0 : ℝ≥0),
          Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) => ENNReal.ofReal (A t ω) :=
        Filter.Eventually.of_forall fun t =>
          ((hA.adapted t).mono ((Filtration.pathRightCont Continuous).le t) le_rfl).ennreal_ofReal
      have hfin : ∫⁻ ω, natSup A ω ∂Q x ≠ ∞ := by
        rw [lintegral_natSup_eq_potential hQ hD hA hx]
        exact hf x hx
      have h := tendsto_lintegral_filter_of_dominated_convergence (μ := Q x) (l := 𝓝[>] (0 : ℝ≥0))
        (F := fun t ω => ENNReal.ofReal (A t ω)) (f := fun _ => 0) (bound := natSup A)
        hmeas hbound hfin hlim
      simpa using h
    have hsub_t : Tendsto (fun t : ℝ≥0 => additivePotential Q A 0 x -
        killedTransitionENNReal Q (fun s ω => ω.1 s) (domainExitTime D) t
          (additivePotential Q A 0) x) (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
      have hEq : (fun t : ℝ≥0 => additivePotential Q A 0 x -
          killedTransitionENNReal Q (fun s ω => ω.1 s) (domainExitTime D) t
            (additivePotential Q A 0) x) = fun t => ∫⁻ ω, ENNReal.ofReal (A t ω) ∂Q x := by
        funext t
        exact ENNReal.sub_eq_of_eq_add' (hf x hx)
          (potential_eq_lintegral_add_killedTransition hQ hD hA hx t)
      rw [hEq]
      exact hdom
    exact (ENNReal.tendsto_const_sub_nhds_zero_iff (hf x hx) (fun t => hle t x hx)).mp hsub_t

/-- A killed continuous additive functional is almost surely nonnegative under `Q x` for `x ∈ D`. -/
private lemma ae_nonneg (hA : IsKilledAdditiveFunctional Q D A)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, 0 ≤ A t ω := by
  filter_upwards [hA.ae_monotone ⟨x, hx⟩, hA.ae_zero ⟨x, hx⟩] with ω hmono hzero t
  rw [← hzero]
  exact hmono zero_le

/-- Split of the stopped potential's real-valued process into its integral against the additive
functional and the killed transition of the zero-potential, in lintegral form on `𝓕_t`-sets. -/
private lemma lintegral_ofReal_Y_eq_setLIntegral (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hA : IsKilledAdditiveFunctional Q D A)
    (hf : ∀ x ∈ D, additivePotential Q A 0 x ≠ ∞) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    (t : ℝ≥0) {s : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hs : MeasurableSet[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous t] s) :
    ∫⁻ ω in s, ENNReal.ofReal (A t ω +
      (if (t : WithTop ℝ≥0) < domainExitTime D ω then
        valueInDomain D (additivePotential Q A 0) t ω else 0)) ∂Q x =
      ∫⁻ ω in s, terminalValue A ω ∂Q x := by
  let 𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous
  let U := additivePotential Q A 0
  let S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}
  have hS_meas : MeasurableSet[𝓕 t] S := Kallenberg.Internal.PotentialTheory.measurableSet_lt_domainExitTime_pathRightCont hD t
  have hS_amb : MeasurableSet S := (𝓕.le t) S hS_meas
  have hs_amb : MeasurableSet s := (𝓕.le t) s hs
  have hsS_meas : MeasurableSet[𝓕 t] (s ∩ S) := hs.inter hS_meas
  have hQtr := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hUmeas : Measurable (D.domRestrict U) :=
    Kallenberg.Internal.LocalTime.measurable_additivePotential hA 0
  have hvD := (adapted_valueInDomain_and_eq (D := D) hD hUmeas).2
  have hAmeas : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      ENNReal.ofReal (A t ω) :=
    ((hA.adapted t).mono (𝓕.le t) le_rfl).ennreal_ofReal
  have hLHS1 : ∫⁻ ω in s, ENNReal.ofReal (A t ω +
      (if (t : WithTop ℝ≥0) < domainExitTime D ω then valueInDomain D U t ω else 0)) ∂Q x
      = ∫⁻ ω in s, (ENNReal.ofReal (A t ω) + S.indicator (fun ω => U (ω.1 t)) ω) ∂Q x := by
    refine setLIntegral_congr_fun_ae hs_amb ?_
    filter_upwards [ae_nonneg hA hx, hQtr.ae_eval_zero x] with ω hA0 hω0 hωs
    have hv_nonneg : 0 ≤ (if (t : WithTop ℝ≥0) < domainExitTime D ω then
        valueInDomain D U t ω else 0) := by
      by_cases h : (t : WithTop ℝ≥0) < domainExitTime D ω
      · rw [ite_eq_left h]
        exact ENNReal.toReal_nonneg
      · rw [ite_eq_right h]
    rw [ENNReal.ofReal_add (hA0 t) hv_nonneg]
    congr 1
    by_cases h : (t : WithTop ℝ≥0) < domainExitTime D ω
    · rw [ite_eq_left h, Set.indicator_of_mem (show ω ∈ S from h)]
      have hω0' : ω.1 0 ∈ D := by rw [hω0]; exact hx
      have hmem : ω.1 t ∈ D := (lt_domainExitTime_iff hD hω0' t).1 h t le_rfl
      rw [hvD ω hω0' t h]
      exact ENNReal.ofReal_toReal (hf (ω.1 t) hmem)
    · rw [ite_eq_right h, Set.indicator_of_notMem (show ω ∉ S from h), ENNReal.ofReal_zero]
  have hLHS2 : ∫⁻ ω in s, (ENNReal.ofReal (A t ω) + S.indicator (fun ω => U (ω.1 t)) ω) ∂Q x
      = ∫⁻ ω in s, ENNReal.ofReal (A t ω) ∂Q x + ∫⁻ ω in s ∩ S, U (ω.1 t) ∂Q x := by
    rw [lintegral_add_left (μ := (Q x).restrict s) hAmeas]
    congr 1
    rw [setLIntegral_indicator hS_amb (fun ω => U (ω.1 t)), Set.inter_comm]
  have hRHS : ∫⁻ ω in s, terminalValue A ω ∂Q x
      = ∫⁻ ω in s, ENNReal.ofReal (A t ω) ∂Q x + ∫⁻ ω in s ∩ S, U (ω.1 t) ∂Q x := by
    have h1 : ∫⁻ ω in s, terminalValue A ω ∂Q x = ∫⁻ ω in s, natSup A ω ∂Q x := by
      refine setLIntegral_congr_fun_ae hs_amb ?_
      filter_upwards [terminalValue_eq_natSup_ae hA hx] with ω hω _
      exact hω
    have h2 : ∫⁻ ω in s, natSup A ω ∂Q x
        = ∫⁻ ω in s, (ENNReal.ofReal (A t ω) +
            S.indicator (fun ω => natSup A (ω.shift t)) ω) ∂Q x := by
      refine setLIntegral_congr_fun_ae hs_amb ?_
      filter_upwards [natSup_split_ae hA hx t] with ω hω hωs
      rw [hω]
      by_cases h : (t : WithTop ℝ≥0) < domainExitTime D ω
      · rw [ite_eq_left h, Set.indicator_of_mem (show ω ∈ S from h)]
      · rw [ite_eq_right h, Set.indicator_of_notMem (show ω ∉ S from h), add_zero]
    rw [h1, h2]
    rw [lintegral_add_left (μ := (Q x).restrict s) hAmeas]
    congr 1
    rw [setLIntegral_indicator hS_amb (fun ω => natSup A (ω.shift t)), Set.inter_comm]
    rw [Kallenberg.Internal.LocalTime.IsTranslationFamily.setLIntegral_shift_const hQtr x t hsS_meas
      (measurable_natSup hA)]
    refine setLIntegral_congr_fun_ae ((𝓕.le t) (s ∩ S) hsS_meas) ?_
    filter_upwards [hQtr.ae_eval_zero x] with ω hω0 hωsS
    have hω0' : ω.1 0 ∈ D := by rw [hω0]; exact hx
    have hmem : ω.1 t ∈ D := (lt_domainExitTime_iff hD hω0' t).1 hωsS.2 t le_rfl
    exact lintegral_natSup_eq_potential hQ hD hA hmem
  rw [hLHS1, hLHS2, hRHS]

/-- The process `t ↦ A_t + U_A(X_t)` on `[0, ζ_D)`, extended by `A_t` after the exit. -/
private noncomputable def potentialProcess {d : ℕ}
    (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D : Set (EuclideanSpace ℝ (Fin d))) (A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ)
    (t : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) : ℝ :=
  A t ω + (if (t : WithTop ℝ≥0) < domainExitTime D ω then
    valueInDomain D (additivePotential Q A 0) t ω else 0)

/-- The terminal value of a killed additive functional with finite zero-potential is almost surely
finite. -/
private lemma aemeasurable_terminalValue (hA : IsKilledAdditiveFunctional Q D A)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    AEMeasurable (terminalValue A) (Q x) :=
  (measurable_natSup hA).aemeasurable.congr (terminalValue_eq_natSup_ae hA hx).symm

/-- The terminal value of a killed additive functional with finite zero-potential is almost surely
finite. -/
private lemma terminalValue_lt_top_ae (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hA : IsKilledAdditiveFunctional Q D A)
    (hf : ∀ x ∈ D, additivePotential Q A 0 x ≠ ∞) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∀ᵐ ω ∂Q x, terminalValue A ω < ⊤ := by
  refine ae_lt_top' (aemeasurable_terminalValue hA hx) ?_
  rw [← StoppedClock.total hQ hD hA hx]
  exact hf x hx

/-- The real-valued terminal value is integrable under `Q x`. -/
private lemma integrable_terminalValue_toReal (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hA : IsKilledAdditiveFunctional Q D A)
    (hf : ∀ x ∈ D, additivePotential Q A 0 x ≠ ∞) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      (terminalValue A ω).toReal) (Q x) := by
  refine integrable_toReal_of_lintegral_ne_top (aemeasurable_terminalValue hA hx) ?_
  rw [← StoppedClock.total hQ hD hA hx]
  exact hf x hx

/-- The process `potentialProcess` is adapted to the right-continuous filtration. -/
private lemma measurable_potentialProcess (hD : IsOpen D) (hA : IsKilledAdditiveFunctional Q D A) (t : ℝ≥0) :
    Measurable[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous t] (potentialProcess Q D A t) := by
  let 𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous
  have hUmeas : Measurable (D.domRestrict (additivePotential Q A 0)) :=
    Kallenberg.Internal.LocalTime.measurable_additivePotential hA 0
  have hv_adapted : Adapted 𝓕 (valueInDomain D (additivePotential Q A 0)) :=
    (adapted_valueInDomain_and_eq hD hUmeas).1
  have hS : MeasurableSet[𝓕 t] {ω | (t : WithTop ℝ≥0) < domainExitTime D ω} :=
    Kallenberg.Internal.PotentialTheory.measurableSet_lt_domainExitTime_pathRightCont hD t
  have hite : Measurable[𝓕 t] (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      if (t : WithTop ℝ≥0) < domainExitTime D ω then
        valueInDomain D (additivePotential Q A 0) t ω else 0) :=
    Measurable.ite hS (hv_adapted t) measurable_const
  exact (hA.adapted t).add hite

/-- Under `Q x` for `x ∈ D`, the process `potentialProcess` is almost surely nonnegative. -/
private lemma ae_nonneg_potentialProcess (hA : IsKilledAdditiveFunctional Q D A)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (t : ℝ≥0) :
    0 ≤ᵐ[Q x] potentialProcess Q D A t := by
  filter_upwards [ae_nonneg hA hx] with ω hω
  have h1 : 0 ≤ A t ω := hω t
  have h2 : 0 ≤ (if (t : WithTop ℝ≥0) < domainExitTime D ω then
      valueInDomain D (additivePotential Q A 0) t ω else 0) := by
    by_cases h : (t : WithTop ℝ≥0) < domainExitTime D ω
    · rw [ite_eq_left h]
      exact ENNReal.toReal_nonneg
    · rw [ite_eq_right h]
  exact add_nonneg h1 h2

/-- The lintegral of the positive part of `potentialProcess` is the zero-potential. -/
private lemma lintegral_ofReal_Y_eq_potential (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hA : IsKilledAdditiveFunctional Q D A)
    (hf : ∀ x ∈ D, additivePotential Q A 0 x ≠ ∞) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    (t : ℝ≥0) :
    ∫⁻ ω, ENNReal.ofReal (potentialProcess Q D A t ω) ∂Q x = additivePotential Q A 0 x := by
  have hs : MeasurableSet[Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous t]
      (Set.univ : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))) := MeasurableSet.univ
  have h := lintegral_ofReal_Y_eq_setLIntegral hQ hD hA hf hx t hs
  simp only [Measure.restrict_univ] at h
  exact h.trans (StoppedClock.total hQ hD hA hx).symm

/-- The process `potentialProcess` is integrable under `Q x` for `x ∈ D`. -/
private lemma integrable_potentialProcess (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hA : IsKilledAdditiveFunctional Q D A)
    (hf : ∀ x ∈ D, additivePotential Q A 0 x ≠ ∞) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    (t : ℝ≥0) :
    Integrable (potentialProcess Q D A t) (Q x) := by
  have hmeas_amb : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      ENNReal.ofReal (potentialProcess Q D A t ω) :=
    ((measurable_potentialProcess hD hA t).mono ((Filtration.pathRightCont Continuous).le t) le_rfl).ennreal_ofReal
  have hint : Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      (ENNReal.ofReal (potentialProcess Q D A t ω)).toReal) (Q x) :=
    integrable_toReal_of_lintegral_ne_top hmeas_amb.aemeasurable (by
      rw [lintegral_ofReal_Y_eq_potential hQ hD hA hf hx t]
      exact hf x hx)
  refine hint.congr ?_
  filter_upwards [ae_nonneg_potentialProcess hA hx t] with ω hω
  exact ENNReal.toReal_ofReal hω

/-- The process `potentialProcess` is the conditional expectation of the real terminal value given
`𝓕_t`. -/
private lemma potentialProcess_eq_condExp (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hA : IsKilledAdditiveFunctional Q D A)
    (hf : ∀ x ∈ D, additivePotential Q A 0 x ≠ ∞) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    (t : ℝ≥0) :
    potentialProcess Q D A t =ᵐ[Q x]
      (Q x)[(fun ω => (terminalValue A ω).toReal) |
        Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous t] := by
  let 𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous
  have : IsMarkovKernel Q :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hm : 𝓕 t ≤ (inferInstance : MeasurableSpace (ContinuousPath (EuclideanSpace ℝ (Fin d)))) := 𝓕.le t
  have hf_int : Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      (terminalValue A ω).toReal) (Q x) := integrable_terminalValue_toReal hQ hD hA hf hx
  have hY_int : Integrable (potentialProcess Q D A t) (Q x) := integrable_potentialProcess hQ hD hA hf hx t
  have hY_aesm : AEStronglyMeasurable[𝓕 t] (potentialProcess Q D A t) (Q x) :=
    (measurable_potentialProcess hD hA t).stronglyMeasurable.aestronglyMeasurable
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf_int (fun s _ _ => hY_int.integrableOn) ?_ hY_aesm
  intro s hs _
  have hs_amb : MeasurableSet s := (𝓕.le t) s hs
  have hlint := lintegral_ofReal_Y_eq_setLIntegral hQ hD hA hf hx t hs
  have hleft : ∫ ω in s, potentialProcess Q D A t ω ∂Q x =
      (∫⁻ ω in s, ENNReal.ofReal (potentialProcess Q D A t ω) ∂Q x).toReal := by
    exact integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_ae (ae_nonneg_potentialProcess hA hx t))
      ((hY_aesm.mono (𝓕.le t)).mono_measure Measure.restrict_le_self)
  have hright : ∫ ω in s, (terminalValue A ω).toReal ∂Q x =
      (∫⁻ ω in s, terminalValue A ω ∂Q x).toReal := by
    refine integral_toReal ?_ ?_
    · obtain ⟨g, hg, hfg⟩ := aemeasurable_terminalValue (D := D) (A := A) hA hx
      exact ⟨g, hg, ae_restrict_of_ae hfg⟩
    · rw [ae_restrict_iff' hs_amb]
      filter_upwards [terminalValue_lt_top_ae hQ hD hA hf hx] with ω hω _
      exact hω
  rw [hleft, hright]
  simp only [potentialProcess]
  exact congrArg ENNReal.toReal hlint

/-- The process `potentialProcess` has almost surely right-continuous paths. -/
private lemma ae_isRightContinuous_potentialProcess (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hA : IsKilledAdditiveFunctional Q D A)
    (hExcessive : IsExcessiveOn Q (additivePotential Q A 0) D)
    (hf : ∀ x ∈ D, additivePotential Q A 0 x ≠ ∞) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∀ᵐ ω ∂Q x, IsRightContinuous fun t : ℝ≥0 => potentialProcess Q D A t ω := by
  have hQtr := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hUmeas : Measurable (D.domRestrict (additivePotential Q A 0)) :=
    Kallenberg.Internal.LocalTime.measurable_additivePotential hA 0
  have hvD := (adapted_valueInDomain_and_eq (D := D) hD hUmeas).2
  have hcontU :=
    (Kallenberg.Internal.PotentialTheory.ae_continuousOn_comp_of_isExcessiveOn hQ hD hExcessive).1 x hx
  filter_upwards [hQtr.ae_eval_zero x, hA.ae_continuous ⟨x, hx⟩, hcontU] with ω hω0 hcontA hcontU
  have hω0' : ω.1 0 ∈ D := by rw [hω0]; exact hx
  intro a
  have hopen : IsOpen {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} :=
    isOpen_lt WithTop.continuous_coe continuous_const
  by_cases ha : (a : WithTop ℝ≥0) < domainExitTime D ω
  · have hmem : ω.1 a ∈ D := (lt_domainExitTime_iff hD hω0' a).1 ha a le_rfl
    have hcont_ureal : ContinuousAt
        (fun t : ℝ≥0 => (additivePotential Q A 0 (ω.1 t)).toReal) a := by
      have h1 : Tendsto (fun t : ℝ≥0 => additivePotential Q A 0 (ω.1 t)) (𝓝 a)
          (𝓝 (additivePotential Q A 0 (ω.1 a))) :=
        (hcontU.continuousAt (hopen.mem_nhds ha)).tendsto
      have h2 : Tendsto ENNReal.toReal (𝓝 (additivePotential Q A 0 (ω.1 a)))
          (𝓝 (ENNReal.toReal (additivePotential Q A 0 (ω.1 a)))) :=
        (ENNReal.continuousAt_toReal (hf (ω.1 a) hmem)).tendsto
      exact h2.comp h1
    have hcont_sum : ContinuousAt
        (fun t : ℝ≥0 => A t ω + (additivePotential Q A 0 (ω.1 t)).toReal) a :=
      hcontA.continuousAt.add hcont_ureal
    have hcontY : ContinuousAt (fun t : ℝ≥0 => potentialProcess Q D A t ω) a := by
      refine hcont_sum.congr ?_
      filter_upwards [hopen.mem_nhds ha] with t ht
      rw [potentialProcess, ite_eq_left ht, hvD ω hω0' t ht]
    exact hcontY.continuousWithinAt
  · have hζa : domainExitTime D ω ≤ (a : WithTop ℝ≥0) := le_of_not_gt ha
    have hAwith : ContinuousWithinAt (fun t : ℝ≥0 => A t ω) (Set.Ioi a) a :=
      hcontA.continuousAt.continuousWithinAt
    refine hAwith.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have htζ : ¬ (t : WithTop ℝ≥0) < domainExitTime D ω :=
        not_lt.mpr (le_trans hζa (WithTop.coe_le_coe.2 ht.le))
      simp only [potentialProcess, ite_eq_right htζ, add_zero]
    · simp only [potentialProcess, ite_eq_right ha, add_zero]

/-- On `[0, s]` for `s < ζ_D`, the process `potentialProcess` is almost surely continuous. -/
private lemma ae_continuousOn_Icc_potentialProcess (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hA : IsKilledAdditiveFunctional Q D A)
    (hExcessive : IsExcessiveOn Q (additivePotential Q A 0) D)
    (hf : ∀ x ∈ D, additivePotential Q A 0 x ≠ ∞) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∀ᵐ ω ∂Q x, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) < domainExitTime D ω →
      ContinuousOn (fun t : ℝ≥0 => potentialProcess Q D A t ω) (Set.Icc 0 s) := by
  have hQtr := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hUmeas : Measurable (D.domRestrict (additivePotential Q A 0)) :=
    Kallenberg.Internal.LocalTime.measurable_additivePotential hA 0
  have hvD := (adapted_valueInDomain_and_eq (D := D) hD hUmeas).2
  have hcontU :=
    (Kallenberg.Internal.PotentialTheory.ae_continuousOn_comp_of_isExcessiveOn hQ hD hExcessive).1 x hx
  filter_upwards [hQtr.ae_eval_zero x, hA.ae_continuous ⟨x, hx⟩, hcontU] with ω hω0 hcontA hcontU s hs
  have hω0' : ω.1 0 ∈ D := by rw [hω0]; exact hx
  have hsub : Set.Icc (0 : ℝ≥0) s ⊆ {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} := by
    intro t ht
    exact lt_of_le_of_lt (WithTop.coe_le_coe.2 ht.2) hs
  have hne : ∀ t ∈ Set.Icc (0 : ℝ≥0) s, additivePotential Q A 0 (ω.1 t) ≠ ⊤ := by
    intro t ht
    have ht' : (t : WithTop ℝ≥0) < domainExitTime D ω := hsub ht
    have hmem : ω.1 t ∈ D := (lt_domainExitTime_iff hD hω0' t).1 ht' t le_rfl
    exact hf (ω.1 t) hmem
  have hcont_ureal : ContinuousOn
      (fun t : ℝ≥0 => (additivePotential Q A 0 (ω.1 t)).toReal) (Set.Icc 0 s) :=
    ENNReal.continuousOn_toReal.comp (hcontU.mono hsub) hne
  have hadd : ContinuousOn
      (fun t : ℝ≥0 => A t ω + (additivePotential Q A 0 (ω.1 t)).toReal) (Set.Icc 0 s) :=
    hcontA.continuousOn.add hcont_ureal
  refine hadd.congr fun t ht => ?_
  have ht' : (t : WithTop ℝ≥0) < domainExitTime D ω := hsub ht
  rw [potentialProcess, ite_eq_left ht', hvD ω hω0' t ht']

/-- The potential process `A_t + U_A(X_t)` is a continuous local martingale on `[0, ζ_D)` under
`Q x`. -/
private lemma isContinuousLocalMartingaleBefore_potential (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (hA : IsKilledAdditiveFunctional Q D A)
    (hExcessive : IsExcessiveOn Q (additivePotential Q A 0) D)
    (hf : ∀ x ∈ D, additivePotential Q A 0 x ≠ ∞) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    IsContinuousLocalMartingaleBefore
      (Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous) (Q x)
      (domainExitTime D) (fun t ω => valueInDomain D (additivePotential Q A 0) t ω + A t ω) := by
  let 𝓕 := Filtration.pathRightCont (S := EuclideanSpace ℝ (Fin d)) Continuous
  let M : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun t ω => valueInDomain D (additivePotential Q A 0) t ω + A t ω
  have hQtr := Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have : IsMarkovKernel Q := hQtr.isMarkovKernel
  have : IsProbabilityMeasure (Q x).completion :=
    ⟨(measure_univ : (Q x) Set.univ = 1)⟩
  have h0 : ∀ᵐ ω ∂Q x, ω.1 0 ∈ D := by
    filter_upwards [hQtr.ae_eval_zero x] with ω hω
    rw [hω]
    exact hx
  let σ : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → WithTop ℝ≥0 :=
    approachTime (fun t ω => ω.1 t) D
  have hAnn : IsAnnouncedBy 𝓕 (Q x) (domainExitTime D) σ :=
    isAnnouncedBy_domainExitTime hD h0
  have hAnn_completed : IsAnnouncedBy (𝓕.completed (Q x)) (Q x).completion (domainExitTime D) σ := by
    refine ⟨fun n => Kallenberg.Internal.BrownianCalculus.isStoppingTime_completed (Q := Q x) (hAnn.isStoppingTime n),
      ?_, ?_, ?_⟩
    · exact hAnn.mono
    · exact hAnn.tendsto
    · exact hAnn.lt
  have hY_strong : StronglyAdapted 𝓕 (potentialProcess Q D A) := fun t => (measurable_potentialProcess hD hA t).stronglyMeasurable
  have hpotentialProcess_eq_condExp : ∀ t : ℝ≥0, (fun ω => (Q x)[(fun ω => (terminalValue A ω).toReal) | 𝓕 t] ω) =ᵐ[Q x]
      potentialProcess Q D A t := fun t => (potentialProcess_eq_condExp hQ hD hA hf hx t).symm
  have hY_mart : Martingale (potentialProcess Q D A) 𝓕 (Q x) :=
    (martingale_condExp (fun ω => (terminalValue A ω).toReal) 𝓕 (Q x)).congr hY_strong hpotentialProcess_eq_condExp
  have hY_mart_completed : Martingale (potentialProcess Q D A) (𝓕.completed (Q x)) (Q x).completion :=
    Kallenberg.Internal.BrownianCalculus.martingale_completed hY_mart
  have hY_rc : ∀ᵐ ω ∂Q x, IsRightContinuous fun t : ℝ≥0 => potentialProcess Q D A t ω :=
    ae_isRightContinuous_potentialProcess hQ hD hA hExcessive hf hx
  have hY_rc_completed : ∀ᵐ ω ∂(Q x).completion, IsRightContinuous fun t : ℝ≥0 => potentialProcess Q D A t ω := hY_rc
  have : 𝓕.IsRightContinuous := by
    unfold 𝓕 Filtration.pathRightCont
    infer_instance
  have hcomp := Kallenberg.Internal.BrownianCalculus.isRightContinuous_and_isCompleteFor_completed (Q := Q x) (𝓕 := 𝓕)
  have : (𝓕.completed (Q x)).IsRightContinuous := hcomp.1
  have hComp : (𝓕.completed (Q x)).IsCompleteFor (Q x).completion := hcomp.2
  have hY_cont := ae_continuousOn_Icc_potentialProcess hQ hD hA hExcessive hf hx
  have hStopped : ∀ n, IsContinuousLocalMartingale (𝓕.completed (Q x)) (Q x).completion
      (stoppedProcess (potentialProcess Q D A) (σ n)) := by
    intro n
    have hMart : Martingale (stoppedProcess (potentialProcess Q D A) (σ n)) (𝓕.completed (Q x)) (Q x).completion :=
      Kallenberg.Internal.StochasticCalculus.martingale_stoppedProcess_of_rc hComp hY_mart_completed
        hY_rc_completed (hAnn_completed.isStoppingTime n)
    refine ⟨Kallenberg.Internal.StochasticCalculus.isLocalMartingale_of_martingale hMart, ?_⟩
    change ∀ᵐ ω ∂Q x, Continuous fun t : ℝ≥0 => stoppedProcess (potentialProcess Q D A) (σ n) t ω
    filter_upwards [h0, hY_cont, hAnn.lt] with ω hω0 hωcont hωlt
    have hpos : (0 : WithTop ℝ≥0) < domainExitTime D ω :=
      domainExitTime_pos_of_mem hD hω0
    have hfin : σ n ω < ⊤ :=
      lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top ((n : ℝ≥0) + 1))
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
    have hsζ : (s : WithTop ℝ≥0) < domainExitTime D ω := by
      rw [hs]
      exact hωlt hpos n
    have hcontIcc : ContinuousOn (fun t : ℝ≥0 => potentialProcess Q D A t ω) (Set.Icc 0 s) := hωcont s hsζ
    have hfun : (fun t : ℝ≥0 => stoppedProcess (potentialProcess Q D A) (σ n) t ω) =
        fun t : ℝ≥0 => potentialProcess Q D A (min t s) ω := by
      funext t
      have hmin : (min (t : WithTop ℝ≥0) (σ n ω)).untopA = min t s := by
        apply WithTop.coe_injective
        rw [Kallenberg.Internal.StochasticCalculus.coe_untopA_min, ← hs, ← WithTop.coe_min]
      simp only [stoppedProcess, hmin]
    rw [hfun]
    exact hcontIcc.comp_continuous (continuous_id.min continuous_const)
      (fun t => ⟨zero_le, min_le_right t s⟩)
  refine (LiveCompletion.live_iff (F := 𝓕) (P := Q x) (ζ := domainExitTime D) (M := M)).mpr
    ⟨potentialProcess Q D A, σ, hAnn_completed, hStopped, ?_⟩
  refine Filter.Eventually.of_forall fun ω t ht => ?_
  simp only [potentialProcess, ite_eq_left ht, M]
  ring

end Kallenberg.Internal.PotentialTheory.TerminalMartingale

namespace Kallenberg.Internal.PotentialTheory

/-- For a continuous additive functional `A` of Brownian motion killed at the exit from an open set
`D`, with finite zero-potential on `D`, the zero-potential `U_A` is excessive on `D`; the process
`U_A(X_t) + A_t` is a continuous local martingale on `[0, ζ_D)` under every `P_x`, `x ∈ D`; it
satisfies the decomposition `U_A(x) = E_x A_t + T_t^D U_A(x)`; and `A_t + U_A(X_t) 1_{t < ζ_D}` is
the conditional expectation of the real terminal value of `A` given `𝓕_t`. -/
theorem TerminalMartingale.potential {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsKilledAdditiveFunctional Q D A)
    (hf : ∀ x ∈ D, additivePotential Q A 0 x ≠ ∞) :
    IsExcessiveOn Q (additivePotential Q A 0) D ∧
    ∀ x ∈ D, IsContinuousLocalMartingaleBefore
      (Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous) (Q x)
      (domainExitTime D) (fun t ω ↦ valueInDomain D (additivePotential Q A 0) t ω + A t ω) ∧
    (∀ t, additivePotential Q A 0 x = (∫⁻ ω, ENNReal.ofReal (A t ω) ∂Q x) +
      killedTransitionENNReal Q (fun s ω ↦ ω.1 s) (domainExitTime D) t (additivePotential Q A 0) x) ∧
    ∀ t, (fun ω ↦ A t ω + (if (t : WithTop ℝ≥0) < domainExitTime D ω then
      valueInDomain D (additivePotential Q A 0) t ω else 0)) =ᵐ[Q x]
      (Q x)[(fun ω ↦ (terminalValue A ω).toReal) |
        (Filtration.pathRightCont (S := (EuclideanSpace ℝ (Fin d))) Continuous) t] := by
  have hExcessive := TerminalMartingale.isExcessiveOn_potential hQ hD hA hf
  refine ⟨hExcessive, fun x hx => ⟨?_, ?_, ?_⟩⟩
  · exact TerminalMartingale.isContinuousLocalMartingaleBefore_potential hQ hD hA hExcessive hf hx
  · intro t
    exact TerminalMartingale.potential_eq_lintegral_add_killedTransition hQ hD hA hx t
  · intro t
    exact TerminalMartingale.potentialProcess_eq_condExp hQ hD hA hf hx t

end Kallenberg.Internal.PotentialTheory
