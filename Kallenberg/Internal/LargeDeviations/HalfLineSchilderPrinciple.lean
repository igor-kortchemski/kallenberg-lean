/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
import Kallenberg.Internal.LargeDeviations.LargeDeviationPaths
import Kallenberg.Internal.LargeDeviations.PathEnergyDensities
import Kallenberg.Internal.LargeDeviations.EnergyLevelCompactness
import Kallenberg.Internal.LargeDeviations.BrownianPathOscillations
import Kallenberg.Internal.LargeDeviations.ExponentialRateCalculus
import Kallenberg.Internal.LargeDeviations.SchilderPolygonalApproximation
import Kallenberg.Internal.LevyProcesses.LebesgueTime
import Mathlib.Topology.Order.Compact

/-! # Auxiliary results

Schilder's theorem on the half-line, and the counterexample to the literal reading of the rate.

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.PerturbedSystems`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LargeDeviations

variable {d : ℕ}

/-! ### Counterexample to the rate on the infinite horizon -/

/-- [kallenberg2021], Theorem 24.14, the literal reading does not hold on the infinite horizon: for
a constant drift `c ≠ 0`, the processes `X ε` do not satisfy the large deviation principle with the
rate `½ ∫_0^∞ |ẋ_t - c|² dt` restricted to the paths with `ẋ` in `L²(ℝ₊)`, and `∞` for the other
paths. Indeed `ẋ` and `ẋ - c` are not both in `L²(ℝ₊)`, so this rate is `∞` everywhere, while the
infimum of a rate for probability measures is `0`. -/
theorem not_hasLargeDeviationPrinciple_with_deriv_mem_l2 {c : EuclideanSpace ℝ (Fin d)} (hc : c ≠ 0) {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) {X : ℝ → Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hX : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X ε ω t = √ε • B t ω + ∫ _ in Set.Ioc 0 t, c ∂lebesgueNNReal) :
    ¬ HasLargeDeviationPrinciple (fun ε ↦ P.map (X ε)) (fun ε ↦ ε) (𝓝[>] 0) fun x ↦
      ⨅ (f : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (_ : IsCameronMartinDensity f x) (_ : ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal < ∞),
        (∫⁻ s, ‖f s - c‖ₑ ^ 2 ∂lebesgueNNReal) / 2 := by
  intro h
  let J : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun x ↦
    ⨅ (f : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (_ : IsCameronMartinDensity f x) (_ : ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal < ∞),
      (∫⁻ s, ‖f s - c‖ₑ ^ 2 ∂lebesgueNNReal) / 2
  have hc_norm_ne : ‖c‖ₑ ≠ 0 := by
    intro hzero
    apply hc
    rwa [enorm_eq_zero] at hzero
  have hc2_ne : ‖c‖ₑ ^ 2 ≠ 0 := pow_ne_zero 2 hc_norm_ne
  have h_int_c : ∫⁻ s : ℝ≥0, ‖c‖ₑ ^ 2 ∂lebesgueNNReal = ∞ := by
    rw [lintegral_const, Kallenberg.Internal.LevyProcesses.lebesgueNNReal_univ, ENNReal.mul_top hc2_ne]
  have hJ : ∀ x, J x = ∞ := by
    intro x
    refine le_antisymm le_top ?_
    refine le_iInf fun f => le_iInf fun hf => le_iInf fun hfin => ?_
    have hfin' : ∫⁻ s, ‖f s - c‖ₑ ^ 2 ∂lebesgueNNReal = ∞ := by
      by_contra hne
      have hlt : ∫⁻ s, ‖f s - c‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := lt_top_iff_ne_top.mpr hne
      have hmeas_f : Measurable fun s : ℝ≥0 => ‖f s‖ₑ ^ 2 := (hf.measurable.enorm.pow_const 2)
      have hmeas_fc : Measurable fun s : ℝ≥0 => ‖f s - c‖ₑ ^ 2 :=
        ((hf.measurable.sub_const c).enorm.pow_const 2)
      have hpt : ∀ s : ℝ≥0, ‖c‖ₑ ^ 2 ≤ 2 * ‖f s‖ₑ ^ 2 + 2 * ‖f s - c‖ₑ ^ 2 := by
        intro s
        have hreal : ‖c‖ ^ 2 ≤ 2 * ‖f s‖ ^ 2 + 2 * ‖f s - c‖ ^ 2 := by
          have h1 : c = f s + (c - f s) := by abel
          have h2 : ‖c‖ ≤ ‖f s‖ + ‖f s - c‖ := by
            calc ‖c‖ = ‖f s + (c - f s)‖ := congrArg norm h1
              _ ≤ ‖f s‖ + ‖c - f s‖ := norm_add_le _ _
              _ = ‖f s‖ + ‖f s - c‖ := by rw [norm_sub_rev c (f s)]
          have hsq : ‖c‖ ^ 2 ≤ (‖f s‖ + ‖f s - c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg c) h2 2
          nlinarith [norm_nonneg (f s), norm_nonneg (f s - c), sq_nonneg (‖f s‖ - ‖f s - c‖)]
        calc ‖c‖ₑ ^ 2 = ENNReal.ofReal (‖c‖ ^ 2) := by
              rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg c)]
          _ ≤ ENNReal.ofReal (2 * ‖f s‖ ^ 2 + 2 * ‖f s - c‖ ^ 2) := ENNReal.ofReal_le_ofReal hreal
          _ = 2 * ‖f s‖ₑ ^ 2 + 2 * ‖f s - c‖ₑ ^ 2 := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_pow (norm_nonneg (f s)), ENNReal.ofReal_pow (norm_nonneg (f s - c)),
                ofReal_norm, ofReal_norm, ENNReal.ofReal_ofNat]
      have hbound : ∫⁻ s, ‖c‖ₑ ^ 2 ∂lebesgueNNReal ≤
          2 * ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal + 2 * ∫⁻ s, ‖f s - c‖ₑ ^ 2 ∂lebesgueNNReal := by
        calc ∫⁻ s, ‖c‖ₑ ^ 2 ∂lebesgueNNReal
            ≤ ∫⁻ s, (2 * ‖f s‖ₑ ^ 2 + 2 * ‖f s - c‖ₑ ^ 2) ∂lebesgueNNReal :=
              lintegral_mono hpt
          _ = 2 * ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal + 2 * ∫⁻ s, ‖f s - c‖ₑ ^ 2 ∂lebesgueNNReal := by
              rw [lintegral_add_left (hmeas_f.const_mul 2), lintegral_const_mul 2 hmeas_f,
                lintegral_const_mul 2 hmeas_fc]
      have hlt_rhs : 2 * ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal + 2 * ∫⁻ s, ‖f s - c‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := by
        rw [ENNReal.add_lt_top]
        exact ⟨ENNReal.mul_lt_top (by norm_num) hfin, ENNReal.mul_lt_top (by norm_num) hlt⟩
      rw [h_int_c] at hbound
      exact absurd (top_le_iff.mp hbound) (ne_of_lt hlt_rhs)
    rw [hfin', top_le_iff]
    exact ENNReal.top_div_of_ne_top (by norm_num)
  have hae_meas : ∀ ε : ℝ, 0 < ε → AEMeasurable (X ε) P := by
    intro ε hε
    refine aemeasurable_continuousMap_of_forall_eval fun t => ?_
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) =>
        √ε • x + ∫ _ in Set.Ioc 0 t, c ∂lebesgueNNReal := by fun_prop
    have h1 : AEMeasurable (fun ω => √ε • B t ω + ∫ _ in Set.Ioc 0 t, c ∂lebesgueNNReal) P :=
      hcont.measurable.comp_aemeasurable (aemeasurable_of_isBrownianVec hB t)
    refine h1.congr ?_
    filter_upwards [hX ε hε] with ω hω
    exact (hω t).symm
  have hlim : limsup (fun ε : ℝ ↦ (ε : EReal) * ENNReal.log ((P.map (X ε)) Set.univ)) (𝓝[>] 0) = 0 := by
    have hμ : ∀ ε : ℝ, 0 < ε → (P.map (X ε)) Set.univ = 1 := by
      intro ε hε
      rw [Measure.map_apply_of_aemeasurable (hae_meas ε hε) MeasurableSet.univ, Set.preimage_univ]
      exact (isProbabilityMeasure_of_isBrownianVec hB).measure_univ
    have heq : (fun ε : ℝ ↦ (ε : EReal) * ENNReal.log ((P.map (X ε)) Set.univ)) =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [hμ ε hε, ENNReal.log_one, mul_zero]
    rw [Filter.limsup_congr heq]
    exact limsup_const 0
  have hclosed := h.limsup_le_of_isClosed Set.univ isClosed_univ
  have hinf : (⨅ x ∈ Set.univ, J x : ℝ≥0∞) = ∞ := by
    refine le_antisymm le_top ?_
    refine le_iInf fun x => le_iInf fun _ => ?_
    rw [hJ x]
  rw [hlim, hinf, EReal.coe_ennreal_top, EReal.neg_top] at hclosed
  exact absurd hclosed (by simp)

/-! ### The compact-open topology on the half-line and separation of energy levels -/

/-- If a closed set `F` has energy infimum strictly larger than `r ≥ 0`, then every path in `F`
stays at distance at least some `δ > 0` from every path of energy at most `r` at some time of an
interval `[0, R]`. -/
theorem exists_dist_ge_of_isClosed_of_lt_iInf_pathEnergy {d : ℕ}
    {F : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hF : IsClosed F) {r : ℝ≥0}
    (hr : ((r : ℝ≥0∞) : EReal) < ((⨅ x ∈ F, pathEnergy x : ℝ≥0∞) : EReal)) :
    ∃ (R : ℝ≥0) (δ : ℝ), 0 < δ ∧
      ∀ x ∈ {y : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | pathEnergy y ≤ (r : ℝ≥0∞)},
        ∀ y ∈ F, ∃ t : ℝ≥0, t ≤ R ∧ δ ≤ dist (y t) (x t) := by
  let L : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := {y | pathEnergy y ≤ (r : ℝ≥0∞)}
  have hLcompact : IsCompact L := isCompact_setOf_pathEnergy_le_halfLine r
  have hdisj : ∀ x ∈ L, x ∉ F := by
    intro x hxL hxF
    have hlt : (r : ℝ≥0∞) < pathEnergy x :=
      EReal.coe_ennreal_lt_coe_ennreal_iff.mp (hr.trans_le (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (iInf₂_le x hxF)))
    exact not_lt_of_ge hxL hlt
  obtain ⟨V, hV, -, hball⟩ := lebesgue_number_of_compact_open hLcompact hF.isOpen_compl (fun x hxL => hdisj x hxL)
  have hUnif : (uniformity C(ℝ≥0, EuclideanSpace ℝ (Fin d))).HasBasis
      (fun p : Set ℝ≥0 × ℝ ↦ IsCompact p.1 ∧ 0 < p.2)
      (fun p ↦ {fg : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) |
        ∀ t ∈ p.1, dist (fg.1 t) (fg.2 t) < p.2}) :=
    (Metric.uniformity_basis_dist (α := EuclideanSpace ℝ (Fin d))).compactConvergenceUniformity
  obtain ⟨⟨K, δ⟩, ⟨hK, hδ⟩, hKsub⟩ := hUnif.mem_iff.mp hV
  obtain ⟨R, hR⟩ := hK.bddAbove
  refine ⟨R, δ, hδ, fun x hxL y hyF => ?_⟩
  by_contra h
  push Not at h
  have hy : y ∈ Fᶜ := by
    refine hball x hxL ?_
    -- `ball x V = {y | (x, y) ∈ V}`
    apply hKsub
    intro t htK
    rw [dist_comm]
    exact h t (hR htK)
  exact hy hyF

/-! ### Schilder's theorem on the half-line -/

/-- On a finite interval `[0, R]`, the restriction of a Brownian path satisfies Schilder's large
deviation principle with speed `ε²` and energy `pathEnergy (Set.IicExtend w)`. -/
private lemma hasLargeDeviationPrinciple_smul_restrict {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hW : IsBrownianVec (fun t ω ↦ W ω t) P) (R : ℝ≥0) :
    HasLargeDeviationPrinciple (fun ε : ℝ ↦ P.map fun ω ↦ ε • (W ω).restrict (Set.Iic R))
      (fun ε ↦ ε ^ 2) (𝓝[>] 0) (fun w ↦ pathEnergy (Set.IicExtend w)) := by
  refine (hasLargeDeviationPrinciple_smul_brownianMotion (T := R) (P' := P)
    (B := fun t ω ↦ W ω t) (X := fun ω ↦ (W ω).restrict (Set.Iic R)) hW ?_).1
  intro k t
  exact IdentDistrib.refl (aemeasurable_pi_iff.2 fun j ↦ aemeasurable_of_isBrownianVec hW (t j))

/-- The lower bound of Schilder's theorem on the half-line for open sets. -/
private lemma le_liminf_mul_log_measure_smul {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hW : IsBrownianVec (fun t ω ↦ W ω t) P)
    {G : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hG : IsOpen G) :
    -((⨅ x ∈ G, pathEnergy x : ℝ≥0∞) : EReal) ≤
      liminf (fun ε : ℝ ↦ ((ε ^ 2 : ℝ) : EReal) * ENNReal.log ((P.map fun ω ↦ ε • W ω) G)) (𝓝[>] 0) := by
  refine neg_iInf_mem_le_iff.2 fun x hxG => ?_
  obtain ⟨R, δ, hδ, hsub⟩ := exists_forall_dist_lt_subset_of_isOpen hG hxG
  have hc : CompactSpace (Set.Iic R) := compactSpace_Iic R
  let ρ : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → C(Set.Iic R, EuclideanSpace ℝ (Fin d)) :=
    fun y => y.restrict (Set.Iic R)
  let B : Set C(Set.Iic R, EuclideanSpace ℝ (Fin d)) := Metric.ball (ρ x) δ
  have hBopen : IsOpen B := Metric.isOpen_ball
  have hxR_B : ρ x ∈ B := by simp [B, hδ]
  have hlow : -((⨅ w ∈ B, pathEnergy (Set.IicExtend w) : ℝ≥0∞) : EReal) ≤
      liminf (fun ε : ℝ ↦ ((ε ^ 2 : ℝ) : EReal) *
        ENNReal.log ((P.map fun ω ↦ ε • (W ω).restrict (Set.Iic R)) B)) (𝓝[>] 0) :=
    (hasLargeDeviationPrinciple_smul_restrict hW R).le_liminf_of_isOpen B hBopen
  have hinfB : (⨅ w ∈ B, pathEnergy (Set.IicExtend w) : ℝ≥0∞) ≤ pathEnergy (Set.IicExtend (ρ x)) :=
    iInf₂_le _ hxR_B
  have hnegB : -((pathEnergy (Set.IicExtend (ρ x)) : ℝ≥0∞) : EReal) ≤
      -((⨅ w ∈ B, pathEnergy (Set.IicExtend w) : ℝ≥0∞) : EReal) :=
    EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hinfB)
  have hstop : pathEnergy (Set.IicExtend (ρ x)) ≤ pathEnergy x := by
    have hExt : Set.IicExtend (ρ x : Set.Iic R → EuclideanSpace ℝ (Fin d)) =
        fun t : ℝ≥0 => (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (min t R) := by
      funext t
      rw [Set.IicExtend_apply]
      simp [ρ, min_comm]
    rw [hExt]
    exact pathEnergy_stop_le (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) R
  have hneg_stop : -(pathEnergy x : EReal) ≤
      -((pathEnergy (Set.IicExtend (ρ x)) : ℝ≥0∞) : EReal) :=
    EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 hstop)
  have hmeas_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (P.map fun ω ↦ ε • (W ω).restrict (Set.Iic R)) B ≤ (P.map fun ω ↦ ε • W ω) G := by
    refine Eventually.of_forall fun ε => ?_
    have hWm : AEMeasurable W P := aemeasurable_continuousMap_of_isBrownianVec hW
    have h1 : AEMeasurable (fun ω ↦ ε • (W ω).restrict (Set.Iic R)) P :=
      ((continuous_const_smul ε).comp (ContinuousMap.continuous_restrict (Set.Iic R))).measurable.comp_aemeasurable hWm
    have h2 : AEMeasurable (fun ω ↦ ε • W ω) P :=
      (continuous_const_smul ε).measurable.comp_aemeasurable hWm
    rw [Measure.map_apply_of_aemeasurable h1 hBopen.measurableSet,
      Measure.map_apply_of_aemeasurable h2 hG.measurableSet]
    refine measure_mono ?_
    intro ω hω
    have hmem : ε • W ω ∈ {y : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | ∀ t : ℝ≥0, t ≤ R → dist (y t) (x t) < δ} := by
      intro t htR
      have hle : dist ((ε • (W ω).restrict (Set.Iic R)) ⟨t, htR⟩) ((ρ x) ⟨t, htR⟩) ≤
          dist (ε • (W ω).restrict (Set.Iic R)) (ρ x) :=
        ContinuousMap.dist_apply_le_dist (f := ε • (W ω).restrict (Set.Iic R)) (g := ρ x) ⟨t, htR⟩
      have hdist_eq : dist ((ε • W ω) t) (x t) =
          dist ((ε • (W ω).restrict (Set.Iic R)) ⟨t, htR⟩) ((ρ x) ⟨t, htR⟩) := rfl
      rw [hdist_eq]
      exact lt_of_le_of_lt hle hω
    exact hsub hmem
  have hmono := liminf_mul_log_mono (l := 𝓝[>] 0) (ε := fun ε : ℝ ↦ ε ^ 2) tendsto_sq_nhdsGT_zero
    (a := fun ε : ℝ ↦ (P.map fun ω ↦ ε • (W ω).restrict (Set.Iic R)) B)
    (b := fun ε : ℝ ↦ (P.map fun ω ↦ ε • W ω) G) hmeas_le
  exact hneg_stop.trans (hnegB.trans (hlow.trans hmono))

/-- The upper bound of Schilder's theorem on the half-line at a level `r` strictly below the infimum
of the energy on a closed set. -/
private lemma limsup_mul_log_measure_smul_le_of_lt_iInf {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hW : IsBrownianVec (fun t ω ↦ W ω t) P)
    {F : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hF : IsClosed F) {r : ℝ≥0}
    (hr : ((r : ℝ≥0∞) : EReal) < ((⨅ x ∈ F, pathEnergy x : ℝ≥0∞) : EReal)) :
    limsup (fun ε : ℝ ↦ ((ε ^ 2 : ℝ) : EReal) * ENNReal.log ((P.map fun ω ↦ ε • W ω) F)) (𝓝[>] 0) ≤
      -((r : ℝ≥0∞) : EReal) := by
  obtain ⟨R, δ, hδ, hsep⟩ := exists_dist_ge_of_isClosed_of_lt_iInf_pathEnergy hF hr
  have hc : CompactSpace (Set.Iic R) := compactSpace_Iic R
  let L : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := {y | pathEnergy y ≤ (r : ℝ≥0∞)}
  let ρ : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → C(Set.Iic R, EuclideanSpace ℝ (Fin d)) :=
    fun y => y.restrict (Set.Iic R)
  let F' : Set C(Set.Iic R, EuclideanSpace ℝ (Fin d)) := {w | ∀ x ∈ L, δ ≤ dist w (ρ x)}
  have hF'closed : IsClosed F' := by
    have heq : F' = ⋂ x ∈ L, {w : C(Set.Iic R, EuclideanSpace ℝ (Fin d)) | δ ≤ dist w (ρ x)} := by
      ext w
      simp [F']
    rw [heq]
    refine isClosed_iInter fun x => isClosed_iInter fun _ => ?_
    exact isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hF'lower : ((r : ℝ≥0∞) : EReal) ≤ ((⨅ w ∈ F', pathEnergy (Set.IicExtend w) : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_le_coe_ennreal_iff]
    refine le_iInf₂ fun w hw => ?_
    by_contra hlt
    rw [not_le] at hlt
    have hproj : Continuous fun s : ℝ≥0 => (⟨min R s, min_le_left R s⟩ : Set.Iic R) :=
      Continuous.subtype_mk (f := fun s : ℝ≥0 => min R s) (by fun_prop) (fun _ => min_le_left R _)
    have hcont : Continuous (Set.IicExtend (w : Set.Iic R → EuclideanSpace ℝ (Fin d)) : ℝ≥0 → EuclideanSpace ℝ (Fin d)) := by
      have h := w.continuous.comp hproj
      change Continuous (fun s : ℝ≥0 => w ⟨min R s, min_le_left R s⟩)
      exact h
    let x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := ⟨Set.IicExtend w, hcont⟩
    have hxL : x ∈ L := le_of_lt hlt
    have hdist0 : dist w (ρ x) = 0 := by
      rw [dist_eq_zero]
      apply ContinuousMap.ext
      intro t
      change w t = Set.IicExtend (w : Set.Iic R → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0)
      rw [Set.IicExtend_apply]
      congr 1
      ext
      exact (min_eq_right t.2).symm
    have hle := hw x hxL
    rw [hdist0] at hle
    exact (not_le_of_gt hδ) hle
  have hbound : limsup (fun ε : ℝ ↦ ((ε ^ 2 : ℝ) : EReal) *
      ENNReal.log ((P.map fun ω ↦ ε • (W ω).restrict (Set.Iic R)) F')) (𝓝[>] 0) ≤ -((r : ℝ≥0∞) : EReal) := by
    refine ((hasLargeDeviationPrinciple_smul_restrict hW R).limsup_le_of_isClosed F' hF'closed).trans ?_
    exact EReal.neg_le_neg_iff.2 hF'lower
  have hle_meas : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (P.map fun ω ↦ ε • W ω) F ≤ (P.map fun ω ↦ ε • (W ω).restrict (Set.Iic R)) F' := by
    refine Eventually.of_forall fun ε => ?_
    have hWm : AEMeasurable W P := aemeasurable_continuousMap_of_isBrownianVec hW
    have h1 : AEMeasurable (fun ω ↦ ε • W ω) P :=
      (continuous_const_smul ε).measurable.comp_aemeasurable hWm
    have h2 : AEMeasurable (fun ω ↦ ε • (W ω).restrict (Set.Iic R)) P :=
      ((continuous_const_smul ε).comp (ContinuousMap.continuous_restrict (Set.Iic R))).measurable.comp_aemeasurable hWm
    rw [Measure.map_apply_of_aemeasurable h1 hF.measurableSet,
      Measure.map_apply_of_aemeasurable h2 hF'closed.measurableSet]
    refine measure_mono ?_
    intro ω hω
    have hmem : ρ (ε • W ω) ∈ F' := by
      intro x hxL
      obtain ⟨t, htR, htdist⟩ := hsep x hxL (ε • W ω) hω
      have hle : dist (ρ (ε • W ω) ⟨t, htR⟩) (ρ x ⟨t, htR⟩) ≤ dist (ρ (ε • W ω)) (ρ x) :=
        ContinuousMap.dist_apply_le_dist (f := ρ (ε • W ω)) (g := ρ x) ⟨t, htR⟩
      have hdist_eq : dist (ρ (ε • W ω) ⟨t, htR⟩) (ρ x ⟨t, htR⟩) = dist ((ε • W ω) t) (x t) := rfl
      rw [hdist_eq] at hle
      exact htdist.trans hle
    have hsmul : ρ (ε • W ω) = ε • (W ω).restrict (Set.Iic R) := by
      apply ContinuousMap.ext
      intro t
      rfl
    rwa [hsmul] at hmem
  exact (limsup_mul_log_mono (l := 𝓝[>] 0) (ε := fun ε : ℝ ↦ ε ^ 2) tendsto_sq_nhdsGT_zero hle_meas).trans hbound

/-- Schilder's theorem on the half-line, an extension of [kallenberg2021], Theorem 24.6, used for
Theorems 24.14 and 24.18: if `W` is a Brownian motion in `ℝᵈ` with continuous paths, the paths `ε W`
satisfy the large deviation principle in `C(ℝ≥0, ℝᵈ)` as `ε → 0`, with speed `ε²` and the good rate
`pathEnergy`, which is `½ ∫_0^∞ |ẋ|²` on the Cameron–Martin space and `∞` outside it. -/
theorem hasLargeDeviationPrinciple_smul_brownianMotion_halfLine {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hW : IsBrownianVec (fun t ω ↦ W ω t) P) :
    HasLargeDeviationPrinciple (fun ε : ℝ ↦ P.map fun ω ↦ ε • W ω) (fun ε ↦ ε ^ 2) (𝓝[>] 0)
      (fun x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ pathEnergy x) ∧
      IsGoodRateFunction fun x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ pathEnergy x := by
  refine ⟨⟨tendsto_sq_nhdsGT_zero, fun G hG => le_liminf_mul_log_measure_smul hW hG, ?_⟩,
    isGoodRateFunction_pathEnergy⟩
  intro F hF
  let I : ℝ≥0∞ := ⨅ x ∈ F, pathEnergy x
  change limsup (fun ε : ℝ ↦ ((ε ^ 2 : ℝ) : EReal) * ENNReal.log ((P.map fun ω ↦ ε • W ω) F)) (𝓝[>] 0) ≤
    -((I : ℝ≥0∞) : EReal)
  by_cases hI : I = 0
  · rw [hI, EReal.coe_ennreal_zero, neg_zero]
    refine limsup_le_of_le (h := Eventually.of_forall fun ε => ?_)
    have hprob : IsProbabilityMeasure P := isProbabilityMeasure_of_isBrownianVec hW
    have hμle : (P.map fun ω ↦ ε • W ω) F ≤ 1 := by
      calc (P.map fun ω ↦ ε • W ω) F ≤ (P.map fun ω ↦ ε • W ω) Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    have hlog : ENNReal.log ((P.map fun ω ↦ ε • W ω) F) ≤ 0 := by
      simpa [ENNReal.log_one] using ENNReal.log_monotone hμle
    have hε2 : (0 : EReal) ≤ ((ε ^ 2 : ℝ) : EReal) := by exact_mod_cast sq_nonneg ε
    calc ((ε ^ 2 : ℝ) : EReal) * ENNReal.log ((P.map fun ω ↦ ε • W ω) F)
        ≤ ((ε ^ 2 : ℝ) : EReal) * 0 := mul_le_mul_of_nonneg_left hlog hε2
      _ = 0 := mul_zero _
  · have hIpos : (0 : EReal) < ((I : ℝ≥0∞) : EReal) :=
      EReal.coe_ennreal_pos_iff_ne_zero.mpr hI
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨s, hs1, hs2⟩ := EReal.lt_iff_exists_real_btwn.mp hcon
    have hneg_s : (-s : EReal) < ((I : ℝ≥0∞) : EReal) := by
      have := EReal.neg_lt_neg_iff.2 hs1
      simpa using this
    obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ≥0, (-s : EReal) < ((r : ℝ≥0∞) : EReal) ∧
        ((r : ℝ≥0∞) : EReal) < ((I : ℝ≥0∞) : EReal) := by
      by_cases hneg : (-s : ℝ) < 0
      · refine ⟨0, ?_, ?_⟩
        · have h0 : (((0 : ℝ≥0) : ℝ≥0∞) : EReal) = 0 := by simp
          rw [h0]
          exact_mod_cast hneg
        · simpa using hIpos
      · push Not at hneg
        obtain ⟨x, hx1, hx2⟩ := EReal.lt_iff_exists_real_btwn.mp hneg_s
        have hxpos : 0 < x := by
          have h0le : (0 : EReal) ≤ (-s : EReal) := by
            exact_mod_cast hneg
          exact EReal.coe_lt_coe_iff.mp (h0le.trans_lt hx1)
        let r : ℝ≥0 := Real.toNNReal x
        have hrx : (r : ℝ) = x := Real.coe_toNNReal x hxpos.le
        refine ⟨r, ?_, ?_⟩
        · rw [EReal.coe_nnreal_eq_coe_real, hrx]
          exact hx1
        · rw [EReal.coe_nnreal_eq_coe_real, hrx]
          exact hx2
    have hbound := limsup_mul_log_measure_smul_le_of_lt_iInf hW hF hr2
    have hneg_r : -((r : ℝ≥0∞) : EReal) < (s : EReal) := by
      have := EReal.neg_lt_comm.mpr hr1
      simpa using this
    exact (not_lt_of_ge hs2.le) (hbound.trans_lt hneg_r)

/-- Used for [kallenberg2021], Theorem 24.14: Schilder's theorem on the half-line for the paths
`√ε W`, with speed `ε`. -/
theorem hasLargeDeviationPrinciple_sqrt_smul_brownianMotion_halfLine {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hW : IsBrownianVec (fun t ω ↦ W ω t) P) :
    HasLargeDeviationPrinciple (fun ε : ℝ ↦ P.map fun ω ↦ √ε • W ω) (fun ε ↦ ε) (𝓝[>] 0)
      (fun x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ pathEnergy x) ∧
      IsGoodRateFunction fun x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ pathEnergy x := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h : Tendsto Real.sqrt (𝓝 0) (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.tendsto 0
      rw [Real.sqrt_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Real.sqrt_pos.2 hε
  have hmain := hasLargeDeviationPrinciple_smul_brownianMotion_halfLine hW
  have hcomp := hasLargeDeviationPrinciple_comp hmain.1 hsqrt
  have hsq : (fun ε : ℝ ↦ (√ε) ^ 2) =ᶠ[𝓝[>] 0] fun ε : ℝ ↦ ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Real.sq_sqrt hε.le
  exact ⟨(hasLargeDeviationPrinciple_congr (EventuallyEq.refl _ _) hsq).mp hcomp, hmain.2⟩

/-- Used for [kallenberg2021], Theorem 24.18: Schilder's theorem on the half-line for the paths
`c k W`, along a family of factors `c k` that tends to `0` from the right, with speed `(c k)²`. -/
theorem hasLargeDeviationPrinciple_smul_brownianMotion_halfLine_comp {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hW : IsBrownianVec (fun t ω ↦ W ω t) P)
    {κ : Type*} {l : Filter κ} {c : κ → ℝ} (hc : Tendsto c l (𝓝[>] 0)) :
    HasLargeDeviationPrinciple (fun k ↦ P.map fun ω ↦ c k • W ω) (fun k ↦ (c k) ^ 2) l
      (fun x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ pathEnergy x) ∧
      IsGoodRateFunction fun x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ pathEnergy x := by
  have hmain := hasLargeDeviationPrinciple_smul_brownianMotion_halfLine hW
  exact ⟨hasLargeDeviationPrinciple_comp hmain.1 hc, hmain.2⟩

end Kallenberg.Internal.LargeDeviations
