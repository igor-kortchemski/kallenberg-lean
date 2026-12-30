/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.SupportingMeasureDensities
public import Kallenberg.Internal.ErgodicTheory.HarrisInvariantMeasure
public import Kallenberg.Internal.ErgodicTheory.RecurrenceTransienceDichotomy
public import Kallenberg.Internal.LevyProcesses.LebesgueTime

/-! # Auxiliary results: positive and null recurrence and the size of the invariant measure

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SupportingMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}

/-- Used for [kallenberg2021], Theorem 26.20: for a Harris recurrent process on a nonempty space and
a nonzero, σ-finite invariant measure `lam`, the process is positive-recurrent if and only if `lam`
has finite total mass. -/
theorem isPositiveRecurrent_iff_of_invariant [Nonempty S] (h : IsHarrisRecurrent κ P ρ) {lam : Measure S}
    [SigmaFinite lam] (h0 : lam ≠ 0) (hlam : ∀ t, (κ t).Invariant lam) :
    IsPositiveRecurrent κ P ρ ↔ lam Set.univ < ∞ := by
  classical
  obtain ⟨lam₀, hlf₀, hinv₀, hlam₀ρ, hρlam₀, huniq⟩ := exists_invariant_of_isHarrisRecurrent h
  obtain ⟨c, hc⟩ := huniq lam inferInstance hlam
  have hc0 : c ≠ 0 := by
    intro hc0
    apply h0
    rw [hc]
    simp [hc0]
  have hc_ne_zero : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc0
  have hlam_univ_eq : lam Set.univ = (c : ℝ≥0∞) * lam₀ Set.univ := by
    rw [hc, Measure.smul_apply]
    simp [smul_eq_mul]
  have hiff : lam Set.univ < ∞ ↔ lam₀ Set.univ < ∞ := by
    rw [hlam_univ_eq]
    constructor
    · intro hlt
      exact ENNReal.lt_top_of_mul_ne_top_right hlt.ne hc_ne_zero
    · intro hlt
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hlt
  rw [hiff]
  constructor
  · intro hpos
    obtain ⟨lam', hlam'fin, hlam'ρ, hρlam', hlam'inv⟩ := hpos.exists_invariant
    have hρopen : ρ.IsOpenPosMeasure :=
      isOpenPosMeasure_of_hasContinuousPositiveDensity h.isConservativeFellerFamily.isFellerTransitionSemigroup
        h.hasContinuousPositiveDensity
    have hρpos : 0 < ρ Set.univ :=
      pos_iff_ne_zero.mpr (hρopen.open_pos Set.univ isOpen_univ Set.univ_nonempty)
    have hlam'ne : lam' ≠ 0 := by
      intro hlam'0
      have hzero : ρ Set.univ = 0 := hρlam' (by simp [hlam'0])
      exact hρpos.ne' hzero
    obtain ⟨c', hc'⟩ := huniq lam' (inferInstance : SigmaFinite lam') hlam'inv
    have hc'0 : c' ≠ 0 := by
      intro hc'0
      apply hlam'ne
      rw [hc']
      simp [hc'0]
    have hlam'_univ : lam' Set.univ = (c' : ℝ≥0∞) * lam₀ Set.univ := by
      rw [hc', Measure.smul_apply]
      simp [smul_eq_mul]
    have hfin : lam' Set.univ < ∞ := hlam'fin.measure_univ_lt_top
    have hprod : (c' : ℝ≥0∞) * lam₀ Set.univ < ∞ := hlam'_univ ▸ hfin
    exact ENNReal.lt_top_of_mul_ne_top_right hprod.ne (ENNReal.coe_ne_zero.2 hc'0)
  · intro hfin₀
    refine ⟨h, lam₀, ?_, hlam₀ρ, hρlam₀, hinv₀⟩
    exact ⟨hfin₀⟩

/-- [kallenberg2021], Theorem 26.20: on a nonempty space, a Harris recurrent process is
positive-recurrent if and only if it has an invariant distribution. -/
theorem isPositiveRecurrent_iff [Nonempty S] (h : IsHarrisRecurrent κ P ρ) :
    IsPositiveRecurrent κ P ρ ↔ ∃ lam : Measure S, IsInvariantLaw κ lam := by
  constructor
  · intro hpos
    obtain ⟨lam, hlamfin, hlamρ, hρlam, hlam_inv⟩ := hpos.exists_invariant
    have hρopen : ρ.IsOpenPosMeasure :=
      isOpenPosMeasure_of_hasContinuousPositiveDensity h.isConservativeFellerFamily.isFellerTransitionSemigroup
        h.hasContinuousPositiveDensity
    have hρpos : 0 < ρ Set.univ :=
      pos_iff_ne_zero.mpr (hρopen.open_pos Set.univ isOpen_univ Set.univ_nonempty)
    have hlamne : lam ≠ 0 := by
      intro hlam0
      have hzero : ρ Set.univ = 0 := hρlam (by simp [hlam0])
      exact hρpos.ne' hzero
    have hlam_univ_ne_zero : lam Set.univ ≠ 0 := by
      intro h0
      apply hlamne
      ext s
      exact measure_mono_null (Set.subset_univ s) h0
    have hlam_univ_ne_top : lam Set.univ ≠ ∞ := hlamfin.measure_univ_lt_top.ne
    let ν : Measure S := (lam Set.univ)⁻¹ • lam
    have hνprob : IsProbabilityMeasure ν := by
      refine ⟨? _⟩
      change (((lam Set.univ)⁻¹ : ℝ≥0∞) • lam) Set.univ = 1
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel hlam_univ_ne_zero hlam_univ_ne_top
    have hinvν : ∀ t, (κ t).Invariant ν := by
      intro t
      rw [Kernel.Invariant]
      change (((lam Set.univ)⁻¹ : ℝ≥0∞) • lam).bind (κ t) =
        (((lam Set.univ)⁻¹ : ℝ≥0∞) • lam)
      rw [Measure.bind_smul (lam Set.univ)⁻¹ lam (κ t).aemeasurable, (hlam_inv t).def]
    exact ⟨ν, hνprob, hinvν⟩
  · rintro ⟨lam, hlam⟩
    have : IsProbabilityMeasure lam := hlam.isProbabilityMeasure
    have h0 : lam ≠ 0 := IsProbabilityMeasure.ne_zero lam
    have hfin : lam Set.univ < ∞ := by
      rw [hlam.isProbabilityMeasure.measure_univ]
      exact ENNReal.one_lt_top
    exact (isPositiveRecurrent_iff_of_invariant h h0 hlam.invariant).mpr hfin

/-- [kallenberg2021], Theorem 26.20: for a Harris recurrent process and any nonzero, locally finite
invariant measure `lam`, the process is positive-recurrent if `lam` is finite, and null-recurrent if
`lam` is infinite. -/
theorem isNullRecurrent_iff (h : IsHarrisRecurrent κ P ρ) {lam : Measure S} [IsLocallyFiniteMeasure lam]
    (h0 : lam ≠ 0) (hlam : ∀ t, (κ t).Invariant lam) :
    (IsPositiveRecurrent κ P ρ ↔ lam Set.univ < ∞) ∧ (IsNullRecurrent κ P ρ ↔ lam Set.univ = ∞) := by
  have : Nonempty S := by
    by_contra hS
    rw [not_nonempty_iff] at hS
    exact h0 (Measure.eq_zero_of_isEmpty lam)
  have hpos : IsPositiveRecurrent κ P ρ ↔ lam Set.univ < ∞ :=
    isPositiveRecurrent_iff_of_invariant h h0 hlam
  refine ⟨hpos, ?_⟩
  constructor
  · intro hnull
    exact not_lt_top_iff.mp fun hlt => hnull.not_isPositiveRecurrent (hpos.mpr hlt)
  · intro htop
    refine ⟨h, fun hpos' => ?_⟩
    have hlt : lam Set.univ < ∞ := hpos.mp hpos'
    rw [htop] at hlt
    exact (lt_irrefl ∞) hlt

/-- [kallenberg2021], Theorem 26.20: on a compact space, every regular Feller process is
positive-recurrent. -/
theorem isPositiveRecurrent_of_compactSpace [CompactSpace S] (hP : IsConservativeFellerFamily κ P)
    (hρ : HasContinuousPositiveDensity κ ρ) : IsPositiveRecurrent κ P ρ := by
  classical
  rcases isEmpty_or_nonempty S with hEmpty | hS
  · have : IsEmpty S := hEmpty
    have hHarr : IsHarrisRecurrent κ P ρ := ⟨hP, hρ, fun x => (hEmpty.false x).elim⟩
    refine ⟨hHarr, 0, inferInstance, Measure.AbsolutelyContinuous.zero _, ?_, fun t => ?_⟩
    · rw [Measure.eq_zero_of_isEmpty ρ]
    · exact Measure.eq_zero_of_isEmpty _
  · have : Nonempty S := hS
    obtain ⟨hdisj, -⟩ := isHarrisRecurrent_or_isUniformlyTransient hP hρ
    have hnotunif : ¬ IsUniformlyTransient P := by
      intro hU
      have hUuniv := hU isCompact_univ
      obtain ⟨x⟩ := hS
      have hPm : IsMarkovKernel P :=
        (isMarkovFamily_of_isConservativeFellerFamily hP).1.isMarkovKernel
      have hPx : IsProbabilityMeasure (P x) := hPm.isProbabilityMeasure x
      have hterm : ∫⁻ ω : CadlagPath S,
          ∫⁻ t : ℝ≥0, Set.univ.indicator (fun _ : S => (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal ∂P x < ∞ :=
        lt_of_le_of_lt (le_iSup (fun x : S =>
          ∫⁻ ω : CadlagPath S, ∫⁻ t : ℝ≥0, Set.univ.indicator (fun _ : S => (1 : ℝ≥0∞)) (ω.1 t)
            ∂lebesgueNNReal ∂P x) x) hUuniv
      have hinner : ∀ ω : CadlagPath S,
          ∫⁻ t : ℝ≥0, Set.univ.indicator (fun _ : S => (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal = ∞ := by
        intro ω
        have hind : (fun t : ℝ≥0 => Set.univ.indicator (fun _ : S => (1 : ℝ≥0∞)) (ω.1 t)) =
            fun _ => (1 : ℝ≥0∞) := by
          funext t
          simp
        rw [hind]
        calc ∫⁻ _ : ℝ≥0, (1 : ℝ≥0∞) ∂lebesgueNNReal
            = lebesgueNNReal Set.univ := by simp
          _ = ∞ := Kallenberg.Internal.LevyProcesses.lebesgueNNReal_univ
      have hconst : (fun ω : CadlagPath S =>
          ∫⁻ t : ℝ≥0, Set.univ.indicator (fun _ : S => (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal) =
          fun _ : CadlagPath S => ∞ := funext hinner
      rw [hconst] at hterm
      rw [lintegral_const, hPx.measure_univ, mul_one] at hterm
      exact (lt_irrefl ∞) hterm
    have hHarr : IsHarrisRecurrent κ P ρ := hdisj.resolve_right hnotunif
    obtain ⟨lam, hlf, hinv, hlamρ, hρlam, -⟩ := exists_invariant_of_isHarrisRecurrent hHarr
    have : IsLocallyFiniteMeasure lam := hlf
    have hfin : lam Set.univ < ∞ := isCompact_univ.measure_lt_top
    refine ⟨hHarr, lam, ?_, hlamρ, hρlam, hinv⟩
    exact ⟨hfin⟩

end Kallenberg.Internal.ErgodicTheory
