/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.ConditionalInvariantLaws
public import Kallenberg.Internal.ErgodicTheory.EmpiricalLimitErgodicity
public import Kallenberg.Internal.ErgodicTheory.MeasurableErgodicMeasures
public import Kallenberg.Internal.ErgodicTheory.WienerNonnegativeConvergence
public import Kallenberg.Internal.ErgodicTheory.ConvexAveragingSequences

/-! # Auxiliary results: Every invariant law is a unique mixture of ergodic laws

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ErgodicDecomposition`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

variable {d : ℕ} {S : Type*} [MeasurableSpace S] {T : EuclideanSpace ℝ (Fin d) → S → S}

/-- [kallenberg2021], Theorem 25.24 (ii) (Krylov and Bogolioubov): on a Borel space, every
probability measure `μ` that is invariant under a measurable flow `(T_s)`, `s ∈ ℝ^d`, is a mixture
`μ = ∫ m ν(dm)` for a unique probability measure `ν` that is carried by the ergodic measures. The
mixture is `Measure.join ν`. -/
theorem existsUnique_join_ergodicFamily_eq [StandardBorelSpace S] (hT : IsMeasurableFlow T) {μ : Measure S} [IsProbabilityMeasure μ]
    (hμ : ∀ s, MeasurePreserving (T s) μ μ) :
    ∃! ν : Measure (Measure S), IsProbabilityMeasure ν ∧ (∀ᵐ κ ∂ν, IsProbabilityMeasure κ ∧ ErgodicFamily T κ) ∧ ν.join = μ := by
  obtain ⟨κ, hκ_meas, hκ_prob, hκ_law, hκ_ae⟩ :=
    exists_measurable_hasConditionalLaw_jointInvariants hT hμ
  have hJ : MeasurableSpace.jointInvariants T ≤ ‹MeasurableSpace S› := jointInvariants_le T
  have hκ_amb : Measurable κ := hκ_meas.mono hJ le_rfl
  have hκ_erg : ∀ᵐ x ∂μ, IsProbabilityMeasure (κ x) ∧ ErgodicFamily T (κ x) := by
    filter_upwards [hκ_ae] with x hx
    exact ⟨hκ_prob x, hx.2.1⟩
  -- Existence: the law of the conditional measure.
  have hmap_prob : IsProbabilityMeasure (μ.map κ) :=
    (Measure.isProbabilityMeasure_map_iff hκ_amb.aemeasurable).2 inferInstance
  have hmap_erg : ∀ᵐ m ∂μ.map κ, IsProbabilityMeasure m ∧ ErgodicFamily T m := by
    rw [ae_map_iff hκ_amb.aemeasurable (measurableSet_ergodicFamily hT)]
    exact hκ_erg
  have hmap_join : (μ.map κ).join = μ := by
    ext A hA
    rw [Measure.join_apply hA]
    calc ∫⁻ m, m A ∂(μ.map κ)
        = ∫⁻ x, κ x A ∂μ := lintegral_map (Measure.measurable_coe hA) hκ_amb
      _ = ∫⁻ x, μ⁻[A.indicator (1 : S → ℝ≥0∞) | MeasurableSpace.jointInvariants T] x ∂μ :=
            lintegral_congr_ae (condLExp_indicator_eq_measure_ae hκ_prob hκ_law hA).symm
      _ = ∫⁻ x, A.indicator (1 : S → ℝ≥0∞) x ∂μ := lintegral_condLExp hJ μ _
      _ = μ A := lintegral_indicator_one hA
  refine ⟨μ.map κ, ⟨hmap_prob, hmap_erg, hmap_join⟩, ?_⟩
  intro ν hν
  obtain ⟨hν_prob, hν_erg, hν_join⟩ := hν
  -- Choose a countable measure-determining π-system and balls as averaging sequence.
  let E := EuclideanSpace ℝ (Fin d)
  let B : ℕ → Set E := fun n ↦ Metric.ball (0 : E) (n : ℝ)
  have hB : IsConvexAveragingSequence B := isConvexAveragingSequence_ball
  obtain ⟨A, hA_meas, hA_pi, hA_gen, -⟩ := exists_measureDetermining_sequence S
  -- The empirical averages converge to `m A_k` for `ν`-almost every `m`.
  have hν_conv : ∀ᵐ m ∂ν, ∀ k : ℕ, ∀ᵐ y ∂m,
      Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n,
        (A k).indicator (1 : S → ℝ≥0∞) (T s y)) atTop (𝓝 (m (A k))) := by
    filter_upwards [hν_erg] with m hm
    have hm_prob : IsProbabilityMeasure m := hm.1
    exact fun k ↦
      ae_tendsto_inv_volume_mul_setLIntegral_indicator_eq_measure_of_ergodicFamily
        hT hm.2 hB (hA_meas k)
  -- The same averages converge to `κ y A_k` for `μ`-almost every `y`.
  have hconv_μ_each : ∀ k : ℕ, ∀ᵐ y ∂μ,
      Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n,
        (A k).indicator (1 : S → ℝ≥0∞) (T s y)) atTop (𝓝 (κ y (A k))) := by
    intro k
    have hWie := ae_tendsto_inv_volume_mul_setLIntegral_indicator_condLExp
      (Q := μ) (T := T) (B := B) hT hμ hB (hA_meas k)
    have hcond := condLExp_indicator_eq_measure_ae hκ_prob hκ_law (hA_meas k)
    filter_upwards [hWie, hcond] with y hy hc
    rw [hc] at hy
    exact hy
  let P : S → Prop := fun y ↦ ∀ k : ℕ,
      Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n,
        (A k).indicator (1 : S → ℝ≥0∞) (T s y)) atTop (𝓝 (κ y (A k)))
  have hP_ae : ∀ᵐ y ∂μ, P y := ae_all_iff.2 hconv_μ_each
  let Z : Set S := toMeasurable μ {y | ¬ P y}
  have hZ_meas : MeasurableSet Z := measurableSet_toMeasurable μ _
  have hZ_null : μ Z = 0 := by
    change μ (toMeasurable μ {y | ¬ P y}) = 0
    rw [measure_toMeasurable, ← ae_iff]
    exact hP_ae
  have hZ_sub : {y | ¬ P y} ⊆ Z := subset_toMeasurable μ _
  -- For `ν`-almost every `m`, `m`-almost every `y` satisfies `κ y = m`.
  have hκ_eq_m : ∀ᵐ m ∂ν, ∀ᵐ y ∂m, κ y = m := by
    have hν_Z_zero : ∀ᵐ m ∂ν, m Z = 0 := by
      have hjoinZ : ∫⁻ m, m Z ∂ν = 0 := by
        rw [← Measure.join_apply hZ_meas, hν_join, hZ_null]
      exact (lintegral_eq_zero_iff (Measure.measurable_coe hZ_meas)).1 hjoinZ
    filter_upwards [hν_erg, hν_Z_zero, hν_conv] with m hm hmZ hmconv
    have hm_prob : IsProbabilityMeasure m := hm.1
    have hmconv_all : ∀ᵐ y ∂m, ∀ k : ℕ,
        Tendsto (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n,
          (A k).indicator (1 : S → ℝ≥0∞) (T s y)) atTop (𝓝 (m (A k))) :=
      ae_all_iff.2 hmconv
    have hnotZ : ∀ᵐ y ∂m, y ∉ Z := by
      rw [ae_iff]
      simpa using hmZ
    filter_upwards [hmconv_all, hnotZ] with y hyconv hyZ
    have hyP : P y := by
      by_contra hnot
      exact hyZ (hZ_sub hnot)
    have hEq : ∀ k : ℕ, κ y (A k) = m (A k) := by
      intro k
      exact (tendsto_nhds_unique (hyconv k) (hyP k)).symm
    have hκy_prob : IsProbabilityMeasure (κ y) := hκ_prob y
    refine ext_of_generate_finite (Set.range A) hA_gen hA_pi ?_ ?_
    · rintro C ⟨k, rfl⟩
      exact hEq k
    · simp [measure_univ]
  -- Identify the law of `κ` with `ν` on every measurable set of measures.
  symm
  refine Measure.ext fun 𝒜 h𝒜 ↦ ?_
  have hpre_meas : MeasurableSet (κ ⁻¹' 𝒜) := hκ_amb h𝒜
  have hind_ae : (fun m : Measure S ↦ m (κ ⁻¹' 𝒜)) =ᵐ[ν]
      fun m ↦ 𝒜.indicator (1 : Measure S → ℝ≥0∞) m := by
    filter_upwards [hν_erg, hκ_eq_m] with m hm hmeq
    have hm_prob : IsProbabilityMeasure m := hm.1
    by_cases hmA : m ∈ 𝒜
    · have hmem : ∀ᵐ y ∂m, y ∈ κ ⁻¹' 𝒜 :=
        hmeq.mono fun y hy ↦ by
          show κ y ∈ 𝒜
          rw [hy]
          exact hmA
      have hcomp : m ((κ ⁻¹' 𝒜)ᶜ) = 0 := by
        rw [ae_iff] at hmem
        exact hmem
      have h1 : m (κ ⁻¹' 𝒜) = 1 := (prob_compl_eq_zero_iff hpre_meas).1 hcomp
      rw [h1]
      simp [hmA]
    · have hnmem : ∀ᵐ y ∂m, y ∉ κ ⁻¹' 𝒜 :=
        hmeq.mono fun y hy ↦ by
          show κ y ∉ 𝒜
          rw [hy]
          exact hmA
      have h0 : m (κ ⁻¹' 𝒜) = 0 := by
        rw [ae_iff] at hnmem
        simpa [Set.preimage] using hnmem
      rw [h0]
      simp [hmA]
  calc (μ.map κ) 𝒜
      = μ (κ ⁻¹' 𝒜) := Measure.map_apply hκ_amb h𝒜
    _ = ν.join (κ ⁻¹' 𝒜) := by rw [hν_join]
    _ = ∫⁻ m, m (κ ⁻¹' 𝒜) ∂ν := Measure.join_apply hpre_meas
    _ = ∫⁻ m, 𝒜.indicator (1 : Measure S → ℝ≥0∞) m ∂ν := lintegral_congr_ae hind_ae
    _ = ν 𝒜 := lintegral_indicator_one h𝒜

end Kallenberg.Internal.ErgodicTheory
