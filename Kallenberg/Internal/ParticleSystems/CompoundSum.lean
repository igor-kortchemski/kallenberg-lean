/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.LaplaceTransforms
public import Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.Laplace
public import Kallenberg.ParticleSystems.DefinitionsNullArrays
public import Kallenberg.Internal.ParticleSystems.CompoundLaws
public import Kallenberg.Internal.ParticleSystems.LaplaceOrder
public import Kallenberg.Internal.ParticleSystems.RowLaplace
-- `import all` for the private `measurable_measure_sum`
import all Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
-- `import all` for the private `measurableSet_singleton_zero_measure`
import all Kallenberg.Internal.ParticleSystems.CompoundLaws

/-! # Auxiliary results: Independent compound sums and localization

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ArrayLaws`.

The Laplace functional of a countable sum of independent compound Poisson processes, associated with
random measures `X_j`, is `e^{-s}`, where `s` is the sum of the expectations of `1 - e^{-X_j f}`
(`CompoundSum.companion`). If the `X_j` are independent and their sum is almost surely finite on
bounded sets, the sum of the compound Poisson processes is a compound Poisson process, almost surely
finite on bounded sets (`isRandomMeasure_and_isCompoundPoissonRandomMeasure_sum`). -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

open Kallenberg.Internal.PointProcesses

/-- Let `Y_j` be independent compound Poisson processes associated with the random measures `X_j`,
for `j` in a countable set. The Laplace functional of `∑_j Y_j` at `f` is `e^{-s}`, where `s` is the
sum of the expectations of `1 - e^{-X_j f}`. The sum `s` can be infinite. The independence of the
`X_j` is not needed. -/
theorem CompoundSum.companion {S Ω Ω' J : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace Ω'] [Countable J]
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure Q] {X : J → Ω → Measure S} {Y : J → Ω' → Measure S}
    (hm : ∀ j, Measurable (X j)) (hy : ∀ j, IsCompoundPoissonRandomMeasure (Y j) (P.map (X j)) Q) (hi : iIndepFun Y Q)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂(Measure.sum fun j ↦ Y j ω)) ∂Q) =
      ENNReal.expNeg (∑' j, ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂X j ω) ∂P) := by
  rw [RowLaplace.product (fun j ↦ (hy j).measurable) hi hf, expNeg_tsum_eq_tprod]
  refine tprod_congr fun j ↦ ?_
  rw [CompoundLaws.integral_expNeg_of_isCompoundPoissonRandomMeasure (hy j) hf]
  simp_rw [← oneSubExpNeg_eq_ofReal]
  exact congrArg _ (lintegral_map (measurable_oneSubExpNeg.comp (Measure.measurable_lintegral hf)) (hm j))

/-- The expectation of `e^{-Y}` is positive if `Y` is almost surely finite. -/
private lemma integral_expNeg_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ≥0∞} (hY : Measurable Y) (hfin : ∀ᵐ ω ∂P, Y ω ≠ ∞) : 0 < ∫ ω, ENNReal.expNeg (Y ω) ∂P := by
  have hint : Integrable (fun ω ↦ ENNReal.expNeg (Y ω)) P :=
    Integrable.of_bound (measurable_expNeg.comp hY).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (expNeg_nonneg _)]; exact expNeg_le_one _)
  rw [integral_pos_iff_support_of_nonneg_ae (.of_forall fun ω ↦ expNeg_nonneg _) hint]
  have h : P (Function.support fun ω ↦ ENNReal.expNeg (Y ω)) = P Set.univ := by
    refine measure_congr (eventuallyEqSet_univ.2 ?_)
    filter_upwards [hfin] with ω hω using ((expNeg_pos_iff _).2 hω).ne'
  rw [h, measure_univ]
  exact one_pos

/-- A measure `Λ` on the space of measures is σ-finite off the zero measure, if the integrals of
`1 - e^{-μ B}` are finite for the sets `B` of a localizing sequence. -/
private lemma sigmaFinite_restrict_compl_zero {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {Λ : Measure (Measure S)} (h : ∀ k, ∫⁻ μ, ENNReal.oneSubExpNeg (μ (LocalizedSpace.seq S k)) ∂Λ ≠ ∞) :
    SigmaFinite (Λ.restrict {0}ᶜ) := by
  let A (p : ℕ × ℕ) : Set (Measure S) :=
    {μ | ((p.2 : ℝ≥0∞) + 1)⁻¹ ≤ ENNReal.oneSubExpNeg (μ (LocalizedSpace.seq S p.1))}
  refine Measure.sigmaFinite_of_countable (S := insert {0} (Set.range A)) ((Set.countable_range A).insert _) ?_ ?_
  · rintro s (rfl | ⟨p, rfl⟩)
    · rw [Measure.restrict_apply measurableSet_singleton_zero_measure]
      simp
    · refine (Measure.restrict_apply_le _ _).trans_lt ?_
      have h0 : ((p.2 : ℝ≥0∞) + 1)⁻¹ ≠ 0 := by simp
      have h1 : ((p.2 : ℝ≥0∞) + 1)⁻¹ ≠ ∞ := by simp
      refine (meas_ge_le_lintegral_div (measurable_oneSubExpNeg.comp
        (Measure.measurable_coe (LocalizedSpace.measurableSet_seq p.1))).aemeasurable h0 h1).trans_lt ?_
      exact ENNReal.div_lt_top (h p.1) h0
  · refine Set.eq_univ_of_forall fun μ ↦ ?_
    by_cases hμ : ∀ k, μ (LocalizedSpace.seq S k) = 0
    · refine Set.mem_sUnion.2 ⟨{0}, Set.mem_insert _ _, ?_⟩
      rw [Set.mem_singleton_iff, ← Measure.measure_univ_eq_zero, ← LocalizedSpace.iUnion_seq]
      exact measure_iUnion_null hμ
    · push Not at hμ
      obtain ⟨k, hk⟩ := hμ
      have hpos : ENNReal.oneSubExpNeg (μ (LocalizedSpace.seq S k)) ≠ 0 := by
        intro h0
        have h1 := min_le_two_mul_oneSubExpNeg (μ (LocalizedSpace.seq S k))
        rw [h0, mul_zero, nonpos_iff_eq_zero] at h1
        rcases min_choice (μ (LocalizedSpace.seq S k)) 1 with h2 | h2 <;> simp_all
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos
      refine Set.mem_sUnion.2 ⟨A (k, n), Set.mem_insert_of_mem _ ⟨_, rfl⟩, ?_⟩
      exact (ENNReal.inv_le_inv.2 le_self_add).trans hn.le

/-- [kallenberg2021], before Lemma 30.2: let `ξ_j` be independent random measures whose sum is
almost surely finite on bounded sets, and let `ζ_j` be independent compound Poisson processes
associated with the `ξ_j`. Then `∑_j ζ_j` is almost surely finite on bounded sets, and it is a
compound Poisson process whose characteristic measure is the sum of the laws of the `ξ_j`. If there
are infinitely many terms, this sum can have an infinite mass at the zero measure. -/
theorem isRandomMeasure_and_isCompoundPoissonRandomMeasure_sum {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {ι : Type*} [Countable ι] {ξ : ι → Ω → Measure S} (hξ : ∀ j, Measurable (ξ j)) (hind : iIndepFun ξ P)
    (hfin : ∀ᵐ ω ∂P, (Measure.sum fun j ↦ ξ j ω).IsBoundedlyFinite) {ζ : ι → Ω' → Measure S}
    (hζ : ∀ j, IsCompoundPoissonRandomMeasure (ζ j) (P.map (ξ j)) P') (hindζ : iIndepFun ζ P') :
    IsRandomMeasure (fun ω ↦ Measure.sum fun j ↦ ζ j ω) P' ∧
      IsCompoundPoissonRandomMeasure (fun ω ↦ Measure.sum fun j ↦ ζ j ω) (Measure.sum fun j ↦ P.map (ξ j)) P' := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have : IsProbabilityMeasure P' := hindζ.isProbabilityMeasure
  have hX : IsRandomMeasure (fun ω ↦ Measure.sum fun j ↦ ξ j ω) P := ⟨measurable_measure_sum hξ, hfin⟩
  have hYm : Measurable fun ω ↦ Measure.sum fun j ↦ ζ j ω := measurable_measure_sum fun j ↦ (hζ j).measurable
  -- the exponent of the companion formula is an integral with respect to the sum of the laws
  have hD {f : S → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ μ, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂μ) ∂(Measure.sum fun j ↦ P.map (ξ j)) =
        ∑' j, ∫⁻ ω, ENNReal.oneSubExpNeg (∫⁻ s, f s ∂ξ j ω) ∂P := by
    rw [lintegral_sum_measure]
    exact tsum_congr fun j ↦
      lintegral_map (measurable_oneSubExpNeg.comp (Measure.measurable_lintegral hf)) (hξ j)
  have hY : IsRandomMeasure (fun ω ↦ Measure.sum fun j ↦ ζ j ω) P' :=
    LaplaceOrder.finite hX hYm fun f hf _ ↦ by
      rw [CompoundSum.companion hξ hζ hindζ hf.coe_nnreal_ennreal]
      exact RowLaplace.bound hξ hind hf.coe_nnreal_ennreal
  refine ⟨hY, hYm, ?_⟩
  have hσ : SigmaFinite ((Measure.sum fun j ↦ P.map (ξ j)).restrict {0}ᶜ) := by
    refine sigmaFinite_restrict_compl_zero fun k ↦ ?_
    have hB : MeasurableSet (LocalizedSpace.seq S k) := LocalizedSpace.measurableSet_seq k
    have hf : Measurable ((LocalizedSpace.seq S k).indicator (1 : S → ℝ≥0∞)) := measurable_one.indicator hB
    have hpos := integral_expNeg_pos (P := P) ((Measure.measurable_coe hB).comp hX.measurable) (by
      filter_upwards [hfin] with ω hω
      exact (hω.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq k)).ne)
    have hle := RowLaplace.bound hξ hind hf
    rw [← hD hf] at hle
    simp_rw [lintegral_indicator_one hB] at hle
    exact (expNeg_pos_iff _).1 (hpos.trans_le hle)
  obtain ⟨Q, hQ, hQc⟩ := CompoundLaws.exists_isCompoundPoissonRandomMeasure (Measure.sum fun j ↦ P.map (ξ j))
  have hL {f : S → ℝ≥0∞} (hf : Measurable f) :
      ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂(Measure.sum fun j ↦ ζ j ω)) ∂P' = ∫ μ, ENNReal.expNeg (∫⁻ s, f s ∂μ) ∂Q := by
    rw [CompoundSum.companion hξ hζ hindζ hf, ← hD hf,
      CompoundLaws.integral_expNeg_of_isCompoundPoissonRandomMeasure hQc hf]
    simp_rw [oneSubExpNeg_eq_ofReal]
  have hW : IsRandomMeasure (fun μ : Measure S ↦ μ) Q :=
    LaplaceOrder.finite hY hQc.measurable fun f hf _ ↦ (hL hf.coe_nnreal_ennreal).le
  have hlaw := Kallenberg.Internal.PointProcesses.identDistrib_of_integral_expNeg_eq hY hW fun f hf _ ↦ hL hf.coe_nnreal_ennreal
  obtain ⟨Q₀, hQ₀, hpois, hmap⟩ := hQc.exists_isPoissonProcess
  exact ⟨Q₀, hQ₀, hpois, hYm.aemeasurable, hlaw.map_eq.trans hmap.map_eq⟩

@[inherit_doc isRandomMeasure_and_isCompoundPoissonRandomMeasure_sum]
alias CompoundSum.isRandomMeasure_and_isCompoundPoissonRandomMeasure_sum := isRandomMeasure_and_isCompoundPoissonRandomMeasure_sum

end Kallenberg.Internal.ParticleSystems
