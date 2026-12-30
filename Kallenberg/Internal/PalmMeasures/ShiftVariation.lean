/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
public import Kallenberg.Internal.PalmMeasures.MovingEvents
public import Kallenberg.Internal.PalmMeasures.OrbitCoupling
public import Kallenberg.Internal.PalmMeasures.PairFlow
public import Kallenberg.Internal.PalmMeasures.ShiftMixture
import Kallenberg.Internal.Measure.TotalVariation
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! # Auxiliary results: Total variation of the shifted Palm version

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmVariation`.

The modified Palm version has the law of the original pair, shifted by a random vector `τ`, on an
extension of the space of the original pair. For a fixed value `a` of `τ`, the averages of the two
orbits differ by at most the total variation distance of `μ` and `μ ∗ δ_a`, see
`ShiftVariation.K_act_le`. By dominated convergence the averaged laws are then close, uniformly
along every sequence of events, see `ShiftVariation.tendsto_lintegral_K_act_tsub`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

section Kernel

variable {T : Type*} [MeasurableSpace T] {d : ℕ} [AddAction (EuclideanSpace ℝ (Fin d)) T]

omit [MeasurableSpace T] in
/-- The kernel `K μ A` has values at most `1` if `μ` is a probability measure. -/
theorem ShiftVariation.K_le_one (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    (A : Set (Measure (EuclideanSpace ℝ (Fin d)) × T)) (y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :
    ShiftMixture.K μ A y ≤ 1 :=
  prob_le_one

variable [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]

/-- The kernel at a shifted pair is the kernel of the shifted measure:
`K μ A (θ_a y) = K (μ ∗ δ_a) A y`. -/
theorem ShiftVariation.K_act (μ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ]
    {A : Set (Measure (EuclideanSpace ℝ (Fin d)) × T)} (hA : MeasurableSet A) (a : EuclideanSpace ℝ (Fin d))
    (y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :
    ShiftMixture.K μ A (PairFlow.act a y) = ShiftMixture.K (μ ∗ Measure.dirac a) A y := by
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ PairFlow.incl (PairFlow.act x y) :=
    (PairFlow.measurable_incl.comp (PairFlow.flow (d := d) (T := T)).measurable_uncurry).comp (measurable_const.prodMk measurable_id)
  rw [ShiftMixture.K, ShiftMixture.K, Measure.conv_dirac, Measure.map_apply (measurable_add_const a) (hm hA)]
  congr 1
  ext x
  simp only [Set.mem_preimage, PairFlow.incl_act, vaddPair_add]

/-- The averages over the orbits of `θ_a y` and of `y` differ by at most the total variation
distance of `μ` and `μ ∗ δ_a`. -/
theorem ShiftVariation.K_act_le (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ]
    {A : Set (Measure (EuclideanSpace ℝ (Fin d)) × T)} (hA : MeasurableSet A) (a : EuclideanSpace ℝ (Fin d))
    (y : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T) :
    ShiftMixture.K μ A (PairFlow.act a y) ≤ ShiftMixture.K μ A y + etvDist μ (μ ∗ Measure.dirac a) := by
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ PairFlow.incl (PairFlow.act x y) :=
    (PairFlow.measurable_incl.comp (PairFlow.flow (d := d) (T := T)).measurable_uncurry).comp (measurable_const.prodMk measurable_id)
  rw [ShiftVariation.K_act μ hA, etvDist_comm]
  exact Kallenberg.Internal.Measure.apply_le_add_etvDist (hm hA)

/-- Let the probability measures `μ n` be asymptotically invariant, let `Y` be a random pair and `τ`
a random vector. Then, along every sequence of events `A n`, the positive part of the difference of
the averaged probabilities for `θ_τ Y` and for `Y` tends to `0`. -/
theorem ShiftVariation.tendsto_lintegral_K_act_tsub {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (μ n)] (hμ : Measure.IsAsymptoticallyInvariant μ atTop)
    {Y : Ω → BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) × T} (hY : AEMeasurable Y P) {τ : Ω → EuclideanSpace ℝ (Fin d)}
    (hτ : AEMeasurable τ P) {A : ℕ → Set (Measure (EuclideanSpace ℝ (Fin d)) × T)} (hA : ∀ n, MeasurableSet (A n)) :
    Tendsto (fun n ↦ ∫⁻ ω, ShiftMixture.K (μ n) (A n) (PairFlow.act (τ ω) (Y ω)) ∂P - ∫⁻ ω, ShiftMixture.K (μ n) (A n) (Y ω) ∂P)
      atTop (𝓝 0) := by
  have hact : AEMeasurable (fun ω ↦ PairFlow.act (τ ω) (Y ω)) P :=
    (PairFlow.flow (d := d) (T := T)).measurable_uncurry.comp_aemeasurable (hY.prodMk hτ)
  have hdm : ∀ n, AEMeasurable (fun ω ↦ ShiftMixture.K (μ n) (A n) (PairFlow.act (τ ω) (Y ω)) - ShiftMixture.K (μ n) (A n) (Y ω)) P :=
    fun n ↦ ((ShiftMixture.measurableK (hA n)).comp_aemeasurable hact).sub ((ShiftMixture.measurableK (hA n)).comp_aemeasurable hY)
  have hlim : Tendsto
      (fun n ↦ ∫⁻ ω, (ShiftMixture.K (μ n) (A n) (PairFlow.act (τ ω) (Y ω)) - ShiftMixture.K (μ n) (A n) (Y ω)) ∂P) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := P) (f := fun _ ↦ 0) (fun _ ↦ 1) hdm
      (fun n ↦ ae_of_all _ fun ω ↦ tsub_le_self.trans (ShiftVariation.K_le_one (μ n) (A n) _)) (by simp)
      (ae_of_all _ fun ω ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hμ.2 (τ ω)) (fun _ ↦ zero_le)
        fun n ↦ tsub_le_iff_left.2 (ShiftVariation.K_act_le (μ n) (hA n) (τ ω) (Y ω)))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) fun n ↦ tsub_le_iff_left.2 ?_
  rw [← lintegral_add_right' _ (hdm n)]
  exact lintegral_mono fun ω ↦ le_add_tsub

end Kernel

section TotalVariation

variable {Ω Ω' T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [MeasurableSpace T] {d : ℕ}
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T} {ξ' : Ω' → Measure (EuclideanSpace ℝ (Fin d))} {η' : Ω' → T}

/-- [kallenberg2021], Theorem 31.8 (i) (Slivnyak, Zähle): let `(ξ, η)` be stationary, with
`0 < ξ̄ < ∞` almost surely, let `(ξ', η')` be a modified Palm version, and let the probability
measures `μ_n` be asymptotically invariant. Then the averaged laws `f ↦ E ∫ f(θ_x (ξ', η')) μ_n(dx)`
tend in total variation to the law of `(ξ, η)`. No ergodicity is needed. The case of `η` alone
follows by projection. -/
theorem tendsto_etvDist_shiftAveragedLaw_map [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) (hver : IsModifiedPalmVersion ξ' η' P' ξ η P)
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (μ n)] (hμ : Measure.IsAsymptoticallyInvariant μ atTop) :
    Tendsto (fun n ↦ etvDist (shiftAveragedLaw (μ n) ξ' η' P') (P.map fun ω ↦ (ξ ω, η ω))) atTop (𝓝 0) := by
  have hX : AEMeasurable (fun ω ↦ (ξ ω, η ω)) P := (hst 0).aemeasurable_snd
  have hX' : AEMeasurable (fun ω ↦ (ξ' ω, η' ω)) P' := HasLaw.aemeasurable hver
  have hP' : IsProbabilityMeasure P' := isProbabilityMeasure_of_isModifiedPalmVersion hξ hX.snd hpos hver
  have hb := OrbitCoupling.ae_isBoundedlyFinite hξ hst hpos hver
  obtain ⟨-, Ω₂, m₂, P₂, π, τ, hP₂, hπ, -, hτ, hid⟩ := exists_extension_identDistrib_vaddPair_modifiedPalmVersion hξ hst hpos hver
  have hrX : AEMeasurable (fun ω ↦ PairFlow.retract (ξ ω, η ω)) P := PairFlow.measurable_retract.comp_aemeasurable hX
  have hY : AEMeasurable (fun ω ↦ PairFlow.retract (ξ (π ω), η (π ω))) P₂ := hrX.comp_quasiMeasurePreserving hπ.quasiMeasurePreserving
  -- The averaged law of the Palm version, on the extension.
  have hα : ∀ n {A : Set (Measure (EuclideanSpace ℝ (Fin d)) × T)}, MeasurableSet A → shiftAveragedLaw (μ n) ξ' η' P' A =
      ∫⁻ ω, ShiftMixture.K (μ n) A (PairFlow.act (τ ω) (PairFlow.retract (ξ (π ω), η (π ω)))) ∂P₂ := by
    intro n A hA
    rw [ShiftMixture.mixture hA hX' hb]
    refine ((hid.comp ((ShiftMixture.measurableK (μ := μ n) hA).comp PairFlow.measurable_retract)).lintegral_eq.symm).trans ?_
    exact lintegral_congr fun ω ↦ congrArg (ShiftMixture.K (μ n) A) (PairFlow.retract_vaddPair (τ ω) (ξ (π ω), η (π ω)))
  -- The law of the original pair, on the extension.
  have hβ : ∀ n {A : Set (Measure (EuclideanSpace ℝ (Fin d)) × T)}, MeasurableSet A → P.map (fun ω ↦ (ξ ω, η ω)) A =
      ∫⁻ ω, ShiftMixture.K (μ n) A (PairFlow.retract (ξ (π ω), η (π ω))) ∂P₂ := by
    intro n A hA
    have hK : AEMeasurable (fun ω ↦ ShiftMixture.K (μ n) A (PairFlow.retract (ξ ω, η ω))) (P₂.map π) := by
      rw [hπ.map_eq]
      exact (ShiftMixture.measurableK hA).comp_aemeasurable hrX
    rw [← ShiftMixture.stationary (μ := μ n) hA hξ hst, ← lintegral_map' hK hπ.aemeasurable, hπ.map_eq]
  have hα₁ : ∀ n, shiftAveragedLaw (μ n) ξ' η' P' Set.univ = 1 := by
    intro n
    rw [hα n MeasurableSet.univ]
    simp [ShiftMixture.K]
  have hfin : ∀ n, IsFiniteMeasure (shiftAveragedLaw (μ n) ξ' η' P') := fun n ↦ ⟨by simp [hα₁ n]⟩
  refine MovingEvents.criterion (δ := fun _ ↦ 0) tendsto_const_nhds (fun n ↦ by simp [hα₁ n]) fun A hA ↦ ?_
  simp_rw [fun n ↦ hα n (hA n), fun n ↦ hβ n (hA n)]
  exact ShiftVariation.tendsto_lintegral_K_act_tsub hμ hY hτ.aemeasurable hA

end TotalVariation

end Kallenberg.Internal.PalmMeasures
