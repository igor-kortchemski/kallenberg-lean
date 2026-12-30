/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.ConvexAveragingSequences
public import Kallenberg.Internal.ErgodicTheory.AbstractMeanErgodicTheorem

/-! # Auxiliary results: Wiener's theorem: convergence in L^p

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ConvexAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- [kallenberg2021], Theorem 25.14 (Wiener), convergence in `L^p`: if `f` is in `L^p` for the law
of `ξ`, with `1 ≤ p < ∞`, then the averages converge in `L^p` to the conditional expectation given
`𝓘_ξ`. The function `f` is real, of any sign. -/
theorem tendsto_eLpNorm_inv_volume_mul_setIntegral_sub_condExp_jointInvariants
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {S : Type*} [MeasurableSpace S] {ξ : Ω → S} {T : EuclideanSpace ℝ (Fin d) → S → S}
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hξ : Measurable ξ) (hT : IsMeasurableFlow T)
    (hTξ : ∀ s, MeasurePreserving (T s) (P.map ξ) (P.map ξ)) (hB : IsConvexAveragingSequence B)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {f : S → ℝ} (hf : MemLp f p (P.map ξ)) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ (volume.real (B n))⁻¹ * (∫ s in B n, f (T s (ξ ω))) -
      P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω) p P) atTop (𝓝 0) := by
  have hQ : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  have hprob : ∀ n, IsProbabilityMeasure (convexAverageMeasure B n) :=
    convexAverageMeasure_isProbabilityMeasure hB
  have hμ : Measure.IsAsymptoticallyInvariant (convexAverageMeasure B) atTop :=
    isAsymptoticallyInvariant_convexAverageMeasure hB
  have hmain := tendsto_eLpNorm_integral_sub_condExp_jointInvariants (Q := P.map ξ) (T := T) (X := ξ)
    (μ := convexAverageMeasure B) (l := atTop) hT hTξ (hξ.measurePreserving P) hμ hp hp' hf
  have hcond : (fun ω ↦ ((P.map ξ)[f | MeasurableSpace.jointInvariants T]) (ξ ω))
      =ᵐ[P] P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] :=
    (condExp_comp_measurePreserving (jointInvariants_le T) (hξ.measurePreserving P)
      (hf.integrable hp)).symm
  refine Tendsto.congr' ?_ hmain
  filter_upwards [convexAverageMeasure_eventually_eq_inv_smul_restrict hB] with n hn
  refine eLpNorm_congr_ae ?_
  filter_upwards [hcond] with ω hω
  have hint : ∫ s, f (T s (ξ ω)) ∂(convexAverageMeasure B n) =
      (volume.real (B n))⁻¹ * ∫ s in B n, f (T s (ξ ω)) := by
    rw [hn, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, Measure.real]
  simp only [hint, hω]

end Kallenberg.Internal.ErgodicTheory
