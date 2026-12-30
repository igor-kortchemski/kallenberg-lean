/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.StationaryZeroInfinityLaws
public import Kallenberg.Internal.PalmMeasures.PalmKernelExistence
public import Kallenberg.Internal.PalmMeasures.InvariantPalmKernels

/-! # Stationarity and Palm disintegration

[kallenberg2021], 30.9, 31.1, 31.2. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Zero-infinity laws, 30.9 -/

section ZeroInfinity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

/-- [kallenberg2021], Lemma 30.9 (i), on `ℝ`: almost surely, a stationary random measure is not `0`
iff its mass on `[0, ∞)` is infinite, and iff its mass on `(-∞, 0]` is infinite. -/
theorem ae_ne_zero_iff_apply_half_line_eq_top_real {ξ : Ω → Measure ℝ} (hξ : IsTranslationStationary ξ P) :
    ∀ᵐ ω ∂P, (ξ ω ≠ 0 ↔ ξ ω (Set.Ici 0) = ∞) ∧ (ξ ω ≠ 0 ↔ ξ ω (Set.Iic 0) = ∞) := by
  exact Kallenberg.Internal.PalmMeasures.ae_ne_zero_iff_apply_half_line_eq_top_real hξ

/-- [kallenberg2021], Lemma 30.9 (i), on `ℤ`: almost surely, a stationary random measure is not `0`
iff its mass on `ℤ₊` is infinite, and iff its mass on `ℤ₋` is infinite. -/
theorem ae_ne_zero_iff_apply_half_line_eq_top_int {ξ : Ω → Measure ℤ} (hξ : IsTranslationStationary ξ P) :
    ∀ᵐ ω ∂P, (ξ ω ≠ 0 ↔ ξ ω (Set.Ici 0) = ∞) ∧ (ξ ω ≠ 0 ↔ ξ ω (Set.Iic 0) = ∞) := by
  exact Kallenberg.Internal.PalmMeasures.ae_ne_zero_iff_apply_half_line_eq_top_int hξ

/-- [kallenberg2021], Lemma 30.9 (ii), on `ℝ`: almost surely, a stationary random closed set is not
empty iff it is unbounded above, and iff it is unbounded below. -/
theorem ae_nonempty_iff_not_bddAbove_and_not_bddBelow_real {φ : Ω → Set ℝ} (hφ : IsStationaryRandomClosedSet φ P) :
    ∀ᵐ ω ∂P, ((φ ω).Nonempty ↔ ¬ BddAbove (φ ω)) ∧ ((φ ω).Nonempty ↔ ¬ BddBelow (φ ω)) := by
  exact Kallenberg.Internal.PalmMeasures.ae_nonempty_iff_not_bddAbove_and_not_bddBelow_real hφ

/-- [kallenberg2021], Lemma 30.9 (ii), on `ℤ`: almost surely, a stationary random set is not empty
iff it is unbounded above, and iff it is unbounded below. -/
theorem ae_nonempty_iff_not_bddAbove_and_not_bddBelow_int {φ : Ω → Set ℤ} (hφ : IsStationaryRandomClosedSet φ P) :
    ∀ᵐ ω ∂P, ((φ ω).Nonempty ↔ ¬ BddAbove (φ ω)) ∧ ((φ ω).Nonempty ↔ ¬ BddBelow (φ ω)) := by
  exact Kallenberg.Internal.PalmMeasures.ae_nonempty_iff_not_bddAbove_and_not_bddBelow_int hφ

end ZeroInfinity

/-! ### Palm disintegration, 31.1 and 31.2 -/

section Disintegration

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T]
  [StandardBorelSpace T] {ξ : Ω → Measure S} {η : Ω → T}

/-- [kallenberg2021], Theorem 31.1 (i): if the Campbell measure `C_{ξ,η}` is σ-finite, there are a
supporting measure `ν` of `ξ` and a Palm kernel of `η` with respect to `ξ`, for `ν`. Only `T` must
be a Borel space. -/
theorem exists_isSupportingMeasure_and_isPalmKernel (hξ : IsRandomMeasure ξ P) (hη : Measurable η) [SigmaFinite (campbellMeasure ξ η P)] :
    ∃ (ν : Measure S) (κ : Kernel S T), IsSupportingMeasure ν ξ P ∧ IsPalmKernel κ ν ξ η P := by
  exact Kallenberg.Internal.PalmMeasures.exists_isSupportingMeasure_and_isPalmKernel hξ hη

/-- [kallenberg2021], Theorem 31.1 (ii): if the intensity `E ξ` is σ-finite, there is a Palm kernel
of `η` for the measure `E ξ` that is a probability kernel. The Campbell measure is then σ-finite. -/
theorem exists_isMarkovKernel_and_isPalmKernel_intensity [Nonempty T] (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    [SigmaFinite (P.bind ξ)] : ∃ κ : Kernel S T, IsMarkovKernel κ ∧ IsPalmKernel κ (P.bind ξ) ξ η P := by
  exact Kallenberg.Internal.PalmMeasures.exists_isMarkovKernel_and_isPalmKernel_intensity hξ hη

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] [MulAction G T] [MeasurableSMul₂ G T]
  (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam]

/-- [kallenberg2021], Theorem 31.2 (i): for a stationary pair, under a proper action of `G` on `S`,
the supporting measure and the Palm kernel can be chosen `G`-invariant. -/
theorem exists_smulInvariantMeasure_and_isEquivariant_isPalmKernel [StandardBorelSpace S] [MulAction G S] [MeasurableSMul₂ G S]
    (hproper : lam.HasNormalizing S) (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hst : IsSMulStationaryPair G ξ η P)
    [SigmaFinite (campbellMeasure ξ η P)] :
    ∃ (ν : Measure S) (κ : Kernel S T), IsSupportingMeasure ν ξ P ∧ SMulInvariantMeasure G S ν ∧ κ.IsEquivariant G ∧
      IsPalmKernel κ ν ξ η P := by
  exact Kallenberg.Internal.PalmMeasures.exists_smulInvariantMeasure_and_isEquivariant_isPalmKernel lam hproper hξ hη hst

/-- [kallenberg2021], Theorem 31.2 (ii): for a stationary pair on `S = G`, there is an invariant
Palm kernel for the Haar measure `λ`. Every such kernel is given by formula (1) of the book, for
each measurable `B` with `0 < λ B < ∞`; so it is unique. If `ξ` is not almost surely `0`, then `λ`
is a supporting measure. A set with `λ B = 1` need not exist. -/
theorem exists_isEquivariant_isPalmKernel_haar_and_lintegral_eq [Bornology G] [LocalizedSpace G] {ζ : Ω → Measure G}
    (hζ : IsRandomMeasure ζ P) (hη : Measurable η) (hst : IsSMulStationaryPair G ζ η P) [SigmaFinite (campbellMeasure ζ η P)] :
    (∃ κ : Kernel G T, κ.IsEquivariant G ∧ IsPalmKernel κ lam ζ η P) ∧
      (∀ κ : Kernel G T, κ.IsEquivariant G → IsPalmKernel κ lam ζ η P → ∀ B, MeasurableSet B → lam B ≠ 0 → lam B ≠ ∞ →
        ∀ f : T → ℝ≥0∞, Measurable f → ∀ r,
          ∫⁻ t, f t ∂(κ r) = (lam B)⁻¹ * ∫⁻ ω, ∫⁻ p in B, f ((r * p⁻¹) • η ω) ∂(ζ ω) ∂P) ∧
      (¬ (∀ᵐ ω ∂P, ζ ω = 0) → IsSupportingMeasure lam ζ P) := by
  exact Kallenberg.Internal.PalmMeasures.exists_isEquivariant_isPalmKernel_haar_and_lintegral_eq lam hζ hη hst

end Disintegration

end Kallenberg

