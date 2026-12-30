/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.BridgeDefinitions
public import Kallenberg.Internal.Supplements.BridgePathProperties
public import Kallenberg.Internal.Supplements.UniformBridgeFunctionals

/-! # Level sets and extrema of a Brownian bridge

[kallenberg2021], 14.8, 14.15, 14.17.

Local extrema use the wide sense on `[0, 1]`, including its endpoints. The first time of the maximum
is defined using the infimum in `ℝ`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

/-! ### Definitions -/

namespace Kallenberg

/-! ### 14.8, 14.15 and 14.17 for the bridge -/

section BridgePaths

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : I → Ω → ℝ}

/-- [kallenberg2021], Lemma 14.8, for a Brownian bridge: for each level `u`, almost surely, the set
of times `t ∈ [0, 1]` with `X t = u` has Lebesgue measure `0`. The null set may depend on `u`. -/
theorem ae_volume_levelSet_bridge_eq_zero (hX : IsBrownianBridgeReal X P) (u : ℝ) :
    ∀ᵐ ω ∂P, volume {t : I | X t ω = u} = 0 := by
  exact Kallenberg.Internal.Supplements.ae_volume_levelSet_bridge_eq_zero hX u

/-- [kallenberg2021], Lemma 14.15, for a Brownian bridge: almost surely, the values of the path at
any two distinct times of local maximum or minimum are distinct. Two maxima, two minima, and one of
each are all covered, with one null set for all pairs of times. The extremes are in the wide sense,
for the topology of `[0, 1]`, so that the times `0` and `1` are covered too. -/
theorem ae_forall_isLocalExtr_bridge_ne (hX : IsBrownianBridgeReal X P) :
    ∀ᵐ ω ∂P, ∀ s t : I, s ≠ t → IsLocalExtr (fun u ↦ X u ω) s → IsLocalExtr (fun u ↦ X u ω) t →
      X s ω ≠ X t ω := by
  exact Kallenberg.Internal.Supplements.ae_forall_isLocalExtr_bridge_ne hX

/-- [kallenberg2021], Proposition 14.17, the variable `τ₁`: for a Brownian bridge, the Lebesgue
measure of the set of times `t ∈ [0, 1]` with `X t > 0` is uniformly distributed on `[0, 1]`. -/
theorem hasLaw_volume_pos_bridge (hX : IsBrownianBridgeReal X P) :
    HasLaw (fun ω ↦ volume.real {t : I | 0 < X t ω}) (volume.restrict (Set.Icc (0 : ℝ) 1)) P := by
  exact Kallenberg.Internal.Supplements.hasLaw_volume_pos_bridge hX

/-- [kallenberg2021], Proposition 14.17, the variable `τ₂`: for a Brownian bridge, the first time in
`[0, 1]` at which the path takes its maximum over `[0, 1]` is uniformly distributed on `[0, 1]`. The
infimum is taken in `ℝ`. Almost surely the set of such times is not empty: see
`ae_exists_forall_ne_lt_bridge`. -/
theorem hasLaw_sInf_eq_iSup_bridge (hX : IsBrownianBridgeReal X P) :
    HasLaw (fun ω ↦ sInf ((fun t : I ↦ (t : ℝ)) '' {t : I | X t ω = ⨆ s, X s ω}))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) P := by
  exact Kallenberg.Internal.Supplements.hasLaw_sInf_eq_iSup_bridge hX

/-- [kallenberg2021], Proposition 14.17, supplement: almost surely, the maximum of a Brownian bridge
over `[0, 1]` is attained, and at one time only. At this time `t` the value is the supremum of the
path, and it is strictly larger than the values at all other times. -/
theorem ae_exists_forall_ne_lt_bridge (hX : IsBrownianBridgeReal X P) :
    ∀ᵐ ω ∂P, ∃ t : I, X t ω = ⨆ s, X s ω ∧ ∀ s, s ≠ t → X s ω < X t ω := by
  exact Kallenberg.Internal.Supplements.ae_exists_forall_ne_lt_bridge hX

end BridgePaths

end Kallenberg

