/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.Alternation
public import Kallenberg.Internal.PotentialTheory.GrowingCompact
public import Kallenberg.Internal.PotentialTheory.NestedCharges
public import Kallenberg.Internal.PotentialTheory.ShrinkingCompact

/-! # Green capacities and the dependence on the compact set

[kallenberg2021], 34.15, 34.16. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### The setting: Brownian motion and an open set `D` -/

namespace Kallenberg

section Green

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-! ### 34.15, 34.16: dependence on the compact set -/

/-- [kallenberg2021], Proposition 34.15 (i): for compact sets `K ⊆ B` in a Greenian open set `D`,
both with regular boundary, `μ_K^D = μ_B^D H_K^D = μ_B^D L_K^D`. -/
theorem equilibriumMeasure_eq_bind_hittingKernel_and_eq_bind_quittingKernel (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K B : Set (EuclideanSpace ℝ (Fin d))} (hK : K ∈ regularCompacts Q D) (hB : B ∈ regularCompacts Q D) (hKB : K ⊆ B) :
    equilibriumMeasure Q D K = (equilibriumMeasure Q D B).bind (hittingKernel Q (fun t ω ↦ ω.1 t) (domainExitTime D) K) ∧
      equilibriumMeasure Q D K = (equilibriumMeasure Q D B).bind (quittingKernel Q D K) := by
  exact Kallenberg.Internal.PotentialTheory.equilibriumMeasure_eq_bind_hittingKernel_and_eq_bind_quittingKernel hQ hD hG hK hB hKB

/-- [kallenberg2021], Proposition 34.15 (ii): under the same hypotheses,
`C_K^D = ∫_B P_x {τ_K < ζ_D} μ_B^D(dx)`. -/
theorem greenCapacity_eq_lintegral (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) {K B : Set (EuclideanSpace ℝ (Fin d))}
    (hK : K ∈ regularCompacts Q D) (hB : B ∈ regularCompacts Q D) (hKB : K ⊆ B) :
    greenCapacity Q D K =
      ∫⁻ x in B, Q x {ω | hittingPos (fun t ω ↦ ω.1 t) K ω < domainExitTime D ω} ∂equilibriumMeasure Q D B := by
  exact Kallenberg.Internal.PotentialTheory.greenCapacity_eq_lintegral hQ hD hG hK hB hKB

/-- [kallenberg2021], Corollary 34.16 (i) (Choquet): for a Greenian open set `D`, the capacity
`K ↦ C_K^D` is an alternating function on the class of the compact subsets of `D` with regular
boundary. The capacity is finite, so nothing is lost by taking its real value. The class is closed
under finite unions, see `empty_mem_regularCompacts_and_union_mem`. -/
theorem isAlternatingOn_greenCapacity (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) :
    IsAlternatingOn (fun K ↦ (greenCapacity Q D K).toReal) (regularCompacts Q D) := by
  exact Kallenberg.Internal.PotentialTheory.isAlternatingOn_greenCapacity hQ hD hG

/-- [kallenberg2021], Corollary 34.16 (ii), decreasing case: let `K_n` decrease to `K = ⋂ K_n`, all
in the class of the compact subsets of `D` with regular boundary. Then `μ_{K_n}^D → μ_K^D` weakly,
as finite measures on `ℝ^d`. In particular `C_{K_n}^D → C_K^D`. All these measures are carried by
the compact set `K_0 ⊆ D`, so that weak convergence on `D` means the same. -/
theorem tendsto_equilibriumMeasure_of_antitone (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ n, K n ∈ regularCompacts Q D) (hanti : Antitone K)
    (hlim : (⋂ n, K n) ∈ regularCompacts Q D) :
    Tendsto (β := FiniteMeasure (EuclideanSpace ℝ (Fin d))) (fun n ↦ ⟨equilibriumMeasure Q D (K n), inferInstance⟩) atTop
      (𝓝 ⟨equilibriumMeasure Q D (⋂ n, K n), inferInstance⟩) := by
  exact Kallenberg.Internal.PotentialTheory.tendsto_equilibriumMeasure_of_antitone hQ hD hG hK hanti hlim

/-- [kallenberg2021], Corollary 34.16 (ii), increasing case: let `K_n` increase, with union exactly
`K = ⋃ K_n`, all in the class of the compact subsets of `D` with regular boundary. Then
`μ_{K_n}^D → μ_K^D` weakly, as finite measures on `ℝ^d`. In particular `C_{K_n}^D → C_K^D`. The
statement does not cover the case where `K` is only the closure of the union. -/
theorem tendsto_equilibriumMeasure_of_monotone (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {K : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hK : ∀ n, K n ∈ regularCompacts Q D) (hmono : Monotone K)
    (hlim : (⋃ n, K n) ∈ regularCompacts Q D) :
    Tendsto (β := FiniteMeasure (EuclideanSpace ℝ (Fin d))) (fun n ↦ ⟨equilibriumMeasure Q D (K n), inferInstance⟩) atTop
      (𝓝 ⟨equilibriumMeasure Q D (⋃ n, K n), inferInstance⟩) := by
  exact Kallenberg.Internal.PotentialTheory.tendsto_equilibriumMeasure_of_monotone hQ hD hG hK hmono hlim

/-! ### Checks of the definitions: excursions in a smaller domain -/

variable {D' : Set (EuclideanSpace ℝ (Fin d))}

end Green

end Kallenberg
