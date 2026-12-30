/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.PotentialExponentialBounds
public import Kallenberg.Internal.ErgodicTheory.ResolventEquation
public import Kallenberg.Internal.ErgodicTheory.ContinuousRatePotentials
public import Kallenberg.Internal.ErgodicTheory.PotentialMinorants
public import Kallenberg.Internal.ErgodicTheory.RatePotentialGeometricDecay
public import Kallenberg.Internal.ErgodicTheory.PotentialKernelInvariantLaw

/-! # Potentials with a rate function

[kallenberg2021], 26.13 to 26.16. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Potentials, 26.13 to 26.16 -/

section Resolvent

variable {S Ω : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m} {θ : ℝ≥0 → Ω → Ω}
  {P : Kernel S Ω} {f h k : S → ℝ≥0∞}

/-- [kallenberg2021], Lemma 26.13, the bound: `U_h h ≤ 1` for every measurable `h ≥ 0`. The book
assumes that `h` is bounded, which is not needed here. The Markov property is not needed either. -/
theorem ratePotential_self_le_one [IsMarkovKernel P] (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) (hh : Measurable h) (x : S) :
    ratePotential X P h h x ≤ 1 := by
  exact Kallenberg.Internal.ErgodicTheory.ratePotential_self_le_one hX hh x

/-- [kallenberg2021], Lemma 26.13 (resolvent equation): for measurable functions `f ≥ 0` and
`h ≥ k ≥ 0` on `S`, where `h` is bounded,
`U_k f = U_h f + U_h (h - k) U_k f = U_h f + U_k (h - k) U_h f`. Here `U_h (h - k) U_k f` is `U_h`
applied to the product of `h - k` and `U_k f`. The values are in `[0, ∞]`, and `f` can be infinite.
The process is any Markov process which is measurable in the pair of the time and the path; for a
conservative Feller process, see `isMarkovFamily_of_isConservativeFellerFamily` and
`measurable_eval_and_shift_cadlagPath`. -/
theorem ratePotential_eq_add_ratePotential (hP : IsMarkovFamily X 𝓕 θ P) (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) (hf : Measurable f)
    (hh : Measurable h) (hk : Measurable k) (hkh : ∀ x, k x ≤ h x) (hb : ∃ C : ℝ≥0, ∀ x, h x ≤ C) (x : S) :
    ratePotential X P k f x = ratePotential X P h f x + ratePotential X P h (fun y ↦ (h y - k y) * ratePotential X P k f y) x ∧
      ratePotential X P k f x = ratePotential X P h f x + ratePotential X P k (fun y ↦ (h y - k y) * ratePotential X P h f y) x := by
  exact Kallenberg.Internal.ErgodicTheory.ratePotential_eq_add_ratePotential hP hX hf hh hk hkh hb x

end Resolvent

section Potentials

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}

/-- [kallenberg2021], Lemma 26.14: for a regular Feller process and bounded, measurable functions
`f, h ≥ 0`, if the potential `U_h f` is bounded, it is continuous. -/
theorem continuous_ratePotential (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ) {f h : S → ℝ≥0∞} (hf : Measurable f)
    (hfb : ∃ C : ℝ≥0, ∀ x, f x ≤ C) (hh : Measurable h) (hhb : ∃ C : ℝ≥0, ∀ x, h x ≤ C)
    (hU : ∃ C : ℝ≥0, ∀ x, ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P h f x ≤ C) :
    Continuous (ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P h f) := by
  exact Kallenberg.Internal.ErgodicTheory.continuous_ratePotential hP hρ hf hfb hh hhb hU

/-- [kallenberg2021], Lemma 26.15: for a regular Feller process there are continuous functions
`h, k : S → (0, 1]` with the lower bounds (i) `U_2 f(x) ≥ ρ(k f) h(x)` and (ii)
`U_h f(x) ≥ ρ(k f) U_h h(x)`, for all measurable `f ≥ 0`. -/
theorem exists_isPotentialMinorant (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ) :
    ∃ h k : S → ℝ≥0, IsPotentialMinorant P ρ h k := by
  exact Kallenberg.Internal.ErgodicTheory.exists_isPotentialMinorant hP hρ

variable {h k : S → ℝ≥0} {Q : Kernel S S}

/-- [kallenberg2021], Lemma 26.16 (i): let `h` be as in Lemma 26.15, with its function `k`, and let
`Q` be the kernel `Q_x B = U_h (h 1_B)(x)`. If `U_h h` is not identically `1`, there is a number `r`
in `(0, 1)` such that `‖Q^n S‖ = sup_x Q^n_x S ≤ r^{n-1}` for all `n ≥ 1`. Here the index `n` is the
book's `n - 1`. -/
theorem exists_iSup_pow_le_of_isRatePotentialKernel (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ)
    (hhk : IsPotentialMinorant P ρ h k) (hQ : IsRatePotentialKernel (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun y ↦ h y) Q)
    (h1 : ¬ ∀ x, ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun y ↦ h y) (fun y ↦ h y) x = 1) :
    ∃ r : ℝ≥0, 0 < r ∧ r < 1 ∧ ∀ n : ℕ, ⨆ x, (Q ^ (n + 1)) x Set.univ ≤ (r : ℝ≥0∞) ^ n := by
  exact Kallenberg.Internal.ErgodicTheory.exists_iSup_pow_le_of_isRatePotentialKernel hP hρ hhk hQ h1

/-- [kallenberg2021], Lemma 26.16 (ii): let `h` and `Q` be as in (i). If `U_h h` is identically `1`,
there is a `Q`-invariant distribution `ν`, equivalent to `ρ`, such that `Q^n_x` tends to `ν` in
total variation for every `x`, and every σ-finite, `Q`-invariant measure is a multiple `c ν` of `ν`,
with `0 ≤ c < ∞`. The space `S` must not be empty, since it carries a distribution. -/
theorem exists_isInvariantDistribution_of_isRatePotentialKernel [Nonempty S] (hP : IsConservativeFellerFamily κ P)
    (hρ : HasContinuousPositiveDensity κ ρ) (hhk : IsPotentialMinorant P ρ h k)
    (hQ : IsRatePotentialKernel (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun y ↦ h y) Q)
    (h1 : ∀ x, ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun y ↦ h y) (fun y ↦ h y) x = 1) :
    ∃ ν : Measure S, Q.IsInvariantDistribution ν ∧ ν ≪ ρ ∧ ρ ≪ ν ∧ (∀ x, Tendsto (fun n : ℕ ↦ etvDist ((Q ^ n) x) ν) atTop (𝓝 0)) ∧
      ∀ μ : Measure S, SigmaFinite μ → Q.Invariant μ → ∃ c : ℝ≥0, μ = (c : ℝ≥0∞) • ν := by
  exact Kallenberg.Internal.ErgodicTheory.exists_isInvariantDistribution_of_isRatePotentialKernel hP hρ hhk hQ h1

end Potentials

end Kallenberg

