/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.ExchangeableLimits
public import Kallenberg.Internal.Exchangeability.GridComparison
public import Kallenberg.Internal.Exchangeability.SamplingRealization
-- `import all` for the private `identDistrib_self_comp_measurePreserving`
import all Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria

/-! # Auxiliary results: Sampling equivalence at a given law

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.SamplingLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

section SamplingEquivalence

variable {Ω : ℕ → Type u} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
  {ξ : ∀ n, Fin (m n) → Ω n → ℝ} {X : ∀ n, Ω n → CadlagMap I ℝ} {Ω' : Type v}
  {m' : MeasurableSpace Ω'} {P' : Measure Ω'}

/-- [kallenberg2021], Theorem 27.14 (Hagberg), for a given limit: for every `n` let `ξ n j`,
`j < m n`, be exchangeable random variables, with `m n → ∞`, let almost surely
`X n t = ∑_{j + 1 ≤ m_n t} ξ_{nj}` for all `t`, see `gridPartialSum`, and let `Z` be an exchangeable
process on `[0, 1]` directed by `(α', ν')`. Then `X n → Z` in distribution for the Skorohod topology
iff `(∑_j ξ_{nj}, ∑_j ξ_{nj}² δ_{ξ_{nj}}) → (α', ν')` in distribution, for the weak topology on the
finite measures. -/
theorem tendstoInDistribution_iff_tendstoInLawProdWeak_sum [IsProbabilityMeasure P']
    (hξ : ∀ n, IsExchangeable (ξ n) (P n)) (hm : Tendsto m atTop atTop)
    (hX : ∀ n, ∀ᵐ ω ∂P n, ∀ t, X n ω t = gridPartialSum (fun j ↦ ξ n j ω) t)
    {Z : Ω' → CadlagMap I ℝ} {α' : Ω' → ℝ} {ν' : Ω' → Measure ℝ}
    (hZ : IsExchangeableProcessDirectedBy (fun t ω ↦ Z ω t) α' ν' P') :
    TendstoInDistribution X atTop Z P P' ↔
      TendstoInLawProdWeak (fun n ω ↦ ∑ j, ξ n j ω) (fun n ω ↦ squareWeightedAtoms fun j ↦ ξ n j ω)
        atTop α' ν' P P' := by
  constructor
  · intro h
    obtain ⟨α'', ν'', hZ'', hpair''⟩ := exists_isExchangeableProcessDirectedBy_and_tendstoInLawProdWeak_sum hξ hm hX h
    have hpair_aeeq : α' =ᵐ[P'] α'' ∧ ν' =ᵐ[P'] ν'' :=
      ae_eq_and_ae_eq_of_isExchangeableProcessDirectedBy hZ hZ''
    have hlim_ae : (fun ω ↦ (α' ω, (ν' ω).finiteVersion)) =ᵐ[P']
        (fun ω ↦ (α'' ω, (ν'' ω).finiteVersion)) := by
      filter_upwards [hpair_aeeq.1, hpair_aeeq.2] with ω hα hν
      simp only [hα, hν]
    have hpair''_law : TendstoInLaw
        (fun n ω ↦ ((∑ j, ξ n j ω), (squareWeightedAtoms fun j ↦ ξ n j ω).finiteVersion))
        atTop (fun ω ↦ (α'' ω, (ν'' ω).finiteVersion)) P P' := hpair''
    have hpair'_law : TendstoInLaw
        (fun n ω ↦ ((∑ j, ξ n j ω), (squareWeightedAtoms fun j ↦ ξ n j ω).finiteVersion))
        atTop (fun ω ↦ (α' ω, (ν' ω).finiteVersion)) P P' :=
      (Kallenberg.Internal.VagueConvergence.tendstoInLaw_congr_ae (l := atTop)
        (P := P) (P' := P')
        (X := fun n ω ↦ ((∑ j, ξ n j ω), (squareWeightedAtoms fun j ↦ ξ n j ω).finiteVersion))
        (Y := fun n ω ↦ ((∑ j, ξ n j ω), (squareWeightedAtoms fun j ↦ ξ n j ω).finiteVersion))
        (Z := fun ω ↦ (α' ω, (ν' ω).finiteVersion))
        (W := fun ω ↦ (α'' ω, (ν'' ω).finiteVersion))
        (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) hlim_ae).mpr hpair''_law
    exact hpair'_law
  · intro h
    have hfin : ∀ᵐ ω ∂P', IsFiniteMeasure (ν' ω) :=
      (ae_exists_eq_bridgeJumpMeasure_of_isExchangeableProcessDirectedBy hZ).mono fun ω hω => hω.1
    obtain ⟨Ω'', m'', P'', hP''prob, π, Z', hπmp, _hπsurj, hZ', hXZ'⟩ :=
      exists_isExchangeableProcessDirectedBy_and_tendstoInDistribution_sum
        hξ hm hX hZ.aemeasurable_drift hZ.aemeasurable_measure hfin h
    have hid : IdentDistrib (fun ω ↦ (α' ω, ν' ω))
        (fun ω ↦ (α' (π ω), ν' (π ω))) P' P'' := by
      simpa [Function.comp_def] using
        identDistrib_self_comp_measurePreserving hπmp
          (hZ.aemeasurable_drift.prodMk hZ.aemeasurable_measure)
    have hZZ' : IdentDistrib Z Z' P' P'' :=
      (identDistrib_iff_of_isExchangeableProcessDirectedBy hZ hZ').mpr hid
    have hX_aem : ∀ n, AEMeasurable (X n) (P n) := hXZ'.forall_aemeasurable
    have hZ'_aem : AEMeasurable Z' P'' := hXZ'.aemeasurable_limit
    have hZ_aem : AEMeasurable Z P' := hZZ'.aemeasurable_fst
    have samplingEquivalenceProbabilityP'' : IsProbabilityMeasure P'' := hP''prob
    have hlaw' : TendstoInLaw X atTop Z' P P'' :=
      (Kallenberg.Internal.VagueConvergence.tendstoInLaw_iff_tendstoInDistribution hX_aem hZ'_aem).mpr hXZ'
    have hlaw : TendstoInLaw X atTop Z P P' :=
      (Kallenberg.Internal.VagueConvergence.tendstoInLaw_of_identDistrib hZZ').mpr hlaw'
    exact (Kallenberg.Internal.VagueConvergence.tendstoInLaw_iff_tendstoInDistribution hX_aem hZ_aem).mp hlaw

end SamplingEquivalence

end Kallenberg.Internal.Exchangeability
