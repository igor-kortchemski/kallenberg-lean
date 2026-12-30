/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DirectingPairs
public import Kallenberg.Internal.Exchangeability.DirectedLaws
public import Kallenberg.Internal.Exchangeability.JointLimit
public import Kallenberg.Internal.Exchangeability.JumpClosure
public import Kallenberg.Internal.Exchangeability.PairRecovery
public import Kallenberg.Internal.Exchangeability.ProcessLimit
public import Kallenberg.FunctionalConvergence.SkorohodSpace
import Kallenberg.Internal.Exchangeability.BridgePaths
import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
import Mathlib.Probability.IdentDistrib

/-! # Auxiliary results: Equivalence for a specified directed limit

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ExchangeableLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

section ExchangeableProcesses

variable {Ω : ℕ → Type u} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {X : ∀ n, Ω n → CadlagMap I ℝ} {α : ∀ n, Ω n → ℝ} {ν : ∀ n, Ω n → Measure ℝ} {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}

/-- [kallenberg2021], Theorem 27.12, for a given limit: let `X n` be exchangeable processes on
`[0, 1]` directed by the pairs `(α n, ν n)`, and `Z` an exchangeable process directed by `(α', ν')`.
Then `X n → Z` in distribution for the Skorohod topology iff `(α n, ν n) → (α', ν')` in
distribution, for the weak topology on the finite measures. -/
theorem tendstoInDistribution_iff_tendstoInLawProdWeak_of_isExchangeableProcessDirectedBy [IsProbabilityMeasure P']
    (hX : ∀ n, IsExchangeableProcessDirectedBy (fun t ω ↦ X n ω t) (α n) (ν n) (P n)) {Z : Ω' → CadlagMap I ℝ} {α' : Ω' → ℝ}
    {ν' : Ω' → Measure ℝ} (hZ : IsExchangeableProcessDirectedBy (fun t ω ↦ Z ω t) α' ν' P') :
    TendstoInDistribution X atTop Z P P' ↔ TendstoInLawProdWeak α ν atTop α' ν' P P' := by
  constructor
  · intro h
    obtain ⟨α₁, ν₁, hZ₁, hconv₁⟩ := exists_isExchangeableProcessDirectedBy_and_tendstoInLawProdWeak hX h
    obtain ⟨hαeq, hνeq⟩ := Kallenberg.ae_eq_and_ae_eq_of_isExchangeableProcessDirectedBy hZ₁ hZ
    have hZae : (fun ω : Ω' ↦ (α₁ ω, (ν₁ ω).finiteVersion)) =ᵐ[P'] (fun ω ↦ (α' ω, (ν' ω).finiteVersion)) := by
      filter_upwards [hαeq, hνeq] with ω hω₁ hω₂
      simp only [hω₁, hω₂]
    exact (Kallenberg.Internal.VagueConvergence.tendstoInLaw_congr_ae (l := atTop) (P := P) (P' := P')
      (X := fun n ω ↦ (α n ω, (ν n ω).finiteVersion))
      (Y := fun n ω ↦ (α n ω, (ν n ω).finiteVersion))
      (Z := fun ω ↦ (α₁ ω, (ν₁ ω).finiteVersion))
      (W := fun ω ↦ (α' ω, (ν' ω).finiteVersion))
      (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) hZae).1 hconv₁
  · intro h
    have hα' : AEMeasurable α' P' := hZ.aemeasurable_drift
    have hν' : AEMeasurable ν' P' := hZ.aemeasurable_measure
    have hfin : ∀ᵐ ω ∂P', IsFiniteMeasure (ν' ω) := by
      filter_upwards [Kallenberg.Internal.Exchangeability.ae_exists_eq_bridgeJumpMeasure_of_isExchangeableProcessDirectedBy hZ] with ω hω
      exact hω.1
    obtain ⟨Ω'', m'', P'', hP''prob, π, W, hπ, hπsurj, hWdir, hconvW⟩ :=
      exists_isExchangeableProcessDirectedBy_and_tendstoInDistribution hX hα' hν' hfin h
    have hpair_aem : AEMeasurable (fun ω : Ω' ↦ (α' ω, ν' ω)) P' := hα'.prodMk hν'
    have hpull0 : IdentDistrib (fun ω : Ω' ↦ (α' ω, ν' ω))
        (fun w : Ω'' ↦ (α' (π w), ν' (π w))) P' P'' := by
      refine IdentDistrib.comp_of_aemeasurable (u := fun ω : Ω' ↦ (α' ω, ν' ω))
        (Kallenberg.Internal.Exchangeability.identDistrib_id_of_measurePreserving hπ) ?_
      have hmap : Measure.map (fun ω : Ω' ↦ ω) P' = P' := by
        change Measure.map id P' = P'
        exact Measure.map_id
      rw [hmap]
      exact hpair_aem
    have hZW : IdentDistrib Z W P' P'' :=
      (Kallenberg.Internal.Exchangeability.identDistrib_iff_of_isExchangeableProcessDirectedBy hZ hWdir).2 hpull0
    have hconvW_law : TendstoInLaw X atTop W P P'' :=
      (Kallenberg.Internal.VagueConvergence.tendstoInLaw_iff_tendstoInDistribution (l := atTop)
        (X := X) (Z := W) (P := P) (P' := P'')
        hconvW.forall_aemeasurable hconvW.aemeasurable_limit).2 hconvW
    have hconvZ_law : TendstoInLaw X atTop Z P P' :=
      (Kallenberg.Internal.VagueConvergence.tendstoInLaw_of_identDistrib (l := atTop)
        (X := X) (Z := Z) (P := P) (P' := P') (P'' := P'') (W := W) hZW).2 hconvW_law
    exact (Kallenberg.Internal.VagueConvergence.tendstoInLaw_iff_tendstoInDistribution (l := atTop)
      (X := X) (Z := Z) (P := P) (P' := P')
      hconvW.forall_aemeasurable hZW.aemeasurable_fst).1 hconvZ_law

end ExchangeableProcesses

end Kallenberg.Internal.Exchangeability
