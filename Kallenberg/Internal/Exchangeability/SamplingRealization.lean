/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.ExchangeableLimits
public import Kallenberg.Internal.Exchangeability.SparreAndersenIdentity
-- `import all` for the private `identDistrib_self_comp_measurePreserving`
import all Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
-- `import all` for the private `isProbabilityMeasure_of_tendstoInLawProdWeak`
import all Kallenberg.Internal.Exchangeability.ProcessLimit
-- `import all` for the private `aemeasurable_pair_sum_squareWeightedAtoms`
import all Kallenberg.Internal.Exchangeability.GridComparison
import Kallenberg.Internal.Exchangeability.SamplingTightness
import Kallenberg.Internal.Exchangeability.UniformRows
import Kallenberg.Internal.VagueConvergence.MeasureVersion
import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
import Kallenberg.Internal.VagueConvergence.WeakVagueTopology
import Kallenberg.LimitTheorems.Convergence
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Auxiliary results: Sampling limits from joint convergence

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.SamplingLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

attribute [local instance] Kallenberg.Internal.VagueConvergence.metrizableSpace_finiteMeasure
  Kallenberg.Internal.VagueConvergence.secondCountableTopology_finiteMeasure Kallenberg.Internal.VagueConvergence.borelSpace_finiteMeasure

namespace SamplingRealization

private lemma isFiniteMeasure_squareWeightedAtoms {m : ℕ} (x : Fin m → ℝ) :
    IsFiniteMeasure (squareWeightedAtoms x) := by
  unfold squareWeightedAtoms
  have (j : Fin m) : IsFiniteMeasure (ENNReal.ofReal (x j ^ 2) • Measure.dirac (x j)) :=
    (Measure.dirac (x j)).smul_finite ENNReal.ofReal_ne_top
  infer_instance

private lemma mass_finiteVersion_squareWeightedAtoms {m : ℕ} (x : Fin m → ℝ) :
    ((squareWeightedAtoms x).finiteVersion.mass : ℝ) = ∑ j, x j ^ 2 := by
  have hfin : IsFiniteMeasure (squareWeightedAtoms x) := isFiniteMeasure_squareWeightedAtoms x
  have hcoe : ((squareWeightedAtoms x).finiteVersion : Measure ℝ) = squareWeightedAtoms x :=
    Kallenberg.Internal.VagueConvergence.coe_finiteVersion_of_isFiniteMeasure hfin
  have hmass : ((squareWeightedAtoms x).finiteVersion.mass : ℝ≥0∞) =
      ENNReal.ofReal (∑ j, x j ^ 2) := by
    rw [FiniteMeasure.ennreal_mass, hcoe,
      (Kallenberg.Internal.Exchangeability.squareWeightedAtoms_eq_bridgeJumpMeasure_and_measure_univ x).2]
  have h := congrArg ENNReal.toReal hmass
  rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal (Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j))] at h

end SamplingRealization

section Realization

open SamplingRealization

variable {Ω : ℕ → Type u} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {m : ℕ → ℕ}
  {ξ : ∀ n, Fin (m n) → Ω n → ℝ} {X : ∀ n, Ω n → CadlagMap I ℝ} {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}

/-- [kallenberg2021], Theorem 27.14 (Hagberg), second implication, when only the limit of the pairs
is given: for every `n` let `ξ n j`, `j < m n`, be exchangeable random variables, with `m n → ∞`,
and let almost surely `X n t = ∑_{j + 1 ≤ m_n t} ξ_{nj}` for all `t`, see `gridPartialSum`. If the
pairs `(∑_j ξ_{nj}, ∑_j ξ_{nj}² δ_{ξ_{nj}})` tend in distribution to `(α', ν')`, for the weak
topology on the finite measures, for any random variable `α'` and any almost surely finite random
measure `ν'`, then on some extension of the probability space of `(α', ν')` there is an exchangeable
process `Z` directed by `(α', ν')`, and `X n → Z` in distribution for the Skorohod topology. That
`P'` is a probability measure follows from `h`. -/
theorem exists_isExchangeableProcessDirectedBy_and_tendstoInDistribution_sum
    (hξ : ∀ n, IsExchangeable (ξ n) (P n)) (hm : Tendsto m atTop atTop)
    (hX : ∀ n, ∀ᵐ ω ∂P n, ∀ t, X n ω t = gridPartialSum (fun j ↦ ξ n j ω) t) {α' : Ω' → ℝ} {ν' : Ω' → Measure ℝ}
    (hα' : AEMeasurable α' P') (hν' : AEMeasurable ν' P') (hfin : ∀ᵐ ω ∂P', IsFiniteMeasure (ν' ω))
    (h : TendstoInLawProdWeak (fun n ω ↦ ∑ j, ξ n j ω) (fun n ω ↦ squareWeightedAtoms fun j ↦ ξ n j ω) atTop α' ν' P P') :
    ∃ (Ω'' : Type v) (_ : MeasurableSpace Ω'') (P'' : Measure Ω'') (_ : IsProbabilityMeasure P'') (π : Ω'' → Ω') (Z : Ω'' → CadlagMap I ℝ),
      MeasurePreserving π P'' P' ∧ Function.Surjective π ∧
        IsExchangeableProcessDirectedBy (fun t ω ↦ Z ω t) (fun ω ↦ α' (π ω)) (fun ω ↦ ν' (π ω)) P'' ∧
        TendstoInDistribution X atTop Z P P'' := by
  have samplingRealizationProbabilityP' : IsProbabilityMeasure P' :=
    isProbabilityMeasure_of_tendstoInLawProdWeak h
  let pairP : ∀ n, Ω n → ℝ × FiniteMeasure ℝ := fun n ω ↦
    ((∑ j, ξ n j ω), (squareWeightedAtoms fun j ↦ ξ n j ω).finiteVersion)
  let pairLim : Ω' → ℝ × FiniteMeasure ℝ := fun ω ↦ (α' ω, (ν' ω).finiteVersion)
  have hpairT : TendstoInLaw pairP atTop pairLim P P' := by
    simpa only [TendstoInLawProdWeak, pairP, pairLim] using h
  have hpairP_aem : ∀ n, AEMeasurable (pairP n) (P n) := fun n ↦
    aemeasurable_pair_sum_squareWeightedAtoms (hξ n)
  have hpairLim_aem : AEMeasurable pairLim P' :=
    hα'.prodMk (Kallenberg.Internal.VagueConvergence.measurable_finiteVersion.comp_aemeasurable hν')
  have hpairDist : TendstoInDistribution pairP atTop pairLim P P' :=
    (Kallenberg.Internal.VagueConvergence.tendstoInLaw_iff_tendstoInDistribution hpairP_aem hpairLim_aem).mp hpairT
  let massPair : ℝ × FiniteMeasure ℝ → ℝ := fun p ↦ (p.2.mass : ℝ)
  have hmassPair_cont : Continuous massPair :=
    NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_snd)
  have hsum_dist : TendstoInDistribution (fun n ω ↦ massPair (pairP n ω)) atTop
      (fun ω ↦ massPair (pairLim ω)) P P' :=
    MeasureTheory.TendstoInDistribution.continuous_comp (X := fun n ω ↦ pairP n ω)
      (Z := pairLim) (g := massPair) hmassPair_cont hpairDist
  have hsum_dist' : TendstoInDistribution (fun n ω ↦ ∑ j, (ξ n j ω) ^ 2) atTop
      (fun ω ↦ massPair (pairLim ω)) P P' := by
    refine hsum_dist.congr ?_ (Eventually.of_forall fun ω ↦ rfl)
    intro n
    filter_upwards with ω
    exact mass_finiteVersion_squareWeightedAtoms (m := m n) (fun j ↦ ξ n j ω)
  have htight_sums : IsTightMeasureSet (Set.range fun n ↦
      (P n).map (fun ω ↦ ∑ j, (ξ n j ω) ^ 2)) :=
    MeasureTheory.isTightMeasureSet_range_map_of_tendstoInDistribution hsum_dist'
  have hsmall : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ ⨆ j : Fin (m n), P n {w | ε < |ξ n j w|}) atTop (𝓝 0) :=
    GridComparison.small_entries_of_tight hξ hm hX (Or.inr htight_sums)
  obtain ⟨Λ, mΛ, Q, hQprob, πrow, G, Y, hπmp, hGdist, hYdir, hclose⟩ :=
    UniformRows.couple hξ hm hX hsmall
  have samplingRealizationProbabilityQ : ∀ n, IsProbabilityMeasure (Q n) := hQprob
  let pairRow : ∀ n, Λ n → ℝ × FiniteMeasure ℝ := fun n w ↦ pairP n (πrow n w)
  have hcompPair : ∀ n, IdentDistrib (pairP n) (pairRow n) (P n) (Q n) := fun n ↦ by
    simpa [Function.comp_def, pairRow] using
      identDistrib_self_comp_measurePreserving (hπmp n) (hpairP_aem n)
  have hpairY_T : TendstoInLaw pairRow atTop pairLim Q P' := by
    intro F
    have heq : (fun n ↦ ∫ ω, F (pairP n ω) ∂P n) =ᶠ[atTop]
        (fun n ↦ ∫ w, F (pairRow n w) ∂Q n) := by
      filter_upwards with n
      have hF : IdentDistrib (fun ω ↦ F (pairP n ω)) (fun w ↦ F (pairRow n w)) (P n) (Q n) :=
        (hcompPair n).comp F.continuous.measurable
      exact hF.integral_eq
    exact (hpairT F).congr' heq
  have hpairY : TendstoInLawProdWeak (fun n w ↦ ∑ j, ξ n j (πrow n w))
      (fun n w ↦ squareWeightedAtoms fun j ↦ ξ n j (πrow n w)) atTop α' ν' Q P' := by
    simpa only [TendstoInLawProdWeak, pairRow, pairLim, pairP] using hpairY_T
  obtain ⟨Ω'', m'', P'', hP''prob, πext, Z, hπext_mp, hπext_surj, hZdir, hYconv⟩ :=
    Kallenberg.Internal.Exchangeability.exists_isExchangeableProcessDirectedBy_and_tendstoInDistribution
      (X := Y) (α := fun n w ↦ ∑ j, ξ n j (πrow n w))
      (ν := fun n w ↦ squareWeightedAtoms fun j ↦ ξ n j (πrow n w))
      (P := Q) hYdir hα' hν' hfin hpairY
  have samplingRealizationProbabilityP'' : IsProbabilityMeasure P'' := hP''prob
  have hG_aem : ∀ n, AEMeasurable (G n) (Q n) := fun n ↦ (hGdist n).aemeasurable_fst
  have hY_aem : ∀ n, AEMeasurable (Y n) (Q n) := fun n ↦ hYconv.forall_aemeasurable n
  have hGconv : TendstoInDistribution G atTop Z Q P'' :=
    (SamplingTightness.transfer hG_aem hY_aem hclose).mpr hYconv
  refine ⟨Ω'', m'', P'', hP''prob, πext, Z, hπext_mp, hπext_surj, hZdir, ?_⟩
  have hX_aem : ∀ n, AEMeasurable (X n) (P n) := fun n ↦ (hGdist n).aemeasurable_snd
  have hZ_aem : AEMeasurable Z P'' := hGconv.aemeasurable_limit
  refine (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hX_aem hZ_aem).mpr ?_
  intro F
  have hGF := (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hG_aem hZ_aem).mp hGconv F
  have heq : (fun n ↦ ∫ w, F (G n w) ∂Q n) =ᶠ[atTop] (fun n ↦ ∫ ω, F (X n ω) ∂P n) := by
    filter_upwards with n
    have hF : IdentDistrib (fun w ↦ F (G n w)) (fun ω ↦ F (X n ω)) (Q n) (P n) :=
      (hGdist n).comp F.continuous.measurable
    exact hF.integral_eq
  exact hGF.congr' heq

end Realization

end Kallenberg.Internal.Exchangeability
