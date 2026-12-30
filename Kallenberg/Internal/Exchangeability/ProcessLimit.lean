/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DirectingPairs
public import Kallenberg.Internal.Exchangeability.DriverExtension
public import Kallenberg.Internal.Exchangeability.IncrementLimits
-- `import all` for the private `aemeasurable_pair`
import all Kallenberg.Internal.Exchangeability.IncrementLimits
public import Kallenberg.Internal.Exchangeability.IntervalScaling
public import Kallenberg.Internal.Exchangeability.JumpClosure
public import Kallenberg.Internal.Exchangeability.PairRecovery
public import Kallenberg.Internal.Exchangeability.PairTightness
-- `import all` for the private `isExchangeableProcessDirectedBy_congr`
import all Kallenberg.Internal.Exchangeability.PairTightness
public import Kallenberg.FunctionalConvergence.SkorohodSpace
import Kallenberg.Internal.Exchangeability.BridgePaths
import Kallenberg.Internal.FunctionalConvergence.CadlagPathSpaceChecks
import Kallenberg.Internal.VagueConvergence.MeasureVersion
import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
import Kallenberg.Internal.VagueConvergence.WeakVagueTopology
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Auxiliary results: Construct a process limit from pair convergence

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ExchangeableLimits`. -/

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

/-- If pairs on probability spaces `P i` converge in law to a pair on `(Ω', P')`, then `P'` is a
probability measure. -/
private lemma isProbabilityMeasure_of_tendstoInLawProdWeak {ι : Type*} {l : Filter ι} [NeBot l]
    {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {α : ∀ i, Ω i → ℝ} {ν : ∀ i, Ω i → Measure ℝ} {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {α' : Ω' → ℝ} {ν' : Ω' → Measure ℝ}
    (h : TendstoInLawProdWeak α ν l α' ν' P P') : IsProbabilityMeasure P' := by
  rw [isProbabilityMeasure_iff_real]
  let F : (ℝ × FiniteMeasure ℝ) →ᵇ ℝ := BoundedContinuousFunction.const _ 1
  have hF : ∀ z : ℝ × FiniteMeasure ℝ, F z = 1 := fun _ ↦ rfl
  have hh := h F
  have hleft : (fun i ↦ ∫ ω, F (α i ω, (ν i ω).finiteVersion) ∂P i) = fun _ ↦ (1 : ℝ) := by
    funext i
    have hc : (fun ω ↦ F (α i ω, (ν i ω).finiteVersion)) = fun _ ↦ (1 : ℝ) := by
      funext ω; rw [hF]
    rw [hc, integral_const, probReal_univ, one_smul]
  have hright : ∫ ω, F (α' ω, (ν' ω).finiteVersion) ∂P' = P'.real Set.univ := by
    have hc : (fun ω ↦ F (α' ω, (ν' ω).finiteVersion)) = fun _ ↦ (1 : ℝ) := by
      funext ω; rw [hF]
    rw [hc, integral_const, smul_eq_mul, mul_one]
  rw [hleft, hright] at hh
  exact tendsto_nhds_unique hh tendsto_const_nhds

section ExchangeableProcesses

variable {Ω : ℕ → Type u} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {X : ∀ n, Ω n → CadlagMap I ℝ} {α : ∀ n, Ω n → ℝ} {ν : ∀ n, Ω n → Measure ℝ} {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}

/-- [kallenberg2021], Theorem 27.12, second implication, when only the limit of the pairs is given:
let `X n` be exchangeable processes on `[0, 1]` directed by the pairs `(α n, ν n)`. If
`(α n, ν n) → (α', ν')` in distribution, for any random variable `α'` and any almost surely finite
random measure `ν'`, then on some extension of the probability space of `(α', ν')` there is an
exchangeable process `Z` directed by `(α', ν')`, and `X n → Z` in distribution for the Skorohod
topology. In particular `ν'` is almost surely of the form (12). That `P'` is a probability measure
follows from `h`. -/
theorem exists_isExchangeableProcessDirectedBy_and_tendstoInDistribution
    (hX : ∀ n, IsExchangeableProcessDirectedBy (fun t ω ↦ X n ω t) (α n) (ν n) (P n)) {α' : Ω' → ℝ} {ν' : Ω' → Measure ℝ}
    (hα' : AEMeasurable α' P') (hν' : AEMeasurable ν' P') (hfin : ∀ᵐ ω ∂P', IsFiniteMeasure (ν' ω))
    (h : TendstoInLawProdWeak α ν atTop α' ν' P P') :
    ∃ (Ω'' : Type v) (_ : MeasurableSpace Ω'') (P'' : Measure Ω'') (_ : IsProbabilityMeasure P'') (π : Ω'' → Ω') (Z : Ω'' → CadlagMap I ℝ),
      MeasurePreserving π P'' P' ∧ Function.Surjective π ∧
        IsExchangeableProcessDirectedBy (fun t ω ↦ Z ω t) (fun ω ↦ α' (π ω)) (fun ω ↦ ν' (π ω)) P'' ∧ TendstoInDistribution X atTop Z P P'' := by
  -- Step 1: the measure `P'` is a probability measure.
  have hP' : IsProbabilityMeasure P' := isProbabilityMeasure_of_tendstoInLawProdWeak h
  -- Step 2: the finite version of `ν'` is almost surely a directing measure.
  let pairP : ∀ n, Ω n → ℝ × FiniteMeasure ℝ := fun n ω ↦ (α n ω, (ν n ω).finiteVersion)
  let pairQ : Ω' → ℝ × FiniteMeasure ℝ := fun ω ↦ (α' ω, (ν' ω).finiteVersion)
  have hpairP : ∀ n, AEMeasurable (pairP n) (P n) := fun n ↦
    IncrementLimits.aemeasurable_pair (hX n).aemeasurable_drift (hX n).aemeasurable_measure
  have hpairQ : AEMeasurable pairQ P' :=
    IncrementLimits.aemeasurable_pair hα' hν'
  have hpairT : TendstoInLaw pairP atTop pairQ P P' := h
  have hpairDist : TendstoInDistribution pairP atTop pairQ P P' :=
    (Kallenberg.Internal.VagueConvergence.tendstoInLaw_iff_tendstoInDistribution hpairP hpairQ).1 hpairT
  let S : Set (ℝ × FiniteMeasure ℝ) := Prod.snd ⁻¹' JumpClosure.bridgeJumpMeasureSet
  have hSc : IsClosed S := JumpClosure.closed.preimage continuous_snd
  have hSm : MeasurableSet S := hSc.measurableSet
  have hgood_n : ∀ n, (P n).map (pairP n) S = 1 := by
    intro n
    have hpre : ∀ᵐ ω ∂P n, pairP n ω ∈ S := by
      filter_upwards [ae_exists_eq_bridgeJumpMeasure_of_isExchangeableProcessDirectedBy (hX n)] with ω hω
      obtain ⟨hfin_n, s, b, hb, hνeq⟩ := hω
      refine ⟨s, b, hb, ?_⟩
      rw [Kallenberg.Internal.VagueConvergence.coe_finiteVersion_of_isFiniteMeasure hfin_n]
      exact hνeq
    have hmap_ae : ∀ᵐ y ∂(P n).map (pairP n), y ∈ S := (ae_map_iff (hpairP n) hSm).2 hpre
    exact (mem_ae_iff_prob_eq_one hSm).1 hmap_ae
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hpairDist.tendsto hSc
  simp only [ProbabilityMeasure.coe_mk] at hport
  have hlimsup_one : (atTop.limsup fun n ↦ (P n).map (pairP n) S) = 1 := by
    have hconst : (fun n ↦ (P n).map (pairP n) S) = fun _ ↦ (1 : ℝ≥0∞) := by
      funext n; exact hgood_n n
    rw [hconst, limsup_const]
  rw [hlimsup_one] at hport
  have hle : (P'.map pairQ) S ≤ 1 := by
    calc (P'.map pairQ) S ≤ (P'.map pairQ) Set.univ := measure_mono (Set.subset_univ _)
      _ = P' Set.univ := by
            rw [Measure.map_apply_of_aemeasurable hpairQ MeasurableSet.univ, Set.preimage_univ]
      _ = 1 := measure_univ
  have hlim_eq : (P'.map pairQ) S = 1 := le_antisymm hle hport
  have hgood : ∀ᵐ ω ∂P', (ν' ω).finiteVersion ∈ JumpClosure.bridgeJumpMeasureSet := by
    have hae : ∀ᵐ y ∂P'.map pairQ, y ∈ S := (mem_ae_iff_prob_eq_one hSm).2 hlim_eq
    have hae' : ∀ᵐ ω ∂P', pairQ ω ∈ S := (ae_map_iff hpairQ hSm).1 hae
    filter_upwards [hae'] with ω hω
    simpa [pairQ, S] using hω
  -- Step 3: realize the pair by independent drivers on an extension.
  obtain ⟨Λ, mΛ, Q, hQ, π, Z₀, hπ, hπsurj, hZm, hdir, hcont⟩ :=
    DriverExtension.exists_exchangeable_realization (P := P') (a := α') (ν := ν') hα' hν' hfin hgood
  -- Step 4: transfer the pair convergence to the extension.
  have hπid : IdentDistrib id π P' Q := identDistrib_id_of_measurePreserving hπ
  have hpull0 : IdentDistrib (fun ω : Ω' ↦ (α' ω, ν' ω)) (fun w : Λ ↦ (α' (π w), ν' (π w))) P' Q := by
    refine IdentDistrib.comp_of_aemeasurable (u := fun ω : Ω' ↦ (α' ω, ν' ω)) hπid ?_
    have hmap : Measure.map (fun ω : Ω' ↦ ω) P' = P' := by
      change Measure.map id P' = P'
      exact Measure.map_id
    rw [hmap]
    exact hα'.prodMk hν'
  have hg_meas : Measurable (fun p : ℝ × Measure ℝ ↦ (p.1, p.2.finiteVersion)) :=
    measurable_fst.prodMk (Kallenberg.Internal.VagueConvergence.measurable_finiteVersion.comp measurable_snd)
  have hpull : IdentDistrib (fun ω : Ω' ↦ (α' ω, (ν' ω).finiteVersion))
      (fun w : Λ ↦ (α' (π w), (ν' (π w)).finiteVersion)) P' Q :=
    hpull0.comp hg_meas
  have hQ' : TendstoInLawProdWeak α ν atTop (α' ∘ π) (ν' ∘ π) P Q := by
    have hpullT := (Kallenberg.Internal.VagueConvergence.tendstoInLaw_of_identDistrib (l := atTop) (P := P) hpull).1 hpairT
    simpa only [TendstoInLawProdWeak, pairP, Function.comp_apply] using hpullT
  -- Step 5: replace `X n` by a measurable version and recover exchangeability.
  have hXaem : ∀ n, AEMeasurable (X n) (P n) := fun n ↦
    Kallenberg.Internal.FunctionalConvergence.aemeasurable_cadlagMap_iff.2 (hX n).aemeasurable
  let Y : ∀ n, Ω n → CadlagMap I ℝ := fun n ↦ (hXaem n).mk (X n)
  have hYm : ∀ n, Measurable (Y n) := fun n ↦ (hXaem n).measurable_mk
  have hXY : ∀ n, X n =ᵐ[P n] Y n := fun n ↦ (hXaem n).ae_eq_mk
  have hYdir : ∀ n, IsExchangeableProcessDirectedBy (fun t ω ↦ Y n ω t) (α n) (ν n) (P n) := fun n ↦ by
    have hXY_t : ∀ t, (fun ω ↦ X n ω t) =ᵐ[P n] (fun ω ↦ Y n ω t) := fun t ↦
      (hXY n).mono fun ω hω ↦ congrArg (fun p : CadlagMap I ℝ ↦ p t) hω
    exact PairTightness.isExchangeableProcessDirectedBy_congr (hX n) hXY_t EventuallyEq.rfl EventuallyEq.rfl
  have hYex : ∀ n, IsExchangeableProcess (fun t ω ↦ Y n ω t) (P n) := fun n ↦
    (isExchangeableProcess_iff_exists_isExchangeableProcessDirectedBy (hYdir n).aemeasurable).2
      ⟨α n, ν n, hYdir n⟩
  -- Step 6: finite-dimensional convergence and Skorohod convergence.
  have hconv := IncrementLimits.converge hYdir hdir hQ'
  have hdistY : TendstoInDistribution Y atTop Z₀ P Q :=
    IntervalScaling.tendstoInDistribution_of_tendstoInFiniteDimDistribution_of_tendstoInMeasure_zero hYm hYex hZm hcont hconv.1 hconv.2
  refine ⟨Λ, mΛ, Q, hQ, π, Z₀, hπ, hπsurj, hdir, ?_⟩
  exact TendstoInDistribution.congr (fun n ↦ (hXY n).symm) EventuallyEq.rfl hdistY

end ExchangeableProcesses

end Kallenberg.Internal.Exchangeability
