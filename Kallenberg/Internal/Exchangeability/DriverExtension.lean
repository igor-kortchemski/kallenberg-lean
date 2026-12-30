/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DirectingPairs
public import Kallenberg.FunctionalConvergence.SkorohodSpace
public import Kallenberg.Internal.Exchangeability.BridgeJumpLaw
-- `import all` for the private `summable_sq_of_bridgeJumpMeasure_measure_univ_lt_top`
import all Kallenberg.Internal.Exchangeability.BridgeJumpLaw
import Kallenberg.Internal.Exchangeability.ScalarBridgeRepresentation
import Kallenberg.Internal.Exchangeability.BridgeJumpCoefficients
import Kallenberg.Exchangeability.BridgeRepresentation
import Kallenberg.Internal.Exchangeability.BridgePaths
import Kallenberg.Internal.FunctionalConvergence.CadlagPathSpaceChecks
import Kallenberg.Internal.VagueConvergence.MeasureVersion
import Kallenberg.Internal.VagueConvergence.WeakVagueTopology
import Kallenberg.Internal.Measure.Topology
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Auxiliary results: Realize the limiting pair with independent drivers

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ExchangeableLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability.DriverExtension

/-! ### Realizing the pair -/

/-- Used for [kallenberg2021], Theorem 27.12: a random pair `(a, ν)` whose random measure is almost
surely of the form `s² δ_0 + ∑_j b_j² δ_{b_j}` with square-summable `b` is realized on an extension
of the probability space by an exchangeable process directed by the pair, with continuous paths at
each fixed time almost surely. -/
theorem exists_exchangeable_realization {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {a : Ω → ℝ} {ν : Ω → Measure ℝ}
    (ha : AEMeasurable a P) (hν : AEMeasurable ν P)
    (hf : ∀ᵐ ω ∂P, IsFiniteMeasure (ν ω))
    (hg : ∀ᵐ ω ∂P, (ν ω).finiteVersion ∈ JumpClosure.bridgeJumpMeasureSet) :
    ∃ (Λ : Type v) (_ : MeasurableSpace Λ) (Q : Measure Λ) (_ : IsProbabilityMeasure Q) (π : Λ → Ω) (Z : Λ → CadlagMap I ℝ),
      MeasurePreserving π Q P ∧ Function.Surjective π ∧ Measurable Z ∧
      IsExchangeableProcessDirectedBy (fun t w ↦ Z w t) (a ∘ π) (ν ∘ π) Q ∧
      ∀ t, ∀ᵐ w ∂Q, ContinuousAt (Z w) t := by
  -- Measurable versions of the drift and of the directing measure
  let a₀ : Ω → ℝ := ha.mk a
  let ν₀ : Ω → Measure ℝ := hν.mk ν
  have ha₀ : Measurable a₀ := ha.measurable_mk
  have hν₀ : Measurable ν₀ := hν.measurable_mk
  have ha_eq : a =ᵐ[P] a₀ := ha.ae_eq_mk
  have hν_eq : ν =ᵐ[P] ν₀ := hν.ae_eq_mk
  have hf₀ : ∀ᵐ ω ∂P, IsFiniteMeasure (ν₀ ω) := by
    filter_upwards [hf, hν_eq] with ω hfin heq
    rwa [heq] at hfin
  have hg₀ : ∀ᵐ ω ∂P, (ν₀ ω).finiteVersion ∈ JumpClosure.bridgeJumpMeasureSet := by
    filter_upwards [hg, hν_eq] with ω hgood heq
    rwa [heq] at hgood
  -- Selection of the bridge and jump coefficients
  have : BorelSpace (FiniteMeasure ℝ) := Kallenberg.Internal.VagueConvergence.borelSpace_finiteMeasure
  have : SecondCountableTopology (FiniteMeasure ℝ) := Kallenberg.Internal.VagueConvergence.secondCountableTopology_finiteMeasure
  let A : Set (Ω × (ℝ × (ℕ → ℝ))) :=
    {p | IsFiniteMeasure (bridgeJumpMeasure p.2.1 p.2.2) ∧
      (bridgeJumpMeasure p.2.1 p.2.2).finiteVersion = (ν₀ p.1).finiteVersion}
  let f : Ω × (ℝ × (ℕ → ℝ)) → Measure ℝ := fun p ↦ bridgeJumpMeasure p.2.1 p.2.2
  have hf_meas : Measurable f := measurable_bridgeJumpMeasure.comp measurable_snd
  have hreq_meas : Measurable fun p : Ω × (ℝ × (ℕ → ℝ)) ↦ (f p).finiteVersion :=
    Kallenberg.Internal.VagueConvergence.measurable_finiteVersion.comp hf_meas
  have htarget_meas : Measurable fun p : Ω × (ℝ × (ℕ → ℝ)) ↦ (ν₀ p.1).finiteVersion :=
    Kallenberg.Internal.VagueConvergence.measurable_finiteVersion.comp (hν₀.comp measurable_fst)
  have hfin_meas : MeasurableSet {p : Ω × (ℝ × (ℕ → ℝ)) | IsFiniteMeasure (f p)} :=
    hf_meas FiniteMeasure.measurableSet_isFiniteMeasure
  have heq_meas : MeasurableSet {p : Ω × (ℝ × (ℕ → ℝ)) | (f p).finiteVersion = (ν₀ p.1).finiteVersion} :=
    measurableSet_eq_fun hreq_meas htarget_meas
  have hA : MeasurableSet A := hfin_meas.inter heq_meas
  obtain ⟨ξ, hξ_meas, hξ_sel⟩ := MeasureTheory.exists_measurable_selection_ae_of_standardBorelSpace hA P
  have hproj : ∀ᵐ ω ∂P, ω ∈ Prod.fst '' A := by
    filter_upwards [hg₀] with ω hgood
    simp only [JumpClosure.bridgeJumpMeasureSet, Set.mem_ofPred_eq] at hgood
    obtain ⟨s, b, hb, hμ⟩ := hgood
    have hfin' : IsFiniteMeasure (bridgeJumpMeasure s b) := isFiniteMeasure_bridgeJumpMeasure s hb
    refine ⟨(ω, (s, b)), ⟨hfin', ?_⟩, rfl⟩
    apply Subtype.ext
    change ((bridgeJumpMeasure s b).finiteVersion : Measure ℝ) = ((ν₀ ω).finiteVersion : Measure ℝ)
    rw [Kallenberg.Internal.VagueConvergence.coe_finiteVersion_of_isFiniteMeasure hfin', hμ]
  have hsel : ∀ᵐ ω ∂P, IsFiniteMeasure (bridgeJumpMeasure (ξ ω).1 (ξ ω).2) ∧
      (bridgeJumpMeasure (ξ ω).1 (ξ ω).2).finiteVersion = (ν₀ ω).finiteVersion := by
    filter_upwards [hξ_sel, hproj] with ω hsel hmem
    exact hsel hmem
  have hbr_eq : ∀ᵐ ω ∂P, bridgeJumpMeasure (ξ ω).1 (ξ ω).2 = ν₀ ω := by
    filter_upwards [hsel, hf₀] with ω hsel hfin
    have h1 : ((bridgeJumpMeasure (ξ ω).1 (ξ ω).2).finiteVersion : Measure ℝ) =
        ((ν₀ ω).finiteVersion : Measure ℝ) := congrArg Subtype.val hsel.2
    rw [Kallenberg.Internal.VagueConvergence.coe_finiteVersion_of_isFiniteMeasure hsel.1,
      Kallenberg.Internal.VagueConvergence.coe_finiteVersion_of_isFiniteMeasure hfin] at h1
    exact h1
  have hbr_sum : ∀ᵐ ω ∂P, Summable fun j ↦ (ξ ω).2 j ^ 2 := by
    filter_upwards [hsel] with ω hsel
    exact summable_sq_of_bridgeJumpMeasure_measure_univ_lt_top hsel.1.measure_univ_lt_top
  let σ₀ : Ω → ℝ := fun ω ↦ (ξ ω).1
  let β₀ : ℕ → Ω → ℝ := fun j ω ↦ (ξ ω).2 j
  have hσ₀ : Measurable σ₀ := measurable_fst.comp hξ_meas
  have hβ₀ : ∀ j, Measurable (β₀ j) := fun j ↦ (measurable_pi_apply j).comp (measurable_snd.comp hξ_meas)
  -- Independent bridge and uniform times
  obtain ⟨Ω₀, m₀, P₀, B, τ, hP₀, hBm, hτm, hB, hτ, hi⟩ :=
    exists_isBrownianBridgeReal_isUniformFamily_indepFun
  have : IsProbabilityMeasure P₀ := hP₀
  let Q : Measure (Ω × Ω₀) := P.prod P₀
  have hsys : IsBridgeJumpSystem (fun p : Ω × Ω₀ ↦ a₀ p.1) (fun p ↦ σ₀ p.1) (fun j p ↦ β₀ j p.1)
      (fun t p ↦ B p.2 t) (fun j p ↦ τ p.2 j) Q :=
    isBridgeJumpSystem_prod ha₀ hσ₀ hβ₀ hbr_sum hBm hτm hB hτ hi
  obtain ⟨Z', hZ'm, hZ'cad, hZ'rep⟩ :=
    exists_isCadlag_isBridgeJumpRepresentation_of_isBridgeJumpSystem hsys
  let Z : Ω × Ω₀ → CadlagMap I ℝ := fun p ↦ ⟨fun t ↦ Z' t p, hZ'cad p⟩
  have hZm : Measurable Z := by
    rw [Internal.FunctionalConvergence.measurable_cadlagMap_iff]
    exact hZ'm
  -- The directing pair of the process
  have hdir₀ : IsExchangeableProcessDirectedBy (fun t p ↦ Z' t p) (fun p : Ω × Ω₀ ↦ a₀ p.1)
      (fun p ↦ bridgeJumpMeasure (σ₀ p.1) fun j ↦ β₀ j p.1) Q :=
    isExchangeableProcessDirectedBy_of_isBridgeJumpRepresentation hZ'rep
  have hπ : MeasurePreserving Prod.fst Q P := measurePreserving_fst
  have hdir : IsExchangeableProcessDirectedBy (fun t w ↦ Z w t) (a ∘ Prod.fst) (ν ∘ Prod.fst) Q := by
    refine ⟨hdir₀.aemeasurable, ha.comp_quasiMeasurePreserving hπ.quasiMeasurePreserving,
      hν.comp_quasiMeasurePreserving hπ.quasiMeasurePreserving,
      Ω × Ω₀, inferInstance, Q, id, fun t w ↦ Z' t w, fun p ↦ a₀ p.1, fun p ↦ σ₀ p.1,
      fun j p ↦ β₀ j p.1, fun t p ↦ B p.2 t, fun j p ↦ τ p.2 j, MeasurePreserving.id Q,
      Function.surjective_id, hZ'rep, fun _ ↦ EventuallyEq.rfl, ?_⟩
    filter_upwards [hπ.quasiMeasurePreserving.ae_eq_comp ha_eq,
      hπ.quasiMeasurePreserving.ae_eq_comp hν_eq,
      hπ.quasiMeasurePreserving.ae_eq_comp hbr_eq] with ω h1 h2 h3
    exact ⟨h1, h2.trans h3.symm⟩
  -- The path is continuous at each fixed time almost surely
  have hcont : ∀ t : I, ∀ᵐ w ∂Q, ContinuousAt (Z w) t := by
    intro t
    filter_upwards [ae_jumps_of_isBridgeJumpRepresentation hZ'rep,
      ae_forall_ne_of_isUniformFamily hZ'rep.isUniformFamily t] with p hp hne
    exact hp.2.2.2 t hne
  refine ⟨Ω × Ω₀, inferInstance, Q, inferInstance, Prod.fst, Z, hπ, ?_, hZm, hdir, hcont⟩
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P₀
  exact fun ω ↦ ⟨(ω, ω₀), rfl⟩

end Kallenberg.Internal.Exchangeability.DriverExtension
