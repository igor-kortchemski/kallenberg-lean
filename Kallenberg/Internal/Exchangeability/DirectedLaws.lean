/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsExchangeableLimits
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.Exchangeability.BridgeJumpLaw
-- `import all` for the private `exists_measurable_isBridgeJumpRepresentation_ae_eq`
import all Kallenberg.Internal.Exchangeability.BridgeJumpLaw
import Kallenberg.Exchangeability.BridgeRepresentation
import Kallenberg.Internal.Exchangeability.BridgePaths
import Kallenberg.Internal.FunctionalConvergence.CadlagPathSpaceChecks
import Kallenberg.Internal.Supplements.BrownianBridge
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! # Auxiliary results: Path laws and raw pair laws

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.DirectingPairs`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### Path laws and the representing path upstairs -/

/-- A version of a càdlàg path process upstairs gives the same law for the underlying function
paths. -/
private lemma identDistrib_fun_path_of_isVersion {Ω Ω' : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    [IsFiniteMeasure P'] {X : Ω → CadlagMap I ℝ} {Z : I → Ω' → ℝ} {π : Ω' → Ω}
    (hXm : AEMeasurable X P) (hπ : MeasurePreserving π P' P)
    (hZm : ∀ t, Measurable (Z t))
    (hver : IsVersion P' (fun t ω' ↦ (X (π ω')) t) Z) :
    IdentDistrib (fun ω t ↦ X ω t) (fun ω' t ↦ Z t ω') P P' := by
  have hXe : Measurable fun (x : CadlagMap I ℝ) (t : I) ↦ x t :=
    comap_measurable (fun (x : CadlagMap I ℝ) => fun t : I => x t)
  have hX' : AEMeasurable (fun ω (t : I) ↦ X ω t) P :=
    hXe.comp_aemeasurable hXm
  have hZ' : AEMeasurable (fun ω' (t : I) ↦ Z t ω') P' :=
    (measurable_pi_iff.mpr hZm).aemeasurable
  refine Kallenberg.Internal.Supplements.identDistrib_path_of_forall_finset hX' hZ' ?_
  intro J
  let rJ : (I → ℝ) → (J → ℝ) := fun f ↦ J.restrict f
  have hrJ : Measurable rJ :=
    measurable_pi_iff.mpr fun t : J ↦ measurable_pi_apply (t : I)
  let u : Ω → (J → ℝ) := fun ω ↦ J.restrict (fun t : I ↦ X ω t)
  have hu : AEMeasurable u (Measure.map id P) := by
    rw [Measure.map_id]
    exact hrJ.comp_aemeasurable hX'
  have hidπ : IdentDistrib (id : Ω → Ω) π P P' :=
    identDistrib_id_of_measurePreserving hπ
  have hcomp : IdentDistrib (u ∘ id) (u ∘ π) P P' :=
    hidπ.comp_of_aemeasurable hu
  let zJ : Ω' → (J → ℝ) := fun ω' ↦ J.restrict (fun t : I ↦ Z t ω')
  have heq : (u ∘ π) =ᵐ[P'] zJ := by
    have hverJ : ∀ᵐ ω' ∂P', ∀ t : J, (X (π ω')) (t : I) = Z (t : I) ω' :=
      ae_all_iff.2 fun t : J ↦ hver (t : I)
    filter_upwards [hverJ] with ω' hω'
    funext t
    exact hω' t
  have hcomp' : IdentDistrib (u ∘ id) zJ P P' :=
    hcomp.trans (IdentDistrib.of_ae_eq hcomp.aemeasurable_snd heq)
  simpa [u, zJ, Function.comp_def] using hcomp'

/-! ### The directing pair downstairs and upstairs -/

/-- The law of the directing pair downstairs is the law of the pair upstairs. -/
private lemma identDistrib_pair_of_measurePreserving {Ω Ω' : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    {f : Ω → ℝ × Measure ℝ} {f' : Ω' → ℝ × Measure ℝ} {π : Ω' → Ω}
    (hπ : MeasurePreserving π P' P) (hf : AEMeasurable f P) (hae : f ∘ π =ᵐ[P'] f') :
    IdentDistrib f f' P P' := by
  have hidπ : IdentDistrib (id : Ω → Ω) π P P' :=
    identDistrib_id_of_measurePreserving hπ
  have hf' : AEMeasurable f (Measure.map id P) := by
    rwa [Measure.map_id]
  have hcomp : IdentDistrib (f ∘ id) (f ∘ π) P P' :=
    hidπ.comp_of_aemeasurable hf'
  have hleft : f ∘ id =ᵐ[P] f := Eventually.of_forall fun _ => rfl
  exact ((IdentDistrib.of_ae_eq hcomp.aemeasurable_fst hleft).symm.trans hcomp).trans
    (IdentDistrib.of_ae_eq hcomp.aemeasurable_snd hae)

/-! ### The target -/

/-- Check of `IsExchangeableProcessDirectedBy`: for processes with càdlàg paths, the law of the
process and the law of the directing pair determine each other. The two processes may be on
different probability spaces. -/
theorem identDistrib_iff_of_isExchangeableProcessDirectedBy {Ω Ω₁ : Type*} {m : MeasurableSpace Ω} {m₁ : MeasurableSpace Ω₁} {P : Measure Ω}
    {P₁ : Measure Ω₁} {X : Ω → CadlagMap I ℝ} {X₁ : Ω₁ → CadlagMap I ℝ} {α : Ω → ℝ} {α₁ : Ω₁ → ℝ} {ν : Ω → Measure ℝ} {ν₁ : Ω₁ → Measure ℝ}
    (h : IsExchangeableProcessDirectedBy (fun t ω ↦ X ω t) α ν P) (h₁ : IsExchangeableProcessDirectedBy (fun t ω ↦ X₁ ω t) α₁ ν₁ P₁) :
    IdentDistrib X X₁ P P₁ ↔ IdentDistrib (fun ω ↦ (α ω, ν ω)) (fun ω ↦ (α₁ ω, ν₁ ω)) P P₁ := by
  obtain ⟨Ω', m', P', π, Z, α', σ, β, B, τ, hπ, _, hZ, hver, hpair⟩ := h.exists_isBridgeJumpRepresentation
  obtain ⟨Ω₁', m₁', P₁', π₁, Z₁, α₁', σ₁, β₁, B₁, τ₁, hπ₁, _, hZ₁, hver₁, hpair₁⟩ := h₁.exists_isBridgeJumpRepresentation
  have : IsProbabilityMeasure P' := hZ.isBrownianBridgeReal.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure P₁' := hZ₁.isBrownianBridgeReal.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure P := ⟨by
    rw [← hπ.map_eq, Measure.map_apply hπ.measurable MeasurableSet.univ]
    simp⟩
  have : IsProbabilityMeasure P₁ := ⟨by
    rw [← hπ₁.map_eq, Measure.map_apply hπ₁.measurable MeasurableSet.univ]
    simp⟩
  have hXm : AEMeasurable X P := Kallenberg.Internal.FunctionalConvergence.aemeasurable_cadlagMap_iff.mpr h.aemeasurable
  have hX₁m : AEMeasurable X₁ P₁ := Kallenberg.Internal.FunctionalConvergence.aemeasurable_cadlagMap_iff.mpr h₁.aemeasurable
  have hpair_aemeas : AEMeasurable (fun ω ↦ (α ω, ν ω)) P :=
    h.aemeasurable_drift.prodMk h.aemeasurable_measure
  have hpair₁_aemeas : AEMeasurable (fun ω₁ ↦ (α₁ ω₁, ν₁ ω₁)) P₁ :=
    h₁.aemeasurable_drift.prodMk h₁.aemeasurable_measure
  obtain ⟨Z0, hZ0meas, hZ0, hZ0ae⟩ := exists_measurable_isBridgeJumpRepresentation_ae_eq hZ
  obtain ⟨Z₁0, hZ₁0meas, hZ₁0, hZ₁0ae⟩ := exists_measurable_isBridgeJumpRepresentation_ae_eq hZ₁
  have hver0 : IsVersion P' (fun t ω' ↦ (X (π ω')) t) Z0 := by
    intro t
    filter_upwards [hver t, hZ0ae] with ω' h1 h2
    exact h1.trans (congrFun h2 t).symm
  have hver₁0 : IsVersion P₁' (fun t ω₁' ↦ (X₁ (π₁ ω₁')) t) Z₁0 := by
    intro t
    filter_upwards [hver₁ t, hZ₁0ae] with ω₁' h1 h2
    exact h1.trans (congrFun h2 t).symm
  have hpath_up : IdentDistrib (fun ω t ↦ X ω t) (fun ω' t ↦ Z0 t ω') P P' :=
    identDistrib_fun_path_of_isVersion hXm hπ hZ0meas hver0
  have hpath_up₁ : IdentDistrib (fun ω₁ t ↦ X₁ ω₁ t) (fun ω₁' t ↦ Z₁0 t ω₁') P₁ P₁' :=
    identDistrib_fun_path_of_isVersion hX₁m hπ₁ hZ₁0meas hver₁0
  let pair : Ω → ℝ × Measure ℝ := fun ω ↦ (α ω, ν ω)
  let pair₁ : Ω₁ → ℝ × Measure ℝ := fun ω₁ ↦ (α₁ ω₁, ν₁ ω₁)
  let pair' : Ω' → ℝ × Measure ℝ := fun ω' ↦ (α' ω', bridgeJumpMeasure (σ ω') fun j ↦ β j ω')
  let pair₁' : Ω₁' → ℝ × Measure ℝ := fun ω₁' ↦ (α₁' ω₁', bridgeJumpMeasure (σ₁ ω₁') fun j ↦ β₁ j ω₁')
  have hpair_eq : pair ∘ π =ᵐ[P'] pair' := by
    filter_upwards [hpair] with ω' hω'
    exact Prod.ext hω'.1 hω'.2
  have hpair₁_eq : pair₁ ∘ π₁ =ᵐ[P₁'] pair₁' := by
    filter_upwards [hpair₁] with ω₁' hω₁'
    exact Prod.ext hω₁'.1 hω₁'.2
  have hpair_base_up : IdentDistrib pair pair' P P' :=
    identDistrib_pair_of_measurePreserving hπ hpair_aemeas hpair_eq
  have hpair_base_up₁ : IdentDistrib pair₁ pair₁' P₁ P₁' :=
    identDistrib_pair_of_measurePreserving hπ₁ hpair₁_aemeas hpair₁_eq
  have hbridge_iff : IdentDistrib (fun ω' t ↦ Z0 t ω') (fun ω₁' t ↦ Z₁0 t ω₁') P' P₁' ↔
      IdentDistrib pair' pair₁' P' P₁' :=
    Kallenberg.identDistrib_iff_identDistrib_prodMk_bridgeJumpMeasure hZ0 hZ₁0
  constructor
  · intro hId
    let e : CadlagMap I ℝ → (I → ℝ) := fun x t ↦ x t
    have hem : Measurable e := comap_measurable e
    have hId_fun : IdentDistrib (fun ω t ↦ X ω t) (fun ω₁ t ↦ X₁ ω₁ t) P P₁ := by
      have h := hId.comp hem
      simpa [Function.comp_def, e] using h
    have hUp' : IdentDistrib (fun ω' t ↦ Z0 t ω') (fun ω₁' t ↦ Z₁0 t ω₁') P' P₁' :=
      hpath_up.symm.trans (hId_fun.trans hpath_up₁)
    have hPairUp : IdentDistrib pair' pair₁' P' P₁' := hbridge_iff.mp hUp'
    exact (hpair_base_up.trans hPairUp).trans hpair_base_up₁.symm
  · intro hPair
    have hPairUp : IdentDistrib pair' pair₁' P' P₁' :=
      hpair_base_up.symm.trans (hPair.trans hpair_base_up₁)
    have hUp' : IdentDistrib (fun ω' t ↦ Z0 t ω') (fun ω₁' t ↦ Z₁0 t ω₁') P' P₁' :=
      hbridge_iff.mpr hPairUp
    have hId_fun : IdentDistrib (fun ω t ↦ X ω t) (fun ω₁ t ↦ X₁ ω₁ t) P P₁ :=
      hpath_up.trans (hUp'.trans hpath_up₁.symm)
    refine Kallenberg.Internal.FunctionalConvergence.identDistrib_cadlagMap hXm hX₁m ?_
    intro J
    let rJ : (I → ℝ) → (J → ℝ) := fun f ↦ J.restrict f
    have hrJ : Measurable rJ :=
      measurable_pi_iff.mpr fun t : J ↦ measurable_pi_apply (t : I)
    have hcomp := hId_fun.comp hrJ
    exact hcomp

end Kallenberg.Internal.Exchangeability
