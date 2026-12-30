/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsExchangeableLimits
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.Exchangeability.BridgeJumpLaw
-- `import all` for the private `measure_eq_of_forall_Iic_rat`
import all Kallenberg.Internal.Exchangeability.BridgeJumpLaw
import Kallenberg.Internal.Exchangeability.BridgeJumpCharacteristics
import Kallenberg.Internal.Exchangeability.BridgeJumpCoefficients
import Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
import Kallenberg.Exchangeability.BridgeRepresentation
import Kallenberg.Internal.Exchangeability.BridgeDyadic
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Auxiliary results: Recovering the pair from dyadic samples

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.DirectingPairs`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### Dyadic path coefficients -/

private lemma dyadicLimitMeasure_eq_of_dyadicMeasure_eq {x y : I → ℝ}
    (h : ∀ n, dyadicMeasure x n = dyadicMeasure y n) :
    dyadicLimitMeasure x = dyadicLimitMeasure y := by
  have : PolishSpace (BoundedlyFiniteMeasure ℝ) := polishSpace_boundedlyFiniteMeasure
  have hseq : (dyadicVagueMeasure x : ℕ → BoundedlyFiniteMeasure ℝ) = dyadicVagueMeasure y :=
    funext fun n ↦ Subtype.ext (h n)
  have hiff : (∃ ν, Tendsto (dyadicVagueMeasure x) atTop (𝓝 ν)) ↔
      (∃ ν, Tendsto (dyadicVagueMeasure y) atTop (𝓝 ν)) := by
    rw [hseq]
  by_cases hx : ∃ ν, Tendsto (dyadicVagueMeasure x) atTop (𝓝 ν)
  · have hy : ∃ ν, Tendsto (dyadicVagueMeasure y) atTop (𝓝 ν) := hiff.1 hx
    simp only [dyadicLimitMeasure, dite_eq_left hx, dite_eq_left hy]
    have hyspec : Tendsto (dyadicVagueMeasure x) atTop (𝓝 hy.choose) := by
      rw [hseq]
      exact hy.choose_spec
    exact tendsto_nhds_unique hx.choose_spec hyspec
  · have hy : ¬ ∃ ν, Tendsto (dyadicVagueMeasure y) atTop (𝓝 ν) := fun hy ↦ hx (hiff.2 hy)
    simp only [dyadicLimitMeasure, dite_eq_right hx, dite_eq_right hy]

private lemma dyadicMeasure_eq_of_dyadicIncrement_eq {x y : I → ℝ}
    (h : ∀ n j, dyadicIncrement x n j = dyadicIncrement y n j) :
    ∀ n, dyadicMeasure x n = dyadicMeasure y n := by
  intro n
  simp only [dyadicMeasure]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h n j]

private lemma ae_pathCoefficients_eq_of_isVersion {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {f g : I → Ω → ℝ} (h : IsVersion P f g) :
    ∀ᵐ ω ∂P, pathCoefficients (fun t ↦ f t ω) = pathCoefficients (fun t ↦ g t ω) := by
  let time : Option (ℕ × ℕ) → I := fun k ↦ k.elim 1 fun p ↦ dyadicTime p.1 p.2
  have h_all : ∀ᵐ ω ∂P, ∀ k : Option (ℕ × ℕ), f (time k) ω = g (time k) ω := by
    rw [ae_all_iff]
    rintro (_ | ⟨n, j⟩)
    · exact h 1
    · exact h (dyadicTime n j)
  filter_upwards [h_all] with ω hω
  have h1 : f 1 ω = g 1 ω := hω none
  have hd : ∀ n j, dyadicIncrement (fun t ↦ f t ω) n j = dyadicIncrement (fun t ↦ g t ω) n j := by
    intro n j
    have h1' := hω (some (n, j + 1))
    have h2' := hω (some (n, j))
    dsimp [time] at h1' h2'
    simp only [dyadicIncrement, h1', h2']
  have hlim : dyadicLimitMeasure (fun t ↦ f t ω) = dyadicLimitMeasure (fun t ↦ g t ω) :=
    dyadicLimitMeasure_eq_of_dyadicMeasure_eq (dyadicMeasure_eq_of_dyadicIncrement_eq hd)
  simp only [pathCoefficients, h1, hlim]

/-! ### The targets -/

/-- Check of `IsExchangeableProcessDirectedBy`: a process as in formula (11), on its own probability
space, is directed by the pair of formula (12). -/
theorem isExchangeableProcessDirectedBy_of_isBridgeJumpRepresentation {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : I → Ω → ℝ}
    {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} {B : I → Ω → ℝ} {τ : ℕ → Ω → I} (h : IsBridgeJumpRepresentation X α σ β B τ P) :
    IsExchangeableProcessDirectedBy X α (fun ω ↦ bridgeJumpMeasure (σ ω) fun j ↦ β j ω) P := by
  refine ⟨fun t ↦ aemeasurable_of_isBridgeJumpRepresentation h t, h.measurable_drift.aemeasurable,
    (measurable_bridgeJumpMeasure_comp h.measurable_diffusion h.measurable_jump).aemeasurable, ?_⟩
  refine ⟨Ω, m, P, id, X, α, σ, β, B, τ, MeasurePreserving.id P, Function.surjective_id,
    h, ?_, ?_⟩
  · intro t
    exact EventuallyEq.rfl
  · exact ae_of_all _ fun _ ↦ ⟨rfl, rfl⟩

/-- Check of `IsExchangeableProcessDirectedBy`, from Theorem 27.10: a real process on `[0, 1]` is
exchangeable iff it is directed by some pair `(α, ν)`, defined on the same probability space. -/
theorem isExchangeableProcess_iff_exists_isExchangeableProcessDirectedBy {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : I → Ω → ℝ} (hX : ∀ t, AEMeasurable (X t) P) :
    IsExchangeableProcess X P ↔ ∃ (α : Ω → ℝ) (ν : Ω → Measure ℝ), IsExchangeableProcessDirectedBy X α ν P := by
  let Y : I → Ω → ℝ := fun t ω ↦ (hX t).mk (X t) ω
  have hYm : ∀ t, Measurable (Y t) := fun t ↦ (hX t).measurable_mk
  have hXY : IsVersion P X Y := fun t ↦ (hX t).ae_eq_mk
  let H : Ω → ℝ × Measure ℝ := fun ω ↦ pathCoefficients (fun t ↦ Y t ω)
  have hH : Measurable H := measurable_pathCoefficients.comp (measurable_pi_iff.2 hYm)
  have hHα : Measurable fun ω ↦ (H ω).1 := measurable_fst.comp hH
  have hHν : Measurable fun ω ↦ (H ω).2 := measurable_snd.comp hH
  constructor
  · intro hXex
    have hYex : IsExchangeableProcess Y P := isExchangeableProcess_of_isVersion hXY hXex
    obtain ⟨Ω', m', P', π, Z, α', σ, β, B, τ, _hP', hπ, hπsurj, hZ, hverY⟩ :=
      (isExchangeableProcess_iff_exists_isBridgeJumpRepresentation (P := P) hYm).1 hYex
    have hverX : IsVersion P' (fun t ω' ↦ X t (π ω')) Z := fun t ↦
      (hπ.quasiMeasurePreserving.ae_eq_comp (hXY t)).trans (hverY t)
    refine ⟨fun ω ↦ (H ω).1, fun ω ↦ (H ω).2, ?_⟩
    refine ⟨hX, hHα.aemeasurable, hHν.aemeasurable, ?_⟩
    refine ⟨Ω', m', P', π, Z, α', σ, β, B, τ, hπ, hπsurj, hZ, hverX, ?_⟩
    have hpc : ∀ᵐ ω' ∂P', pathCoefficients (fun t ↦ Y t (π ω')) = pathCoefficients (fun t ↦ Z t ω') :=
      ae_pathCoefficients_eq_of_isVersion hverY
    have hZpc := ae_prodMk_bridgeJumpMeasure_eq_pathCoefficients hZ
    filter_upwards [hpc, hZpc] with ω' h1 h2
    have hpair : H (π ω') = (α' ω', bridgeJumpMeasure (σ ω') fun j ↦ β j ω') := by
      change pathCoefficients (fun t ↦ Y t (π ω')) = _
      rw [h1, ← h2]
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  · rintro ⟨α, ν, hdir⟩
    obtain ⟨Ω', m', P', π, Z, α', σ, β, B, τ, hπ, _hπsurj, hZ, hverX, _hae⟩ :=
      hdir.exists_isBridgeJumpRepresentation
    have hverY : IsVersion P' (fun t ω' ↦ Y t (π ω')) Z := fun t ↦
      (hπ.quasiMeasurePreserving.ae_eq_comp (hXY t)).symm.trans (hverX t)
    have hZex : IsExchangeableProcess Z P' := isExchangeableProcess_of_isBridgeJumpRepresentation hZ
    have hYcomp_ex : IsExchangeableProcess (fun t ω' ↦ Y t (π ω')) P' :=
      isExchangeableProcess_of_isVersion (fun t ↦ (hverY t).symm) hZex
    have hYex : IsExchangeableProcess Y P :=
      (isExchangeableProcess_comp_measurePreserving_iff hπ hYm).1 hYcomp_ex
    exact isExchangeableProcess_of_isVersion (fun t ↦ (hXY t).symm) hYex

/-! ### Uniqueness of the directing pair -/

private lemma ae_pathCoefficients_eq_of_extension
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X Y : I → Ω → ℝ}
    (hYm : ∀ t, Measurable (Y t)) (hXY : IsVersion P X Y)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {π : Ω' → Ω}
    (hπ : MeasurePreserving π P' P)
    {Z : I → Ω' → ℝ} {α' σ : Ω' → ℝ} {β : ℕ → Ω' → ℝ} {B : I → Ω' → ℝ} {τ : ℕ → Ω' → I}
    (hZ : IsBridgeJumpRepresentation Z α' σ β B τ P')
    (hverX : IsVersion P' (fun t ω' ↦ X t (π ω')) Z)
    {α₀ : Ω → ℝ} {ν₀ : Ω → Measure ℝ} (hα₀ : Measurable α₀) (hν₀ : Measurable ν₀)
    (hae : ∀ᵐ ω' ∂P', α₀ (π ω') = α' ω' ∧ ν₀ (π ω') = bridgeJumpMeasure (σ ω') fun j ↦ β j ω') :
    ((fun ω ↦ (pathCoefficients fun t ↦ Y t ω).1) =ᵐ[P] α₀) ∧
      ((fun ω ↦ (pathCoefficients fun t ↦ Y t ω).2) =ᵐ[P] ν₀) := by
  let H : Ω → ℝ × Measure ℝ := fun ω ↦ pathCoefficients (fun t ↦ Y t ω)
  have hH : Measurable H := measurable_pathCoefficients.comp (measurable_pi_iff.2 hYm)
  have hHα : Measurable fun ω ↦ (H ω).1 := measurable_fst.comp hH
  have hHν : Measurable fun ω ↦ (H ω).2 := measurable_snd.comp hH
  have hverY : IsVersion P' (fun t ω' ↦ Y t (π ω')) Z := fun t ↦
    (hπ.quasiMeasurePreserving.ae_eq_comp (hXY t)).symm.trans (hverX t)
  have hpc : ∀ᵐ ω' ∂P', pathCoefficients (fun t ↦ Y t (π ω')) = pathCoefficients (fun t ↦ Z t ω') :=
    ae_pathCoefficients_eq_of_isVersion hverY
  have hZpc := ae_prodMk_bridgeJumpMeasure_eq_pathCoefficients hZ
  have hHup : ∀ᵐ ω' ∂P', H (π ω') = (α' ω', bridgeJumpMeasure (σ ω') fun j ↦ β j ω') := by
    filter_upwards [hpc, hZpc] with ω' h1 h2
    change pathCoefficients (fun t ↦ Y t (π ω')) = _
    rw [h1, ← h2]
  have hup : ∀ᵐ ω' ∂P', H (π ω') = (α₀ (π ω'), ν₀ (π ω')) := by
    filter_upwards [hHup, hae] with ω' h1 h2
    rw [h1]
    exact Prod.ext h2.1.symm h2.2.symm
  have hα_up : ∀ᵐ ω' ∂P', (H (π ω')).1 = α₀ (π ω') := by
    filter_upwards [hup] with ω' h
    exact congrArg Prod.fst h
  have hα_down : ∀ᵐ ω ∂P, (H ω).1 = α₀ ω := by
    have hmeas : MeasurableSet {ω : Ω | (H ω).1 = α₀ ω} :=
      measurableSet_eq_fun hHα hα₀
    have h := (ae_map_iff hπ.measurable.aemeasurable hmeas).2 hα_up
    rwa [hπ.map_eq] at h
  have hν_up : ∀ᵐ ω' ∂P', (H (π ω')).2 = ν₀ (π ω') := by
    filter_upwards [hup] with ω' h
    exact congrArg Prod.snd h
  let Sfin : Set Ω := {ω | IsFiniteMeasure (H ω).2 ∧ IsFiniteMeasure (ν₀ ω)}
  have hSfin_meas : MeasurableSet Sfin :=
    (FiniteMeasure.measurableSet_isFiniteMeasure.preimage hHν).inter
      (FiniteMeasure.measurableSet_isFiniteMeasure.preimage hν₀)
  have hSfin_up : ∀ᵐ ω' ∂P', Sfin (π ω') := by
    filter_upwards [hHup, hae, hZ.ae_summable] with ω' h1 h2 hs
    have hfin : IsFiniteMeasure (bridgeJumpMeasure (σ ω') fun j ↦ β j ω') :=
      isFiniteMeasure_bridgeJumpMeasure (σ ω') hs
    refine ⟨?_, ?_⟩
    · rw [congrArg Prod.snd h1]
      exact hfin
    · rw [h2.2]
      exact hfin
  have hSfin_down : ∀ᵐ ω ∂P, Sfin ω := by
    have h := (ae_map_iff hπ.measurable.aemeasurable hSfin_meas).2 hSfin_up
    rwa [hπ.map_eq] at h
  have hrat_down : ∀ r : ℚ, ∀ᵐ ω ∂P, (H ω).2 (Set.Iic (r : ℝ)) = ν₀ ω (Set.Iic (r : ℝ)) := by
    intro r
    let s : Set ℝ := Set.Iic (r : ℝ)
    have hs : MeasurableSet s := measurableSet_Iic
    have hf : Measurable fun ω : Ω ↦ (H ω).2 s := (Measure.measurable_coe hs).comp hHν
    have hg : Measurable fun ω : Ω ↦ ν₀ ω s := (Measure.measurable_coe hs).comp hν₀
    have hup_r : ∀ᵐ ω' ∂P', (H (π ω')).2 s = ν₀ (π ω') s := by
      filter_upwards [hν_up] with ω' h
      rw [h]
    have hmeas : MeasurableSet {ω : Ω | (H ω).2 s = ν₀ ω s} := measurableSet_eq_fun hf hg
    have h := (ae_map_iff hπ.measurable.aemeasurable hmeas).2 hup_r
    rwa [hπ.map_eq] at h
  have hrat_all : ∀ᵐ ω ∂P, ∀ r : ℚ, (H ω).2 (Set.Iic (r : ℝ)) = ν₀ ω (Set.Iic (r : ℝ)) := by
    rw [ae_all_iff]
    exact hrat_down
  have hν_down : ∀ᵐ ω ∂P, (H ω).2 = ν₀ ω := by
    filter_upwards [hSfin_down, hrat_all] with ω hfin hrat
    exact measure_eq_of_forall_Iic_rat hfin.1.measure_univ_lt_top (fun r ↦ hrat r)
  exact ⟨hα_down, hν_down⟩

/-- Check of `IsExchangeableProcessDirectedBy`: a process determines almost surely the pair that
directs it. -/
theorem ae_eq_and_ae_eq_of_isExchangeableProcessDirectedBy {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : I → Ω → ℝ} {α α' : Ω → ℝ}
    {ν ν' : Ω → Measure ℝ} (h : IsExchangeableProcessDirectedBy X α ν P) (h' : IsExchangeableProcessDirectedBy X α' ν' P) :
    α =ᵐ[P] α' ∧ ν =ᵐ[P] ν' := by
  let Y : I → Ω → ℝ := fun t ω ↦ (h.aemeasurable t).mk (X t) ω
  have hYm : ∀ t, Measurable (Y t) := fun t ↦ (h.aemeasurable t).measurable_mk
  have hXY : IsVersion P X Y := fun t ↦ (h.aemeasurable t).ae_eq_mk
  obtain ⟨Ω₁, m₁, P₁, π₁, Z₁, α₁, σ₁, β₁, B₁, τ₁, hπ₁, _hπ₁surj, hZ₁, hverX₁, hae₁⟩ :=
    h.exists_isBridgeJumpRepresentation
  obtain ⟨Ω₂, m₂, P₂, π₂, Z₂, α₂, σ₂, β₂, B₂, τ₂, hπ₂, _hπ₂surj, hZ₂, hverX₂, hae₂⟩ :=
    h'.exists_isBridgeJumpRepresentation
  let α₀ : Ω → ℝ := h.aemeasurable_drift.mk α
  let ν₀ : Ω → Measure ℝ := h.aemeasurable_measure.mk ν
  let α₀' : Ω → ℝ := h'.aemeasurable_drift.mk α'
  let ν₀' : Ω → Measure ℝ := h'.aemeasurable_measure.mk ν'
  have hαeq : α =ᵐ[P] α₀ := h.aemeasurable_drift.ae_eq_mk
  have hνeq : ν =ᵐ[P] ν₀ := h.aemeasurable_measure.ae_eq_mk
  have hαeq' : α' =ᵐ[P] α₀' := h'.aemeasurable_drift.ae_eq_mk
  have hνeq' : ν' =ᵐ[P] ν₀' := h'.aemeasurable_measure.ae_eq_mk
  have hae₁' : ∀ᵐ ω' ∂P₁, α₀ (π₁ ω') = α₁ ω' ∧ ν₀ (π₁ ω') = bridgeJumpMeasure (σ₁ ω') fun j ↦ β₁ j ω' := by
    have hαπ := hπ₁.quasiMeasurePreserving.ae_eq_comp hαeq
    have hνπ := hπ₁.quasiMeasurePreserving.ae_eq_comp hνeq
    filter_upwards [hae₁, hαπ, hνπ] with ω' h1 h2 h3
    exact ⟨h2.symm.trans h1.1, h3.symm.trans h1.2⟩
  have hae₂' : ∀ᵐ ω' ∂P₂, α₀' (π₂ ω') = α₂ ω' ∧ ν₀' (π₂ ω') = bridgeJumpMeasure (σ₂ ω') fun j ↦ β₂ j ω' := by
    have hαπ := hπ₂.quasiMeasurePreserving.ae_eq_comp hαeq'
    have hνπ := hπ₂.quasiMeasurePreserving.ae_eq_comp hνeq'
    filter_upwards [hae₂, hαπ, hνπ] with ω' h1 h2 h3
    exact ⟨h2.symm.trans h1.1, h3.symm.trans h1.2⟩
  have h1 := ae_pathCoefficients_eq_of_extension hYm hXY hπ₁ hZ₁ hverX₁
    (h.aemeasurable_drift.measurable_mk) (h.aemeasurable_measure.measurable_mk) hae₁'
  have h2 := ae_pathCoefficients_eq_of_extension hYm hXY hπ₂ hZ₂ hverX₂
    (h'.aemeasurable_drift.measurable_mk) (h'.aemeasurable_measure.measurable_mk) hae₂'
  have hα₀_eq : α₀ =ᵐ[P] α₀' := h1.1.symm.trans h2.1
  have hν₀_eq : ν₀ =ᵐ[P] ν₀' := h1.2.symm.trans h2.2
  exact ⟨hαeq.trans (hα₀_eq.trans hαeq'.symm), hνeq.trans (hν₀_eq.trans hνeq'.symm)⟩

end Kallenberg.Internal.Exchangeability
