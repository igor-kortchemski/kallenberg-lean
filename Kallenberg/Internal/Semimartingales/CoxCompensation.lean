/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.Semimartingales.BrownianClock
public import Kallenberg.Internal.Semimartingales.DirectedCounts
public import Kallenberg.Internal.Semimartingales.JointPast
-- `import all` for the private `jointPast_mono`, `martingale_mono`
import all Kallenberg.Internal.Semimartingales.BrownianClock
-- `import all` for the private `node_stronglyAdapted_stoppedProcess_of_rightContinuous`
import all Kallenberg.Internal.Compensator.DualPredictable
import Kallenberg.Internal.StochasticCalculus.TimeChangeFlatness
-- `import all` for the private `exists_measurable_path`, `indep_comap_path`, `measurable_of_restrict`, `measurable_restrict`
import all Kallenberg.Internal.Semimartingales.JointPast
import Kallenberg.PointProcesses.PoissonIntegralChecks
import Kallenberg.Internal.PointProcesses.MarkedSymmetryChecks
import Kallenberg.Internal.LevyProcesses.SigmaFields
import Kallenberg.Internal.Discounted.PointCompensator

/-! # Auxiliary results: Both compensators in the joint filtration

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialConstruction`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.Semimartingales

namespace CoxCompensation

/-! ### General lemmas -/

/-- A stopping time for a filtration is a stopping time for any larger filtration. -/
private lemma isStoppingTime_mono {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 𝓖 : Filtration ℝ≥0 m}
    (hle : ∀ t, 𝓕 t ≤ 𝓖 t) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStoppingTime 𝓖 τ :=
  fun t => hle t _ (hτ t)

/-- An increasing process for a filtration remains one for any larger filtration. -/
private lemma isIncreasingProcess_mono {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 𝓖 : Filtration ℝ≥0 m}
    (hle : ∀ t, 𝓕 t ≤ 𝓖 t) {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) :
    IsIncreasingProcess 𝓖 A where
  adapted t := (hA.adapted t).mono (hle t) le_rfl
  zero := hA.zero
  mono := hA.mono
  isRightContinuous := hA.isRightContinuous

/-- Local integrability of the limit is preserved by passing to a larger filtration. -/
private lemma hasLocallyIntegrableLimit_mono {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 𝓖 : Filtration ℝ≥0 m} (hle : ∀ t, 𝓕 t ≤ 𝓖 t) {A : ℝ≥0 → Ω → ℝ}
    (hA : HasLocallyIntegrableLimit 𝓕 P A) : HasLocallyIntegrableLimit 𝓖 P A := by
  obtain ⟨τ, hτ, hint⟩ := hA
  have hτ' : IsLocalizingSequence 𝓖 τ P :=
    { isStoppingTime := fun n => isStoppingTime_mono hle (hτ.isStoppingTime n)
      tendsto_top := hτ.tendsto_top
      mono := hτ.mono }
  exact ⟨τ, hτ', hint⟩

/-- Strong predictability is preserved by passing to a larger filtration. -/
private lemma isStronglyPredictable_mono {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 𝓖 : Filtration ℝ≥0 m} (hle : ∀ t, 𝓕 t ≤ 𝓖 t) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsStronglyPredictable 𝓕 A) : IsStronglyPredictable 𝓖 A :=
  hA.mono (Kallenberg.Internal.LevyProcesses.predictable_mono_of_le hle)

/-- A martingale for a filtration is a martingale for a standard extension, provided it is
strongly adapted to the extension. -/
private lemma martingale_of_isStandardExtension {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 𝓗 : Filtration ℝ≥0 m} {Y : ℝ≥0 → Ω → ℝ}
    (hstd : IsStandardExtension 𝓕 𝓗 P) (hY : Martingale Y 𝓕 P)
    (hYH : StronglyAdapted 𝓗 Y) : Martingale Y 𝓗 P := by
  refine ⟨hYH, fun s t hst => ?_⟩
  have hξ : StronglyMeasurable[⨆ u, (𝓕 u : MeasurableSpace Ω)] (Y t) :=
    (hY.stronglyAdapted t).mono (le_iSup (fun u : ℝ≥0 ↦ (𝓕 u : MeasurableSpace Ω)) t)
  exact ((Kallenberg.Internal.BrownianCalculus.isStandardExtension_iff_condExp hstd.le).1 hstd
    (Y t) hξ (hY.integrable t) s).trans (hY.condExp_ae_eq hst)

/-- Stopping a right-continuous path at a random time preserves right-continuity. -/
private lemma isRightContinuous_stoppedProcess {x : ℝ≥0 → ℝ} (hx : IsRightContinuous x)
    (τ : WithTop ℝ≥0) :
    IsRightContinuous fun t : ℝ≥0 => x (min (t : WithTop ℝ≥0) τ).untopA := by
  simpa only [stoppedProcess] using
    (Kallenberg.Internal.StochasticCalculus.isRightContinuous_stoppedProcess
      (M := fun t (_ : Unit) => x t) (ω := ()) hx (fun _ => τ))

/-- A stopping time for a filtration is measurable for any σ-field containing all stages. -/
private lemma measurable_of_isStoppingTime_le {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    {m0 : MeasurableSpace Ω} (hle : ∀ t : ℝ≥0, 𝓕 t ≤ m0) : Measurable[m0] τ := by
  apply measurable_of_Iic
  intro x
  rcases x with _ | t
  · change MeasurableSet[m0] (τ ⁻¹' Set.Iic (⊤ : WithTop ℝ≥0))
    have hIic : τ ⁻¹' Set.Iic (⊤ : WithTop ℝ≥0) = Set.univ := by
      ext ω
      simp
    rw [hIic]
    exact MeasurableSet.univ
  · exact hle t _ (hτ t)

/-- A local martingale for a filtration remains a local martingale for a larger filtration `𝓖`
when the latter is sandwiched between the filtration and the right-continuous continuation of a
standard extension `𝓙`. -/
private lemma isLocalMartingale_of_isStandardExtension {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 𝓙 𝓖 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}
    (hstd : IsStandardExtension 𝓕 𝓙 P) (hJG : ∀ t, 𝓖 t ≤ 𝓙.rightCont t)
    (hFleG : ∀ t, 𝓕 t ≤ 𝓖 t) (hM : IsLocalMartingale 𝓕 P M)
    (hMrc : ∀ ω, IsRightContinuous fun t ↦ M t ω) (hMadaptG : Adapted 𝓖 M) :
    IsLocalMartingale 𝓖 P M := by
  obtain ⟨τ, hτ, hMart⟩ := hM.exists_localizing
  have hτG : IsLocalizingSequence 𝓖 τ P :=
    { isStoppingTime := fun n => isStoppingTime_mono hFleG (hτ.isStoppingTime n)
      tendsto_top := hτ.tendsto_top
      mono := hτ.mono }
  refine ⟨fun t => (hMadaptG t).stronglyMeasurable, ⟨τ, hτG, fun n => ?_⟩⟩
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => stoppedProcess M (τ n) t ω - M 0 ω
  have hY_mart_J : Martingale Y 𝓙 P := by
    have hY_sa_J : StronglyAdapted 𝓙 Y := by
      intro t
      exact ((hMart n).stronglyAdapted t).mono (hstd.le t)
    exact martingale_of_isStandardExtension hstd (hMart n) hY_sa_J
  have hY_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t => Y t ω := by
    refine ae_of_all _ fun ω => ?_
    have h1 : IsRightContinuous fun t => stoppedProcess M (τ n) t ω :=
      isRightContinuous_stoppedProcess (hMrc ω) (τ n ω)
    exact h1.sub IsRightContinuous.const
  have hY_mart_Jrc : Martingale Y 𝓙.rightCont P := BrownianClock.martingale_rightCont hY_mart_J hY_rc
  have hstop_sa_G : StronglyAdapted 𝓖 (stoppedProcess M (τ n)) :=
    Kallenberg.Internal.Compensator.node_stronglyAdapted_stoppedProcess_of_rightContinuous hMadaptG hMrc
      (hτG.isStoppingTime n)
  have hconst_sa_G : StronglyAdapted 𝓖 (fun _ : ℝ≥0 => M 0) := by
    intro t
    exact (hMadaptG 0).stronglyMeasurable.mono (𝓖.mono (bot_le : (0 : ℝ≥0) ≤ t))
  have hY_sa_G : StronglyAdapted 𝓖 Y := hstop_sa_G.sub hconst_sa_G
  exact BrownianClock.martingale_mono hY_mart_Jrc hJG hY_sa_G

/-- The σ-field generated by all the stages of a filtration. -/
@[instance_reducible]
private def fullPast {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m) : MeasurableSpace Ω :=
  ⨆ s, 𝓕 s

/-- The σ-field generated by all the stages of a filtration and by a measurable random continuous
path. -/
@[instance_reducible]
private def brownianPast {Ω : Type*} {m : MeasurableSpace Ω} (𝓕 : Filtration ℝ≥0 m)
    (W : Ω → C(ℝ≥0, ℝ)) : MeasurableSpace Ω :=
  fullPast 𝓕 ⊔ MeasurableSpace.comap W inferInstance

/-- [kallenberg2021], Lemma 16.21 (iii): `ξ` and the Cox process `ζ` have the same `𝓖`-compensator
`η`. -/
theorem both {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 𝓖 : Filtration ℝ≥0 m}
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {M V B : ℝ≥0 → Ω → ℝ}
    {ξ η ζ : Ω → Measure (ℝ≥0 × S)} (h : IsCoxBrownianConstruction 𝓕 𝓖 P M V ξ η ζ B) :
    IsCompensatorMeasure 𝓖 P ξ η ∧ IsCompensatorMeasure 𝓖 P ζ η := by
  have hprob : HasLaw (B 0) (gaussianReal 0 0) P :=
    h.isBrownianReal.toIsPreBrownianReal.hasLaw_eval 0
  have hprobMap : IsProbabilityMeasure (P.map (B 0)) := by
    rw [hprob.map_eq]
    infer_instance
  have hprobP : IsProbabilityMeasure P := Measure.isProbabilityMeasure_of_map (μ := P) hprob.aemeasurable
  let N : ℝ≥0 → Ω → ℝ := clockedProcess B V
  let 𝓙 : Filtration ℝ≥0 m :=
    { seq := fun t => jointPast 𝓕 ζ N t
      mono' := fun s t hst => BrownianClock.jointPast_mono ζ N hst
      le' := fun t => (h.jointPast_le t).trans (𝓖.le t) }
  have hFleJ : ∀ t, 𝓕 t ≤ 𝓙 t := fun t => le_sup_left.trans le_sup_left
  have hstd : IsStandardExtension 𝓕 𝓙 P :=
    { le := hFleJ
      condIndepField := fun t => JointPast.raw h t }
  have hFleG : ∀ t, 𝓕 t ≤ 𝓖 t := fun t => (hFleJ t).trans (h.jointPast_le t)
  have hJG : ∀ t, 𝓖 t ≤ 𝓙.rightCont t := by
    intro s
    rw [Filtration.rightCont_eq]
    exact le_iInf₂ fun t ht => h.le_jointPast s t ht
  have hη_adapt_F : IsAdaptedMeasure 𝓕 η := fun B hB hb =>
    (h.isCompensatorMeasure.isCompensator B hB hb).isIncreasingProcess.adapted
  have hη_adapt_J : IsAdaptedMeasure 𝓙 η := fun B hB hb t =>
    (hη_adapt_F B hB hb t).mono (hFleJ t) le_rfl
  have hη_adapt_G : IsAdaptedMeasure 𝓖 η := fun B hB hb t =>
    (hη_adapt_F B hB hb t).mono (hFleG t) le_rfl
  have hξ_adapt_F : IsAdaptedMeasure 𝓕 ξ :=
    Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure h.isCompensatorMeasure
  have hζ_adapt_J : IsAdaptedMeasure 𝓙 ζ := by
    intro B hB hb t
    have hres : Measurable (fun ρ : Measure (ℝ≥0 × S) ↦
        ρ.restrict (Set.Iic t ×ˢ Set.univ)) :=
      Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ)
    have hC : MeasurableSet (Set.Ioc 0 t ×ˢ B) := measurableSet_Ioc.prod hB
    have hmeas : Measurable fun ρ : Measure (ℝ≥0 × S) =>
        (ρ (Set.Ioc 0 t ×ˢ B)).toReal :=
      (Measure.measurable_coe hC).ennreal_toReal
    have heq : markProcess ζ B t = fun ω =>
        ((ζ ω).restrict (Set.Iic t ×ˢ Set.univ) (Set.Ioc 0 t ×ˢ B)).toReal := by
      funext ω
      unfold markProcess
      congr 1
      rw [Measure.restrict_apply hC]
      congr 1
      refine (Set.inter_eq_left.mpr ?_).symm
      intro p hp
      exact ⟨hp.1.2, trivial⟩
    rw [heq]
    have htime : timePast ζ t ≤ 𝓙 t := by
      change timePast ζ t ≤ jointPast 𝓕 ζ N t
      exact le_sup_right.trans le_sup_left
    exact (hmeas.comp (comap_measurable (fun ω ↦ (ζ ω).restrict (Set.Iic t ×ˢ Set.univ)))).mono htime le_rfl
  have hζ_adapt_G : IsAdaptedMeasure 𝓖 ζ := fun B hB hb t =>
    (hζ_adapt_J B hB hb t).mono (h.jointPast_le t) le_rfl
  have hxi_comp : IsCompensatorMeasure 𝓖 P ξ η := by
    refine ⟨h.isCompensatorMeasure.source, h.isCompensatorMeasure.isMarkedRandomMeasure,
      fun B hB hb => ?_⟩
    have hc := h.isCompensatorMeasure.isCompensator B hB hb
    have hξ_inc_F := Kallenberg.isIncreasingProcess_markProcess h.isCompensatorMeasure.source
      hξ_adapt_F hB hb
    have hη_inc_G := isIncreasingProcess_mono hFleG hc.isIncreasingProcess
    have hη_int_G := hasLocallyIntegrableLimit_mono hFleG hc.hasLocallyIntegrableLimit
    have hη_pred_G := isStronglyPredictable_mono hFleG hc.isPredictable
    let Mdiff : ℝ≥0 → Ω → ℝ := fun t ω => markProcess ξ B t ω - markProcess η B t ω
    have hMdiff_adapt_F : Adapted 𝓕 Mdiff :=
      (hξ_adapt_F B hB hb).sub hc.isIncreasingProcess.adapted
    have hMdiff_adapt_G : Adapted 𝓖 Mdiff := fun t => (hMdiff_adapt_F t).mono (hFleG t) le_rfl
    have hMdiff_rc : ∀ ω, IsRightContinuous fun t => Mdiff t ω := fun ω =>
      (hξ_inc_F.isRightContinuous ω).sub (hc.isIncreasingProcess.isRightContinuous ω)
    refine
      { isIncreasingProcess := hη_inc_G
        hasLocallyIntegrableLimit := hη_int_G
        isPredictable := hη_pred_G
        isLocalMartingale := isLocalMartingale_of_isStandardExtension hstd hJG hFleG
          hc.isLocalMartingale hMdiff_rc hMdiff_adapt_G
        isRightContinuous := ae_of_all _ hξ_inc_F.isRightContinuous }
  -- measurable continuous version of the Brownian path
  obtain ⟨W, hWm, hW⟩ := JointPast.exists_measurable_path h.isBrownianReal.aemeasurable h.isBrownianReal.cont
  have hFF : fullPast 𝓕 ≤ brownianPast 𝓕 W := le_sup_left
  have hWF : MeasurableSpace.comap W inferInstance ≤ brownianPast 𝓕 W := le_sup_right
  have ha : brownianPast 𝓕 W ≤ m := sup_le (iSup_le fun s => 𝓕.le s) hWm.comap_le
  have hind : Indep (MeasurableSpace.comap ζ inferInstance ⊔ fullPast 𝓕)
      (MeasurableSpace.comap W inferInstance) P :=
    JointPast.indep_comap_path hW h.indep
  have hηF : MeasurableSpace.comap η inferInstance ≤ fullPast 𝓕 := by
    refine measurable_iff_comap_le.1 (JointPast.measurable_of_restrict fun n => ?_)
    exact (JointPast.measurable_restrict h n).mono
      (le_iSup (fun s : ℝ≥0 => (𝓕 s : MeasurableSpace Ω)) (n : ℝ≥0)) le_rfl
  have hηa : Measurable[brownianPast 𝓕 W] η := measurable_iff_comap_le.2 (hηF.trans hFF)
  let K : Ω → Measure (Measure (ℝ≥0 × S)) := fun ω => poissonKernel (ℝ≥0 × S) (η ω)
  have hKa : Measurable[brownianPast 𝓕 W] K := (Kernel.measurable (poissonKernel (ℝ≥0 × S))).comp hηa
  have hκ := (Kallenberg.isPoissonKernel_poissonKernel (S := ℝ≥0 × S)).1
  have hmarkov : IsMarkovKernel (poissonKernel (ℝ≥0 × S)) := hκ.isMarkovKernel
  have hs : ∀ᵐ ω ∂P, IsProbabilityMeasure (K ω) ∧ IsRandomMeasure id (K ω) ∧
      HasIndepMarkedMasses id (K ω) ∧ (K ω).bind id = η ω := by
    refine ae_of_all _ fun ω => ?_
    have hfin : (η ω).IsBoundedlyFinite :=
      h.isCompensatorMeasure.isMarkedRandomMeasure.isBoundedlyFinite ω
    have hPois : IsPoissonProcess (fun μ : Measure (ℝ≥0 × S) => μ) (η ω) (K ω) :=
      hκ.isPoissonProcess (η ω) hfin
    refine ⟨inferInstance, ?_, ?_, ?_⟩
    · exact ⟨measurable_id, Kallenberg.ae_isBoundedlyFinite_of_isPoissonProcess hPois⟩
    · exact Kallenberg.Internal.PointProcesses.hasIndepMarkedMasses_of_isPoissonProcess hPois
    · ext C hC
      rw [Measure.bind_apply hC measurable_id.aemeasurable]
      change (∫⁻ μ, μ C ∂poissonKernel (ℝ≥0 × S) (η ω)) = η ω C
      exact Kallenberg.Internal.PointProcesses.lintegral_apply_of_isPoissonProcess hPois hC
  have hV : StronglyAdapted 𝓕 V :=
    Kallenberg.stronglyAdapted_of_isCovariation h.isContinuousLocalMartingale.stronglyAdapted
      h.isContinuousLocalMartingale.stronglyAdapted h.isCovariation
  have hp : ∀ s D, MeasurableSet[𝓙 s] D →
      ∃ E, MeasurableSet[brownianPast 𝓕 W ⊔ timePast ζ s] E ∧ D =ᵐ[P] E := by
    intro s D hD
    have hsub : (𝓙 s : MeasurableSpace Ω) ≤
        @eventuallyMeasurableSpace Ω (brownianPast 𝓕 W ⊔ timePast ζ s) (ae P) inferInstance := by
      change jointPast 𝓕 ζ N s ≤ _
      refine sup_le (sup_le ?_ ?_) ?_
      · exact ((((le_iSup (fun u : ℝ≥0 => (𝓕 u : MeasurableSpace Ω)) s).trans hFF).trans
          le_sup_left).trans le_eventuallyMeasurableSpace)
      · exact le_sup_right.trans le_eventuallyMeasurableSpace
      · refine iSup₂_le fun u hu => ?_
        have hVa : Measurable[brownianPast 𝓕 W ⊔ timePast ζ s] fun ω => (V u ω).toNNReal := by
          have h1 : Measurable[𝓕 u] (V u) := (hV u).measurable
          have h2 : Measurable[fullPast 𝓕] (V u) :=
            h1.mono (le_iSup (fun w : ℝ≥0 => (𝓕 w : MeasurableSpace Ω)) u) le_rfl
          have h3 : Measurable[brownianPast 𝓕 W ⊔ timePast ζ s] (V u) :=
            h2.mono (hFF.trans le_sup_left) le_rfl
          exact h3.real_toNNReal
        have hWa : Measurable[brownianPast 𝓕 W ⊔ timePast ζ s] W :=
          measurable_iff_comap_le.2 (hWF.trans le_sup_left)
        have hNmeas : Measurable[brownianPast 𝓕 W ⊔ timePast ζ s] fun ω => W ω ((V u ω).toNNReal) :=
          Kallenberg.Internal.FunctionalConvergence.measurable_eval_path hWa hVa
        have hNae : (fun ω => N u ω) =ᵐ[P] fun ω => W ω ((V u ω).toNNReal) := by
          filter_upwards [hW] with ω hω
          change B (V u ω).toNNReal ω = W ω ((V u ω).toNNReal)
          exact hω _
        have hev : EventuallyMeasurable (brownianPast 𝓕 W ⊔ timePast ζ s) (ae P) (fun ω => N u ω) :=
          hNmeas.eventuallyMeasurable_of_eventuallyEq hNae
        exact measurable_iff_comap_le.1 hev
    obtain ⟨E, hE, hDeq⟩ := hsub D hD
    exact ⟨E, hE, hDeq⟩
  have hKm : Measurable K := hKa.mono ha le_rfl
  have hl : ∀ D, MeasurableSet[brownianPast 𝓕 W] D → (P.restrict D).map ζ = (P.restrict D).bind K := by
    intro D hD
    have hDm : MeasurableSet D := ha D hD
    refine Measure.ext fun E hE => ?_
    have hHm : MeasurableSet (ζ ⁻¹' E) := h.isCoxProcess.measurable hE
    let XE : Ω → ℝ := (ζ ⁻¹' E).indicator fun _ => (1 : ℝ)
    have hXE_sm : StronglyMeasurable[MeasurableSpace.comap ζ inferInstance ⊔ fullPast 𝓕] XE := by
      have hmeas : Measurable[MeasurableSpace.comap ζ inferInstance] XE :=
        measurable_const.indicator (comap_measurable ζ hE)
      exact (hmeas.mono (le_sup_left : MeasurableSpace.comap ζ inferInstance ≤
        MeasurableSpace.comap ζ inferInstance ⊔ fullPast 𝓕) le_rfl).stronglyMeasurable
    have hXE_int : Integrable XE P :=
      Kallenberg.Internal.Conditioning.integrable_indicator_one hHm
    have hAle : (MeasurableSpace.comap ζ inferInstance ⊔ fullPast 𝓕 : MeasurableSpace Ω) ≤ m :=
      sup_le h.isCoxProcess.measurable.comap_le (iSup_le fun s => 𝓕.le s)
    have hBle : MeasurableSpace.comap W inferInstance ≤ m := hWm.comap_le
    have hcond : MeasureTheory.condExp (fullPast 𝓕 ⊔ MeasurableSpace.comap W inferInstance) P XE
        =ᵐ[P] MeasureTheory.condExp (fullPast 𝓕) P XE :=
      Kallenberg.Internal.BrownianCalculus.condExp_sup_of_indep
        (𝓗 := fullPast 𝓕) (𝓐 := MeasurableSpace.comap ζ inferInstance ⊔ fullPast 𝓕)
        (𝓑 := MeasurableSpace.comap W inferInstance) le_sup_right hAle hBle hind hXE_sm hXE_int
    have hcox := JointPast.coxLaw h E hE
    have hcondK : MeasureTheory.condExp (brownianPast 𝓕 W) P XE =ᵐ[P] fun ω => (K ω E).toReal := by
      change MeasureTheory.condExp (fullPast 𝓕 ⊔ MeasurableSpace.comap W inferInstance) P XE =ᵐ[P] _
      exact hcond.trans hcox
    have h1 : ∫ ω in D, XE ω ∂P = ∫ ω in D, (K ω E).toReal ∂P := by
      calc
        ∫ ω in D, XE ω ∂P = ∫ ω in D, MeasureTheory.condExp (brownianPast 𝓕 W) P XE ω ∂P :=
          (MeasureTheory.setIntegral_condExp ha hXE_int hD).symm
        _ = ∫ ω in D, (K ω E).toReal ∂P := by
          refine MeasureTheory.setIntegral_congr_ae hDm ?_
          exact hcondK.mono fun ω hω _ => hω
    have hleft : ENNReal.ofReal (∫ ω in D, XE ω ∂P) = P (D ∩ ζ ⁻¹' E) := by
      have hX : ∫ ω in D, XE ω ∂P = (P (D ∩ ζ ⁻¹' E)).toReal := by
        change ∫ ω in D, (ζ ⁻¹' E).indicator (fun _ => (1 : ℝ)) ω ∂P = _
        rw [MeasureTheory.setIntegral_indicator hHm, MeasureTheory.setIntegral_const,
          smul_eq_mul, mul_one]
        rfl
      rw [hX]
      exact ENNReal.ofReal_toReal (measure_ne_top P _)
    have hK_ofReal : ENNReal.ofReal (∫ ω in D, (K ω E).toReal ∂P) =
        ∫⁻ ω in D, K ω E ∂P := by
      have hintK : IntegrableOn (fun ω => (K ω E).toReal) D P := by
        refine Integrable.of_bound ?_ 1 ?_
        · have hKE : Measurable fun ω => (K ω E).toReal :=
            ((((poissonKernel (ℝ≥0 × S)).measurable_coe hE).comp hηa).ennreal_toReal).mono ha le_rfl
          exact hKE.aestronglyMeasurable
        · refine ae_of_all _ fun ω => ?_
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
          exact measureReal_le_one
      have hnn : 0 ≤ᵐ[P.restrict D] fun ω => (K ω E).toReal :=
        ae_of_all _ fun ω => ENNReal.toReal_nonneg
      have h := MeasureTheory.ofReal_integral_eq_lintegral_ofReal (μ := P.restrict D) hintK hnn
      calc
        ENNReal.ofReal (∫ ω in D, (K ω E).toReal ∂P)
            = ∫⁻ ω in D, ENNReal.ofReal ((K ω E).toReal) ∂P := h
        _ = ∫⁻ ω in D, K ω E ∂P := by
          refine setLIntegral_congr_fun hDm ?_
          intro ω _
          exact ENNReal.ofReal_toReal (measure_ne_top (K ω) E)
    have hXK : P (D ∩ ζ ⁻¹' E) = ∫⁻ ω in D, K ω E ∂P := by
      have hof : ENNReal.ofReal (∫ ω in D, XE ω ∂P) =
          ENNReal.ofReal (∫ ω in D, (K ω E).toReal ∂P) := by rw [h1]
      rwa [hleft, hK_ofReal] at hof
    calc
      ((P.restrict D).map ζ) E = P.restrict D (ζ ⁻¹' E) :=
        Measure.map_apply h.isCoxProcess.measurable hE
      _ = P (ζ ⁻¹' E ∩ D) := Measure.restrict_apply hHm
      _ = P (D ∩ ζ ⁻¹' E) := by rw [Set.inter_comm]
      _ = ∫⁻ ω in D, K ω E ∂P := hXK
      _ = (P.restrict D).bind K E := by
        rw [Measure.bind_apply hE hKm.aemeasurable]
  have hzeta_comp : IsCompensatorMeasure 𝓖 P ζ η := by
    refine ⟨h.isMarkedRandomMeasure, h.isCompensatorMeasure.isMarkedRandomMeasure,
      fun B hB hb => ?_⟩
    have hc := h.isCompensatorMeasure.isCompensator B hB hb
    have hη_inc_G := isIncreasingProcess_mono hFleG hc.isIncreasingProcess
    have hη_int_G := hasLocallyIntegrableLimit_mono hFleG hc.hasLocallyIntegrableLimit
    have hη_pred_G := isStronglyPredictable_mono hFleG hc.isPredictable
    have hζ_inc_J := Kallenberg.isIncreasingProcess_markProcess h.isMarkedRandomMeasure
      hζ_adapt_J hB hb
    have hMdiff_adapt_G : Adapted 𝓖 (fun t ω => markProcess ζ B t ω - markProcess η B t ω) :=
      (hζ_adapt_G B hB hb).sub (hη_adapt_G B hB hb)
    have hMdiff_rc : ∀ ω, IsRightContinuous fun t =>
        (fun t ω => markProcess ζ B t ω - markProcess η B t ω) t ω := fun ω =>
      (hζ_inc_J.isRightContinuous ω).sub (hc.isIncreasingProcess.isRightContinuous ω)
    obtain ⟨τ, hτ, hτint⟩ := hc.hasLocallyIntegrableLimit
    have hτG : IsLocalizingSequence 𝓖 τ P :=
      { isStoppingTime := fun n => isStoppingTime_mono hFleG (hτ.isStoppingTime n)
        tendsto_top := hτ.tendsto_top
        mono := hτ.mono }
    have hJmart (n : ℕ) : Martingale
        (stoppedProcess (fun t ω => markProcess ζ B t ω - markProcess η B t ω) (τ n)) 𝓙 P := by
      have hρJ : IsStoppingTime 𝓙 (τ n) := isStoppingTime_mono hFleJ (hτ.isStoppingTime n)
      have hρa : Measurable[brownianPast 𝓕 W] (τ n) :=
        measurable_of_isStoppingTime_le (hτ.isStoppingTime n)
          (fun t => (le_iSup (fun s : ℝ≥0 => (𝓕 s : MeasurableSpace Ω)) t).trans hFF)
      exact Kallenberg.Internal.Semimartingales.DirectedCounts.stopped
        h.isMarkedRandomMeasure h.isCompensatorMeasure.isMarkedRandomMeasure
        hζ_adapt_J hη_adapt_J ha hηa hp hKa hl hs hB hb hρJ hρa (hτint n)
    have hJmart_rc (n : ℕ) : Martingale
        (stoppedProcess (fun t ω => markProcess ζ B t ω - markProcess η B t ω) (τ n)) 𝓙.rightCont P := by
      refine BrownianClock.martingale_rightCont (hJmart n) ?_
      refine ae_of_all _ fun ω => ?_
      exact isRightContinuous_stoppedProcess (hMdiff_rc ω) (τ n ω)
    have hMartG (n : ℕ) : Martingale
        (stoppedProcess (fun t ω => markProcess ζ B t ω - markProcess η B t ω) (τ n)) 𝓖 P := by
      have hstop_sa_G : StronglyAdapted 𝓖
          (stoppedProcess (fun t ω => markProcess ζ B t ω - markProcess η B t ω) (τ n)) :=
        Kallenberg.Internal.Compensator.node_stronglyAdapted_stoppedProcess_of_rightContinuous hMdiff_adapt_G hMdiff_rc
          (hτG.isStoppingTime n)
      exact BrownianClock.martingale_mono (hJmart_rc n) hJG hstop_sa_G
    have hM0 : ∀ ω, (fun t ω => markProcess ζ B t ω - markProcess η B t ω) 0 ω = 0 := by
      intro ω
      simp [markProcess]
    have hMdiff_lm_G : IsLocalMartingale 𝓖 P
        (fun t ω => markProcess ζ B t ω - markProcess η B t ω) :=
      ⟨fun t => (hMdiff_adapt_G t).stronglyMeasurable, ⟨τ, hτG, fun n => by
        simpa [hM0] using hMartG n⟩⟩
    exact
      { isIncreasingProcess := hη_inc_G
        hasLocallyIntegrableLimit := hη_int_G
        isPredictable := hη_pred_G
        isLocalMartingale := hMdiff_lm_G
        isRightContinuous := ae_of_all _ hζ_inc_J.isRightContinuous }
  exact ⟨hxi_comp, hzeta_comp⟩

end CoxCompensation

/-- [kallenberg2021], Lemma 16.21 (iii): `ξ` and the Cox process `ζ` have the same `𝓖`-compensator
`η`. -/
theorem IsCoxBrownianConstruction_isCompensatorMeasure_and_cox {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 𝓖 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {M V B : ℝ≥0 → Ω → ℝ} {ξ η ζ : Ω → Measure (ℝ≥0 × S)}
    (h : IsCoxBrownianConstruction 𝓕 𝓖 P M V ξ η ζ B) :
    IsCompensatorMeasure 𝓖 P ξ η ∧ IsCompensatorMeasure 𝓖 P ζ η :=
  CoxCompensation.both h

end Kallenberg.Internal.Semimartingales
