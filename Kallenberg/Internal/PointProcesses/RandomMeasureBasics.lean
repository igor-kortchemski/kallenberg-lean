/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.DissectingRing
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.LaplaceUniqueness
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.VoidProbabilityUniqueness
public import Kallenberg.Internal.PointProcesses.SimplePointMeasureVersion
public import Kallenberg.Internal.PointProcesses.KernelTransformExistence
public import Kallenberg.Internal.PointProcesses.CoxProcessExtensions
public import Kallenberg.Internal.PointProcesses.ConditionalLaplaceTransforms
public import Kallenberg.Internal.PointProcesses.LaplaceFunctionalUniqueness
public import Kallenberg.Internal.PointProcesses.CoxProcessIntegrability
public import Kallenberg.Internal.PointProcesses.CoxThinningUniqueness
public import Kallenberg.Internal.PointProcesses.KernelTransformChecks
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Kallenberg.Internal.PointProcesses.CoxCountCharacterization
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence

/-! Basic invariance and composition facts for random measures, thinnings, and Cox processes,
together with their void probabilities. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

/-! ### Basic measurability and scaling helpers -/

private lemma expNeg_top_mul_eq_indicator (x : ℝ≥0∞) :
    ENNReal.expNeg (∞ * x) = if x = 0 then (1 : ℝ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [ENNReal.expNeg]
  · rw [ENNReal.top_mul hx, ENNReal.expNeg_top]
    simp [hx]

/-- A scalar multiple `c • μ` of a boundedly finite measure by a finite scalar `c ≠ ∞` is boundedly
finite. -/
lemma isBoundedlyFinite_smul {S : Type*} [MeasurableSpace S] [Bornology S]
    (c : ℝ≥0∞) (hc : c ≠ ∞) {μ : Measure S} (hμ : μ.IsBoundedlyFinite) :
    (c • μ).IsBoundedlyFinite := by
  refine ⟨fun B hB => ?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) (hμ.measure_lt_top_of_isBounded hB)

private lemma inv_smul_smul_measure {S : Type*} [MeasurableSpace S] {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hct : c ≠ ∞) (μ : Measure S) :
    c⁻¹ • (c • μ) = μ := by
  ext B hB
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hct, one_mul]

/-- Scaling both random measures by a nonzero finite scalar preserves and reflects identity in
distribution. -/
lemma identDistrib_smul_measure_iff {Ω Ω' S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace S] {P : Measure Ω} {P' : Measure Ω'} {ξ : Ω → Measure S} {η : Ω' → Measure S}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) :
    IdentDistrib (fun ω => c • ξ ω) (fun ω' => c • η ω') P P' ↔ IdentDistrib ξ η P P' := by
  constructor
  · intro h
    have hcomp := h.comp (measurable_smul_measure c⁻¹)
    simpa only [Function.comp_def, inv_smul_smul_measure hc0 hct] using hcomp
  · intro h
    exact h.comp (measurable_smul_measure c)

/-- Two random variables on probability spaces are identically distributed iff their pullbacks to a
product are identically distributed. -/
lemma identDistrib_prod_fst_snd_iff {Ω₁ Ω₂ S : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace S]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {f : Ω₁ → S} {g : Ω₂ → S} (hf : Measurable f) (hg : Measurable g) :
    IdentDistrib (fun z : Ω₁ × Ω₂ => f z.1) (fun z => g z.2) (P₁.prod P₂) (P₁.prod P₂) ↔
      IdentDistrib f g P₁ P₂ := by
  have h1 : (P₁.prod P₂).map (fun z : Ω₁ × Ω₂ => f z.1) = P₁.map f := by
    rw [show (fun z : Ω₁ × Ω₂ => f z.1) = f ∘ Prod.fst from rfl,
      ← Measure.map_map hf measurable_fst, measurePreserving_fst.map_eq]
  have h2 : (P₁.prod P₂).map (fun z : Ω₁ × Ω₂ => g z.2) = P₂.map g := by
    rw [show (fun z : Ω₁ × Ω₂ => g z.2) = g ∘ Prod.snd from rfl,
      ← Measure.map_map hg measurable_snd, measurePreserving_snd.map_eq]
  constructor
  · intro h
    exact ⟨hf.aemeasurable, hg.aemeasurable, by rw [← h1, ← h2, h.map_eq]⟩
  · intro h
    refine ⟨(hf.comp measurable_fst).aemeasurable, (hg.comp measurable_snd).aemeasurable, ?_⟩
    rw [h1, h2, h.map_eq]

private lemma hasCondDistrib_comp_measurePreserving {Ω Ω' 𝓧 𝓨 : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]
    {P : Measure Ω} {P' : Measure Ω'} {π : Ω' → Ω} (hπ : MeasurePreserving π P' P)
    {Y : Ω → 𝓨} {X : Ω → 𝓧} {κ : Kernel 𝓧 𝓨} (h : HasCondDistrib Y X κ P) :
    HasCondDistrib (Y ∘ π) (X ∘ π) κ P' := by
  have hpair' : AEMeasurable (fun ω => (X ω, Y ω)) (Measure.map π P') := by
    rw [hπ.map_eq]; exact h.aemeasurable
  refine ⟨hpair'.comp_aemeasurable hπ.measurable.aemeasurable, ?_⟩
  change P'.map (fun ω => (X (π ω), Y (π ω))) = (P'.map (X ∘ π)) ⊗ₘ κ
  have hmapX : P'.map (X ∘ π) = P.map X := by
    have hX' : AEMeasurable X (Measure.map π P') := by
      rw [hπ.map_eq]; exact h.aemeasurable_fst
    have hh := AEMeasurable.map_map_of_aemeasurable hX' hπ.measurable.aemeasurable
    rw [hπ.map_eq] at hh
    exact hh.symm
  have hmapPair : P'.map (fun ω => (X (π ω), Y (π ω))) = P.map (fun ω => (X ω, Y ω)) := by
    have hpair' : AEMeasurable (fun ω => (X ω, Y ω)) (Measure.map π P') := by
      rw [hπ.map_eq]; exact h.aemeasurable
    have hh := AEMeasurable.map_map_of_aemeasurable hpair' hπ.measurable.aemeasurable
    rw [hπ.map_eq] at hh
    simpa only [Function.comp_def] using hh.symm
  rw [hmapPair, hmapX]
  exact h.map_eq

/-- A thinning precomposed with a measure-preserving map remains a thinning. -/
lemma isThinning_comp_measurePreserving {Ω Ω' S : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} [MeasurableSpace S] [Bornology S]
    {P : Measure Ω} {P' : Measure Ω'} {ζ ξ : Ω → Measure S} {p : S → I}
    (h : IsThinning ζ ξ p P) {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) :
    IsThinning (fun ω => ζ (π ω)) (fun ω => ξ (π ω)) p P' := by
  have hsrc : IsPointProcess (fun ω => ξ (π ω)) P' :=
    { measurable := h.source.measurable.comp hπ.measurable
      ae_isBoundedlyFinite := hπ.quasiMeasurePreserving.ae h.source.ae_isBoundedlyFinite
      ae_isPointMeasure := hπ.quasiMeasurePreserving.ae h.source.ae_isPointMeasure }
  exact { source := hsrc
          measurable_retention := h.measurable_retention
          measurable := h.measurable.comp hπ.measurable
          hasCondDistrib := hasCondDistrib_comp_measurePreserving hπ h.hasCondDistrib }

/-- A Cox process precomposed with a measure-preserving map remains a Cox process. -/
lemma isCoxProcess_comp_measurePreserving {Ω Ω' S : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} [MeasurableSpace S] [Bornology S]
    {P : Measure Ω} {P' : Measure Ω'} {ζ ξ : Ω → Measure S}
    (h : IsCoxProcess ζ ξ P) {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) :
    IsCoxProcess (fun ω => ζ (π ω)) (fun ω => ξ (π ω)) P' :=
  { directing :=
      { measurable := h.directing.measurable.comp hπ.measurable
        ae_isBoundedlyFinite := hπ.quasiMeasurePreserving.ae h.directing.ae_isBoundedlyFinite }
    measurable := h.measurable.comp hπ.measurable
    hasCondDistrib := hasCondDistrib_comp_measurePreserving hπ h.hasCondDistrib }

/-- A point measure which is almost surely dominated by a simple point measure is almost surely a
simple point measure. -/
lemma ae_isSimplePointMeasure_of_ae_le {Ω S : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] {P : Measure Ω} {ζ ξ : Ω → Measure S}
    (hζ : ∀ᵐ ω ∂P, (ζ ω).IsPointMeasure) (hle : ∀ᵐ ω ∂P, ζ ω ≤ ξ ω)
    (hξ : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) :
    ∀ᵐ ω ∂P, (ζ ω).IsSimplePointMeasure := by
  filter_upwards [hζ, hle, hξ] with ω hpt hleω hξs
  refine ⟨hpt, fun s => ?_⟩
  have hle_s : ζ ω {s} ≤ ξ ω {s} := (Measure.le_iff'.mp hleω) {s}
  rcases hξs.2 s with h0 | h1
  · left
    exact le_antisymm (le_trans hle_s (le_of_eq h0)) zero_le
  · obtain ⟨n, hn⟩ := hpt {s} (measurableSet_singleton s) Bornology.isBounded_singleton
    rw [hn] at hle_s
    have hle1 : (n : ℝ≥0∞) ≤ 1 := by simpa [h1] using hle_s
    have hn1 : n ≤ 1 := by exact_mod_cast hle1
    have hn0 : n = 0 ∨ n = 1 := by omega
    rcases hn0 with h | h
    · left; rw [hn, h]; simp
    · right; rw [hn, h]; simp

/-- If the simple versions of two simple point processes are identically distributed, then the
processes are identically distributed. -/
lemma identDistrib_of_simpleVersion_identDistrib {Ω Ω' S : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'}
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {η : Ω' → Measure S}
    (hξ : IsPointProcess ξ P) (hη : IsPointProcess η P')
    (hξs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hηs : ∀ᵐ ω ∂P', (η ω).IsSimplePointMeasure)
    (h : IdentDistrib (fun ω => (ξ ω).simpleVersion) (fun ω => (η ω).simpleVersion) P P') :
    IdentDistrib ξ η P P' := by
  have hmeas : Measurable (Measure.simpleVersion : Measure S → Measure S) :=
    (isPointProcess_simpleVersion (S := S) (P := P)).1
  have hsvξ : (fun ω => (ξ ω).simpleVersion) =ᵐ[P] ξ := by
    filter_upwards [hξ.ae_isPointMeasure, hξs] with ω hpt hsimple
    exact (simpleVersion_spec hpt).2.2.2 hsimple
  have hsvη : (fun ω => (η ω).simpleVersion) =ᵐ[P'] η := by
    filter_upwards [hη.ae_isPointMeasure, hηs] with ω hpt hsimple
    exact (simpleVersion_spec hpt).2.2.2 hsimple
  have h1 : IdentDistrib (fun ω => (ξ ω).simpleVersion) ξ P P :=
    IdentDistrib.of_ae_eq ((hmeas.comp hξ.measurable).aemeasurable) hsvξ
  have h2 : IdentDistrib (fun ω => (η ω).simpleVersion) η P' P' :=
    IdentDistrib.of_ae_eq ((hmeas.comp hη.measurable).aemeasurable) hsvη
  exact h1.symm.trans (h.trans h2)

/-- For a thinning with retention probability `1 - expNeg c`, the probability of voiding a
measurable set `U` is `∫ expNeg (c * ξ U)`. -/
lemma void_probability_isThinning {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
    [LocalizedSpace S] {ζ ξ : Ω → Measure S} {p : S → I} (hζ : IsThinning ζ ξ p P)
    {c : ℝ≥0∞} (hp : ∀ s, (p s : ℝ) = 1 - ENNReal.expNeg c)
    {U : Set S} (hU : MeasurableSet U) :
    P {ω | ζ ω U = 0} = ENNReal.ofReal (∫ ω, ENNReal.expNeg (c * ξ ω U) ∂P) := by
  let fU : S → ℝ≥0∞ := U.indicator (fun _ => ∞)
  have hfm : Measurable fU := measurable_const.indicator hU
  let A : Set Ω := {ω | ζ ω U = 0}
  have hA : MeasurableSet A := by
    have hm : Measurable fun ω => ζ ω U :=
      (Measure.measurable_coe hU).comp hζ.measurable
    exact hm (measurableSet_singleton 0)
  have hpoint : ∀ ω, ENNReal.expNeg (∫⁻ s, fU s ∂ζ ω) = A.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    rw [lintegral_indicator_const hU ∞]
    rw [expNeg_top_mul_eq_indicator]
    by_cases hω : ζ ω U = 0
    · simp [A, hω]
    · simp [A, hω]
  have hintA : ∫ ω, ENNReal.expNeg (∫⁻ s, fU s ∂ζ ω) ∂P =
      ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂P :=
    integral_congr_ae (Eventually.of_forall hpoint)
  have hAint : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂P = (P A).toReal := by
    rw [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one, measureReal_def]
  have hcond := condExp_expNeg_of_isThinning hζ hfm
  let F : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ s, fU s ∂ζ ω)
  let G : Ω → ℝ := fun ω => ENNReal.expNeg
    (∫⁻ s, ENNReal.negLog (1 - (p s : ℝ) * (1 - ENNReal.expNeg (fU s))) ∂ξ ω)
  have hmcomp : MeasurableSpace.comap ξ inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hζ.source.measurable.comap_le
  have : SigmaFinite (P.trim hmcomp) := by
    have : IsFiniteMeasure (P.trim hmcomp) := isFiniteMeasure_trim hmcomp
    infer_instance
  have hIntCond : ∫ ω, F ω ∂P = ∫ ω, (P[F | MeasurableSpace.comap ξ inferInstance]) ω ∂P :=
    (MeasureTheory.integral_condExp (μ := P) (m := MeasurableSpace.comap ξ inferInstance)
      (m₀ := inferInstance) (f := F) hmcomp).symm
  have hIntRight : ∫ ω, (P[F | MeasurableSpace.comap ξ inferInstance]) ω ∂P =
      ∫ ω, G ω ∂P :=
    integral_congr_ae hcond
  have hGpoint : ∀ ω, G ω = ENNReal.expNeg (c * ξ ω U) := by
    intro ω
    change ENNReal.expNeg
      (∫⁻ s, ENNReal.negLog (1 - (p s : ℝ) * (1 - ENNReal.expNeg (fU s))) ∂ξ ω) =
        ENNReal.expNeg (c * ξ ω U)
    congr 1
    have hg : (fun s => ENNReal.negLog (1 - (p s : ℝ) * (1 - ENNReal.expNeg (fU s))))
        = U.indicator (fun _ => c) := by
      funext s
      by_cases hs : s ∈ U
      · have hfUs : fU s = ∞ := by simp [fU, Set.indicator_of_mem hs]
        rw [hfUs, ENNReal.expNeg_top, sub_zero, mul_one, hp s, sub_sub_cancel,
          Set.indicator_of_mem hs]
        exact (negLog_expNeg_and_expNeg_negLog).1 c
      · have hfUs : fU s = 0 := by simp [fU, Set.indicator_of_notMem hs]
        rw [hfUs, expNeg_zero, sub_self, mul_zero, sub_zero, Set.indicator_of_notMem hs]
        simp [ENNReal.negLog]
    rw [hg, lintegral_indicator_const hU c]
  have hIntFG : ∫ ω, F ω ∂P = ∫ ω, ENNReal.expNeg (c * ξ ω U) ∂P := by
    rw [hIntCond, hIntRight]
    exact integral_congr_ae (Eventually.of_forall hGpoint)
  calc P A = ENNReal.ofReal (P A).toReal := (ENNReal.ofReal_toReal (measure_ne_top P A)).symm
    _ = ENNReal.ofReal (∫ ω, ENNReal.expNeg (c * ξ ω U) ∂P) := by
        rw [← hIntFG]
        congr 1
        rw [← hAint, ← hintA]

/-- Scaling a measure with no atoms on singletons by any scalar preserves that property. -/
lemma nullSingletonClass_smul {S : Type*} [MeasurableSpace S] (c : ℝ≥0∞)
    {μ : Measure S} (h : NullSingletonClass μ) : NullSingletonClass (c • μ) :=
  ⟨fun s => by
    rw [Measure.smul_apply, smul_eq_mul, h.measure_singleton s, mul_zero]⟩

/-- For a Cox process `ζ` directed by `ξ`, the probability that `ζ` voids a measurable set `U` is
`∫ expNeg (ξ U)`. -/
lemma void_probability_isCoxProcess {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ζ ξ : Ω → Measure S} (hζ : IsCoxProcess ζ ξ P) {U : Set S} (hU : MeasurableSet U) :
    P {ω | ζ ω U = 0} = ENNReal.ofReal (∫ ω, ENNReal.expNeg (ξ ω U) ∂P) := by
  let fU : S → ℝ≥0∞ := U.indicator (fun _ => ∞)
  have hfm : Measurable fU := measurable_const.indicator hU
  let A : Set Ω := {ω | ζ ω U = 0}
  have hA : MeasurableSet A := by
    have hm : Measurable fun ω => ζ ω U :=
      (Measure.measurable_coe hU).comp hζ.measurable
    exact hm (measurableSet_singleton 0)
  have hpoint : ∀ ω, ENNReal.expNeg (∫⁻ s, fU s ∂ζ ω) = A.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    rw [lintegral_indicator_const hU ∞, expNeg_top_mul_eq_indicator]
    by_cases hω : ζ ω U = 0
    · simp [A, hω]
    · simp [A, hω]
  have hintA : ∫ ω, ENNReal.expNeg (∫⁻ s, fU s ∂ζ ω) ∂P =
      ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂P :=
    integral_congr_ae (Eventually.of_forall hpoint)
  have hAint : ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω ∂P = (P A).toReal := by
    rw [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one, measureReal_def]
  have hcond := condExp_expNeg_of_isCoxProcess hζ hfm
  let F : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ s, fU s ∂ζ ω)
  let G : Ω → ℝ := fun ω => ENNReal.expNeg
    (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (fU s)) ∂ξ ω)
  have hmcomp : MeasurableSpace.comap ξ inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hζ.directing.measurable.comap_le
  have : SigmaFinite (P.trim hmcomp) := by
    have : IsFiniteMeasure (P.trim hmcomp) := isFiniteMeasure_trim hmcomp
    infer_instance
  have hIntCond : ∫ ω, F ω ∂P = ∫ ω, (P[F | MeasurableSpace.comap ξ inferInstance]) ω ∂P :=
    (MeasureTheory.integral_condExp (μ := P) (m := MeasurableSpace.comap ξ inferInstance)
      (m₀ := inferInstance) (f := F) hmcomp).symm
  have hIntRight : ∫ ω, (P[F | MeasurableSpace.comap ξ inferInstance]) ω ∂P =
      ∫ ω, G ω ∂P :=
    integral_congr_ae hcond
  have hGpoint : ∀ ω, G ω = ENNReal.expNeg (ξ ω U) := by
    intro ω
    change ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (fU s)) ∂ξ ω) =
      ENNReal.expNeg (ξ ω U)
    congr 1
    have hg : (fun s => ENNReal.ofReal (1 - ENNReal.expNeg (fU s))) =
        U.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext s
      by_cases hs : s ∈ U
      · have hfUs : fU s = ∞ := by simp [fU, Set.indicator_of_mem hs]
        rw [hfUs, ENNReal.expNeg_top, sub_zero, Set.indicator_of_mem hs]
        simp
      · have hfUs : fU s = 0 := by simp [fU, Set.indicator_of_notMem hs]
        rw [hfUs, expNeg_zero, sub_self, Set.indicator_of_notMem hs]
        simp
    rw [hg, lintegral_indicator_const hU 1, one_mul]
  have hIntFG : ∫ ω, F ω ∂P = ∫ ω, ENNReal.expNeg (ξ ω U) ∂P := by
    rw [hIntCond, hIntRight]
    exact integral_congr_ae (Eventually.of_forall hGpoint)
  calc P A = ENNReal.ofReal (P A).toReal := (ENNReal.ofReal_toReal (measure_ne_top P A)).symm
    _ = ENNReal.ofReal (∫ ω, ENNReal.expNeg (ξ ω U) ∂P) := by
        rw [← hIntFG]
        congr 1
        rw [← hAint, ← hintA]

/-- For a Poisson process `ξ` with intensity `μ`, `∫ expNeg (c * ξ U)` equals
`expNeg ((1 - expNeg c) μ U)`. -/
lemma integral_expNeg_mul_of_isPoissonProcess {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    (hξ : IsPoissonProcess ξ μ P) {U : Set S} (hU : MeasurableSet U) (c : ℝ≥0∞) :
    ∫ ω, ENNReal.expNeg (c * ξ ω U) ∂P =
      ENNReal.expNeg (ENNReal.ofReal (1 - ENNReal.expNeg c) * μ U) := by
  classical
  have hξcox : IsCoxProcess ξ (fun _ : Ω => μ) P :=
    (isCoxProcess_const_iff (S := S) (ξ := ξ) (μ := μ) (P := P)).2 hξ
  let fU : S → ℝ≥0∞ := U.indicator (fun _ => c)
  have hfm : Measurable fU := measurable_const.indicator hU
  let F : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ s, fU s ∂ξ ω)
  let G : Ω → ℝ := fun _ => ENNReal.expNeg
    (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (fU s)) ∂μ)
  have hF_eq : F = fun ω => ENNReal.expNeg (c * ξ ω U) := by
    funext ω
    dsimp [F]
    congr 1
    exact lintegral_indicator_const hU c
  have hG_eq : G = fun _ : Ω => ENNReal.expNeg
      (ENNReal.ofReal (1 - ENNReal.expNeg c) * μ U) := by
    funext ω
    dsimp [G]
    congr 1
    have hg : (fun s => ENNReal.ofReal (1 - ENNReal.expNeg (fU s))) =
        U.indicator (fun _ => ENNReal.ofReal (1 - ENNReal.expNeg c)) := by
      funext s
      by_cases hs : s ∈ U
      · have hfUs : fU s = c := by simp [fU, Set.indicator_of_mem hs]
        rw [hfUs, Set.indicator_of_mem hs]
      · have hfUs : fU s = 0 := by simp [fU, Set.indicator_of_notMem hs]
        rw [hfUs, expNeg_zero, sub_self, Set.indicator_of_notMem hs]
        simp
    rw [hg, lintegral_indicator_const hU]
  have hcond := condExp_expNeg_of_isCoxProcess hξcox hfm
  have hmcomp : MeasurableSpace.comap (fun _ : Ω => μ) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) :=
    measurable_const.comap_le
  have : SigmaFinite (P.trim hmcomp) := by
    have : IsFiniteMeasure (P.trim hmcomp) := isFiniteMeasure_trim hmcomp
    infer_instance
  have hIntCond : ∫ ω, F ω ∂P =
      ∫ ω, (P[F | MeasurableSpace.comap (fun _ : Ω => μ) inferInstance]) ω ∂P :=
    (MeasureTheory.integral_condExp (μ := P)
      (m := MeasurableSpace.comap (fun _ : Ω => μ) inferInstance)
      (m₀ := inferInstance) (f := F) hmcomp).symm
  have hIntRight : ∫ ω, (P[F | MeasurableSpace.comap (fun _ : Ω => μ) inferInstance]) ω ∂P =
      ∫ ω, G ω ∂P :=
    integral_congr_ae hcond
  calc ∫ ω, ENNReal.expNeg (c * ξ ω U) ∂P
      = ∫ ω, F ω ∂P := by rw [hF_eq]
    _ = ∫ ω, (P[F | MeasurableSpace.comap (fun _ : Ω => μ) inferInstance]) ω ∂P := hIntCond
    _ = ∫ ω, G ω ∂P := hIntRight
    _ = ENNReal.expNeg (ENNReal.ofReal (1 - ENNReal.expNeg c) * μ U) := by
        rw [hG_eq, integral_const]
        simp

end Kallenberg.Internal.PointProcesses
