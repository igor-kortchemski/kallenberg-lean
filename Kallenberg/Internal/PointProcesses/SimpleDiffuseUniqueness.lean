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
public import Kallenberg.Internal.PointProcesses.PiSystemIdentification
public import Kallenberg.Internal.PointProcesses.RandomMeasureBasics

/-! # Auxiliary results ([kallenberg2021], 15.8 (ii), (iii))

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.IndependentIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

private lemma integral_expNeg_mul_of_isCoxProcess {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ζ ξ : Ω → Measure S} (hζ : IsCoxProcess ζ ξ P) {U : Set S} (hU : MeasurableSet U)
    (t : ℝ≥0∞) :
    ∫ ω, ENNReal.expNeg (t * ζ ω U) ∂P =
      ∫ ω, ENNReal.expNeg (ENNReal.ofReal (1 - ENNReal.expNeg t) * ξ ω U) ∂P := by
  classical
  let fU : S → ℝ≥0∞ := U.indicator (fun _ => t)
  have hfm : Measurable fU := measurable_const.indicator hU
  let F : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ s, fU s ∂ζ ω)
  let G : Ω → ℝ := fun ω => ENNReal.expNeg
    (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (fU s)) ∂ξ ω)
  have hF_eq : F = fun ω => ENNReal.expNeg (t * ζ ω U) := by
    funext ω
    dsimp [F]
    congr 1
    exact lintegral_indicator_const hU t
  have hG_eq : G = fun ω => ENNReal.expNeg
      (ENNReal.ofReal (1 - ENNReal.expNeg t) * ξ ω U) := by
    funext ω
    dsimp [G]
    congr 1
    have hg : (fun s => ENNReal.ofReal (1 - ENNReal.expNeg (fU s))) =
        U.indicator (fun _ => ENNReal.ofReal (1 - ENNReal.expNeg t)) := by
      funext s
      by_cases hs : s ∈ U
      · have hfUs : fU s = t := by simp [fU, Set.indicator_of_mem hs]
        rw [hfUs, Set.indicator_of_mem hs]
      · have hfUs : fU s = 0 := by simp [fU, Set.indicator_of_notMem hs]
        rw [hfUs, expNeg_zero, sub_self, Set.indicator_of_notMem hs]
        simp
    rw [hg, lintegral_indicator_const hU]
  have hcond := condExp_expNeg_of_isCoxProcess hζ hfm
  have hmcomp : MeasurableSpace.comap ξ inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hζ.directing.measurable.comap_le
  have : SigmaFinite (P.trim hmcomp) := by
    have : IsFiniteMeasure (P.trim hmcomp) := isFiniteMeasure_trim hmcomp
    infer_instance
  have hIntCond : ∫ ω, F ω ∂P =
      ∫ ω, (P[F | MeasurableSpace.comap ξ inferInstance]) ω ∂P :=
    (MeasureTheory.integral_condExp (μ := P) (m := MeasurableSpace.comap ξ inferInstance)
      (m₀ := inferInstance) (f := F) hmcomp).symm
  have hIntRight : ∫ ω, (P[F | MeasurableSpace.comap ξ inferInstance]) ω ∂P =
      ∫ ω, G ω ∂P :=
    integral_congr_ae hcond
  calc ∫ ω, ENNReal.expNeg (t * ζ ω U) ∂P
      = ∫ ω, F ω ∂P := by rw [hF_eq]
    _ = ∫ ω, (P[F | MeasurableSpace.comap ξ inferInstance]) ω ∂P := hIntCond
    _ = ∫ ω, G ω ∂P := hIntRight
    _ = ∫ ω, ENNReal.expNeg (ENNReal.ofReal (1 - ENNReal.expNeg t) * ξ ω U) ∂P := by
        rw [hG_eq]

private lemma identDistrib_apply_of_isCoxProcess
    {Ω₁ Ω₂ S : Type*} {m₁ : MeasurableSpace Ω₁} {m₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    {ξ' : Ω₁ → Measure S} {η' : Ω₂ → Measure S} {ξ : Ω₁ → Measure S} {η : Ω₂ → Measure S}
    (hξ' : IsCoxProcess ξ' ξ P₁) (hη' : IsCoxProcess η' η P₂) {U : Set S}
    (hU : MeasurableSet U) (hUb : Bornology.IsBounded U)
    (hId : IdentDistrib (fun ω => ξ ω U) (fun ω => η ω U) P₁ P₂) :
    IdentDistrib (fun ω => ξ' ω U) (fun ω => η' ω U) P₁ P₂ := by
  have hξ'pt : IsPointProcess ξ' P₁ := isPointProcess_of_isCoxProcess hξ'
  have hη'pt : IsPointProcess η' P₂ := isPointProcess_of_isCoxProcess hη'
  have hξ'fin : ∀ᵐ ω ∂P₁, ξ' ω U ≠ ∞ := by
    filter_upwards [hξ'pt.ae_isBoundedlyFinite] with ω hω
    exact (hω.measure_lt_top_of_isBounded hUb).ne
  have hη'fin : ∀ᵐ ω ∂P₂, η' ω U ≠ ∞ := by
    filter_upwards [hη'pt.ae_isBoundedlyFinite] with ω hω
    exact (hω.measure_lt_top_of_isBounded hUb).ne
  have hLap : ∀ t : ℝ≥0, ∫ ω, ENNReal.expNeg ((t : ℝ≥0∞) * ξ' ω U) ∂P₁ =
      ∫ ω, ENNReal.expNeg ((t : ℝ≥0∞) * η' ω U) ∂P₂ := by
    intro t
    rw [integral_expNeg_mul_of_isCoxProcess hξ' hU (t : ℝ≥0∞),
        integral_expNeg_mul_of_isCoxProcess hη' hU (t : ℝ≥0∞)]
    let a : ℝ≥0∞ := ENNReal.ofReal (1 - ENNReal.expNeg (t : ℝ≥0∞))
    have hmeas : Measurable fun x : ℝ≥0∞ => ENNReal.expNeg (a * x) :=
      measurable_expNeg.comp (measurable_const.mul measurable_id)
    have hcomp := hId.comp hmeas
    exact hcomp.integral_eq
  have hXmeas : Measurable fun ω : Ω₁ => ξ' ω U :=
    (Measure.measurable_coe hU).comp hξ'.measurable
  have hYmeas : Measurable fun ω : Ω₂ => η' ω U :=
    (Measure.measurable_coe hU).comp hη'.measurable
  exact identDistrib_of_integral_expNeg_mul_eq hXmeas hYmeas hξ'fin hη'fin hLap

section Targets

variable {Ω Ω' S : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω}
  [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  {ξ : Ω → Measure S} {η : Ω' → Measure S} {C : Set (Set S)}

/-- [kallenberg2021], Theorem 15.8 (ii), for simple point processes: for a fixed `c > 0`, `ξ` and
`η` have the same law iff `E e^{-c ξ U} = E e^{-c η U}` for every `U` in a dissecting ring. -/
theorem identDistrib_iff_integral_expNeg_of_simple (hC : IsDissectingRing C) (hξ : IsPointProcess ξ P)
    (hξs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hη : IsPointProcess η P') (hηs : ∀ᵐ ω ∂P', (η ω).IsSimplePointMeasure)
    {c : ℝ≥0} (hc : 0 < c) :
    IdentDistrib ξ η P P' ↔ ∀ U ∈ C, ∫ ω, ENNReal.expNeg (c * ξ ω U) ∂P = ∫ ω, ENNReal.expNeg (c * η ω U) ∂P' := by
  constructor
  · intro hId U hU
    have hUmeas : MeasurableSet U := (hC.isDissectingSemiring.measurableAndBounded U hU).1
    let u : Measure S → ℝ := fun μ => ENNReal.expNeg ((c : ℝ≥0∞) * μ U)
    have hu : Measurable u :=
      measurable_expNeg.comp (measurable_const.mul (Measure.measurable_coe hUmeas))
    exact (hId.comp hu).integral_eq
  · intro hLap
    classical
    let a : ℝ := 1 - ENNReal.expNeg (c : ℝ≥0∞)
    have ha0 : 0 < a := by
      dsimp [a]
      rw [ENNReal.expNeg_coe c]
      have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
      have hlt : Real.exp (-(c : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hpos : 0 < Real.exp (-(c : ℝ)) := Real.exp_pos _
      linarith
    have ha1 : a ≤ 1 := by
      dsimp [a]
      rw [ENNReal.expNeg_coe c]
      linarith [Real.exp_pos (-(c : ℝ))]
    let p : S → I := fun _ => ⟨a, ha0.le, ha1⟩
    have hp_pos : ∀ s, 0 < p s := fun _ => ha0
    have hp_eq : ∀ s, (p s : ℝ) = 1 - ENNReal.expNeg (c : ℝ≥0∞) := fun _ => rfl
    obtain ⟨Ω₁, m₁, P₁, π₁, ξ', hP₁, hπ₁, _, hξ'thin⟩ :=
      exists_extension_isThinning (p := p) hξ (measurable_const : Measurable p)
    obtain ⟨Ω₂, m₂, P₂, π₂, η', hP₂, hπ₂, _, hη'thin⟩ :=
      exists_extension_isThinning (p := p) hη (measurable_const : Measurable p)
    let _ : MeasurableSpace Ω₁ := m₁
    let _ : MeasurableSpace Ω₂ := m₂
    have : IsProbabilityMeasure P₁ := hP₁
    have : IsProbabilityMeasure P₂ := hP₂
    have hξ'pt : IsPointProcess ξ' P₁ :=
      (isPointProcess_and_ae_le_of_isThinning hξ'thin).1
    have hη'pt : IsPointProcess η' P₂ :=
      (isPointProcess_and_ae_le_of_isThinning hη'thin).1
    have hξ's : ∀ᵐ ω ∂P₁, (ξ' ω).IsSimplePointMeasure := by
      refine ae_isSimplePointMeasure_of_ae_le hξ'pt.ae_isPointMeasure
        (isPointProcess_and_ae_le_of_isThinning hξ'thin).2 ?_
      exact hπ₁.quasiMeasurePreserving.ae hξs
    have hη's : ∀ᵐ ω ∂P₂, (η' ω).IsSimplePointMeasure := by
      refine ae_isSimplePointMeasure_of_ae_le hη'pt.ae_isPointMeasure
        (isPointProcess_and_ae_le_of_isThinning hη'thin).2 ?_
      exact hπ₂.quasiMeasurePreserving.ae hηs
    have hvoid : ∀ U ∈ C, P₁ {ω | ξ' ω U = 0} = P₂ {ω | η' ω U = 0} := by
      intro U hU
      have hUmeas : MeasurableSet U := (hC.isDissectingSemiring.measurableAndBounded U hU).1
      have h1 := void_probability_isThinning hξ'thin hp_eq hUmeas
      have h2 := void_probability_isThinning hη'thin hp_eq hUmeas
      rw [h1, h2]
      congr 1
      have hξ_meas : Measurable fun ω => ENNReal.expNeg ((c : ℝ≥0∞) * ξ ω U) :=
        measurable_expNeg.comp (measurable_const.mul
          ((Measure.measurable_coe hUmeas).comp hξ.measurable))
      have hη_meas : Measurable fun ω => ENNReal.expNeg ((c : ℝ≥0∞) * η ω U) :=
        measurable_expNeg.comp (measurable_const.mul
          ((Measure.measurable_coe hUmeas).comp hη.measurable))
      rw [integral_comp_measurePreserving hπ₁ hξ_meas,
          integral_comp_measurePreserving hπ₂ hη_meas]
      exact hLap U hU
    have hIdSimple := (identDistrib_simpleVersion_iff hC hξ'pt hη'pt).2 hvoid
    have hId' : IdentDistrib ξ' η' P₁ P₂ :=
      identDistrib_of_simpleVersion_identDistrib hξ'pt hη'pt hξ's hη's hIdSimple
    let Ω₃ := Ω₁ × Ω₂
    let P₃ : Measure Ω₃ := P₁.prod P₂
    have : IsProbabilityMeasure P₃ := inferInstance
    have hξ'thinProd : IsThinning (fun z : Ω₃ => ξ' z.1) (fun z => ξ (π₁ z.1)) p P₃ :=
      isThinning_comp_measurePreserving hξ'thin (measurePreserving_fst (μ := P₁) (ν := P₂))
    have hη'thinProd : IsThinning (fun z : Ω₃ => η' z.2) (fun z => η (π₂ z.2)) p P₃ :=
      isThinning_comp_measurePreserving hη'thin (measurePreserving_snd (μ := P₁) (ν := P₂))
    have hThin := identDistrib_iff_of_isThinning hp_pos hξ'thinProd hη'thinProd
    have hId_prod : IdentDistrib (fun z : Ω₃ => ξ' z.1) (fun z : Ω₃ => η' z.2) P₃ P₃ :=
      (identDistrib_prod_fst_snd_iff hξ'pt.measurable hη'pt.measurable).2 hId'
    have hId12' : IdentDistrib (fun z : Ω₃ => ξ (π₁ z.1)) (fun z : Ω₃ => η (π₂ z.2)) P₃ P₃ :=
      hThin.1 hId_prod
    have hξ₁_meas : Measurable fun ω => ξ (π₁ ω) := hξ.measurable.comp hπ₁.measurable
    have hη₂_meas : Measurable fun ω => η (π₂ ω) := hη.measurable.comp hπ₂.measurable
    have hId12 : IdentDistrib (fun ω => ξ (π₁ ω)) (fun ω => η (π₂ ω)) P₁ P₂ :=
      (identDistrib_prod_fst_snd_iff hξ₁_meas hη₂_meas).1 hId12'
    exact (identDistrib_comp_measurePreserving hπ₁ hπ₂ hξ.measurable hη.measurable).1 hId12

/-- [kallenberg2021], Theorem 15.8 (ii), for diffuse random measures: for a fixed `c > 0`, `ξ` and
`η` have the same law iff `E e^{-c ξ U} = E e^{-c η U}` for every `U` in a dissecting ring. -/
theorem identDistrib_iff_integral_expNeg_of_diffuse (hC : IsDissectingRing C) (hξ : IsRandomMeasure ξ P)
    (hξd : ∀ᵐ ω ∂P, NullSingletonClass (ξ ω)) (hη : IsRandomMeasure η P') (hηd : ∀ᵐ ω ∂P', NullSingletonClass (η ω))
    {c : ℝ≥0} (hc : 0 < c) :
    IdentDistrib ξ η P P' ↔ ∀ U ∈ C, ∫ ω, ENNReal.expNeg (c * ξ ω U) ∂P = ∫ ω, ENNReal.expNeg (c * η ω U) ∂P' := by
  constructor
  · intro hId U hU
    have hUmeas : MeasurableSet U := (hC.isDissectingSemiring.measurableAndBounded U hU).1
    let u : Measure S → ℝ := fun μ => ENNReal.expNeg ((c : ℝ≥0∞) * μ U)
    have hu : Measurable u :=
      measurable_expNeg.comp (measurable_const.mul (Measure.measurable_coe hUmeas))
    exact (hId.comp hu).integral_eq
  · intro hLap
    classical
    let cE : ℝ≥0∞ := (c : ℝ≥0∞)
    have hc0 : cE ≠ 0 := by
      dsimp [cE]
      exact ENNReal.coe_ne_zero.mpr (ne_of_gt hc)
    have hct : cE ≠ ∞ := ENNReal.coe_ne_top
    let ξc : Ω → Measure S := fun ω => cE • ξ ω
    let ηc : Ω' → Measure S := fun ω => cE • η ω
    have hξc : IsRandomMeasure ξc P := by
      refine ⟨(measurable_smul_measure cE).comp hξ.measurable, ?_⟩
      filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
      exact isBoundedlyFinite_smul cE hct hω
    have hηc : IsRandomMeasure ηc P' := by
      refine ⟨(measurable_smul_measure cE).comp hη.measurable, ?_⟩
      filter_upwards [hη.ae_isBoundedlyFinite] with ω hω
      exact isBoundedlyFinite_smul cE hct hω
    obtain ⟨Ω₁, m₁, P₁, π₁, ξ', hP₁, hπ₁, _, _, hξ'cox⟩ :=
      exists_extension_isCoxProcess hξc
    obtain ⟨Ω₂, m₂, P₂, π₂, η', hP₂, hπ₂, _, _, hη'cox⟩ :=
      exists_extension_isCoxProcess hηc
    let _ : MeasurableSpace Ω₁ := m₁
    let _ : MeasurableSpace Ω₂ := m₂
    have : IsProbabilityMeasure P₁ := hP₁
    have : IsProbabilityMeasure P₂ := hP₂
    have hξ'pt : IsPointProcess ξ' P₁ := isPointProcess_of_isCoxProcess hξ'cox
    have hη'pt : IsPointProcess η' P₂ := isPointProcess_of_isCoxProcess hη'cox
    have hξ's : ∀ᵐ ω ∂P₁, (ξ' ω).IsSimplePointMeasure := by
      refine (ae_isSimplePointMeasure_iff_of_isCoxProcess hξ'cox).mpr ?_
      filter_upwards [hπ₁.quasiMeasurePreserving.ae hξd] with ω hω
      exact nullSingletonClass_smul cE hω
    have hη's : ∀ᵐ ω ∂P₂, (η' ω).IsSimplePointMeasure := by
      refine (ae_isSimplePointMeasure_iff_of_isCoxProcess hη'cox).mpr ?_
      filter_upwards [hπ₂.quasiMeasurePreserving.ae hηd] with ω hω
      exact nullSingletonClass_smul cE hω
    have hvoid : ∀ U ∈ C, P₁ {ω | ξ' ω U = 0} = P₂ {ω | η' ω U = 0} := by
      intro U hU
      have hUmeas : MeasurableSet U := (hC.isDissectingSemiring.measurableAndBounded U hU).1
      have h1 := void_probability_isCoxProcess hξ'cox hUmeas
      have h2 := void_probability_isCoxProcess hη'cox hUmeas
      rw [h1, h2]
      congr 1
      have hξ_meas : Measurable fun ω => ENNReal.expNeg (cE * ξ ω U) :=
        measurable_expNeg.comp (measurable_const.mul
          ((Measure.measurable_coe hUmeas).comp hξ.measurable))
      have hη_meas : Measurable fun ω => ENNReal.expNeg (cE * η ω U) :=
        measurable_expNeg.comp (measurable_const.mul
          ((Measure.measurable_coe hUmeas).comp hη.measurable))
      have hpt : ∀ ω, ξc (π₁ ω) U = cE * ξ (π₁ ω) U := by
        intro ω
        change (cE • (ξ (π₁ ω))) U = cE * (ξ (π₁ ω)) U
        rw [Measure.smul_apply, smul_eq_mul]
      have hpt2 : ∀ ω, ηc (π₂ ω) U = cE * η (π₂ ω) U := by
        intro ω
        change (cE • (η (π₂ ω))) U = cE * (η (π₂ ω)) U
        rw [Measure.smul_apply, smul_eq_mul]
      have hL : ∫ ω, ENNReal.expNeg (ξc (π₁ ω) U) ∂P₁ =
          ∫ ω, ENNReal.expNeg (cE * ξ ω U) ∂P := by
        have hfun : (fun ω => ENNReal.expNeg (ξc (π₁ ω) U)) =
            (fun ω => ENNReal.expNeg (cE * ξ (π₁ ω) U)) := by
          funext ω; rw [hpt ω]
        rw [hfun, integral_comp_measurePreserving hπ₁ hξ_meas]
      have hR : ∫ ω, ENNReal.expNeg (ηc (π₂ ω) U) ∂P₂ =
          ∫ ω, ENNReal.expNeg (cE * η ω U) ∂P' := by
        have hfun : (fun ω => ENNReal.expNeg (ηc (π₂ ω) U)) =
            (fun ω => ENNReal.expNeg (cE * η (π₂ ω) U)) := by
          funext ω; rw [hpt2 ω]
        rw [hfun, integral_comp_measurePreserving hπ₂ hη_meas]
      rw [hL, hR]
      exact hLap U hU
    have hIdSimple := (identDistrib_simpleVersion_iff hC hξ'pt hη'pt).2 hvoid
    have hId' : IdentDistrib ξ' η' P₁ P₂ :=
      identDistrib_of_simpleVersion_identDistrib hξ'pt hη'pt hξ's hη's hIdSimple
    let Ω₃ := Ω₁ × Ω₂
    let P₃ : Measure Ω₃ := P₁.prod P₂
    have : IsProbabilityMeasure P₃ := inferInstance
    have hξ'coxProd : IsCoxProcess (fun z : Ω₃ => ξ' z.1) (fun z => ξc (π₁ z.1)) P₃ :=
      isCoxProcess_comp_measurePreserving hξ'cox (measurePreserving_fst (μ := P₁) (ν := P₂))
    have hη'coxProd : IsCoxProcess (fun z : Ω₃ => η' z.2) (fun z => ηc (π₂ z.2)) P₃ :=
      isCoxProcess_comp_measurePreserving hη'cox (measurePreserving_snd (μ := P₁) (ν := P₂))
    have hCox := identDistrib_iff_of_isCoxProcess hξ'coxProd hη'coxProd
    have hId_prod : IdentDistrib (fun z : Ω₃ => ξ' z.1) (fun z : Ω₃ => η' z.2) P₃ P₃ :=
      (identDistrib_prod_fst_snd_iff hξ'pt.measurable hη'pt.measurable).2 hId'
    have hId_dir' : IdentDistrib (fun z : Ω₃ => ξc (π₁ z.1)) (fun z : Ω₃ => ηc (π₂ z.2)) P₃ P₃ :=
      hCox.1 hId_prod
    have hdir₁_meas : Measurable fun ω => ξc (π₁ ω) :=
      hξc.measurable.comp hπ₁.measurable
    have hdir₂_meas : Measurable fun ω => ηc (π₂ ω) :=
      hηc.measurable.comp hπ₂.measurable
    have hId_dir : IdentDistrib (fun ω => ξc (π₁ ω)) (fun ω => ηc (π₂ ω)) P₁ P₂ :=
      (identDistrib_prod_fst_snd_iff hdir₁_meas hdir₂_meas).1 hId_dir'
    have hId_c : IdentDistrib ξc ηc P P' :=
      (identDistrib_comp_measurePreserving hπ₁ hπ₂ hξc.measurable hηc.measurable).1 hId_dir
    exact (identDistrib_smul_measure_iff (c := cE) hc0 hct).1 hId_c

/-- [kallenberg2021], Theorem 15.8 (ii): the two processes must be of the same kind. For every
`c > 0`, there are on `ℝ` a simple point process `ξ` and a diffuse random measure `η` with
`E e^{-c ξ U} = E e^{-c η U}` for all bounded measurable `U`, and with different laws. An example is
a Poisson process `ξ` with Lebesgue intensity `λ`, and the fixed measure `η = c⁻¹ (1 - e^{-c}) λ`.
-/
theorem exists_simple_diffuse_integral_expNeg_eq {c : ℝ≥0} (hc : 0 < c) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ η : Ω → Measure ℝ), IsProbabilityMeasure P ∧ IsPointProcess ξ P ∧
      (∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) ∧ IsRandomMeasure η P ∧ (∀ᵐ ω ∂P, NullSingletonClass (η ω)) ∧
        (∀ U, MeasurableSet U → Bornology.IsBounded U →
          ∫ ω, ENNReal.expNeg (c * ξ ω U) ∂P = ∫ ω, ENNReal.expNeg (c * η ω U) ∂P) ∧ ¬ IdentDistrib ξ η P P := by
  classical
  have hvolbf : (volume : Measure ℝ).IsBoundedlyFinite :=
    ⟨fun B hB => hB.measure_lt_top⟩
  have : (volume : Measure ℝ).IsBoundedlyFinite := hvolbf
  obtain ⟨Ω, mΩ, P, ξ, hP, hξpois⟩ :=
    Kallenberg.Internal.InfinitelyDivisible.exists_isPoissonProcess (S := ℝ) (volume : Measure ℝ)
  let _ : MeasurableSpace Ω := mΩ
  have : IsProbabilityMeasure P := hP
  have hξpt : IsPointProcess ξ P := isPointProcess_of_isPoissonProcess hξpois
  have hξcox : IsCoxProcess ξ (fun _ : Ω => (volume : Measure ℝ)) P :=
    (isCoxProcess_const_iff (S := ℝ) (ξ := ξ) (μ := (volume : Measure ℝ)) (P := P)).2 hξpois
  have hξs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure := by
    refine (ae_isSimplePointMeasure_iff_of_isCoxProcess hξcox).mpr ?_
    exact Eventually.of_forall fun _ => ⟨fun s => by simp⟩
  let a : ℝ := 1 - ENNReal.expNeg (c : ℝ≥0∞)
  have ha0 : 0 < a := by
    dsimp [a]
    rw [ENNReal.expNeg_coe c]
    have hcpos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have hlt : Real.exp (-(c : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hpos : 0 < Real.exp (-(c : ℝ)) := Real.exp_pos _
    linarith
  let cE : ℝ≥0∞ := (c : ℝ≥0∞)
  have hc0 : cE ≠ 0 := by
    dsimp [cE]
    exact ENNReal.coe_ne_zero.mpr (ne_of_gt hc)
  have hct : cE ≠ ∞ := ENNReal.coe_ne_top
  let α : ℝ≥0∞ := cE⁻¹ * ENNReal.ofReal a
  have hαtop : α ≠ ∞ := by
    dsimp [α]
    exact (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hc0))
      ENNReal.ofReal_lt_top).ne
  have hαpos : 0 < α := by
    dsimp [α]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr hct)
      (ne_of_gt (ENNReal.ofReal_pos.mpr ha0))
  let η : Ω → Measure ℝ := fun _ => α • (volume : Measure ℝ)
  have hηrand : IsRandomMeasure η P := by
    refine ⟨measurable_const, ?_⟩
    exact Eventually.of_forall fun _ => isBoundedlyFinite_smul α hαtop hvolbf
  have hηd : ∀ᵐ ω ∂P, NullSingletonClass (η ω) := by
    refine Eventually.of_forall fun ω => ⟨fun s => ?_⟩
    change (α • (volume : Measure ℝ)) {s} = 0
    rw [Measure.smul_apply, smul_eq_mul]
    have hvolsing : (volume : Measure ℝ) {s} = 0 := by simp
    rw [hvolsing, mul_zero]
  have hLap : ∀ U, MeasurableSet U → Bornology.IsBounded U →
      ∫ ω, ENNReal.expNeg (c * ξ ω U) ∂P = ∫ ω, ENNReal.expNeg (c * η ω U) ∂P := by
    intro U hUm _hUb
    have hξLap := integral_expNeg_mul_of_isPoissonProcess (S := ℝ) (μ := (volume : Measure ℝ))
      hξpois hUm cE
    have hcα : cE * α = ENNReal.ofReal a := by
      dsimp [α]
      rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hct, one_mul]
    have hηfun : (fun ω : Ω => ENNReal.expNeg (cE * η ω U)) =
        (fun _ : Ω => ENNReal.expNeg (ENNReal.ofReal a * (volume : Measure ℝ) U)) := by
      funext ω
      congr 1
      change cE * ((α • (volume : Measure ℝ)) U) = ENNReal.ofReal a * (volume : Measure ℝ) U
      rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, hcα]
    have hchange : (fun ω : Ω => ENNReal.expNeg (c * ξ ω U)) =
        (fun ω : Ω => ENNReal.expNeg (cE * ξ ω U)) := rfl
    have hchangeη : (fun ω : Ω => ENNReal.expNeg (c * η ω U)) =
        (fun ω : Ω => ENNReal.expNeg (cE * η ω U)) := rfl
    rw [hchange, hchangeη, hξLap, hηfun, integral_const]
    simp [cE, a]
  have hnot : ¬ IdentDistrib ξ η P P := by
    intro hId
    let U0 : Set ℝ := Set.Ioc (0 : ℝ) 1
    have hU0m : MeasurableSet U0 := measurableSet_Ioc
    have hU0vol : (volume : Measure ℝ) U0 = 1 := by
      simp [U0]
    have hηU0_ne : ∀ ω, η ω U0 ≠ 0 := by
      intro ω
      change (α • (volume : Measure ℝ)) U0 ≠ 0
      rw [Measure.smul_apply, smul_eq_mul, hU0vol, mul_one]
      exact ne_of_gt hαpos
    have hηzero : P {ω | η ω U0 = 0} = 0 := by
      have hempty : {ω | η ω U0 = 0} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact hηU0_ne ω
      rw [hempty, measure_empty]
    have hξzero_ne : P {ω | ξ ω U0 = 0} ≠ 0 := by
      let A : Set Ω := {ω | 0 < ξ ω U0}
      have hAmeas : MeasurableSet A :=
        measurableSet_lt measurable_const
          ((Measure.measurable_coe hU0m).comp hξpois.measurable)
      have hPA : P A = ENNReal.ofReal (1 - Real.exp (-1)) := by
        change P {ω | 0 < ξ ω U0} = ENNReal.ofReal (1 - Real.exp (-1))
        have h := measure_poisson_pos hξpois hU0m
        rw [hU0vol] at h
        rw [h]
        exact ((oneSubExpNeg_spec).1 1)
      have hB : {ω | ξ ω U0 = 0} = Aᶜ := by
        ext ω
        change (ξ ω U0 = 0) ↔ ¬ (0 < ξ ω U0)
        constructor
        · intro h hpos
          rw [h] at hpos
          exact lt_irrefl _ hpos
        · intro h
          exact le_antisymm (le_of_not_gt h) zero_le
      have hPB : P {ω | ξ ω U0 = 0} = 1 - ENNReal.ofReal (1 - Real.exp (-1)) := by
        rw [hB, measure_compl hAmeas (measure_ne_top P A), measure_univ, hPA]
      have hlt : ENNReal.ofReal (1 - Real.exp (-1)) < 1 := by
        rw [ENNReal.ofReal_lt_one]
        linarith [Real.exp_pos (-1 : ℝ)]
      rw [hPB]
      exact (tsub_pos_iff_lt).mpr hlt |>.ne'
    have hAmeas : MeasurableSet {μ : Measure ℝ | μ U0 = 0} :=
      (Measure.measurable_coe hU0m) (measurableSet_singleton 0)
    have hEq := hId.measure_mem_eq hAmeas
    change P {ω | ξ ω U0 = 0} = P {ω | η ω U0 = 0} at hEq
    rw [hηzero] at hEq
    exact hξzero_ne hEq
  exact ⟨Ω, mΩ, P, ξ, η, hP, hξpt, hξs, hηrand, hηd, hLap, hnot⟩

/-- [kallenberg2021], Theorem 15.8 (iii): let `ξ` be a simple point process or a diffuse random
measure, and `η` any random measure. Then `ξ` and `η` have the same law iff `ξ U` and `η U` have the
same law for every `U` in a dissecting ring. -/
theorem identDistrib_iff_identDistrib_apply (hC : IsDissectingRing C) (hξ : IsRandomMeasure ξ P)
    (hξsd : (∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) ∨ ∀ᵐ ω ∂P, NullSingletonClass (ξ ω)) (hη : IsRandomMeasure η P') :
    IdentDistrib ξ η P P' ↔ ∀ U ∈ C, IdentDistrib (fun ω ↦ ξ ω U) (fun ω ↦ η ω U) P P' := by
  constructor
  · intro hId U hU
    have hUmeas : MeasurableSet U := (hC.isDissectingSemiring.measurableAndBounded U hU).1
    exact hId.comp (Measure.measurable_coe hUmeas)
  · intro h
    rcases hξsd with hξs | hξd
    · exact identDistrib_of_identDistrib_apply_of_simple hC hξ hξs hη h
    · obtain ⟨Ω₁, m₁, P₁, π₁, ξ', hP₁, hπ₁, _, _, hξ'cox⟩ :=
        exists_extension_isCoxProcess hξ
      obtain ⟨Ω₂, m₂, P₂, π₂, η', hP₂, hπ₂, _, _, hη'cox⟩ :=
        exists_extension_isCoxProcess hη
      let _ : MeasurableSpace Ω₁ := m₁
      let _ : MeasurableSpace Ω₂ := m₂
      have : IsProbabilityMeasure P₁ := hP₁
      have : IsProbabilityMeasure P₂ := hP₂
      have hξ'pt : IsPointProcess ξ' P₁ := isPointProcess_of_isCoxProcess hξ'cox
      have hη'pt : IsPointProcess η' P₂ := isPointProcess_of_isCoxProcess hη'cox
      have hξ's : ∀ᵐ ω ∂P₁, (ξ' ω).IsSimplePointMeasure := by
        refine (ae_isSimplePointMeasure_iff_of_isCoxProcess hξ'cox).mpr ?_
        exact hπ₁.quasiMeasurePreserving.ae hξd
      have hIdApply : ∀ U ∈ C, IdentDistrib (fun ω => ξ' ω U) (fun ω => η' ω U) P₁ P₂ := by
        intro U hU
        have hUmeas : MeasurableSet U :=
          (hC.isDissectingSemiring.measurableAndBounded U hU).1
        have hUb : Bornology.IsBounded U :=
          (hC.isDissectingSemiring.measurableAndBounded U hU).2
        have hξU_meas : Measurable fun ω => ξ ω U :=
          (Measure.measurable_coe hUmeas).comp hξ.measurable
        have hηU_meas : Measurable fun ω => η ω U :=
          (Measure.measurable_coe hUmeas).comp hη.measurable
        have hIdDir : IdentDistrib (fun ω => ξ (π₁ ω) U) (fun ω => η (π₂ ω) U) P₁ P₂ :=
          (identDistrib_comp_measurePreserving hπ₁ hπ₂ hξU_meas hηU_meas).2 (h U hU)
        exact identDistrib_apply_of_isCoxProcess hξ'cox hη'cox hUmeas hUb hIdDir
      have hId' : IdentDistrib ξ' η' P₁ P₂ :=
        identDistrib_of_identDistrib_apply_of_simple hC hξ'pt.toIsRandomMeasure hξ's
          hη'pt.toIsRandomMeasure hIdApply
      let Ω₃ := Ω₁ × Ω₂
      let P₃ : Measure Ω₃ := P₁.prod P₂
      have : IsProbabilityMeasure P₃ := inferInstance
      have hξ'coxProd : IsCoxProcess (fun z : Ω₃ => ξ' z.1) (fun z => ξ (π₁ z.1)) P₃ :=
        isCoxProcess_comp_measurePreserving hξ'cox (measurePreserving_fst (μ := P₁) (ν := P₂))
      have hη'coxProd : IsCoxProcess (fun z : Ω₃ => η' z.2) (fun z => η (π₂ z.2)) P₃ :=
        isCoxProcess_comp_measurePreserving hη'cox (measurePreserving_snd (μ := P₁) (ν := P₂))
      have hCox := identDistrib_iff_of_isCoxProcess hξ'coxProd hη'coxProd
      have hId_prod : IdentDistrib (fun z : Ω₃ => ξ' z.1) (fun z : Ω₃ => η' z.2) P₃ P₃ :=
        (identDistrib_prod_fst_snd_iff hξ'pt.measurable hη'pt.measurable).2 hId'
      have hIdDir' : IdentDistrib (fun z : Ω₃ => ξ (π₁ z.1)) (fun z : Ω₃ => η (π₂ z.2)) P₃ P₃ :=
        hCox.1 hId_prod
      have hξ_dir_meas : Measurable fun ω => ξ (π₁ ω) := hξ.measurable.comp hπ₁.measurable
      have hη_dir_meas : Measurable fun ω => η (π₂ ω) := hη.measurable.comp hπ₂.measurable
      have hIdDir : IdentDistrib (fun ω => ξ (π₁ ω)) (fun ω => η (π₂ ω)) P₁ P₂ :=
        (identDistrib_prod_fst_snd_iff hξ_dir_meas hη_dir_meas).1 hIdDir'
      exact (identDistrib_comp_measurePreserving hπ₁ hπ₂ hξ.measurable hη.measurable).1 hIdDir

end Targets

end Kallenberg.Internal.PointProcesses
