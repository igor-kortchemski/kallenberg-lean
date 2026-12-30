/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DissipativeTransforms
import Kallenberg.Internal.ParticleSystems.ScaledParent
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.PointProcesses.CoxAndThinning
import Kallenberg.PointProcesses.DoublePoissonIntegrals
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.Internal.PointProcesses.ExpNeg
-- `import all` for the private `unit_dirac_isBoundedlyFinite`
import all Kallenberg.Internal.PointProcesses.ZeroMeasureSymmetry
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.IdentDistrib

/-! # Auxiliary results: Canonical mixed count without a director

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.CoxThinnings`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v w

namespace Kallenberg.Internal.ParticleSystems

local instance twoRatesLocalizedSpaceUnit : LocalizedSpace Unit :=
  Kallenberg.Internal.PointProcesses.localizedSpace_unit

namespace TwoRates

/-- The Dirac measure at the unique point of `Unit`. -/
private noncomputable def unitDirac : Measure Unit := Measure.dirac ()

/-- Twice the Dirac measure at the unique point of `Unit`. -/
private noncomputable def unitDouble : Measure Unit := (2 : ℝ≥0∞) • unitDirac

/-- The two-point mixing law on the space of measures on `Unit`. -/
private noncomputable def unitMix : Measure (Measure Unit) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac unitDirac +
    ENNReal.ofReal (1 / 2) • Measure.dirac unitDouble

/-- The total mass of `unitDouble` is `2`. -/
private lemma unitDouble_univ : unitDouble Set.univ = 2 := by
  simp [unitDouble, Measure.smul_apply, unitDirac]

/-- `unitMix` is a probability measure. -/
private lemma unitMix_isProbabilityMeasure : IsProbabilityMeasure unitMix := by
  refine ⟨?h⟩
  have h1 : (Measure.dirac unitDirac) (Set.univ : Set (Measure Unit)) = 1 :=
    Measure.dirac_apply_of_mem (Set.mem_univ unitDirac)
  have h2 : (Measure.dirac unitDouble) (Set.univ : Set (Measure Unit)) = 1 :=
    Measure.dirac_apply_of_mem (Set.mem_univ unitDouble)
  simp only [unitMix, Measure.add_apply, Measure.smul_apply, smul_eq_mul, h1, h2, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- `unitDouble` is finite on bounded sets. -/
private lemma unitDouble_isBoundedlyFinite : unitDouble.IsBoundedlyFinite := by
  change ((2 : ℝ≥0∞) • (Measure.dirac () : Measure Unit)).IsBoundedlyFinite
  have hfin : IsFiniteMeasure ((2 : ℝ≥0∞) • (Measure.dirac () : Measure Unit)) :=
    Measure.smul_finite (Measure.dirac ()) (by norm_num)
  infer_instance

/-- Almost every measure under `unitMix` is finite on bounded sets. -/
private lemma unitMix_ae_isBoundedlyFinite :
    ∀ᵐ a ∂unitMix, a.IsBoundedlyFinite := by
  have hc : ENNReal.ofReal (1 / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  rw [unitMix, ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff hc,
    Measure.ae_ennreal_smul_measure_iff hc]
  simp_rw [ae_dirac_iff (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := Unit))]
  exact ⟨Kallenberg.Internal.PointProcesses.unit_dirac_isBoundedlyFinite, unitDouble_isBoundedlyFinite⟩

/-- Under the Poisson kernel with finite intensity, the empty point process has positive
probability. -/
private lemma poissonKernel_void_pos {a : Measure Unit} (hfin : a.IsBoundedlyFinite) :
    0 < poissonKernel Unit a {m : Measure Unit | m Set.univ = 0} := by
  have hPK := (Kallenberg.isPoissonKernel_poissonKernel (S := Unit)).1
  have hPois : IsPoissonProcess (fun m : Measure Unit ↦ m) a (poissonKernel Unit a) :=
    hPK.isPoissonProcess a hfin
  have twoRatesPoissonKernelProb : IsProbabilityMeasure (poissonKernel Unit a) :=
    hPK.isMarkovKernel.isProbabilityMeasure a
  have hmeas : MeasurableSet {m : Measure Unit | 0 < m Set.univ} :=
    (Measure.measurable_coe MeasurableSet.univ) measurableSet_Ioi
  have hvoid : (poissonKernel Unit a) {m : Measure Unit | 0 < m Set.univ} =
      ENNReal.oneSubExpNeg (a Set.univ) :=
    Kallenberg.measure_poisson_pos hPois (B := Set.univ) MeasurableSet.univ
  have hset : {m : Measure Unit | m Set.univ = 0} =
      {m : Measure Unit | 0 < m Set.univ}ᶜ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt, le_zero_iff]
  have hcompl : (poissonKernel Unit a) {m : Measure Unit | m Set.univ = 0} =
      (poissonKernel Unit a) Set.univ - (poissonKernel Unit a) {m : Measure Unit | 0 < m Set.univ} := by
    rw [hset]
    exact measure_compl hmeas (measure_ne_top (poissonKernel Unit a) _)
  have ha_ne_top : a Set.univ ≠ ∞ :=
    (hfin.measure_lt_top_of_isBounded
      (Set.finite_univ.isBounded : Bornology.IsBounded (Set.univ : Set Unit))).ne
  have hlt : ENNReal.oneSubExpNeg (a Set.univ) < 1 :=
    lt_of_le_of_ne (Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_one _) fun h ↦
      ha_ne_top ((Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_one_iff _).mp h)
  rw [hcompl, hvoid]
  have hkuniv : (poissonKernel Unit a) Set.univ = 1 := IsProbabilityMeasure.measure_univ
  rw [hkuniv]
  exact tsub_pos_iff_lt.mpr hlt

/-- Integrating over `{m | m univ = 1}` against `unitMix` selects the mass-one component. -/
private lemma lintegral_restrict_unitMix_left {g : Measure Unit → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ a in {m : Measure Unit | m Set.univ = 1}, g a ∂unitMix =
      ENNReal.ofReal (1 / 2) * g unitDirac := by
  classical
  have hA : MeasurableSet {m : Measure Unit | m Set.univ = 1} :=
    (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1)
  have hmem1 : unitDirac ∈ {m : Measure Unit | m Set.univ = 1} := by
    simp [unitDirac]
  have hmem2 : unitDouble ∉ {m : Measure Unit | m Set.univ = 1} := by
    rw [Set.mem_ofPred_eq, unitDouble_univ]
    norm_num
  rw [unitMix, Measure.restrict_add, lintegral_add_measure,
    setLIntegral_smul_measure, setLIntegral_smul_measure,
    setLIntegral_dirac' hg hA, setLIntegral_dirac' hg hA]
  simp [hmem1, hmem2, smul_eq_mul]

/-- Integrating over `{m | m univ = 2}` against `unitMix` selects the mass-two component. -/
private lemma lintegral_restrict_unitMix_right {g : Measure Unit → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ a in {m : Measure Unit | m Set.univ = 2}, g a ∂unitMix =
      ENNReal.ofReal (1 / 2) * g unitDouble := by
  classical
  have hA : MeasurableSet {m : Measure Unit | m Set.univ = 2} :=
    (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 2)
  have hmem1 : unitDirac ∉ {m : Measure Unit | m Set.univ = 2} := by
    rw [Set.mem_ofPred_eq]
    simp [unitDirac]
  have hmem2 : unitDouble ∈ {m : Measure Unit | m Set.univ = 2} := by
    simpa using unitDouble_univ
  rw [unitMix, Measure.restrict_add, lintegral_add_measure,
    setLIntegral_smul_measure, setLIntegral_smul_measure,
    setLIntegral_dirac' hg hA, setLIntegral_dirac' hg hA]
  simp [hmem1, hmem2, smul_eq_mul]

end TwoRates

/-- [kallenberg2021], Corollary 30.8: on the given probability space there may be no directing
measure. On a space `S` with one point, let `ξ` be a point process whose number of points has a
mixed Poisson law, with the parameters `1` and `2` and weights `1/2`, defined on the space of its
values. For every `p` in `(0, 1)` it has the law of a `p`-thinning, but it is not a Cox process
directed by a random measure defined on this space. -/
theorem exists_forall_isThinning_and_not_isCoxProcess :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : Ω → Measure Unit), IsProbabilityMeasure P ∧ IsPointProcess ξ P ∧
      (∀ p : I, 0 < p → p < 1 →
        ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ ξ₀ : Ω₀ → Measure Unit),
          IsProbabilityMeasure P₀ ∧ IsThinning ζ ξ₀ (fun _ ↦ p) P₀ ∧ IdentDistrib ξ ζ P P₀) ∧
        ¬ ∃ η : Ω → Measure Unit, IsCoxProcess ξ η P := by
  classical
  let Ω := Measure Unit
  let Q : Measure (Measure Unit × Measure Unit) :=
    TwoRates.unitMix ⊗ₘ poissonKernel Unit
  let P : Measure Ω := Q.map Prod.snd
  let ξ : Ω → Measure Unit := id
  have twoRatesMixProb : IsProbabilityMeasure TwoRates.unitMix :=
    TwoRates.unitMix_isProbabilityMeasure
  have twoRatesMarkovKernel : IsMarkovKernel (poissonKernel Unit) :=
    (Kallenberg.isPoissonKernel_poissonKernel (S := Unit)).1.isMarkovKernel
  have twoRatesQProb : IsProbabilityMeasure Q := by
    change IsProbabilityMeasure (TwoRates.unitMix ⊗ₘ poissonKernel Unit)
    infer_instance
  have hPprob : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (Q.map Prod.snd)
    infer_instance
  have hCoxLaw := Kallenberg.isCoxProcess_snd_fst (S := Unit) TwoRates.unitMix
    TwoRates.unitMix_ae_isBoundedlyFinite
  have hLawfst : HasLaw Prod.fst TwoRates.unitMix Q := hCoxLaw.1
  have hCoxX : IsCoxProcess (Prod.snd : Measure Unit × Measure Unit → Measure Unit)
      Prod.fst Q := hCoxLaw.2
  have hXpt : IsPointProcess (Prod.snd : Measure Unit × Measure Unit → Measure Unit) Q :=
    Kallenberg.isPointProcess_of_isCoxProcess hCoxX
  have hIdDist : IdentDistrib (id : Measure Unit → Measure Unit) Prod.snd P Q := by
    refine ⟨measurable_id.aemeasurable, hXpt.measurable.aemeasurable, ?_⟩
    rw [Measure.map_id]
  have hP_ae : ∀ᵐ m ∂P, m.IsBoundedlyFinite ∧ m.IsPointMeasure := by
    have hQ_ae : ∀ᵐ m ∂Q, (Prod.snd m).IsBoundedlyFinite ∧ (Prod.snd m).IsPointMeasure :=
      hXpt.toIsRandomMeasure.ae_isBoundedlyFinite.and hXpt.ae_isPointMeasure
    exact hIdDist.symm.ae_snd
      (Kallenberg.Internal.PointProcesses.measurableSet_isBoundedlyFinite_and_isPointMeasure (S := Unit)) hQ_ae
  have hξpt : IsPointProcess ξ P :=
    Kallenberg.isPointProcess_iff.mpr ⟨measurable_id, hP_ae.mono fun m hm ↦ hm.2⟩
  have hthin : ∀ p : I, 0 < p → p < 1 →
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ ξ₀ : Ω₀ → Measure Unit),
        IsProbabilityMeasure P₀ ∧ IsThinning ζ ξ₀ (fun _ ↦ p) P₀ ∧ IdentDistrib ξ ζ P P₀ := by
    intro p hp0 _
    obtain ⟨W, mW, Q', Z, Y, _H, hQ'prob, hZthin, _hYcox, hZdist, _hHdist⟩ :=
      Kallenberg.Internal.ParticleSystems.ScaledParent.parent (S := Unit) hCoxX hp0
    exact ⟨W, mW, Q', Z, Y, hQ'prob, hZthin, hIdDist.trans hZdist.symm⟩
  refine ⟨Ω, inferInstance, P, ξ, hPprob, hξpt, hthin, ?_⟩
  rintro ⟨H, hH⟩
  have hHD : IdentDistrib H Prod.fst P Q :=
    (Kallenberg.identDistrib_iff_of_isCoxProcess hH hCoxX).mp hIdDist
  have hmapH : P.map H = TwoRates.unitMix := by
    rw [hHD.map_eq, hLawfst.map_eq]
  have hjoint : HasLaw (fun ω : Ω ↦ (H ω, id ω)) Q P := by
    have h := hH.hasCondDistrib
    change HasLaw (fun ω : Ω ↦ (H ω, id ω)) (P.map H ⊗ₘ poissonKernel Unit) P at h
    rw [hmapH] at h
    exact h
  let A1 : Set (Measure Unit) := {m : Measure Unit | m Set.univ = 1}
  let A2 : Set (Measure Unit) := {m : Measure Unit | m Set.univ = 2}
  let B : Set (Measure Unit) := {m : Measure Unit | m Set.univ = 0}
  have hA1meas : MeasurableSet A1 :=
    (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1)
  have hA2meas : MeasurableSet A2 :=
    (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 2)
  have hBmeas : MeasurableSet B :=
    (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton 0)
  have hpoiss_meas : Measurable fun a : Measure Unit ↦ poissonKernel Unit a B :=
    (poissonKernel Unit).measurable_coe hBmeas
  have hQ1 : Q (A1 ×ˢ B) =
      ENNReal.ofReal (1 / 2) * poissonKernel Unit TwoRates.unitDirac B := by
    change (TwoRates.unitMix ⊗ₘ poissonKernel Unit) (A1 ×ˢ B) = _
    rw [Measure.compProd_apply_prod hA1meas hBmeas]
    exact TwoRates.lintegral_restrict_unitMix_left hpoiss_meas
  have hQ2 : Q (A2 ×ˢ B) =
      ENNReal.ofReal (1 / 2) * poissonKernel Unit TwoRates.unitDouble B := by
    change (TwoRates.unitMix ⊗ₘ poissonKernel Unit) (A2 ×ˢ B) = _
    rw [Measure.compProd_apply_prod hA2meas hBmeas]
    exact TwoRates.lintegral_restrict_unitMix_right hpoiss_meas
  have hQ1_pos : 0 < Q (A1 ×ˢ B) := by
    rw [hQ1]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by norm_num),
      TwoRates.poissonKernel_void_pos Kallenberg.Internal.PointProcesses.unit_dirac_isBoundedlyFinite⟩
  have hQ2_pos : 0 < Q (A2 ×ˢ B) := by
    rw [hQ2]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.ofReal_pos.mpr (by norm_num),
      TwoRates.poissonKernel_void_pos TwoRates.unitDouble_isBoundedlyFinite⟩
  have hpair_meas : Measurable fun ω : Ω ↦ (H ω, id ω) :=
    hH.directing.measurable.prodMk measurable_id
  have hP1_eq : P {ω : Ω | H ω ∈ A1 ∧ id ω ∈ B} = Q (A1 ×ˢ B) := by
    rw [← hjoint.map_eq]
    exact (Measure.map_apply hpair_meas (hA1meas.prod hBmeas)).symm
  have hP2_eq : P {ω : Ω | H ω ∈ A2 ∧ id ω ∈ B} = Q (A2 ×ˢ B) := by
    rw [← hjoint.map_eq]
    exact (Measure.map_apply hpair_meas (hA2meas.prod hBmeas)).symm
  obtain ⟨ω₁, hω₁⟩ :=
    nonempty_of_measure_ne_zero (by rw [hP1_eq]; exact hQ1_pos.ne')
  obtain ⟨ω₂, hω₂⟩ :=
    nonempty_of_measure_ne_zero (by rw [hP2_eq]; exact hQ2_pos.ne')
  have hω₁_zero : ω₁ = 0 := Measure.measure_univ_eq_zero.mp hω₁.2
  have hω₂_zero : ω₂ = 0 := Measure.measure_univ_eq_zero.mp hω₂.2
  have h1 : H 0 Set.univ = 1 := by
    simpa [hω₁_zero, A1] using hω₁.1
  have h2 : H 0 Set.univ = 2 := by
    simpa [hω₂_zero, A2] using hω₂.1
  rw [h1] at h2
  exact absurd h2 (by norm_num)

end Kallenberg.Internal.ParticleSystems
