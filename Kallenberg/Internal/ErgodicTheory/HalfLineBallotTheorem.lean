/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.CouplingENNReal
public import Kallenberg.Internal.ErgodicTheory.CouplingUniformExtension
public import Kallenberg.Internal.ErgodicTheory.HalfLineMeasureShifts
public import Kallenberg.Internal.ErgodicTheory.FlowErgodicAverages
public import Kallenberg.Internal.ErgodicTheory.SingularMeasureContactSet
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields

/-! # Auxiliary results: The ballot theorem on the half-line

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.BallotTheorems`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u

namespace Kallenberg.Internal.ErgodicTheory

local instance sigmaFinite_lebesgueNNReal_halfLineBallot : SigmaFinite lebesgueNNReal :=
  Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- The rational supremum of the normalized half-line masses of a measure on `[0, ∞)`. It equals
the supremum over all positive real times. -/
private noncomputable def halfLineMaxAverageRat (μ : Measure ℝ≥0) : ℝ≥0∞ :=
  ⨆ (q : ℚ≥0) (_ : (0 : ℝ≥0) < (q : ℝ≥0)), ((q : ℝ≥0) : ℝ≥0∞)⁻¹ * μ (Set.Icc 0 (q : ℝ≥0))

/-- The rational supremum of the normalized half-line masses equals the supremum over all
positive times. -/
private lemma halfLineMaxAverageRat_eq_iSup (μ : Measure ℝ≥0) :
    halfLineMaxAverageRat μ = ⨆ (t : ℝ≥0) (_ : 0 < t), (t : ℝ≥0∞)⁻¹ * μ (Set.Icc 0 t) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun q ↦ iSup_le fun hq ↦ ?_
    exact le_iSup₂_of_le q hq le_rfl
  · refine iSup_le fun t ↦ iSup_le fun ht ↦ ?_
    by_cases htop : halfLineMaxAverageRat μ = ∞
    · rw [htop]
      exact le_top
    · have hfin : halfLineMaxAverageRat μ < ∞ := lt_top_iff_ne_top.2 htop
      refine ENNReal.le_of_forall_pos_le_add ?_
      intro ε hε _
      let M : ℝ≥0 := (halfLineMaxAverageRat μ).toNNReal
      have hM : (M : ℝ≥0∞) = halfLineMaxAverageRat μ := ENNReal.coe_toNNReal htop
      let δ : ℝ≥0 := ε / (M + 1)
      have hδpos : 0 < δ := div_pos hε (by positivity)
      have h1δ : (1 : ℝ) < 1 + (δ : ℝ) := by
        have : (0 : ℝ) < δ := hδpos
        linarith
      have htpos : (0 : ℝ) < t := by exact_mod_cast ht
      have ht1δ : (t : ℝ) < (t : ℝ) * (1 + (δ : ℝ)) := by
        simpa using mul_lt_mul_of_pos_left h1δ htpos
      obtain ⟨q, htq, hqlt⟩ := exists_rat_btwn ht1δ
      have hqpos : (0 : ℝ) < (q : ℝ) := lt_trans htpos htq
      let qnn : ℚ≥0 := ⟨q, by exact_mod_cast hqpos.le⟩
      let qR : ℝ≥0 := (qnn : ℝ≥0)
      have hqnn_pos : (0 : ℝ≥0) < (qnn : ℝ≥0) := by
        have hqnn_real : (0 : ℝ) < (qnn : ℝ) := by simpa [qnn] using hqpos
        exact_mod_cast hqnn_real
      have hqRpos : 0 < qR := hqnn_pos
      have htqR : t ≤ qR := by
        change (t : ℝ) ≤ (qnn : ℝ)
        exact le_of_lt htq
      have hIcc : Set.Icc (0 : ℝ≥0) t ⊆ Set.Icc (0 : ℝ≥0) qR :=
        Set.Icc_subset_Icc_right htqR
      have hmass : μ (Set.Icc 0 t) ≤ μ (Set.Icc 0 qR) := measure_mono hIcc
      have h1 : (t : ℝ≥0∞)⁻¹ * μ (Set.Icc 0 t) ≤ (t : ℝ≥0∞)⁻¹ * μ (Set.Icc 0 qR) :=
        mul_le_mul_right hmass _
      have hqRtop : (qR : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
      have hqR0 : (qR : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast hqRpos.ne'
      have hsplit : (t : ℝ≥0∞)⁻¹ * μ (Set.Icc 0 qR) =
          ((qR : ℝ≥0∞) * (t : ℝ≥0∞)⁻¹) * ((qR : ℝ≥0∞)⁻¹ * μ (Set.Icc 0 qR)) := by
        have hmul : ((qR : ℝ≥0∞) * (t : ℝ≥0∞)⁻¹) * ((qR : ℝ≥0∞)⁻¹ * μ (Set.Icc 0 qR)) =
            ((qR : ℝ≥0∞) * (qR : ℝ≥0∞)⁻¹) * ((t : ℝ≥0∞)⁻¹ * μ (Set.Icc 0 qR)) := by
          ac_rfl
        rw [hmul, ENNReal.mul_inv_cancel hqR0 hqRtop, one_mul]
      have hratio : (qR : ℝ≥0∞) * (t : ℝ≥0∞)⁻¹ ≤ (1 : ℝ≥0∞) + (δ : ℝ≥0∞) := by
        have hcoeq : (qR : ℝ≥0∞) = ENNReal.ofReal (qR : ℝ) := ENNReal.ofReal_coe_nnreal.symm
        have hcoet : (t : ℝ≥0∞)⁻¹ = ENNReal.ofReal (t : ℝ)⁻¹ := by
          have htco : (t : ℝ≥0∞) = ENNReal.ofReal (t : ℝ) := ENNReal.ofReal_coe_nnreal.symm
          rw [htco, ENNReal.ofReal_inv_of_pos htpos]
        rw [hcoeq, hcoet, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
        have hle : (qR : ℝ) * (t : ℝ)⁻¹ ≤ 1 + (δ : ℝ) := by
          have htle : (qR : ℝ) ≤ (t : ℝ) * (1 + (δ : ℝ)) := le_of_lt hqlt
          calc (qR : ℝ) * (t : ℝ)⁻¹ ≤ ((t : ℝ) * (1 + (δ : ℝ))) * (t : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right htle (inv_nonneg.2 htpos.le)
            _ = 1 + (δ : ℝ) := by field_simp [htpos.ne']
        calc ENNReal.ofReal ((qR : ℝ) * (t : ℝ)⁻¹) ≤ ENNReal.ofReal (1 + (δ : ℝ)) :=
              ENNReal.ofReal_le_ofReal hle
          _ = (1 : ℝ≥0∞) + (δ : ℝ≥0∞) := by
              rw [ENNReal.ofReal_add zero_le_one (NNReal.coe_nonneg _),
                ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
      have hrat_le_M : (qR : ℝ≥0∞)⁻¹ * μ (Set.Icc 0 qR) ≤ halfLineMaxAverageRat μ := by
        unfold halfLineMaxAverageRat
        exact le_iSup₂_of_le qnn hqnn_pos le_rfl
      have h2 : (t : ℝ≥0∞)⁻¹ * μ (Set.Icc 0 qR) ≤
          ((1 : ℝ≥0∞) + (δ : ℝ≥0∞)) * halfLineMaxAverageRat μ := by
        rw [hsplit]
        exact mul_le_mul' hratio hrat_le_M
      have hδM : δ * M ≤ ε := by
        calc δ * M ≤ δ * (M + 1) := mul_le_mul_of_nonneg_left (le_add_right le_rfl) (by positivity : (0 : ℝ≥0) ≤ δ)
          _ = ε := by
              change ε / (M + 1) * (M + 1) = ε
              exact div_mul_cancel₀ ε (by positivity : (M + 1 : ℝ≥0) ≠ 0)
      calc (t : ℝ≥0∞)⁻¹ * μ (Set.Icc 0 t)
          ≤ (t : ℝ≥0∞)⁻¹ * μ (Set.Icc 0 qR) := h1
        _ ≤ ((1 : ℝ≥0∞) + (δ : ℝ≥0∞)) * halfLineMaxAverageRat μ := h2
        _ = halfLineMaxAverageRat μ + (δ : ℝ≥0∞) * halfLineMaxAverageRat μ := by
              rw [add_mul, one_mul]
        _ = halfLineMaxAverageRat μ + (δ * M : ℝ≥0∞) := by
              simp [hM]
        _ ≤ halfLineMaxAverageRat μ + (ε : ℝ≥0∞) := by
              have hδM' : (δ * M : ℝ≥0∞) ≤ (ε : ℝ≥0∞) := by exact_mod_cast hδM
              exact add_le_add_right hδM' _

/-- The rational supremum is measurable as a function of the measure. -/
private lemma measurable_halfLineMaxAverageRat :
    Measurable (halfLineMaxAverageRat : Measure ℝ≥0 → ℝ≥0∞) := by
  unfold halfLineMaxAverageRat
  refine Measurable.iSup fun q : ℚ≥0 ↦ ?_
  by_cases hq : (0 : ℝ≥0) < (q : ℝ≥0)
  · have hEq : (fun μ : Measure ℝ≥0 ↦
        ⨆ (_ : (0 : ℝ≥0) < (q : ℝ≥0)), ((q : ℝ≥0) : ℝ≥0∞)⁻¹ * μ (Set.Icc 0 (q : ℝ≥0))) =
        fun μ : Measure ℝ≥0 ↦ ((q : ℝ≥0) : ℝ≥0∞)⁻¹ * μ (Set.Icc 0 (q : ℝ≥0)) := by
      funext μ
      simp [hq]
    rw [hEq]
    exact measurable_const.mul (Measure.measurable_coe measurableSet_Icc)
  · have hEq : (fun μ : Measure ℝ≥0 ↦
        ⨆ (_ : (0 : ℝ≥0) < (q : ℝ≥0)), ((q : ℝ≥0) : ℝ≥0∞)⁻¹ * μ (Set.Icc 0 (q : ℝ≥0))) =
        fun _ : Measure ℝ≥0 ↦ 0 := by
      funext μ
      simp [hq]
    rw [hEq]
    exact measurable_const

/-- The boundedly finite version of a random measure on `[0, ∞)`. -/
private noncomputable def bfmVersionOf {Ω : Type*} (ξ : Ω → Measure ℝ≥0) :
    Ω → BoundedlyFiniteMeasure ℝ≥0 :=
  fun ω ↦ (ξ ω).boundedlyFiniteVersion

/-- The boundedly finite version of a random measure is measurable. -/
private lemma measurable_bfmVersionOf {Ω : Type*} {m : MeasurableSpace Ω} {ξ : Ω → Measure ℝ≥0}
    (hξ : Measurable ξ) : Measurable (bfmVersionOf ξ) :=
  (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion (S := ℝ≥0)).comp hξ

/-- The boundedly finite version agrees with the original random measure almost surely. -/
private lemma ae_coe_bfmVersionOf {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P) :
    ∀ᵐ ω ∂P, (bfmVersionOf ξ ω : Measure ℝ≥0) = ξ ω := by
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω

/-- Half-line shifts on boundedly finite measures preserve the law of the boundedly finite
version of a stationary random measure. -/
private lemma measurePreserving_halfLineShiftBFM_map_bfmVersionOf {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P) (t : ℝ≥0) :
    MeasurePreserving (halfLineShiftBFM t) (P.map (bfmVersionOf ξ)) (P.map (bfmVersionOf ξ)) := by
  have hTmeas : Measurable (halfLineShiftBFM t) :=
    isMeasurableFlow_halfLineShiftBFM.measurable_uncurry.comp
      (measurable_id.prodMk measurable_const)
  have hval_meas : Measurable (fun μ : BoundedlyFiniteMeasure ℝ≥0 ↦ (μ : Measure ℝ≥0)) :=
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
  have hstat : ∀ t : ℝ≥0, IdentDistrib (fun ω ↦ (ξ ω).halfLineShift t) ξ P P :=
    (isStationaryOnHalfLine_map_coe_iff_identDistrib_halfLineShift).mp hst
  have hξ'meas : Measurable (bfmVersionOf ξ) := measurable_bfmVersionOf hξ.measurable
  have hae_comp : (fun ω ↦ ((bfmVersionOf ξ ω : BoundedlyFiniteMeasure ℝ≥0) : Measure ℝ≥0)) =ᵐ[P] ξ :=
    ae_coe_bfmVersionOf hξ
  have hae_shift : (fun ω ↦
        ((halfLineShiftBFM t (bfmVersionOf ξ ω) : BoundedlyFiniteMeasure ℝ≥0) : Measure ℝ≥0)) =ᵐ[P]
      fun ω ↦ (ξ ω).halfLineShift t := by
    filter_upwards [hae_comp] with ω hω
    simp [coe_halfLineShiftBFM, hω]
  have hmapval : Measure.map (fun μ : BoundedlyFiniteMeasure ℝ≥0 ↦ (μ : Measure ℝ≥0))
      (Measure.map (halfLineShiftBFM t) (Measure.map (bfmVersionOf ξ) P)) =
      Measure.map (fun μ : BoundedlyFiniteMeasure ℝ≥0 ↦ (μ : Measure ℝ≥0))
      (Measure.map (bfmVersionOf ξ) P) := by
    calc
      Measure.map (fun μ : BoundedlyFiniteMeasure ℝ≥0 ↦ (μ : Measure ℝ≥0))
          (Measure.map (halfLineShiftBFM t) (Measure.map (bfmVersionOf ξ) P))
          = Measure.map (fun ω ↦
              ((halfLineShiftBFM t (bfmVersionOf ξ ω) : BoundedlyFiniteMeasure ℝ≥0) : Measure ℝ≥0)) P := by
              rw [Measure.map_map hval_meas hTmeas,
                Measure.map_map (hval_meas.comp hTmeas) hξ'meas]
              rfl
      _ = Measure.map (fun ω ↦ (ξ ω).halfLineShift t) P := Measure.map_congr hae_shift
      _ = Measure.map ξ P := (hstat t).map_eq
      _ = Measure.map (fun ω ↦ ((bfmVersionOf ξ ω : BoundedlyFiniteMeasure ℝ≥0) : Measure ℝ≥0)) P :=
              (Measure.map_congr hae_comp).symm
      _ = Measure.map (fun μ : BoundedlyFiniteMeasure ℝ≥0 ↦ (μ : Measure ℝ≥0))
              (Measure.map (bfmVersionOf ξ) P) := by
              rw [Measure.map_map hval_meas hξ'meas]
              rfl
  exact ⟨hTmeas, BoundedlyFiniteMeasure.measurableEmbedding_val.map_injective hmapval⟩

/-- If every measurable set of a σ-field is a.e. equal to a measurable set of another σ-field,
then every measurable function for the first σ-field has an a.e. equal measurable version for
the second. -/
private lemma exists_measurable_ae_eq_of_ae_eq_sigma {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕₁ 𝓕₂ : MeasurableSpace Ω}
    (h : ∀ B, MeasurableSet[𝓕₂] B → ∃ A, MeasurableSet[𝓕₁] A ∧ A =ᵐ[P] B)
    {f : Ω → ℝ≥0∞} (hf : Measurable[𝓕₂] f) :
    ∃ g : Ω → ℝ≥0∞, Measurable[𝓕₁] g ∧ g =ᵐ[P] f := by
  classical
  let B : ℚ≥0 → Set Ω := fun q ↦ {ω | f ω ≤ ENNReal.ofReal ((q : ℝ≥0) : ℝ)}
  have hch : ∀ q : ℚ≥0, ∃ A : Set Ω, MeasurableSet[𝓕₁] A ∧ A =ᵐ[P] B q := by
    intro q
    exact h (B q) (measurableSet_le hf measurable_const)
  let A : ℚ≥0 → Set Ω := fun q ↦ Classical.choose (hch q)
  have hA_meas : ∀ q, MeasurableSet[𝓕₁] (A q) := fun q ↦ (Classical.choose_spec (hch q)).1
  have hA_ae : ∀ q, A q =ᵐ[P] B q := fun q ↦ (Classical.choose_spec (hch q)).2
  let g : Ω → ℝ≥0∞ := fun ω ↦ ⨅ q : ℚ≥0,
    if ω ∈ A q then ENNReal.ofReal ((q : ℝ≥0) : ℝ) else ∞
  have hg_meas : Measurable[𝓕₁] g := by
    refine Measurable.iInf fun q : ℚ≥0 ↦ ?_
    exact Measurable.ite (hA_meas q) measurable_const measurable_const
  refine ⟨g, hg_meas, ?_⟩
  let N : Set Ω := ⋃ q : ℚ≥0, {ω | (ω ∈ A q) ≠ (ω ∈ B q)}
  have hN : P N = 0 := by
    apply measure_iUnion_null
    intro q
    have hq : ∀ᵐ ω ∂P, (ω ∈ A q) = (ω ∈ B q) := hA_ae q
    have := ae_iff.mp hq
    simpa [N] using this
  have hg_eq_on : ∀ ω ∉ N, g ω = f ω := by
    intro ω hω
    have hAB : ∀ q : ℚ≥0, (ω ∈ A q) ↔ (ω ∈ B q) := by
      intro q
      have hnot : ω ∉ {ω | (ω ∈ A q) ≠ (ω ∈ B q)} := fun hmem ↦
        hω (Set.mem_iUnion.mpr ⟨q, hmem⟩)
      exact Iff.of_eq (not_ne_iff.mp hnot)
    let y : ℝ≥0∞ := f ω
    have hle : y ≤ g ω := by
      refine le_iInf fun q ↦ ?_
      by_cases hqA : ω ∈ A q
      · have hqB : ω ∈ B q := (hAB q).mp hqA
        have hy : y ≤ ENNReal.ofReal ((q : ℝ≥0) : ℝ) := hqB
        have hif : (if ω ∈ A q then ENNReal.ofReal ((q : ℝ≥0) : ℝ) else ∞) =
            ENNReal.ofReal ((q : ℝ≥0) : ℝ) := by simp [hqA]
        rw [hif]
        exact hy
      · have hif : (if ω ∈ A q then ENNReal.ofReal ((q : ℝ≥0) : ℝ) else ∞) = ∞ := by
          simp [hqA]
        rw [hif]
        exact le_top
    have hge : g ω ≤ y := by
      by_cases htop : y = ∞
      · rw [htop]
        exact le_top
      · let c : ℝ := y.toReal
        have hyc : ENNReal.ofReal c = y := ENNReal.ofReal_toReal htop
        have hex : ∀ n : ℕ, ∃ q : ℚ, c < (q : ℝ) ∧ (q : ℝ) < c + 1 / ((n : ℝ) + 1) := by
          intro n
          apply exists_rat_btwn
          have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        let qseq : ℕ → ℚ := fun n ↦ Classical.choose (hex n)
        have hqseq_gt : ∀ n, c < (qseq n : ℝ) := fun n ↦ (Classical.choose_spec (hex n)).1
        have hqseq_lt : ∀ n, (qseq n : ℝ) < c + 1 / ((n : ℝ) + 1) :=
          fun n ↦ (Classical.choose_spec (hex n)).2
        let qnn : ℕ → ℚ≥0 := fun n ↦
          ⟨qseq n, by
            have hpos : (0 : ℝ) < (qseq n : ℝ) :=
              lt_of_le_of_lt ENNReal.toReal_nonneg (hqseq_gt n)
            exact_mod_cast hpos.le⟩
        have htend_real : Tendsto (fun n : ℕ ↦ ((qnn n : ℝ≥0) : ℝ)) atTop (𝓝 c) := by
          have hup : Tendsto (fun n : ℕ ↦ c + 1 / ((n : ℝ) + 1)) atTop (𝓝 c) := by
            have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add c
            simpa using this
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
          · exact Filter.Eventually.of_forall fun n ↦ le_of_lt (hqseq_gt n)
          · exact Filter.Eventually.of_forall fun n ↦ by
              change (qseq n : ℝ) ≤ c + 1 / ((n : ℝ) + 1)
              exact le_of_lt (hqseq_lt n)
        have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((qnn n : ℝ≥0) : ℝ)) atTop (𝓝 y) := by
          have hcomp := ENNReal.continuous_ofReal.tendsto c |>.comp htend_real
          simpa [hyc, Function.comp_def] using hcomp
        refine ge_of_tendsto htend ?_
        refine Filter.Eventually.of_forall fun n ↦ ?_
        have hmemB : ω ∈ B (qnn n) := by
          show y ≤ ENNReal.ofReal ((qnn n : ℝ≥0) : ℝ)
          rw [← hyc]
          exact ENNReal.ofReal_le_ofReal (le_of_lt (hqseq_gt n))
        have hmemA : ω ∈ A (qnn n) := (hAB (qnn n)).mpr hmemB
        have hle_term : g ω ≤ ENNReal.ofReal ((qnn n : ℝ≥0) : ℝ) := by
          have h := iInf_le (fun q : ℚ≥0 ↦
            if ω ∈ A q then ENNReal.ofReal ((q : ℝ≥0) : ℝ) else ∞) (qnn n)
          simpa [g, hmemA] using h
        exact hle_term
    exact le_antisymm hge hle
  have hcompl : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]
    simpa using hN
  filter_upwards [hcompl] with ω hω
  exact hg_eq_on ω hω

/-- Conditional expectations for two σ-fields that agree almost surely coincide. -/
private lemma condLExp_ae_eq_of_ae_eq_sigmas {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕₁ 𝓕₂ : MeasurableSpace Ω}
    (h₁ : 𝓕₁ ≤ m) (h₂ : 𝓕₂ ≤ m)
    (h₁₂ : ∀ A, MeasurableSet[𝓕₁] A → ∃ B, MeasurableSet[𝓕₂] B ∧ A =ᵐ[P] B)
    (h₂₁ : ∀ B, MeasurableSet[𝓕₂] B → ∃ A, MeasurableSet[𝓕₁] A ∧ B =ᵐ[P] A)
    (φ : Ω → ℝ≥0∞) :
    P⁻[φ | 𝓕₁] =ᵐ[P] P⁻[φ | 𝓕₂] := by
  have hZ₂ : Measurable[𝓕₂] (P⁻[φ | 𝓕₂]) := measurable_condLExp 𝓕₂ P φ
  obtain ⟨g, hg_meas, hg_ae⟩ := exists_measurable_ae_eq_of_ae_eq_sigma
    (fun B hB ↦ by
      obtain ⟨A, hA, hBA⟩ := h₂₁ B hB
      exact ⟨A, hA, hBA.symm⟩) hZ₂
  have hg_cond : g =ᵐ[P] P⁻[φ | 𝓕₁] := by
    refine ae_eq_condLExp h₁ P φ hg_meas ?_
    intro A hA
    obtain ⟨B, hB, hAB⟩ := h₁₂ A hA
    have h1 : ∫⁻ ω in A, g ω ∂P = ∫⁻ ω in A, P⁻[φ | 𝓕₂] ω ∂P := by
      refine setLIntegral_congr_fun_ae (h₁ A hA) ?_
      filter_upwards [hg_ae] with ω hω _
      exact hω
    have h2 : ∫⁻ ω in A, P⁻[φ | 𝓕₂] ω ∂P = ∫⁻ ω in B, P⁻[φ | 𝓕₂] ω ∂P :=
      setLIntegral_congr hAB
    have h3 : ∫⁻ ω in B, P⁻[φ | 𝓕₂] ω ∂P = ∫⁻ ω in B, φ ω ∂P :=
      setLIntegral_condLExp h₂ P φ hB
    have h4 : ∫⁻ ω in B, φ ω ∂P = ∫⁻ ω in A, φ ω ∂P :=
      setLIntegral_congr hAB.symm
    rw [h1, h2, h3, h4]
  filter_upwards [hg_cond, hg_ae] with ω hω1 hω2
  exact hω1.symm.trans hω2

/-- Conditional expectations for the invariant σ-field of the half-line shifts, computed on all
measures or on measures finite on bounded sets, agree almost surely. -/
private lemma condLExp_ae_eq_halfLineInvariants {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (φ : Ω → ℝ≥0∞) :
    P⁻[φ | (MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ] =ᵐ[P]
      P⁻[φ | (MeasurableSpace.jointInvariants halfLineShiftBFM).comap (bfmVersionOf ξ)] := by
  let 𝓖₁ : MeasurableSpace Ω := (MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ
  let 𝓖₂ : MeasurableSpace Ω :=
    (MeasurableSpace.jointInvariants halfLineShiftBFM).comap (bfmVersionOf ξ)
  have h₁ : 𝓖₁ ≤ m :=
    (MeasurableSpace.comap_mono (jointInvariants_le Measure.halfLineShift)).trans
      hξ.measurable.comap_le
  have h₂ : 𝓖₂ ≤ m :=
    (MeasurableSpace.comap_mono (jointInvariants_le halfLineShiftBFM)).trans
      (measurable_bfmVersionOf hξ.measurable).comap_le
  have h₁₂ : ∀ A, MeasurableSet[𝓖₁] A → ∃ B, MeasurableSet[𝓖₂] B ∧ A =ᵐ[P] B := by
    intro A hA
    obtain ⟨I, hI, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    let J : Set (BoundedlyFiniteMeasure ℝ≥0) := {μ | (μ : Measure ℝ≥0) ∈ I}
    have hImeas : MeasurableSet I := (measurableSet_jointInvariants_iff.mp hI).1
    have hIinv : ∀ t : ℝ≥0, Measure.halfLineShift t ⁻¹' I = I :=
      (measurableSet_jointInvariants_iff.mp hI).2
    have hJmeas : MeasurableSet J :=
      BoundedlyFiniteMeasure.measurableEmbedding_val.measurable hImeas
    have hJinv : ∀ t : ℝ≥0, halfLineShiftBFM t ⁻¹' J = J := by
      intro t
      ext μ
      change (halfLineShiftBFM t μ : Measure ℝ≥0) ∈ I ↔ (μ : Measure ℝ≥0) ∈ I
      rw [coe_halfLineShiftBFM]
      exact Set.ext_iff.mp (hIinv t) (μ : Measure ℝ≥0)
    have hJ : MeasurableSet[MeasurableSpace.jointInvariants halfLineShiftBFM] J :=
      measurableSet_jointInvariants_iff.mpr ⟨hJmeas, hJinv⟩
    refine ⟨(bfmVersionOf ξ) ⁻¹' J, ?_, ?_⟩
    · exact MeasurableSpace.measurableSet_comap.mpr ⟨J, hJ, rfl⟩
    · exact preimage_ae_eq_preimage_boundedlyFiniteVersion hξ I
  have h₂₁ : ∀ B, MeasurableSet[𝓖₂] B → ∃ A, MeasurableSet[𝓖₁] A ∧ B =ᵐ[P] A := by
    intro B hB
    obtain ⟨J, hJ, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
    have hJmeas : MeasurableSet J := (measurableSet_jointInvariants_iff.mp hJ).1
    have hJinv : ∀ t : ℝ≥0, halfLineShiftBFM t ⁻¹' J = J :=
      (measurableSet_jointInvariants_iff.mp hJ).2
    let I : Set (Measure ℝ≥0) := halfLineInvariantLift J
    have hImeas : MeasurableSet I := measurableSet_halfLineInvariantLift hJmeas
    have hIinv : ∀ t : ℝ≥0, Measure.halfLineShift t ⁻¹' I = I :=
      preimage_halfLineInvariantLift_eq hJinv
    have hI : MeasurableSet[MeasurableSpace.jointInvariants Measure.halfLineShift] I :=
      measurableSet_jointInvariants_iff.mpr ⟨hImeas, hIinv⟩
    refine ⟨ξ ⁻¹' I, ?_, ?_⟩
    · exact MeasurableSpace.measurableSet_comap.mpr ⟨I, hI, rfl⟩
    · exact preimage_halfLineInvariantLift_ae_eq hξ hJinv
  exact condLExp_ae_eq_of_ae_eq_sigmas h₁ h₂ h₁₂ h₂₁ φ

/-- Bounds on the time integral of the mass of `(s, s + 1]` against a measure finite on bounded
sets. -/
private lemma halfLine_integral_measure_Ioc_bounds (μ : Measure ℝ≥0) (hμ : μ.IsBoundedlyFinite)
    (t : ℝ≥0) :
    (1 ≤ t → μ (Set.Ioc 0 t) - μ (Set.Ioc 0 1) ≤
      ∫⁻ s in Set.Ioc 0 t, μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal) ∧
    ∫⁻ s in Set.Ioc 0 t, μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal ≤ μ (Set.Ioc 0 (t + 1)) := by
  let : SigmaFinite μ := Measure.sigmaFinite_of_isBoundedlyFinite μ
  let G : ℝ≥0 → ℝ≥0 → ℝ≥0∞ := fun s x ↦
    if s ∈ Set.Ioc 0 t ∧ x ∈ Set.Ioc s (s + 1) then 1 else 0
  have hG_meas : Measurable (Function.uncurry G) := by
    have hE : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 ∈ Set.Ioc 0 t ∧ p.2 ∈ Set.Ioc p.1 (p.1 + 1)} := by
      have h1 : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 < p.2} :=
        (isOpen_lt continuous_fst continuous_snd).measurableSet
      have h2 : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.2 ≤ p.1 + 1} :=
        (isClosed_le continuous_snd (continuous_fst.add continuous_const)).measurableSet
      have h3 : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.1 ∈ Set.Ioc 0 t} :=
        MeasurableSet.preimage measurableSet_Ioc measurable_fst
      have h4 : MeasurableSet {p : ℝ≥0 × ℝ≥0 | p.2 ∈ Set.Ioc p.1 (p.1 + 1)} := by
        simpa only [Set.mem_Ioc, Set.ofPred_and] using h1.inter h2
      exact h3.inter h4
    have huncurry : Function.uncurry G =
        (fun p : ℝ≥0 × ℝ≥0 ↦
          if p.1 ∈ Set.Ioc 0 t ∧ p.2 ∈ Set.Ioc p.1 (p.1 + 1) then (1 : ℝ≥0∞) else 0) := rfl
    rw [huncurry]
    exact Measurable.ite hE measurable_const measurable_const
  have hswap := lintegral_lintegral_swap (μ := lebesgueNNReal) (ν := μ) (f := G) hG_meas.aemeasurable
  have hL : ∫⁻ s, ∫⁻ x, G s x ∂μ ∂lebesgueNNReal =
      ∫⁻ s in Set.Ioc 0 t, μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal := by
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Set.Ioc 0 t
    · have hG_s : (fun x ↦ G s x) = (Set.Ioc s (s + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        funext x
        by_cases hx : x ∈ Set.Ioc s (s + 1)
        · have hcond : s ∈ Set.Ioc 0 t ∧ x ∈ Set.Ioc s (s + 1) := ⟨hs, hx⟩
          have hGval : G s x = 1 := by
            unfold G
            exact ite_eq_left hcond
          rw [Set.indicator_of_mem hx, hGval]
        · have hcond : ¬ (s ∈ Set.Ioc 0 t ∧ x ∈ Set.Ioc s (s + 1)) := fun h ↦ hx h.2
          have hGval : G s x = 0 := by
            unfold G
            exact ite_eq_right hcond
          rw [Set.indicator_of_notMem hx, hGval]
      rw [Set.indicator_of_mem hs, hG_s,
        lintegral_indicator measurableSet_Ioc (fun _ ↦ (1 : ℝ≥0∞)), setLIntegral_one]
    · have hG_s : (fun x ↦ G s x) = fun _ ↦ (0 : ℝ≥0∞) := by
        funext x
        have hcond : ¬ (s ∈ Set.Ioc 0 t ∧ x ∈ Set.Ioc s (s + 1)) := fun h ↦ hs h.1
        unfold G
        exact ite_eq_right hcond
      rw [Set.indicator_of_notMem hs, hG_s, lintegral_zero]
  let S : ℝ≥0 → Set ℝ≥0 := fun x ↦ {s : ℝ≥0 | s ∈ Set.Ioc 0 t ∧ x ∈ Set.Ioc s (s + 1)}
  have hS_meas : ∀ x, MeasurableSet (S x) := by
    intro x
    have h1 : MeasurableSet {s : ℝ≥0 | s < x} :=
      (isOpen_lt continuous_id continuous_const).measurableSet
    have h2 : MeasurableSet {s : ℝ≥0 | x ≤ s + 1} :=
      (isClosed_le continuous_const (continuous_id.add continuous_const)).measurableSet
    have hEq : S x = Set.Ioc 0 t ∩ ({s : ℝ≥0 | s < x} ∩ {s : ℝ≥0 | x ≤ s + 1}) := by
      ext s
      simp [S, Set.mem_Ioc, Set.mem_inter_iff, and_assoc]
    rw [hEq]
    exact measurableSet_Ioc.inter (h1.inter h2)
  have hinner_eq : ∀ x : ℝ≥0, ∫⁻ s, G s x ∂lebesgueNNReal = lebesgueNNReal (S x) := by
    intro x
    have hG_x : (fun s : ℝ≥0 ↦ G s x) = (S x).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      funext s
      by_cases hs : s ∈ S x
      · have hcond : s ∈ Set.Ioc 0 t ∧ x ∈ Set.Ioc s (s + 1) := hs
        have hGval : G s x = 1 := by
          unfold G
          exact ite_eq_left hcond
        rw [Set.indicator_of_mem hs, hGval]
      · have hcond : ¬ (s ∈ Set.Ioc 0 t ∧ x ∈ Set.Ioc s (s + 1)) := fun h ↦ hs h
        have hGval : G s x = 0 := by
          unfold G
          exact ite_eq_right hcond
        rw [Set.indicator_of_notMem hs, hGval]
    rw [hG_x, lintegral_indicator (hS_meas x) (fun _ ↦ (1 : ℝ≥0∞)), setLIntegral_one]
  have hEqInt : ∫⁻ s in Set.Ioc 0 t, μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal =
      ∫⁻ x, lebesgueNNReal (S x) ∂μ := by
    rw [← hL, hswap]
    exact lintegral_congr hinner_eq
  have hupper : ∫⁻ s in Set.Ioc 0 t, μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal ≤
      μ (Set.Ioc 0 (t + 1)) := by
    rw [hEqInt]
    have hpoint : ∀ x : ℝ≥0, lebesgueNNReal (S x) ≤
        (Set.Ioc 0 (t + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
      intro x
      by_cases hx : x ∈ Set.Ioc 0 (t + 1)
      · rw [Set.indicator_of_mem hx]
        have hsub : S x ⊆ Set.Ico (x - 1) x := by
          intro s hs
          have hxs : x ∈ Set.Ioc s (s + 1) := hs.2
          refine ⟨?_, hxs.1⟩
          exact tsub_le_iff_right.mpr hxs.2
        calc lebesgueNNReal (S x) ≤ lebesgueNNReal (Set.Ico (x - 1) x) := measure_mono hsub
          _ = (x : ℝ≥0∞) - ((x - 1 : ℝ≥0) : ℝ≥0∞) :=
              Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico (x - 1) x
          _ ≤ 1 := by
              rw [tsub_le_iff_right]
              have hle : x ≤ 1 + (x - 1) := le_add_tsub
              have hcoe : ((1 + (x - 1) : ℝ≥0) : ℝ≥0∞) =
                  1 + ((x - 1 : ℝ≥0) : ℝ≥0∞) := by
                rw [ENNReal.coe_add, ENNReal.coe_one]
              rw [← hcoe]
              exact ENNReal.coe_le_coe.mpr hle
      · rw [Set.indicator_of_notMem hx]
        have hemp : S x = ∅ := by
          ext s
          constructor
          · intro hs
            exfalso
            apply hx
            exact ⟨lt_trans hs.1.1 hs.2.1, le_trans hs.2.2 (add_le_add_left hs.1.2 1)⟩
          · intro hs
            simp at hs
        rw [hemp, measure_empty]
    calc ∫⁻ x, lebesgueNNReal (S x) ∂μ
        ≤ ∫⁻ x, (Set.Ioc 0 (t + 1)).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ := lintegral_mono hpoint
      _ = μ (Set.Ioc 0 (t + 1)) := lintegral_indicator_one measurableSet_Ioc
  have hlower : 1 ≤ t → μ (Set.Ioc 0 t) - μ (Set.Ioc 0 1) ≤
      ∫⁻ s in Set.Ioc 0 t, μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal := by
    intro ht
    rw [hEqInt]
    have hsum : μ (Set.Ioc 0 t) = μ (Set.Ioc 0 1) + μ (Set.Ioc 1 t) := by
      have hunion : Set.Ioc (0 : ℝ≥0) 1 ∪ Set.Ioc 1 t = Set.Ioc 0 t :=
        Set.Ioc_union_Ioc_eq_Ioc zero_le_one ht
      rw [← hunion, measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
    have hfin1 : μ (Set.Ioc 0 1) ≠ ∞ :=
      (hμ.measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 1)).ne
    have hsub : μ (Set.Ioc 0 t) - μ (Set.Ioc 0 1) = μ (Set.Ioc 1 t) := by
      rw [hsum, ENNReal.add_sub_cancel_left hfin1]
    rw [hsub, ← lintegral_indicator_one measurableSet_Ioc]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Set.Ioc 1 t
    · rw [Set.indicator_of_mem hx]
      have hsubS : Set.Ico (x - 1) x ⊆ S x := by
        intro s hs
        have hx1 : 1 < x := hx.1
        have hxle : x ≤ t := hx.2
        have hspos : 0 < x - 1 := tsub_pos_of_lt hx1
        have h0s : 0 < s := lt_of_lt_of_le hspos hs.1
        have hst : s ≤ t := le_trans (le_of_lt hs.2) hxle
        refine ⟨⟨h0s, hst⟩, ⟨hs.2, ?_⟩⟩
        exact tsub_le_iff_right.mp hs.1
      have hIco : lebesgueNNReal (Set.Ico (x - 1) x) = 1 := by
        rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico]
        have heq : x - (x - 1) = 1 := tsub_tsub_cancel_of_le (le_of_lt hx.1)
        calc (x : ℝ≥0∞) - ((x - 1 : ℝ≥0) : ℝ≥0∞)
            = ((x - (x - 1) : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_sub).symm
          _ = 1 := by rw [heq, ENNReal.coe_one]
      calc (1 : ℝ≥0∞) = lebesgueNNReal (Set.Ico (x - 1) x) := hIco.symm
        _ ≤ lebesgueNNReal (S x) := measure_mono hsubS
    · rw [Set.indicator_of_notMem hx]
      exact bot_le
  exact ⟨hlower, hupper⟩

/-- The inverse of a positive real number tends to zero along `atTop`, even in `[0, ∞]`. -/
private lemma tendsto_inv_nnreal_to_real_top :
    Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ≥0 ↦ (t⁻¹ : ℝ≥0)) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h2 : Tendsto (fun t : ℝ≥0 ↦ ((t⁻¹ : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) :=
    ENNReal.continuous_coe.tendsto 0 |>.comp h1
  refine h2.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℝ≥0)] with t ht
  exact ENNReal.coe_inv ht

/-- `t⁻¹ (t - 1)` tends to `1` in `[0, ∞]`. -/
private lemma tendsto_inv_mul_tsub_one :
    Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ * ((t - 1 : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ≥0 ↦ (1 : ℝ≥0∞) - (t : ℝ≥0∞)⁻¹) atTop (𝓝 1) := by
    have hcont := (ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto (0 : ℝ≥0∞)
    simpa [Function.comp_def] using hcont.comp tendsto_inv_nnreal_to_real_top
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
  have hteq : ((t - 1 : ℝ≥0) : ℝ≥0∞) + 1 = (t : ℝ≥0∞) := by
    rw [← ENNReal.coe_one, ← ENNReal.coe_add, tsub_add_cancel_of_le ht]
  have htpos : (0 : ℝ≥0) < t := lt_of_lt_of_le zero_lt_one ht
  have ht0 : (t : ℝ≥0∞) ≠ 0 := by exact_mod_cast htpos.ne'
  have htop : (t : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hsum : (t : ℝ≥0∞)⁻¹ * ((t - 1 : ℝ≥0) : ℝ≥0∞) + (t : ℝ≥0∞)⁻¹ = 1 := by
    calc (t : ℝ≥0∞)⁻¹ * ((t - 1 : ℝ≥0) : ℝ≥0∞) + (t : ℝ≥0∞)⁻¹
        = (t : ℝ≥0∞)⁻¹ * (((t - 1 : ℝ≥0) : ℝ≥0∞) + 1) := by rw [mul_add, mul_one]
      _ = (t : ℝ≥0∞)⁻¹ * (t : ℝ≥0∞) := by rw [hteq]
      _ = 1 := ENNReal.inv_mul_cancel ht0 htop
  have hinvtop : (t : ℝ≥0∞)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.mpr ht0
  rw [← hsum, ENNReal.add_sub_cancel_right hinvtop]

/-- `t - 1` tends to infinity as `t` does in `ℝ≥0`. -/
private lemma tendsto_sub_one_atTop : Tendsto (fun t : ℝ≥0 ↦ t - 1) atTop atTop := by
  rw [tendsto_atTop]
  intro R
  filter_upwards [eventually_ge_atTop (R + 1)] with t ht
  exact le_tsub_of_add_le_right ht

/-- If the time average of the shifted unit-interval masses converges to `L`, then the
normalized masses of `(0, t]` converge to `L`. -/
private lemma tendsto_inv_mul_measure_Ioc_of_tendsto_average
    {μ : Measure ℝ≥0} (hμ : μ.IsBoundedlyFinite) {L : ℝ≥0∞}
    (hlim : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ *
      ∫⁻ s in Set.Ioc 0 t, μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ * μ (Set.Ioc 0 t)) atTop (𝓝 L) := by
  let A : ℝ≥0 → ℝ≥0∞ := fun t ↦
    (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 t, μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal
  let Z : ℝ≥0 → ℝ≥0∞ := fun t ↦ (t : ℝ≥0∞)⁻¹ * μ (Set.Ioc 0 t)
  have hX1fin : μ (Set.Ioc 0 1) ≠ ∞ :=
    (hμ.measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 1)).ne
  have hX1lim : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ * μ (Set.Ioc 0 1)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.mul tendsto_inv_nnreal_to_real_top (Or.inr hX1fin)
      tendsto_const_nhds (Or.inr ENNReal.zero_ne_top)
    simpa using h
  have hhigh : Tendsto (fun t : ℝ≥0 ↦ A t + (t : ℝ≥0∞)⁻¹ * μ (Set.Ioc 0 1)) atTop (𝓝 L) := by
    have h := hlim.add hX1lim
    simpa [A] using h
  have hcomp : Tendsto (fun t : ℝ≥0 ↦ ((t - 1 : ℝ≥0) : ℝ≥0∞)⁻¹ *
      ∫⁻ s in Set.Ioc 0 (t - 1), μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal) atTop (𝓝 L) :=
    hlim.comp tendsto_sub_one_atTop
  have hprod := ENNReal.Tendsto.mul tendsto_inv_mul_tsub_one (Or.inl one_ne_zero)
    hcomp (Or.inr ENNReal.one_ne_top)
  have hlow : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ *
      ∫⁻ s in Set.Ioc 0 (t - 1), μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal) atTop (𝓝 L) := by
    have hprod' : Tendsto (fun t : ℝ≥0 ↦
        ((t : ℝ≥0∞)⁻¹ * ((t - 1 : ℝ≥0) : ℝ≥0∞)) *
          (((t - 1 : ℝ≥0) : ℝ≥0∞)⁻¹ *
            ∫⁻ s in Set.Ioc 0 (t - 1), μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal))
        atTop (𝓝 L) := by
      simpa using hprod
    refine hprod'.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ≥0)] with t ht
    have htpos : 0 < t - 1 := tsub_pos_of_lt ht
    have hsub0 : ((t - 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast htpos.ne'
    have hsubtop : ((t - 1 : ℝ≥0) : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
    calc ((t : ℝ≥0∞)⁻¹ * ((t - 1 : ℝ≥0) : ℝ≥0∞)) *
            (((t - 1 : ℝ≥0) : ℝ≥0∞)⁻¹ *
              ∫⁻ s in Set.Ioc 0 (t - 1), μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal)
        = (t : ℝ≥0∞)⁻¹ * (((t - 1 : ℝ≥0) : ℝ≥0∞) *
            (((t - 1 : ℝ≥0) : ℝ≥0∞)⁻¹ *
              ∫⁻ s in Set.Ioc 0 (t - 1), μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal)) := by
            rw [mul_assoc]
      _ = (t : ℝ≥0∞)⁻¹ *
            ∫⁻ s in Set.Ioc 0 (t - 1), μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal := by
            rw [ENNReal.mul_inv_cancel_left hsub0 hsubtop]
  have hbounds : ∀ᶠ t : ℝ≥0 in atTop, (t : ℝ≥0∞)⁻¹ *
      ∫⁻ s in Set.Ioc 0 (t - 1), μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal ≤ Z t ∧
      Z t ≤ A t + (t : ℝ≥0∞)⁻¹ * μ (Set.Ioc 0 1) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ≥0)] with t ht2
    have ht1 : (1 : ℝ≥0) ≤ t := le_trans (by norm_num : (1 : ℝ≥0) ≤ 2) ht2
    have htsubadd : (t - 1 : ℝ≥0) + 1 = t := tsub_add_cancel_of_le ht1
    have hlowZ : (t : ℝ≥0∞)⁻¹ *
        ∫⁻ s in Set.Ioc 0 (t - 1), μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal ≤ Z t := by
      have hI := (halfLine_integral_measure_Ioc_bounds μ hμ (t - 1)).2
      rw [htsubadd] at hI
      exact mul_le_mul_right hI _
    have hupperZ : Z t ≤ A t + (t : ℝ≥0∞)⁻¹ * μ (Set.Ioc 0 1) := by
      have hlowI := (halfLine_integral_measure_Ioc_bounds μ hμ t).1 ht1
      have hX1le : μ (Set.Ioc 0 1) ≤ μ (Set.Ioc 0 t) :=
        measure_mono (Set.Ioc_subset_Ioc_right ht1)
      have hXt_le : μ (Set.Ioc 0 t) ≤
          ∫⁻ s in Set.Ioc 0 t, μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal + μ (Set.Ioc 0 1) := by
        have hadd := add_le_add_left hlowI (μ (Set.Ioc 0 1))
        rwa [tsub_add_cancel_of_le hX1le] at hadd
      calc Z t = (t : ℝ≥0∞)⁻¹ * μ (Set.Ioc 0 t) := rfl
        _ ≤ (t : ℝ≥0∞)⁻¹ *
              (∫⁻ s in Set.Ioc 0 t, μ (Set.Ioc s (s + 1)) ∂lebesgueNNReal +
                μ (Set.Ioc 0 1)) := mul_le_mul_right hXt_le _
        _ = A t + (t : ℝ≥0∞)⁻¹ * μ (Set.Ioc 0 1) := by rw [mul_add]
    exact ⟨hlowZ, hupperZ⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    (hbounds.mono fun _ ht ↦ ht.1) (hbounds.mono fun _ ht ↦ ht.2)

/-- For a stationary random measure on `[0, ∞)`, `t⁻¹ ξ [0, t]` converges almost surely to the
half-line sample intensity. -/
private lemma ae_tendsto_halfLineMeasure_Icc_div_sampleIntensity {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ * ξ ω (Set.Icc 0 t)) atTop
      (𝓝 (halfLineSampleIntensity ξ P ω)) := by
  let ξ' := bfmVersionOf ξ
  let g : BoundedlyFiniteMeasure ℝ≥0 → ℝ≥0∞ := fun μ ↦ (μ : Measure ℝ≥0) (Set.Ioc 0 1)
  have hξ'meas : Measurable ξ' := measurable_bfmVersionOf hξ.measurable
  have hg : Measurable g :=
    (Measure.measurable_coe measurableSet_Ioc).comp
      BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
  have hTξ' : ∀ t : ℝ≥0, MeasurePreserving (halfLineShiftBFM t) (P.map ξ') (P.map ξ') :=
    fun t ↦ measurePreserving_halfLineShiftBFM_map_bfmVersionOf hξ hst t
  have hfl := Kallenberg.Internal.ErgodicTheory.ae_tendsto_inv_mul_setLIntegral_condLExp_jointInvariants
    hξ'meas isMeasurableFlow_halfLineShiftBFM hTξ' hg
  have hg_shift : ∀ (ω : Ω) (s : ℝ≥0),
      g (halfLineShiftBFM s (ξ' ω)) = (ξ' ω : Measure ℝ≥0) (Set.Ioc s (s + 1)) := by
    intro ω s
    dsimp only [g]
    rw [coe_halfLineShiftBFM, halfLineShift_apply s _ measurableSet_Ioc, Set.image_add_const_Ioc, zero_add, add_comm 1 s]
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ *
      ∫⁻ s in Set.Ioc 0 t, (ξ' ω : Measure ℝ≥0) (Set.Ioc s (s + 1)) ∂lebesgueNNReal) atTop
      (𝓝 (P⁻[fun ω ↦ g (ξ' ω) |
        (MeasurableSpace.jointInvariants halfLineShiftBFM).comap ξ'] ω)) := by
    filter_upwards [hfl] with ω hω
    refine hω.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    congr 1
    refine lintegral_congr fun s ↦ ?_
    exact hg_shift ω s
  have hae_div : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦
      (t : ℝ≥0∞)⁻¹ * (ξ' ω : Measure ℝ≥0) (Set.Ioc 0 t)) atTop
      (𝓝 (P⁻[fun ω ↦ g (ξ' ω) |
        (MeasurableSpace.jointInvariants halfLineShiftBFM).comap ξ'] ω)) := by
    filter_upwards [hae_lim] with ω hω
    exact tendsto_inv_mul_measure_Ioc_of_tendsto_average (ξ' ω).2 hω
  have hae_cond : ∀ᵐ ω ∂P,
      P⁻[fun ω ↦ g (ξ' ω) | (MeasurableSpace.jointInvariants halfLineShiftBFM).comap ξ'] ω =
        halfLineSampleIntensity ξ P ω := by
    have h1 : P⁻[fun ω ↦ g (ξ' ω) |
          (MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ] =ᵐ[P]
        P⁻[fun ω ↦ g (ξ' ω) |
          (MeasurableSpace.jointInvariants halfLineShiftBFM).comap ξ'] :=
      condLExp_ae_eq_halfLineInvariants hξ (fun ω ↦ g (ξ' ω))
    have h2 : P⁻[fun ω ↦ g (ξ' ω) |
          (MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ] =ᵐ[P]
        halfLineSampleIntensity ξ P := by
      rw [halfLineSampleIntensity]
      refine condLExp_congr_ae ?_
      filter_upwards [ae_coe_bfmVersionOf hξ,
        ae_measure_singleton_zero_of_isStationaryOnHalfLine hξ hst] with ω hω h0
      change (ξ' ω : Measure ℝ≥0) (Set.Ioc 0 1) = ξ ω (Set.Icc 0 1)
      rw [hω, ← measure_congr (Ioc_ae_eq_Icc' (b := 1) h0)]
    filter_upwards [h1, h2] with ω hω1 hω2
    exact hω1.symm.trans hω2
  have hae_switch : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : ℝ≥0∞)⁻¹ * (ξ' ω : Measure ℝ≥0) (Set.Ioc 0 t) =
        (t : ℝ≥0∞)⁻¹ * ξ ω (Set.Icc 0 t) := by
    filter_upwards [ae_coe_bfmVersionOf hξ,
      ae_measure_singleton_zero_of_isStationaryOnHalfLine hξ hst] with ω hω h0 t
    rw [hω, ← measure_congr (Ioc_ae_eq_Icc' (b := t) h0)]
  filter_upwards [hae_div, hae_cond, hae_switch] with ω hdiv hcond hsw
  have hdiv' : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ * ξ ω (Set.Icc 0 t)) atTop
      (𝓝 (P⁻[fun ω ↦ g (ξ' ω) |
        (MeasurableSpace.jointInvariants halfLineShiftBFM).comap ξ'] ω)) := by
    refine hdiv.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    exact hsw t
  rw [hcond] at hdiv'
  exact hdiv'

/-- The indicator of the contact condition at time zero for a measure finite on bounded sets. -/
private noncomputable def halfLineContactIndicator (r : ℝ)
    (μ : BoundedlyFiniteMeasure ℝ≥0) : ℝ≥0∞ :=
  by classical exact if ∀ u : ℝ≥0, (μ : Measure ℝ≥0).real (Set.Ioc 0 u) ≤ r * u then 1 else 0

/-- The contact condition at zero can be tested using rational interval masses. -/
private lemma halfLineContactIndicator_eq_one_iff (μ : BoundedlyFiniteMeasure ℝ≥0)
    {r : ℝ} (hr : 0 ≤ r) :
    halfLineContactIndicator r μ = 1 ↔
      ∀ q : ℚ≥0, (μ : Measure ℝ≥0) (Set.Ioc 0 (q : ℝ≥0)) ≤
        ENNReal.ofReal (r * (q : ℝ≥0)) := by
  have hcontact := contact_iff_forall_nnrat μ.2 hr 0
  simp only [zero_add, Set.Ioc_self, measureReal_empty, tsub_zero] at hcontact
  have hqr : (∀ q : ℚ≥0, (μ : Measure ℝ≥0).real (Set.Ioc 0 (q : ℝ≥0)) ≤
      r * (q : ℝ≥0)) ↔ ∀ q : ℚ≥0, (μ : Measure ℝ≥0) (Set.Ioc 0 (q : ℝ≥0)) ≤
        ENNReal.ofReal (r * (q : ℝ≥0)) := by
    refine forall_congr' fun q ↦ ?_
    have hfin : (μ : Measure ℝ≥0) (Set.Ioc 0 (q : ℝ≥0)) ≠ ∞ :=
      (μ.2.measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 (q : ℝ≥0))).ne
    exact (ENNReal.le_ofReal_iff_toReal_le hfin (by positivity)).symm
  classical
  unfold halfLineContactIndicator
  split_ifs with hc
  · simp only [true_iff]
    exact hqr.mp (hcontact.mp hc)
  · simp only [zero_ne_one, false_iff]
    intro h
    exact hc (hcontact.mpr (hqr.mpr h))

/-- The contact indicator at zero is measurable. -/
private lemma measurable_halfLineContactIndicator {r : ℝ} (hr : 0 ≤ r) :
    Measurable (halfLineContactIndicator r) := by
  classical
  have hset : {μ : BoundedlyFiniteMeasure ℝ≥0 |
      ∀ u : ℝ≥0, (μ : Measure ℝ≥0).real (Set.Ioc 0 u) ≤ r * u} =
      ⋂ q : ℚ≥0, {μ : BoundedlyFiniteMeasure ℝ≥0 |
        (μ : Measure ℝ≥0).real (Set.Ioc 0 (q : ℝ≥0)) ≤ r * (q : ℝ≥0)} := by
    ext μ
    have hcontact := contact_iff_forall_nnrat μ.2 hr 0
    simp only [zero_add, Set.Ioc_self, measureReal_empty, tsub_zero] at hcontact
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    change (∀ u : ℝ≥0, (μ : Measure ℝ≥0).real (Set.Ioc 0 u) ≤ r * u) ↔ _
    exact hcontact
  have hmeas : MeasurableSet {μ : BoundedlyFiniteMeasure ℝ≥0 |
      ∀ u : ℝ≥0, (μ : Measure ℝ≥0).real (Set.Ioc 0 u) ≤ r * u} := by
    rw [hset]
    refine MeasurableSet.iInter fun q ↦ measurableSet_le ?_ measurable_const
    exact ((Measure.measurable_coe measurableSet_Ioc).comp
      BoundedlyFiniteMeasure.measurableEmbedding_val.measurable).ennreal_toReal
  unfold halfLineContactIndicator
  exact Measurable.ite hmeas measurable_const measurable_const

/-- Shifting the contact indicator at zero gives the indicator of the contact set. -/
private lemma halfLineContactIndicator_shift (μ : BoundedlyFiniteMeasure ℝ≥0)
    {r : ℝ} (hr : 0 ≤ r) (s : ℝ≥0) :
    halfLineContactIndicator r (halfLineShiftBFM s μ) =
      {t : ℝ≥0 | ∀ u : ℝ≥0, (μ : Measure ℝ≥0).real (Set.Ioc 0 (t + u)) -
        (μ : Measure ℝ≥0).real (Set.Ioc 0 t) ≤ r * u}.indicator (fun _ ↦ (1 : ℝ≥0∞)) s := by
  have hiff : (∀ u : ℝ≥0,
      ((halfLineShiftBFM s μ : BoundedlyFiniteMeasure ℝ≥0) : Measure ℝ≥0).real
        (Set.Ioc 0 u) ≤ r * u) ↔
      ∀ u : ℝ≥0, (μ : Measure ℝ≥0).real (Set.Ioc 0 (s + u)) -
        (μ : Measure ℝ≥0).real (Set.Ioc 0 s) ≤ r * u := by
    have hleft := contact_iff_measure_Ioc_le (halfLineShiftBFM s μ).2 hr 0
    simp only [zero_add, Set.Ioc_self, measureReal_empty, tsub_zero] at hleft
    refine hleft.trans ((forall_congr' fun u ↦ ?_).trans
      (contact_iff_measure_Ioc_le μ.2 hr s).symm)
    have hmass : ((halfLineShiftBFM s μ : BoundedlyFiniteMeasure ℝ≥0) : Measure ℝ≥0)
        (Set.Ioc 0 u) = (μ : Measure ℝ≥0) (Set.Ioc s (s + u)) := by
      calc
        ((halfLineShiftBFM s μ : BoundedlyFiniteMeasure ℝ≥0) : Measure ℝ≥0) (Set.Ioc 0 u) =
            ((μ : Measure ℝ≥0).halfLineShift s) (Set.Ioc 0 u) :=
          congrArg (fun ν : Measure ℝ≥0 ↦ ν (Set.Ioc 0 u)) (coe_halfLineShiftBFM s μ)
        _ = (μ : Measure ℝ≥0) (Set.Ioc s (s + u)) := by
          rw [halfLineShift_apply s _ measurableSet_Ioc, Set.image_add_const_Ioc,
            zero_add, add_comm u s]
    exact Iff.of_eq (congrArg (fun z : ℝ≥0∞ ↦ z ≤ ENNReal.ofReal (r * u)) hmass)
  simp only [halfLineContactIndicator]
  rw [hiff]
  rfl

/-- The maximal normalized interval mass is bounded by `r` exactly when zero is a contact time. -/
private lemma halfLineMaxAverageRat_le_iff_contact (μ : BoundedlyFiniteMeasure ℝ≥0)
    (h0 : (μ : Measure ℝ≥0) {0} = 0) {r : ℝ} (hr : 0 < r) :
    halfLineMaxAverageRat (μ : Measure ℝ≥0) ≤ ENNReal.ofReal r ↔
      halfLineContactIndicator r μ = 1 := by
  rw [halfLineContactIndicator_eq_one_iff μ hr.le]
  unfold halfLineMaxAverageRat
  constructor
  · intro h q
    by_cases hq : (0 : ℝ≥0) < (q : ℝ≥0)
    · have hle := (le_iSup₂_of_le q hq
        (le_refl (((q : ℝ≥0) : ℝ≥0∞)⁻¹ *
          (μ : Measure ℝ≥0) (Set.Icc 0 (q : ℝ≥0))))).trans h
      rw [← measure_congr (Ioc_ae_eq_Icc' h0)] at hle
      have hmass := (ENNReal.inv_mul_le_iff (by exact_mod_cast hq.ne') ENNReal.coe_ne_top).mp hle
      calc (μ : Measure ℝ≥0) (Set.Ioc 0 (q : ℝ≥0))
          ≤ ((q : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r := hmass
        _ = ENNReal.ofReal (r * (q : ℝ≥0)) := by
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul
              (show (0 : ℝ) ≤ (q : ℝ≥0) by positivity)]
            congr 1
            ring
    · have hq0 : (q : ℝ≥0) = 0 := le_antisymm (le_of_not_gt hq) bot_le
      simp [hq0]
  · intro h
    refine iSup_le fun q ↦ iSup_le fun hq ↦ ?_
    have hmass : (μ : Measure ℝ≥0) (Set.Ioc 0 (q : ℝ≥0)) ≤
        ((q : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r := by
      calc (μ : Measure ℝ≥0) (Set.Ioc 0 (q : ℝ≥0))
          ≤ ENNReal.ofReal (r * (q : ℝ≥0)) := h q
        _ = ((q : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r := by
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul
              (show (0 : ℝ) ≤ (q : ℝ≥0) by positivity)]
            congr 1
            ring
    rw [← measure_congr (Ioc_ae_eq_Icc' h0)]
    exact (ENNReal.inv_mul_le_iff (by exact_mod_cast hq.ne') ENNReal.coe_ne_top).mpr hmass

/-- Convert an almost sure `[0, ∞]` interval-average limit into the real limit used by the
contact lemma. -/
private lemma tendsto_measureReal_Ioc_div_of_tendsto_ennreal
    (μ : BoundedlyFiniteMeasure ℝ≥0) {L : ℝ≥0∞} (hL : L ≠ ∞)
    (h : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ *
      (μ : Measure ℝ≥0) (Set.Ioc 0 t)) atTop (𝓝 L)) :
    Tendsto (fun t : ℝ≥0 ↦ (μ : Measure ℝ≥0).real (Set.Ioc 0 t) / (t : ℝ)) atTop
      (𝓝 L.toReal) := by
  have hreal := (ENNReal.continuousAt_toReal hL).tendsto.comp h
  refine hreal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  simp [ENNReal.toReal_mul, measureReal_def, div_eq_inv_mul]

/-- At a measure with no atom at zero, the contact indicator at zero is the indicator of the
event that the maximal normalized mass is at most the threshold. -/
private lemma halfLineContactIndicator_apply (μ : BoundedlyFiniteMeasure ℝ≥0)
    (h0 : (μ : Measure ℝ≥0) {0} = 0) {r : ℝ} (hr : 0 < r) :
    halfLineContactIndicator r μ =
      {ν : BoundedlyFiniteMeasure ℝ≥0 |
        halfLineMaxAverageRat (ν : Measure ℝ≥0) ≤ ENNReal.ofReal r}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) μ := by
  classical
  by_cases hM : halfLineMaxAverageRat (μ : Measure ℝ≥0) ≤ ENNReal.ofReal r
  · have hf := (halfLineMaxAverageRat_le_iff_contact μ h0 hr).mp hM
    simp [hM, hf]
  · have hfne : halfLineContactIndicator r μ ≠ 1 := fun hf ↦
      hM ((halfLineMaxAverageRat_le_iff_contact μ h0 hr).mpr hf)
    have hf0 : halfLineContactIndicator r μ = 0 := by
      unfold halfLineContactIndicator
      split_ifs with hc
      · simp [halfLineContactIndicator, hc] at hfne
      · rfl
    simp [hM, hf0]

/-- The contact-set average converges to the conditional probability that the maximal normalized
mass is below its threshold. -/
private lemma ae_tendsto_contact_div_condLExp {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P)
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ *
      lebesgueNNReal ({s : ℝ≥0 | ∀ u : ℝ≥0,
        (bfmVersionOf ξ ω : Measure ℝ≥0).real (Set.Ioc 0 (s + u)) -
          (bfmVersionOf ξ ω : Measure ℝ≥0).real (Set.Ioc 0 s) ≤ r * u} ∩ Set.Ioc 0 t))
      atTop (𝓝 (P⁻[{ω | halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) |
        (MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ] ω)) := by
  let ξ' := bfmVersionOf ξ
  let f : BoundedlyFiniteMeasure ℝ≥0 → ℝ≥0∞ := halfLineContactIndicator r
  let φ : Ω → ℝ≥0∞ := {ω | halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r}.indicator
    (fun _ ↦ (1 : ℝ≥0∞))
  have hξ'meas : Measurable ξ' := measurable_bfmVersionOf hξ.measurable
  have hTξ' : ∀ t : ℝ≥0, MeasurePreserving (halfLineShiftBFM t) (P.map ξ') (P.map ξ') :=
    fun t ↦ measurePreserving_halfLineShiftBFM_map_bfmVersionOf hξ hst t
  have hfl := Kallenberg.Internal.ErgodicTheory.ae_tendsto_inv_mul_setLIntegral_condLExp_jointInvariants
    hξ'meas isMeasurableFlow_halfLineShiftBFM hTξ' (measurable_halfLineContactIndicator hr.le)
  have hfa : (fun ω ↦ f (ξ' ω)) =ᵐ[P] φ := by
    filter_upwards [ae_coe_bfmVersionOf hξ,
      ae_measure_singleton_zero_of_isStationaryOnHalfLine hξ hst] with ω hcoe h0
    have h0' : (ξ' ω : Measure ℝ≥0) {0} = 0 := by rw [hcoe]; exact h0
    dsimp only [f, φ]
    rw [halfLineContactIndicator_apply (ξ' ω) h0' hr]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    have hcoe' : (ξ' ω : Measure ℝ≥0) = ξ ω := hcoe
    simp only [hcoe']
  have hcf : P⁻[fun ω ↦ f (ξ' ω) |
      (MeasurableSpace.jointInvariants halfLineShiftBFM).comap ξ'] =ᵐ[P]
      P⁻[φ | (MeasurableSpace.jointInvariants halfLineShiftBFM).comap ξ'] :=
    condLExp_congr_ae hfa
  have hbridge := condLExp_ae_eq_halfLineInvariants hξ φ
  filter_upwards [hfl, hcf, hbridge] with ω havg hcfω hbridgeω
  have hint : ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, f (halfLineShiftBFM s (ξ' ω)) ∂lebesgueNNReal =
      lebesgueNNReal ({s : ℝ≥0 | ∀ u : ℝ≥0, (ξ' ω : Measure ℝ≥0).real (Set.Ioc 0 (s + u)) -
        (ξ' ω : Measure ℝ≥0).real (Set.Ioc 0 s) ≤ r * u} ∩ Set.Ioc 0 t) := by
    intro t
    calc
      ∫⁻ s in Set.Ioc 0 t, f (halfLineShiftBFM s (ξ' ω)) ∂lebesgueNNReal =
          ∫⁻ s in Set.Ioc 0 t, {s : ℝ≥0 | ∀ u : ℝ≥0,
            (ξ' ω : Measure ℝ≥0).real (Set.Ioc 0 (s + u)) -
              (ξ' ω : Measure ℝ≥0).real (Set.Ioc 0 s) ≤ r * u}.indicator
            (fun _ ↦ (1 : ℝ≥0∞)) s ∂lebesgueNNReal :=
        lintegral_congr fun s ↦ halfLineContactIndicator_shift (ξ' ω) hr.le s
      _ = (lebesgueNNReal.restrict (Set.Ioc 0 t)) {s : ℝ≥0 | ∀ u : ℝ≥0,
            (ξ' ω : Measure ℝ≥0).real (Set.Ioc 0 (s + u)) -
              (ξ' ω : Measure ℝ≥0).real (Set.Ioc 0 s) ≤ r * u} :=
        lintegral_indicator_one (measurableSet_contact (ξ' ω).2 hr.le)
      _ = lebesgueNNReal ({s : ℝ≥0 | ∀ u : ℝ≥0,
            (ξ' ω : Measure ℝ≥0).real (Set.Ioc 0 (s + u)) -
              (ξ' ω : Measure ℝ≥0).real (Set.Ioc 0 s) ≤ r * u} ∩ Set.Ioc 0 t) :=
        Measure.restrict_apply (measurableSet_contact (ξ' ω).2 hr.le)
  change Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ * ∫⁻ s in Set.Ioc 0 t,
    f (halfLineShiftBFM s (ξ' ω)) ∂lebesgueNNReal) atTop (𝓝 _) at havg
  rw [hcfω, ← hbridgeω] at havg
  exact havg.congr' (Filter.Eventually.of_forall fun t ↦ by rw [hint t])

/-- The sample intensity is almost surely a lower bound for the maximal normalized mass. -/
private lemma ae_sampleIntensity_le_halfLineMaxAverageRat {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P) :
    ∀ᵐ ω ∂P, halfLineSampleIntensity ξ P ω ≤ halfLineMaxAverageRat (ξ ω) := by
  filter_upwards [ae_tendsto_halfLineMeasure_Icc_div_sampleIntensity hξ hst] with ω hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
  rw [halfLineMaxAverageRat_eq_iSup]
  exact le_iSup₂_of_le t ht le_rfl

/-- Below the threshold, the conditional probability of the maximal-average event is the
contact density. -/
private lemma ae_condLExp_max_le_eq_of_sampleIntensity_lt {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P)
    (hsing : ∀ᵐ ω ∂P, ξ ω ⟂ₘ lebesgueNNReal) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, halfLineSampleIntensity ξ P ω < ENNReal.ofReal r →
      P⁻[{ω | halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) |
        (MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ] ω =
        1 - min (halfLineSampleIntensity ξ P ω / ENNReal.ofReal r) 1 := by
  filter_upwards [ae_tendsto_contact_div_condLExp hξ hst hr,
    ae_tendsto_halfLineMeasure_Icc_div_sampleIntensity hξ hst, ae_coe_bfmVersionOf hξ,
    ae_measure_singleton_zero_of_isStationaryOnHalfLine hξ hst, hsing] with ω havg hlim hcoe h0 hs
  intro hYr
  have hYtop : halfLineSampleIntensity ξ P ω ≠ ∞ := (hYr.trans ENNReal.ofReal_lt_top).ne
  have hlim' : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ≥0∞)⁻¹ *
      (bfmVersionOf ξ ω : Measure ℝ≥0) (Set.Ioc 0 t)) atTop
      (𝓝 (halfLineSampleIntensity ξ P ω)) := by
    refine hlim.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [hcoe, ← measure_congr (Ioc_ae_eq_Icc' (b := t) h0)]
  have hs' : (bfmVersionOf ξ ω : Measure ℝ≥0) ⟂ₘ lebesgueNNReal := by rw [hcoe]; exact hs
  have hYreal : (halfLineSampleIntensity ξ P ω).toReal < r := by
    have hY_ofReal := ENNReal.ofReal_toReal hYtop
    have h : ENNReal.ofReal (halfLineSampleIntensity ξ P ω).toReal < ENNReal.ofReal r := by
      simpa only [hY_ofReal] using hYr
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mp h
  have hreal := tendsto_measureReal_Ioc_div_of_tendsto_ennreal (bfmVersionOf ξ ω) hYtop hlim'
  have hcontact := tendsto_lebesgueNNReal_contact_div (bfmVersionOf ξ ω).2 hs' hr hYreal hreal
  have heq := tendsto_nhds_unique havg hcontact
  rw [heq, ofReal_one_sub_toReal_div_eq_one_sub_min hr hYr]

/-- Above the threshold, the conditional probability of the maximal-average event vanishes. -/
private lemma ae_condLExp_max_le_eq_zero_of_lt_sampleIntensity {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P)
    (r : ℝ) :
    ∀ᵐ ω ∂P, ENNReal.ofReal r < halfLineSampleIntensity ξ P ω →
      P⁻[{ω | halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) |
        (MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ] ω = 0 := by
  let 𝓖 : MeasurableSpace Ω := (MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ
  let φ : Ω → ℝ≥0∞ := {ω | halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r}.indicator
    (fun _ ↦ (1 : ℝ≥0∞))
  have h𝓖 : 𝓖 ≤ m := (MeasurableSpace.comap_mono (jointInvariants_le _)).trans
    hξ.measurable.comap_le
  have hY : Measurable[𝓖] (halfLineSampleIntensity ξ P) := measurable_condLExp _ _ _
  have hA : MeasurableSet[𝓖] {ω | ENNReal.ofReal r < halfLineSampleIntensity ξ P ω} :=
    measurableSet_lt measurable_const hY
  have hAm : @MeasurableSet Ω m {ω | ENNReal.ofReal r < halfLineSampleIntensity ξ P ω} := h𝓖 _ hA
  have hB : @MeasurableSet Ω m {ω | halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r} :=
    measurableSet_le (measurable_halfLineMaxAverageRat.comp hξ.measurable) measurable_const
  have hφ : @Measurable Ω ℝ≥0∞ m _ φ := measurable_const.indicator hB
  have hφzero : ∀ᵐ ω ∂P, ENNReal.ofReal r < halfLineSampleIntensity ξ P ω → φ ω = 0 := by
    filter_upwards [ae_sampleIntensity_le_halfLineMaxAverageRat hξ hst] with ω hYM hYr
    have hn : ω ∉ {ω | halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r} :=
      not_le_of_gt (hYr.trans_le hYM)
    simp only [φ, Set.indicator_of_notMem hn]
  have hφzero' : ∀ᵐ ω ∂P, ω ∈ {ω | ENNReal.ofReal r < halfLineSampleIntensity ξ P ω} →
      φ ω = 0 := by
    filter_upwards [hφzero] with ω hω hmem
    exact hω hmem
  have hint : ∫⁻ ω in {ω | ENNReal.ofReal r < halfLineSampleIntensity ξ P ω},
      P⁻[φ | 𝓖] ω ∂P = 0 := by
    rw [setLIntegral_condLExp h𝓖 P φ hA]
    exact (setLIntegral_eq_zero_iff hAm hφ).mpr hφzero'
  exact (setLIntegral_eq_zero_iff hAm
    ((measurable_condLExp 𝓖 P φ).mono h𝓖 le_rfl)).mp hint

/-- A nonnegative value bounded by `1 - r/q` for every rational `q > r` is zero. -/
private lemma eq_zero_of_forall_nnrat_bound {C : ℝ≥0∞} {r : ℝ} (hr : 0 < r)
    (h : ∀ q : ℚ≥0, r < ((q : ℝ≥0) : ℝ) →
      C ≤ 1 - ENNReal.ofReal r / ENNReal.ofReal ((q : ℝ≥0) : ℝ)) : C = 0 := by
  apply le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hεreal : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨q, hrq, hqlt⟩ := exists_rat_btwn (show r < r + (ε : ℝ) * r by nlinarith)
  let qnn : ℚ≥0 := ⟨q, by exact_mod_cast (hr.le.trans hrq.le)⟩
  have hqreal : ((qnn : ℝ≥0) : ℝ) = q :=
    (map_nnratCast NNReal.toRealHom qnn).trans (by simp [qnn])
  have hqpos : 0 < ((qnn : ℝ≥0) : ℝ) := by rw [hqreal]; exact hr.trans hrq
  have hbound := h qnn (by simpa only [hqreal] using hrq)
  refine hbound.trans ?_
  rw [← ENNReal.ofReal_div_of_pos hqpos, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (by positivity : (0 : ℝ) ≤ r / ((qnn : ℝ≥0) : ℝ)),
    ← ENNReal.ofReal_coe_nnreal]
  rw [ENNReal.bot_eq_zero, zero_add]
  apply ENNReal.ofReal_le_ofReal
  have hdiff : ((qnn : ℝ≥0) : ℝ) - r < (ε : ℝ) * ((qnn : ℝ≥0) : ℝ) := by
    calc ((qnn : ℝ≥0) : ℝ) - r = q - r := by rw [hqreal]
      _ < (r + (ε : ℝ) * r) - r := sub_lt_sub_right hqlt r
      _ = (ε : ℝ) * r := by ring
      _ < (ε : ℝ) * ((qnn : ℝ≥0) : ℝ) := by
          rw [hqreal]
          exact mul_lt_mul_of_pos_left hrq hεreal
  have heq : 1 - r / ((qnn : ℝ≥0) : ℝ) =
      (((qnn : ℝ≥0) : ℝ) - r) / ((qnn : ℝ≥0) : ℝ) := by
    field_simp [hqpos.ne']
  rw [heq]
  exact ((div_lt_iff₀ hqpos).mpr hdiff).le

/-- The conditional probability that the maximal normalized mass is at most `r` is one minus
the capped sample-intensity ratio. -/
private lemma ae_condLExp_halfLineMaxAverageRat_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P)
    (hsing : ∀ᵐ ω ∂P, ξ ω ⟂ₘ lebesgueNNReal) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, P⁻[{ω | halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r}.indicator
      (fun _ ↦ (1 : ℝ≥0∞)) |
      (MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ] ω =
      1 - min (halfLineSampleIntensity ξ P ω / ENNReal.ofReal r) 1 := by
  let 𝓖 : MeasurableSpace Ω := (MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ
  let C : ℝ → Ω → ℝ≥0∞ := fun s ↦ P⁻[{ω |
    halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal s}.indicator (fun _ ↦ (1 : ℝ≥0∞)) | 𝓖]
  have hmono : ∀ q : ℚ≥0, r < ((q : ℝ≥0) : ℝ) →
      C r ≤ᵐ[P] C ((q : ℝ≥0) : ℝ) := by
    intro q hrq
    refine condLExp_mono (P := P) (mΩ₀ := m) (mΩ := 𝓖) ?_
    filter_upwards with ω
    change {ω | halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r}.indicator
      (fun _ ↦ (1 : ℝ≥0∞)) ω ≤ {ω |
        halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal ((q : ℝ≥0) : ℝ)}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω
    by_cases hle : halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r
    · have hle' : halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal ((q : ℝ≥0) : ℝ) :=
        hle.trans (ENNReal.ofReal_le_ofReal hrq.le)
      have hle'' : halfLineMaxAverageRat (ξ ω) ≤ ((q : ℝ≥0) : ℝ≥0∞) := by
        simpa only [ENNReal.ofReal_coe_nnreal] using hle'
      simp [Set.indicator, hle, hle'']
    · simp [Set.indicator, hle]
  have hall : ∀ᵐ ω ∂P, ∀ q : ℚ≥0, r < ((q : ℝ≥0) : ℝ) →
      (halfLineSampleIntensity ξ P ω < ENNReal.ofReal ((q : ℝ≥0) : ℝ) →
        C ((q : ℝ≥0) : ℝ) ω =
          1 - min (halfLineSampleIntensity ξ P ω / ENNReal.ofReal ((q : ℝ≥0) : ℝ)) 1) ∧
      C r ω ≤ C ((q : ℝ≥0) : ℝ) ω := by
    rw [ae_all_iff]
    intro q
    by_cases hq : r < ((q : ℝ≥0) : ℝ)
    · have hqpos : 0 < ((q : ℝ≥0) : ℝ) := hr.trans hq
      filter_upwards [ae_condLExp_max_le_eq_of_sampleIntensity_lt hξ hst hsing hqpos,
        hmono q hq] with ω hbelow hle
      intro _
      exact ⟨fun hY ↦ hbelow hY, hle⟩
    · filter_upwards with ω
      simp only [hq, false_implies]
  filter_upwards [ae_condLExp_max_le_eq_of_sampleIntensity_lt hξ hst hsing hr,
    ae_condLExp_max_le_eq_zero_of_lt_sampleIntensity hξ hst r, hall] with ω hbelow habove hq
  change C r ω = _
  rcases lt_trichotomy (halfLineSampleIntensity ξ P ω) (ENNReal.ofReal r) with hlt | heq | hgt
  · exact hbelow hlt
  · have hzero : C r ω = 0 := by
      apply eq_zero_of_forall_nnrat_bound hr
      intro q hrq
      have hqpos : 0 < ((q : ℝ≥0) : ℝ) := hr.trans hrq
      have hYq : halfLineSampleIntensity ξ P ω < ENNReal.ofReal ((q : ℝ≥0) : ℝ) := by
        rw [heq]
        exact (ENNReal.ofReal_lt_ofReal_iff hqpos).mpr hrq
      calc C r ω ≤ C ((q : ℝ≥0) : ℝ) ω := (hq q hrq).2
        _ = 1 - min (halfLineSampleIntensity ξ P ω /
            ENNReal.ofReal ((q : ℝ≥0) : ℝ)) 1 := (hq q hrq).1 hYq
        _ = 1 - ENNReal.ofReal r / ENNReal.ofReal ((q : ℝ≥0) : ℝ) := by
          rw [heq, min_eq_left]
          rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.2 hqpos).ne' ENNReal.ofReal_ne_top]
          simpa using ENNReal.ofReal_le_ofReal hrq.le
    rw [hzero]
    have hmin : min (halfLineSampleIntensity ξ P ω / ENNReal.ofReal r) 1 = 1 := by
      apply min_eq_right
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hr).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
      simp [heq]
    rw [hmin, tsub_self]
  · have hzero : C r ω = 0 := habove hgt
    rw [hzero]
    have hmin : min (halfLineSampleIntensity ξ P ω / ENNReal.ofReal r) 1 = 1 := by
      apply min_eq_right
      rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hr).ne')
        (Or.inl ENNReal.ofReal_ne_top)]
      simpa using hgt.le
    rw [hmin, tsub_self]

/-- Integrate the conditional maximal-average formula over an invariant set. -/
private lemma measure_inter_halfLineMaxAverageRat_le {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P)
    (hsing : ∀ᵐ ω ∂P, ξ ω ⟂ₘ lebesgueNNReal) {r : ℝ} (hr : 0 < r) {A : Set Ω}
    (hA : MeasurableSet[(MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ] A) :
    P (A ∩ {ω | halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r}) =
      ∫⁻ ω in A, (1 - min (halfLineSampleIntensity ξ P ω / ENNReal.ofReal r) 1) ∂P := by
  let 𝓖 : MeasurableSpace Ω := (MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ
  let B : Set Ω := {ω | halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r}
  let φ : Ω → ℝ≥0∞ := B.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have h𝓖 : 𝓖 ≤ m := (MeasurableSpace.comap_mono (jointInvariants_le _)).trans
    hξ.measurable.comap_le
  have hB : @MeasurableSet Ω m B :=
    measurableSet_le (measurable_halfLineMaxAverageRat.comp hξ.measurable) measurable_const
  calc
    P (A ∩ B) = (P.restrict A) B := by rw [Measure.restrict_apply hB, Set.inter_comm]
    _ = ∫⁻ ω in A, φ ω ∂P := (lintegral_indicator_one hB).symm
    _ = ∫⁻ ω in A, P⁻[φ | 𝓖] ω ∂P := (setLIntegral_condLExp h𝓖 P φ hA).symm
    _ = ∫⁻ ω in A, (1 - min (halfLineSampleIntensity ξ P ω / ENNReal.ofReal r) 1) ∂P := by
      apply setLIntegral_congr_fun_ae (h𝓖 A hA)
      filter_upwards [ae_condLExp_halfLineMaxAverageRat_le hξ hst hsing hr] with ω hω _
      exact hω

/-- The half-line maximal-average tail has the capped sample-intensity ratio as its conditional
distribution on every invariant set. -/
private lemma measure_inter_lt_halfLineMaxAverageRat {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P)
    (hsing : ∀ᵐ ω ∂P, ξ ω ⟂ₘ lebesgueNNReal) {r : ℝ} (hr : 0 < r) {A : Set Ω}
    (hA : MeasurableSet[(MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ] A) :
    P (A ∩ {ω | ENNReal.ofReal r < halfLineMaxAverageRat (ξ ω)}) =
      ∫⁻ ω in A, min (halfLineSampleIntensity ξ P ω / ENNReal.ofReal r) 1 ∂P := by
  let f : Ω → ℝ≥0∞ := fun ω ↦ min (halfLineSampleIntensity ξ P ω / ENNReal.ofReal r) 1
  have hf : Measurable f := by
    dsimp only [f]
    have h𝓖 : (MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ ≤ m :=
      (MeasurableSpace.comap_mono (jointInvariants_le _)).trans hξ.measurable.comap_le
    have hY : Measurable[(MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ]
        (halfLineSampleIntensity ξ P) := measurable_condLExp _ _ _
    exact (((hY.mono h𝓖 le_rfl).div_const _).min measurable_const)
  have hB : MeasurableSet {ω | halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r} :=
    measurableSet_le (measurable_halfLineMaxAverageRat.comp hξ.measurable) measurable_const
  have hsum := measure_inter_add_sdiff (μ := P) A hB
  have hdiff : A \ {ω | halfLineMaxAverageRat (ξ ω) ≤ ENNReal.ofReal r} =
      A ∩ {ω | ENNReal.ofReal r < halfLineMaxAverageRat (ξ ω)} := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq, not_le]
  have hint : (∫⁻ ω in A, (1 - f ω) ∂P) + ∫⁻ ω in A, f ω ∂P = P A := by
    rw [← lintegral_add_right _ hf, ← setLIntegral_one]
    exact lintegral_congr fun ω ↦ tsub_add_cancel_of_le (min_le_right _ _)
  have hle := measure_inter_halfLineMaxAverageRat_le hξ hst hsing hr hA
  rw [hdiff, ← hint, hle] at hsum
  refine (ENNReal.add_right_inj ?_).1 hsum
  rw [← hle]
  exact measure_ne_top P _

/-- [kallenberg2021], Theorem 25.27 (ballot theorem), on `[0, ∞)`: let `ξ` be a stationary random
measure on `[0, ∞)`, almost surely singular with respect to Lebesgue measure, with sample intensity
`ξ̄`. On an extension of the probability space there is a uniform variable `σ`, independent of the
invariant σ-field of `ξ`, with `σ · sup_{t > 0} t⁻¹ ξ [0, t] = ξ̄` almost surely. -/
theorem exists_extension_uniform_mul_iSup_eq_halfLineSampleIntensity {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0}
    (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P)
    (hsing : ∀ᵐ ω ∂P, ξ ω ⟂ₘ lebesgueNNReal) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable σ ∧ HasLaw σ volume P' ∧
        Indep (MeasurableSpace.comap σ inferInstance)
          ((MeasurableSpace.jointInvariants Measure.halfLineShift).comap fun ω ↦ ξ (π ω)) P' ∧
        ∀ᵐ ω ∂P', ENNReal.ofReal (σ ω) * ⨆ (t : ℝ≥0) (_ : 0 < t), (t : ℝ≥0∞)⁻¹ * ξ (π ω) (Set.Icc 0 t) =
          halfLineSampleIntensity ξ P (π ω) := by
  have h𝓖 : (MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ ≤ m :=
    (MeasurableSpace.comap_mono (jointInvariants_le _)).trans hξ.measurable.comap_le
  obtain ⟨Ω', m', P', π, σ, hP', hπ, hsurj, hσ, hlaw, hind, hmul⟩ :=
    exists_extension_uniform_mul_eq_of_tail_eq h𝓖 (P := P) (Y := halfLineSampleIntensity ξ P)
      (measurable_condLExp _ _ _)
      (M := fun ω ↦ halfLineMaxAverageRat (ξ ω))
      (measurable_halfLineMaxAverageRat.comp hξ.measurable)
      fun A hA r hr ↦ measure_inter_lt_halfLineMaxAverageRat hξ hst hsing hr hA
  refine ⟨Ω', m', P', π, σ, hP', hπ, hsurj, hσ, hlaw, ?_, ?_⟩
  · rw [MeasurableSpace.comap_comp] at hind
    exact hind
  · filter_upwards [hmul] with ω hω
    rw [halfLineMaxAverageRat_eq_iSup] at hω
    exact hω

end Kallenberg.Internal.ErgodicTheory
