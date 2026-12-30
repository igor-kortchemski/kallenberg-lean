/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.BrownianTimeChange
public import Kallenberg.Internal.BrownianCalculus.AnalyticBrownianRate
public import Kallenberg.Internal.BrownianCalculus.PlanarCoordinates
public import Kallenberg.Internal.BrownianCalculus.MartingaleMaps
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.BrownianPaths

/-! # Auxiliary results

Points are not hit, for Brownian motion and for isotropic local martingales.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.PlanarMaps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

/-! ### Planar coordinates -/

/-! ### Continuous local martingales under continuous linear maps -/

section LinearMaps

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

end LinearMaps

/-- [kallenberg2021], before Theorem 19.4: the complex and planar formulations of an isotropic
continuous local martingale in dimension two are equivalent. -/
theorem isIsotropicWithRate_two_iff
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} {C : ℝ≥0 → Ω → ℝ} :
    IsIsotropicWithRate 𝓕 P M C ↔
      IsComplexIsotropicWithRate 𝓕 P (fun t ω ↦ planeToComplex (M t ω)) C := by
  constructor
  · intro hM
    have hZclm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ planeToComplex (M t ω)) :=
      isContinuousLocalMartingale_comp_continuousLinearMap hM.isContinuousLocalMartingale planeToComplexCLM
    refine ⟨hZclm, ?_, ?_, ?_⟩
    · simpa [planeToComplex] using hM.isCovariation_self 0
    · simpa [planeToComplex] using hM.isCovariation_self 1
    · simpa [planeToComplex] using hM.isCovariation_of_ne 0 1 (by decide)
  · intro hZ
    have hZre : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (planeToComplex (M t ω)).re) :=
      isContinuousLocalMartingale_comp_continuousLinearMap hZ.isContinuousLocalMartingale Complex.reCLM
    have hZim : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ (planeToComplex (M t ω)).im) :=
      isContinuousLocalMartingale_comp_continuousLinearMap hZ.isContinuousLocalMartingale Complex.imCLM
    have hMclm : IsContinuousLocalMartingale 𝓕 P M := by
      refine (isContinuousLocalMartingale_euclidean_iff h𝓕).2 fun i => ?_
      fin_cases i
      · simpa [Complex.reCLM_apply, planeToComplex] using hZre
      · simpa [Complex.imCLM_apply, planeToComplex] using hZim
    refine ⟨hMclm, ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa [planeToComplex] using hZ.isCovariation_re
      · simpa [planeToComplex] using hZ.isCovariation_im
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa [planeToComplex] using hZ.isCovariation_re_im
      · simpa [planeToComplex] using (isCovariation_comm).2 hZ.isCovariation_re_im
      · exact (hij rfl).elim

/-! ### Integrals against the identity clock -/

/-- A non-decreasing real path whose terminal value is infinite tends to infinity. -/
private lemma terminalValue_eq_top_of_tendsto_atTop {A : ℝ≥0 → ℝ}
    (hA : Tendsto A atTop atTop) : (⨆ t : ℝ≥0, ENNReal.ofReal (A t)) = ⊤ := by
  have hnat : (⨆ n : ℕ, ((n : ℝ≥0) : ℝ≥0∞)) = ⊤ := by
    rw [ENNReal.iSup_coe_eq_top]
    rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    exact (not_lt_of_ge (hC ⟨n, rfl⟩)) hn
  have hle : ((⨆ n : ℕ, ((n : ℝ≥0) : ℝ≥0∞))) ≤ (⨆ t : ℝ≥0, ENNReal.ofReal (A t)) := by
    refine iSup_le fun n => ?_
    obtain ⟨t, ht⟩ := (tendsto_atTop_atTop.1 hA) (n : ℝ)
    have hnt : (n : ℝ) ≤ A t := ht t le_rfl
    refine le_iSup_of_le t ?_
    simpa using ENNReal.ofReal_le_ofReal hnt
  have htop : (⊤ : ℝ≥0∞) ≤ (⨆ t : ℝ≥0, ENNReal.ofReal (A t)) := by
    rw [← hnat]
    exact hle
  exact top_le_iff.mp htop

/-! ### Hitting positive times -/

/-! ### Brownian motions start at zero and avoid zero at positive times -/

/-- A planar Brownian motion is almost surely nonzero at a fixed positive time. -/
private lemma ae_brownianVec_eval_ne_zero_of_pos {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P)
    {t : ℝ≥0} (ht : 0 < t) : ∀ᵐ ω ∂P, B t ω ≠ 0 := by
  have hlaw : HasLaw (fun ω => B t ω 0) (gaussianReal 0 t) P :=
    (hB.isBrownianReal 0).hasLaw_eval t
  have hnull := (nullSingletonClass_gaussianReal (μ := 0) ht.ne').measure_singleton (0 : ℝ)
  have hsub : {ω | B t ω = 0} ⊆ {ω | B t ω 0 = 0} := by
    intro ω hω
    change B t ω = 0 at hω
    simp [hω]
  rw [ae_iff]
  rw [show {a : Ω | ¬ B t a ≠ 0} = {a : Ω | B t a = 0} by ext; simp]
  refine measure_mono_null hsub ?_
  have hpre : P {ω | B t ω 0 = 0} = gaussianReal 0 t {0} := by
    have hraw := hlaw.measure_eq (measurableSet_singleton (0 : ℝ))
    have hset : {ω | B t ω 0 = 0} = (fun ω => B t ω 0) ⁻¹' ({0} : Set ℝ) := by
      ext ω
      simp
    rw [hset]
    exact hraw
  rw [hpre]
  exact hnull

/-! ### Rational path criterion for avoiding a point -/

/-- The nonnegative rational `q` viewed as a nonnegative real. -/
private def ratNN (q : ℚ) : ℝ≥0 := Real.toNNReal (q : ℝ)

private lemma exists_ratNN_between {a b : ℝ≥0} (h : a < b) :
    ∃ q : ℚ, a < ratNN q ∧ ratNN q < b := by
  obtain ⟨q, -, haq, hqb⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  exact ⟨q, haq, hqb⟩

private lemma exists_ratNN_lt_sub_lt {t : ℝ≥0} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, ratNN q < t ∧ (t : ℝ) - (ratNN q : ℝ) < ε := by
  let d : ℝ≥0 := min (t / 2) (Real.toNNReal (ε / 2))
  have hdpos : 0 < d := lt_min (by positivity) (Real.toNNReal_pos.mpr (by positivity))
  have hd_le_t : d ≤ t := (min_le_left _ _).trans (half_le_self zero_le)
  have hd_le_eps : (d : ℝ) ≤ ε / 2 := by
    have h1 : (d : ℝ) ≤ (Real.toNNReal (ε / 2) : ℝ) := NNReal.coe_le_coe.2 (min_le_right _ _)
    have h2 : (Real.toNNReal (ε / 2) : ℝ) = ε / 2 := Real.coe_toNNReal _ (le_of_lt (by positivity))
    linarith
  have hlt : t - d < t := tsub_lt_self ht hdpos
  obtain ⟨q, hq1, hq2⟩ := exists_ratNN_between hlt
  refine ⟨q, hq2, ?_⟩
  have hq1' : ((t - d : ℝ≥0) : ℝ) < (ratNN q : ℝ) := NNReal.coe_lt_coe.2 hq1
  rw [NNReal.coe_sub hd_le_t] at hq1'
  have hq2' : (ratNN q : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.2 hq2.le
  linarith

/-- A continuous path avoids a point iff its distance to that point stays bounded away from zero
on every compact time interval. -/
private def AvoidPath {E : Type*} [NormedAddCommGroup E] (z : E) (y : ℝ≥0 → E) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, ∀ q : ℚ, ratNN q ≤ (n : ℝ≥0) →
    (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖y (ratNN q) - z‖

private lemma measurableSet_avoidPath_product {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSub₂ E] :
    MeasurableSet {p : E × (ℝ≥0 → E) | AvoidPath p.1 p.2} := by
  rw [show {p : E × (ℝ≥0 → E) | AvoidPath p.1 p.2} =
      ⋂ n : ℕ, ⋃ k : ℕ, ⋂ q : ℚ,
        {p : E × (ℝ≥0 → E) | ratNN q ≤ (n : ℝ≥0) →
          (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖p.2 (ratNN q) - p.1‖} by
    ext p
    simp [AvoidPath]]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun k => MeasurableSet.iInter fun q => ?_
  by_cases hq : ratNN q ≤ (n : ℝ≥0)
  · have hmeas : Measurable fun p : E × (ℝ≥0 → E) => ‖p.2 (ratNN q) - p.1‖ := by
      have h1 : Measurable fun p : E × (ℝ≥0 → E) => p.2 (ratNN q) :=
        (measurable_pi_apply (ratNN q)).comp measurable_snd
      exact (h1.sub measurable_fst).norm
    have hset : {p : E × (ℝ≥0 → E) | ratNN q ≤ (n : ℝ≥0) →
          (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖p.2 (ratNN q) - p.1‖} =
        {p : E × (ℝ≥0 → E) | (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖p.2 (ratNN q) - p.1‖} := by
      ext p
      simp [hq]
    rw [hset]
    exact measurableSet_Ici.preimage hmeas
  · have hset : {p : E × (ℝ≥0 → E) | ratNN q ≤ (n : ℝ≥0) →
          (1 : ℝ) / ((k : ℝ) + 1) ≤ ‖p.2 (ratNN q) - p.1‖} = Set.univ := by
      ext p
      simp [hq]
    rw [hset]
    exact MeasurableSet.univ

private lemma measurableSet_avoidPath_path {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSub₂ E] (z : E) :
    MeasurableSet {y : ℝ≥0 → E | AvoidPath z y} := by
  have hmeas : Measurable fun y : ℝ≥0 → E => (z, y) := measurable_const.prodMk measurable_id
  have h := hmeas (measurableSet_avoidPath_product (E := E))
  convert h using 1
  ext y
  rfl

private lemma measurableSet_not_avoidPath_neg {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSub₂ E] :
    MeasurableSet {p : E × (ℝ≥0 → E) | ¬ AvoidPath (-p.1) p.2} := by
  have hmeas : Measurable fun p : E × (ℝ≥0 → E) => (-p.1, p.2) :=
    (measurable_neg.comp measurable_fst).prodMk measurable_snd
  have h := hmeas (measurableSet_avoidPath_product (E := E)).compl
  convert h using 1
  ext p
  rfl

private lemma avoidPath_iff_forall_ne {E : Type*} [NormedAddCommGroup E] {z : E} {y : ℝ≥0 → E}
    (hy : Continuous y) : AvoidPath z y ↔ ∀ t, y t ≠ z := by
  constructor
  · intro hAv t ht
    obtain ⟨n, hn⟩ := exists_nat_ge t
    obtain ⟨k, hk⟩ := hAv n
    have hεpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hle_t : (1 : ℝ) / ((k : ℝ) + 1) ≤ 0 := by
      by_cases h0 : t = 0
      · have hq : ratNN (0 : ℚ) ≤ (n : ℝ≥0) := by simp [ratNN]
        have hle := hk 0 hq
        have hy0 : y (ratNN (0 : ℚ)) = z := by simpa [ratNN, h0] using ht
        simpa [hy0] using hle
      · have htpos : 0 < t := pos_iff_ne_zero.mpr h0
        obtain ⟨δ, hδ, hclose⟩ :=
          Metric.continuousAt_iff.mp hy.continuousAt (1 / ((k : ℝ) + 1)) hεpos
        obtain ⟨q, hq_lt, hq_sub⟩ := exists_ratNN_lt_sub_lt htpos hδ
        have hq_le : ratNN q ≤ (n : ℝ≥0) := hq_lt.le.trans hn
        have hle_q := hk q hq_le
        have hdist_qt : dist (ratNN q) t < δ := by
          rw [NNReal.dist_eq]
          have hle : (ratNN q : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.2 hq_lt.le
          rw [abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith
        have hclose_q := hclose hdist_qt
        have hdist_eq : dist (y (ratNN q)) (y t) = ‖y (ratNN q) - z‖ := by
          rw [dist_eq_norm, ht]
        rw [hdist_eq] at hclose_q
        linarith
    have hnonneg : (0 : ℝ) ≤ ‖y t - z‖ := norm_nonneg _
    linarith
  · intro hz n
    let K : Set E := y '' Set.Icc (0 : ℝ≥0) (n : ℝ≥0)
    have hK : IsCompact K := isCompact_Icc.image hy
    have hne : K.Nonempty := ⟨y 0, 0, ⟨le_rfl, zero_le⟩, rfl⟩
    have hzK : z ∉ K := by
      rintro ⟨s, -, rfl⟩
      exact hz s rfl
    have hpos : 0 < Metric.infDist z K := (hK.isClosed.notMem_iff_infDist_pos hne).mp hzK
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ) hpos
    refine ⟨k, fun q hq => ?_⟩
    have hmem : y (ratNN q) ∈ K := ⟨ratNN q, ⟨zero_le, hq⟩, rfl⟩
    have hle : Metric.infDist z K ≤ dist z (y (ratNN q)) := Metric.infDist_le_dist_of_mem hmem
    have hle' : Metric.infDist z K ≤ ‖y (ratNN q) - z‖ := by
      simpa [dist_eq_norm, norm_sub_rev] using hle
    exact le_trans (le_of_lt hk) hle'

/-- Transfer of the path criterion between two processes with the same path law. -/
private lemma ae_avoidPath_of_map_eq {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [MeasurableSub₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → E} {Y : ℝ≥0 → Ω' → E}
    (hX : ∀ t, Measurable (X t)) (hY : ∀ t, Measurable (Y t))
    (hlaw : P'.map (fun ω t => Y t ω) = P.map (fun ω t => X t ω)) {z : E}
    (h : ∀ᵐ ω ∂P, AvoidPath z (fun t => X t ω)) :
    ∀ᵐ ω' ∂P', AvoidPath z (fun t => Y t ω') := by
  rw [ae_iff] at h ⊢
  have hXm : Measurable (fun ω t => X t ω) := measurable_pi_iff.mpr hX
  have hYm : Measurable (fun ω' t => Y t ω') := measurable_pi_iff.mpr hY
  have hE := measurableSet_avoidPath_path (E := E) z
  change P ((fun ω (t : ℝ≥0) => X t ω) ⁻¹' {y : ℝ≥0 → E | AvoidPath z y}ᶜ) = 0 at h
  have h2 : P' ((fun ω' (t : ℝ≥0) => Y t ω') ⁻¹' {y : ℝ≥0 → E | AvoidPath z y}ᶜ) = 0 := by
    rw [← Measure.map_apply hYm hE.compl, hlaw, Measure.map_apply hXm hE.compl]
    exact h
  exact h2

/-! ### Planar projection of a Brownian motion -/

private noncomputable def projFin2 {d : ℕ} (hd : 2 ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => x (Fin.castLE hd i))

private lemma isBrownianVec_projFin2 {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d)
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) :
    IsBrownianVec (fun t ω => projFin2 hd (B t ω)) P := by
  refine ⟨fun i => hB.isBrownianReal (Fin.castLE hd i), ?_⟩
  have h := hB.iIndepFun.precomp (g := Fin.castLE hd) (Fin.castLE_injective hd)
  simpa [projFin2] using h

/-! ### Nonzero points are polar for planar Brownian motion -/

set_option linter.style.haveILetI false in
private theorem ae_planar_forall_ne_of_ne_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P)
    {a : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, B t ω ≠ a := by
  obtain ⟨𝓖, -, h𝓖complete, h𝓖rc, h𝓖Brownian⟩ :=
    exists_completeInduced_of_isBrownianVec (P := P) (B := B) hB
  haveI nodeC19PolarCompletionProbability :
      IsProbabilityMeasure (α := NullMeasurableSpace Ω P) P.completion :=
    ⟨by change P Set.univ = 1; exact measure_univ⟩
  haveI nodeC19PolarCompletionProbabilityOuter :
      IsProbabilityMeasure (α := Ω) P.completion :=
    ⟨by change P Set.univ = 1; exact measure_univ⟩
  haveI nodeC19PolarRightContinuous : 𝓖.IsRightContinuous := h𝓖rc
  have hBc : IsBrownianVec B P.completion := h𝓖Brownian.isBrownianVec
  have hBm : ∀ t : ℝ≥0,
      Measurable[NullMeasurableSpace.instMeasurableSpace] (B t) := fun t =>
    (h𝓖Brownian.hasIndepFutureIncrements.adapted t).mono (𝓖.le t) le_rfl
  let Z : ℝ≥0 → NullMeasurableSpace Ω P → ℂ := fun t ω => planeToComplex (B t ω)
  let c : ℂ := -planeToComplex a
  have hc : c ≠ 0 := by
    intro hc0
    have hp0 : planeToComplex a = 0 := by
      have := hc0
      simp only [c, neg_eq_zero] at this
      exact this
    have ha0 : a = 0 := by
      refine PiLp.ext fun i => ?_
      fin_cases i
      · have := congrArg Complex.re hp0
        simpa [planeToComplex] using this
      · have := congrArg Complex.im hp0
        simpa [planeToComplex] using this
    exact ha ha0
  let f : ℂ → ℂ := fun z => c * (Complex.exp z - 1)
  have hf : AnalyticOnNhd ℂ f Set.univ := by
    exact analyticOnNhd_const.mul (analyticOnNhd_cexp.sub analyticOnNhd_const)
  have hderiv_f : ∀ z : ℂ, deriv f z = c * Complex.exp z := by
    intro z
    simp [f, Complex.deriv_exp]
  have hf' : ∃ w ∈ (Set.univ : Set ℂ), deriv f w ≠ 0 := by
    refine ⟨0, Set.mem_univ _, ?_⟩
    rw [hderiv_f 0]
    simpa using hc
  have hZiso : IsComplexIsotropicWithRate 𝓖 P.completion Z (fun t _ => (t : ℝ)) := by
    simpa only [Z, zero_add] using (isIsotropicWithRate_brownian h𝓖complete).2 B h𝓖Brownian 0
  let Q : ℝ≥0 → NullMeasurableSpace Ω P → ℝ :=
    finiteVariationIntegral (fun t ω => ‖deriv f (Z t ω)‖ ^ 2) (fun t _ => (t : ℝ))
  let N : ℝ≥0 → NullMeasurableSpace Ω P → ℂ := fun t ω => f (Z t ω)
  have hN : IsComplexIsotropicWithRate 𝓖 P.completion N Q :=
    isComplexIsotropicWithRate_comp_of_analyticOnNhd h𝓖complete hZiso isOpen_univ hf
      (Eventually.of_forall fun _ _ => Set.mem_univ _)
  have hN0 : ∀ᵐ ω ∂P.completion, N 0 ω = 0 := by
    filter_upwards [eval_zero_ae_eq_zero_of_isBrownianVec hBc] with ω hω
    have hZ0 : Z 0 ω = 0 := by
      simp [Z, hω, planeToComplex_zero]
    simp [N, f, hZ0]
  have hstrict := strictMono_and_tendsto_integral_sq_norm_deriv_brownian hBc 0 isOpen_univ
    isPreconnected_univ hf hf' (Eventually.of_forall fun _ _ => Set.mem_univ _)
  have hQtop : ∀ᵐ ω ∂P.completion, terminalValue Q ω = ∞ := by
    filter_upwards [hstrict] with ω hω
    have hfun : (fun t : ℝ≥0 => Q t ω) =
        fun t : ℝ≥0 => ∫ s in Set.Ioc 0 t, ‖deriv f (Z s ω)‖ ^ 2 ∂lebesgueNNReal := by
      funext t
      exact finiteVariationIntegral_time_eq_integral t ω
    have htend : Tendsto (fun t : ℝ≥0 => Q t ω) atTop atTop := by
      rw [hfun]
      simpa [Z] using hω.2.2
    simpa [terminalValue] using terminalValue_eq_top_of_tendsto_atTop htend
  let M : ℝ≥0 → NullMeasurableSpace Ω P → EuclideanSpace ℝ (Fin 2) :=
    fun t ω => complexToPlane (N t ω)
  have hM : IsIsotropicWithRate 𝓖 P.completion M Q := by
    have hZeq : (fun t ω => planeToComplex (M t ω)) = N := by
      funext t ω
      exact planeToComplex_complexToPlane (N t ω)
    have hN' : IsComplexIsotropicWithRate 𝓖 P.completion
        (fun t ω => planeToComplex (M t ω)) Q := by
      rw [hZeq]
      exact hN
    exact (isIsotropicWithRate_two_iff h𝓖complete).2 hN'
  have hM0 : ∀ᵐ ω ∂P.completion, M 0 ω = 0 := by
    filter_upwards [hN0] with ω hω
    simp [M, hω, complexToPlane_zero]
  obtain ⟨hτ, β, hβfil, hβrel⟩ :=
    exists_brownian_timeChange_of_terminalValue_eq_top h𝓖complete hM hM0 hQtop
  let 𝓖β : Filtration ℝ≥0 (NullMeasurableSpace.instMeasurableSpace : MeasurableSpace Ω) :=
    inverseRateFiltration 𝓖 Q hτ
  have hβm : ∀ t : ℝ≥0,
      Measurable[NullMeasurableSpace.instMeasurableSpace] (β t) := fun t =>
    (hβfil.hasIndepFutureIncrements.adapted t).mono (𝓖β.le t) le_rfl
  have hN_ne : ∀ t ω, N t ω ≠ planeToComplex a := by
    intro t ω hEq
    change c * (Complex.exp (Z t ω) - 1) = planeToComplex a at hEq
    have hpc : planeToComplex a = -c := by simp [c]
    rw [hpc] at hEq
    have hcancel : c * (Complex.exp (Z t ω) - 1) = c * (-1) := by
      rw [mul_neg, mul_one]
      exact hEq
    have he : Complex.exp (Z t ω) - 1 = -1 := mul_left_cancel₀ hc hcancel
    have hexp : Complex.exp (Z t ω) = 0 := by
      have h := congrArg (fun w : ℂ => w + 1) he
      rw [sub_add_cancel, neg_add_cancel] at h
      exact h
    exact (Complex.exp_ne_zero (Z t ω)) hexp
  have hM_ne : ∀ t ω, M t ω ≠ a := by
    intro t ω h
    apply hN_ne t ω
    calc
      N t ω = planeToComplex (complexToPlane (N t ω)) :=
        (planeToComplex_complexToPlane (N t ω)).symm
      _ = planeToComplex (M t ω) := rfl
      _ = planeToComplex a := by rw [h]
  have hβavoid : ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0, β t ω ≠ a := by
    filter_upwards [hβrel, hstrict, hN.isCovariation_re.continuous, hN.isCovariation_re.zero]
      with ω hrel hst hQcont hQ0
    have hQeq : (fun t : ℝ≥0 => Q t ω) =
        fun t : ℝ≥0 => ∫ s in Set.Ioc 0 t, ‖deriv f (Z s ω)‖ ^ 2 ∂lebesgueNNReal := by
      funext t
      exact finiteVariationIntegral_time_eq_integral t ω
    have hQtend : Tendsto (fun t : ℝ≥0 => Q t ω) atTop atTop := by
      rw [hQeq]
      simpa [Z] using hst.2.2
    intro s
    obtain ⟨t, htfun⟩ := (tendsto_atTop_atTop.1 hQtend) s
    have ht : s ≤ Q t ω := htfun t le_rfl
    have hmemIcc : (s : ℝ) ∈ Set.Icc (Q 0 ω) (Q t ω) := by
      refine ⟨?_, ht⟩
      rw [hQ0]
      exact NNReal.coe_nonneg s
    obtain ⟨r, -, hrQ⟩ :=
      intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t) hQcont.continuousOn hmemIcc
    have hQr : Q r ω = (s : ℝ) := by simpa using hrQ
    have htoNN : (Q r ω).toNNReal = s := by
      rw [hQr]
      exact Real.toNNReal_coe
    have hMr_ne : β (Q r ω).toNNReal ω ≠ a := by
      rw [← hrel.2 r]
      exact hM_ne r ω
    simpa [htoNN] using hMr_ne
  have hβcont : ∀ᵐ ω ∂P.completion, Continuous fun t : ℝ≥0 => β t ω :=
    (isBrownianVec_iff.1 hβfil.isBrownianVec).2.2
  have hβAvoid : ∀ᵐ ω ∂P.completion, AvoidPath a (fun t : ℝ≥0 => β t ω) := by
    filter_upwards [hβavoid, hβcont] with ω hne hcont
    exact (avoidPath_iff_forall_ne hcont).2 hne
  have hlaw : P.completion.map (fun ω : NullMeasurableSpace Ω P => fun t : ℝ≥0 => β t ω) =
      P.completion.map (fun ω : NullMeasurableSpace Ω P => fun t : ℝ≥0 => B t ω) :=
    Kallenberg.Internal.Brownian.map_path_eq_of_isBrownianVec hBm hBc hβm hβfil.isBrownianVec
  have hBAvoid : ∀ᵐ ω ∂P.completion, AvoidPath a (fun t : ℝ≥0 => B t ω) :=
    ae_avoidPath_of_map_eq hβm hBm hlaw.symm hβAvoid
  have hBcont : ∀ᵐ ω ∂P.completion, Continuous fun t : ℝ≥0 => B t ω :=
    (isBrownianVec_iff.1 hBc).2.2
  have hres : ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0, B t ω ≠ a := by
    filter_upwards [hBAvoid, hBcont] with ω hAv hcont
    exact (avoidPath_iff_forall_ne hcont).1 hAv
  rw [← Measure.ae_completion]
  exact hres

/-! ### The origin is polar for planar Brownian motion -/

set_option linter.style.haveILetI false in
private theorem ae_planar_forall_ne_zero_of_pos {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → B t ω ≠ 0 := by
  obtain ⟨𝓖, -, h𝓖complete, h𝓖rc, h𝓖Brownian⟩ :=
    exists_completeInduced_of_isBrownianVec (P := P) (B := B) hB
  haveI nodeC19PolarCompletionProbability :
      IsProbabilityMeasure (α := NullMeasurableSpace Ω P) P.completion :=
    ⟨by change P Set.univ = 1; exact measure_univ⟩
  haveI nodeC19PolarCompletionProbabilityOuter :
      IsProbabilityMeasure (α := Ω) P.completion :=
    ⟨by change P Set.univ = 1; exact measure_univ⟩
  haveI nodeC19PolarRightContinuous : 𝓖.IsRightContinuous := h𝓖rc
  have hBc : IsBrownianVec B P.completion := h𝓖Brownian.isBrownianVec
  have hBm : ∀ t : ℝ≥0,
      Measurable[NullMeasurableSpace.instMeasurableSpace] (B t) := fun t =>
    (h𝓖Brownian.hasIndepFutureIncrements.adapted t).mono (𝓖.le t) le_rfl
  let E2 := EuclideanSpace ℝ (Fin 2)
  have hshift (s : ℝ≥0) (hs : 0 < s) :
      ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0, B (s + t) ω ≠ 0 := by
    let X : NullMeasurableSpace Ω P → E2 := fun ω => B s ω
    let Y : NullMeasurableSpace Ω P → (ℝ≥0 → E2) := fun ω t => B (s + t) ω - B s ω
    have hXm : Measurable X := hBm s
    have hYm : Measurable Y :=
      measurable_pi_iff.2 fun t => (hBm (s + t)).sub (hBm s)
    have hYvec : IsBrownianVec (fun t ω => B (s + t) ω - B s ω) P.completion :=
      Kallenberg.Internal.Brownian.isBrownianVec_shift hBc s
    have hXY : IndepFun X Y P.completion := by
      have hYind := h𝓖Brownian.hasIndepFutureIncrements.indep s
      have hXle : MeasurableSpace.comap X inferInstance ≤ 𝓖 s :=
        (h𝓖Brownian.hasIndepFutureIncrements.adapted s).comap_le
      have hInd : Indep (MeasurableSpace.comap X inferInstance)
          (MeasurableSpace.comap Y inferInstance) P.completion :=
        indep_of_indep_of_le_left hYind.symm hXle
      exact (IndepFun_iff_Indep X Y P.completion).2 hInd
    have hXne : ∀ᵐ ω ∂P.completion, X ω ≠ 0 :=
      ae_brownianVec_eval_ne_zero_of_pos hBc hs
    have hsec_zero : ∀ x : E2, x ≠ 0 →
        (P.completion.map Y) {y : ℝ≥0 → E2 | ¬ AvoidPath (-x) y} = 0 := by
      intro x hx
      have hxneg : -x ≠ 0 := neg_ne_zero.mpr hx
      have hYne : ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0,
          (fun t ω => B (s + t) ω - B s ω) t ω ≠ -x :=
        ae_planar_forall_ne_of_ne_zero hYvec hxneg
      have hYcont : ∀ᵐ ω ∂P.completion, Continuous fun t : ℝ≥0 => Y ω t :=
        (isBrownianVec_iff.1 hYvec).2.2
      have hYAvoid : ∀ᵐ ω ∂P.completion, AvoidPath (-x) (Y ω) := by
        filter_upwards [hYne, hYcont] with ω hne hcont
        exact (avoidPath_iff_forall_ne hcont).2 hne
      have hE := (measurableSet_avoidPath_path (E := E2) (-x)).compl
      change (P.completion.map Y) {y : ℝ≥0 → E2 | AvoidPath (-x) y}ᶜ = 0
      rw [Measure.map_apply hYm hE]
      rw [ae_iff] at hYAvoid
      change P.completion (Y ⁻¹' {y : ℝ≥0 → E2 | AvoidPath (-x) y}ᶜ) = 0 at hYAvoid
      exact hYAvoid
    have hBad : MeasurableSet {p : E2 × (ℝ≥0 → E2) | ¬ AvoidPath (-p.1) p.2} :=
      measurableSet_not_avoidPath_neg (E := E2)
    have hpair : Measurable fun ω : NullMeasurableSpace Ω P => (X ω, Y ω) :=
      hXm.prodMk hYm
    have hmap := hXY.map_prod_eq_prod_map_map hXm.aemeasurable hYm.aemeasurable
    have hXne_map : ∀ᵐ x ∂(P.completion.map X), x ≠ 0 := by
      rw [ae_iff]
      rw [show {x : E2 | ¬ x ≠ 0} = {0} by ext x; simp]
      rw [Measure.map_apply hXm (measurableSet_singleton (0 : E2))]
      have hpre : X ⁻¹' ({0} : Set E2) = {ω : NullMeasurableSpace Ω P | ¬ X ω ≠ 0} := by
        ext ω
        simp
      rw [hpre]
      rw [ae_iff] at hXne
      exact hXne
    have hprod_zero : (P.completion.map X).prod (P.completion.map Y)
        {p : E2 × (ℝ≥0 → E2) | ¬ AvoidPath (-p.1) p.2} = 0 := by
      rw [Measure.prod_apply hBad]
      have hsec : ∀ᵐ x ∂(P.completion.map X),
          (P.completion.map Y) ((fun y : ℝ≥0 → E2 => (x, y)) ⁻¹'
            {p : E2 × (ℝ≥0 → E2) | ¬ AvoidPath (-p.1) p.2}) = 0 := by
        filter_upwards [hXne_map] with x hx
        exact hsec_zero x hx
      calc
        (∫⁻ x, (P.completion.map Y) ((fun y : ℝ≥0 → E2 => (x, y)) ⁻¹'
            {p : E2 × (ℝ≥0 → E2) | ¬ AvoidPath (-p.1) p.2})
            ∂(P.completion.map X))
            = ∫⁻ _x, (0 : ℝ≥0∞) ∂(P.completion.map X) := lintegral_congr_ae hsec
        _ = 0 := by simp
    have hpair_zero : P.completion {ω : NullMeasurableSpace Ω P |
        ¬ AvoidPath (-X ω) (Y ω)} = 0 := by
      have hset : {ω : NullMeasurableSpace Ω P | ¬ AvoidPath (-X ω) (Y ω)} =
          (fun ω : NullMeasurableSpace Ω P => (X ω, Y ω)) ⁻¹'
            {p : E2 × (ℝ≥0 → E2) | ¬ AvoidPath (-p.1) p.2} := rfl
      rw [hset, ← Measure.map_apply hpair hBad, hmap]
      exact hprod_zero
    have hAvoid : ∀ᵐ ω ∂P.completion, AvoidPath (-(X ω)) (Y ω) := by
      rw [ae_iff]
      exact hpair_zero
    have hYcont : ∀ᵐ ω ∂P.completion, Continuous fun t : ℝ≥0 => Y ω t :=
      (isBrownianVec_iff.1 hYvec).2.2
    filter_upwards [hAvoid, hYcont] with ω hAv hcont
    have hne : ∀ t : ℝ≥0, Y ω t ≠ -(X ω) :=
      (avoidPath_iff_forall_ne hcont).1 hAv
    intro t hBt
    apply hne t
    simp [Y, X, hBt]
  have hEach : ∀ n : ℕ, ∀ᵐ ω ∂P.completion,
      ∀ t : ℝ≥0, B (1 / ((n + 1 : ℕ) : ℝ≥0) + t) ω ≠ 0 := by
    intro n
    have hpos : (0 : ℝ≥0) < 1 / ((n + 1 : ℕ) : ℝ≥0) := by positivity
    exact hshift _ hpos
  have hAll := ae_all_iff.2 hEach
  have hresPc : ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0, 0 < t → B t ω ≠ 0 := by
    filter_upwards [hAll] with ω hω t ht
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) htpos
    let sn : ℝ≥0 := 1 / ((n + 1 : ℕ) : ℝ≥0)
    have hsn_coe : (sn : ℝ) = 1 / ((n : ℝ) + 1) := by
      dsimp [sn]
      push_cast
      ring
    have hsn_le : sn ≤ t := by
      apply NNReal.coe_le_coe.mp
      rw [hsn_coe]
      exact hn.le
    have hadd : sn + (t - sn) = t := add_tsub_cancel_of_le hsn_le
    have h := hω n (t - sn)
    rwa [hadd] at h
  rw [← Measure.ae_completion]
  exact hresPc

/-! ### Polarity of singleton points for planar Brownian motion -/

private theorem ae_planar_hittingPos_singleton_eq_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} (hB : IsBrownianVec B P)
    (a : EuclideanSpace ℝ (Fin 2)) : ∀ᵐ ω ∂P, hittingPos B {a} ω = ⊤ := by
  by_cases ha : a = 0
  · subst ha
    filter_upwards [ae_planar_forall_ne_zero_of_pos hB] with ω hne
    exact hittingPos_eq_top_iff.mpr fun t ht hmem => hne t ht (by simpa using hmem)
  · filter_upwards [ae_planar_forall_ne_of_ne_zero hB ha] with ω hne
    exact hittingPos_eq_top_iff.mpr fun t _ hmem => hne t (by simpa using hmem)

/-- [kallenberg2021], Theorem 19.6 (i) (Lévy, Kakutani): for a Brownian motion `B` in `ℝ^d`,
`d ≥ 2`, and each fixed `a`, the time `τ_a = inf {t > 0 ; B_t = a}` is almost surely infinite. The
null set depends on `a`. -/
theorem ae_hittingPos_singleton_eq_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (hd : 2 ≤ d)
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P)
    (a : EuclideanSpace ℝ (Fin d)) : ∀ᵐ ω ∂P, hittingPos B {a} ω = ⊤ := by
  let B2 : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω => projFin2 hd (B t ω)
  have hB2 : IsBrownianVec B2 P := isBrownianVec_projFin2 hd hB
  let a2 : EuclideanSpace ℝ (Fin 2) := projFin2 hd a
  filter_upwards [ae_planar_hittingPos_singleton_eq_top hB2 a2] with ω hhit
  refine hittingPos_eq_top_iff.mpr fun t ht hmem => ?_
  have hmem2 : B2 t ω ∈ ({a2} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hBt : B t ω = a := by simpa using hmem
    simp [B2, a2, hBt]
  exact ((hittingPos_eq_top_iff.mp hhit) t ht) hmem2

/-! ### Isotropic local martingales avoid each fixed nonzero point -/

set_option linter.style.haveILetI false in
/-- [kallenberg2021], after Theorem 19.6: an isotropic continuous local martingale `M` in `ℝ^d`,
`d ≥ 2`, with `M 0 = 0`, almost surely avoids each fixed point `a ≠ 0`. The book says this of
complex martingales, the case `d = 2`. -/
theorem ae_forall_ne_of_isIsotropicWithRate {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} (hd : 2 ≤ d)
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → ℝ}
    (hM : IsIsotropicWithRate 𝓕 P M C) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ≠ 0) : ∀ᵐ ω ∂P, ∀ t, M t ω ≠ a := by
  haveI nodeC19PolarNeZeroD : NeZero d := ⟨by omega⟩
  obtain ⟨hτ, Ω', m', P', 𝓖', π, β, hP', hext, hβfil, hβrel⟩ :=
    exists_brownian_timeChange (𝓕 := 𝓕) h𝓕 hM hM0
  haveI nodeC19PolarExtensionProbability : IsProbabilityMeasure P' := hP'
  have hβhit : ∀ᵐ ω' ∂P', hittingPos β {a} ω' = ⊤ :=
    ae_hittingPos_singleton_eq_top hd hβfil.isBrownianVec a
  have hβ0 : ∀ᵐ ω' ∂P', β 0 ω' = 0 :=
    eval_zero_ae_eq_zero_of_isBrownianVec hβfil.isBrownianVec
  have hβall : ∀ᵐ ω' ∂P', ∀ t : ℝ≥0, β t ω' ≠ a := by
    filter_upwards [hβhit, hβ0] with ω' hhit h0 t ht
    by_cases hzero : t = 0
    · have h0a : (0 : EuclideanSpace ℝ (Fin d)) = a := by
        simpa [hzero, h0] using ht
      exact ha h0a.symm
    · exact ((hittingPos_eq_top_iff.mp hhit) t (pos_iff_ne_zero.mpr hzero))
        (by simpa using ht)
  let E := EuclideanSpace ℝ (Fin d)
  have hMm : ∀ t : ℝ≥0, Measurable (M t) := fun t =>
    (hM.isContinuousLocalMartingale.toIsLocalMartingale.stronglyAdapted.adapted t).mono
      (𝓕.le t) le_rfl
  have hMcont : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 => M t ω :=
    hM.isContinuousLocalMartingale.continuous
  have hMcontπ : ∀ᵐ ω' ∂P', Continuous fun t : ℝ≥0 => M t (π ω') :=
    hext.measurePreserving.quasiMeasurePreserving.ae hMcont
  let BadM : Set Ω := {ω | ¬ AvoidPath a (fun t : ℝ≥0 => M t ω)}
  have hBadM : MeasurableSet BadM := by
    have hEb := (measurableSet_avoidPath_path (E := E) a).compl
    have h := (measurable_pi_iff.2 hMm) hEb
    convert h using 1
    ext ω
    rfl
  let BadMπ : Set Ω' := {ω' | ¬ AvoidPath a (fun t : ℝ≥0 => M t (π ω'))}
  have hBadMπ : MeasurableSet BadMπ := by
    have hMmπ : ∀ t : ℝ≥0, Measurable fun ω' => M t (π ω') := fun t =>
      (hMm t).comp hext.measurePreserving.measurable
    have hEb := (measurableSet_avoidPath_path (E := E) a).compl
    have h := (measurable_pi_iff.2 hMmπ) hEb
    convert h using 1
    ext ω'
    rfl
  have hgoodπ : ∀ᵐ ω' ∂P', AvoidPath a (fun t : ℝ≥0 => M t (π ω')) := by
    filter_upwards [hβrel, hβall, hMcontπ] with ω' hrel hβne hMc
    have hne : ∀ t : ℝ≥0, M t (π ω') ≠ a := by
      intro t hEq
      have hEqβ : β (C t (π ω')).toNNReal ω' = a := by
        rw [← hrel.2 t]
        exact hEq
      exact hβne (C t (π ω')).toNNReal hEqβ
    exact (avoidPath_iff_forall_ne hMc).2 hne
  have hBadMπ_zero : P' BadMπ = 0 := by
    have h := ae_iff.mp hgoodπ
    simpa [BadMπ] using h
  have hpre_zero : P' (π ⁻¹' BadM) = 0 := by
    refine measure_mono_null ?_ hBadMπ_zero
    intro ω' hω'
    exact hω'
  have hBadM_zero : P BadM = 0 := by
    rw [← hext.measurePreserving.measure_preimage hBadM.nullMeasurableSet]
    exact hpre_zero
  have hgoodM : ∀ᵐ ω ∂P, AvoidPath a (fun t : ℝ≥0 => M t ω) := by
    rw [ae_iff]
    exact hBadM_zero
  filter_upwards [hgoodM, hMcont] with ω hAv hcont
  exact (avoidPath_iff_forall_ne hcont).1 hAv

end Kallenberg.Internal.BrownianCalculus
