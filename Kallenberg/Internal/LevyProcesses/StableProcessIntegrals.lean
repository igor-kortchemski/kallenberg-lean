/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.StableProcessCharacteristics
public import Kallenberg.PointProcesses.DefinitionChecks
public import Kallenberg.Internal.PointProcesses.PoissonIntegral
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Compensator.JumpDecomposition
public import Kallenberg.Internal.LevyProcesses.CompensatorClock
public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.Internal.LevyProcesses.PredictablePoissonMapping
public import Kallenberg.Internal.LevyProcesses.CompensatorIndependenceCriteria
public import Kallenberg.Internal.LevyProcesses.JumpIntegralChecks
public import Kallenberg.Internal.LevyProcesses.LevyRepresentationExistence
public import Kallenberg.Internal.LevyProcesses.LevyItoConstruction
public import Kallenberg.Internal.LevyProcesses.LevyRepresentationCharacteristics
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.LevyProcesses.EuclideanLine
public import Kallenberg.Internal.LevyProcesses.IndependentIncrements
public import Kallenberg.Internal.LevyProcesses.JumpSets
public import Kallenberg.Internal.LevyProcesses.SigmaFields
public import Kallenberg.Internal.LevyProcesses.StableLevyMeasures
public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.JumpIntegrals

/-! # Time change of the integrals with respect to a stable process

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.CouplingAndTimeChange`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-! ### Elementary facts on the one-dimensional embedding and stable Lévy measures -/

private lemma measurable_coord_one : Measurable fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0 :=
  (measurable_pi_apply 0).comp (WithLp.measurable_ofLp 2 _)

private lemma lintegral_min_stableLevyMeasure_Ioi_lt_top {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (cpos cneg : ℝ≥0) :
    ∫⁻ x in Set.Ioi 0, min ‖x‖ₑ 1 ∂(stableLevyMeasure p cpos cneg) < ∞ := by
  let ν := stableLevyMeasure p cpos cneg
  let g : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((if 0 < x then (cpos : ℝ) else (cneg : ℝ)) * |x| ^ (-p - 1))
  have hg_meas : Measurable g := by
    apply ENNReal.measurable_ofReal.comp
    exact (Measurable.ite measurableSet_Ioi measurable_const measurable_const).mul (by fun_prop)
  have hf_meas : Measurable fun x : ℝ ↦ min ‖x‖ₑ 1 :=
    measurable_enorm.min measurable_const
  have hIoc : ∫⁻ x in Set.Ioc 0 1, min ‖x‖ₑ 1 ∂ν < ∞ := by
    have hcongr : ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        min ‖x‖ₑ 1 * g x = ENNReal.ofReal ((cpos : ℝ) * x ^ (-p)) := by
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx1 : x ≤ 1 := hx.2
      have hnorm : ‖x‖ₑ = ENNReal.ofReal x := Real.enorm_eq_ofReal hx0.le
      have hmin : min ‖x‖ₑ 1 = ENNReal.ofReal x := by
        rw [hnorm, ← ENNReal.ofReal_one]
        exact min_eq_left (ENNReal.ofReal_le_ofReal hx1)
      have hgx : g x = ENNReal.ofReal ((cpos : ℝ) * x ^ (-p - 1)) := by
        simp [g, hx0, abs_of_pos hx0]
      rw [hmin, hgx, ← ENNReal.ofReal_mul hx0.le]
      congr 1
      have hxpow : x ^ (-p - 1) * x = x ^ (-p) := by
        calc x ^ (-p - 1) * x = x ^ (-p - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = x ^ (-p - 1 + 1) := (Real.rpow_add hx0 (-p - 1) 1).symm
          _ = x ^ (-p) := by ring_nf
      calc x * ((cpos : ℝ) * x ^ (-p - 1)) = (cpos : ℝ) * (x ^ (-p - 1) * x) := by ring
        _ = (cpos : ℝ) * x ^ (-p) := by rw [hxpow]
    calc
      ∫⁻ x in Set.Ioc 0 1, min ‖x‖ₑ 1 ∂ν
          = ∫⁻ x in Set.Ioc 0 1, (g * fun x : ℝ ↦ min ‖x‖ₑ 1) x ∂volume := by
            change ∫⁻ x in Set.Ioc 0 1, min ‖x‖ₑ 1 ∂(stableLevyMeasure p cpos cneg) = _
            rw [stableLevyMeasure,
              setLIntegral_withDensity_eq_lintegral_mul₀ hg_meas.aemeasurable hf_meas.aemeasurable
                measurableSet_Ioc]
      _ = ∫⁻ x in Set.Ioc 0 1, ENNReal.ofReal ((cpos : ℝ) * x ^ (-p)) ∂volume := by
            refine setLIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
            simp only [Pi.mul_apply]
            rw [mul_comm]
            exact hcongr x hx
      _ < ∞ := by
            have hInt : IntegrableOn (fun x : ℝ ↦ (cpos : ℝ) * x ^ (-p)) (Set.Ioc 0 1) := by
              have h1 : IntegrableOn (fun x : ℝ ↦ x ^ (-p)) (Set.Ioc 0 1) := by
                rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
                exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
              exact h1.const_mul _
            have hnn : ∀ᵐ x ∂(volume.restrict (Set.Ioc 0 1)), 0 ≤ (cpos : ℝ) * x ^ (-p) := by
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
              exact mul_nonneg cpos.coe_nonneg (Real.rpow_nonneg hx.1.le _)
            rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn]
            exact ENNReal.ofReal_lt_top
  have hIoi1 : ∫⁻ x in Set.Ioi 1, min ‖x‖ₑ 1 ∂ν < ∞ := by
    have hcongr : ∀ x ∈ Set.Ioi (1 : ℝ),
        min ‖x‖ₑ 1 * g x = ENNReal.ofReal ((cpos : ℝ) * x ^ (-p - 1)) := by
      intro x hx
      change (1 : ℝ) < x at hx
      have hx1 : 0 < x := by linarith
      have hnorm : ‖x‖ₑ = ENNReal.ofReal x := Real.enorm_eq_ofReal hx1.le
      have hmin : min ‖x‖ₑ 1 = 1 := by
        rw [hnorm, ← ENNReal.ofReal_one]
        exact min_eq_right (ENNReal.ofReal_le_ofReal hx.le)
      have hgx : g x = ENNReal.ofReal ((cpos : ℝ) * x ^ (-p - 1)) := by
        simp [g, hx1, abs_of_pos hx1]
      rw [hmin, one_mul, hgx]
    calc
      ∫⁻ x in Set.Ioi 1, min ‖x‖ₑ 1 ∂ν
          = ∫⁻ x in Set.Ioi 1, (g * fun x : ℝ ↦ min ‖x‖ₑ 1) x ∂volume := by
            change ∫⁻ x in Set.Ioi 1, min ‖x‖ₑ 1 ∂(stableLevyMeasure p cpos cneg) = _
            rw [stableLevyMeasure,
              setLIntegral_withDensity_eq_lintegral_mul₀ hg_meas.aemeasurable hf_meas.aemeasurable
                measurableSet_Ioi]
      _ = ∫⁻ x in Set.Ioi 1, ENNReal.ofReal ((cpos : ℝ) * x ^ (-p - 1)) ∂volume := by
            refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
            simp only [Pi.mul_apply]
            rw [mul_comm]
            exact hcongr x hx
      _ < ∞ := by
            have hInt : IntegrableOn (fun x : ℝ ↦ (cpos : ℝ) * x ^ (-p - 1)) (Set.Ioi 1) :=
              (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
            have hnn : ∀ᵐ x ∂(volume.restrict (Set.Ioi 1)), 0 ≤ (cpos : ℝ) * x ^ (-p - 1) := by
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
              have hx' : (0 : ℝ) < x := lt_trans zero_lt_one hx
              exact mul_nonneg cpos.coe_nonneg (Real.rpow_nonneg hx'.le _)
            rw [← ofReal_integral_eq_lintegral_ofReal hInt hnn]
            exact ENNReal.ofReal_lt_top
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi 1 = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro (⟨hx0, _⟩ | hx1)
      · exact hx0
      · linarith
    · intro hx0
      by_cases hx1 : x ≤ 1
      · exact Or.inl ⟨hx0, hx1⟩
      · exact Or.inr (lt_of_not_ge hx1)
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact not_lt_of_ge hx.2 hx'
  rw [← hunion, lintegral_union measurableSet_Ioi hdisj]
  exact ENNReal.add_lt_top.2 ⟨hIoc, hIoi1⟩

/-- For `0 < p < 1`, the stable Lévy measure has finite `∫ min (|x|, 1)`, so it has locally finite
total variation. -/
theorem lintegral_min_stableLevyMeasure_lt_top {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (cpos cneg : ℝ≥0) :
    ∫⁻ x : ℝ, min ‖x‖ₑ 1 ∂(stableLevyMeasure p cpos cneg) < ∞ := by
  let ν := stableLevyMeasure p cpos cneg
  have hpos : ∫⁻ x in Set.Ioi 0, min ‖x‖ₑ 1 ∂ν < ∞ :=
    lintegral_min_stableLevyMeasure_Ioi_lt_top hp0 hp1 cpos cneg
  have hneg : ∫⁻ x in Set.Iio 0, min ‖x‖ₑ 1 ∂ν < ∞ := by
    have hmap := map_neg_restrict_Ioi ν
    rw [stableLevyMeasure_map_neg hp0 cpos cneg] at hmap
    have hcomp : ∫⁻ x in Set.Iio 0, min ‖x‖ₑ 1 ∂ν
        = ∫⁻ x in Set.Ioi 0, min ‖x‖ₑ 1 ∂(stableLevyMeasure p cneg cpos) := by
      rw [← hmap]
      rw [lintegral_map (measurable_enorm.min measurable_const) measurable_neg]
      refine lintegral_congr fun y ↦ ?_
      simp
    rw [hcomp]
    exact lintegral_min_stableLevyMeasure_Ioi_lt_top hp0 hp1 cneg cpos
  have hzero : ∫⁻ x in ({0} : Set ℝ), min ‖x‖ₑ 1 ∂ν = 0 := by
    simp [ν, stableLevyMeasure_singleton_zero]
  have hcover : Set.Iio (0 : ℝ) ∪ ({0} ∪ Set.Ioi 0) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases hx : x < 0
    · exact Or.inl hx
    · by_cases hx0 : x = 0
      · exact Or.inr (Or.inl hx0)
      · exact Or.inr (Or.inr (lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hx0)))
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) ({0} ∪ Set.Ioi 0) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi] at hx hx'
    rcases hx' with rfl | hx'
    · exact (lt_irrefl 0 hx).elim
    · exact (lt_asymm hx hx').elim
  have hdisj' : Disjoint ({0} : Set ℝ) (Set.Ioi 0) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact (lt_irrefl 0 hx').elim
  have htot : ∫⁻ x, min ‖x‖ₑ 1 ∂ν =
      ∫⁻ x in Set.Iio 0, min ‖x‖ₑ 1 ∂ν +
        (∫⁻ x in ({0} : Set ℝ), min ‖x‖ₑ 1 ∂ν +
          ∫⁻ x in Set.Ioi 0, min ‖x‖ₑ 1 ∂ν) := by
    rw [← lintegral_union measurableSet_Ioi hdisj',
      ← lintegral_union (measurableSet_singleton 0 |>.union measurableSet_Ioi) hdisj, hcover]
    simp
  rw [htot]
  exact ENNReal.add_lt_top.2 ⟨hneg, ENNReal.add_lt_top.2 ⟨by rw [hzero]; exact ENNReal.zero_lt_top, hpos⟩⟩

/-- Step for [kallenberg2021], Proposition 16.19: the value at time `1` of a real Lévy process with
measurable coordinates has real characteristics `(a, b, ν)`. -/
theorem exists_hasRealCharacteristics_of_isLevyProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ}
    (hZm : ∀ t, Measurable (Z t)) (hZ : IsLevyProcess Z P) :
    ∃ a : ℝ≥0, ∃ b : ℝ, ∃ ν : Measure ℝ, HasRealCharacteristics (P.map (Z 1)) a b ν := by
  have hZE : IsLevyProcess (fun t ω ↦ toEuclideanOne (Z t ω)) P :=
    isLevyProcess_toEuclideanOne hZ
  obtain ⟨T, hT, -⟩ := Kallenberg.Internal.Feller.IsLevyProcess_existsUnique_hasCharacteristics hZE
  let a : ℝ≥0 := Real.toNNReal (T.cov 0 0)
  have ha : ((a : ℝ≥0) : ℝ) = T.cov 0 0 := Real.coe_toNNReal _ T.posSemidef.diag_nonneg
  let b : ℝ := T.drift 0
  let ν : Measure ℝ := T.levy.map fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0
  refine ⟨a, b, ν, T, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i
    fin_cases j
    simpa using ha.symm
  · rw [show T.drift = toEuclideanOne b from (toEuclideanOne_coordinate T.drift).symm]
  · dsimp [ν]
    rw [Measure.map_map continuous_toEuclideanOne.measurable measurable_coord_one]
    have hid : (toEuclideanOne ∘ fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) = id := by
      funext u
      exact toEuclideanOne_coordinate u
    rw [hid, Measure.map_id]
  · have hmap : (P.map (Z 1)).map toEuclideanOne =
        P.map (fun ω ↦ toEuclideanOne (Z 1 ω)) := by
      rw [Measure.map_map continuous_toEuclideanOne.measurable (hZm 1)]
      congr 1
    rw [hmap]
    exact hT

/-- Step for [kallenberg2021], Proposition 16.19: for a strictly `p`-stable real Lévy process with
`0 < p < 1`, such that `X_1` is not almost surely constant, the law of `X_1` has no Gaussian part
and its Lévy measure is stable. -/
theorem stableLevyMeasure_of_isStrictlyStable {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P)
    (hstable : IsStrictlyStable X p P) (hnd : ¬ ∃ c, ∀ᵐ ω ∂P, X 1 ω = c) :
    ∃ cpos cneg : ℝ≥0, ∃ b : ℝ, (0 < cpos ∨ 0 < cneg) ∧
      HasRealCharacteristics (P.map (X 1)) 0 b (stableLevyMeasure p cpos cneg) := by
  obtain ⟨a, b, ν, hchar⟩ := exists_hasRealCharacteristics_of_isLevyProcess hXm hX
  have hweak : IsWeaklyStable X p P := by
    intro r hr
    refine ⟨0, ?_⟩
    simpa only [zero_mul, add_zero] using hstable r hr
  have hiff := Kallenberg.Internal.LevyProcesses.isWeaklyStable_iff_of_isLevyProcess hXm hX hnd hchar hp0
  have hres := hiff.mp hweak
  rcases hres with ⟨hp2, hν0⟩ | ⟨hp2, ha0, cpos, cneg, hν⟩
  · linarith
  · refine ⟨cpos, cneg, b, ?_, ?_⟩
    · by_contra hnot
      push Not at hnot
      have hcp : cpos = 0 := le_antisymm hnot.1 zero_le
      have hcn : cneg = 0 := le_antisymm hnot.2 zero_le
      have hνzero : ν = 0 := by
        rw [hν, hcp, hcn, stableLevyMeasure]
        simp
      obtain ⟨T, hcovT, hdriftT, hlevyT, hT₀⟩ := hchar
      apply hnd
      have hleft : IsProbabilityMeasure (P.map (fun ω ↦ toEuclideanOne (X 1 ω))) := by
        constructor
        change (P.map (toEuclideanOne ∘ X 1)) Set.univ = 1
        rw [Measure.map_apply (continuous_toEuclideanOne.measurable.comp (hXm 1)) MeasurableSet.univ]
        simp
      have hmapE : P.map (fun ω ↦ toEuclideanOne (X 1 ω))
          = (P.map (X 1)).map toEuclideanOne := by
        rw [Measure.map_map continuous_toEuclideanOne.measurable (hXm 1)]
        congr 1
      have hT : HasCharacteristics (P.map (fun ω ↦ toEuclideanOne (X 1 ω))) T := by
        rw [hmapE]
        exact hT₀
      have hdirac : P.map (fun ω ↦ toEuclideanOne (X 1 ω)) = Measure.dirac (toEuclideanOne b) := by
        apply Measure.ext_of_charFun
        funext u
        rw [Kallenberg.Internal.InfinitelyDivisible.charFun_eq_cexp_levyExponent hT u, charFun_dirac]
        congr 1
        have hcov0 : T.cov = 0 := by
          ext i j
          rw [hcovT]
          simp [ha0]
        have hlevy0 : T.levy = 0 := by rw [hlevyT, hνzero]; simp
        simp [Kallenberg.Internal.InfinitelyDivisible.levyExponent, hcov0, hdriftT, hlevy0, real_inner_comm]
      have hcoord : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) := measurable_coord_one
      have hrealLaw : P.map (X 1) = Measure.dirac b := by
        have hm := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ μ.map (fun u ↦ u 0)) hdirac
        rw [hmapE, Measure.map_map hcoord continuous_toEuclideanOne.measurable,
          Measure.map_dirac' hcoord] at hm
        have hid : ((fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) ∘ toEuclideanOne) = id := by
          funext x
          exact toEuclideanOne_apply x
        rw [hid, Measure.map_id] at hm
        exact hm
      exact ⟨b, HasLaw.ae_eq_of_dirac ⟨(hXm 1).aemeasurable, hrealLaw⟩⟩
    · rw [← ha0, ← hν]
      exact hchar

/-- For `0 < p < 1`, the Lévy intensity of a stable Lévy measure has finite `∫ min (|x|, 1)` over
`(0, t] × (ℝ \ {0})`. -/
theorem lintegral_min_enorm_one_levyIntensity_stable_Ioc_lt_top {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (cpos cneg : ℝ≥0) (t : ℝ≥0) :
    ∫⁻ q in Set.Ioc 0 t ×ˢ Set.univ, min ‖q.2.val‖ₑ 1
      ∂(levyIntensity (stableLevyMeasure p cpos cneg)) < ∞ := by
  let ν : Measure ℝ := stableLevyMeasure p cpos cneg
  have : SigmaFinite ν := by
    dsimp [ν, stableLevyMeasure]
    infer_instance
  let ρ : Measure (JumpVector ℝ) := ν.comap JumpVector.val
  have hval : Measurable (JumpVector.val : JumpVector ℝ → ℝ) := JumpVector.measurable_val
  have hsub : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton 0).compl
  have hval_emb : MeasurableEmbedding (JumpVector.val : JumpVector ℝ → ℝ) := by
    change MeasurableEmbedding (Subtype.val : {x : ℝ // x ≠ 0} → ℝ)
    exact MeasurableEmbedding.subtype_coe hsub
  have hmeas : Measurable fun q : ℝ≥0 × JumpVector ℝ ↦ min ‖q.2.val‖ₑ 1 :=
    (measurable_enorm.comp (hval.comp measurable_snd)).min measurable_const
  have hinner : ∫⁻ y : JumpVector ℝ, min ‖y.val‖ₑ 1 ∂ρ < ∞ := by
    have hcomp : ∫⁻ y : JumpVector ℝ, min ‖y.val‖ₑ 1 ∂ρ
        = ∫⁻ x in {x : ℝ | x ≠ 0}, min ‖x‖ₑ 1 ∂ν := by
      exact lintegral_subtype_comap hsub (fun x : ℝ ↦ min ‖x‖ₑ 1)
    rw [hcomp]
    have hzero : ∫⁻ x in ({0} : Set ℝ), min ‖x‖ₑ 1 ∂ν = 0 := by
      rw [Measure.restrict_singleton]
      simp [ν, stableLevyMeasure_singleton_zero]
    have hsum := lintegral_add_compl (μ := ν) (s := ({0} : Set ℝ))
      (f := fun x : ℝ ↦ min ‖x‖ₑ 1) (measurableSet_singleton 0)
    rw [hzero, zero_add] at hsum
    rw [show {x : ℝ | x ≠ 0} = ({0} : Set ℝ)ᶜ by ext; simp, hsum]
    exact lintegral_min_stableLevyMeasure_lt_top hp0 hp1 cpos cneg
  have hmapρ : ρ.map JumpVector.val = ν.restrict {x : ℝ | x ≠ 0} := by
    change (ν.comap Subtype.val).map Subtype.val = ν.restrict {x : ℝ | x ≠ 0}
    exact map_comap_subtype_coe hsub ν
  have : SigmaFinite ρ := by
    refine SigmaFinite.of_map (μ := ρ) (f := JumpVector.val) hval.aemeasurable ?_
    rw [hmapρ]
    infer_instance
  let _ := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  calc
    ∫⁻ q in Set.Ioc 0 t ×ˢ Set.univ, min ‖q.2.val‖ₑ 1 ∂(levyIntensity ν)
        = ∫⁻ q, min ‖q.2.val‖ₑ 1
            ∂((lebesgueNNReal.prod ρ).restrict (Set.Ioc 0 t ×ˢ Set.univ)) := rfl
    _ = ∫⁻ q, min ‖q.2.val‖ₑ 1
            ∂((lebesgueNNReal.restrict (Set.Ioc 0 t)).prod (ρ.restrict Set.univ)) := by
          rw [← Measure.prod_restrict (Set.Ioc 0 t) Set.univ]
    _ = ∫⁻ q, min ‖q.2.val‖ₑ 1
            ∂((lebesgueNNReal.restrict (Set.Ioc 0 t)).prod ρ) := by rw [Measure.restrict_univ]
    _ = ∫⁻ s, ∫⁻ y : JumpVector ℝ, min ‖y.val‖ₑ 1 ∂ρ
            ∂(lebesgueNNReal.restrict (Set.Ioc 0 t)) := by
          rw [lintegral_prod _ (hmeas.aemeasurable)]
    _ = (∫⁻ y : JumpVector ℝ, min ‖y.val‖ₑ 1 ∂ρ) *
            lebesgueNNReal (Set.Ioc 0 t) := by
          simp [lintegral_const]
    _ < ∞ := by
          rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
          simp only [ENNReal.coe_zero, tsub_zero]
          exact ENNReal.mul_lt_top hinner ENNReal.coe_lt_top

/-! ### Sums of real jumps, as functionals of the jump measure -/

private lemma measurable_jumpVector_of_val {α : Type*} [MeasurableSpace α] {f : α → JumpVector ℝ}
    (h : Measurable fun a ↦ (f a).val) : Measurable f := by
  change Measurable fun a ↦ (⟨(f a).val, (f a).2⟩ : {x : ℝ // x ≠ 0})
  exact h.subtype_mk

private lemma measurable_ofReal_mark (c : ℝ) :
    Measurable fun p : ℝ≥0 × JumpVector ℝ ↦ ENNReal.ofReal (c * p.2.val) :=
  (measurable_jump_val.const_mul c).ennreal_ofReal

/-- The sum of the positive parts of `c x`, over the points `(s, x)` with `s ≤ t`. -/
private noncomputable def partSum (c : ℝ) (η : Measure (ℝ≥0 × JumpVector ℝ)) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ p in Set.Iic t ×ˢ Set.univ, ENNReal.ofReal (c * p.2.val) ∂η

/-- The sum of the marks `x` over the points `(s, x)` with `s ≤ t`. -/
private noncomputable def markSum (η : Measure (ℝ≥0 × JumpVector ℝ)) (t : ℝ≥0) : ℝ :=
  (partSum 1 η t).toReal - (partSum (-1) η t).toReal

private lemma measurable_partSum (c : ℝ) (t : ℝ≥0) : Measurable fun η ↦ partSum c η t := by
  have hS : MeasurableSet (Set.Iic t ×ˢ (Set.univ : Set (JumpVector ℝ))) := measurableSet_Iic.prod .univ
  simp only [partSum, ← lintegral_indicator hS]
  exact Measure.measurable_lintegral ((measurable_ofReal_mark c).indicator hS)

private lemma measurable_markSum : Measurable fun (η : Measure (ℝ≥0 × JumpVector ℝ)) t ↦ markSum η t :=
  measurable_pi_iff.2 fun t ↦ (measurable_partSum 1 t).ennreal_toReal.sub (measurable_partSum (-1) t).ennreal_toReal

/-- The measure on the times that puts at `s` the positive part of `c x`, for each point `(s, x)`.
-/
private noncomputable def partMeasure (c : ℝ) (η : Measure (ℝ≥0 × JumpVector ℝ)) : Measure ℝ≥0 :=
  (η.withDensity fun p ↦ ENNReal.ofReal (c * p.2.val)).map Prod.fst

private lemma setLIntegral_partMeasure (c : ℝ) (η : Measure (ℝ≥0 × JumpVector ℝ)) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f)
    {S : Set ℝ≥0} (hS : MeasurableSet S) :
    ∫⁻ s in S, f s ∂partMeasure c η = ∫⁻ p in S ×ˢ Set.univ, f p.1 * ENNReal.ofReal (c * p.2.val) ∂η := by
  have hpre : (Prod.fst ⁻¹' S : Set (ℝ≥0 × JumpVector ℝ)) = S ×ˢ Set.univ := by ext p; simp
  rw [partMeasure, setLIntegral_map hS hf measurable_fst, hpre]
  exact (setLIntegral_withDensity_eq_setLIntegral_mul η (measurable_ofReal_mark c) (hf.comp measurable_fst)
    (hS.prod .univ)).trans (lintegral_congr fun p ↦ mul_comm _ _)

private lemma partMeasure_apply (c : ℝ) (η : Measure (ℝ≥0 × JumpVector ℝ)) {S : Set ℝ≥0} (hS : MeasurableSet S) :
    partMeasure c η S = ∫⁻ p in S ×ˢ Set.univ, ENNReal.ofReal (c * p.2.val) ∂η := by
  have h := setLIntegral_partMeasure c η (f := fun _ ↦ 1) measurable_const hS
  simpa using h

private lemma restrict_Ioc_eq_Iic {η : Measure (ℝ≥0 × JumpVector ℝ)} (h0 : η ({0} ×ˢ Set.univ) = 0) (t : ℝ≥0) :
    η.restrict (Set.Ioc 0 t ×ˢ Set.univ) = η.restrict (Set.Iic t ×ˢ Set.univ) := by
  refine Measure.restrict_congr_set (ae_eq_set.2 ⟨?_, ?_⟩)
  · refine measure_mono_null (fun q hq ↦ ?_) measure_empty
    exact hq.2 ⟨hq.1.1.2, trivial⟩
  · refine measure_mono_null (fun q hq ↦ ?_) h0
    refine ⟨?_, trivial⟩
    by_contra hne
    exact hq.2 ⟨⟨pos_iff_ne_zero.2 hne, hq.1.1⟩, trivial⟩

private lemma partMeasure_Ioc (c : ℝ) {η : Measure (ℝ≥0 × JumpVector ℝ)} (h0 : η ({0} ×ˢ Set.univ) = 0) (t : ℝ≥0) :
    partMeasure c η (Set.Ioc 0 t) = partSum c η t := by
  rw [partMeasure_apply c η measurableSet_Ioc, restrict_Ioc_eq_Iic h0, partSum]

private lemma partMeasure_zero (c : ℝ) {η : Measure (ℝ≥0 × JumpVector ℝ)} (h0 : η ({0} ×ˢ Set.univ) = 0) :
    partMeasure c η {0} = 0 := by
  rw [partMeasure_apply c η (measurableSet_singleton 0), Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]

/-! ### The time change of a pure jump path -/

/-- A nonzero number, as a mark. -/
private def markOf (x : ℝ) (h : x ≠ 0) : JumpVector ℝ := ⟨x, h⟩

open Classical in
/-- The mark `a x`, if `a ≠ 0`; the mark is not changed if `a = 0`. -/
private noncomputable def scaleMark (a : ℝ) (z : JumpVector ℝ) : JumpVector ℝ :=
  if h : a = 0 then z else markOf (a * z.val) (mul_ne_zero h z.2)

private lemma scaleMark_val {a : ℝ} (ha : a ≠ 0) (z : JumpVector ℝ) : (scaleMark a z).val = a * z.val := by
  rw [scaleMark, dite_eq_right ha]
  rfl

private lemma measurable_scaleMark : Measurable fun q : ℝ × JumpVector ℝ ↦ scaleMark q.1 q.2 := by
  classical
  refine measurable_jumpVector_of_val ?_
  have e : (fun q : ℝ × JumpVector ℝ ↦ (scaleMark q.1 q.2).val) =
      fun q ↦ if q.1 = 0 then q.2.val else q.1 * q.2.val := by
    funext q
    by_cases h : q.1 = 0
    · simp [scaleMark, h]
    · simp [scaleMark_val h, h]
  rw [e]
  exact Measurable.ite (measurable_fst (measurableSet_singleton 0)) (JumpVector.measurable_val.comp measurable_snd)
    (measurable_fst.mul (JumpVector.measurable_val.comp measurable_snd))

/-- The image of the points `(u, x)` with `v u ≠ 0` under the map `(u, x) ↦ (a u, v u x)`. -/
private noncomputable def changedMeasure (v : ℝ≥0 → ℝ) (a : ℝ≥0 → ℝ≥0) (η : Measure (ℝ≥0 × JumpVector ℝ)) :
    Measure (ℝ≥0 × JumpVector ℝ) :=
  (η.restrict {p | v p.1 ≠ 0}).map fun p ↦ (a p.1, scaleMark (v p.1) p.2)

private lemma measurable_change {v : ℝ≥0 → ℝ} (hv : Measurable v) {a : ℝ≥0 → ℝ≥0} (ha : Measurable a) :
    Measurable fun p : ℝ≥0 × JumpVector ℝ ↦ (a p.1, scaleMark (v p.1) p.2) :=
  (ha.comp measurable_fst).prodMk (measurable_scaleMark.comp ((hv.comp measurable_fst).prodMk measurable_snd))

private lemma partSum_changedMeasure (c : ℝ) {v : ℝ≥0 → ℝ} (hv : Measurable v) (hv0 : ∀ s, 0 ≤ v s) {a : ℝ≥0 → ℝ≥0}
    (ha : Measurable a) (η : Measure (ℝ≥0 × JumpVector ℝ)) (s : ℝ≥0) :
    partSum c (changedMeasure v a η) s =
      ∫⁻ p in {u | a u ≤ s} ×ˢ Set.univ, ENNReal.ofReal (v p.1) * ENNReal.ofReal (c * p.2.val) ∂η := by
  have hD : MeasurableSet {p : ℝ≥0 × JumpVector ℝ | v p.1 ≠ 0} :=
    (hv.comp measurable_fst) (measurableSet_singleton 0).compl
  have hS : MeasurableSet ({u | a u ≤ s} ×ˢ (Set.univ : Set (JumpVector ℝ))) := (ha measurableSet_Iic).prod .univ
  have hpre : (fun p : ℝ≥0 × JumpVector ℝ ↦ (a p.1, scaleMark (v p.1) p.2)) ⁻¹' (Set.Iic s ×ˢ Set.univ) =
      {u | a u ≤ s} ×ˢ Set.univ := by
    ext p
    simp
  rw [partSum, changedMeasure, setLIntegral_map (measurableSet_Iic.prod .univ) (measurable_ofReal_mark c)
    (measurable_change hv ha), hpre, ← lintegral_indicator hS, ← lintegral_indicator hD, ← lintegral_indicator hS]
  refine lintegral_congr fun p ↦ ?_
  by_cases h : v p.1 = 0
  · rw [Set.indicator_of_notMem (by simpa using h)]
    by_cases hp : p ∈ ({u | a u ≤ s} ×ˢ (Set.univ : Set (JumpVector ℝ)))
    · rw [Set.indicator_of_mem hp, h]
      simp
    · rw [Set.indicator_of_notMem hp]
  · rw [Set.indicator_of_mem (show p ∈ {p : ℝ≥0 × JumpVector ℝ | v p.1 ≠ 0} from h)]
    by_cases hp : p ∈ ({u | a u ≤ s} ×ˢ (Set.univ : Set (JumpVector ℝ)))
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, scaleMark_val h, ← ENNReal.ofReal_mul (hv0 _)]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]

/-- The path `x` is the sum of its jumps, given by `η`, and `v ≥ 0`. If the sums of the points of
`η`, and of its image under the clock of `ρ` and the multiplication by `v`, are absolutely
convergent, then `x` has locally finite variation, `v` is integrable for `|dx|`, and the integral
`∫ v dx`, at the inverse clock, is the sum of the marks of the image of `η`. -/
private lemma pathIntegral_inverseClock_eq_markSum {η : Measure (ℝ≥0 × JumpVector ℝ)} (h0 : η ({0} ×ˢ Set.univ) = 0)
    (hη : ∀ c : ℝ, ∀ t, partSum c η t ≠ ∞) {x : ℝ≥0 → ℝ} (hx : ∀ t, x t = markSum η t) {v : ℝ≥0 → ℝ} (hv : Measurable v)
    (hv0 : ∀ s, 0 ≤ v s) {ρ : Measure ℝ≥0} (hfin : ρ.IsBoundedlyFinite) (hρ : ∀ s, ρ {s} = 0) (hinf : ρ Set.univ = ∞)
    (hN : ∀ c : ℝ, ∀ s, partSum c (changedMeasure v (Measure.clock ρ) η) s ≠ ∞) :
    (LocallyBoundedVariationOn x Set.univ ∧ ∀ t, IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x)) ∧
      ∀ s, pathIntegral v x (Measure.inverseClock ρ s) = markSum (changedMeasure v (Measure.clock ρ) η) s := by
  have hm := measurable_clock hfin
  have hspec (c : ℝ) := Internal.StochasticCalculus.pathMeasure_toReal_measure_Ioc (ν := partMeasure c η) (partMeasure_zero c h0)
    fun t ↦ by rw [partMeasure_Ioc c h0]; exact hη c t
  have hxab (t : ℝ≥0) : x t - x 0 = (partMeasure 1 η (Set.Ioc 0 t)).toReal - (partMeasure (-1) η (Set.Ioc 0 t)).toReal := by
    have e (c : ℝ) : partSum c η 0 = 0 := by rw [← partMeasure_Ioc c h0]; simp
    rw [hx t, hx 0, markSum, markSum, e, e, partMeasure_Ioc _ h0, partMeasure_Ioc _ h0]
    simp
  have hxeq : x = fun t ↦ (partMeasure 1 η (Set.Ioc 0 t)).toReal - (partMeasure (-1) η (Set.Ioc 0 t)).toReal := by
    funext t
    rw [hx t, markSum, partMeasure_Ioc _ h0, partMeasure_Ioc _ h0]
  have hbv : LocallyBoundedVariationOn x Set.univ := by
    rw [hxeq]
    exact Internal.StochasticCalculus.locallyBoundedVariationOn_sub ((hspec 1).1.monotoneOn _).locallyBoundedVariationOn
      ((hspec (-1)).1.monotoneOn _).locallyBoundedVariationOn
  have hrc : IsRightContinuous x := by
    rw [hxeq]
    exact fun t ↦ ((hspec 1).2.1 t).sub ((hspec (-1)).2.1 t)
  have hval (c : ℝ) (s : ℝ≥0) : ∫⁻ u in Set.Ioc 0 (Measure.inverseClock ρ s), ENNReal.ofReal (v u) ∂partMeasure c η =
      partSum c (changedMeasure v (Measure.clock ρ) η) s := by
    rw [setLIntegral_partMeasure c η hv.ennreal_ofReal measurableSet_Ioc, restrict_Ioc_eq_Iic h0,
      partSum_changedMeasure c hv hv0 hm]
    have hset : {u | Measure.clock ρ u ≤ s} = Set.Iic (Measure.inverseClock ρ s) := by
      ext u
      exact clock_le_iff_le_inverseClock hfin hρ hinf u s
    rw [hset]
  have hint (c : ℝ) (t : ℝ≥0) : IntegrableOn v (Set.Ioc 0 t) (partMeasure c η) := by
    have hle : t ≤ Measure.inverseClock ρ (Measure.clock ρ t) :=
      (clock_le_iff_le_inverseClock hfin hρ hinf t _).1 le_rfl
    refine IntegrableOn.mono_set ⟨hv.aestronglyMeasurable, ?_⟩ (Set.Ioc_subset_Ioc_right hle)
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hv0), hval]
    exact (hN c _).lt_top
  have hint' (c : ℝ) (t : ℝ≥0) : IntegrableOn v (Set.Ioc 0 t) (pathMeasure fun t ↦ (partMeasure c η (Set.Ioc 0 t)).toReal) := by
    rw [(hspec c).2.2]
    exact hint c t
  refine ⟨⟨hbv, fun t ↦ ?_⟩, fun s ↦ ?_⟩
  · refine IntegrableOn.mono_measure ((hint' 1 t).add_measure (hint' (-1) t)) ?_
    exact Internal.StochasticCalculus.pathVariationMeasure_le_add hrc (hspec 1).1 (hspec 1).2.1 (hspec (-1)).1 (hspec (-1)).2.1 hxab
  · rw [Internal.StochasticCalculus.pathIntegral_eq_sub hbv hrc (hspec 1).1 (hspec 1).2.1 (hspec (-1)).1 (hspec (-1)).2.1 hxab
      (hint' 1 _) (hint' (-1) _), (hspec 1).2.2, (hspec (-1)).2.2, markSum,
      integral_eq_lintegral_of_nonneg_ae (.of_forall hv0) hv.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (.of_forall hv0) hv.aestronglyMeasurable, hval, hval]

/-! ### The jumps of a path after a change of scale -/

/-- An integral for the jump point measure of a real path, as a sum over all times. -/
private lemma lintegral_jumpPointMeasure_eq_tsum {x : ℝ≥0 → ℝ} {h : ℝ≥0 → ℝ → ℝ≥0∞}
    (hm : Measurable fun p : ℝ≥0 × JumpVector ℝ ↦ h p.1 p.2.val) (h0 : ∀ s, h s 0 = 0) :
    ∫⁻ p, h p.1 p.2.val ∂jumpPointMeasure x = ∑' s : ℝ≥0, h s (pathJump x s) := by
  refine (lintegral_jumpPointMeasure hm).trans ?_
  refine tsum_subtype_eq_of_support_subset (f := fun s ↦ h s (pathJump x s)) (s := {t | 0 < t ∧ pathJump x t ≠ 0}) ?_
  intro s hs
  have hne : pathJump x s ≠ 0 := fun h' ↦ hs (by simp only [h', h0])
  refine ⟨pos_iff_ne_zero.2 ?_, hne⟩
  rintro rfl
  exact hne (pathJump_zero_eq x)

private lemma partSum_jumpPointMeasure (c : ℝ) (x : ℝ≥0 → ℝ) (t : ℝ≥0) :
    partSum c (jumpPointMeasure x) t = ∑' s : ℝ≥0, (Set.Iic t).indicator (fun s ↦ ENNReal.ofReal (c * pathJump x s)) s := by
  classical
  rw [partSum, ← lintegral_indicator (measurableSet_Iic.prod .univ)]
  have e (p : ℝ≥0 × JumpVector ℝ) : (Set.Iic t ×ˢ (Set.univ : Set (JumpVector ℝ))).indicator
      (fun p ↦ ENNReal.ofReal (c * p.2.val)) p = if p.1 ≤ t then ENNReal.ofReal (c * p.2.val) else 0 := by
    simp [Set.indicator_apply]
  simp only [e]
  rw [lintegral_jumpPointMeasure_eq_tsum (h := fun s y ↦ if s ≤ t then ENNReal.ofReal (c * y) else 0)
    (Measurable.ite (measurable_fst measurableSet_Iic) (measurable_ofReal_mark c) measurable_const) (by simp)]
  simp [Set.indicator_apply]

private lemma pathJump_const_mul {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (a : ℝ) (t : ℝ≥0) :
    pathJump (fun s ↦ a * x s) t = a * pathJump x t := by
  by_cases h : 𝓝[<] t = ⊥
  · simp only [pathJump, leftLim_eq_of_eq_bot _ h]
    ring
  · have hleft : Function.leftLim (fun s ↦ a * x s) t = a * Function.leftLim x t :=
      leftLim_eq_of_tendsto (h := neBot_iff.2 h) ((hx.tendsto_nhdsLT_leftLim t).const_mul a)
    unfold pathJump
    rw [hleft]
    ring

private lemma pathJump_comp_mul {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {r : ℝ≥0} (hr : 0 < r) (t : ℝ≥0) :
    pathJump (fun s ↦ x (r * s)) t = pathJump x (r * t) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [mul_zero, pathJump_zero_eq, pathJump_zero_eq]
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
  have hlim : Tendsto (fun s ↦ r * s) (𝓝[<] t) (𝓝[<] (r * t)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul r).tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_lt_mul_of_pos_left hs hr
  have hleft : Function.leftLim (fun s ↦ x (r * s)) t = Function.leftLim x (r * t) :=
    leftLim_eq_of_tendsto (h := hne) ((hx.tendsto_nhdsLT_leftLim (r * t)).comp hlim)
  unfold pathJump
  rw [hleft]

private lemma markSum_const_mul {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {a : ℝ} (ha : 0 ≤ a) (t : ℝ≥0) :
    markSum (jumpPointMeasure fun s ↦ a * x s) t = a * markSum (jumpPointMeasure x) t := by
  have e (c : ℝ) : partSum c (jumpPointMeasure fun s ↦ a * x s) t = ENNReal.ofReal a * partSum c (jumpPointMeasure x) t := by
    rw [partSum_jumpPointMeasure, partSum_jumpPointMeasure, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun s ↦ ?_
    by_cases hs : s ∈ Set.Iic t
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, pathJump_const_mul hx, ← ENNReal.ofReal_mul ha]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero]
  rw [markSum, markSum, e, e, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
  ring

private lemma markSum_comp_mul {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {r : ℝ≥0} (hr : 0 < r) (t : ℝ≥0) :
    markSum (jumpPointMeasure fun s ↦ x (r * s)) t = markSum (jumpPointMeasure x) (r * t) := by
  have e (c : ℝ) : partSum c (jumpPointMeasure fun s ↦ x (r * s)) t = partSum c (jumpPointMeasure x) (r * t) := by
    rw [partSum_jumpPointMeasure, partSum_jumpPointMeasure]
    refine Eq.trans (tsum_congr fun s ↦ ?_) ((Equiv.mulLeft₀ r hr.ne').tsum_eq _)
    have hiff : r * s ∈ Set.Iic (r * t) ↔ s ∈ Set.Iic t := mul_le_mul_iff_right₀ hr
    by_cases hs : s ∈ Set.Iic t
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (show Equiv.mulLeft₀ r hr.ne' s ∈ _ from hiff.2 hs),
        pathJump_comp_mul hx hr]
      rfl
    · rw [Set.indicator_of_notMem hs,
        Set.indicator_of_notMem (show Equiv.mulLeft₀ r hr.ne' s ∉ _ from fun h ↦ hs (hiff.1 h))]
  rw [markSum, markSum, e, e]

/-! ### Absolute convergence of the sum of the marks -/

private lemma markSum_eq_setIntegral {η : Measure (ℝ≥0 × JumpVector ℝ)} {t : ℝ≥0}
    (h : ∫⁻ p in Set.Iic t ×ˢ Set.univ, ‖p.2.val‖ₑ ∂η ≠ ∞) : markSum η t = ∫ p in Set.Iic t ×ˢ Set.univ, p.2.val ∂η := by
  have hi : IntegrableOn (fun p : ℝ≥0 × JumpVector ℝ ↦ p.2.val) (Set.Iic t ×ˢ Set.univ) η :=
    ⟨measurable_jump_val.aestronglyMeasurable, h.lt_top⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi, markSum, partSum, partSum]
  simp only [one_mul, neg_mul]

private lemma partSum_ne_top {η : Measure (ℝ≥0 × JumpVector ℝ)} {t : ℝ≥0}
    (h : ∫⁻ p in Set.Iic t ×ˢ Set.univ, ‖p.2.val‖ₑ ∂η ≠ ∞) (c : ℝ) : partSum c η t ≠ ∞ := by
  have hle : partSum c η t ≤ ‖c‖ₑ * ∫⁻ p in Set.Iic t ×ˢ Set.univ, ‖p.2.val‖ₑ ∂η := by
    rw [partSum, ← lintegral_const_mul _ measurable_jump_val.enorm]
    refine lintegral_mono fun p ↦ ?_
    rw [← enorm_mul, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact (hle.trans_lt (ENNReal.mul_lt_top enorm_lt_top h.lt_top)).ne

private lemma ae_lintegral_enorm_ne_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × JumpVector ℝ)} {μ : Measure (ℝ≥0 × JumpVector ℝ)} (hN : IsPoissonProcess N μ P)
    (hμ : ∀ t : ℝ≥0, ∫⁻ q in Set.Iic t ×ˢ Set.univ, min ‖q.2.val‖ₑ 1 ∂μ < ∞) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ q in Set.Iic t ×ˢ Set.univ, ‖q.2.val‖ₑ ∂N ω ≠ ∞ := by
  have h (n : ℕ) : ∀ᵐ ω ∂P, ∫⁻ q in Set.Iic (n : ℝ≥0) ×ˢ Set.univ, ‖q.2.val‖ₑ ∂N ω < ∞ := by
    have hS : MeasurableSet (Set.Iic (n : ℝ≥0) ×ˢ (Set.univ : Set (JumpVector ℝ))) := measurableSet_Iic.prod .univ
    have h1 := (Kallenberg.Internal.PointProcesses.ae_lintegral_lt_top_iff_of_isPoissonProcess hN
      (f := (Set.Iic (n : ℝ≥0) ×ˢ (Set.univ : Set (JumpVector ℝ))).indicator fun q ↦ ‖q.2.val‖ₑ)
      (measurable_jump_val.enorm.indicator hS) (fun q ↦ by
        by_cases hq : q ∈ Set.Iic (n : ℝ≥0) ×ˢ (Set.univ : Set (JumpVector ℝ))
        · rw [Set.indicator_of_mem hq]
          exact enorm_ne_top
        · rw [Set.indicator_of_notMem hq]
          exact ENNReal.zero_ne_top)).2 ?_
    · simpa only [lintegral_indicator hS] using h1
    · have h2 := hμ n
      rw [← lintegral_indicator hS] at h2
      refine (lintegral_congr fun q ↦ ?_).trans_lt h2
      by_cases hq : q ∈ Set.Iic (n : ℝ≥0) ×ˢ (Set.univ : Set (JumpVector ℝ))
      · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq]
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq]
        exact min_eq_left zero_le
  filter_upwards [ae_all_iff.2 h] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact ((lintegral_mono_set (Set.prod_mono (Set.Iic_subset_Iic.2 hn) le_rfl)).trans_lt (hω n)).ne

private lemma isRightContinuous_markSum {η : Measure (ℝ≥0 × JumpVector ℝ)} (h0 : η ({0} ×ˢ Set.univ) = 0)
    (hη : ∀ c : ℝ, ∀ t, partSum c η t ≠ ∞) : IsRightContinuous (markSum η) := by
  have hspec (c : ℝ) := Internal.StochasticCalculus.pathMeasure_toReal_measure_Ioc (ν := partMeasure c η) (partMeasure_zero c h0)
    fun t ↦ by rw [partMeasure_Ioc c h0]; exact hη c t
  have hxeq : markSum η = fun t ↦ (partMeasure 1 η (Set.Ioc 0 t)).toReal - (partMeasure (-1) η (Set.Ioc 0 t)).toReal := by
    funext t
    rw [markSum, partMeasure_Ioc _ h0, partMeasure_Ioc _ h0]
  rw [hxeq]
  exact fun t ↦ ((hspec 1).2.1 t).sub ((hspec (-1)).2.1 t)

/-! ### The jumps of a path in dimension one -/

/-- The mark `u 0`, for a nonzero vector `u` in dimension one. -/
private noncomputable def coordMark (u : JumpVector (EuclideanSpace ℝ (Fin 1))) : JumpVector ℝ :=
  markOf (u.val 0) fun h ↦ u.2 (by
    have h1 := toEuclideanOne_coordinate u.val
    rw [h, toEuclideanOne_zero] at h1
    exact h1.symm)

private lemma measurable_coordMark : Measurable coordMark :=
  measurable_jumpVector_of_val (measurable_coord_one.comp JumpVector.measurable_val)

private lemma measurable_coordMap :
    Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ (p.1, coordMark p.2) :=
  measurable_fst.prodMk (measurable_coordMark.comp measurable_snd)

private lemma enorm_coord (u : EuclideanSpace ℝ (Fin 1)) : ‖u 0‖ₑ = ‖u‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← norm_toEuclideanOne, toEuclideanOne_coordinate]

private lemma sigmaFinite_levyIntensity {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E]
    (ν : Measure E) [SigmaFinite ν] : SigmaFinite (levyIntensity ν) := by
  have h1 := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have h2 := sigmaFinite_comap_jumpVector_val ν
  exact inferInstanceAs (SigmaFinite (lebesgueNNReal.prod _))

private lemma levyIntensity_map_coordMark (ν : Measure ℝ) [SigmaFinite ν] [SigmaFinite (ν.map toEuclideanOne)] :
    (levyIntensity (ν.map toEuclideanOne)).map (fun p ↦ (p.1, coordMark p.2)) = levyIntensity ν := by
  have h0 := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have h1 := sigmaFinite_comap_jumpVector_val ν
  have h2 := sigmaFinite_comap_jumpVector_val (ν.map toEuclideanOne)
  have hρ : ((ν.map toEuclideanOne).comap JumpVector.val).map coordMark = ν.comap JumpVector.val := by
    ext s hs
    rw [Measure.map_apply measurable_coordMark hs, measurableEmbedding_jumpVector_val.comap_apply,
      measurableEmbedding_jumpVector_val.comap_apply, Measure.map_apply continuous_toEuclideanOne.measurable
        (measurableEmbedding_jumpVector_val.measurableSet_image.2 (measurable_coordMark hs))]
    congr 1
    ext x
    constructor
    · rintro ⟨u, hu, h⟩
      refine ⟨coordMark u, hu, ?_⟩
      change u.val 0 = x
      rw [h, toEuclideanOne_apply]
    · rintro ⟨z, hz, rfl⟩
      have hne : toEuclideanOne z.val ≠ 0 := fun h ↦ z.2 (show z.val = 0 by
        have h3 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h
        simpa only [toEuclideanOne_apply, PiLp.zero_apply] using h3)
      let u : JumpVector (EuclideanSpace ℝ (Fin 1)) := ⟨toEuclideanOne z.val, hne⟩
      have hu : coordMark u = z := Subtype.ext (toEuclideanOne_apply z.val)
      exact ⟨u, by rw [Set.mem_preimage, hu]; exact hz, rfl⟩
  have h3 := Measure.map_prod_map lebesgueNNReal ((ν.map toEuclideanOne).comap JumpVector.val) measurable_id measurable_coordMark
  rw [Measure.map_id, hρ] at h3
  exact h3.symm

private lemma jumpPointMeasure_map_coordMark {y : ℝ≥0 → EuclideanSpace ℝ (Fin 1)} (hy : IsCadlag y) :
    (jumpPointMeasure y).map (fun p ↦ (p.1, coordMark p.2)) = jumpPointMeasure fun t ↦ y t 0 := by
  have hc : Continuous fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0 := by fun_prop
  have hj (t : ℝ≥0) : pathJump (fun s ↦ y s 0) t = pathJump y t 0 := by
    by_cases h : 𝓝[<] t = ⊥
    · simp only [pathJump, leftLim_eq_of_eq_bot _ h]
      simp
    · have h1 : Function.leftLim (fun s ↦ y s 0) t = Function.leftLim y t 0 :=
        leftLim_eq_of_tendsto (h := neBot_iff.2 h) ((hc.tendsto _).comp (hy.tendsto_nhdsLT_leftLim t))
      unfold pathJump
      rw [h1]
      simp
  have hiff (t : ℝ≥0) : (0 < t ∧ pathJump y t ≠ 0) ↔ (0 < t ∧ pathJump (fun s ↦ y s 0) t ≠ 0) := by
    refine and_congr_right fun _ ↦ not_congr ?_
    rw [hj]
    refine ⟨fun h ↦ by rw [h]; rfl, fun h ↦ ?_⟩
    rw [← toEuclideanOne_coordinate (pathJump y t), h, toEuclideanOne_zero]
  rw [jumpPointMeasure, Measure.map_sum measurable_coordMap.aemeasurable, jumpPointMeasure]
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs, ← (Equiv.subtypeEquivRight hiff).tsum_eq]
  refine tsum_congr fun t ↦ ?_
  rw [Measure.map_dirac' measurable_coordMap]
  congr 2
  exact Prod.ext rfl (Subtype.ext (hj t).symm)

private lemma tendsto_compensatedJumpSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {η μ : Measure (ℝ≥0 × JumpVector E)} {t : ℝ≥0}
    (hη : IntegrableOn (fun p ↦ p.2.val) (Set.Ioc 0 t ×ˢ Set.univ) η)
    (hμ : IntegrableOn (fun p ↦ p.2.val) (smallJumps E t) μ) :
    Tendsto (fun r ↦ compensatedJumpSum η μ (jumpsAbove E r) t) (𝓝[>] 0)
      (𝓝 ((∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂η) - ∫ p in smallJumps E t, p.2.val ∂μ)) := by
  have hnorm : Measurable fun p : ℝ≥0 × JumpVector E ↦ ‖p.2.val‖ := (JumpVector.measurable_val.comp measurable_snd).norm
  have hA (r : ℝ) : MeasurableSet (jumpsAbove E r) := measurableSet_lt measurable_const hnorm
  have hfst : MeasurableSet {p : ℝ≥0 × JumpVector E | p.1 ∈ Set.Ioc 0 t} := measurable_fst measurableSet_Ioc
  have hsm : MeasurableSet (smallJumps E t) := hfst.inter (measurableSet_le hnorm measurable_const)
  have hla : MeasurableSet (largeJumps E t) := hfst.inter (measurableSet_lt measurable_const hnorm)
  have key {ρ : Measure (ℝ≥0 × JumpVector E)} (h : IntegrableOn (fun p ↦ p.2.val) (smallJumps E t) ρ) :
      Tendsto (fun r ↦ ∫ p in jumpsAbove E r ∩ smallJumps E t, p.2.val ∂ρ) (𝓝[>] 0) (𝓝 (∫ p in smallJumps E t, p.2.val ∂ρ)) := by
    have e (r : ℝ) : ∫ p in jumpsAbove E r ∩ smallJumps E t, p.2.val ∂ρ =
        ∫ p in smallJumps E t, (jumpsAbove E r).indicator (fun p ↦ p.2.val) p ∂ρ := by
      rw [setIntegral_indicator (hA r), Set.inter_comm]
    simp only [e]
    refine tendsto_integral_filter_of_dominated_convergence (fun p ↦ ‖p.2.val‖)
      (.of_forall fun r ↦ (Integrable.indicator h (hA r)).aestronglyMeasurable)
      (.of_forall fun r ↦ .of_forall fun p ↦ norm_indicator_le_norm_self _ _) h.norm (.of_forall fun p ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    have hpos : 0 < ‖p.2.val‖ := norm_pos_iff.2 p.2.2
    filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
    exact (Set.indicator_of_mem (s := jumpsAbove E r) (f := fun p : ℝ≥0 × JumpVector E ↦ p.2.val) (a := p) hr.2).symm
  have hun : Set.Ioc 0 t ×ˢ Set.univ = smallJumps E t ∪ largeJumps E t := by
    ext p
    simp only [smallJumps, largeJumps, Set.mem_prod, Set.mem_univ, and_true, Set.mem_union, Set.mem_ofPred_eq, ← and_or_left]
    exact ⟨fun h ↦ ⟨h, le_or_gt _ _⟩, fun h ↦ h.1⟩
  have hdis : Disjoint (smallJumps E t) (largeJumps E t) := Set.disjoint_left.2 fun p h1 h2 ↦ absurd h1.2 (not_le.2 h2.2)
  rw [hun] at hη ⊢
  rw [setIntegral_union hdis hla (hη.mono_set Set.subset_union_left) (hη.mono_set Set.subset_union_right), add_sub_right_comm]
  exact ((key (hη.mono_set Set.subset_union_left)).sub (key hμ)).add_const _

/-! ### A Lévy process with no Gaussian part and summable jumps -/

/-- A real Lévy process with no Gaussian part, with right-continuous paths with left limits, and
whose Lévy measure has a finite integral `∫ min (|x|, 1)`: its jump point process is Poisson, and at
every time it is the sum of a linear function and of its jumps. -/
private lemma exists_drift_of_isLevyProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    {b : ℝ} {ν : Measure ℝ} [SigmaFinite ν] (hchar : HasRealCharacteristics (P.map (X 1)) 0 b ν)
    (hν : ∀ t : ℝ≥0, ∫⁻ q in Set.Ioc 0 t ×ˢ Set.univ, min ‖q.2.val‖ₑ 1 ∂levyIntensity ν < ∞)
    {J : (ℝ≥0 → ℝ) → Measure (ℝ≥0 × JumpVector ℝ)} (hJm : Measurable J) (hJc : ∀ x, IsCadlag x → J x = jumpPointMeasure x)
    (hJ0 : ∀ x, J x ({0} ×ˢ Set.univ) = 0) :
    IsPoissonProcess (fun ω ↦ J fun t ↦ X t ω) (levyIntensity ν) P ∧
      ∃ c : ℝ, ∀ t : ℝ≥0, ∀ᵐ ω ∂P, X t ω = t * c + markSum (J fun t ↦ X t ω) t := by
  obtain ⟨T, hcov, hdrift, hlevy, hT⟩ := hchar
  have hi := continuous_toEuclideanOne
  let X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ toEuclideanOne (X t ω)
  have hX' : IsLevyProcess X' P := isLevyProcess_toEuclideanOne hX
  have hX'm (t : ℝ≥0) : Measurable (X' t) := hi.measurable.comp (hXm t)
  obtain ⟨Y, hXY, hYc, Ω', m', P', π, b', σ, ν', B, η, hP', hπ, -, hrep⟩ :=
    (hasStationaryIndepIncrements_iff_exists_isLevyItoRepresentation (fun t ↦ (hX'm t).aemeasurable) hX'.tendstoInMeasure
      hX'.zero).1 ⟨hX'.hasStationaryIncrements, hX'.hasIndepIncrements⟩
  have hpath : ∀ᵐ ω ∂P, ∀ t, X' t ω = Y t ω := by
    filter_upwards [hcad, hYc, ae_all_iff.2 fun q : ℚ≥0 ↦ hXY q] with ω h1 h2 h3 t
    exact congrFun (eq_of_isRightContinuous_of_eq_on_nnrat (f := fun t ↦ X' t ω)
      (h1.isRightContinuous.continuous_comp hi) h2.isRightContinuous h3) t
  have hpath' : ∀ᵐ ω' ∂P', ∀ t, X' t (π ω') = Y t (π ω') := hπ.quasiMeasurePreserving.ae hpath
  have hpsd : (σ * σ.transpose).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose σ
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  let T₁ : LevyTriple 1 := ⟨σ * σ.transpose, b', ν', hpsd, hrep.isLevyMeasure⟩
  have hT₁ : HasCharacteristics (P.map (X' 1)) T₁ := by
    have h := hasCharacteristics_of_isLevyItoRepresentation hrep (T := T₁) rfl rfl rfl
    have e : P'.map (fun ω' ↦ Y 1 (π ω')) = P.map (X' 1) := by
      rw [Measure.map_congr (g := X' 1 ∘ π) (hpath'.mono fun ω' h ↦ (h 1).symm), ← Measure.map_map (hX'm 1) hπ.measurable,
        hπ.map_eq]
    rwa [e] at h
  have hT' : HasCharacteristics (P.map (X' 1)) T := by
    rw [Measure.map_map hi.measurable (hXm 1)] at hT
    exact hT
  have hTT : T₁ = T := (Kallenberg.Internal.Feller.IsLevyProcess_existsUnique_hasCharacteristics hX').unique hT₁ hT'
  have hσ : σ = 0 := by
    have hc : σ * σ.transpose = T.cov := congrArg LevyTriple.cov hTT
    have h00 := congrFun (congrFun hc 0) 0
    rw [hcov] at h00
    ext i j
    fin_cases i
    fin_cases j
    simpa [Matrix.mul_apply] using h00
  have hν' : ν' = ν.map toEuclideanOne := (congrArg LevyTriple.levy hTT).trans hlevy
  subst hσ hν'
  have hsf : SigmaFinite (ν.map toEuclideanOne) := Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_isLevyMeasure hrep.isLevyMeasure
  have hsf' := sigmaFinite_levyIntensity ν
  have hmapν := levyIntensity_map_coordMark ν
  have hξ : IsPoissonProcess (fun ω' ↦ (η ω').map fun p ↦ (p.1, coordMark p.2)) (levyIntensity ν) P' := by
    have h1 : SigmaFinite ((levyIntensity (ν.map toEuclideanOne)).map fun p ↦ (p.1, coordMark p.2)) := by
      rw [hmapν]
      exact hsf'
    have h := Kallenberg.Internal.PointProcesses.isPoissonProcess_map_of_measurable measurable_coordMap hrep.isPoissonProcess
    rwa [hmapν] at h
  have hξJ : ∀ᵐ ω' ∂P', (η ω').map (fun p ↦ (p.1, coordMark p.2)) = J fun t ↦ X t (π ω') := by
    filter_upwards [hpath', ae_eq_jumpMeasure_of_isLevyItoRepresentation hrep, hπ.quasiMeasurePreserving.ae hcad] with ω' h1 h2 h3
    rw [h2.2, jumpMeasure, jumpPointMeasure_map_coordMark h2.1, hJc _ h3]
    congr 1
    funext t
    rw [← h1 t]
    exact toEuclideanOne_apply _
  have hN : Measurable fun ω ↦ J fun t ↦ X t ω := hJm.comp (measurable_pi_iff.2 hXm)
  have hid : IdentDistrib (fun ω ↦ J fun t ↦ X t ω) (fun ω' ↦ (η ω').map fun p ↦ (p.1, coordMark p.2)) P P' := by
    refine ⟨hN.aemeasurable, hξ.measurable.aemeasurable, ?_⟩
    rw [← hπ.map_eq, Measure.map_map hN hπ.measurable]
    exact Measure.map_congr (hξJ.mono fun ω' h ↦ h.symm)
  refine ⟨Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib hN hid hξ,
    b' 0 - (∫ x in {x : JumpVector (EuclideanSpace ℝ (Fin 1)) | ‖x.val‖ ≤ 1}, x.val ∂(ν.map toEuclideanOne).comap JumpVector.val) 0,
    fun t ↦ ?_⟩
  set m₀ := ∫ x in {x : JumpVector (EuclideanSpace ℝ (Fin 1)) | ‖x.val‖ ≤ 1}, x.val ∂(ν.map toEuclideanOne).comap JumpVector.val
    with hm₀
  have hset : MeasurableSet {ω | X t ω = t * (b' 0 - m₀ 0) + markSum (J fun t ↦ X t ω) t} :=
    measurableSet_eq_fun (hXm t) (measurable_const.add ((measurable_pi_iff.1 measurable_markSum t).comp hN))
  have hgpre : (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ (p.1, coordMark p.2)) ⁻¹' (Set.Ioc 0 t ×ˢ Set.univ) =
      Set.Ioc 0 t ×ˢ Set.univ := by
    ext p
    simp
  have hSm : MeasurableSet (Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector ℝ))) := measurableSet_Ioc.prod .univ
  have hvalm : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ p.2.val :=
    JumpVector.measurable_val.comp measurable_snd
  have hsmallset : smallJumps (EuclideanSpace ℝ (Fin 1)) t =
      Set.Ioc 0 t ×ˢ {x : JumpVector (EuclideanSpace ℝ (Fin 1)) | ‖x.val‖ ≤ 1} := by
    ext p
    rfl
  have hiμ : IntegrableOn (fun p ↦ p.2.val) (smallJumps (EuclideanSpace ℝ (Fin 1)) t) (levyIntensity (ν.map toEuclideanOne)) := by
    refine ⟨hvalm.aestronglyMeasurable, ?_⟩
    have h1 := hν t
    rw [← hmapν, setLIntegral_map hSm (measurable_jump_val.enorm.min measurable_const) measurable_coordMap, hgpre] at h1
    refine lt_of_le_of_lt ?_ h1
    have hsm : MeasurableSet (smallJumps (EuclideanSpace ℝ (Fin 1)) t) := by
      rw [hsmallset]
      exact measurableSet_Ioc.prod (measurableSet_le JumpVector.measurable_val.norm measurable_const)
    refine (setLIntegral_mono_ae' hsm (.of_forall fun p hp ↦ ?_)).trans
      (lintegral_mono_set (s := smallJumps (EuclideanSpace ℝ (Fin 1)) t) fun p hp ↦ ⟨hp.1, trivial⟩)
    change ‖p.2.val‖ₑ ≤ min ‖p.2.val 0‖ₑ 1
    rw [enorm_coord]
    refine le_min le_rfl ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.2
  have hM : ∫ p in smallJumps (EuclideanSpace ℝ (Fin 1)) t, p.2.val ∂levyIntensity (ν.map toEuclideanOne) = (t : ℝ) • m₀ := by
    have h1 := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
    have h2 := sigmaFinite_comap_jumpVector_val (ν.map toEuclideanOne)
    rw [hsmallset, levyIntensity, ← Measure.prod_restrict, integral_fun_snd (fun x : JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ x.val),
      measureReal_restrict_apply_univ, measureReal_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp [hm₀]
  have hmain : ∀ᵐ ω' ∂P', X t (π ω') = t * (b' 0 - m₀ 0) + markSum (J fun t ↦ X t (π ω')) t := by
    obtain ⟨Z, hZ, hZeq⟩ := hrep.ae_eq
    have hb := Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hrep.isPoissonProcess
    have hfix : (P'.bind η).fixedSites = ∅ := by
      rw [hb]
      exact (isJumpIntensity_levyIntensity hrep.isLevyMeasure).1
    have hlim := ((isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty hfix).1 hZ).2 t
    rw [hb] at hlim
    obtain ⟨r, hr, hae⟩ := hlim.exists_seq_tendsto_ae'
    have hIic (t : ℝ≥0) : ∫⁻ q in Set.Iic t ×ˢ Set.univ, min ‖q.2.val‖ₑ 1 ∂levyIntensity ν < ∞ := by
      rw [← restrict_Ioc_eq_Iic (levyIntensity_singleton_prod_of_sigmaFinite ν 0)]
      exact hν t
    filter_upwards [hae, hZeq, hpath', hξJ, ae_lintegral_enorm_ne_top hξ hIic] with ω' h1 h2 h3 h4 h5
    have hzer : ((η ω').map fun p ↦ (p.1, coordMark p.2)) ({0} ×ˢ Set.univ) = 0 := by
      rw [h4]
      exact hJ0 _
    have hiη : IntegrableOn (fun p ↦ p.2.val) (Set.Ioc 0 t ×ˢ Set.univ) (η ω') := by
      refine ⟨hvalm.aestronglyMeasurable, ?_⟩
      have h6 := (h5 t).lt_top
      rw [← restrict_Ioc_eq_Iic hzer, setLIntegral_map hSm measurable_jump_val.enorm measurable_coordMap, hgpre] at h6
      refine lt_of_le_of_lt (lintegral_mono fun p ↦ ?_) h6
      exact (enorm_coord p.2.val).ge
    have hZt := tendsto_nhds_unique h1 ((tendsto_compensatedJumpSum hiη hiμ).comp hr)
    have hS0 : (∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂η ω') 0 = markSum (J fun t ↦ X t (π ω')) t := by
      rw [← h4, markSum_eq_setIntegral (h5 t), ← restrict_Ioc_eq_Iic hzer,
        setIntegral_map hSm measurable_jump_val.aestronglyMeasurable measurable_coordMap.aemeasurable, hgpre]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hiη).symm
    have e : X' t (π ω') = (t : ℝ) • b' + ((∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂η ω') - (t : ℝ) • m₀) := by
      rw [h3 t, h2 t, hZt, hM]
      simp
    have e0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) e
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hS0] at e0
    rw [← toEuclideanOne_apply (X t (π ω'))]
    refine e0.trans ?_
    ring
  rw [← hπ.map_eq]
  exact (ae_map_iff hπ.measurable.aemeasurable hset).2 hmain

private lemma sigmaFinite_stableLevyMeasure (p : ℝ) (cpos cneg : ℝ≥0) : SigmaFinite (stableLevyMeasure p cpos cneg) := by
  dsimp only [stableLevyMeasure]
  infer_instance

/-- A strictly `p`-stable Lévy process with `0 < p < 1`, possibly constant at the time `1`, has the
characteristics `(0, b, ν)` with a stable Lévy measure `ν`, possibly zero. -/
private lemma exists_hasRealCharacteristics_of_isStrictlyStable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hXm : ∀ t, Measurable (X t))
    (hX : IsLevyProcess X P) (hstable : IsStrictlyStable X p P) :
    ∃ cpos cneg : ℝ≥0, ∃ b : ℝ, HasRealCharacteristics (P.map (X 1)) 0 b (stableLevyMeasure p cpos cneg) := by
  by_cases hnd : ∃ c, ∀ᵐ ω ∂P, X 1 ω = c
  · obtain ⟨c, hc⟩ := hnd
    have hlaw : (P.map (X 1)).map toEuclideanOne = Measure.dirac (toEuclideanOne c) := by
      rw [Measure.map_congr (g := fun _ ↦ c) hc, Measure.map_const, measure_univ, one_smul,
        Measure.map_dirac' continuous_toEuclideanOne.measurable]
    let T : LevyTriple 1 := ⟨0, toEuclideanOne c, 0, Matrix.PosSemidef.zero, ⟨by simp, by simp⟩⟩
    refine ⟨0, 0, c, T, ?_, rfl, ?_, ?_⟩
    · ext i j
      simp [T]
    · simp [T, stableLevyMeasure]
    · rw [hlaw]
      refine Kallenberg.Internal.InfinitelyDivisible.hasCharacteristics_of_charFun_eq fun u ↦ ?_
      rw [charFun_dirac]
      congr 1
      simp [Kallenberg.Internal.InfinitelyDivisible.levyExponent, T, real_inner_comm]
  · obtain ⟨cpos, cneg, b, -, h⟩ := stableLevyMeasure_of_isStrictlyStable hp0 hp1 hXm hX hstable hnd
    exact ⟨cpos, cneg, b, h⟩

private lemma isCadlag_comp_mul {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {r : ℝ≥0} (hr : 0 < r) : IsCadlag fun s ↦ x (r * s) := by
  refine ⟨fun t ↦ ?_, fun t ↦ ⟨Function.leftLim x (r * t), (hx.tendsto_nhdsLT_leftLim (r * t)).comp ?_⟩⟩
  · refine (hx.isRightContinuous (r * t)).tendsto.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul r).tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_lt_mul_of_pos_left hs hr
  · refine tendsto_nhdsWithin_iff.2 ⟨((continuous_const_mul r).tendsto t).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_lt_mul_of_pos_left hs hr

private lemma lintegral_min_levyIntensity_Iic {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (cpos cneg : ℝ≥0) (t : ℝ≥0) :
    ∫⁻ q in Set.Iic t ×ˢ Set.univ, min ‖q.2.val‖ₑ 1 ∂levyIntensity (stableLevyMeasure p cpos cneg) < ∞ := by
  have h := sigmaFinite_stableLevyMeasure p cpos cneg
  rw [← restrict_Ioc_eq_Iic (levyIntensity_singleton_prod_of_sigmaFinite _ 0)]
  exact lintegral_min_enorm_one_levyIntensity_stable_Ioc_lt_top hp0 hp1 cpos cneg t

/-- A strictly `p`-stable Lévy process with `0 < p < 1` is almost surely the sum of its jumps, which
form a Poisson process: the drift is zero by the scaling property. -/
private lemma exists_jump_form {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (hstable : IsStrictlyStable X p P)
    {J : (ℝ≥0 → ℝ) → Measure (ℝ≥0 × JumpVector ℝ)} (hJm : Measurable J) (hJc : ∀ x, IsCadlag x → J x = jumpPointMeasure x)
    (hJ0 : ∀ x, J x ({0} ×ˢ Set.univ) = 0) :
    ∃ cpos cneg : ℝ≥0, IsPoissonProcess (fun ω ↦ J fun t ↦ X t ω) (levyIntensity (stableLevyMeasure p cpos cneg)) P ∧
      ∀ᵐ ω ∂P, ∀ t, X t ω = markSum (J fun t ↦ X t ω) t := by
  obtain ⟨cpos, cneg, b, hchar⟩ := exists_hasRealCharacteristics_of_isStrictlyStable hp0 hp1 hXm hX hstable
  have hsf := sigmaFinite_stableLevyMeasure p cpos cneg
  obtain ⟨hN, c, hc⟩ := exists_drift_of_isLevyProcess hXm hX hcad hchar
    (lintegral_min_enorm_one_levyIntensity_stable_Ioc_lt_top hp0 hp1 cpos cneg) hJm hJc hJ0
  have hΦ : Measurable fun x : ℝ≥0 → ℝ ↦ x 1 - markSum (J x) 1 :=
    (measurable_pi_apply 1).sub ((measurable_pi_iff.1 measurable_markSum 1).comp hJm)
  set a : ℝ := ((2 : ℝ≥0) : ℝ) ^ p⁻¹ with ha
  have ha2 : 2 < a := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) ((one_lt_inv₀ hp0).2 hp1)
    simpa [ha] using h
  have h1 : ∀ᵐ ω ∂P, X (2 * 1) ω - markSum (J fun t ↦ X (2 * t) ω) 1 = 2 * c := by
    filter_upwards [hcad, hc 2] with ω h h'
    rw [hJc _ (isCadlag_comp_mul h two_pos), markSum_comp_mul h two_pos, ← hJc _ h, mul_one, h']
    push_cast
    ring
  have h2 : ∀ᵐ ω ∂P, a * X 1 ω - markSum (J fun t ↦ a * X t ω) 1 = a * c := by
    filter_upwards [hcad, hc 1] with ω h h'
    have hcm : IsCadlag fun t ↦ a * X t ω := h.continuous_comp (continuous_const_mul a)
    rw [hJc _ hcm, markSum_const_mul h (by linarith), ← hJc _ h, h']
    push_cast
    ring
  have h3 : ∀ᵐ ω ∂P, a * X 1 ω - markSum (J fun t ↦ a * X t ω) 1 = 2 * c :=
    ((hstable 2 two_pos).comp hΦ).ae_snd (p := fun y ↦ y = 2 * c) (measurableSet_singleton _) h1
  have hc0 : c = 0 := by
    obtain ⟨ω, h4, h5⟩ := (h2.and h3).exists
    have h6 : (a - 2) * c = 0 := by linarith
    exact (mul_eq_zero.1 h6).resolve_left (by linarith)
  refine ⟨cpos, cneg, hN, ?_⟩
  filter_upwards [hcad, ae_all_iff.2 fun q : ℚ≥0 ↦ hc q,
    ae_lintegral_enorm_ne_top hN (lintegral_min_levyIntensity_Iic hp0 hp1 cpos cneg)] with ω h4 h5 h6 t
  refine congrFun (eq_of_isRightContinuous_of_eq_on_nnrat (f := fun t ↦ X t ω) h4.isRightContinuous
    (isRightContinuous_markSum (hJ0 _) fun c t ↦ partSum_ne_top (h6 t) c) fun q ↦ ?_) t
  have h7 := h5 q
  rwa [hc0, mul_zero, zero_add] at h7

/-! ### The time change of the intensity -/

private lemma isBoundedlyFinite_of_lintegral_min {μ : Measure (ℝ≥0 × JumpVector ℝ)}
    (hμ : ∀ t : ℝ≥0, ∫⁻ q in Set.Iic t ×ˢ Set.univ, min ‖q.2.val‖ₑ 1 ∂μ < ∞) : μ.IsBoundedlyFinite := by
  refine ⟨fun B hB ↦ ?_⟩
  obtain ⟨T, hT⟩ := hB.image_fst.bddAbove
  obtain ⟨r, hr0, hr⟩ := (JumpVector_isBounded_iff (Prod.snd '' B)).mp hB.image_snd
  have hS : MeasurableSet (Set.Iic T ×ˢ {x : JumpVector ℝ | r ≤ ‖x.val‖}) :=
    measurableSet_Iic.prod (measurableSet_le measurable_const JumpVector.measurable_val.norm)
  have hsub : B ⊆ Set.Iic T ×ˢ {x : JumpVector ℝ | r ≤ ‖x.val‖} :=
    fun q hq ↦ ⟨hT ⟨q, hq, rfl⟩, hr q.2 ⟨q, hq, rfl⟩⟩
  have h1 : min (ENNReal.ofReal r) 1 * μ (Set.Iic T ×ˢ {x : JumpVector ℝ | r ≤ ‖x.val‖}) ≤
      ∫⁻ q in Set.Iic T ×ˢ Set.univ, min ‖q.2.val‖ₑ 1 ∂μ := by
    rw [← setLIntegral_const]
    refine (setLIntegral_mono_ae' hS (.of_forall fun q hq ↦ ?_)).trans
      (lintegral_mono_set (Set.prod_mono le_rfl (Set.subset_univ _)))
    refine min_le_min_right _ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hq.2
  have hc : min (ENNReal.ofReal r) 1 ≠ 0 := (lt_min (ENNReal.ofReal_pos.2 hr0) one_pos).ne'
  exact (measure_mono hsub).trans_lt (ENNReal.lt_top_of_mul_ne_top_right (h1.trans_lt (hμ T)).ne hc)

/-- The image of the stable Lévy measure under the multiplication by `v > 0` is `v ^ p` times the
measure. -/
private lemma lintegral_scaleMark {p : ℝ} (hp : 0 < p) (cpos cneg : ℝ≥0) {v : ℝ} (hv : 0 < v) {h : JumpVector ℝ → ℝ≥0∞}
    (hh : Measurable h) : ∫⁻ x, h (scaleMark v x) ∂(stableLevyMeasure p cpos cneg).comap JumpVector.val =
      ENNReal.ofReal (v ^ p) * ∫⁻ x, h x ∂(stableLevyMeasure p cpos cneg).comap JumpVector.val := by
  have hs : Measurable (scaleMark v) := measurable_scaleMark.comp (measurable_const.prodMk measurable_id)
  have hpow : 0 < v ^ p := Real.rpow_pos_of_pos hv p
  have key : ((stableLevyMeasure p cpos cneg).comap JumpVector.val).map (scaleMark v) =
      ENNReal.ofReal (v ^ p) • (stableLevyMeasure p cpos cneg).comap JumpVector.val := by
    have h1 := smul_stableLevyMeasure hp cpos cneg (r := ⟨v ^ p, hpow.le⟩) hpow
    have e : (v ^ p) ^ p⁻¹ = v := Real.rpow_rpow_inv hv.le hp.ne'
    have hfun (x : ℝ) : (((⟨v ^ p, hpow.le⟩ : ℝ≥0) : ℝ) ^ p⁻¹) • x = v * x := by
      change (v ^ p) ^ p⁻¹ * x = v * x
      rw [e]
    ext s hs'
    have hms : MeasurableSet (JumpVector.val '' s) := measurableEmbedding_jumpVector_val.measurableSet_image.2 hs'
    rw [Measure.map_apply hs hs', Measure.smul_apply, measurableEmbedding_jumpVector_val.comap_apply,
      measurableEmbedding_jumpVector_val.comap_apply]
    have h2 := congrArg (fun μ : Measure ℝ ↦ μ (JumpVector.val '' s)) h1
    simp only [Measure.smul_apply] at h2
    rw [Measure.map_apply (by fun_prop) hms] at h2
    refine Eq.trans ?_ h2.symm
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨scaleMark v y, hy, (scaleMark_val hv.ne' y).trans (hfun y.val).symm⟩
    · rintro ⟨z, hz, hzx⟩
      have hzx' : z.val = v * x := hzx.trans (hfun x)
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact z.2 (show z.val = 0 by rw [hzx', mul_zero])
      refine ⟨markOf x hx0, ?_, rfl⟩
      have hsz : scaleMark v (markOf x hx0) = z := Subtype.ext ((scaleMark_val hv.ne' _).trans hzx'.symm)
      rw [Set.mem_preimage, hsz]
      exact hz
  rw [← lintegral_map hh hs, key, lintegral_smul_measure, smul_eq_mul]

/-- The intensity `λ ⊗ ν` of a stable process is not changed by the multiplication of the marks by
`v` and the change of time by the clock of the measure with density `v ^ p`. -/
private lemma changedMeasure_levyIntensity {p : ℝ} (hp : 0 < p) (cpos cneg : ℝ≥0) {v : ℝ≥0 → ℝ} (hv : Measurable v)
    (hv0 : ∀ s, 0 ≤ v s) {ρ : Measure ℝ≥0} (hρ : ρ = lebesgueNNReal.withDensity fun t ↦ ENNReal.ofReal (v t ^ p))
    (hfin : ρ.IsBoundedlyFinite) (hatom : ∀ s, ρ {s} = 0) (hinf : ρ Set.univ = ∞) :
    changedMeasure v (Measure.clock ρ) (levyIntensity (stableLevyMeasure p cpos cneg)) =
      levyIntensity (stableLevyMeasure p cpos cneg) := by
  have h0 := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have h1 := sigmaFinite_stableLevyMeasure p cpos cneg
  have h2 := sigmaFinite_comap_jumpVector_val (stableLevyMeasure p cpos cneg)
  have hd : Measurable fun t ↦ ENNReal.ofReal (v t ^ p) := (hv.pow_const p).ennreal_ofReal
  have ha := measurable_clock hfin
  have hD : MeasurableSet {q : ℝ≥0 × JumpVector ℝ | v q.1 ≠ 0} :=
    (hv.comp measurable_fst) (measurableSet_singleton 0).compl
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hg : Measurable fun u ↦ ∫⁻ x, f (u, x) ∂(stableLevyMeasure p cpos cneg).comap JumpVector.val := hf.lintegral_prod_right'
  have hF : Measurable fun q : ℝ≥0 × JumpVector ℝ ↦ f (Measure.clock ρ q.1, scaleMark (v q.1) q.2) :=
    hf.comp (measurable_change hv ha)
  rw [changedMeasure, lintegral_map hf (measurable_change hv ha), ← lintegral_indicator hD, levyIntensity,
    lintegral_prod _ (hF.indicator hD).aemeasurable, lintegral_prod _ hf.aemeasurable]
  have inner (s : ℝ≥0) : ∫⁻ x, {q : ℝ≥0 × JumpVector ℝ | v q.1 ≠ 0}.indicator
      (fun q ↦ f (Measure.clock ρ q.1, scaleMark (v q.1) q.2)) (s, x) ∂(stableLevyMeasure p cpos cneg).comap JumpVector.val =
      ENNReal.ofReal (v s ^ p) *
        ∫⁻ x, f (Measure.clock ρ s, x) ∂(stableLevyMeasure p cpos cneg).comap JumpVector.val := by
    by_cases hs : v s = 0
    · simp [hs, Real.zero_rpow hp.ne']
    · refine Eq.trans ?_ (lintegral_scaleMark hp cpos cneg (lt_of_le_of_ne (hv0 s) (Ne.symm hs))
        (h := fun x ↦ f (Measure.clock ρ s, x)) (hf.comp measurable_prodMk_left))
      refine lintegral_congr fun x ↦ ?_
      rw [Set.indicator_of_mem (show (s, x) ∈ {q : ℝ≥0 × JumpVector ℝ | v q.1 ≠ 0} from hs)]
  simp only [inner]
  have h3 := lintegral_withDensity_eq_lintegral_mul lebesgueNNReal hd (hg.comp ha)
  rw [← hρ] at h3
  refine Eq.trans h3.symm ?_
  rw [← map_clock_eq_lebesgue hfin hatom hinf, lintegral_map hg ha]
  rfl

private lemma isBoundedlyFinite_of_forall_Ioc {ρ : Measure ℝ≥0} (h0 : ρ {0} = 0) (h : ∀ t, ρ (Set.Ioc 0 t) < ∞) :
    ρ.IsBoundedlyFinite := by
  refine ⟨fun B hB ↦ ?_⟩
  obtain ⟨T, hT⟩ := hB.bddAbove
  refine (measure_mono fun x hx ↦ hT hx).trans_lt (b := ρ (Set.Iic T)) ?_
  rw [measure_Iic_eq_measure_Ioc h0]
  exact h T

/-! ### Predictability of the change of time and marks -/

section Predictable

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

private lemma measurable_predictable_clock_withDensity {f : ℝ≥0 → Ω → ℝ}
    (hf : Measurable[𝓕.predictable] fun q : ℝ≥0 × Ω ↦ f q.1 q.2) : Measurable[𝓕.predictable] fun q : ℝ≥0 × Ω ↦
      Measure.clock (lebesgueNNReal.withDensity fun s ↦ ENNReal.ofReal (f s q.2)) q.1 := by
  have hloc : LocalizedSpace Unit := Kallenberg.Internal.PointProcesses.localizedSpace_unit
  have hu : Measurable fun s : ℝ≥0 ↦ (s, ()) := measurable_id.prodMk measurable_const
  have h0 := Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton
  have hbf : (lebesgueNNReal.map fun s ↦ (s, ())).IsBoundedlyFinite := by
    refine ⟨fun B hB ↦ ?_⟩
    obtain ⟨T, hT⟩ := hB.image_fst.bddAbove
    refine (measure_mono (t := Set.Iic T ×ˢ Set.univ) fun q hq ↦ ⟨hT ⟨q, hq, rfl⟩, trivial⟩).trans_lt ?_
    rw [Measure.map_apply hu (measurableSet_Iic.prod .univ)]
    refine lt_of_eq_of_lt (b := lebesgueNNReal (Set.Iic T)) (by congr 1; ext s; simp) ?_
    rw [measure_Iic_eq_measure_Ioc (h0 0), Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hξ : IsMarkedRandomMeasure fun _ : Ω ↦ lebesgueNNReal.map fun s ↦ (s, ()) := by
    refine ⟨measurable_const, fun _ ↦ ?_, fun _ ↦ hbf⟩
    rw [Measure.map_apply hu ((measurableSet_singleton 0).prod .univ)]
    exact (by congr 1; ext s; simp : _ = lebesgueNNReal {0}).trans (h0 0)
  have h := Kallenberg.Internal.BrownianCalculus.measurable_predictable_setLIntegral_lt (𝓕 := 𝓕) hξ
    (fun B hB hb t ↦ measurable_const) (Kallenberg.Internal.BrownianCalculus.isPredictableOnMarks_of_measurable (K := Unit)
      (H := fun s ω ↦ ENNReal.ofReal (f s ω)) (ENNReal.measurable_ofReal.comp hf))
  refine (congrArg (@Measurable (ℝ≥0 × Ω) ℝ≥0 𝓕.predictable _) (funext fun q ↦ ?_)).mp (ENNReal.measurable_toNNReal.comp h)
  have hfs := (Kallenberg.Internal.Discounted.measurable_apply_of_measurable_predictable hf q.2).ennreal_ofReal
  have hS : MeasurableSet {r : ℝ≥0 × Unit | r.1 < q.1} := measurable_fst measurableSet_Iio
  rw [Function.comp_apply, Measure.clock, withDensity_apply _ measurableSet_Ioc,
    setLIntegral_map (f := fun r : ℝ≥0 × Unit ↦ ENNReal.ofReal (f r.1 q.2)) hS (hfs.comp measurable_fst) hu]
  congr 1
  refine setLIntegral_congr (ae_eq_set.2 ⟨?_, ?_⟩)
  · refine measure_mono_null (fun s hs ↦ ?_) (h0 0)
    by_contra hne
    exact hs.2 ⟨pos_iff_ne_zero.2 hne, le_of_lt hs.1⟩
  · refine measure_mono_null (fun s hs ↦ ?_) (h0 q.1)
    exact le_antisymm hs.1.2 (not_lt.1 hs.2)

private lemma isPredictableOnMarks_change {p : ℝ} {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyPredictable 𝓕 V) {A : Ω → Measure ℝ≥0}
    (hA : ∀ ω, A ω = lebesgueNNReal.withDensity fun t ↦ ENNReal.ofReal (V t ω ^ p)) :
    IsPredictableOnMarks 𝓕 fun t ω (x : JumpVector ℝ) ↦ (Measure.clock (A ω) t, scaleMark (V t ω) x) := by
  have hVm : Measurable[𝓕.predictable] fun q : ℝ≥0 × Ω ↦ V q.1 q.2 := hV.measurable
  have h1 : Measurable[𝓕.predictable] fun q : ℝ≥0 × Ω ↦ Measure.clock (A q.2) q.1 := by
    simp only [hA]
    exact measurable_predictable_clock_withDensity (f := fun t ω ↦ V t ω ^ p)
      ((measurable_id.pow_const p : Measurable fun x : ℝ ↦ x ^ p).comp hVm)
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  exact (h1.comp measurable_fst).prodMk (measurable_scaleMark.comp ((hVm.comp measurable_fst).prodMk measurable_snd))

private lemma measurableSet_ne_zero {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyPredictable 𝓕 V) :
    MeasurableSet[𝓕.predictable.prod inferInstance] {q : (ℝ≥0 × Ω) × JumpVector ℝ | V q.1.1 q.1.2 ≠ 0} := by
  have hVm : Measurable[𝓕.predictable] fun q : ℝ≥0 × Ω ↦ V q.1 q.2 := hV.measurable
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
  exact (hVm.comp measurable_fst) (measurableSet_singleton 0).compl

private lemma measurable_changedMeasure {η : Ω → Measure (ℝ≥0 × JumpVector ℝ)} (hη : IsMarkedRandomMeasure η) {p : ℝ}
    {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyPredictable 𝓕 V) {A : Ω → Measure ℝ≥0}
    (hA : ∀ ω, A ω = lebesgueNNReal.withDensity fun t ↦ ENNReal.ofReal (V t ω ^ p)) :
    Measurable fun ω ↦ changedMeasure (fun t ↦ V t ω) (Measure.clock (A ω)) (η ω) := by
  have hY := isPredictableOnMarks_change hV hA
  have hD := measurableSet_ne_zero hV
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have hW : IsPredictableOnMarks 𝓕 fun t ω (x : JumpVector ℝ) ↦
      {q : (ℝ≥0 × Ω) × JumpVector ℝ | V q.1.1 q.1.2 ≠ 0}.indicator
        (fun q ↦ B.indicator (1 : ℝ≥0 × JumpVector ℝ → ℝ≥0∞) (Measure.clock (A q.1.2) q.1.1, scaleMark (V q.1.1 q.1.2) q.2))
        ((t, ω), x) := Measurable.indicator ((measurable_one.indicator hB).comp hY) hD
  refine (congrArg Measurable (funext fun ω ↦ ?_)).mp (Kallenberg.Internal.Discounted.measurable_markedLIntegral hη hW)
  have hYω := Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hY ω
  have hVω : Measurable fun s ↦ V s ω := Kallenberg.Internal.Discounted.measurable_apply_of_measurable_predictable hV.measurable ω
  have hDω : MeasurableSet {q : ℝ≥0 × JumpVector ℝ | V q.1 ω ≠ 0} :=
    (hVω.comp measurable_fst) (measurableSet_singleton 0).compl
  rw [markedLIntegral, ← lintegral_indicator_one hB, changedMeasure, lintegral_map (measurable_one.indicator hB) hYω,
    ← lintegral_indicator hDω]
  rfl

end Predictable

/-! ### The Poisson process after the change of time and marks -/

section Reduction

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A point process whose compensator is a fixed measure without mass on the sets `{s} × K` is
quasi-left-continuous. -/
private lemma isQuasiLeftContinuousMeasure_fst {K : Type*} [MeasurableSpace K] [Bornology K] [LocalizedSpace K]
    {𝓖 : Filtration ℝ≥0 m} [𝓖.IsRightContinuous] (h𝓖 : 𝓖.IsCompleteFor P) {ξ : Ω → Measure (ℝ≥0 × K)} {μ : Measure (ℝ≥0 × K)}
    (hc : IsCompensatorMeasure 𝓖 P ξ fun _ ↦ μ) (hμ : ∀ s, μ ({s} ×ˢ Set.univ) = 0) :
    IsQuasiLeftContinuousMeasure 𝓖 P fun ω ↦ (ξ ω).fst := by
  have hfst {ζ : Ω → Measure (ℝ≥0 × K)} (n : ℕ) (ω : Ω) {B : Set ℝ≥0} (hB : MeasurableSet B) :
      ((ζ ω).restrict (Set.univ ×ˢ LocalizedSpace.seq K n)).fst B = ζ ω (B ×ˢ LocalizedSpace.seq K n) := by
    rw [Measure.fst_apply hB, Measure.restrict_apply (measurable_fst hB)]
    congr 1
    ext p
    simp
  have htime {ζ : Ω → Measure (ℝ≥0 × K)} (hζ : IsMarkedRandomMeasure ζ) (n : ℕ) :
      IsTimeRandomMeasure fun ω ↦ ((ζ ω).restrict (Set.univ ×ˢ LocalizedSpace.seq K n)).fst := by
    refine ⟨Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_, fun ω ↦ ?_, fun ω ↦ ?_⟩
    · simp only [hfst n _ hB]
      exact (Measure.measurable_coe (hB.prod (LocalizedSpace.measurableSet_seq n))).comp hζ.measurable
    · rw [hfst n _ (measurableSet_singleton 0)]
      exact measure_mono_null (Set.prod_mono subset_rfl (Set.subset_univ _)) (hζ.measure_zero ω)
    · rw [Measure.isBoundedlyFinite_iff_measurable]
      intro B hB hb
      rw [hfst n _ hB]
      exact (hζ.isBoundedlyFinite ω).measure_lt_top_of_isBounded (hb.prod (LocalizedSpace.isBounded_seq n))
  have hmass (ζ : Ω → Measure (ℝ≥0 × K)) (n : ℕ) :
      massProcess (fun ω ↦ ((ζ ω).restrict (Set.univ ×ˢ LocalizedSpace.seq K n)).fst) =
        markProcess ζ (LocalizedSpace.seq K n) := by
    funext t ω
    rw [massProcess, markProcess, hfst n ω measurableSet_Ioc]
  intro τ hτ
  have hn (n : ℕ) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, τ ω = t → ((ξ ω).restrict (Set.univ ×ˢ LocalizedSpace.seq K n)).fst {t} = 0 := by
    refine (Kallenberg.isCompensator_diffuse_part_and_iff h𝓖 (htime hc.source n) (by
      rw [hmass]
      exact Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hc _
        (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n)) (htime hc.isMarkedRandomMeasure n) (by
      rw [hmass, hmass]
      exact hc.isCompensator _ (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n))).2.2
      (.of_forall fun ω ↦ ?_) τ hτ
    refine NNReal.continuous_coe.comp (continuous_clock ((htime hc.isMarkedRandomMeasure n).isBoundedlyFinite ω) fun s ↦ ?_)
    rw [hfst (ζ := fun _ ↦ μ) n ω (measurableSet_singleton s)]
    exact measure_mono_null (Set.prod_mono subset_rfl (Set.subset_univ _)) (hμ s)
  filter_upwards [ae_all_iff.2 hn] with ω hω t ht
  have hU : (Prod.fst ⁻¹' {t} : Set (ℝ≥0 × K)) = ⋃ n, {t} ×ˢ LocalizedSpace.seq K n := by
    rw [← Set.prod_iUnion, LocalizedSpace.iUnion_seq]
    ext p
    simp
  rw [Measure.fst_apply (measurableSet_singleton t), hU]
  refine measure_iUnion_null fun n ↦ ?_
  rw [← hfst (ζ := ξ) n ω (measurableSet_singleton t)]
  exact hω n t ht

/-- The reduction to a Poisson process, for a filtration that is right-continuous and complete. -/
private lemma isPoissonProcess_changedMeasure_of_complete {𝓖 : Filtration ℝ≥0 m} [𝓖.IsRightContinuous]
    (h𝓖 : 𝓖.IsCompleteFor P) {η : Ω → Measure (ℝ≥0 × JumpVector ℝ)} (hη : IsMarkedPointProcess η P)
    (hηr : IsMarkedRandomMeasure η) (had : IsAdaptedMeasure 𝓖 η)
    (hind : ∀ t : ℝ≥0, Indep (MeasurableSpace.comap (fun ω ↦ (η ω).restrict (Set.Ioi t ×ˢ Set.univ)) inferInstance) (𝓖 t) P)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {cpos cneg : ℝ≥0} (hN : IsPoissonProcess η (levyIntensity (stableLevyMeasure p cpos cneg)) P)
    {V : ℝ≥0 → Ω → ℝ} (hV0 : ∀ t ω, 0 ≤ V t ω) (hV : IsStronglyPredictable 𝓖 V) {A : Ω → Measure ℝ≥0}
    (hA : ∀ ω, A ω = lebesgueNNReal.withDensity fun t ↦ ENNReal.ofReal (V t ω ^ p))
    (hAfin : ∀ᵐ ω ∂P, (A ω).IsBoundedlyFinite) (hAatom : ∀ ω s, A ω {s} = 0) (hunbdd : ∀ᵐ ω ∂P, A ω Set.univ = ∞) :
    IsPoissonProcess (fun ω ↦ changedMeasure (fun t ↦ V t ω) (Measure.clock (A ω)) (η ω))
      (levyIntensity (stableLevyMeasure p cpos cneg)) P := by
  have hsf := sigmaFinite_stableLevyMeasure p cpos cneg
  have hsf' := sigmaFinite_levyIntensity (stableLevyMeasure p cpos cneg)
  have hc := isCompensatorMeasure_const hηr had
    (isBoundedlyFinite_of_lintegral_min (lintegral_min_levyIntensity_Iic hp0 hp1 cpos cneg)) (levyIntensity_singleton_prod_of_sigmaFinite _ 0)
    (Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hN) hind
  refine isPoissonProcess_map_restrict_of_map_compensator_eq h𝓖 hη hc
    (isQuasiLeftContinuousMeasure_fst h𝓖 hc (levyIntensity_singleton_prod_of_sigmaFinite _)) (measurableSet_ne_zero hV)
    (isPredictableOnMarks_change hV hA) ?_
  filter_upwards [hAfin, hunbdd] with ω h1 h2
  exact changedMeasure_levyIntensity hp0 cpos cneg (Kallenberg.Internal.Discounted.measurable_apply_of_measurable_predictable hV.measurable ω) (fun s ↦ hV0 s ω) (hA ω) h1 (hAatom ω) h2

/-- A process with almost surely right-continuous paths whose future increments are independent of
the filtration `𝓕` has the same property for the usual augmentation of `𝓕`, on the completed space.
-/
private lemma hasIndepFutureIncrements_augmentation_of_isRightContinuous {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) (h : HasIndepFutureIncrements X 𝓕 P) :
    HasIndepFutureIncrements (Ω := NullMeasurableSpace Ω P) X (𝓕.augmentation P) P.completion := by
  have hP' : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  have hle := (augmentation_isLeast 𝓕 P).1.2.2
  obtain ⟨had, hinc⟩ := Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le.1 h
  have hm (t : ℝ≥0) : Measurable (X t) := (had t).mono (𝓕.le t) le_rfl
  refine (Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le (Ω := NullMeasurableSpace Ω P)
    (P := P.completion)).2 ⟨fun t C hC ↦ hle t _ (had t hC), fun s t hst ↦ ?_⟩
  refine (Indep_iff _ _ _).2 ?_
  rintro _ A ⟨C, hC, rfl⟩ hA
  obtain ⟨B, hB, hAB⟩ := ((augmentation_eq 𝓕 P s).1 A).1 hA
  change P ((fun ω ↦ X t ω - X s ω) ⁻¹' C ∩ A) = P ((fun ω ↦ X t ω - X s ω) ⁻¹' C) * P A
  have hAB' : ((fun ω ↦ X t ω - X s ω) ⁻¹' C ∩ A : Set Ω) =ᵐ[P] ((fun ω ↦ X t ω - X s ω) ⁻¹' C ∩ B : Set Ω) :=
    ae_eq_set_inter (ae_eq_refl _) hAB
  rw [measure_congr hAB, measure_congr hAB']
  obtain ⟨v, -, hv, hv0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  refine measure_inter_of_tendsto_ae (Y := fun n ω ↦ X (t + v n) ω - X (s + v n) ω)
    (fun n ↦ (hm _).sub (hm _)) ((hm t).sub (hm s)) ?_ (fun n D hD ↦ ?_) hC
  · filter_upwards [hc] with ω hω
    have h1 (r : ℝ≥0) : Tendsto (fun n ↦ X (r + v n) ω) atTop (𝓝 (X r ω)) := by
      refine (hω r).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · simpa using hv0.const_add r
      · exact Eventually.of_forall fun n ↦ lt_add_of_pos_right r (hv n)
    exact (h1 t).sub (h1 s)
  · exact (Indep_iff _ _ _).1 (hinc (s + v n) (t + v n) (by gcongr)) _ B ⟨D, hD, rfl⟩
      (hB _ (lt_add_of_pos_right s (hv n)))

private lemma measurable_augmentation_of_ae_eq {𝓕 : Filtration ℝ≥0 m} {t : ℝ≥0} {β : Type*} [MeasurableSpace β] {f g : Ω → β}
    (hg : Measurable[𝓕 t] g) (h : f =ᵐ[P] g) : Measurable[𝓕.augmentation P t] f := fun C hC ↦ by
  refine ((augmentation_eq 𝓕 P t).1 _).2 ⟨g ⁻¹' C, fun u hu ↦ 𝓕.mono (le_of_lt hu) _ (hg hC), ?_⟩
  filter_upwards [h] with ω hω
  change (f ω ∈ C) = (g ω ∈ C)
  rw [hω]

/-- The number of the jumps with marks in a set up to the time `t` is a function of the path up to
the time `t`. -/
private lemma measurable_clamp {Ω : Type*} {m' : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    {J : (ℝ≥0 → ℝ) → Measure (ℝ≥0 × JumpVector ℝ)} (hJm : Measurable J) {S : Set (ℝ≥0 × JumpVector ℝ)} (hS : MeasurableSet S)
    (h : ∀ s ≤ t, Measurable (X s)) : Measurable fun ω ↦ (J (fun u ↦ X (min (max u 0) t) ω - X 0 ω) S).toReal := by
  have h1 : Measurable fun ω (u : ℝ≥0) ↦ X (min (max u 0) t) ω - X 0 ω :=
    measurable_pi_iff.2 fun u ↦ (h _ (min_le_right _ _)).sub (h 0 zero_le)
  exact ((Measure.measurable_coe hS).comp (hJm.comp h1)).ennreal_toReal

/-- The reduction to a Poisson process, for the jumps of a process with independent future
increments. The filtration is replaced by its usual augmentation, on the completed space. -/
private lemma isPoissonProcess_changedMeasure {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hX𝓕 : HasIndepFutureIncrements X 𝓕 P)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) {J : (ℝ≥0 → ℝ) → Measure (ℝ≥0 × JumpVector ℝ)} (hJm : Measurable J)
    (hJc : ∀ x, IsCadlag x → J x = jumpPointMeasure x)
    (hJp : ∀ x, (J x).IsPointMeasure ∧ (J x).IsBoundedlyFinite ∧ J x ({0} ×ˢ Set.univ) = 0 ∧ ∀ s, J x ({s} ×ˢ Set.univ) ≤ 1)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {cpos cneg : ℝ≥0}
    (hN : IsPoissonProcess (fun ω ↦ J fun t ↦ X t ω) (levyIntensity (stableLevyMeasure p cpos cneg)) P)
    {V : ℝ≥0 → Ω → ℝ} (hV0 : ∀ t ω, 0 ≤ V t ω) (hV : IsStronglyPredictable 𝓕 V) {A : Ω → Measure ℝ≥0}
    (hA : ∀ ω, A ω = lebesgueNNReal.withDensity fun t ↦ ENNReal.ofReal (V t ω ^ p))
    (hAfin : ∀ᵐ ω ∂P, (A ω).IsBoundedlyFinite) (hAatom : ∀ ω s, A ω {s} = 0) (hunbdd : ∀ᵐ ω ∂P, A ω Set.univ = ∞) :
    IsPoissonProcess (fun ω ↦ changedMeasure (fun t ↦ V t ω) (Measure.clock (A ω)) (J fun t ↦ X t ω))
      (levyIntensity (stableLevyMeasure p cpos cneg)) P := by
  obtain ⟨hrc, hcomplete, hle⟩ := (augmentation_isLeast 𝓕 P).1
  have hP' : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  have hidm : @Measurable (NullMeasurableSpace Ω P) Ω _ m fun ω ↦ ω :=
    fun s hs ↦ MeasurableSet.nullMeasurableSet (μ := P) hs
  have hπ : @MeasurePreserving (NullMeasurableSpace Ω P) Ω _ m (fun ω ↦ ω) P.completion P :=
    ⟨hidm, @Measure.ext Ω m _ _ fun s hs ↦ Measure.map_apply hidm hs⟩
  have hηr : IsMarkedRandomMeasure fun ω ↦ J fun t ↦ X t ω :=
    ⟨hN.measurable, fun ω ↦ (hJp _).2.2.1, fun ω ↦ (hJp _).2.1⟩
  have hηr' : IsMarkedRandomMeasure (Ω := NullMeasurableSpace Ω P) fun ω ↦ J fun t ↦ X t ω :=
    ⟨hN.measurable.comp hidm, fun ω ↦ (hJp _).2.2.1, fun ω ↦ (hJp _).2.1⟩
  have hηp : IsMarkedPointProcess (Ω := NullMeasurableSpace Ω P) (fun ω ↦ J fun t ↦ X t ω) P.completion :=
    { measurable := hN.measurable.comp hidm
      ae_isBoundedlyFinite := .of_forall fun ω ↦ (hJp _).2.1
      ae_isPointMeasure := .of_forall fun ω ↦ (hJp _).1
      ae_le_one := .of_forall fun ω ↦ (hJp _).2.2.2 }
  have hinc := hasIndepFutureIncrements_augmentation_of_isRightContinuous (hcad.mono fun ω h ↦ h.isRightContinuous) hX𝓕
  have had : IsAdaptedMeasure (Ω := NullMeasurableSpace Ω P) (𝓕.augmentation P) fun ω ↦ J fun t ↦ X t ω := by
    intro B hB hb t
    have hS : MeasurableSet ((Set.univ : Set ℝ≥0) ×ˢ B) := MeasurableSet.univ.prod hB
    refine measurable_augmentation_of_ae_eq (𝓕 := 𝓕)
      (g := fun ω ↦ (J (fun u ↦ X (min (max u 0) t) ω - X 0 ω) (Set.univ ×ˢ B)).toReal)
      (measurable_clamp hJm hS fun s hs ↦ (hX𝓕.adapted s).mono (𝓕.mono hs) le_rfl) ?_
    filter_upwards [hcad] with ω hω
    change ((J fun t ↦ X t ω) (Set.Ioc 0 t ×ˢ B)).toReal =
      (J (fun u ↦ X (min (max u 0) t) ω - X 0 ω) (Set.univ ×ˢ B)).toReal
    rw [hJc _ (isCadlag_clamp_sub hω 0 t), ← jumpPointMeasure_restrict_Ioc hω, hJc _ hω, Measure.restrict_apply hS]
    congr 2
    ext q
    simp [and_comm]
  have hind (t : ℝ≥0) : Indep (MeasurableSpace.comap (fun ω : NullMeasurableSpace Ω P ↦
      (J fun t ↦ X t ω).restrict (Set.Ioi t ×ˢ Set.univ)) inferInstance) (𝓕.augmentation P t) P.completion := by
    have hq : Measurable fun q : ℝ≥0 × JumpVector ℝ ↦ (t + q.1, q.2) :=
      (measurable_const.add measurable_fst).prodMk measurable_snd
    have hG : Measurable fun y : ℝ≥0 → ℝ ↦ (J y).map fun q : ℝ≥0 × JumpVector ℝ ↦ (t + q.1, q.2) :=
      (Measure.measurable_map _ hq).comp hJm
    have hR : ∀ᵐ ω ∂P, (J fun t ↦ X t ω).restrict (Set.Ioi t ×ˢ Set.univ) =
        (J fun u ↦ X (t + u) ω - X t ω).map fun q : ℝ≥0 × JumpVector ℝ ↦ (t + q.1, q.2) := by
      filter_upwards [hcad] with ω hω
      rw [hJc _ hω, jumpPointMeasure_restrict_Ioi hω, hJc _ (isCadlag_shift_sub hω t)]
    refine (Indep_iff _ _ _).2 ?_
    rintro _ B ⟨C, hC, rfl⟩ hB
    have h1 := (Indep_iff _ _ _).1 (hinc.indep t) _ B ⟨_, hG hC, rfl⟩ hB
    have hae : ((fun ω ↦ (J fun t ↦ X t ω).restrict (Set.Ioi t ×ˢ Set.univ)) ⁻¹' C : Set Ω) =ᵐ[P]
        ((fun ω (u : ℝ≥0) ↦ X (t + u) ω - X t ω) ⁻¹'
          ((fun y : ℝ≥0 → ℝ ↦ (J y).map fun q : ℝ≥0 × JumpVector ℝ ↦ (t + q.1, q.2)) ⁻¹' C) : Set Ω) := by
      filter_upwards [hR] with ω hω
      exact congrArg (fun r ↦ r ∈ C) hω
    change P (((fun ω ↦ (J fun t ↦ X t ω).restrict (Set.Ioi t ×ˢ Set.univ)) ⁻¹' C : Set Ω) ∩ B) =
      P ((fun ω ↦ (J fun t ↦ X t ω).restrict (Set.Ioi t ×ˢ Set.univ)) ⁻¹' C) * P B
    rw [measure_congr hae, measure_congr (ae_eq_set_inter hae (ae_eq_refl B))]
    exact h1
  have hV' : IsStronglyPredictable (Ω := NullMeasurableSpace Ω P) (𝓕.augmentation P) V :=
    StronglyMeasurable.mono hV (predictable_mono_of_le fun t s hs ↦ hle t s hs)
  have hN'' := Kallenberg.Internal.InfinitelyDivisible.IsPoissonProcess.comp_measurePreserving hπ hN
  have hN' : IsPoissonProcess (Ω := NullMeasurableSpace Ω P) (fun ω ↦ J fun t ↦ X t ω)
      (levyIntensity (stableLevyMeasure p cpos cneg)) P.completion := hN''
  have hNc := isPoissonProcess_changedMeasure_of_complete (Ω := NullMeasurableSpace Ω P) (P := P.completion)
    (𝓖 := 𝓕.augmentation P) hcomplete hηp hηr' had hind hp0 hp1 hN' hV0 hV' hA (hπ.quasiMeasurePreserving.ae hAfin) hAatom
    (hπ.quasiMeasurePreserving.ae hunbdd)
  have hNm := measurable_changedMeasure hηr hV hA
  have hid := Kallenberg.Internal.PointProcesses.identDistrib_of_isPoissonProcess hNc hN'
  refine Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib hNm ⟨hNm.aemeasurable, hN.measurable.aemeasurable, ?_⟩ hN
  ext s hs
  have h := congrArg (fun μ : Measure (Measure (ℝ≥0 × JumpVector ℝ)) ↦ μ s) hid.map_eq
  rw [Measure.map_apply hNc.measurable hs, Measure.map_apply hN'.measurable hs] at h
  rw [Measure.map_apply hNm hs, Measure.map_apply hN.measurable hs]
  exact h

end Reduction

/-! ### The time change of the integrals -/

/-- [kallenberg2021], Proposition 16.19 (Rosiński, Woyczyński): let `X` be a strictly `p`-stable
Lévy process for the filtration `𝓕`, with `p ∈ (0, 1)`, almost surely right-continuous with left
limits, and let `V ≥ 0` be a predictable process such that the measure `V^p dλ` is almost surely
finite on every `(0, t]`, with infinite total mass. Then almost surely `X` has locally finite
variation and `V` is integrable on every `(0, t]` for `|dX|`. With `A_t = ∫_0^t V^p dλ` and
`τ_s = inf {t ; A_t > s}`, the process `(V · X)_{τ_s}` has the law of `X`. The filtration need not
be right-continuous or complete. -/
theorem identDistrib_finiteVariationIntegral_inverseClock {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hX : IsLevyProcess X P) (hX𝓕 : HasIndepFutureIncrements X 𝓕 P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hstable : IsStrictlyStable X p P) {V : ℝ≥0 → Ω → ℝ} (hV0 : ∀ t ω, 0 ≤ V t ω) (hV : IsStronglyPredictable 𝓕 V)
    {A : Ω → Measure ℝ≥0} (hA : ∀ ω, A ω = lebesgueNNReal.withDensity fun t ↦ ENNReal.ofReal (V t ω ^ p))
    (hfin : ∀ᵐ ω ∂P, ∀ t, A ω (Set.Ioc 0 t) < ∞) (hunbdd : ∀ᵐ ω ∂P, A ω Set.univ = ∞) :
    (∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ X t ω) Set.univ ∧
        ∀ t, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ X s ω)) ∧
      IdentDistrib (fun ω s ↦ finiteVariationIntegral V X (Measure.inverseClock (A ω) s) ω) (fun ω s ↦ X s ω) P P := by
  have hXm (t : ℝ≥0) : Measurable (X t) := (hX𝓕.adapted t).mono (𝓕.le t) le_rfl
  obtain ⟨J, hJm, -, hJc, hJp⟩ := exists_measurable_jumpFunctional ℝ
  obtain ⟨cpos, cneg, hN, hXJ⟩ := exists_jump_form hp0 hp1 hXm hX hcadlag hstable hJm hJc fun x ↦ (hJp x).2.2.1
  have hAatom (ω : Ω) (s : ℝ≥0) : A ω {s} = 0 := by
    rw [hA]
    exact withDensity_absolutelyContinuous _ _ (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton s)
  have hAfin : ∀ᵐ ω ∂P, (A ω).IsBoundedlyFinite :=
    hfin.mono fun ω h ↦ isBoundedlyFinite_of_forall_Ioc (hAatom ω 0) h
  have hNc := isPoissonProcess_changedMeasure hX𝓕 hcadlag hJm hJc hJp hp0 hp1 hN hV0 hV hA hAfin hAatom hunbdd
  have hIic := lintegral_min_levyIntensity_Iic hp0 hp1 cpos cneg
  have key : ∀ᵐ ω ∂P, (LocallyBoundedVariationOn (fun t ↦ X t ω) Set.univ ∧
      ∀ t, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ X s ω)) ∧
      ∀ s, pathIntegral (fun s ↦ V s ω) (fun s ↦ X s ω) (Measure.inverseClock (A ω) s) =
        markSum (changedMeasure (fun t ↦ V t ω) (Measure.clock (A ω)) (J fun t ↦ X t ω)) s := by
    filter_upwards [hXJ, ae_lintegral_enorm_ne_top hN hIic, ae_lintegral_enorm_ne_top hNc hIic, hAfin, hunbdd] with ω h1 h2 h3 h4 h5
    exact pathIntegral_inverseClock_eq_markSum (hJp _).2.2.1 (fun c t ↦ partSum_ne_top (h2 t) c) h1
      (Kallenberg.Internal.Discounted.measurable_apply_of_measurable_predictable hV.measurable ω) (fun s ↦ hV0 s ω) h4 (hAatom ω) h5 fun c s ↦ partSum_ne_top (h3 s) c
  refine ⟨key.mono fun ω h ↦ h.1, ?_⟩
  have hlaw : IdentDistrib (fun ω ↦ markSum (changedMeasure (fun t ↦ V t ω) (Measure.clock (A ω)) (J fun t ↦ X t ω)))
      (fun ω ↦ markSum (J fun t ↦ X t ω)) P P :=
    (Kallenberg.Internal.PointProcesses.identDistrib_of_isPoissonProcess hNc hN).comp measurable_markSum
  have hleft := IdentDistrib.of_ae_eq (μ := P) (measurable_markSum.comp hNc.measurable).aemeasurable
    (g := fun ω s ↦ finiteVariationIntegral V X (Measure.inverseClock (A ω) s) ω)
    (key.mono fun ω h ↦ funext fun s ↦ (h.2 s).symm)
  have hright := IdentDistrib.of_ae_eq (μ := P) (measurable_markSum.comp hN.measurable).aemeasurable
    (g := fun ω s ↦ X s ω) (hXJ.mono fun ω h ↦ funext fun s ↦ (h s).symm)
  exact (hleft.symm.trans hlaw).trans hright

end Kallenberg.Internal.LevyProcesses
