/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.InfinitelyDivisible.LevyKhinchin
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto
public import Kallenberg.PointProcesses.DefinitionChecks
public import Kallenberg.PointProcesses.LaplaceTransforms
public import Kallenberg.PointProcesses.MarkedPoisson
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.FibreBounds
public import Kallenberg.Internal.PointProcesses.PoissonIntegral
public import Kallenberg.Internal.PointProcesses.IndependentMarkedIncrements
public import Kallenberg.LimitTheorems.CharacteristicFunctions
public import Kallenberg.Internal.LevyProcesses.InfiniteDivisibility
public import Kallenberg.Internal.LevyProcesses.CadlagRegularization
public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.Internal.LevyProcesses.MonotoneJumpRepresentation
public import Kallenberg.Internal.LevyProcesses.PathProcessChecks
public import Kallenberg.Internal.LevyProcesses.JumpIntegrals
public import Kallenberg.Internal.LevyProcesses.JumpSets
public import Kallenberg.Internal.LevyProcesses.NonnegativeOrthant
public import Kallenberg.Internal.LevyProcesses.PoissonProcesses
public import Kallenberg.Internal.InfinitelyDivisible.Orthant
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.LevyProcesses.IndependentIncrements

/-! # The representation of Lévy processes in the orthant

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.LevyItoRepresentation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LevyProcesses

/-! ### Integrability of the Poisson integral over finite time intervals -/

/-- The intensity of an orthant pair integrates `min ‖x‖ 1` over bounded time intervals. -/
private lemma lintegral_min_levyIntensity_lt_top {d : ℕ} (T : OrthantPair d) (t : ℝ≥0) :
    ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min ‖p.2.val‖ₑ 1 ∂levyIntensity T.levy < ∞ := by
  have : SigmaFinite T.levy := Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_orthantPair T
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have : SFinite (T.levy.comap JumpVector.val) := sfinite_comap_jumpVector_val
  have hf : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ min ‖x‖ₑ 1 := continuous_enorm.measurable.min measurable_const
  have hg : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ min ‖p.2.val‖ₑ 1 :=
    hf.comp (JumpVector.measurable_val.comp measurable_snd)
  rw [levyIntensity, setLIntegral_prod _ hg.aemeasurable]
  simp only [Measure.restrict_univ]
  rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, lintegral_comap_jumpVector_val hf]
  exact ENNReal.mul_lt_top ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt T.lintegral_lt_top) (by simp)

/-- A Poisson process with the intensity of an orthant pair is an extended Poisson process. -/
private lemma isExtendedPoissonProcess_of_orthantPair {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : OrthantPair d}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η (levyIntensity T.levy) P) : IsExtendedPoissonProcess η P := by
  have hν := Kallenberg.Internal.InfinitelyDivisible.node_isLevyMeasure_levy_of_orthantPair T
  have hbind : P.bind η = levyIntensity T.levy := Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hη
  have : (levyIntensity T.levy).IsBoundedlyFinite := isBoundedlyFinite_levyIntensity hν
  exact (Kallenberg.isExtendedPoissonProcess_iff_isPoissonProcess
    (Kallenberg.isPointProcess_of_isPoissonProcess hη).toIsRandomMeasure
    fun s ↦ by rw [hbind, levyIntensity_singleton_prod hν]).2 (by rwa [hbind])

/-- A.e. the integral of the jump over `(0, t]` exists for every `t`. -/
lemma ae_integrableOn_Ioc {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {T : OrthantPair d}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsPoissonProcess η (levyIntensity T.levy) P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc 0 t ×ˢ Set.univ) (η ω) :=
  ae_forall_integrableOn_jumpIntegral (isExtendedPoissonProcess_of_orthantPair hη) fun t ↦ by
    rw [Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess hη]
    exact lintegral_min_levyIntensity_lt_top T t

/-! ### Existence of the representation and its characteristics -/

/-! ### Laplace functional of an orthant Poisson integral -/

/-- The truncated first moment of a nonnegative linear functional is finite for a characteristic
measure on the orthant. -/
private lemma lintegral_min_inner_comap_lt_top {d : ℕ} (T : OrthantPair d)
    {u : EuclideanSpace ℝ (Fin d)} :
    ∫⁻ x : JumpVector (EuclideanSpace ℝ (Fin d)),
      min (ENNReal.ofReal (inner ℝ u x.val)) 1 ∂(T.levy.comap JumpVector.val) < ∞ := by
  let E := EuclideanSpace ℝ (Fin d)
  have : SigmaFinite T.levy := Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_orthantPair T
  have : SFinite (T.levy.comap JumpVector.val) := sfinite_comap_jumpVector_val
  have hinner_meas : Measurable fun x : JumpVector E ↦ inner ℝ u x.val :=
    (innerSL ℝ u).measurable.comp JumpVector.measurable_val
  have hbound : ∀ x : JumpVector E,
      min (ENNReal.ofReal (inner ℝ u x.val)) 1 ≤
        ENNReal.ofReal (‖u‖ + 1) * min ‖x.val‖ₑ 1 := by
    intro x
    by_cases hin : 0 < inner ℝ u x.val
    · have ha_le : inner ℝ u x.val ≤ ‖u‖ * ‖x.val‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm u x.val)
      by_cases hx1 : ‖x.val‖ ≤ 1
      · have hx1e : ‖x.val‖ₑ ≤ 1 := by
          simpa [ENNReal.ofReal_one, ofReal_norm] using ENNReal.ofReal_le_ofReal hx1
        rw [min_eq_left hx1e]
        calc min (ENNReal.ofReal (inner ℝ u x.val)) 1
            ≤ ENNReal.ofReal (inner ℝ u x.val) := min_le_left _ _
          _ ≤ ENNReal.ofReal (‖u‖ * ‖x.val‖) := ENNReal.ofReal_le_ofReal ha_le
          _ = ENNReal.ofReal ‖u‖ * ENNReal.ofReal ‖x.val‖ :=
                ENNReal.ofReal_mul (norm_nonneg u)
          _ = ENNReal.ofReal ‖u‖ * ‖x.val‖ₑ := by rw [← ofReal_norm]
          _ ≤ ENNReal.ofReal (‖u‖ + 1) * ‖x.val‖ₑ := by
                exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg u])) zero_le
      · have hx1' : 1 < ‖x.val‖ := lt_of_not_ge hx1
        have hx1'e : (1 : ℝ≥0∞) ≤ ‖x.val‖ₑ := by
          simpa [ENNReal.ofReal_one, ofReal_norm] using ENNReal.ofReal_le_ofReal hx1'.le
        rw [min_eq_right hx1'e]
        calc min (ENNReal.ofReal (inner ℝ u x.val)) 1 ≤ 1 := min_le_right _ _
          _ ≤ ENNReal.ofReal (‖u‖ + 1) * 1 := by
                rw [mul_one, ← ENNReal.ofReal_one]
                exact ENNReal.ofReal_le_ofReal (by linarith [norm_nonneg u])
    · have hle0 : ENNReal.ofReal (inner ℝ u x.val) = 0 := by
        rw [ENNReal.ofReal_eq_zero]
        linarith
      rw [hle0]
      simp
  calc ∫⁻ x : JumpVector E, min (ENNReal.ofReal (inner ℝ u x.val)) 1 ∂(T.levy.comap JumpVector.val)
      ≤ ∫⁻ x : JumpVector E, ENNReal.ofReal (‖u‖ + 1) * min ‖x.val‖ₑ 1
          ∂(T.levy.comap JumpVector.val) := lintegral_mono hbound
    _ = ENNReal.ofReal (‖u‖ + 1) * ∫⁻ x : JumpVector E, min ‖x.val‖ₑ 1
          ∂(T.levy.comap JumpVector.val) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ∞ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
        have hcomp : ∫⁻ x : JumpVector E, min ‖x.val‖ₑ 1 ∂(T.levy.comap JumpVector.val) =
            ∫⁻ y in {y : EuclideanSpace ℝ (Fin d) | y ≠ 0}, min ‖y‖ₑ 1 ∂T.levy :=
          lintegral_comap_jumpVector_val (ν := T.levy)
            (f := fun y : EuclideanSpace ℝ (Fin d) ↦ min ‖y‖ₑ 1)
            (continuous_enorm.measurable.min measurable_const)
        rw [hcomp]
        exact lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) T.lintegral_lt_top

/-- The Poisson integral of the jumps in the orthant stays in the orthant almost surely. -/
lemma ae_integral_mem_nonnegOrthant_of_isPoissonProcess_jumpVector {d : ℕ} {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω}
    {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {ξ : Ω → Measure (JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hξ : IsPoissonProcess ξ (ν.comap JumpVector.val) P)
    (hνsupp : ν (nonnegOrthant d)ᶜ = 0) (hνint : ∫⁻ x, min ‖x‖ₑ 1 ∂ν < ∞) :
    ∀ᵐ ω ∂P, (∫ x : JumpVector (EuclideanSpace ℝ (Fin d)), x.val ∂ξ ω) ∈ nonnegOrthant d := by
  let E := EuclideanSpace ℝ (Fin d)
  let ν' : Measure (JumpVector E) := ν.comap JumpVector.val
  have hOrthMeas : MeasurableSet {x : E | x ∉ nonnegOrthant d} :=
    (Kallenberg.Internal.InfinitelyDivisible.isClosed_nonnegOrthant (d := d)).measurableSet.compl
  have hν'_supp : ν' {x : JumpVector E | x.val ∉ nonnegOrthant d} = 0 := by
    have hs : MeasurableSet {x : JumpVector E | x.val ∉ nonnegOrthant d} := hOrthMeas.preimage JumpVector.measurable_val
    have himg : JumpVector.val '' {x : JumpVector E | x.val ∉ nonnegOrthant d} ⊆ {x : E | x ∉ nonnegOrthant d} := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    have hcomap : ν' {x : JumpVector E | x.val ∉ nonnegOrthant d} =
        ν (JumpVector.val '' {x : JumpVector E | x.val ∉ nonnegOrthant d}) :=
      Measure.comap_apply _ jumpVector_val_injective
        (fun _ hs => measurableSet_image_jumpVector_val hs) _ hs
    rw [hcomap]
    exact measure_mono_null himg hνsupp
  have hξ_supp_ae : ∀ᵐ ω ∂P, ξ ω {x : JumpVector E | x.val ∉ nonnegOrthant d} = 0 :=
    Kallenberg.Internal.JumpProcess.ae_apply_eq_zero_of_isPoissonProcess hξ (hOrthMeas.preimage JumpVector.measurable_val) hν'_supp
  have hnorm_lin : ∫⁻ x : JumpVector E, min ‖x.val‖ₑ 1 ∂ν' < ∞ := by
    have hcomp : ∫⁻ x : JumpVector E, min ‖x.val‖ₑ 1 ∂ν' =
        ∫⁻ y in {y : E | y ≠ 0}, min ‖y‖ₑ 1 ∂ν :=
      lintegral_comap_jumpVector_val (ν := ν)
        (f := fun y : E ↦ min ‖y‖ₑ 1) (continuous_enorm.measurable.min measurable_const)
    rw [hcomp]
    exact lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) hνint
  have hae_norm : ∀ᵐ ω ∂P, ∫⁻ x : JumpVector E, ‖x.val‖ₑ ∂ξ ω < ∞ :=
    (Kallenberg.Internal.PointProcesses.ae_lintegral_lt_top_iff_of_isPoissonProcess hξ
      (continuous_enorm.measurable.comp JumpVector.measurable_val)
      (fun x => enorm_ne_top)).2 hnorm_lin
  filter_upwards [hξ_supp_ae, hae_norm] with ω hsupp hnorm
  have hωae : ∀ᵐ x ∂ξ ω, x.val ∈ nonnegOrthant d := by
    rw [ae_iff]
    convert hsupp using 2
  have hint : Integrable (fun x : JumpVector E ↦ x.val) (ξ ω) :=
    ⟨JumpVector.measurable_val.aestronglyMeasurable, (hasFiniteIntegral_iff_enorm).2 hnorm⟩
  intro i
  have hcoord : (∫ x : JumpVector E, x.val ∂ξ ω) i = ∫ x : JumpVector E, (x.val) i ∂ξ ω := by
    have h := ContinuousLinearMap.integral_comp_comm (L := EuclideanSpace.proj (𝕜 := ℝ) i) hint
    simpa [EuclideanSpace.coe_proj] using h.symm
  rw [hcoord]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hωae] with x hx
  exact hx i

/-- The Laplace functional of an orthant Poisson process on jump vectors. -/
lemma integral_exp_neg_poissonIntegral_jumpVector_orthant {d : ℕ} {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {T : OrthantPair d}
    {ξ : Ω → Measure (JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hξ : IsPoissonProcess ξ (T.levy.comap JumpVector.val) P)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d) :
    ∫ ω, Real.exp (-inner ℝ u (∫ x : JumpVector (EuclideanSpace ℝ (Fin d)), x.val ∂ξ ω)) ∂P =
      Real.exp (-(∫ y : EuclideanSpace ℝ (Fin d), (1 - Real.exp (-inner ℝ u y)) ∂T.levy)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ν' : Measure (JumpVector E) := T.levy.comap JumpVector.val
  let f : JumpVector E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (inner ℝ u x.val)
  have hinner_meas : Measurable fun x : JumpVector E ↦ inner ℝ u x.val :=
    (innerSL ℝ u).measurable.comp JumpVector.measurable_val
  have hf_meas : Measurable f := ENNReal.continuous_ofReal.measurable.comp hinner_meas
  have hf_ne_top : ∀ x, f x ≠ ∞ := fun x => ENNReal.ofReal_ne_top
  have hlin_fin : ∫⁻ x : JumpVector E, min (f x) 1 ∂ν' < ∞ := lintegral_min_inner_comap_lt_top T
  have hae_lin : ∀ᵐ ω ∂P, ∫⁻ x : JumpVector E, f x ∂ξ ω < ∞ :=
    (Kallenberg.Internal.PointProcesses.ae_lintegral_lt_top_iff_of_isPoissonProcess hξ hf_meas hf_ne_top).2 hlin_fin
  have hOrthMeas : MeasurableSet {x : E | x ∉ nonnegOrthant d} :=
    (Kallenberg.Internal.InfinitelyDivisible.isClosed_nonnegOrthant (d := d)).measurableSet.compl
  have hν'_supp : ν' {x : JumpVector E | x.val ∉ nonnegOrthant d} = 0 := by
    have hs : MeasurableSet {x : JumpVector E | x.val ∉ nonnegOrthant d} := hOrthMeas.preimage JumpVector.measurable_val
    have himg : JumpVector.val '' {x : JumpVector E | x.val ∉ nonnegOrthant d} ⊆ {x : E | x ∉ nonnegOrthant d} := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    have hcomap : ν' {x : JumpVector E | x.val ∉ nonnegOrthant d} =
        T.levy (JumpVector.val '' {x : JumpVector E | x.val ∉ nonnegOrthant d}) :=
      Measure.comap_apply _ jumpVector_val_injective
        (fun _ hs => measurableSet_image_jumpVector_val hs) _ hs
    rw [hcomap]
    exact measure_mono_null himg T.levy_compl
  have hξ_supp_ae : ∀ᵐ ω ∂P, ξ ω {x : JumpVector E | x.val ∉ nonnegOrthant d} = 0 :=
    Kallenberg.Internal.JumpProcess.ae_apply_eq_zero_of_isPoissonProcess hξ (hOrthMeas.preimage JumpVector.measurable_val) hν'_supp
  have hnorm_lin : ∫⁻ x : JumpVector E, min ‖x.val‖ₑ 1 ∂ν' < ∞ := by
    have hcomp : ∫⁻ x : JumpVector E, min ‖x.val‖ₑ 1 ∂ν' =
        ∫⁻ y in {y : E | y ≠ 0}, min ‖y‖ₑ 1 ∂T.levy :=
      lintegral_comap_jumpVector_val (ν := T.levy)
        (f := fun y : E ↦ min ‖y‖ₑ 1) (continuous_enorm.measurable.min measurable_const)
    rw [hcomp]
    exact lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) T.lintegral_lt_top
  have hae_norm : ∀ᵐ ω ∂P, ∫⁻ x : JumpVector E, ‖x.val‖ₑ ∂ξ ω < ∞ :=
    (Kallenberg.Internal.PointProcesses.ae_lintegral_lt_top_iff_of_isPoissonProcess hξ
      (continuous_enorm.measurable.comp JumpVector.measurable_val)
      (fun x => enorm_ne_top)).2 hnorm_lin
  have hae_int : ∀ᵐ ω ∂P, Integrable (fun x : JumpVector E ↦ x.val) (ξ ω) := by
    filter_upwards [hae_norm] with ω hω
    exact ⟨JumpVector.measurable_val.aestronglyMeasurable, (hasFiniteIntegral_iff_enorm).2 hω⟩
  have hcox : IsCoxProcess ξ (fun _ : Ω ↦ ν') P := by
    have : ν'.IsBoundedlyFinite :=
      isBoundedlyFinite_comap_jumpVector_val (Kallenberg.Internal.InfinitelyDivisible.node_isLevyMeasure_levy_of_orthantPair T)
    exact (Kallenberg.isCoxProcess_const_iff (ξ := ξ) (μ := ν')).2 hξ
  have hcond := Kallenberg.condExp_expNeg_of_isCoxProcess hcox (f := f) hf_meas
  have hbot : MeasurableSpace.comap (fun _ : Ω ↦ ν') inferInstance = ⊥ := MeasurableSpace.comap_const ν'
  have hcond' : (fun _ : Ω ↦ ∫ ω, ENNReal.expNeg (∫⁻ x : JumpVector E, f x ∂ξ ω) ∂P) =ᵐ[P]
      fun ω ↦ ENNReal.expNeg (∫⁻ x : JumpVector E, ENNReal.ofReal (1 - ENNReal.expNeg (f x)) ∂ν') := by
    have h1 : P[fun ω ↦ ENNReal.expNeg (∫⁻ x : JumpVector E, f x ∂ξ ω) | ⊥] =ᵐ[P]
        fun ω ↦ ENNReal.expNeg (∫⁻ x : JumpVector E, ENNReal.ofReal (1 - ENNReal.expNeg (f x)) ∂ν') := by
      simpa only [hbot] using hcond
    have h2 : P[fun ω ↦ ENNReal.expNeg (∫⁻ x : JumpVector E, f x ∂ξ ω) | ⊥] =
        fun _ ↦ ∫ ω, ENNReal.expNeg (∫⁻ x : JumpVector E, f x ∂ξ ω) ∂P := condExp_bot _
    rw [h2] at h1
    exact h1
  have hconst : ∫ ω, ENNReal.expNeg (∫⁻ x : JumpVector E, f x ∂ξ ω) ∂P =
      ENNReal.expNeg (∫⁻ x : JumpVector E, ENNReal.ofReal (1 - ENNReal.expNeg (f x)) ∂ν') := by
    by_cases h : (∫ ω, ENNReal.expNeg (∫⁻ x : JumpVector E, f x ∂ξ ω) ∂P) =
        ENNReal.expNeg (∫⁻ x : JumpVector E, ENNReal.ofReal (1 - ENNReal.expNeg (f x)) ∂ν')
    · exact h
    · exfalso
      have hzero : P {ω : Ω | (∫ ω, ENNReal.expNeg (∫⁻ x : JumpVector E, f x ∂ξ ω) ∂P) ≠
          ENNReal.expNeg (∫⁻ x : JumpVector E, ENNReal.ofReal (1 - ENNReal.expNeg (f x)) ∂ν')} = 0 :=
        (ae_iff).1 hcond'
      have huniv : {ω : Ω | (∫ ω, ENNReal.expNeg (∫⁻ x : JumpVector E, f x ∂ξ ω) ∂P) ≠
          ENNReal.expNeg (∫⁻ x : JumpVector E, ENNReal.ofReal (1 - ENNReal.expNeg (f x)) ∂ν')} = Set.univ := by
        ext ω
        simp [h]
      rw [huniv, measure_univ] at hzero
      exact one_ne_zero hzero
  have h_ae_exp : ∀ᵐ ω ∂P,
      Real.exp (-inner ℝ u (∫ x : JumpVector E, x.val ∂ξ ω)) =
        ENNReal.expNeg (∫⁻ x : JumpVector E, f x ∂ξ ω) := by
    filter_upwards [hae_lin, hξ_supp_ae, hae_int] with ω hlin hsupp hint
    have hωae : ∀ᵐ x ∂ξ ω, x.val ∈ nonnegOrthant d := by
      rw [ae_iff]
      convert hsupp using 2
    have hinner_int : Integrable (fun x : JumpVector E ↦ inner ℝ u x.val) (ξ ω) :=
      (innerSL ℝ u).integrable_comp hint
    have hinner_eq : inner ℝ u (∫ x : JumpVector E, x.val ∂ξ ω) =
        ∫ x : JumpVector E, inner ℝ u x.val ∂ξ ω :=
      (ContinuousLinearMap.integral_comp_comm (L := innerSL ℝ u) hint).symm
    have hnonneg_inner : ∀ᵐ x ∂ξ ω, 0 ≤ inner ℝ u x.val := by
      filter_upwards [hωae] with x hx
      exact Kallenberg.Internal.InfinitelyDivisible.inner_nonneg_of_mem_nonnegOrthant hu hx
    have hofReal : ENNReal.ofReal (inner ℝ u (∫ x : JumpVector E, x.val ∂ξ ω)) =
        ∫⁻ x : JumpVector E, f x ∂ξ ω := by
      rw [hinner_eq]
      simpa [f] using ofReal_integral_eq_lintegral_ofReal hinner_int hnonneg_inner
    have hnonneg : 0 ≤ inner ℝ u (∫ x : JumpVector E, x.val ∂ξ ω) := by
      rw [hinner_eq]
      exact integral_nonneg_of_ae hnonneg_inner
    rw [← hofReal, ENNReal.expNeg_ofReal hnonneg]
  have hLHS : ∫ ω, Real.exp (-inner ℝ u (∫ x : JumpVector E, x.val ∂ξ ω)) ∂P =
      ∫ ω, ENNReal.expNeg (∫⁻ x : JumpVector E, f x ∂ξ ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [h_ae_exp] with ω hω
    exact hω
  rw [hLHS, hconst]
  have hν'_supp_ae : ∀ᵐ x ∂ν', x.val ∈ nonnegOrthant d := by
    rw [ae_iff]
    convert hν'_supp using 2
  have h1 : ∫⁻ x : JumpVector E, ENNReal.ofReal (1 - ENNReal.expNeg (f x)) ∂ν' =
      ∫⁻ x : JumpVector E, ENNReal.ofReal (1 - Real.exp (-inner ℝ u x.val)) ∂ν' := by
    refine lintegral_congr_ae ?_
    filter_upwards [hν'_supp_ae] with x hx
    have hin : 0 ≤ inner ℝ u x.val := Kallenberg.Internal.InfinitelyDivisible.inner_nonneg_of_mem_nonnegOrthant hu hx
    change ENNReal.ofReal (1 - ENNReal.expNeg (ENNReal.ofReal (inner ℝ u x.val))) =
      ENNReal.ofReal (1 - Real.exp (-inner ℝ u x.val))
    rw [ENNReal.expNeg_ofReal hin]
  have h2 : ∫⁻ x : JumpVector E, ENNReal.ofReal (1 - Real.exp (-inner ℝ u x.val)) ∂ν' =
      ∫⁻ y in {y : E | y ≠ 0}, ENNReal.ofReal (1 - Real.exp (-inner ℝ u y)) ∂T.levy :=
    lintegral_comap_jumpVector_val (ν := T.levy)
      (f := fun y : E ↦ ENNReal.ofReal (1 - Real.exp (-inner ℝ u y)))
      (ENNReal.continuous_ofReal.measurable.comp
        (measurable_const.sub (Real.continuous_exp.measurable.comp
          (continuous_neg.comp (innerSL ℝ u).continuous).measurable)))
  have h3 : ∫⁻ y in {y : E | y ≠ 0}, ENNReal.ofReal (1 - Real.exp (-inner ℝ u y)) ∂T.levy =
      ∫⁻ y : E, ENNReal.ofReal (1 - Real.exp (-inner ℝ u y)) ∂T.levy := by
    have hs : MeasurableSet {y : E | y ≠ 0} := (measurableSet_singleton (0 : E)).compl
    have hzero : ∫⁻ y in {y : E | y ≠ 0}ᶜ, ENNReal.ofReal (1 - Real.exp (-inner ℝ u y)) ∂T.levy = 0 := by
      have hcomp : {y : E | y ≠ 0}ᶜ = {0} := by ext y; simp
      rw [hcomp, lintegral_singleton]
      simp
    have hsum := lintegral_add_compl (μ := T.levy)
      (f := fun y : E ↦ ENNReal.ofReal (1 - Real.exp (-inner ℝ u y))) hs
    rw [hzero, add_zero] at hsum
    exact hsum
  have h4 : ∫⁻ y : E, ENNReal.ofReal (1 - Real.exp (-inner ℝ u y)) ∂T.levy =
      ENNReal.ofReal (∫ y : E, (1 - Real.exp (-inner ℝ u y)) ∂T.levy) := by
    have hint_neg := integrable_exp_neg_sub_one_orthant T.levy_compl T.lintegral_lt_top hu
    have hint : Integrable (fun y : E ↦ 1 - Real.exp (-inner ℝ u y)) T.levy := by
      have hfun : (fun y : E ↦ 1 - Real.exp (-inner ℝ u y)) =
          fun y => -(Real.exp (-inner ℝ u y) - 1) := by funext y; ring
      rw [hfun]
      exact hint_neg.neg
    have hnonneg : ∀ᵐ y ∂T.levy, 0 ≤ 1 - Real.exp (-inner ℝ u y) := by
      have hsupp : ∀ᵐ y ∂T.levy, y ∈ nonnegOrthant d := by
        rw [ae_iff]; convert T.levy_compl using 2
      filter_upwards [hsupp] with y hy
      have hin : 0 ≤ inner ℝ u y := Kallenberg.Internal.InfinitelyDivisible.inner_nonneg_of_mem_nonnegOrthant hu hy
      exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hin))
    exact (ofReal_integral_eq_lintegral_ofReal hint hnonneg).symm
  have hnonneg_int : 0 ≤ ∫ y : E, (1 - Real.exp (-inner ℝ u y)) ∂T.levy := by
    have hint_neg := integrable_exp_neg_sub_one_orthant T.levy_compl T.lintegral_lt_top hu
    have hint : Integrable (fun y : E ↦ 1 - Real.exp (-inner ℝ u y)) T.levy := by
      have hfun : (fun y : E ↦ 1 - Real.exp (-inner ℝ u y)) =
          fun y => -(Real.exp (-inner ℝ u y) - 1) := by funext y; ring
      rw [hfun]
      exact hint_neg.neg
    have hsupp : ∀ᵐ y ∂T.levy, y ∈ nonnegOrthant d := by
      rw [ae_iff]; convert T.levy_compl using 2
    refine integral_nonneg_of_ae ?_
    filter_upwards [hsupp] with y hy
    have hin : 0 ≤ inner ℝ u y := Kallenberg.Internal.InfinitelyDivisible.inner_nonneg_of_mem_nonnegOrthant hu hy
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hin))
  rw [h1, h2, h3, h4, ENNReal.expNeg_ofReal hnonneg_int]

/-- The Laplace transform of the law at time `1` of a process with an orthant Lévy representation.
-/
lemma laplaceTransform_eq_of_isOrthantLevyRepresentation {d : ℕ} {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : OrthantPair d}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (h : IsOrthantLevyRepresentation X T η P) {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ nonnegOrthant d) :
    laplaceTransform (P.map (X 1)) u = Real.exp (-Kallenberg.Internal.InfinitelyDivisible.orthantExponent T u) := by
  let E := EuclideanSpace ℝ (Fin d)
  let A : Set (ℝ≥0 × JumpVector E) := Set.Ioc 0 (1 : ℝ≥0) ×ˢ Set.univ
  let ν' : Measure (JumpVector E) := T.levy.comap JumpVector.val
  let ξ : Ω → Measure (JumpVector E) := fun ω ↦ ((η ω).restrict A).map Prod.snd
  have hAmeas : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have : SigmaFinite T.levy := Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_orthantPair T
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have : SFinite (T.levy.comap JumpVector.val) := sfinite_comap_jumpVector_val
  have hμξ : ((levyIntensity T.levy).restrict A).map Prod.snd = ν' := by
    have h1 : (levyIntensity T.levy).restrict A =
        (lebesgueNNReal.restrict (Set.Ioc 0 (1 : ℝ≥0))).prod ν' := by
      rw [levyIntensity]
      have hprod := Measure.prod_restrict (μ := lebesgueNNReal) (ν := ν')
        (s := Set.Ioc 0 (1 : ℝ≥0)) (t := Set.univ)
      rw [Measure.restrict_univ] at hprod
      simpa [A] using hprod.symm
    rw [h1, Measure.map_snd_prod, Measure.restrict_apply_univ, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hν'sig : SigmaFinite ν' := by
    have : ν'.IsBoundedlyFinite :=
      isBoundedlyFinite_comap_jumpVector_val (Kallenberg.Internal.InfinitelyDivisible.node_isLevyMeasure_levy_of_orthantPair T)
    exact Measure.sigmaFinite_of_isBoundedlyFinite ν'
  have : SigmaFinite (((levyIntensity T.levy).restrict A).map Prod.snd) := by
    rw [hμξ]
    exact hν'sig
  have hξ_rest := Kallenberg.Internal.PointProcesses.isPoissonProcess_restrict h.isPoissonProcess hAmeas
  have hξ : IsPoissonProcess ξ ν' P := by
    have hmap := Kallenberg.Internal.PointProcesses.isPoissonProcess_map_of_measurable
      (g := Prod.snd) measurable_snd hξ_rest
    rw [hμξ] at hmap
    exact hmap
  have hξ_int : ∀ ω, (∫ x : JumpVector E, x.val ∂ξ ω) = ∫ p in A, p.2.val ∂η ω := by
    intro ω
    calc ∫ x : JumpVector E, x.val ∂ξ ω
        = ∫ p : ℝ≥0 × JumpVector E, (fun x : JumpVector E ↦ x.val) (Prod.snd p) ∂((η ω).restrict A) :=
          integral_map measurable_snd.aemeasurable JumpVector.measurable_val.aestronglyMeasurable
      _ = ∫ p in A, p.2.val ∂η ω := rfl
  have hae_X1 : ∀ᵐ ω ∂P, X 1 ω = T.drift + ∫ x : JumpVector E, x.val ∂ξ ω := by
    filter_upwards [h.ae_eq] with ω hω
    rw [show X 1 ω = (1 : ℝ) • T.drift + ∫ p in A, p.2.val ∂η ω from hω 1, one_smul, ← hξ_int ω]
  have hX1_aem : AEMeasurable (X 1) P := by
    have hmeas_int : Measurable fun ω : Ω ↦ ∫ x : JumpVector E, x.val ∂ξ ω :=
      (Kallenberg.Internal.InfinitelyDivisible.measurable_integral_measure JumpVector.measurable_val).comp hξ.measurable
    have hmeas : Measurable fun ω : Ω ↦ T.drift + ∫ x : JumpVector E, x.val ∂ξ ω :=
      measurable_const.add hmeas_int
    exact hmeas.aemeasurable.congr (hae_X1.mono fun ω hω => hω.symm)
  have hξ_orth : ∀ᵐ ω ∂P, (∫ x : JumpVector E, x.val ∂ξ ω) ∈ nonnegOrthant d :=
    ae_integral_mem_nonnegOrthant_of_isPoissonProcess_jumpVector hξ T.levy_compl T.lintegral_lt_top
  have hsupp_X1 : (P.map (X 1)) (nonnegOrthant d)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hX1_aem
      (Kallenberg.Internal.InfinitelyDivisible.isClosed_nonnegOrthant (d := d)).measurableSet.compl]
    have hae : ∀ᵐ ω ∂P, X 1 ω ∈ nonnegOrthant d := by
      filter_upwards [hae_X1, hξ_orth] with ω hω hξω i
      rw [hω]
      exact add_nonneg (T.drift_mem i) (hξω i)
    exact (ae_iff).1 hae
  have hlap : laplaceTransform (P.map (X 1)) u = ∫ ω, Real.exp (-inner ℝ u (X 1 ω)) ∂P := by
    unfold laplaceTransform
    rw [integral_map hX1_aem (by fun_prop : AEStronglyMeasurable
      (fun x : E ↦ Real.exp (-inner ℝ u x)) (P.map (X 1)))]
  have h1 : ∫ ω, Real.exp (-inner ℝ u (X 1 ω)) ∂P =
      ∫ ω, Real.exp (-inner ℝ u (T.drift + ∫ x : JumpVector E, x.val ∂ξ ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hae_X1] with ω hω
    rw [hω]
  have h2 : ∫ ω, Real.exp (-inner ℝ u (T.drift + ∫ x : JumpVector E, x.val ∂ξ ω)) ∂P =
      Real.exp (-inner ℝ u T.drift) * ∫ ω, Real.exp (-inner ℝ u (∫ x : JumpVector E, x.val ∂ξ ω)) ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards with ω
    rw [inner_add_right, neg_add, Real.exp_add]
  have h3 := integral_exp_neg_poissonIntegral_jumpVector_orthant hξ hu
  calc laplaceTransform (P.map (X 1)) u
      = ∫ ω, Real.exp (-inner ℝ u (X 1 ω)) ∂P := hlap
    _ = ∫ ω, Real.exp (-inner ℝ u (T.drift + ∫ x : JumpVector E, x.val ∂ξ ω)) ∂P := h1
    _ = Real.exp (-inner ℝ u T.drift) *
          ∫ ω, Real.exp (-inner ℝ u (∫ x : JumpVector E, x.val ∂ξ ω)) ∂P := h2
    _ = Real.exp (-inner ℝ u T.drift) *
          Real.exp (-(∫ y : E, (1 - Real.exp (-inner ℝ u y)) ∂T.levy)) := by rw [h3]
    _ = Real.exp (-Kallenberg.Internal.InfinitelyDivisible.orthantExponent T u) := by
        rw [← Real.exp_add]
        congr 1
        rw [Kallenberg.Internal.InfinitelyDivisible.orthantExponent]
        ring

/-- A process with an orthant Lévy representation has the corresponding orthant characteristics at
time `1`. -/
lemma hasOrthantCharacteristics_of_isOrthantLevyRepresentation {d : ℕ} {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : OrthantPair d}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (h : IsOrthantLevyRepresentation X T η P) :
    HasOrthantCharacteristics (P.map (X 1)) T := by
  obtain ⟨μ, hμprob, hμsupp, hμchar⟩ := T.exists_hasOrthantCharacteristics
  have hX1_aem : AEMeasurable (X 1) P := by
    let A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
      Set.Ioc 0 (1 : ℝ≥0) ×ˢ Set.univ
    have hmeas : Measurable fun ω : Ω ↦ T.drift + ∫ p in A, p.2.val ∂η ω :=
      measurable_const.add
        ((Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure
          (JumpVector.measurable_val.comp measurable_snd)
          (measurableSet_Ioc.prod MeasurableSet.univ)).comp h.isPoissonProcess.measurable)
    refine hmeas.aemeasurable.congr ?_
    filter_upwards [h.ae_eq] with ω hω
    rw [show X 1 ω = (1 : ℝ) • T.drift + ∫ p in A, p.2.val ∂η ω from hω 1, one_smul]
  have hsupp_X1 : (P.map (X 1)) (nonnegOrthant d)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hX1_aem
      (Kallenberg.Internal.InfinitelyDivisible.isClosed_nonnegOrthant (d := d)).measurableSet.compl]
    let E := EuclideanSpace ℝ (Fin d)
    let A : Set (ℝ≥0 × JumpVector E) := Set.Ioc 0 (1 : ℝ≥0) ×ˢ Set.univ
    let ξ : Ω → Measure (JumpVector E) := fun ω ↦ ((η ω).restrict A).map Prod.snd
    have hAmeas : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
    have : SigmaFinite T.levy := Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_orthantPair T
    have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
    have : SFinite (T.levy.comap JumpVector.val) := sfinite_comap_jumpVector_val
    have hμξ : ((levyIntensity T.levy).restrict A).map Prod.snd = T.levy.comap JumpVector.val := by
      have h1 : (levyIntensity T.levy).restrict A =
          (lebesgueNNReal.restrict (Set.Ioc 0 (1 : ℝ≥0))).prod (T.levy.comap JumpVector.val) := by
        rw [levyIntensity]
        have hprod := Measure.prod_restrict (μ := lebesgueNNReal) (ν := T.levy.comap JumpVector.val)
          (s := Set.Ioc 0 (1 : ℝ≥0)) (t := Set.univ)
        rw [Measure.restrict_univ] at hprod
        simpa [A] using hprod.symm
      rw [h1, Measure.map_snd_prod, Measure.restrict_apply_univ, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      simp
    have hν'sig : SigmaFinite (T.levy.comap JumpVector.val) := by
      have : (T.levy.comap JumpVector.val).IsBoundedlyFinite :=
      isBoundedlyFinite_comap_jumpVector_val (Kallenberg.Internal.InfinitelyDivisible.node_isLevyMeasure_levy_of_orthantPair T)
      exact Measure.sigmaFinite_of_isBoundedlyFinite _
    have : SigmaFinite (((levyIntensity T.levy).restrict A).map Prod.snd) := by
      rw [hμξ]
      exact hν'sig
    have hξ_rest := Kallenberg.Internal.PointProcesses.isPoissonProcess_restrict h.isPoissonProcess hAmeas
    have hξ : IsPoissonProcess ξ (T.levy.comap JumpVector.val) P := by
      have hmap := Kallenberg.Internal.PointProcesses.isPoissonProcess_map_of_measurable
        (g := Prod.snd) measurable_snd hξ_rest
      rw [hμξ] at hmap
      exact hmap
    have hξ_orth := ae_integral_mem_nonnegOrthant_of_isPoissonProcess_jumpVector hξ T.levy_compl T.lintegral_lt_top
    have hξ_int : ∀ ω, (∫ x : JumpVector E, x.val ∂ξ ω) = ∫ p in A, p.2.val ∂η ω := by
      intro ω
      calc ∫ x : JumpVector E, x.val ∂ξ ω
          = ∫ p : ℝ≥0 × JumpVector E,
              (fun x : JumpVector E ↦ x.val) (Prod.snd p) ∂((η ω).restrict A) :=
            integral_map measurable_snd.aemeasurable JumpVector.measurable_val.aestronglyMeasurable
        _ = ∫ p in A, p.2.val ∂η ω := rfl
    have hae : ∀ᵐ ω ∂P, X 1 ω ∈ nonnegOrthant d := by
      filter_upwards [h.ae_eq, hξ_orth] with ω hω hξω i
      rw [show X 1 ω = (1 : ℝ) • T.drift + ∫ p in A, p.2.val ∂η ω from hω 1, one_smul, ← hξ_int ω]
      exact add_nonneg (T.drift_mem i) (hξω i)
    exact (ae_iff).1 hae
  have hLawEq : P.map (X 1) = μ := by
    refine Kallenberg.Internal.InfinitelyDivisible.eq_of_laplaceTransform_eq_on_nonnegOrthant hsupp_X1 hμsupp ?_
    intro u hu
    change laplaceTransform (P.map (X 1)) u = laplaceTransform μ u
    rw [laplaceTransform_eq_of_isOrthantLevyRepresentation h hu,
      HasOrthantCharacteristics.laplaceTransform_eq hμchar hu]
    rfl
  rw [hLawEq]
  exact hμchar

/-! ### Properties of processes with an orthant Lévy representation -/

/-- Pulling a scalar multiple back along `JumpVector.val`. -/
private lemma comap_jumpVector_smul {d : ℕ} (T : OrthantPair d) (t : ℝ≥0) :
    ((t • T.levy).comap JumpVector.val) = t • (T.levy.comap JumpVector.val) := by
  ext s hs
  have hval : ∀ μ : Measure (EuclideanSpace ℝ (Fin d)),
      (μ.comap JumpVector.val) s = μ (JumpVector.val '' s) := fun μ =>
    Measure.comap_apply _ jumpVector_val_injective
      (fun _ hs => measurableSet_image_jumpVector_val hs) μ hs
  calc ((t • T.levy).comap JumpVector.val) s
      = (t • T.levy) (JumpVector.val '' s) := hval _
    _ = t • T.levy (JumpVector.val '' s) := Measure.smul_apply _ _ _
    _ = t • (T.levy.comap JumpVector.val) s := by rw [hval T.levy]
    _ = (t • (T.levy.comap JumpVector.val)) s := (Measure.smul_apply _ _ _).symm

/-- An increment of a process with an orthant Lévy representation is the drift times its length plus
the integral of the marks. -/
lemma increment_eq_of_isOrthantLevyRepresentation {d : ℕ} {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : OrthantPair d}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hrep : IsOrthantLevyRepresentation Y T η P) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, Y t ω - Y s ω = ((t - s : ℝ≥0) : ℝ) • T.drift +
      ∫ x : JumpVector (EuclideanSpace ℝ (Fin d)), x.val ∂
        (((η ω).restrict (Set.Ioc s t ×ˢ Set.univ)).map Prod.snd) := by
  let E := EuclideanSpace ℝ (Fin d)
  let f : ℝ≥0 × JumpVector E → E := fun p ↦ p.2.val
  filter_upwards [hrep.ae_eq, hrep.integrable] with ω hω hInt
  have hint_t : IntegrableOn f (Set.Ioc 0 t ×ˢ Set.univ) (η ω) := hInt t
  have hint_s : IntegrableOn f (Set.Ioc 0 s ×ˢ Set.univ) (η ω) := hInt s
  have hint_st : IntegrableOn f (Set.Ioc s t ×ˢ Set.univ) (η ω) :=
    hint_t.mono_set (Set.prod_mono (Set.Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ s)) (Set.Subset.refl _))
  have hsplit : Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector E)) =
      (Set.Ioc 0 s ×ˢ Set.univ) ∪ (Set.Ioc s t ×ˢ Set.univ) := by
    ext p
    simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_union, Set.mem_Ioc]
    constructor
    · rintro ⟨h0, ht⟩
      rcases le_total p.1 s with hle | hge
      · exact Or.inl ⟨h0, hle⟩
      · rcases eq_or_lt_of_le hge with heq | hlt
        · exact Or.inl ⟨h0, le_of_eq heq.symm⟩
        · exact Or.inr ⟨hlt, ht⟩
    · rintro (⟨h0, hs⟩ | ⟨hs, ht⟩)
      · exact ⟨h0, hs.trans hst⟩
      · exact ⟨lt_of_le_of_lt zero_le hs, ht⟩
  have hdisj : Disjoint (Set.Ioc 0 s ×ˢ (Set.univ : Set (JumpVector E)))
      (Set.Ioc s t ×ˢ Set.univ) := by
    rw [Set.disjoint_left]
    rintro p ⟨hp1, -⟩ ⟨hp2, -⟩
    exact not_lt_of_ge hp1.2 hp2.1
  have hmeas2 : MeasurableSet (Set.Ioc s t ×ˢ (Set.univ : Set (JumpVector E))) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hsum : ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂η ω =
      (∫ p in Set.Ioc 0 s ×ˢ Set.univ, p.2.val ∂η ω) +
        ∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂η ω := by
    rw [hsplit, setIntegral_union hdisj hmeas2 hint_s hint_st]
  have hmap : ∫ x : JumpVector E, x.val ∂(((η ω).restrict (Set.Ioc s t ×ˢ Set.univ)).map Prod.snd) =
      ∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂η ω := by
    exact integral_map measurable_snd.aemeasurable JumpVector.measurable_val.aestronglyMeasurable
  rw [hω t, hω s, hsum, hmap]
  have hcoee : ((t - s : ℝ≥0) : ℝ) = (t : ℝ) - (s : ℝ) := by norm_cast
  rw [hcoee, sub_smul]
  abel

/-- A process with an orthant Lévy representation has independent increments. -/
lemma hasIndepIncrements_of_isOrthantLevyRepresentation {d : ℕ} {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : OrthantPair d}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hrep : IsOrthantLevyRepresentation Y T η P) :
    HasIndepIncrements Y P := by
  intro n t ht
  let E := EuclideanSpace ℝ (Fin d)
  let B : Fin n → Set ℝ≥0 := fun i ↦ Set.Ioc (t i.castSucc) (t i.succ)
  have hBmeas : ∀ i, MeasurableSet (B i) := fun _ => measurableSet_Ioc
  have hBdisj : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : t i.succ ≤ t j.castSucc := ht (Fin.succ_le_castSucc_iff.mpr hlt)
      rw [Function.onFun, Set.disjoint_left]
      intro s hs1 hs2
      exact not_lt_of_ge (hs1.2.trans hle) hs2.1
    · have hle : t j.succ ≤ t i.castSucc := ht (Fin.succ_le_castSucc_iff.mpr hgt)
      rw [Function.onFun, Set.disjoint_left]
      intro s hs1 hs2
      exact not_lt_of_ge (hs2.2.trans hle) hs1.1
  have : (levyIntensity T.levy).IsBoundedlyFinite := isBoundedlyFinite_levyIntensity (Kallenberg.Internal.InfinitelyDivisible.node_isLevyMeasure_levy_of_orthantPair T)
  have hη_ind : HasIndepMarkedMasses η P :=
    Kallenberg.hasIndepMarkedMasses_of_isPoissonProcess (ξ := η) hrep.isPoissonProcess
  have hη_rm : IsRandomMeasure η P :=
    (Kallenberg.isPointProcess_of_isPoissonProcess hrep.isPoissonProcess).toIsRandomMeasure
  have hZrest := Kallenberg.Internal.PointProcesses.iIndepFun_restrict_of_hasIndepMarkedMasses
    hη_rm hη_ind hBmeas hBdisj
  have hZ : iIndepFun (fun i ω ↦ ((η ω).restrict (B i ×ˢ Set.univ)).map Prod.snd) P :=
    hZrest.comp (fun _ (ρ : Measure (ℝ≥0 × JumpVector E)) ↦ ρ.map Prod.snd)
      (fun _ => Measure.measurable_map _ measurable_snd)
  let g : Fin n → Measure (JumpVector E) → E := fun i ρ ↦
    ((t i.succ - t i.castSucc : ℝ≥0) : ℝ) • T.drift + ∫ x : JumpVector E, x.val ∂ρ
  have hg : ∀ i, Measurable (g i) := fun i ↦
    measurable_const.add (Kallenberg.Internal.InfinitelyDivisible.measurable_integral_measure JumpVector.measurable_val)
  have hZg : iIndepFun (fun i ω ↦ g i (((η ω).restrict (B i ×ˢ Set.univ)).map Prod.snd)) P :=
    hZ.comp g hg
  refine iIndepFun.congr (f := fun i ω ↦ g i (((η ω).restrict (B i ×ˢ Set.univ)).map Prod.snd)) ?_ hZg
  intro i
  have hle : t i.castSucc ≤ t i.succ := ht (Fin.castSucc_le_succ i)
  filter_upwards [increment_eq_of_isOrthantLevyRepresentation hrep (s := t i.castSucc) (t := t i.succ) hle] with ω hω
  exact hω.symm

/-- A process with an orthant Lévy representation has stationary increments. -/
lemma hasStationaryIncrements_of_isOrthantLevyRepresentation {d : ℕ} {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : OrthantPair d}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hrep : IsOrthantLevyRepresentation Y T η P) :
    HasStationaryIncrements Y P := by
  intro s t h
  let E := EuclideanSpace ℝ (Fin d)
  have hνsig : SigmaFinite (T.levy.comap JumpVector.val) := by
    have : (T.levy.comap JumpVector.val).IsBoundedlyFinite :=
      isBoundedlyFinite_comap_jumpVector_val (Kallenberg.Internal.InfinitelyDivisible.node_isLevyMeasure_levy_of_orthantPair T)
    exact Measure.sigmaFinite_of_isBoundedlyFinite _
  have hZs : IsPoissonProcess (fun ω ↦ ((η ω).restrict (Set.Ioc s (s + h) ×ˢ Set.univ)).map Prod.snd)
      (h • (T.levy.comap JumpVector.val)) P := by
    have hs := isPoissonProcess_map_snd_restrict_Ioc (Kallenberg.Internal.InfinitelyDivisible.node_isLevyMeasure_levy_of_orthantPair T)
      hrep.isPoissonProcess s (s + h)
    have heq : s + h - s = h := add_tsub_cancel_left s h
    rw [heq] at hs
    exact hs
  have hZt : IsPoissonProcess (fun ω ↦ ((η ω).restrict (Set.Ioc t (t + h) ×ˢ Set.univ)).map Prod.snd)
      (h • (T.levy.comap JumpVector.val)) P := by
    have ht := isPoissonProcess_map_snd_restrict_Ioc (Kallenberg.Internal.InfinitelyDivisible.node_isLevyMeasure_levy_of_orthantPair T)
      hrep.isPoissonProcess t (t + h)
    have heq : t + h - t = h := add_tsub_cancel_left t h
    rw [heq] at ht
    exact ht
  have hidZ : IdentDistrib
      (fun ω ↦ ((η ω).restrict (Set.Ioc s (s + h) ×ˢ Set.univ)).map Prod.snd)
      (fun ω ↦ ((η ω).restrict (Set.Ioc t (t + h) ×ˢ Set.univ)).map Prod.snd) P P :=
    Kallenberg.identDistrib_of_isPoissonProcess hZs hZt
  let g0 : Measure (JumpVector E) → E := fun ρ ↦ (h : ℝ) • T.drift + ∫ x : JumpVector E, x.val ∂ρ
  have hg0 : Measurable g0 :=
    measurable_const.add (Kallenberg.Internal.InfinitelyDivisible.measurable_integral_measure JumpVector.measurable_val)
  have hid_g : IdentDistrib
      (fun ω ↦ g0 (((η ω).restrict (Set.Ioc s (s + h) ×ˢ Set.univ)).map Prod.snd))
      (fun ω ↦ g0 (((η ω).restrict (Set.Ioc t (t + h) ×ˢ Set.univ)).map Prod.snd)) P P :=
    hidZ.comp hg0
  have hseq : (fun ω ↦ Y (s + h) ω - Y s ω) =ᵐ[P]
      (fun ω ↦ g0 (((η ω).restrict (Set.Ioc s (s + h) ×ˢ Set.univ)).map Prod.snd)) := by
    filter_upwards [increment_eq_of_isOrthantLevyRepresentation hrep (s := s) (t := s + h) (by simp)] with ω hω
    have hsub : s + h - s = h := add_tsub_cancel_left s h
    simpa [g0, hsub] using hω
  have hteq : (fun ω ↦ Y (t + h) ω - Y t ω) =ᵐ[P]
      (fun ω ↦ g0 (((η ω).restrict (Set.Ioc t (t + h) ×ˢ Set.univ)).map Prod.snd)) := by
    filter_upwards [increment_eq_of_isOrthantLevyRepresentation hrep (s := t) (t := t + h) (by simp)] with ω hω
    have hsub : t + h - t = h := add_tsub_cancel_left t h
    simpa [g0, hsub] using hω
  have hXaem : AEMeasurable (fun ω ↦ Y (s + h) ω - Y s ω) P :=
    hid_g.aemeasurable_fst.congr hseq.symm
  have hXaem' : AEMeasurable (fun ω ↦ Y (t + h) ω - Y t ω) P :=
    hid_g.aemeasurable_snd.congr hteq.symm
  refine ⟨hXaem, hXaem', ?_⟩
  rw [Measure.map_congr hseq, hid_g.map_eq, ← Measure.map_congr hteq.symm]

/-- A process with an orthant Lévy representation stays in the orthant at every fixed time. -/
lemma ae_mem_nonnegOrthant_of_isOrthantLevyRepresentation {d : ℕ} {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : OrthantPair d}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hrep : IsOrthantLevyRepresentation Y T η P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Y t ω ∈ nonnegOrthant d := by
  let E := EuclideanSpace ℝ (Fin d)
  let ξ : Ω → Measure (JumpVector E) := fun ω ↦
    ((η ω).restrict (Set.Ioc 0 t ×ˢ Set.univ)).map Prod.snd
  have hξ : IsPoissonProcess ξ (t • (T.levy.comap JumpVector.val)) P := by
    have h := isPoissonProcess_map_snd_restrict_Ioc (Kallenberg.Internal.InfinitelyDivisible.node_isLevyMeasure_levy_of_orthantPair T)
      hrep.isPoissonProcess (0 : ℝ≥0) t
    simpa using h
  have hνsupp : (t • T.levy) (nonnegOrthant d)ᶜ = 0 := by
    simp [Measure.smul_apply, T.levy_compl]
  have hνint : ∫⁻ x, min ‖x‖ₑ 1 ∂(t • T.levy) < ∞ := by
    rw [lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top T.lintegral_lt_top
  have hξ' : IsPoissonProcess ξ ((t • T.levy).comap JumpVector.val) P := by
    rw [comap_jumpVector_smul]
    exact hξ
  have horth := ae_integral_mem_nonnegOrthant_of_isPoissonProcess_jumpVector hξ' hνsupp hνint
  have hint_eq : ∀ ω, (∫ x : JumpVector E, x.val ∂ξ ω) =
      ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂η ω := by
    intro ω
    calc ∫ x : JumpVector E, x.val ∂ξ ω
        = ∫ p : ℝ≥0 × JumpVector E, (fun x : JumpVector E ↦ x.val) (Prod.snd p)
            ∂((η ω).restrict (Set.Ioc 0 t ×ˢ Set.univ)) :=
          integral_map measurable_snd.aemeasurable JumpVector.measurable_val.aestronglyMeasurable
      _ = ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂η ω := rfl
  have hscalar : (t : ℝ) • T.drift ∈ nonnegOrthant d := by
    intro i
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg t.coe_nonneg (T.drift_mem i)
  filter_upwards [hrep.ae_eq, horth] with ω hω hξω i
  rw [hω t, ← hint_eq ω]
  exact add_nonneg (hscalar i) (hξω i)

/-- The easy implication of Theorem 16.2 in the orthant: a process with an orthant Lévy
representation is a Lévy process in the orthant. -/
lemma hasStationaryIndepIncrements_nonneg_of_isOrthantLevyRepresentation {d : ℕ} {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : OrthantPair d}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hver : IsVersion P X Y) (hrep : IsOrthantLevyRepresentation Y T η P) :
    HasStationaryIncrements X P ∧ HasIndepIncrements X P ∧ ∀ t, ∀ᵐ ω ∂P, X t ω ∈ nonnegOrthant d := by
  have hver' : IsVersion P Y X := fun t ↦ (hver t).symm
  refine ⟨hasStationaryIncrements_of_isVersion (hasStationaryIncrements_of_isOrthantLevyRepresentation hrep) hver',
    hasIndepIncrements_of_isVersion (hasIndepIncrements_of_isOrthantLevyRepresentation hrep) hver', ?_⟩
  intro t
  filter_upwards [hver t, ae_mem_nonnegOrthant_of_isOrthantLevyRepresentation hrep t] with ω hω hmem
  rwa [hω]

/-! ### Jumps and continuity in probability of the model -/

/-- A process with an orthant Lévy representation has the representation of a non-decreasing process
with independent increments, with the linear drift `t ↦ a t`. -/
lemma isMonotoneRepresentation_of_isOrthantLevyRepresentation {d : ℕ} {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : OrthantPair d}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (h : IsOrthantLevyRepresentation X T η P) :
    IsMonotoneRepresentation X (fun t ↦ (t : ℝ) • T.drift) η P := by
  have hbind : P.bind η = levyIntensity T.levy := Kallenberg.Internal.PointProcesses.bind_eq_of_isPoissonProcess h.isPoissonProcess
  have : SigmaFinite T.levy := Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_orthantPair T
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have : SFinite (T.levy.comap JumpVector.val) := sfinite_comap_jumpVector_val
  have hcont : Continuous fun t : ℝ≥0 ↦ (t : ℝ) • T.drift := by fun_prop
  refine
    { isCadlag_drift := hcont.isCadlag
      monotone_drift := fun s t hst i ↦ ?_
      drift_zero := by simp
      isExtendedPoissonProcess := isExtendedPoissonProcess_of_orthantPair h.isPoissonProcess
      measure_zero := by rw [hbind, levyIntensity_singleton_prod (Kallenberg.Internal.InfinitelyDivisible.node_isLevyMeasure_levy_of_orthantPair T)]
      measure_compl_orthant := ?_
      lintegral_lt_top := fun t ↦ ?_
      integrable := h.integrable
      ae_eq := h.ae_eq }
  · rw [← sub_smul]
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hst)) (T.drift_mem i)
  · have hO : MeasurableSet (nonnegOrthant d)ᶜ := (Kallenberg.Internal.InfinitelyDivisible.isClosed_nonnegOrthant (d := d)).measurableSet.compl
    have h0 : (0 : EuclideanSpace ℝ (Fin d)) ∉ (nonnegOrthant d)ᶜ := fun h0 ↦ h0 fun i ↦ by simp
    have hset : {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | p.2.val ∉ nonnegOrthant d} =
        Set.univ ×ˢ (JumpVector.val ⁻¹' (nonnegOrthant d)ᶜ) := by
      ext p
      simp
    rw [hbind, hset, levyIntensity_prod T.levy hO h0, T.levy_compl, mul_zero]
  · rw [hbind]
    exact lintegral_min_levyIntensity_lt_top T t

/-- A process with an orthant Lévy representation has almost surely right-continuous paths with left
limits, and its jump point process is the Poisson process of the representation. -/
lemma ae_isCadlag_and_eq_jumpMeasure_of_isOrthantLevyRepresentation {d : ℕ} {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : OrthantPair d}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (h : IsOrthantLevyRepresentation X T η P) :
    (∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) ∧ ∀ᵐ ω ∂P, η ω = jumpMeasure X ω := by
  obtain ⟨-, h1, -, -, -, h2⟩ :=
    hasIndepIncrements_of_isMonotoneRepresentation (isMonotoneRepresentation_of_isOrthantLevyRepresentation h)
  exact ⟨h1, h2.2 (by fun_prop)⟩

/-- A process with an orthant Lévy representation is a Lévy process. -/
lemma isLevyProcess_of_isOrthantLevyRepresentation {d : ℕ} {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : OrthantPair d}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (h : IsOrthantLevyRepresentation X T η P) :
    IsLevyProcess X P := by
  obtain ⟨h0, -, hXm, -, -, -⟩ :=
    hasIndepIncrements_of_isMonotoneRepresentation (isMonotoneRepresentation_of_isOrthantLevyRepresentation h)
  obtain ⟨hcad, hjump⟩ := ae_isCadlag_and_eq_jumpMeasure_of_isOrthantLevyRepresentation h
  refine ⟨h0, hasStationaryIncrements_of_isOrthantLevyRepresentation h, hasIndepIncrements_of_isOrthantLevyRepresentation h, fun t ↦ ?_⟩
  have hB : MeasurableSet (({t} : Set ℝ≥0) ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) :=
    (measurableSet_singleton t).prod MeasurableSet.univ
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun s ↦ X s ω) (𝓝 t) (𝓝 (X t ω)) := by
    filter_upwards [hcad, hjump, Kallenberg.Internal.JumpProcess.ae_apply_eq_zero_of_isPoissonProcess h.isPoissonProcess hB (levyIntensity_singleton_prod (Kallenberg.Internal.InfinitelyDivisible.node_isLevyMeasure_levy_of_orthantPair T) t)]
      with ω hω hηω hzero
    have hleft : Function.leftLim (fun s ↦ X s ω) t = X t ω := by
      rcases eq_or_ne t 0 with rfl | ht
      · exact leftLim_eq_of_isBot fun b ↦ bot_le
      by_contra hne
      have hJ : pathJump (fun s ↦ X s ω) t ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
      rw [hηω, jumpMeasure] at hzero
      exact (jumpPointMeasure_ne_zero_iff hω hB).2 ⟨t, ⟨_, hJ⟩, pos_iff_ne_zero.2 ht, rfl, rfl, trivial⟩ hzero
    have h1 := hω.tendsto_nhdsLT_leftLim t
    rw [hleft] at h1
    exact continuousAt_iff_continuous_left'_right'.2 ⟨h1, hω.isRightContinuous t⟩
  exact fun ε hε ↦ tendsto_of_seq_tendsto fun u hu ↦ tendstoInMeasure_of_tendsto_ae (f := fun n ↦ X (u n))
    (fun _ ↦ (hXm _).aestronglyMeasurable) (hlim.mono fun _ hω ↦ hω.comp hu) ε hε

section Targets

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- [kallenberg2021], Theorem 16.2, any choice may occur, for processes in `ℝ₊ᵈ`: every
characteristic pair on the orthant is the pair of a process with the representation
`a t + ∫_0^t ∫ x η(ds dx)`. -/
theorem exists_isOrthantLevyRepresentation (T : OrthantPair d) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))), IsProbabilityMeasure P ∧ (∀ t, Measurable (X t)) ∧
        IsOrthantLevyRepresentation X T η P := by
  have : SigmaFinite (levyIntensity T.levy) := by
    have := isBoundedlyFinite_levyIntensity (Kallenberg.Internal.InfinitelyDivisible.node_isLevyMeasure_levy_of_orthantPair T)
    exact Measure.sigmaFinite_of_isBoundedlyFinite _
  obtain ⟨Ω, mΩ, P, η, hP, hη⟩ := Kallenberg.Internal.InfinitelyDivisible.exists_isPoissonProcess (levyIntensity T.levy)
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦
    (t : ℝ) • T.drift + ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂η ω
  have hXm : ∀ t, Measurable (X t) := by
    intro t
    have hmeas : Measurable fun ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) ↦
        ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂ρ :=
      Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure
        (JumpVector.measurable_val.comp measurable_snd) (measurableSet_Ioc.prod MeasurableSet.univ)
    exact measurable_const.add (hmeas.comp hη.measurable)
  have hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn
      (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc 0 t ×ˢ Set.univ) (η ω) := ae_integrableOn_Ioc hη
  exact ⟨Ω, mΩ, P, X, η, hP, hXm, hη, hint, .of_forall fun _ _ ↦ rfl⟩

/-- [kallenberg2021], Theorem 16.2, uniqueness for processes in `ℝ₊ᵈ`: the pair `(a, ν)` is
determined by the law of `X_1`. -/
theorem isOrthantLevyRepresentation_unique {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {X' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)} {T T' : OrthantPair d}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {η' : Ω' → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (h : IsOrthantLevyRepresentation X T η P)
    (h' : IsOrthantLevyRepresentation X' T' η' P') (hlaw : IdentDistrib (X 1) (X' 1) P P') :
    T.drift = T'.drift ∧ T.levy = T'.levy := by
  have h1 := hasOrthantCharacteristics_of_isOrthantLevyRepresentation h
  have h2 := hasOrthantCharacteristics_of_isOrthantLevyRepresentation h'
  have h2' : HasOrthantCharacteristics (P.map (X 1)) T' := by
    rw [hlaw.map_eq]
    exact h2
  have hT := HasOrthantCharacteristics.unique h1 h2'
  rw [hT]
  exact ⟨rfl, rfl⟩

/-- [kallenberg2021], Theorem 16.2, for processes in `ℝ₊ᵈ`: let `X` be a process in `ℝᵈ`, continuous
in probability, with `X_0 = 0`. Then `X` has stationary, independent increments and almost surely
`X_t ∈ ℝ₊ᵈ`, for every `t`, iff it has a version of the form `a t + ∫_0^t ∫ x η(ds dx)`, where
`(a, ν)` is a characteristic pair on the orthant and `η` is a Poisson process with intensity
`λ ⊗ ν`. No extension of the probability space is needed. -/
theorem hasStationaryIndepIncrements_nonneg_iff_exists_isOrthantLevyRepresentation
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, AEMeasurable (X t) P) (hcont : IsContinuousInProbability X P)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) :
    (HasStationaryIncrements X P ∧ HasIndepIncrements X P ∧ ∀ t, ∀ᵐ ω ∂P, X t ω ∈ nonnegOrthant d) ↔
      ∃ (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (T : OrthantPair d)
        (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))),
        IsVersion P X Y ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) ∧ IsOrthantLevyRepresentation Y T η P := by
  refine ⟨fun ⟨hstat, hind, horth⟩ ↦ ?_, fun ⟨Y, T, η, hver, _, hrep⟩ ↦
    hasStationaryIndepIncrements_nonneg_of_isOrthantLevyRepresentation hver hrep⟩
  -- the characteristics of `X 1`
  have hX : IsLevyProcess X P := ⟨hzero, hstat, hind, hcont⟩
  have : IsProbabilityMeasure (P.map (X 1)) := (Measure.isProbabilityMeasure_map_iff (hXm 1)).2 inferInstance
  have hsupp : (P.map (X 1)) (nonnegOrthant d)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable (hXm 1) (Kallenberg.Internal.InfinitelyDivisible.isClosed_nonnegOrthant (d := d)).measurableSet.compl]
    exact ae_iff.1 (horth 1)
  obtain ⟨T, hT⟩ := (Kallenberg.isInfinitelyDivisible_iff_exists_hasOrthantCharacteristics _ hsupp).1
    ((Kallenberg.isInfinitelyDivisible_iff_exists_hasCharacteristics _).2
      (Kallenberg.Internal.Feller.IsLevyProcess_existsUnique_hasCharacteristics hX).exists)
  -- a version with regular paths
  obtain ⟨Y, hYm, hXY, hYc⟩ := exists_isCadlag_version_of_hasIndepIncrements hXm hind
    ((isLevyProcess_iff_and_isCadlagInProbability_of_isContinuousInProbability hXm).2 hcont)
  have hYX : IsVersion P Y X := fun t ↦ (hXY t).symm
  have hY : IsLevyProcess Y P := ⟨(hYX 0).trans hzero, hasStationaryIncrements_of_isVersion hstat hXY,
    hasIndepIncrements_of_isVersion hind hXY, fun t ↦ (hcont t).congr hXY (hXY t)⟩
  -- the model, with the same law on the space of paths
  obtain ⟨Ω', m', P', X', η', hP', hXm', hrep'⟩ := exists_isOrthantLevyRepresentation T
  obtain ⟨hcad', hjump'⟩ := ae_isCadlag_and_eq_jumpMeasure_of_isOrthantLevyRepresentation hrep'
  have hone : IdentDistrib (Y 1) (X' 1) P P' := by
    refine ⟨(hYm 1).aemeasurable, (hXm' 1).aemeasurable, ?_⟩
    rw [← Measure.map_congr (hXY 1)]
    have hT' := hasOrthantCharacteristics_of_isOrthantLevyRepresentation hrep'
    have : IsProbabilityMeasure (P'.map (X' 1)) :=
      (Measure.isProbabilityMeasure_map_iff (hXm' 1).aemeasurable).2 inferInstance
    have hsupp' : (P'.map (X' 1)) (nonnegOrthant d)ᶜ = 0 := by
      rw [Measure.map_apply (hXm' 1) (Kallenberg.Internal.InfinitelyDivisible.isClosed_nonnegOrthant (d := d)).measurableSet.compl]
      exact ae_iff.1 (ae_mem_nonnegOrthant_of_isOrthantLevyRepresentation hrep' 1)
    refine Kallenberg.Internal.InfinitelyDivisible.eq_of_laplaceTransform_eq_on_nonnegOrthant hsupp hsupp' fun u hu ↦ ?_
    exact (HasOrthantCharacteristics.laplaceTransform_eq hT hu).trans
      (HasOrthantCharacteristics.laplaceTransform_eq hT' hu).symm
  have hlaw : IdentDistrib (fun ω t ↦ Y t ω) (fun ω t ↦ X' t ω) P P' :=
    identDistrib_of_isLevyProcess_of_identDistrib_one hYm hY hXm' (isLevyProcess_of_isOrthantLevyRepresentation hrep') hone
  -- the jumps of the version form a Poisson process
  obtain ⟨J, hJm, -, hJc, -⟩ := exists_measurable_jumpFunctional (EuclideanSpace ℝ (Fin d))
  have hJ' : ∀ᵐ ω ∂P', J (fun t ↦ X' t ω) = η' ω := by
    filter_upwards [hcad', hjump'] with ω h1 h2
    rw [hJc _ h1, h2, jumpMeasure]
  let η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := fun ω ↦ J fun t ↦ Y t ω
  have hηm : Measurable η := hJm.comp (measurable_pi_iff.2 hYm)
  have hη : IsPoissonProcess η (levyIntensity T.levy) P := by
    refine Kallenberg.Internal.JumpProcess.isPoissonProcess_of_identDistrib hηm ?_ hrep'.isPoissonProcess
    exact (hlaw.comp hJm).trans
      (IdentDistrib.of_ae_eq (hJm.comp (measurable_pi_iff.2 hXm')).aemeasurable hJ')
  -- the integral of these jumps, with the drift, is a version
  let I : ℝ≥0 → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d) := fun t μ ↦
    (t : ℝ) • T.drift + ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂μ
  have hI : ∀ t, Measurable (I t) := fun t ↦ measurable_const.add
    (Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure (JumpVector.measurable_val.comp measurable_snd)
      (measurableSet_Ioc.prod MeasurableSet.univ))
  have hrep : IsOrthantLevyRepresentation (fun t ω ↦ I t (η ω)) T η P :=
    ⟨hη, ae_integrableOn_Ioc hη, .of_forall fun _ _ ↦ rfl⟩
  refine ⟨fun t ω ↦ I t (η ω), T, η, fun t ↦ (hXY t).trans ?_,
    (ae_isCadlag_and_eq_jumpMeasure_of_isOrthantLevyRepresentation hrep).1, hrep⟩
  refine hlaw.symm.ae_snd (p := fun x ↦ x t = I t (J x))
    (measurableSet_eq_fun (measurable_pi_apply t) ((hI t).comp hJm)) ?_
  filter_upwards [hJ', hrep'.ae_eq] with ω h1 h2
  rw [h1]
  exact h2 t

end Targets

end Kallenberg.Internal.LevyProcesses
