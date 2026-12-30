/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LevyProcesses.EuclideanLine
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.LevyProcesses.JumpSets
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.LevyProcesses.OrthantLevyRepresentations
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

/-! # Auxiliary results: Finite positive Poisson jump sums

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.InverseExcursions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Kallenberg.Internal.LevyProcesses
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime.PoissonLengths

/-! ### The characteristic pair on the orthant -/

/-- The characteristic pair `(c, ν)` on the nonnegative orthant associated with a nonnegative
function `f` and a drift `c`, where `ν = μ.map (fun w ↦ (f w).toReal)` is embedded through
`toEuclideanOne`. -/
private noncomputable def orthantPairOf {E : Type*} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    (f : E → ℝ≥0∞) (c : ℝ≥0) (hf : Measurable f) (hp : ∀ᵐ w ∂μ, 0 < f w ∧ f w < ∞)
    (hi : (∫⁻ w, min (f w) 1 ∂μ) < ∞) : OrthantPair 1 where
  drift := toEuclideanOne (c : ℝ)
  levy := μ.map fun w ↦ toEuclideanOne (f w).toReal
  drift_mem := toEuclideanOne_mem_nonnegOrthant c.coe_nonneg
  levy_compl := by
    have hmeas : MeasurableSet (nonnegOrthant 1)ᶜ :=
      (Kallenberg.Internal.InfinitelyDivisible.isClosed_nonnegOrthant (d := 1)).measurableSet.compl
    have hu : Measurable (fun w : E ↦ toEuclideanOne (f w).toReal) :=
      measurable_toEuclideanOne.comp (ENNReal.measurable_toReal.comp hf)
    rw [Measure.map_apply hu hmeas]
    have hempty : (fun w : E ↦ toEuclideanOne (f w).toReal) ⁻¹' (nonnegOrthant 1)ᶜ = ∅ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
      exact toEuclideanOne_mem_nonnegOrthant ENNReal.toReal_nonneg
    rw [hempty, measure_empty]
  levy_zero := by
    have hmeas : MeasurableSet ({0} : Set (EuclideanSpace ℝ (Fin 1))) := measurableSet_singleton 0
    have hu : Measurable (fun w : E ↦ toEuclideanOne (f w).toReal) :=
      measurable_toEuclideanOne.comp (ENNReal.measurable_toReal.comp hf)
    have hnull : μ {w : E | f w = 0 ∨ f w = ∞} = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hp)
      intro w hw
      rcases hw with h0 | htop
      · simp [h0]
      · simp [htop]
    have hset : (fun w : E ↦ toEuclideanOne (f w).toReal) ⁻¹' {0} = {w : E | f w = 0 ∨ f w = ∞} := by
      ext w
      simp [toEuclideanOne_eq_zero_iff, ENNReal.toReal_eq_zero_iff]
    rw [Measure.map_apply hu hmeas, hset, hnull]
  lintegral_lt_top := by
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ min ‖x‖ₑ 1 :=
      continuous_enorm.measurable.min measurable_const
    have hu : Measurable (fun w : E ↦ toEuclideanOne (f w).toReal) :=
      measurable_toEuclideanOne.comp (ENNReal.measurable_toReal.comp hf)
    calc ∫⁻ x : EuclideanSpace ℝ (Fin 1), min ‖x‖ₑ 1 ∂(μ.map fun w ↦ toEuclideanOne (f w).toReal)
        = ∫⁻ w : E, min ‖toEuclideanOne (f w).toReal‖ₑ 1 ∂μ := lintegral_map hm hu
      _ = ∫⁻ w : E, min ‖(f w).toReal‖ₑ 1 ∂μ := by
          refine lintegral_congr fun w ↦ ?_
          rw [← ofReal_norm, ← ofReal_norm, norm_toEuclideanOne]
      _ = ∫⁻ w : E, min (ENNReal.ofReal ((f w).toReal)) 1 ∂μ := by
          refine lintegral_congr fun w ↦ ?_
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      _ = ∫⁻ w : E, min (f w) 1 ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hp] with w hw
          rw [ENNReal.ofReal_toReal hw.2.ne]
      _ < ∞ := hi

/-! ### The mark map to jump vectors -/

/-- The underlying nonzero vector of the mark map: the image of `(f w).toReal` under
`toEuclideanOne`, with a fixed default on the bad set `{f = 0} ∪ {f = ∞}`. -/
private noncomputable def markVal {E : Type*} (f : E → ℝ≥0∞) (w : E) :
    EuclideanSpace ℝ (Fin 1) :=
  if f w = 0 ∨ f w = ∞ then toEuclideanOne 1 else toEuclideanOne (f w).toReal

/-- The default vector of the mark map is nonzero. -/
private lemma markVal_ne_zero {E : Type*} (f : E → ℝ≥0∞) (w : E) : markVal f w ≠ 0 := by
  unfold markVal
  split_ifs with h
  · exact (toEuclideanOne_eq_zero_iff 1).not.mpr (by norm_num)
  · exact (toEuclideanOne_eq_zero_iff (f w).toReal).not.mpr (by
      intro hzero
      exact h ((ENNReal.toReal_eq_zero_iff (f w)).1 hzero))

/-- The map `E → JumpVector (EuclideanSpace ℝ (Fin 1))` sending `w` to the image of `(f w).toReal`
under `toEuclideanOne`, with a fixed default nonzero value on the bad set `{f = 0} ∪ {f = ∞}`. -/
private noncomputable def markMap {E : Type*} (f : E → ℝ≥0∞) :
    E → JumpVector (EuclideanSpace ℝ (Fin 1)) :=
  fun w ↦ ⟨markVal f w, markVal_ne_zero f w⟩

/-- The value of `markMap f` away from the bad set. -/
private lemma markMap_val_of_not_bad {E : Type*} (f : E → ℝ≥0∞) {w : E}
    (hw : ¬ (f w = 0 ∨ f w = ∞)) :
    (markMap f w).val = toEuclideanOne (f w).toReal := by
  change markVal f w = toEuclideanOne (f w).toReal
  simp [markVal, hw]

/-- The value of `markMap f` on the bad set. -/
private lemma markMap_val_of_bad {E : Type*} (f : E → ℝ≥0∞) {w : E}
    (hw : f w = 0 ∨ f w = ∞) :
    (markMap f w).val = toEuclideanOne 1 := by
  change markVal f w = toEuclideanOne 1
  simp [markVal, hw]

/-- The mark map is measurable. -/
private lemma measurable_markMap {E : Type*} [MeasurableSpace E] {f : E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (markMap f) := by
  have hbad : MeasurableSet {w : E | f w = 0 ∨ f w = ∞} :=
    (hf (measurableSet_singleton 0)).union (hf (measurableSet_singleton ∞))
  have hval : Measurable (markVal f) := by
    unfold markVal
    exact Measurable.ite hbad measurable_const
      (measurable_toEuclideanOne.comp (ENNReal.measurable_toReal.comp hf))
  exact hval.subtype_mk

/-- Pushing `μ` forward along the mark map gives the pullback of the Lévy measure along the
inclusion of the nonzero jump vectors. -/
private lemma map_markMap_eq_comap_levy {E : Type*} [MeasurableSpace E] {μ : Measure E} [SigmaFinite μ]
    {f : E → ℝ≥0∞} (hf : Measurable f) (hp : ∀ᵐ w ∂μ, 0 < f w ∧ f w < ∞) :
    μ.map (markMap f) =
      (μ.map fun w ↦ toEuclideanOne (f w).toReal).comap
        (JumpVector.val : JumpVector (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1)) := by
  let u : E → EuclideanSpace ℝ (Fin 1) := fun w ↦ toEuclideanOne (f w).toReal
  have hu : Measurable u := measurable_toEuclideanOne.comp (ENNReal.measurable_toReal.comp hf)
  have hg : Measurable (markMap f) := measurable_markMap hf
  refine (measurableEmbedding_jumpVector_val (E := EuclideanSpace ℝ (Fin 1))).map_injective ?_
  have hL : (μ.map (markMap f)).map
        (JumpVector.val : JumpVector (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1)) = μ.map u := by
    rw [Measure.map_map JumpVector.measurable_val hg]
    refine Measure.map_congr ?_
    filter_upwards [hp] with w hw
    have hnotbad : ¬ (f w = 0 ∨ f w = ∞) := by
      rintro (h0 | htop)
      · exact hw.1.ne' h0
      · exact hw.2.ne htop
    exact markMap_val_of_not_bad f hnotbad
  have hR : ((μ.map u).comap
        (JumpVector.val : JumpVector (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1))).map
          JumpVector.val = μ.map u := by
    rw [(measurableEmbedding_jumpVector_val (E := EuclideanSpace ℝ (Fin 1))).map_comap]
    have hrange : Set.range (JumpVector.val : JumpVector (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1))
        = {x : EuclideanSpace ℝ (Fin 1) | x ≠ 0} := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [hrange]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    have hzero : (μ.map u) {0} = 0 := by
      have hmeas : MeasurableSet ({0} : Set (EuclideanSpace ℝ (Fin 1))) := measurableSet_singleton 0
      have hnull : μ {w : E | f w = 0 ∨ f w = ∞} = 0 := by
        refine measure_mono_null ?_ (ae_iff.1 hp)
        intro w hw
        rcases hw with h0 | htop
        · simp [h0]
        · simp [htop]
      have hset : u ⁻¹' {0} = {w : E | f w = 0 ∨ f w = ∞} := by
        ext w
        simp [u, toEuclideanOne_eq_zero_iff, ENNReal.toReal_eq_zero_iff]
      rw [Measure.map_apply hu hmeas, hset, hnull]
    have hae : ∀ᵐ x ∂(μ.map u), x ∈ {x : EuclideanSpace ℝ (Fin 1) | x ≠ 0} := by
      refine (ae_iff (p := fun x : EuclideanSpace ℝ (Fin 1) ↦ x ∈ {x | x ≠ 0})).2 ?_
      simpa using hzero
    exact hae
  rw [hL, hR]

/-! ### The jump Poisson process on jump vectors -/

/-- The product map acting as the identity on time and as `markMap f` on marks. -/
private noncomputable def jumpMap {E : Type*} (f : E → ℝ≥0∞) :
    ℝ≥0 × E → ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) :=
  Prod.map id (markMap f)

/-- The image of the Poisson process `ξ` under the jump map. -/
private noncomputable def jumpProcess {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (ξ : Ω → Measure (ℝ≥0 × E)) (f : E → ℝ≥0∞) :
    Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))) :=
  fun ω ↦ (ξ ω).map (jumpMap f)

/-- The jump map is measurable. -/
private lemma measurable_jumpMap {E : Type*} [MeasurableSpace E] {f : E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (jumpMap f) :=
  measurable_id.prodMap (measurable_markMap hf)

/-- The jump process is a Poisson process with intensity the Lévy intensity of the orthant pair. -/
private lemma isPoissonProcess_jumpProcess {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} {μ : Measure E} [SigmaFinite μ]
    {ξ : Ω → Measure (ℝ≥0 × E)} (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod μ) P)
    {f : E → ℝ≥0∞} (hf : Measurable f) (hp : ∀ᵐ w ∂μ, 0 < f w ∧ f w < ∞)
    (hi : (∫⁻ w, min (f w) 1 ∂μ) < ∞) (c : ℝ≥0) :
    IsPoissonProcess (jumpProcess ξ f) (levyIntensity (orthantPairOf μ f c hf hp hi).levy) P := by
  let T := orthantPairOf μ f c hf hp hi
  let G := jumpMap f
  have hG : Measurable G := measurable_jumpMap hf
  have hmap : (lebesgueNNReal.prod μ).map G = levyIntensity T.levy := by
    have hprod := Measure.map_prod_map lebesgueNNReal μ
      (measurable_id : Measurable (id : ℝ≥0 → ℝ≥0)) (measurable_markMap hf)
    rw [Measure.map_id] at hprod
    dsimp only [G, jumpMap]
    rw [← hprod, map_markMap_eq_comap_levy hf hp]
    rfl
  have hT : SigmaFinite T.levy := Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_orthantPair T
  have hL : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hC : SigmaFinite (T.levy.comap (JumpVector.val : JumpVector (EuclideanSpace ℝ (Fin 1)) → _)) :=
    Kallenberg.Internal.LevyProcesses.sigmaFinite_comap_jumpVector_val T.levy
  have hImg : SigmaFinite ((lebesgueNNReal.prod μ).map G) := by
    rw [hmap]
    dsimp only [levyIntensity]
    infer_instance
  have h := Kallenberg.Internal.PointProcesses.isPoissonProcess_map_of_measurable hG hξ
  rw [hmap] at h
  exact h

/-! ### Null events and finiteness of the integrals -/

/-- Almost surely the Poisson process puts no mass at time `0`. -/
private lemma ae_apply_zero_time_eq_zero {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E} [SigmaFinite μ]
    {ξ : Ω → Measure (ℝ≥0 × E)} (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod μ) P) :
    ∀ᵐ ω ∂P, ξ ω ({0} ×ˢ (Set.univ : Set E)) = 0 := by
  have hmeas : MeasurableSet (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set E)) :=
    (measurableSet_singleton 0).prod MeasurableSet.univ
  refine Kallenberg.Internal.JumpProcess.ae_apply_eq_zero_of_isPoissonProcess hξ hmeas ?_
  rw [Measure.prod_prod, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]
  simp

/-- Almost surely the Poisson process puts no mass on the bad marks `{f = 0} ∪ {f = ∞}`. -/
private lemma ae_apply_bad_marks_eq_zero {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E} [SigmaFinite μ]
    {ξ : Ω → Measure (ℝ≥0 × E)} (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod μ) P)
    {f : E → ℝ≥0∞} (hf : Measurable f) (hp : ∀ᵐ w ∂μ, 0 < f w ∧ f w < ∞) :
    ∀ᵐ ω ∂P, ξ ω {p : ℝ≥0 × E | f p.2 = 0 ∨ f p.2 = ∞} = 0 := by
  let bad : Set E := {w | f w = 0 ∨ f w = ∞}
  have hbad : MeasurableSet bad :=
    (hf (measurableSet_singleton 0)).union (hf (measurableSet_singleton ∞))
  let S : Set (ℝ≥0 × E) := Set.univ ×ˢ bad
  have hS_eq : S = {p : ℝ≥0 × E | f p.2 = 0 ∨ f p.2 = ∞} := by
    ext p
    simp [S, bad]
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod hbad
  have hnull : μ bad = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hp)
    intro w hw
    rcases hw with h0 | htop
    · simp [h0]
    · simp [htop]
  have hS_zero : (lebesgueNNReal.prod μ) S = 0 := by
    rw [Measure.prod_prod, hnull, mul_zero]
  have h := Kallenberg.Internal.JumpProcess.ae_apply_eq_zero_of_isPoissonProcess hξ hS_meas hS_zero
  filter_upwards [h] with ω hω
  rwa [← hS_eq]

/-- For each natural level, the Poisson integral of `f` over `[0, n]` is almost surely finite. -/
private lemma ae_lintegral_Iic_lt_top_nat {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E} [SigmaFinite μ]
    {ξ : Ω → Measure (ℝ≥0 × E)} (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod μ) P)
    {f : E → ℝ≥0∞} (hf : Measurable f) (hp : ∀ᵐ w ∂μ, 0 < f w ∧ f w < ∞)
    (hi : (∫⁻ w, min (f w) 1 ∂μ) < ∞) (n : ℕ) :
    ∀ᵐ ω ∂P, ∫⁻ p in Set.Iic (n : ℝ≥0) ×ˢ Set.univ, f p.2 ∂ξ ω < ∞ := by
  let f' : E → ℝ≥0∞ := fun w ↦ if f w = ∞ then 0 else f w
  have hf' : Measurable f' :=
    Measurable.ite (hf (measurableSet_singleton ∞)) measurable_const hf
  have hf'_fin : ∀ w, f' w ≠ ∞ := by
    intro w
    unfold f'
    split_ifs with h
    · simp
    · exact h
  let F : ℝ≥0 × E → ℝ≥0∞ := fun p ↦ if p.1 ≤ (n : ℝ≥0) then f' p.2 else 0
  have hF_meas : Measurable F := by
    unfold F
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const)
      (hf'.comp measurable_snd) measurable_const
  have hF_fin : ∀ p, F p ≠ ∞ := by
    intro p
    unfold F
    split_ifs with h
    · exact hf'_fin p.2
    · simp
  let A : Set (ℝ≥0 × E) := Set.Iic (n : ℝ≥0) ×ˢ Set.univ
  have hA : MeasurableSet A := measurableSet_Iic.prod MeasurableSet.univ
  have hF_int : ∫⁻ p : ℝ≥0 × E, min (F p) 1 ∂(lebesgueNNReal.prod μ) < ∞ := by
    have h1 : ∫⁻ p : ℝ≥0 × E, min (F p) 1 ∂(lebesgueNNReal.prod μ) =
        ∫⁻ p in A, min (f' p.2) 1 ∂(lebesgueNNReal.prod μ) := by
      rw [← lintegral_indicator hA]
      refine lintegral_congr fun p ↦ ?_
      by_cases hpA : p ∈ A
      · have hle : p.1 ≤ (n : ℝ≥0) := hpA.1
        simp [F, hle, Set.indicator_of_mem hpA]
      · have hlt : ¬ (p.1 ≤ (n : ℝ≥0)) := fun h ↦ hpA ⟨h, trivial⟩
        simp [F, hlt, Set.indicator_of_notMem hpA]
    rw [h1]
    have hmin : Measurable fun p : ℝ≥0 × E ↦ min (f' p.2) 1 :=
      (hf'.comp measurable_snd).min measurable_const
    have hL : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
    rw [setLIntegral_prod _ hmin.aemeasurable]
    dsimp only
    rw [setLIntegral_const]
    have hinner : ∫⁻ w : E in Set.univ, min (f' w) 1 ∂μ ≤ ∫⁻ w : E, min (f w) 1 ∂μ := by
      rw [Measure.restrict_univ]
      refine lintegral_mono fun w ↦ ?_
      unfold f'
      split_ifs with h
      · simp
      · exact le_rfl
    calc (∫⁻ w : E in Set.univ, min (f' w) 1 ∂μ) * lebesgueNNReal (Set.Iic (n : ℝ≥0))
        ≤ (∫⁻ w : E, min (f w) 1 ∂μ) * lebesgueNNReal (Set.Iic (n : ℝ≥0)) :=
          mul_le_mul_of_nonneg_right hinner bot_le
      _ = (∫⁻ w : E, min (f w) 1 ∂μ) * ((n : ℝ≥0) : ℝ≥0∞) := by
            rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
      _ < ∞ := ENNReal.mul_lt_top hi (by simp)
  have hae := (Kallenberg.Internal.PointProcesses.ae_lintegral_lt_top_iff_of_isPoissonProcess
    hξ hF_meas hF_fin).2 hF_int
  filter_upwards [hae, ae_apply_bad_marks_eq_zero hξ hf hp] with ω hω hbad
  have hbad_ae : ∀ᵐ p ∂ξ ω, ¬ (f p.2 = 0 ∨ f p.2 = ∞) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbad] with p hp
    exact hp
  have heq : ∫⁻ p in A, f' p.2 ∂ξ ω = ∫⁻ p in A, f p.2 ∂ξ ω := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hbad_ae] with p hp'
    have hne : f p.2 ≠ ∞ := fun h ↦ hp' (Or.inr h)
    simp [f', hne]
  have hF_eq : ∫⁻ p, F p ∂ξ ω = ∫⁻ p in A, f' p.2 ∂ξ ω := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun p ↦ ?_
    by_cases hpA : p ∈ A
    · have hle : p.1 ≤ (n : ℝ≥0) := hpA.1
      simp [F, hle, Set.indicator_of_mem hpA]
    · have hlt : ¬ (p.1 ≤ (n : ℝ≥0)) := fun h ↦ hpA ⟨h, trivial⟩
      simp [F, hlt, Set.indicator_of_notMem hpA]
  rw [← heq, ← hF_eq]
  exact hω

/-- Almost surely the Poisson integral of `f` over `[0, t]` is finite for every `t`. -/
private lemma ae_lintegral_Iic_lt_top {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E} [SigmaFinite μ]
    {ξ : Ω → Measure (ℝ≥0 × E)} (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod μ) P)
    {f : E → ℝ≥0∞} (hf : Measurable f) (hp : ∀ᵐ w ∂μ, 0 < f w ∧ f w < ∞)
    (hi : (∫⁻ w, min (f w) 1 ∂μ) < ∞) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω < ∞ := by
  have hnat : ∀ᵐ ω ∂P, ∀ n : ℕ,
      ∫⁻ p in Set.Iic (n : ℝ≥0) ×ˢ Set.univ, f p.2 ∂ξ ω < ∞ :=
    ae_all_iff.2 fun n ↦ ae_lintegral_Iic_lt_top_nat hξ hf hp hi n
  filter_upwards [hnat] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hsub : Set.Iic t ×ˢ (Set.univ : Set E) ⊆ Set.Iic (n : ℝ≥0) ×ˢ Set.univ :=
    Set.prod_mono (Set.Iic_subset_Iic.2 hn) (Set.Subset.refl _)
  exact (lintegral_mono_set hsub).trans_lt (hω n)

/-! ### The orthant Lévy representation -/

/-- `toEuclideanOne` acts on scalar multiples as scalar multiplication. -/
private lemma toEuclideanOne_mul_smul (r x : ℝ) :
    toEuclideanOne (r * x) = r • toEuclideanOne x := by
  ext i
  fin_cases i
  simp [toEuclideanOne_apply]

/-- The level interval `[0, t]` is the disjoint union of `(0, t]` and `{0}`. -/
private lemma Iic_prod_eq_Ioc_prod_union (t : ℝ≥0) (E : Type*) :
    Set.Iic t ×ˢ (Set.univ : Set E) = (Set.Ioc 0 t ×ˢ Set.univ) ∪ ({0} ×ˢ Set.univ) := by
  ext p
  simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_union, Set.mem_Iic, Set.mem_Ioc,
    Set.mem_singleton_iff]
  constructor
  · intro h
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ p.1) with h0 | hpos
    · exact Or.inr h0.symm
    · exact Or.inl ⟨hpos, h⟩
  · rintro (⟨h0, ht⟩ | h0)
    · exact ht
    · rw [h0]; exact bot_le

/-- Almost surely, the Euclidean embedding of `Y` satisfies the orthant Lévy representation. -/
private lemma ae_toEuclideanOne_Y_eq_representation
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E} [SigmaFinite μ]
    {ξ : Ω → Measure (ℝ≥0 × E)} (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod μ) P)
    {f : E → ℝ≥0∞} (hf : Measurable f) (hp : ∀ᵐ w ∂μ, 0 < f w ∧ f w < ∞)
    (hi : (∫⁻ w, min (f w) 1 ∂μ) < ∞) (c : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      toEuclideanOne (((c : ℝ≥0∞) * t + ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω).toReal) =
        (t : ℝ) • (orthantPairOf μ f c hf hp hi).drift +
          ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂(jumpProcess ξ f) ω := by
  let T := orthantPairOf μ f c hf hp hi
  let η := jumpProcess ξ f
  let G : ℝ≥0 × E → ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) := jumpMap f
  have hG : Measurable G := measurable_jumpMap hf
  have hη : IsPoissonProcess η (levyIntensity T.levy) P := isPoissonProcess_jumpProcess hξ hf hp hi c
  have hξ0 := ae_apply_zero_time_eq_zero hξ
  have hξbad := ae_apply_bad_marks_eq_zero hξ hf hp
  have hLfin := ae_lintegral_Iic_lt_top hξ hf hp hi
  have hInt := Kallenberg.Internal.LevyProcesses.ae_integrableOn_Ioc hη
  filter_upwards [hξ0, hξbad, hLfin, hInt] with ω hzero_time hbad_marks hLfin_t hInt_t t
  let L : ℝ≥0∞ := ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω
  have hL_fin : L < ∞ := hLfin_t t
  let A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))) :=
    Set.Ioc 0 t ×ˢ Set.univ
  let B : Set (ℝ≥0 × E) := Set.Ioc 0 t ×ˢ Set.univ
  let C : Set (ℝ≥0 × E) := Set.Iic t ×ˢ Set.univ
  have hA_meas : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
  have hB_meas : MeasurableSet B := measurableSet_Ioc.prod MeasurableSet.univ
  have hGB : G ⁻¹' A = B := by
    ext q
    simp [G, jumpMap, A, B]
  have hηA : (η ω).restrict A = ((ξ ω).restrict B).map G := by
    change ((ξ ω).map G).restrict A = ((ξ ω).restrict B).map G
    rw [Measure.restrict_map hG hA_meas, hGB]
  have hInt_fixed : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ p.2.val) A (η ω) :=
    hInt_t t
  have hbad_ae : ∀ᵐ q ∂ξ ω, ¬ (f q.2 = 0 ∨ f q.2 = ∞) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hbad_marks] with q hq
    exact hq
  -- Pull the Bochner integral back along the jump map.
  have hInt_pull : ∫ p in A, p.2.val ∂η ω = ∫ q in B, (G q).2.val ∂ξ ω := by
    rw [hηA]
    exact integral_map (μ := (ξ ω).restrict B) (φ := G)
      (f := fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ p.2.val)
      hG.aemeasurable (JumpVector.measurable_val.comp measurable_snd).aestronglyMeasurable
  have hInt_congr : ∫ q in B, (G q).2.val ∂ξ ω =
      ∫ q in B, toEuclideanOne (f q.2).toReal ∂ξ ω := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hbad_ae] with q hq
    dsimp only [G, jumpMap]
    exact markMap_val_of_not_bad f hq
  have hInt_rep : ∫ p in A, p.2.val ∂η ω =
      ∫ q in B, toEuclideanOne (f q.2).toReal ∂ξ ω := hInt_pull.trans hInt_congr
  -- Integrability on the pullback.
  have hInt_GB : Integrable (fun q : ℝ≥0 × E ↦ (G q).2.val) ((ξ ω).restrict B) := by
    have h1 : Integrable (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ p.2.val)
        (((ξ ω).restrict B).map G) := by
      rw [← hηA]
      exact hInt_fixed
    have h2 := (integrable_map_measure (μ := (ξ ω).restrict B) (f := G)
      (g := fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ p.2.val)
      h1.aestronglyMeasurable hG.aemeasurable).mp h1
    simpa [Function.comp_def] using h2
  have hInt_vec : Integrable (fun q : ℝ≥0 × E ↦ toEuclideanOne (f q.2).toReal) ((ξ ω).restrict B) := by
    refine hInt_GB.congr ?_
    filter_upwards [ae_restrict_of_ae hbad_ae] with q hq
    dsimp only [G, jumpMap]
    exact markMap_val_of_not_bad f hq
  have hmeas_scalar : AEStronglyMeasurable (fun q : ℝ≥0 × E ↦ (f q.2).toReal) ((ξ ω).restrict B) :=
    (ENNReal.measurable_toReal.comp (hf.comp measurable_snd)).aestronglyMeasurable
  have hInt_norm : Integrable (fun q : ℝ≥0 × E ↦ ‖(f q.2).toReal‖) ((ξ ω).restrict B) := by
    have h1 := hInt_vec.norm
    refine h1.congr ?_
    filter_upwards with q
    rw [norm_toEuclideanOne]
  have hInt_scalar : Integrable (fun q : ℝ≥0 × E ↦ (f q.2).toReal) ((ξ ω).restrict B) :=
    (integrable_norm_iff hmeas_scalar).1 hInt_norm
  -- Evaluate the vector integral.
  have hint_eq_int : ∫ q in B, toEuclideanOne (f q.2).toReal ∂ξ ω =
      toEuclideanOne (∫ q in B, (f q.2).toReal ∂ξ ω) := by
    have h := ContinuousLinearMap.integral_comp_comm (L := realToEuclidean) hInt_scalar
    simpa [realToEuclidean] using h
  -- Identify the scalar integral with `L.toReal`.
  have hC_restrict : (ξ ω).restrict C = (ξ ω).restrict B := by
    rw [show C = Set.Iic t ×ˢ (Set.univ : Set E) from rfl, Iic_prod_eq_Ioc_prod_union t E]
    have hdisj : Disjoint B (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set E)) := by
      rw [Set.disjoint_left]
      rintro p ⟨hp1, -⟩ ⟨hp0, -⟩
      exact hp1.1.ne' hp0
    have hS_meas : MeasurableSet (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set E)) :=
      (measurableSet_singleton 0).prod MeasurableSet.univ
    rw [Measure.restrict_union hdisj hS_meas]
    have hS0 : (ξ ω).restrict (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set E)) = 0 :=
      Measure.restrict_eq_zero.2 hzero_time
    rw [hS0, add_zero]
  have hR_ofReal : ENNReal.ofReal (∫ q in B, (f q.2).toReal ∂ξ ω) = L := by
    have h_ofR := ofReal_integral_eq_lintegral_ofReal (μ := (ξ ω).restrict B) hInt_scalar
      (ae_of_all _ fun q => ENNReal.toReal_nonneg)
    rw [h_ofR]
    have h_eq_f : ∫⁻ q in B, ENNReal.ofReal ((f q.2).toReal) ∂ξ ω =
        ∫⁻ q in B, f q.2 ∂ξ ω := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hbad_ae] with q hq
      have hne : f q.2 ≠ ∞ := fun h => hq (Or.inr h)
      exact ENNReal.ofReal_toReal hne
    rw [h_eq_f]
    change ∫⁻ q in B, f q.2 ∂ξ ω = ∫⁻ q in C, f q.2 ∂ξ ω
    rw [hC_restrict]
  have hR_eq : ∫ q in B, (f q.2).toReal ∂ξ ω = L.toReal := by
    have hR_nonneg : 0 ≤ ∫ q in B, (f q.2).toReal ∂ξ ω :=
      integral_nonneg_of_ae (ae_of_all _ fun q => ENNReal.toReal_nonneg)
    rw [← ENNReal.toReal_ofReal hR_nonneg, hR_ofReal]
  have htoEuclid_L : toEuclideanOne L.toReal = ∫ p in A, p.2.val ∂η ω := by
    calc toEuclideanOne L.toReal
        = toEuclideanOne (∫ q in B, (f q.2).toReal ∂ξ ω) := by rw [hR_eq]
      _ = ∫ q in B, toEuclideanOne (f q.2).toReal ∂ξ ω := hint_eq_int.symm
      _ = ∫ p in A, p.2.val ∂η ω := hInt_rep.symm
  -- Combine the drift and the integral.
  have hct_fin : ((c : ℝ≥0∞) * (t : ℝ≥0)) < ∞ :=
    ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top
  have hsum_fin : ((c : ℝ≥0∞) * (t : ℝ≥0) + L) < ∞ :=
    ENNReal.add_lt_top.2 ⟨hct_fin, hL_fin⟩
  have hdrift : (t : ℝ) • T.drift = toEuclideanOne (((c : ℝ≥0∞) * (t : ℝ≥0)).toReal) := by
    change (t : ℝ) • toEuclideanOne (c : ℝ) = toEuclideanOne (((c : ℝ≥0∞) * (t : ℝ≥0)).toReal)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, mul_comm (c : ℝ) (t : ℝ),
      ← toEuclideanOne_mul_smul]
  change toEuclideanOne (((c : ℝ≥0∞) * (t : ℝ≥0) + L).toReal) =
    (t : ℝ) • T.drift + ∫ p in A, p.2.val ∂η ω
  rw [ENNReal.toReal_add hct_fin.ne hL_fin.ne, toEuclideanOne_add, ← hdrift, htoEuclid_L]

/-- The Euclidean embedding of `Y` has an orthant Lévy representation. -/
private lemma isOrthantLevyRepresentation_toEuclideanOne_Y
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E} [SigmaFinite μ]
    {ξ : Ω → Measure (ℝ≥0 × E)} (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod μ) P)
    {f : E → ℝ≥0∞} (hf : Measurable f) (hp : ∀ᵐ w ∂μ, 0 < f w ∧ f w < ∞)
    (hi : (∫⁻ w, min (f w) 1 ∂μ) < ∞) (c : ℝ≥0) :
    let Y : ℝ≥0 → Ω → ℝ :=
      fun t ω ↦ ((c : ℝ≥0∞) * t + ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω).toReal
    IsOrthantLevyRepresentation (fun t ω ↦ toEuclideanOne (Y t ω))
      (orthantPairOf μ f c hf hp hi) (jumpProcess ξ f) P := by
  have hη : IsPoissonProcess (jumpProcess ξ f)
      (levyIntensity (orthantPairOf μ f c hf hp hi).levy) P :=
    isPoissonProcess_jumpProcess hξ hf hp hi c
  exact
    { isPoissonProcess := hη
      integrable := Kallenberg.Internal.LevyProcesses.ae_integrableOn_Ioc hη
      ae_eq := ae_toEuclideanOne_Y_eq_representation hξ hf hp hi c }

/-- If the Euclidean embedding of a real process `Y` is a Lévy process, then so is `Y`. -/
private lemma isLevyProcess_of_toEuclideanOne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℝ≥0 → Ω → ℝ} (hX : IsLevyProcess (fun t ω ↦ toEuclideanOne (Y t ω)) P) :
    IsLevyProcess Y P := by
  have hg : Measurable (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hX.zero] with ω hω
    exact (toEuclideanOne_eq_zero_iff (Y 0 ω)).1 hω
  · intro s t h
    have hcomp := (hX.hasStationaryIncrements s t h).comp hg
    simpa [Function.comp_def, toEuclideanOne_sub, toEuclideanOne_apply] using hcomp
  · have hmap := hX.hasIndepIncrements.map (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
    have hfun : (fun t ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (toEuclideanOne (Y t ω))) = Y := by
      funext t ω
      simpa [EuclideanSpace.coe_proj] using toEuclideanOne_apply (Y t ω)
    rwa [hfun] at hmap
  · intro t
    have hXt := hX.tendstoInMeasure t
    rw [tendstoInMeasure_iff_norm] at hXt ⊢
    intro ε hε
    refine (hXt ε hε).congr' ?_
    filter_upwards with s
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [toEuclideanOne_sub, norm_toEuclideanOne]

/-! ### The public theorem -/

/-- [kallenberg2021], Theorem 16.3 (ii), finite positive Poisson jump sums: for a Poisson process
`ξ` on `ℝ≥0 × E` with intensity `lebesgueNNReal.prod μ`, a measurable function `f : E → ℝ≥0∞` that
is positive and finite `μ`-almost everywhere with `∫⁻ min (f w) 1 ∂μ < ∞`, and a drift `c ≥ 0`, the
process `Y t = (c t + ∫⁻_{[0, t] × E} f ∂ξ).toReal` is a subordinator whose paths are almost surely
nondecreasing and right-continuous, and whose law at time `1` has nonnegative characteristics
`(c, μ.map (fun w ↦ (f w).toReal))`. -/
theorem finite_jumps {Ω : Type*} {E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure E} [SigmaFinite μ]
    {ξ : Ω → Measure (ℝ≥0 × E)} (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod μ) P)
    {f : E → ℝ≥0∞} (hf : Measurable f) (hp : ∀ᵐ w ∂μ, 0 < f w ∧ f w < ∞)
    (hi : (∫⁻ w, min (f w) 1 ∂μ) < ∞) (c : ℝ≥0) :
    let Y := fun (t : ℝ≥0) (ω : Ω) ↦ ((c : ℝ≥0∞) * t + ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω).toReal
    IsSubordinator Y P ∧
      (∀ᵐ ω ∂P, Monotone (fun t ↦ Y t ω) ∧ IsRightContinuous (fun t ↦ Y t ω) ∧
        ∀ t : ℝ≥0, ENNReal.ofReal (Y t ω) = (c : ℝ≥0∞) * t + ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω) ∧
      HasNonnegCharacteristics (P.map (Y 1)) c (μ.map fun w ↦ (f w).toReal) := by
  let T := orthantPairOf μ f c hf hp hi
  let Y : ℝ≥0 → Ω → ℝ :=
    fun t ω ↦ ((c : ℝ≥0∞) * t + ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω).toReal
  let η := jumpProcess ξ f
  have hrep : IsOrthantLevyRepresentation (fun t ω ↦ toEuclideanOne (Y t ω)) T η P :=
    isOrthantLevyRepresentation_toEuclideanOne_Y hξ hf hp hi c
  have hX : IsLevyProcess (fun t ω ↦ toEuclideanOne (Y t ω)) P :=
    Kallenberg.Internal.LevyProcesses.isLevyProcess_of_isOrthantLevyRepresentation hrep
  have hY : IsLevyProcess Y P := isLevyProcess_of_toEuclideanOne hX
  have hsub : IsSubordinator Y P :=
    ⟨hY, fun t => ae_of_all _ fun ω => ENNReal.toReal_nonneg⟩
  have hcad_ae : ∀ᵐ ω ∂P, IsCadlag (fun t ↦ toEuclideanOne (Y t ω)) :=
    (Kallenberg.Internal.LevyProcesses.ae_isCadlag_and_eq_jumpMeasure_of_isOrthantLevyRepresentation hrep).1
  have hLfin := ae_lintegral_Iic_lt_top hξ hf hp hi
  have hsecond : ∀ᵐ ω ∂P, Monotone (fun t ↦ Y t ω) ∧ IsRightContinuous (fun t ↦ Y t ω) ∧
      ∀ t : ℝ≥0, ENNReal.ofReal (Y t ω) = (c : ℝ≥0∞) * t + ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω := by
    filter_upwards [hcad_ae, hLfin] with ω hcad hLfinω
    have hright : IsRightContinuous (fun t : ℝ≥0 ↦ Y t ω) := by
      have hg : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
      have hcomp : (fun t : ℝ≥0 ↦ Y t ω) =
          (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) ∘
            (fun t : ℝ≥0 ↦ toEuclideanOne (Y t ω)) := by
        funext t
        simp [toEuclideanOne_apply]
      rw [hcomp]
      exact hcad.isRightContinuous.continuous_comp hg
    have hmono : Monotone (fun t : ℝ≥0 ↦ Y t ω) := by
      intro s t hst
      have hL_le : ∫⁻ p in Set.Iic s ×ˢ Set.univ, f p.2 ∂ξ ω ≤
          ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω :=
        lintegral_mono_set (Set.prod_mono (Set.Iic_subset_Iic.2 hst) (Set.Subset.refl _))
      have hct_le : (c : ℝ≥0∞) * (s : ℝ≥0) ≤ (c : ℝ≥0∞) * (t : ℝ≥0) :=
        mul_le_mul_of_nonneg_left (ENNReal.coe_le_coe.2 hst) bot_le
      have hle : (c : ℝ≥0∞) * (s : ℝ≥0) + ∫⁻ p in Set.Iic s ×ˢ Set.univ, f p.2 ∂ξ ω ≤
          (c : ℝ≥0∞) * (t : ℝ≥0) + ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω :=
        add_le_add hct_le hL_le
      have hfin_t : ((c : ℝ≥0∞) * (t : ℝ≥0) +
          ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω) < ∞ :=
        ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top, hLfinω t⟩
      exact ENNReal.toReal_mono hfin_t.ne hle
    refine ⟨hmono, hright, fun t => ?_⟩
    have hct_fin : ((c : ℝ≥0∞) * (t : ℝ≥0)) < ∞ :=
      ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top
    have hsum_fin : ((c : ℝ≥0∞) * (t : ℝ≥0) +
        ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω) < ∞ :=
      ENNReal.add_lt_top.2 ⟨hct_fin, hLfinω t⟩
    exact ENNReal.ofReal_toReal hsum_fin.ne
  have hcharX : HasOrthantCharacteristics (P.map fun ω ↦ toEuclideanOne (Y 1 ω)) T :=
    Kallenberg.Internal.LevyProcesses.hasOrthantCharacteristics_of_isOrthantLevyRepresentation hrep
  have hY1_meas : Measurable (Y 1) := by
    let A1 : Set (ℝ≥0 × E) := Set.Iic (1 : ℝ≥0) ×ˢ Set.univ
    have hA1 : MeasurableSet A1 := measurableSet_Iic.prod MeasurableSet.univ
    have hI_meas : Measurable fun ν : Measure (ℝ≥0 × E) ↦ ∫⁻ p in A1, f p.2 ∂ν := by
      have h := Measure.measurable_lintegral (show Measurable fun p : ℝ≥0 × E ↦
        A1.indicator (fun p : ℝ≥0 × E ↦ f p.2) p from
        (hf.comp measurable_snd).indicator hA1)
      simpa [lintegral_indicator hA1] using h
    have hsum_meas : Measurable fun ω : Ω ↦
        (c : ℝ≥0∞) * (1 : ℝ≥0) + ∫⁻ p in A1, f p.2 ∂ξ ω :=
      measurable_const.add (hI_meas.comp hξ.measurable)
    exact ENNReal.measurable_toReal.comp hsum_meas
  have hcharY : HasOrthantCharacteristics ((P.map (Y 1)).map toEuclideanOne) T := by
    rw [Measure.map_map measurable_toEuclideanOne hY1_meas]
    exact hcharX
  have hchar : HasNonnegCharacteristics (P.map (Y 1)) c (μ.map fun w ↦ (f w).toReal) := by
    refine ⟨T, rfl, ?_, hcharY⟩
    exact (Measure.map_map measurable_toEuclideanOne (ENNReal.measurable_toReal.comp hf)).symm
  change IsSubordinator Y P ∧
    (∀ᵐ ω ∂P, Monotone (fun t ↦ Y t ω) ∧ IsRightContinuous (fun t ↦ Y t ω) ∧
      ∀ t : ℝ≥0, ENNReal.ofReal (Y t ω) = (c : ℝ≥0∞) * t + ∫⁻ p in Set.Iic t ×ˢ Set.univ, f p.2 ∂ξ ω) ∧
    HasNonnegCharacteristics (P.map (Y 1)) c (μ.map fun w ↦ (f w).toReal)
  exact ⟨hsub, hsecond, hchar⟩

end Kallenberg.Internal.LocalTime.PoissonLengths
