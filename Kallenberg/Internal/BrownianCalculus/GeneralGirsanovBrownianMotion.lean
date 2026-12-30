/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.GirsanovBrownianMotion
public import Kallenberg.Internal.BrownianCalculus.GeneralGirsanovSemimartingales
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Integration

/-! # Auxiliary results: the transform of a Brownian motion is a Brownian motion, no completeness

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Girsanov`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.StochasticCalculus
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

local instance girsanovAuxProbabilityMeasureCompletion {Ω : Type*} {m : MeasurableSpace Ω}
    (Q : Measure Ω) [IsProbabilityMeasure Q] : IsProbabilityMeasure Q.completion :=
  ⟨(Measure.completion_apply Q Set.univ).trans measure_univ⟩

local instance girsanovAuxRightContinuousCompleted {Ω : Type*} {m : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] :
    (𝓕.completed Q).IsRightContinuous :=
  (isRightContinuous_and_isCompleteFor_completed (Q := Q) (𝓕 := 𝓕)).1

section CoordinateIncrements

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The coordinates of a process with independent future increments have independent future
increments. -/
private lemma hasIndepFutureIncrements_coord {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : HasIndepFutureIncrements B 𝓕 P) (i : Fin d) :
    HasIndepFutureIncrements (fun t ω ↦ B t ω i) 𝓕 P where
  adapted t := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hB.adapted t)
    simpa only [Function.comp_def, PiLp.proj_apply] using h
  indep s := by
    let Φ : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → (ℝ≥0 → ℝ) := fun y t ↦ y t i
    have hΦ : Measurable Φ := by
      refine measurable_pi_iff.mpr fun t ↦ ?_
      have hcoord : Measurable (fun y : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ y t) :=
        measurable_pi_apply t
      have h := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hcoord
      simpa only [Φ, Function.comp_def, PiLp.proj_apply] using h
    have hcomp : (fun ω (t : ℝ≥0) ↦ B (s + t) ω i - B s ω i) =
        Φ ∘ (fun ω (t : ℝ≥0) ↦ B (s + t) ω - B s ω) := by
      funext ω t
      simp [Φ]
    have hle : MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ B (s + t) ω i - B s ω i) inferInstance ≤
        MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ B (s + t) ω - B s ω) inferInstance := by
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hΦ.comap_le
    exact indep_of_indep_of_le_left (hB.indep s) hle

/-- A single coordinate increment is independent of the past. -/
private lemma indep_sub_coord_of_hasIndepFutureIncrements {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : HasIndepFutureIncrements B 𝓕 P)
    {s t : ℝ≥0} (hst : s ≤ t) (i : Fin d) :
    Indep (MeasurableSpace.comap (fun ω ↦ B t ω i - B s ω i) inferInstance) (𝓕 s) P := by
  let Φ : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → ℝ := fun y ↦ y (t - s) i
  have hΦ : Measurable Φ := by
    have hcoord : Measurable (fun y : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ y (t - s)) :=
      measurable_pi_apply (t - s)
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hcoord
    simpa only [Φ, Function.comp_def, PiLp.proj_apply] using h
  have hsub : s + (t - s) = t := add_tsub_cancel_of_le hst
  have hcomp : (fun ω ↦ B t ω i - B s ω i) =
      Φ ∘ (fun ω (u : ℝ≥0) ↦ B (s + u) ω - B s ω) := by
    funext ω
    simp [Φ, hsub]
  have hle : MeasurableSpace.comap (fun ω ↦ B t ω i - B s ω i) inferInstance ≤
      MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ B (s + u) ω - B s ω) inferInstance := by
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hΦ.comap_le
  exact indep_of_indep_of_le_left (hB.indep s) hle

/-- A pair of coordinate increments is independent of the past. -/
private lemma indep_sub_pair_of_hasIndepFutureIncrements {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : HasIndepFutureIncrements B 𝓕 P)
    {s t : ℝ≥0} (hst : s ≤ t) (i j : Fin d) :
    Indep (MeasurableSpace.comap (fun ω ↦ (B t ω i - B s ω i, B t ω j - B s ω j)) inferInstance)
      (𝓕 s) P := by
  let Φ : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → ℝ × ℝ := fun y ↦ (y (t - s) i, y (t - s) j)
  have hΦ : Measurable Φ := by
    have hcoord : Measurable (fun y : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ y (t - s)) :=
      measurable_pi_apply (t - s)
    have hi : Measurable (fun y : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ y (t - s) i) := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hcoord
      simpa only [Function.comp_def, PiLp.proj_apply] using h
    have hj : Measurable (fun y : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ y (t - s) j) := by
      have h := (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hcoord
      simpa only [Function.comp_def, PiLp.proj_apply] using h
    simpa [Φ] using hi.prodMk hj
  have hsub : s + (t - s) = t := add_tsub_cancel_of_le hst
  have hcomp : (fun ω ↦ (B t ω i - B s ω i, B t ω j - B s ω j)) =
      Φ ∘ (fun ω (u : ℝ≥0) ↦ B (s + u) ω - B s ω) := by
    funext ω
    simp [Φ, hsub]
  have hle : MeasurableSpace.comap (fun ω ↦ (B t ω i - B s ω i, B t ω j - B s ω j)) inferInstance ≤
      MeasurableSpace.comap (fun ω (u : ℝ≥0) ↦ B (s + u) ω - B s ω) inferInstance := by
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hΦ.comap_le
  exact indep_of_indep_of_le_left (hB.indep s) hle

end CoordinateIncrements

section ConditionalExpectationZeros

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- A centered variable independent of `𝓕 s` has conditional expectation `0`. -/
private lemma condExp_eq_zero_of_indep_of_integral_zero {X : Ω → ℝ} {s : ℝ≥0}
    (hXm : Measurable[m] X)
    (hX : Indep (MeasurableSpace.comap X inferInstance) (𝓕 s) P)
    (hInt : ∫ ω, X ω ∂P = 0) :
    condExp (𝓕 s) P X =ᵐ[P] fun _ ↦ 0 := by
  have hsm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] X :=
    (comap_measurable X).stronglyMeasurable
  have h := condExp_indep_eq (μ := P) (m₁ := MeasurableSpace.comap X inferInstance)
    (m₂ := 𝓕 s) (m := m) (f := X) hXm.comap_le (𝓕.le s) hsm hX
  filter_upwards [h] with ω hω
  rw [hω, hInt]

/-- A product of two jointly centered variables whose pair is independent of `𝓕 s` has conditional
expectation `0`. -/
private lemma condExp_mul_eq_zero_of_indep_pair {X Y : Ω → ℝ} {s : ℝ≥0}
    (hXm : Measurable[m] X) (hYm : Measurable[m] Y)
    (hXY : Indep (MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance) (𝓕 s) P)
    (hInt : ∫ ω, X ω * Y ω ∂P = 0) :
    condExp (𝓕 s) P (fun ω ↦ X ω * Y ω) =ᵐ[P] fun _ ↦ 0 := by
  let mpair := MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance
  have hpair : Measurable[m] (fun ω ↦ (X ω, Y ω)) := hXm.prodMk hYm
  have hfm : StronglyMeasurable[mpair] (fun ω ↦ X ω * Y ω) := by
    have hpair_meas : Measurable[mpair] (fun ω ↦ (X ω, Y ω)) := comap_measurable _
    have hprod : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2) := measurable_fst.mul measurable_snd
    have hcomp : (fun ω ↦ X ω * Y ω) = (fun p : ℝ × ℝ ↦ p.1 * p.2) ∘ (fun ω ↦ (X ω, Y ω)) := rfl
    rw [hcomp]
    exact (hprod.comp hpair_meas).stronglyMeasurable
  have h := condExp_indep_eq (μ := P) (m₁ := mpair) (m₂ := 𝓕 s) (m := m)
    (f := fun ω ↦ X ω * Y ω) hpair.comap_le (𝓕.le s) hfm hXY
  filter_upwards [h] with ω hω
  rw [hω, hInt]

end ConditionalExpectationZeros

section ProductMartingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- For two distinct coordinates of a filtration Brownian vector, their product is a martingale. -/
private lemma martingale_mul_of_brownian_coords {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsFiltrationBrownianVec 𝓕 P B)
    {i j : Fin d} (hij : i ≠ j) :
    Martingale (fun t ω ↦ B t ω i * B t ω j) 𝓕 P := by
  have hBi : IsBrownianReal (fun t ω ↦ B t ω i) P := hB.isBrownianVec.isBrownianReal i
  have hBj : IsBrownianReal (fun t ω ↦ B t ω j) P := hB.isBrownianVec.isBrownianReal j
  have hcoord (k : Fin d) (t : ℝ≥0) : Measurable[𝓕 t] (fun ω ↦ B t ω k) := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp
      (hB.hasIndepFutureIncrements.adapted t)
    simpa only [Function.comp_def, PiLp.proj_apply] using h
  have hBm (k : Fin d) (t : ℝ≥0) : Measurable fun ω ↦ B t ω k :=
    (hcoord k t).mono (𝓕.le t) le_rfl
  have hmem_i (t : ℝ≥0) : MemLp (fun ω ↦ B t ω i) 2 P :=
    (hBi.hasLaw_eval t).memLp (memLp_id_gaussianReal' (μ := 0) (v := t) 2 (by norm_num))
  have hmem_j (t : ℝ≥0) : MemLp (fun ω ↦ B t ω j) 2 P :=
    (hBj.hasLaw_eval t).memLp (memLp_id_gaussianReal' (μ := 0) (v := t) 2 (by norm_num))
  refine ⟨fun t ↦ ((hcoord i t).mul (hcoord j t)).stronglyMeasurable, fun s t hst ↦ ?_⟩
  change condExp (𝓕 s) P (fun ω ↦ B t ω i * B t ω j) =ᵐ[P] fun ω ↦ B s ω i * B s ω j
  let Di : Ω → ℝ := fun ω ↦ B t ω i - B s ω i
  let Dj : Ω → ℝ := fun ω ↦ B t ω j - B s ω j
  have hDi_mem : MemLp Di 2 P := (hmem_i t).sub (hmem_i s)
  have hDj_mem : MemLp Dj 2 P := (hmem_j t).sub (hmem_j s)
  have hDi_int : Integrable Di P := hDi_mem.integrable (by norm_num)
  have hDj_int : Integrable Dj P := hDj_mem.integrable (by norm_num)
  have hDi_meas : Measurable Di := (hBm i t).sub (hBm i s)
  have hDj_meas : Measurable Dj := (hBm j t).sub (hBm j s)
  have hDi_integral : ∫ ω, Di ω ∂P = 0 := by
    dsimp [Di]
    rw [integral_sub (hBi.integrable_eval t) (hBi.integrable_eval s),
      hBi.integral_eval t, hBi.integral_eval s, sub_self]
  have hDj_integral : ∫ ω, Dj ω ∂P = 0 := by
    dsimp [Dj]
    rw [integral_sub (hBj.integrable_eval t) (hBj.integrable_eval s),
      hBj.integral_eval t, hBj.integral_eval s, sub_self]
  -- the four pieces of the product decomposition
  let Ns : Ω → ℝ := fun ω ↦ B s ω i * B s ω j
  let P1 : Ω → ℝ := fun ω ↦ Di ω * Dj ω
  let P2 : Ω → ℝ := fun ω ↦ B s ω i * Dj ω
  let P3 : Ω → ℝ := fun ω ↦ B s ω j * Di ω
  have hNs_sm : StronglyMeasurable[𝓕 s] Ns := ((hcoord i s).mul (hcoord j s)).stronglyMeasurable
  have hNs_int : Integrable Ns P := MemLp.integrable_mul (hmem_i s) (hmem_j s)
  have hNs_cond : condExp (𝓕 s) P Ns =ᵐ[P] Ns :=
    EventuallyEq.of_eq (l := ae P) (condExp_of_stronglyMeasurable (𝓕.le s) hNs_sm hNs_int)
  have hP1_int : Integrable P1 P := MemLp.integrable_mul hDi_mem hDj_mem
  have hP2_int : Integrable P2 P := MemLp.integrable_mul (hmem_i s) hDj_mem
  have hP3_int : Integrable P3 P := MemLp.integrable_mul (hmem_j s) hDi_mem
  -- conditional expectations of the increments
  have hDj_indep : Indep (MeasurableSpace.comap Dj inferInstance) (𝓕 s) P :=
    indep_sub_coord_of_hasIndepFutureIncrements hB.hasIndepFutureIncrements hst j
  have hDi_indep : Indep (MeasurableSpace.comap Di inferInstance) (𝓕 s) P :=
    indep_sub_coord_of_hasIndepFutureIncrements hB.hasIndepFutureIncrements hst i
  have hDj_cond : condExp (𝓕 s) P Dj =ᵐ[P] fun _ ↦ 0 :=
    condExp_eq_zero_of_indep_of_integral_zero hDj_meas hDj_indep hDj_integral
  have hDi_cond : condExp (𝓕 s) P Di =ᵐ[P] fun _ ↦ 0 :=
    condExp_eq_zero_of_indep_of_integral_zero hDi_meas hDi_indep hDi_integral
  -- the product increment
  have hIndepCoord : (fun ω (u : ℝ≥0) ↦ B u ω i) ⟂ᵢ[P] (fun ω (u : ℝ≥0) ↦ B u ω j) :=
    hB.isBrownianVec.iIndepFun.indepFun hij
  have hIndepDiDj : Di ⟂ᵢ[P] Dj := by
    have hπt : Measurable (fun x : ℝ≥0 → ℝ ↦ x t) := measurable_pi_apply t
    have hπs : Measurable (fun x : ℝ≥0 → ℝ ↦ x s) := measurable_pi_apply s
    have hcomp := hIndepCoord.comp
      (φ := fun x : ℝ≥0 → ℝ ↦ x t - x s)
      (ψ := fun y : ℝ≥0 → ℝ ↦ y t - y s)
      (hπt.sub hπs) (hπt.sub hπs)
    have h1 : (fun x : ℝ≥0 → ℝ ↦ x t - x s) ∘ (fun ω (u : ℝ≥0) ↦ B u ω i) = Di := by
      funext ω
      simp [Di]
    have h2 : (fun y : ℝ≥0 → ℝ ↦ y t - y s) ∘ (fun ω (u : ℝ≥0) ↦ B u ω j) = Dj := by
      funext ω
      simp [Dj]
    rw [h1, h2] at hcomp
    exact hcomp
  have hP1_integral : ∫ ω, Di ω * Dj ω ∂P = 0 := by
    rw [IndepFun.integral_fun_mul_eq_mul_integral hIndepDiDj
      hDi_mem.aestronglyMeasurable hDj_mem.aestronglyMeasurable]
    rw [hDi_integral, hDj_integral, mul_zero]
  have hP1_cond : condExp (𝓕 s) P P1 =ᵐ[P] fun _ ↦ 0 := by
    have hIndepPair : Indep (MeasurableSpace.comap (fun ω ↦ (Di ω, Dj ω)) inferInstance) (𝓕 s) P :=
      indep_sub_pair_of_hasIndepFutureIncrements hB.hasIndepFutureIncrements hst i j
    exact condExp_mul_eq_zero_of_indep_pair hDi_meas hDj_meas hIndepPair hP1_integral
  -- the cross terms
  have hP2_cond : condExp (𝓕 s) P P2 =ᵐ[P] fun _ ↦ 0 := by
    have hcross_int : Integrable (fun ω ↦ B s ω i * Dj ω) P := hP2_int
    have hcross_mul : Integrable ((fun ω ↦ B s ω i) * Dj) P := by
      refine hcross_int.congr ?_
      filter_upwards with ω
      rw [Pi.mul_apply]
    have hfg_eq : P2 = ((fun ω ↦ B s ω i) * Dj) := by
      funext ω
      rw [Pi.mul_apply]
    have hcross := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := 𝓕 s)
      (f := fun ω ↦ B s ω i) (g := Dj) ((hcoord i s).stronglyMeasurable) hcross_mul hDj_int
    rw [hfg_eq]
    filter_upwards [hcross, hDj_cond] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, mul_zero]
  have hP3_cond : condExp (𝓕 s) P P3 =ᵐ[P] fun _ ↦ 0 := by
    have hcross_int : Integrable (fun ω ↦ B s ω j * Di ω) P := hP3_int
    have hcross_mul : Integrable ((fun ω ↦ B s ω j) * Di) P := by
      refine hcross_int.congr ?_
      filter_upwards with ω
      rw [Pi.mul_apply]
    have hfg_eq : P3 = ((fun ω ↦ B s ω j) * Di) := by
      funext ω
      rw [Pi.mul_apply]
    have hcross := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := 𝓕 s)
      (f := fun ω ↦ B s ω j) (g := Di) ((hcoord j s).stronglyMeasurable) hcross_mul hDi_int
    rw [hfg_eq]
    filter_upwards [hcross, hDi_cond] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, mul_zero]
  -- assemble
  have hP23_int : Integrable (P2 + P3) P := hP2_int.add hP3_int
  have hP123_int : Integrable (P1 + (P2 + P3)) P := hP1_int.add hP23_int
  have hdec : (fun ω ↦ B t ω i * B t ω j) = Ns + (P1 + (P2 + P3)) := by
    funext ω
    simp only [Pi.add_apply]
    dsimp [Ns, P1, P2, P3, Di, Dj]
    ring
  rw [hdec]
  have hadd23 : condExp (𝓕 s) P (P2 + P3) =ᵐ[P] fun _ ↦ 0 := by
    have h := condExp_add hP2_int hP3_int (𝓕 s) (μ := P)
    filter_upwards [h, hP2_cond, hP3_cond] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, add_zero]
  have hadd123 : condExp (𝓕 s) P (P1 + (P2 + P3)) =ᵐ[P] fun _ ↦ 0 := by
    have h := condExp_add hP1_int hP23_int (𝓕 s) (μ := P)
    filter_upwards [h, hP1_cond, hadd23] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, add_zero]
  have haddall := condExp_add hNs_int hP123_int (𝓕 s) (μ := P)
  filter_upwards [haddall, hNs_cond, hadd123] with ω h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, add_zero]

end ProductMartingale

section Target

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], after Proposition 19.21, with no completeness: `Z`, the `𝓕`-Brownian motion
`B` for `P` and the covariations `C i = [B^i, Z]` are continuous, and the `C i` have locally finite
variation, for every `ω`. Then `B̃` is an `𝓕`-Brownian motion for `Q`, on the whole of `[0, ∞)`.
This covers a Brownian motion with constant drift: for `Z_t = exp (b · B_t - |b|² t / 2)`,
`B̃_t = B_t - b t`. -/
theorem isFiltrationBrownianVec_girsanovTransform_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z) (hZc : ∀ ω, Continuous fun t ↦ Z t ω) {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsFiltrationBrownianVec 𝓕 P B) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    {C : Fin d → ℝ≥0 → Ω → ℝ} (hC : ∀ i, IsCovariation 𝓕 P (fun t ω ↦ B t ω i) Z (C i)) (hCc : ∀ i ω, Continuous fun t ↦ C i t ω)
    (hCv : ∀ i ω, LocallyBoundedVariationOn (fun t ↦ C i t ω) Set.univ) :
    IsFiltrationBrownianVec 𝓕 Q fun t ω ↦ WithLp.toLp 2 fun i ↦ girsanovTransform (fun t ω ↦ B t ω i) Z (C i) t ω := by
  let Bi : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω ↦ B t ω i
  let Bt : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω ↦ girsanovTransform (Bi i) Z (C i) t ω
  let J : Fin d → ℝ≥0 → Ω → ℝ := fun i ↦ finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) (C i)
  let Btilde : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ WithLp.toLp 2 fun i ↦ Bt i t ω
  change IsFiltrationBrownianVec 𝓕 Q Btilde
  -- coordinates and their quadratic variations for `P`
  have hBi_fbr (i : Fin d) : IsFiltrationBrownianReal 𝓕 P (Bi i) :=
    ⟨hB.isBrownianVec.isBrownianReal i, hasIndepFutureIncrements_coord hB.hasIndepFutureIncrements i⟩
  have hCovDiag (i : Fin d) : IsContinuousLocalMartingale 𝓕 P (Bi i) ∧
      IsCovariation 𝓕 P (Bi i) (Bi i) (fun t _ ↦ (t : ℝ)) :=
    isCovariation_brownian (hBi_fbr i).isBrownianReal (hBi_fbr i).hasIndepFutureIncrements
  have hBi_clm (i : Fin d) : IsContinuousLocalMartingale 𝓕 P (Bi i) := (hCovDiag i).1
  have hCad (i : Fin d) : StronglyAdapted 𝓕 (C i) :=
    stronglyAdapted_of_isCovariation (hBi_clm i).stronglyAdapted hZ.stronglyAdapted (hC i)
  have hC_ad (i : Fin d) : Adapted 𝓕 (C i) := (hCad i).adapted
  have hBi_cont (i : Fin d) (ω : Ω) : Continuous fun t ↦ Bi i t ω := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hBc ω)
    simpa only [Bi, Function.comp_def, PiLp.proj_apply] using h
  -- cross covariations for `P`
  have hCovP (i j : Fin d) : IsCovariation 𝓕 P (Bi i) (Bi j)
      (fun t _ ↦ if i = j then (t : ℝ) else 0) := by
    by_cases hij : i = j
    · subst hij
      simpa using (hCovDiag i).2
    · have hprod : IsLocalMartingale 𝓕 P (fun t ω ↦ Bi i t ω * Bi j t ω) :=
        isLocalMartingale_of_martingale (martingale_mul_of_brownian_coords hB hij)
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact ae_of_all P (fun _ ↦ by simp [hij]; exact continuous_const)
      · exact ae_of_all P (fun _ ↦ by simp [hij])
      · exact .of_forall fun _ ↦ by
          simp only [hij, ite_false]
          exact locallyBoundedVariationOn_zero (α := ℝ≥0) (s := Set.univ)
      · simpa [hij] using hprod
  -- the drift process `J i = Z⁻¹ · C i` and its properties
  have hV : IsStronglyProgressive 𝓕 fun s ω ↦ (Z s ω)⁻¹ := fun t ↦
    ((hZ.stronglyAdapted.isStronglyProgressive_of_continuous hZc) t).measurable.inv.stronglyMeasurable
  have hJ_ad (i : Fin d) : Adapted 𝓕 (J i) :=
    Kallenberg.Internal.Semimartingales.adapted_finiteVariationIntegral_of_isCadlag
      (fun t ↦ (hCad i t).measurable) (fun ω ↦ (hCc i ω).isRightContinuous) (hCv i) hV
  have hfinQ (i : Fin d) : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, ‖(Z s ω)⁻¹‖ₑ ∂pathVariationMeasure (fun s ↦ C i s ω) < ∞ :=
    ae_forall_lintegral_inv_lt_top_of_isLocalDensity_of_continuous hZ hZc (hC_ad i) (hCc i)
      (.of_forall (hCv i))
  have hJ_contQ (i : Fin d) : ∀ᵐ ω ∂Q, Continuous fun t ↦ J i t ω := by
    filter_upwards [hfinQ i] with ω hω
    exact continuous_pathIntegral (hCv i ω) (hCc i ω) fun t ↦
      integrableOn_of_lintegral_lt_top (hZc ω).measurable.inv (hω t)
  have hJ_lbvQ (i : Fin d) : HasLocallyFiniteVariation Q (J i) := by
    filter_upwards [hfinQ i] with ω hω
    exact locallyBoundedVariationOn_pathIntegral (hCv i ω) (hCc i ω).isRightContinuous fun t ↦
      integrableOn_of_lintegral_lt_top (hZc ω).measurable.inv (hω t)
  -- transformed coordinates are continuous local martingales for `Q`
  have hBt_clmQ (i : Fin d) : IsContinuousLocalMartingale 𝓕 Q (Bt i) :=
    isContinuousLocalMartingale_girsanovTransform_of_continuous hZ hZc
      (hBi_clm i).toIsLocalMartingale (hBi_cont i) (hC i) (hCc i) (hCv i)
  have hBt_sad (i : Fin d) : StronglyAdapted 𝓕 (Bt i) :=
    stronglyAdapted_girsanovTransform (hBi_clm i).stronglyAdapted hZ.stronglyAdapted hZc
      (hCad i) (hCc i) (hCv i)
  -- decompositions for `Q`
  have hBi_decP (i : Fin d) : IsContinuousSemimartingaleDecomposition 𝓕 P (Bi i) (Bi i) 0 := by
    refine
      { adapted := (hBi_clm i).stronglyAdapted.adapted
        isContinuousLocalMartingale := hBi_clm i
        adapted_variation := adapted_const 𝓕 (0 : ℝ)
        continuous_variation := .of_forall fun _ ↦ continuous_const
        zero_variation := .of_forall fun _ ↦ rfl
        hasLocallyFiniteVariation := .of_forall fun _ ↦
          locallyBoundedVariationOn_zero (α := ℝ≥0) (s := Set.univ)
        indistinguishable := .of_forall fun _ _ ↦ by simp }
  have hBi_decQ (i : Fin d) : IsContinuousSemimartingaleDecomposition 𝓕 Q (Bi i) (Bt i) (J i) := by
    refine
      { adapted := (hBi_clm i).stronglyAdapted.adapted
        isContinuousLocalMartingale := hBt_clmQ i
        adapted_variation := hJ_ad i
        continuous_variation := hJ_contQ i
        zero_variation := .of_forall fun ω ↦ pathIntegral_zero_time _ _
        hasLocallyFiniteVariation := hJ_lbvQ i
        indistinguishable := .of_forall fun ω t ↦ ?_ }
    simp only [J, Bt, Bi, girsanovTransform]
    ring
  -- completed filtration for `Q`
  have hcomp := isRightContinuous_and_isCompleteFor_completed (Q := Q) (𝓕 := 𝓕)
  have hcompG : (𝓕.completed Q).IsCompleteFor Q.completion := hcomp.2
  have hBt_clmG (i : Fin d) : IsContinuousLocalMartingale (𝓕.completed Q) Q.completion (Bt i) :=
    isContinuousLocalMartingale_completed (Q := Q) (𝓕 := 𝓕) (hBt_clmQ i)
  have hBtilde_clmG : IsContinuousLocalMartingale (𝓕.completed Q) Q.completion Btilde :=
    (isContinuousLocalMartingale_euclidean_iff hcompG).2 hBt_clmG
  have hBi_decG (i : Fin d) :
      IsContinuousSemimartingaleDecomposition (𝓕.completed Q) Q.completion (Bi i) (Bt i) (J i) :=
    isContinuousSemimartingaleDecomposition_completed (Q := Q) (hBi_decQ i)
  -- covariations for `Q`
  have hcovG (i j : Fin d) : IsCovariation (𝓕.completed Q) Q.completion (Bt i) (Bt j)
      (fun t _ ↦ if i = j then (t : ℝ) else 0) := by
    let Cij : ℝ≥0 → Ω → ℝ := fun t _ ↦ if i = j then (t : ℝ) else 0
    have hsemP : IsSemimartingaleCovariation 𝓕 P (Bi i) (Bi j) Cij :=
      ⟨Bi i, 0, Bi j, 0, hBi_decP i, hBi_decP j, hCovP i j⟩
    have hCij_cont : ∀ ω, Continuous fun t ↦ Cij t ω := by
      intro ω
      by_cases hij : i = j
      · simp only [Cij, hij, ite_true]
        exact NNReal.continuous_coe
      · simp only [Cij, hij, ite_false]
        exact continuous_const
    have hsemG : IsSemimartingaleCovariation (𝓕.completed Q) Q.completion (Bi i) (Bi j) Cij :=
      (isSemimartingaleCovariation_completed_iff_indistinguishable_of_continuous hZ hZc
        (hBi_cont i) (hBi_cont j) hsemP hCij_cont Cij).2 (Indistinguishable.refl Q Cij)
    exact (isSemimartingaleCovariation_iff hcompG (hBi_decG i) (hBi_decG j) Cij).1 hsemG
  -- initial value at `0`
  have hB0P : ∀ᵐ ω ∂P, B 0 ω = 0 := by
    filter_upwards [ae_all_iff.2 fun i ↦
      (hB.isBrownianVec.isBrownianReal i).eval_zero_ae_eq_zero] with ω hω
    exact PiLp.ext fun i ↦ hω i
  have hB0E : MeasurableSet[𝓕 0] {ω | B 0 ω = 0} :=
    (hB.hasIndepFutureIncrements.adapted 0) (measurableSet_singleton 0)
  have hQ0 : ∀ᵐ ω ∂Q, B 0 ω = 0 := by
    rw [ae_iff]
    exact hZ.absolutelyContinuous_on (t := 0) hB0E.compl (ae_iff.mp hB0P)
  have hBt0Q : ∀ᵐ ω ∂Q, ∀ i, Bt i 0 ω = 0 := by
    filter_upwards [hQ0] with ω h0 i
    have hBi0 : Bi i 0 ω = 0 := by
      dsimp [Bi]
      rw [h0]
      simp
    have hint : finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) (C i) 0 ω = 0 :=
      pathIntegral_zero_time _ _
    simp [Bt, girsanovTransform, hBi0, hint]
  have hBtilde0Q : ∀ᵐ ω ∂Q, Btilde 0 ω = 0 := by
    filter_upwards [hBt0Q] with ω hω
    exact PiLp.ext fun i ↦ by simp [Btilde, hω i]
  have hBtilde0G : ∀ᵐ ω ∂Q.completion, Btilde 0 ω = 0 :=
    (ae_completion_iff (Q := Q)).2 hBtilde0Q
  -- assembly
  have hBtildeG : IsFiltrationBrownianVec (𝓕.completed Q) Q.completion Btilde :=
    (isFiltrationBrownianVec_iff_isCovariation hcompG hBtilde_clmG.continuous hBtilde0G).2
      ⟨hBtilde_clmG.toIsLocalMartingale, hcovG⟩
  have hBtilde_ad : Adapted 𝓕 Btilde := by
    intro t
    have hcoord : Measurable[𝓕 t] (fun ω (i : Fin d) ↦ Bt i t ω) :=
      (@measurable_pi_iff Ω (Fin d) (fun _ : Fin d ↦ ℝ) (𝓕 t) (fun _ ↦ inferInstance)
        (fun ω (i : Fin d) ↦ Bt i t ω)).mpr fun i ↦ (hBt_sad i t).measurable
    have hvec : Measurable[𝓕 t] (fun ω ↦ WithLp.toLp 2 fun i ↦ Bt i t ω) :=
      (WithLp.measurable_toLp (p := 2) (Fin d → ℝ)).comp hcoord
    simpa only [Btilde] using hvec
  exact isFiltrationBrownianVec_of_completed hBtilde_ad hBtildeG

end Target

end Kallenberg.Internal.BrownianCalculus
