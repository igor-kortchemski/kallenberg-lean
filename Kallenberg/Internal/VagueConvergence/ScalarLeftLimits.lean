/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.DefinitionsMeasurePaths
public import Kallenberg.Internal.VagueConvergence.ProjectionChecks
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal

/-! # Auxiliary results: Riesz representation of scalar left limits

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.VagueCadlagPaths`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped CompactlySupported ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence

section LocallyCompact

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [T2Space S] [MeasurableSpace S]
  [BorelSpace S] [Bornology S]

/-- In the setting of [kallenberg2021], Theorem 23.23, let `S` be locally compact and Hausdorff,
with bounded sets exactly those whose closures are compact. A path `x : ℝ≥0 → 𝓜_S` of boundedly
finite measures is càdlàg for the vague topology if and only if for every `f` in `Ĉ_S`, that is,
every continuous `f : S → ℝ≥0` with compact support, the scalar test integral `t ↦ x_t f` is càdlàg
in `[0, ∞)`. The reverse implication gives measure-valued left limits. Finite scalar left limits
matter. For `s ∈ S`, the path `x_t = (1 - t)⁻¹ δ_s` for `t < 1` and `x_t = 0` for `t ≥ 1` has càdlàg
scalar test integrals in `[0, ∞]` and has no vague left limit at `1`. It is not needed that `S` be
second countable. -/
theorem isCadlag_boundedlyFiniteMeasure_iff_forall_isCadlag_testIntegral
    (hb : ∀ B : Set S, Bornology.IsBounded B ↔ IsCompact (closure B))
    {x : ℝ≥0 → BoundedlyFiniteMeasure S} :
    IsCadlag x ↔ ∀ (f : S → ℝ≥0) (hf : IsVagueTestFunction f),
      IsCadlag fun t ↦ BoundedlyFiniteMeasure.testIntegral hf (x t) := by
  constructor
  · intro hx f hf
    exact hx.continuous_comp (BoundedlyFiniteMeasure.testIntegral hf).continuous
  · intro h
    constructor
    · intro t
      change Tendsto x (𝓝[>] t) (𝓝 (x t))
      rw [tendsto_boundedlyFiniteMeasure_iff]
      intro f hf
      have hlim : Tendsto (fun s ↦ (BoundedlyFiniteMeasure.testIntegral hf (x s) : ℝ≥0∞))
          (𝓝[>] t) (𝓝 (BoundedlyFiniteMeasure.testIntegral hf (x t) : ℝ≥0∞)) :=
        (ENNReal.continuous_coe.tendsto _).comp ((h f hf).isRightContinuous t)
      simpa only [coe_testIntegral hf] using hlim
    · intro t
      by_cases hbot : 𝓝[<] t = ⊥
      · exact ⟨x t, by rw [hbot]; exact tendsto_bot⟩
      have : NeBot (𝓝[<] t) := ⟨hbot⟩
      let hF : ∀ F : C_c(S, ℝ≥0), IsVagueTestFunction (F : S → ℝ≥0) := fun F ↦
        (isVagueTestFunction_iff_continuous_and_hasCompactSupport hb).mpr
          ⟨F.continuous, F.hasCompactSupport⟩
      let l : ∀ F : C_c(S, ℝ≥0), ℝ≥0 := fun F ↦
        Classical.choose ((h F (hF F)).tendsto_nhdsLT t)
      have hl : ∀ F : C_c(S, ℝ≥0),
          Tendsto (fun s ↦ BoundedlyFiniteMeasure.testIntegral (hF F) (x s)) (𝓝[<] t) (𝓝 (l F)) :=
        fun F ↦ Classical.choose_spec ((h F (hF F)).tendsto_nhdsLT t)
      have hadd : ∀ F G : C_c(S, ℝ≥0), l (F + G) = l F + l G := by
        intro F G
        have hFG : Tendsto (fun s ↦ BoundedlyFiniteMeasure.testIntegral (hF (F + G)) (x s))
            (𝓝[<] t) (𝓝 (l F + l G)) := by
          refine ((hl F).add (hl G)).congr fun s ↦ ?_
          rw [← ENNReal.coe_inj, ENNReal.coe_add, coe_testIntegral (hF F),
            coe_testIntegral (hF G), coe_testIntegral (hF (F + G))]
          simp only [CompactlySupportedContinuousMap.add_apply, ENNReal.coe_add]
          have hmeas : Measurable fun a : S ↦ (F a : ℝ≥0∞) :=
            F.continuous.measurable.coe_nnreal_ennreal
          exact (lintegral_add_left hmeas (fun a : S ↦ (G a : ℝ≥0∞))).symm
        exact tendsto_nhds_unique (hl (F + G)) hFG
      have hsmul : ∀ (c : ℝ≥0) (F : C_c(S, ℝ≥0)), l (c • F) = c • l F := by
        intro c F
        rw [smul_eq_mul]
        have hmul : Tendsto (fun s ↦ BoundedlyFiniteMeasure.testIntegral (hF (c • F)) (x s))
            (𝓝[<] t) (𝓝 (c * l F)) := by
          refine ((hl F).const_mul c).congr fun s ↦ ?_
          rw [← ENNReal.coe_inj, ENNReal.coe_mul, coe_testIntegral (hF F),
            coe_testIntegral (hF (c • F))]
          simp only [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, ENNReal.coe_mul]
          exact (lintegral_const_mul (c : ℝ≥0∞) (F.continuous.measurable.coe_nnreal_ennreal)).symm
        exact tendsto_nhds_unique (hl (c • F)) hmul
      let L : C_c(S, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 :=
        { toFun := l
          map_add' := hadd
          map_smul' := hsmul }
      have : (NNRealRMK.rieszMeasure L).Regular := NNRealRMK.rieszMeasure_regular L
      have hμbf : (NNRealRMK.rieszMeasure L).IsBoundedlyFinite := by
        refine ⟨fun B hB ↦ ?_⟩
        have hK : IsCompact (closure B) := (hb B).mp hB
        exact measure_lt_top_mono subset_closure hK.measure_lt_top
      let μ : BoundedlyFiniteMeasure S := ⟨NNRealRMK.rieszMeasure L, hμbf⟩
      refine ⟨μ, ?_⟩
      rw [tendsto_boundedlyFiniteMeasure_iff]
      intro f hf
      obtain ⟨hcont, hsupp⟩ :=
        (isVagueTestFunction_iff_continuous_and_hasCompactSupport hb).mp hf
      let F : C_c(S, ℝ≥0) := ⟨⟨f, hcont⟩, hsupp⟩
      have hcoerced : Tendsto (fun s ↦ (BoundedlyFiniteMeasure.testIntegral (hF F) (x s) : ℝ≥0∞))
          (𝓝[<] t) (𝓝 (l F : ℝ≥0∞)) :=
        (ENNReal.continuous_coe.tendsto (l F)).comp (hl F)
      have hsrc : Tendsto (fun s ↦ ∫⁻ a, f a ∂(x s : Measure S))
          (𝓝[<] t) (𝓝 (l F : ℝ≥0∞)) :=
        hcoerced.congr fun s ↦ coe_testIntegral (hF F) (x s)
      have htarget : (∫⁻ a, f a ∂(μ : Measure S)) = (l F : ℝ≥0∞) := by
        change ∫⁻ a, (F : S → ℝ≥0) a ∂(NNRealRMK.rieszMeasure L) = (l F : ℝ≥0∞)
        rw [NNRealRMK.lintegral_rieszMeasure L F]
        rfl
      rw [htarget]
      exact hsrc

end LocallyCompact

end Kallenberg.Internal.VagueConvergence
