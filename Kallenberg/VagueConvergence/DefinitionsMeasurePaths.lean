/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Kallenberg.VagueConvergence.VagueTopology
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Definitions: images of càdlàg paths and integrals of test functions

[kallenberg2021], 23.23. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

/-- The composition `t ↦ g (x t)` of a càdlàg path `x` with a continuous map `g`, as a càdlàg path.
-/
def CadlagMap.postcomp {T E F : Type*} [TopologicalSpace T] [Preorder T] [TopologicalSpace E] [TopologicalSpace F] (g : C(E, F))
    (x : CadlagMap T E) : CadlagMap T F :=
  ⟨g ∘ x, x.isCadlag.continuous_comp g.continuous⟩

/-- [kallenberg2021], before Theorem 23.23: the map `μ ↦ μ f` on the space `𝓜_S`, for a function `f`
in `Ĉ_S`. It is continuous for the vague topology, and has values in `[0, ∞)`, see
`Kallenberg.coe_testIntegral`. For a path `x` in `𝓜_S`, the path `t ↦ x_t f` is
`x.postcomp (BoundedlyFiniteMeasure.testIntegral hf)`. -/
noncomputable def MeasureTheory.BoundedlyFiniteMeasure.testIntegral {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [Bornology S]
    {f : S → ℝ≥0} (hf : IsVagueTestFunction f) : C(BoundedlyFiniteMeasure S, ℝ≥0) where
  toFun μ := (∫⁻ s, f s ∂(μ : Measure S)).toNNReal
  continuous_toFun := by
    have h : Continuous fun μ : BoundedlyFiniteMeasure S ↦ ∫⁻ s, f s ∂(μ : Measure S) :=
      continuous_iff_continuousAt.2 fun _ ↦ Kallenberg.tendsto_boundedlyFiniteMeasure_iff.1 tendsto_id f hf
    exact ENNReal.continuousOn_toNNReal.comp_continuous h fun μ ↦ (Kallenberg.lintegral_lt_top_of_isVagueTestFunction hf μ.2).ne
