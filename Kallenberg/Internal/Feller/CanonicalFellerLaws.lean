/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.CompactifiedSemigroupChecks
public import Kallenberg.Internal.Feller.TransitionKernels
public import Kallenberg.Internal.Feller.FellerPathRegularization
public import Kallenberg.Markov.Basic
public import Kallenberg.Markov.ProcessLaws
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Auxiliary results: after 17.15: the canonical laws

Lemmas for the proofs of the statements of `Kallenberg.Feller.Regularization`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

/-- A measure on the canonical space is determined by its image on the product space. The set of
regular paths need not be measurable in the product. -/
theorem map_fellerPath_val_injective {S : Type*} [TopologicalSpace S] [MeasurableSpace (OnePoint S)] :
    Function.Injective fun ρ : Measure (FellerPath S) ↦ ρ.map Subtype.val := by
  intro ρ ρ' h
  refine Measure.ext fun A hA ↦ ?_
  obtain ⟨B, hB, rfl⟩ := hA
  have h' := congrArg (fun η : Measure (ℝ≥0 → OnePoint S) ↦ η B) h
  simpa only [Measure.map_apply measurable_subtype_coe hB] using h'

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- The transition kernels of a Feller semigroup form a transition system in the differences of
times. -/
theorem isTransitionSystem_of_hasFellerKernels {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} (hμ : HasFellerKernels T μ) :
    Kernel.IsTransitionSystem fun s t : ℝ≥0 ↦ μ (t - s) :=
  Kernel.isTransitionSystem_sub_iff.2 hμ.isTransitionSemigroup

/-- Under the canonical law `P_x`, the law of the path is the path law started from `x`, for any
kernels representing the semigroup. -/
theorem isPathLaw_map_val (hQ : IsFellerFamily T Q) {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)} (hμ : HasFellerKernels T μ)
    (x : OnePoint S) : IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) ((Q x).map Subtype.val) := by
  obtain ⟨μ', hμ', h⟩ := hQ.exists_kernels
  rw [(existsUnique_hasFellerKernels hQ.isFellerSemigroup).unique hμ hμ']
  exact h x

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- Check of `IsFellerFamily`: the canonical laws are probability measures, and `P_x` starts from
`x`. -/
theorem isMarkovKernel_of_isFellerFamily (hQ : IsFellerFamily T Q) :
    IsMarkovKernel Q ∧ ∀ x, ∀ᵐ y ∂Q x, y.1 0 = x := by
  obtain ⟨μ, hμ, h⟩ := hQ.exists_kernels
  refine ⟨⟨fun x ↦ ?_⟩, fun x ↦ ?_⟩
  · have := (h x).isProbabilityMeasure
    exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1 this
  · have h1 : ∀ᵐ z ∂((Q x).map Subtype.val).map (fun w : ℝ≥0 → OnePoint S ↦ w ⊥), z = x := by
      rw [(h x).map_bot]
      exact (ae_dirac_iff (measurableSet_singleton x)).2 rfl
    exact ae_of_ae_map measurable_subtype_coe.aemeasurable (ae_of_ae_map (measurable_pi_apply ⊥).aemeasurable h1)

/-- Step for `map_eq_bind_of_isFellerProcess`: for an initial law `ν`, the image on the product
space of the mixture `P_ν` of the canonical laws is the path law with initial law `ν`, for any
kernels representing the semigroup. -/
theorem isPathLaw_bind_map_val (hQ : IsFellerFamily T Q) {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    (hμ : HasFellerKernels T μ) (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν] :
    IsPathLaw (fun s t ↦ μ (t - s)) ν ((ν.bind Q).map Subtype.val) := by
  have : StandardBorelSpace (OnePoint S) := standardBorelSpace_onePoint S
  obtain ⟨Qν, hQν, -⟩ := existsUnique_isPathLaw (isTransitionSystem_of_hasFellerKernels hμ) ν
  have hmix := (pathLaw_mixture (isPathLaw_map_val hQ hμ)).2 ν Qν hQν
  have h : (ν.bind Q).map Subtype.val = Qν := by
    refine Measure.ext fun A hA ↦ ?_
    rw [hmix A hA, Measure.map_apply measurable_subtype_coe hA,
      Measure.bind_apply (measurable_subtype_coe hA) Q.aemeasurable]
    exact lintegral_congr fun x ↦ (Measure.map_apply measurable_subtype_coe hA).symm
  exact h ▸ hQν

/-- [kallenberg2021], after Theorem 17.15: the law on the canonical space of a Feller process whose
paths are as in `IsFellerPath` is `P_ν`, where `ν` is the law of `X 0`. -/
theorem map_eq_bind_of_isFellerProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → OnePoint S} (hQ : IsFellerFamily T Q) (hX : IsFellerProcess T X 𝓕 P)
    (hpath : ∀ ω, IsFellerPath fun t ↦ X t ω) :
    P.map (fun ω ↦ (⟨fun t ↦ X t ω, hpath ω⟩ : FellerPath S)) = (P.map (X 0)).bind Q := by
  have : StandardBorelSpace (OnePoint S) := standardBorelSpace_onePoint S
  obtain ⟨μ, hμ, hk⟩ := hX.exists_kernels
  have hm (t : ℝ≥0) : Measurable (X t) := (hk.adapted t).mono (𝓕.le t) le_rfl
  have hν : IsProbabilityMeasure (P.map (X 0)) := (Measure.isProbabilityMeasure_map_iff (hm 0).aemeasurable).2 ‹_›
  have hpm : Measurable fun ω ↦ (⟨fun t ↦ X t ω, hpath ω⟩ : FellerPath S) := (Measurable.of_eval hm).subtype_mk
  refine map_fellerPath_val_injective ?_
  change (P.map _).map Subtype.val = _
  rw [Measure.map_map measurable_subtype_coe hpm]
  exact (existsUnique_isPathLaw (isTransitionSystem_of_hasFellerKernels hμ) (P.map (X 0))).unique (isPathLaw_map hk)
    (isPathLaw_bind_map_val hQ hμ _)

/-- A path law of a Feller semigroup is the image of a law on the canonical space. -/
theorem exists_map_val_eq_of_isPathLaw (hT : IsFellerSemigroup T) {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    (hμ : HasFellerKernels T μ) {ν : Measure (OnePoint S)} {R : Measure (ℝ≥0 → OnePoint S)}
    (hR : IsPathLaw (fun s t ↦ μ (t - s)) ν R) : ∃ ρ : Measure (FellerPath S), ρ.map Subtype.val = R := by
  have := hR.isProbabilityMeasure
  obtain ⟨X', hm, hpath, hv⟩ := exists_isFellerPath_version (T := T) (X := fun t (x : ℝ≥0 → OnePoint S) ↦ x t)
    (𝓕 := Filtration.piLE) (P := R) ⟨hT, μ, hμ, hR.hasTransitionKernels⟩
  have hpm : Measurable fun ω ↦ (⟨fun t ↦ X' t ω, hpath ω⟩ : FellerPath S) := (Measurable.of_eval hm).subtype_mk
  refine ⟨R.map fun ω ↦ ⟨fun t ↦ X' t ω, hpath ω⟩, ?_⟩
  rw [Measure.map_map measurable_subtype_coe hpm]
  have h := map_eq_of_forall_ae_eq (P := R) (X := fun t (x : ℝ≥0 → OnePoint S) ↦ x t) (Y := X') measurable_id.aemeasurable
    (Measurable.of_eval hm).aemeasurable hv
  exact h.symm.trans Measure.map_id

/-- [kallenberg2021], after Theorem 17.15: every Feller semigroup has a unique family `Q` of
canonical laws `P_x`, for `x` in `S ∪ {∞}`. That `x ↦ P_x` is measurable is contained in the type of
`Q`. -/
theorem existsUnique_isFellerFamily (hT : IsFellerSemigroup T) :
    ∃! Q : Kernel (OnePoint S) (FellerPath S), IsFellerFamily T Q := by
  have : StandardBorelSpace (OnePoint S) := standardBorelSpace_onePoint S
  obtain ⟨μ, hμ, -⟩ := existsUnique_hasFellerKernels hT
  have hsys := isTransitionSystem_of_hasFellerKernels hμ
  obtain ⟨q, -, hq, -⟩ := exists_kernel_isPathLaw hsys
  choose Q hQ using fun x ↦ exists_map_val_eq_of_isPathLaw hT hμ (hq x)
  have hmeas : Measurable Q := by
    refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    obtain ⟨B, hB, rfl⟩ := hA
    have h (x : OnePoint S) : Q x (Subtype.val ⁻¹' B) = q x B := by
      rw [← hQ x, Measure.map_apply measurable_subtype_coe hB]
    simpa only [h] using q.measurable_coe hB
  refine ⟨⟨Q, hmeas⟩, ⟨hT, μ, hμ, fun x ↦ ?_⟩, fun Q' hQ' ↦ ?_⟩
  · change IsPathLaw _ _ ((Q x).map Subtype.val)
    rw [hQ x]
    exact hq x
  · refine Kernel.ext fun x ↦ map_fellerPath_val_injective ?_
    change (Q' x).map Subtype.val = (Q x).map Subtype.val
    rw [hQ x]
    exact (existsUnique_isPathLaw hsys (Measure.dirac x)).unique (isPathLaw_map_val hQ' hμ x) (hq x)

end Kallenberg.Internal.Feller
