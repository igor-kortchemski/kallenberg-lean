/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.ParticleSystems.TransformLaws
public import Kallenberg.ParticleSystems.PoissonSuperpositions
public import Kallenberg.Internal.ParticleSystems.ScatterLimit
public import Kallenberg.Internal.ParticleSystems.CoxReconstruction
public import Kallenberg.Internal.ParticleSystems.MassTightness
import Kallenberg.Measure.Localized
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.PointProcesses.CoxAndThinning
import Kallenberg.VagueConvergence.VagueTopology
import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria

/-! # Auxiliary results: Existence of the other vague limit

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.DissipativeTransforms`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg.Internal.ParticleSystems

/-- [kallenberg2021], Theorem 30.5 (i), existence of the other limit: let `ξ_n` be a `ν_n`-transform
of the point process `η_n` on `T`, for dissipative kernels `ν_n` from `T` to `S` with `ν_n t S ≤ 1`.
If one of the sequences `ξ_n` and `η_n ν_n` converges in distribution to some random measure `ζ`,
for the vague topology, then there are a random measure `θ₀` and a Cox process `ζ₀` directed by `θ₀`
such that `ξ_n → ζ₀` and `η_n ν_n → θ₀`, and `ζ` has the law of `ζ₀`, or of `θ₀`, respectively. In
the first case it is not assumed that `ζ` is a point process. -/
theorem ScatterExistence.exists_isCoxProcess_of_tendstoInLawVague_of_isDissipativeAlong
    {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    {S : Type u} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ν : ℕ → Kernel T S} {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω n → Measure T}
    (hν : Kernel.IsDissipativeAlong ν atTop)
    (hξ : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) (P n)) {ζ : Ω' → Measure S} (hζ : IsRandomMeasure ζ P') :
    (TendstoInLawVague ξ atTop ζ P P' →
      ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
        IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ IdentDistrib ζ₀ ζ P₀ P' ∧ TendstoInLawVague ξ atTop ζ₀ P P₀ ∧
          TendstoInLawVague (fun n ω ↦ (η n ω).bind (ν n)) atTop θ₀ P P₀) ∧
      (TendstoInLawVague (fun n ω ↦ (η n ω).bind (ν n)) atTop ζ P P' →
        ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
          IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ IdentDistrib θ₀ ζ P₀ P' ∧ TendstoInLawVague ξ atTop ζ₀ P P₀ ∧
            TendstoInLawVague (fun n ω ↦ (η n ω).bind (ν n)) atTop θ₀ P P₀) := by
  let D : ∀ n, Ω n → Measure S := fun n ω ↦ (η n ω).bind (ν n)
  have hD : ∀ n, IsRandomMeasure (D n) (P n) := fun n ↦ MassTightness.director (hξ n)
  constructor
  · intro hξζ
    have hcomp : TendstoInLawVague (fun _ (z : Measure S × Measure S) ↦ z.2) atTop ζ
        (CoxReconstruction.law P D) P' :=
      ScatterLimit.compare hν hξ hζ hξζ
    obtain ⟨Ω₀, m₀, P₀, X, Y, hP₀, hCox, hId, hY⟩ :=
      CoxReconstruction.recover hD hζ hcomp
    have hξX : TendstoInLawVague ξ atTop X P P₀ :=
      (ScatterLimit.tendstoInLawVague_iff_of_isDissipativeAlong hν hξ hCox).mpr hY
    exact ⟨Ω₀, m₀, P₀, X, Y, hP₀, hCox, hId, hξX, hY⟩
  · intro hDζ
    let Q : Measure (Measure S) := P'.map ζ
    have hQprob : IsProbabilityMeasure Q := by
      change IsProbabilityMeasure (P'.map ζ)
      infer_instance
    have hQbound : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite := by
      change ∀ᵐ μ ∂P'.map ζ, μ.IsBoundedlyFinite
      rw [ae_map_iff hζ.measurable.aemeasurable
        (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := S))]
      exact hζ.ae_isBoundedlyFinite
    have scatterExistencePoissonMarkov : IsMarkovKernel (poissonKernel S) :=
      (Kallenberg.isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
    have scatterExistenceBorelBFM : BorelSpace (BoundedlyFiniteMeasure S) :=
      Kallenberg.borelSpace_boundedlyFiniteMeasure
    have h := Kallenberg.isCoxProcess_snd_fst Q hQbound
    have hP₀ : IsProbabilityMeasure (Q ⊗ₘ poissonKernel S) := inferInstance
    have hCox : IsCoxProcess (Prod.snd : Measure S × Measure S → Measure S)
        (Prod.fst : Measure S × Measure S → Measure S) (Q ⊗ₘ poissonKernel S) := h.2
    have hθ₀rm : IsRandomMeasure (Prod.fst : Measure S × Measure S → Measure S)
        (Q ⊗ₘ poissonKernel S) := hCox.directing
    have hIdθ : IdentDistrib (Prod.fst : Measure S × Measure S → Measure S) ζ
        (Q ⊗ₘ poissonKernel S) P' :=
      ⟨h.1.aemeasurable, hζ.measurable.aemeasurable, h.1.map_eq⟩
    have hDθ₀ : TendstoInLawVague D atTop (Prod.fst : Measure S × Measure S → Measure S)
        P (Q ⊗ₘ poissonKernel S) :=
      (Kallenberg.Internal.VagueConvergence.tendstoInLawVague_congr_identDistrib hζ hθ₀rm hIdθ.symm).mp hDζ
    have hξζ₀ : TendstoInLawVague ξ atTop (Prod.snd : Measure S × Measure S → Measure S)
        P (Q ⊗ₘ poissonKernel S) :=
      (ScatterLimit.tendstoInLawVague_iff_of_isDissipativeAlong hν hξ hCox).mpr hDθ₀
    exact ⟨Measure S × Measure S, inferInstance, Q ⊗ₘ poissonKernel S, Prod.snd, Prod.fst,
      hP₀, hCox, hIdθ, hξζ₀, hDθ₀⟩

/-- [kallenberg2021], Theorem 30.5 (i), existence of the other limit: let `ξ_n` be a `ν_n`-transform
of the point process `η_n` on `T`, for dissipative kernels `ν_n` from `T` to `S` with `ν_n t S ≤ 1`.
If one of the sequences `ξ_n` and `η_n ν_n` converges in distribution to some random measure `ζ`,
for the vague topology, then there are a random measure `θ₀` and a Cox process `ζ₀` directed by `θ₀`
such that `ξ_n → ζ₀` and `η_n ν_n → θ₀`, and `ζ` has the law of `ζ₀`, or of `θ₀`, respectively. In
the first case it is not assumed that `ζ` is a point process. -/
theorem exists_isCoxProcess_of_tendstoInLawVague_of_isDissipativeAlong
    {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    {S : Type u} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ν : ℕ → Kernel T S} {ξ : ∀ n, Ω n → Measure S} {η : ∀ n, Ω n → Measure T}
    (hν : Kernel.IsDissipativeAlong ν atTop)
    (hξ : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) (P n)) {ζ : Ω' → Measure S} (hζ : IsRandomMeasure ζ P') :
    (TendstoInLawVague ξ atTop ζ P P' →
      ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
        IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ IdentDistrib ζ₀ ζ P₀ P' ∧ TendstoInLawVague ξ atTop ζ₀ P P₀ ∧
          TendstoInLawVague (fun n ω ↦ (η n ω).bind (ν n)) atTop θ₀ P P₀) ∧
      (TendstoInLawVague (fun n ω ↦ (η n ω).bind (ν n)) atTop ζ P P' →
        ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
          IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ IdentDistrib θ₀ ζ P₀ P' ∧ TendstoInLawVague ξ atTop ζ₀ P P₀ ∧
            TendstoInLawVague (fun n ω ↦ (η n ω).bind (ν n)) atTop θ₀ P P₀) := by
  exact ScatterExistence.exists_isCoxProcess_of_tendstoInLawVague_of_isDissipativeAlong hν hξ hζ

end Kallenberg.Internal.ParticleSystems
