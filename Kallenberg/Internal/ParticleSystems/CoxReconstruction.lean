/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.ParticleSystems.TransformLaws
public import Kallenberg.ParticleSystems.PoissonSuperpositions
import Kallenberg.Measure.Localized
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.PointProcesses.CoxAndThinning
import Kallenberg.VagueConvergence.CoxContinuity
import Kallenberg.VagueConvergence.VagueTopology
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Probability.IdentDistrib

/-! # Auxiliary results: Reconstructing a director from a vague limit

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.DissipativeTransforms`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal ProbabilityTheory Topology

universe u

namespace Kallenberg.Internal.ParticleSystems.CoxReconstruction

variable {S : Type u} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- The joint law of the directing random measure `D n` under `P n` and a Cox process directed by
it, built from the law `(P n).map (D n)` and the Poisson kernel. -/
noncomputable def law (P : ∀ n, Measure (Ω n)) (D : ∀ n, Ω n → Measure S) (n : ℕ) :=
  ((P n).map (D n)) ⊗ₘ poissonKernel S

variable {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {D : ∀ n, Ω n → Measure S}

/-- For a sequence of random measures `D n`, `law P D n` is a probability measure, its coordinates
form a Cox process directed by the first coordinate, and the first coordinate has the law of `D n`
under `P n`. -/
theorem model (hD : ∀ n, IsRandomMeasure (D n) (P n)) (n : ℕ) :
    IsProbabilityMeasure (law P D n) ∧ IsCoxProcess Prod.snd Prod.fst (law P D n) ∧
      IdentDistrib Prod.fst (D n) (law P D n) (P n) := by
  have hPK : IsMarkovKernel (poissonKernel S) :=
    (Kallenberg.isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  have hQ : ∀ᵐ μ ∂(P n).map (D n), μ.IsBoundedlyFinite := by
    rw [ae_map_iff (hD n).measurable.aemeasurable
      BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite]
    exact (hD n).ae_isBoundedlyFinite
  obtain ⟨hLaw, hCox⟩ := Kallenberg.isCoxProcess_snd_fst ((P n).map (D n)) hQ
  have hProb : IsProbabilityMeasure (law P D n) := by
    show IsProbabilityMeasure (((P n).map (D n)) ⊗ₘ poissonKernel S)
    infer_instance
  refine ⟨hProb, hCox, ?_⟩
  exact ⟨measurable_fst.aemeasurable, (hD n).measurable.aemeasurable, hLaw.map_eq⟩

/-- The law in `𝓜_S` of the first coordinate of `law P D n` is the law of `D n`: test functions
composed with `Measure.boundedlyFiniteVersion` have the same integral under both laws. -/
private lemma integral_fst_law (hD : ∀ n, IsRandomMeasure (D n) (P n))
    (F : BoundedlyFiniteMeasure S →ᵇ ℝ) (n : ℕ) :
    ∫ z : Measure S × Measure S, F ((z.1).boundedlyFiniteVersion) ∂(law P D n) =
      ∫ ω : Ω n, F ((D n ω).boundedlyFiniteVersion) ∂P n := by
  have hBorel : BorelSpace (BoundedlyFiniteMeasure S) :=
    Kallenberg.borelSpace_boundedlyFiniteMeasure
  have hmeas : Measurable (Measure.boundedlyFiniteVersion : Measure S → BoundedlyFiniteMeasure S) :=
    (Kallenberg.measurable_boundedlyFiniteVersion_and_coe_eq (S := S)).1
  have hF : Measurable (F : BoundedlyFiniteMeasure S → ℝ) := F.continuous.measurable
  have h1 : IdentDistrib Prod.fst (D n) (law P D n) (P n) := (model hD n).2.2
  have h2 : IdentDistrib (fun z : Measure S × Measure S ↦ (z.1).boundedlyFiniteVersion)
      (fun ω : Ω n ↦ (D n ω).boundedlyFiniteVersion) (law P D n) (P n) :=
    h1.comp hmeas
  have h3 : IdentDistrib (fun z : Measure S × Measure S ↦ F ((z.1).boundedlyFiniteVersion))
      (fun ω : Ω n ↦ F ((D n ω).boundedlyFiniteVersion)) (law P D n) (P n) :=
    h2.comp hF
  exact h3.integral_eq

/-- Vague convergence of the first coordinate of `law P D` to `Y` is equivalent to vague convergence
of `D` to `Y`, because the first coordinate has the law of `D n` for every `n`. -/
private lemma tendstoInLawVague_fst_law_iff (hD : ∀ n, IsRandomMeasure (D n) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Y : Ω' → Measure S} :
    TendstoInLawVague (fun _ (z : Measure S × Measure S) ↦ z.1) atTop Y (law P D) P' ↔
      TendstoInLawVague D atTop Y P P' := by
  unfold TendstoInLawVague TendstoInLaw
  refine forall_congr' fun F ↦ ?_
  have hfun : (fun n : ℕ ↦ ∫ z : Measure S × Measure S, F ((z.1).boundedlyFiniteVersion) ∂(law P D n)) =
      fun n : ℕ ↦ ∫ ω : Ω n, F ((D n ω).boundedlyFiniteVersion) ∂P n :=
    funext (integral_fst_law hD F)
  rw [hfun]

/-- Vague convergence of the Cox processes in `law P D` to `Z` is equivalent to vague convergence of
the directing random measures `D` to `H`, when `Z` is a Cox process directed by `H`. -/
theorem converges (hD : ∀ n, IsRandomMeasure (D n) (P n)) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z H : Ω' → Measure S} (hz : IsCoxProcess Z H P') :
    TendstoInLawVague (fun _ (z : Measure S × Measure S) ↦ z.2) atTop Z (law P D) P' ↔
      TendstoInLawVague D atTop H P P' := by
  have : ∀ n, IsProbabilityMeasure (law P D n) := fun n ↦ (model hD n).1
  have hX : ∀ n, IsCoxProcess (Prod.snd : Measure S × Measure S → Measure S)
      (Prod.fst : Measure S × Measure S → Measure S) (law P D n) := fun n ↦ (model hD n).2.1
  exact (Kallenberg.tendstoInLawVague_iff_and_pair_of_isCoxProcess
    (S := S) (Ω := fun _ ↦ Measure S × Measure S) (P := law P D) hX hz).1.trans
    (tendstoInLawVague_fst_law_iff hD)

/-- From vague convergence of a random measure `Z` to the second coordinate of `law P D`, one
recovers a Cox process `X` directed by `Y` with the law of `Z`, where `D` converges vaguely to `Y`.
-/
theorem recover (hD : ∀ n, IsRandomMeasure (D n) (P n)) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → Measure S} (hz : IsRandomMeasure Z P')
    (h : TendstoInLawVague (fun _ (z : Measure S × Measure S) ↦ z.2) atTop Z (law P D) P') :
    ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (X Y : Ω₀ → Measure S),
      IsProbabilityMeasure P₀ ∧ IsCoxProcess X Y P₀ ∧ IdentDistrib X Z P₀ P' ∧
        TendstoInLawVague D atTop Y P P₀ := by
  have : ∀ n, IsProbabilityMeasure (law P D n) := fun n ↦ (model hD n).1
  have hX : ∀ n, IsCoxProcess (Prod.snd : Measure S × Measure S → Measure S)
      (Prod.fst : Measure S × Measure S → Measure S) (law P D n) := fun n ↦ (model hD n).2.1
  obtain ⟨Ω₀, m₀, P₀, X, Y, hP₀, hCox, hId, _, hY, _⟩ :=
    (Kallenberg.exists_isCoxProcess_of_tendstoInLawVague
      (S := S) (Ω := fun _ ↦ Measure S × Measure S) (P := law P D) hX hz).1 h
  refine ⟨Ω₀, m₀, P₀, X, Y, hP₀, hCox, hId, ?_⟩
  exact (tendstoInLawVague_fst_law_iff (P := P) hD (P' := P₀) (Y := Y)).1 hY

end Kallenberg.Internal.ParticleSystems.CoxReconstruction
