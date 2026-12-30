/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Internal.FunctionalConvergence.PathLawTransport
import Kallenberg.FunctionalConvergence.PathSpaceChecks
import Kallenberg.Feller.Regularization
import Kallenberg.Feller.Compactification
import Kallenberg.Markov.ProcessLaws
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! # Auxiliary results: Canonical mixtures and arbitrary realizations

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.FellerProcessLimits`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v w

namespace Kallenberg.Internal.FunctionalConvergence.CanonicalPaths

/-- The canonical embedding of a Feller path into càdlàg paths is measurable. -/
theorem measurable_fellerPathToCadlag {S : Type*} [TopologicalSpace S] [MeasurableSpace (OnePoint S)] :
    Measurable (fun x : FellerPath S ↦ (⟨x.1, x.2.isCadlag⟩ : CadlagMap ℝ≥0 (OnePoint S))) :=
  measurable_cadlagMap_iff.2 fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe

/-- A Feller process with fixed semigroup and canonical kernel has the canonical mixture law. -/
theorem measurable_and_map_eq_canonical {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
    [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {Q : Kernel (OnePoint S) (FellerPath S)} [IsMarkovKernel Q] (hq : IsFellerFamily T Q) {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {X : Ω → CadlagMap ℝ≥0 (OnePoint S)} (hx : IsFellerProcess T (fun t ω ↦ X ω t) F P) :
    Measurable X ∧ P.map X =
      ((P.map (fun ω ↦ X ω 0)).bind Q).map
        (fun x ↦ (⟨x.1, x.2.isCadlag⟩ : CadlagMap ℝ≥0 (OnePoint S))) := by
  obtain ⟨μ, hμ, hk⟩ := hx.exists_kernels
  have hXm : Measurable X := measurable_cadlagMap_iff.2 fun t ↦ hk.adapted.measurable (i := t)
  let ν : Measure (OnePoint S) := P.map (fun ω ↦ X ω 0)
  have hcan := Kallenberg.isFellerProcess_canonical hq ν
  obtain ⟨-, hν0, hcanProc⟩ := hcan
  obtain ⟨μ', hμ', hk'⟩ := hcanProc.exists_kernels
  have hker : μ' = μ := (Kallenberg.existsUnique_hasFellerKernels hq.isFellerSemigroup).unique hμ' hμ
  have hk'' : HasTransitionKernels (fun t (x : FellerPath S) ↦ x.1 t) (fellerFiltration S)
      (fun s t ↦ μ (t - s)) (ν.bind Q) := by
    rw [← hker]
    exact hk'
  have hinit : P.map (fun ω ↦ X ω 0) = (ν.bind Q).map (fun x : FellerPath S ↦ x.1 0) := by
    rw [hν0]
  have hpath := Kallenberg.map_path_eq_of_hasTransitionKernels hk hk'' hinit
  have hvalm : Measurable fun (x : FellerPath S) (t : ℝ≥0) ↦ x.1 t :=
    measurable_pi_iff.2 fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe
  have hXpathm : Measurable fun (ω : Ω) (t : ℝ≥0) ↦ X ω t :=
    measurable_pi_iff.2 fun t ↦ measurable_cadlagMap_iff.1 hXm t
  refine ⟨hXm, ?_⟩
  ext A hA
  obtain ⟨B, hB, rfl⟩ :=
    (MeasurableSpace.measurableSet_comap (f := fun x : CadlagMap ℝ≥0 (OnePoint S) ↦ fun t ↦ x t)).1 hA
  rw [Measure.map_apply hXm (MeasurableSpace.measurableSet_comap.2 ⟨B, hB, rfl⟩),
    Measure.map_apply measurable_fellerPathToCadlag (MeasurableSpace.measurableSet_comap.2 ⟨B, hB, rfl⟩)]
  have hpath' := congrArg (fun ρ : Measure (ℝ≥0 → OnePoint S) ↦ ρ B) hpath
  rw [Measure.map_apply hXpathm hB, Measure.map_apply hvalm hB] at hpath'
  change P ((fun ω t ↦ X ω t) ⁻¹' B) = (ν.bind Q) ((fun x t ↦ x.1 t) ⁻¹' B)
  exact hpath'

/-- Pull the canonical Feller process of a semigroup along a measurable map whose image measure is
the canonical mixture, obtaining a Feller process on the source probability space. -/
private lemma isFellerProcess_of_map_eq {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)} [IsMarkovKernel Q]
    (hQ : IsFellerFamily T Q) {W : Type*} {mW : MeasurableSpace W} {p : Measure W}
    [IsProbabilityMeasure p] {ν : Measure (OnePoint S)} [IsProbabilityMeasure ν]
    {Y : W → FellerPath S} (hYm : Measurable Y) (hpY : p.map Y = ν.bind Q) :
    ∃ F : Filtration ℝ≥0 mW, IsFellerProcess T (fun t ω ↦ (Y ω).1 t) F p := by
  obtain ⟨-, -, hproc⟩ := Kallenberg.isFellerProcess_canonical hQ ν
  obtain ⟨μ, hμ, htrans⟩ := hproc.exists_kernels
  obtain ⟨F, hF⟩ := Kallenberg.Internal.FunctionalConvergence.PathLawTransport.exists_hasTransitionKernels_comp_of_map_eq
    (I := ℝ≥0) (E := OnePoint S) (W := W) (D := FellerPath S) (q := ν.bind Q) hYm hpY htrans
  refine ⟨F, hproc.isFellerSemigroup, μ, hμ, ?_⟩
  simpa [Function.comp_def] using hF

/-- The canonical mixture property implies the path-convergence property for arbitrary realizations.
-/
private lemma fellerPathsTendstoFrom_of_canonical {S : Type u} [TopologicalSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
    [BorelSpace (OnePoint S)] {Tn : ℕ → ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Qn : ℕ → Kernel (OnePoint S) (FellerPath S)}
    {Q : Kernel (OnePoint S) (FellerPath S)} [∀ n, IsMarkovKernel (Qn n)] [IsMarkovKernel Q]
    (hQn : ∀ n, IsFellerFamily (Tn n) (Qn n)) (hQ : IsFellerFamily T Q) {A : Set (OnePoint S)}
    (hA : MeasurableSet A)
    (hcan : ∀ (ν : ℕ → Measure (OnePoint S)) (ν' : Measure (OnePoint S))
      [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ν'],
      (∀ n, ∀ᵐ x ∂ν n, x ∈ A) → (∀ᵐ x ∂ν', x ∈ A) →
        TendstoInDistribution (fun _ x ↦ x) atTop (fun x ↦ x) ν ν' →
          TendstoInDistribution (fun _ (x : FellerPath S) ↦
              (⟨x.1, x.2.isCadlag⟩ : CadlagMap ℝ≥0 (OnePoint S))) atTop
            (fun x : FellerPath S ↦ ⟨x.1, x.2.isCadlag⟩)
            (fun n ↦ (ν n).bind (Qn n)) (ν'.bind Q)) :
    FellerPathsTendstoFrom.{u, v, w} A Tn T := by
  intro Ω m P Ω' m' P' hP hP' F F' X Z hXproc hZproc hstartX hstartZ h0
  let f : FellerPath S → CadlagMap ℝ≥0 (OnePoint S) :=
    fun x ↦ ⟨x.1, x.2.isCadlag⟩
  let ν : ℕ → Measure (OnePoint S) := fun n ↦ (P n).map (fun ω ↦ X n ω 0)
  let ν' : Measure (OnePoint S) := P'.map (fun ω ↦ Z ω 0)
  have hXlaw (n : ℕ) : Measurable (X n) ∧ (P n).map (X n) =
      (((P n).map (fun ω ↦ X n ω 0)).bind (Qn n)).map f := measurable_and_map_eq_canonical (hQn n) (hXproc n)
  have hZlaw : Measurable Z ∧ P'.map Z =
      ((P'.map (fun ω ↦ Z ω 0)).bind Q).map f := measurable_and_map_eq_canonical hQ hZproc
  have hX0m (n : ℕ) : Measurable fun ω ↦ X n ω 0 :=
    measurable_cadlagMap_iff.1 (hXlaw n).1 0
  have hZ0m : Measurable fun ω ↦ Z ω 0 := measurable_cadlagMap_iff.1 hZlaw.1 0
  have hνA : ∀ n, ∀ᵐ x ∂ν n, x ∈ A := fun n ↦
    (ae_map_iff (hX0m n).aemeasurable hA).2 (hstartX n)
  have hν'A : ∀ᵐ x ∂ν', x ∈ A :=
    (ae_map_iff hZ0m.aemeasurable hA).2 hstartZ
  have hνconv : TendstoInDistribution (fun _ x ↦ x) atTop (fun x ↦ x) ν ν' := by
    refine ⟨fun _ ↦ measurable_id.aemeasurable, measurable_id.aemeasurable, ?_⟩
    simpa [ν, ν'] using h0.tendsto
  have hcanRes := hcan ν ν' hνA hν'A hνconv
  refine ⟨fun n ↦ (hXlaw n).1.aemeasurable, hZlaw.1.aemeasurable, ?_⟩
  have ht := hcanRes.tendsto
  have hXmap : ∀ n, (P n).map (X n) = ((ν n).bind (Qn n)).map f := fun n ↦ (hXlaw n).2
  have hZmap : P'.map Z = (ν'.bind Q).map f := hZlaw.2
  have hfun : (fun n ↦
      (⟨((ν n).bind (Qn n)).map (fun x ↦ f x), inferInstance⟩ :
        ProbabilityMeasure (CadlagMap ℝ≥0 (OnePoint S)))) =
      (fun n ↦ (⟨(P n).map (X n), inferInstance⟩ :
        ProbabilityMeasure (CadlagMap ℝ≥0 (OnePoint S)))) := by
    funext n
    exact Subtype.ext (hXmap n).symm
  have hlim : (⟨(ν'.bind Q).map (fun x ↦ f x), inferInstance⟩ :
        ProbabilityMeasure (CadlagMap ℝ≥0 (OnePoint S))) =
      (⟨P'.map Z, inferInstance⟩ :
        ProbabilityMeasure (CadlagMap ℝ≥0 (OnePoint S))) :=
    Subtype.ext hZmap.symm
  rw [hfun, hlim] at ht
  exact ht

/-- The path-convergence property for arbitrary realizations implies convergence of the canonical
mixtures. -/
private lemma canonical_of_fellerPathsTendstoFrom {S : Type u} [TopologicalSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
    [BorelSpace (OnePoint S)] {Tn : ℕ → ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Qn : ℕ → Kernel (OnePoint S) (FellerPath S)}
    {Q : Kernel (OnePoint S) (FellerPath S)} [∀ n, IsMarkovKernel (Qn n)] [IsMarkovKernel Q]
    (hQn : ∀ n, IsFellerFamily (Tn n) (Qn n)) (hQ : IsFellerFamily T Q) {A : Set (OnePoint S)}
    (hA : MeasurableSet A) (hFeller : FellerPathsTendstoFrom.{u, v, w} A Tn T) :
    ∀ (ν : ℕ → Measure (OnePoint S)) (ν' : Measure (OnePoint S))
      [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ν'],
      (∀ n, ∀ᵐ x ∂ν n, x ∈ A) → (∀ᵐ x ∂ν', x ∈ A) →
        TendstoInDistribution (fun _ x ↦ x) atTop (fun x ↦ x) ν ν' →
          TendstoInDistribution (fun _ (x : FellerPath S) ↦
              (⟨x.1, x.2.isCadlag⟩ : CadlagMap ℝ≥0 (OnePoint S))) atTop
            (fun x : FellerPath S ↦ ⟨x.1, x.2.isCadlag⟩)
            (fun n ↦ (ν n).bind (Qn n)) (ν'.bind Q) := by
  classical
  intro ν ν' hνprob hν'prob hνA hν'A hνconv
  let f : FellerPath S → CadlagMap ℝ≥0 (OnePoint S) :=
    fun x ↦ ⟨x.1, x.2.isCadlag⟩
  let eval0 : FellerPath S → OnePoint S := fun x ↦ x.1 0
  have heval0m : Measurable eval0 :=
    (measurable_pi_apply 0).comp measurable_subtype_coe
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext t
    exact congrArg (fun z : CadlagMap ℝ≥0 (OnePoint S) ↦ z t) hxy
  let code : FellerPath S → ℝ :=
    fun x ↦ MeasureTheory.embeddingReal (CadlagMap ℝ≥0 (OnePoint S)) (f x)
  have hcode : Function.Injective code :=
    (MeasureTheory.measurableEmbedding_embeddingReal (CadlagMap ℝ≥0 (OnePoint S))).injective.comp hf_inj
  have hreal (n : ℕ) : ∃ (W : Type v) (_ : MeasurableSpace W) (p : Measure W)
      (Y : W → FellerPath S), IsProbabilityMeasure p ∧ Measurable Y ∧
      p.map Y = (ν n).bind (Qn n) :=
    Kallenberg.Internal.FunctionalConvergence.PathLawTransport.exists_measure_map_eq_of_injective (D := FellerPath S) code hcode
      ((ν n).bind (Qn n))
  choose W mW p Y hp using hreal
  have hreal' : ∃ (W' : Type w) (_ : MeasurableSpace W') (p' : Measure W')
      (Y' : W' → FellerPath S), IsProbabilityMeasure p' ∧ Measurable Y' ∧
      p'.map Y' = ν'.bind Q :=
    Kallenberg.Internal.FunctionalConvergence.PathLawTransport.exists_measure_map_eq_of_injective (D := FellerPath S) code hcode
      (ν'.bind Q)
  choose W' mW' p' Y' hp' using hreal'
  have hprob : ∀ n, IsProbabilityMeasure (p n) := fun n ↦ (hp n).1
  have hprob' : IsProbabilityMeasure p' := hp'.1
  let X : ∀ n, W n → CadlagMap ℝ≥0 (OnePoint S) := fun n ω ↦ f (Y n ω)
  let Z : W' → CadlagMap ℝ≥0 (OnePoint S) := fun ω ↦ f (Y' ω)
  have hXm (n : ℕ) : Measurable (X n) := measurable_fellerPathToCadlag.comp (hp n).2.1
  have hZm : Measurable Z := measurable_fellerPathToCadlag.comp hp'.2.1
  have hX0m (n : ℕ) : Measurable fun ω ↦ X n ω 0 := measurable_cadlagMap_iff.1 (hXm n) 0
  have hZ0m : Measurable fun ω ↦ Z ω 0 := measurable_cadlagMap_iff.1 hZm 0
  choose F hF using fun n ↦
    isFellerProcess_of_map_eq (hQn n) (hp n).2.1 (hp n).2.2
  obtain ⟨F', hF'⟩ := isFellerProcess_of_map_eq hQ hp'.2.1 hp'.2.2
  have hFX : ∀ n, IsFellerProcess (Tn n) (fun t ω ↦ X n ω t) (F n) (p n) := by
    intro n
    simpa only [X, f, CadlagMap.coe_mk] using hF n
  have hFZ : IsFellerProcess T (fun t ω ↦ Z ω t) F' p' := by
    simpa only [Z, f, CadlagMap.coe_mk] using hF'
  have hX0eq (n : ℕ) : (p n).map (fun ω ↦ X n ω 0) = ν n := by
    have hcomp : (fun ω ↦ X n ω 0) = eval0 ∘ Y n := rfl
    rw [hcomp, ← Measure.map_map heval0m (hp n).2.1, (hp n).2.2]
    exact (Kallenberg.isFellerProcess_canonical (hQn n) (ν n)).2.1
  have hZ0eq : p'.map (fun ω ↦ Z ω 0) = ν' := by
    have hcomp : (fun ω ↦ Z ω 0) = eval0 ∘ Y' := rfl
    rw [hcomp, ← Measure.map_map heval0m hp'.2.1, hp'.2.2]
    exact (Kallenberg.isFellerProcess_canonical hQ ν').2.1
  have hstartXlift : ∀ n, ∀ᵐ ω ∂p n, X n ω 0 ∈ A := by
    intro n
    have h1 : ∀ᵐ x ∂(p n).map (fun ω ↦ X n ω 0), x ∈ A := by
      rw [hX0eq n]
      exact hνA n
    exact (ae_map_iff (hX0m n).aemeasurable hA).1 h1
  have hstartZlift : ∀ᵐ ω ∂p', Z ω 0 ∈ A := by
    have h1 : ∀ᵐ x ∂p'.map (fun ω ↦ Z ω 0), x ∈ A := by
      rw [hZ0eq]
      exact hν'A
    exact (ae_map_iff hZ0m.aemeasurable hA).1 h1
  have hconv0 : TendstoInDistribution (fun n ω ↦ X n ω 0) atTop (fun ω ↦ Z ω 0) p p' := by
    refine ⟨fun n ↦ (hX0m n).aemeasurable, hZ0m.aemeasurable, ?_⟩
    have ht := hνconv.tendsto
    have hfun : (fun n ↦
        (⟨(p n).map (fun ω ↦ X n ω 0), inferInstance⟩ :
          ProbabilityMeasure (OnePoint S))) =
        (fun n ↦ (⟨(ν n).map (fun x ↦ x), inferInstance⟩ :
          ProbabilityMeasure (OnePoint S))) := by
      funext n
      apply Subtype.ext
      change (p n).map (fun ω ↦ X n ω 0) = (ν n).map id
      rw [Measure.map_id]
      exact hX0eq n
    have hlim : (⟨p'.map (fun ω ↦ Z ω 0), inferInstance⟩ :
          ProbabilityMeasure (OnePoint S)) =
        (⟨ν'.map (fun x ↦ x), inferInstance⟩ :
          ProbabilityMeasure (OnePoint S)) := by
      apply Subtype.ext
      change p'.map (fun ω ↦ Z ω 0) = ν'.map id
      rw [Measure.map_id]
      exact hZ0eq
    rw [hfun, hlim]
    exact ht
  have hres := hFeller W mW p W' mW' p' F F' X Z hFX hFZ hstartXlift hstartZlift hconv0
  have hXmap (n : ℕ) : (p n).map (X n) = ((ν n).bind (Qn n)).map f := by
    have hcomp : X n = f ∘ Y n := rfl
    rw [hcomp, ← Measure.map_map measurable_fellerPathToCadlag (hp n).2.1, (hp n).2.2]
  have hZmap : p'.map Z = (ν'.bind Q).map f := by
    have hcomp : Z = f ∘ Y' := rfl
    rw [hcomp, ← Measure.map_map measurable_fellerPathToCadlag hp'.2.1, hp'.2.2]
  refine ⟨fun _ ↦ measurable_fellerPathToCadlag.aemeasurable, measurable_fellerPathToCadlag.aemeasurable, ?_⟩
  have ht := hres.tendsto
  have hfun : (fun n ↦
      (⟨(p n).map (X n), inferInstance⟩ :
        ProbabilityMeasure (CadlagMap ℝ≥0 (OnePoint S)))) =
      (fun n ↦ (⟨((ν n).bind (Qn n)).map f, inferInstance⟩ :
        ProbabilityMeasure (CadlagMap ℝ≥0 (OnePoint S)))) := by
    funext n
    exact Subtype.ext (hXmap n)
  have hlim : (⟨p'.map Z, inferInstance⟩ :
        ProbabilityMeasure (CadlagMap ℝ≥0 (OnePoint S))) =
      (⟨(ν'.bind Q).map f, inferInstance⟩ :
        ProbabilityMeasure (CadlagMap ℝ≥0 (OnePoint S))) :=
    Subtype.ext hZmap
  rw [hfun, hlim] at ht
  exact ht

end Kallenberg.Internal.FunctionalConvergence.CanonicalPaths

namespace Kallenberg.Internal.FunctionalConvergence

/-- Check of `FellerPathsTendstoFrom`: it is equivalent to the convergence in distribution of the
canonical mixtures for all convergent initial laws carried by `A`. -/
theorem fellerPathsTendstoFrom_iff_canonical {S : Type u} [TopologicalSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
    [BorelSpace (OnePoint S)] {Tn : ℕ → ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Qn : ℕ → Kernel (OnePoint S) (FellerPath S)}
    {Q : Kernel (OnePoint S) (FellerPath S)} [∀ n, IsMarkovKernel (Qn n)] [IsMarkovKernel Q]
    (hQn : ∀ n, IsFellerFamily (Tn n) (Qn n)) (hQ : IsFellerFamily T Q) {A : Set (OnePoint S)}
    (hA : MeasurableSet A) :
    FellerPathsTendstoFrom.{u, v, w} A Tn T ↔
      ∀ (ν : ℕ → Measure (OnePoint S)) (ν' : Measure (OnePoint S))
        [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ν'],
        (∀ n, ∀ᵐ x ∂ν n, x ∈ A) → (∀ᵐ x ∂ν', x ∈ A) →
          TendstoInDistribution (fun _ x ↦ x) atTop (fun x ↦ x) ν ν' →
            TendstoInDistribution (fun _ (x : FellerPath S) ↦
                (⟨x.1, x.2.isCadlag⟩ : CadlagMap ℝ≥0 (OnePoint S))) atTop
              (fun x : FellerPath S ↦ ⟨x.1, x.2.isCadlag⟩)
              (fun n ↦ (ν n).bind (Qn n)) (ν'.bind Q) :=
  ⟨CanonicalPaths.canonical_of_fellerPathsTendstoFrom hQn hQ hA,
    CanonicalPaths.fellerPathsTendstoFrom_of_canonical hQn hQ hA⟩

end Kallenberg.Internal.FunctionalConvergence

