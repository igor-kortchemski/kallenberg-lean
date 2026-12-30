/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Internal.FunctionalConvergence.PathLawTransport
public import Kallenberg.Internal.FunctionalConvergence.CanonicalPaths
import Kallenberg.FunctionalConvergence.PathSpaceChecks
import Kallenberg.Markov.Recurrence
import Kallenberg.Feller.Regularization
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! # Auxiliary results: Floor paths and canonical chain mixtures

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.MarkovChainLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u v w

namespace Kallenberg.Internal.FunctionalConvergence

/-- Check of `MarkovChainPathsTendstoFrom`: for every sequence `y` and every `h ≥ 0`, the path
`t ↦ y [t / h]` is right-continuous with left limits. So the processes `X n` of the definition
exist, for all chains. -/
theorem isCadlag_comp_floor_div {E : Type*} [TopologicalSpace E] (y : ℕ → E) (h : ℝ≥0) :
    IsCadlag fun t : ℝ≥0 ↦ y ⌊t / h⌋₊ := by
  by_cases hh : h = 0
  · subst hh
    have hconst : (fun t : ℝ≥0 ↦ y ⌊t / (0 : ℝ≥0)⌋₊) = fun _ ↦ y 0 := by
      funext t
      simp
    rw [hconst]
    exact IsCadlag.const
  · have hpos : 0 < h := pos_iff_ne_zero.2 hh
    refine ⟨?_, ?_⟩
    · intro a
      let m := ⌊a / h⌋₊
      have hm_le : (m : ℝ≥0) * h ≤ a := (le_div_iff₀ hpos).1 (Nat.floor_le zero_le)
      have ha_h_lt : a / h < (m : ℝ≥0) + 1 := by
        simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (a / h)
      have ha_lt : a < ((m + 1 : ℕ) : ℝ≥0) * h := by
        rw [Nat.cast_add, Nat.cast_one]
        exact (div_lt_iff₀ hpos).1 (by simpa [Nat.cast_add, Nat.cast_one] using ha_h_lt)
      have hev : ∀ᶠ t in 𝓝[>] a, y ⌊t / h⌋₊ = y m := by
        filter_upwards [Ioo_mem_nhdsGT ha_lt] with t ht
        have hle : (m : ℝ≥0) ≤ t / h := (le_div_iff₀ hpos).2 (hm_le.trans ht.1.le)
        have hlt : t / h < (m : ℝ≥0) + 1 := by
          have h' : t / h < ((m + 1 : ℕ) : ℝ≥0) := (div_lt_iff₀ hpos).2 ht.2
          simpa only [Nat.cast_add, Nat.cast_one] using h'
        have hm : ⌊t / h⌋₊ = m := (Nat.floor_eq_iff zero_le).2 ⟨hle, hlt⟩
        rw [hm]
      exact (continuous_const : Continuous fun _ : ℝ≥0 ↦ y m).continuousWithinAt.congr_of_eventuallyEq hev (by simp [m])
    · intro a
      by_cases ha0 : a = 0
      · subst ha0
        refine ⟨y 0, ?_⟩
        have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
          rw [show Set.Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]
        rw [hbot]
        exact tendsto_bot
      · let m := ⌊a / h⌋₊
        have hm_le : (m : ℝ≥0) * h ≤ a := (le_div_iff₀ hpos).1 (Nat.floor_le zero_le)
        have ha_h_lt : a / h < (m : ℝ≥0) + 1 := by
          simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (a / h)
        rcases eq_or_lt_of_le hm_le with hmul_eq | hmul_lt
        · -- a = m * h, with m > 0
          have hm_ne : m ≠ 0 := by
            intro hm0
            rw [hm0, Nat.cast_zero, zero_mul] at hmul_eq
            exact ha0 hmul_eq.symm
          let k := m - 1
          have hmk : m = k + 1 := (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hm_ne)).symm
          have hk_lt : (k : ℝ≥0) * h < a := by
            have : a = (k : ℝ≥0) * h + h := by
              rw [← hmul_eq, hmk, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            rw [this]
            exact lt_add_of_pos_right _ hpos
          refine ⟨y k, ?_⟩
          refine Tendsto.congr' ?_ tendsto_const_nhds
          filter_upwards [Ioo_mem_nhdsLT hk_lt] with t ht
          have hle : (k : ℝ≥0) ≤ t / h := (le_div_iff₀ hpos).2 ht.1.le
          have hlt : t / h < (k : ℝ≥0) + 1 := by
            have h1 : t / h < a / h := div_lt_div_of_pos_right ht.2 hpos
            have h2 : a / h ≤ (m : ℝ≥0) := by
              rw [← hmul_eq, mul_div_cancel_right₀ _ hpos.ne']
            rw [hmk, Nat.cast_add, Nat.cast_one] at h2
            exact h1.trans_le h2
          have hfloor : ⌊t / h⌋₊ = k := (Nat.floor_eq_iff zero_le).2 ⟨hle, hlt⟩
          rw [hfloor]
        · -- m * h < a
          refine ⟨y m, ?_⟩
          refine Tendsto.congr' ?_ tendsto_const_nhds
          filter_upwards [Ioo_mem_nhdsLT hmul_lt] with t ht
          have hle : (m : ℝ≥0) ≤ t / h := (le_div_iff₀ hpos).2 ht.1.le
          have hlt : t / h < (m : ℝ≥0) + 1 := by
            have h1 : t / h < a / h := div_lt_div_of_pos_right ht.2 hpos
            exact h1.trans ha_h_lt
          have hfloor : ⌊t / h⌋₊ = m := (Nat.floor_eq_iff zero_le).2 ⟨hle, hlt⟩
          rw [hfloor]

namespace ChainModels

/-- The canonical floor interpolation `y ↦ (t ↦ y [t / h])` is measurable for the σ-field of the
evaluations. -/
private lemma measurable_floorMap {S : Type u} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {h : ℕ → ℝ≥0}
    {X : ℕ → (ℕ → S) → CadlagMap ℝ≥0 (OnePoint S)}
    (hX : ∀ n y t, X n y t = (y ⌊t / h n⌋₊ : OnePoint S)) :
    ∀ n, Measurable (X n) := by
  intro n
  rw [Kallenberg.measurable_cadlagMap_iff]
  intro t
  have hfun : (fun y : ℕ → S ↦ X n y t) = fun y ↦ (y ⌊t / h n⌋₊ : OnePoint S) := by
    funext y
    exact hX n y t
  rw [hfun]
  exact (OnePoint.continuous_coe.measurable).comp (measurable_pi_apply _)

/-- The path-convergence property implies convergence of the canonical mixtures. -/
private lemma canonical_of_markovChainPathsTendstoFrom {S : Type u} [TopologicalSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
    [BorelSpace (OnePoint S)] [MeasurableSpace S] [BorelSpace S]
    {κ : ℕ → Kernel S S} [∀ n, IsMarkovKernel (κ n)]
    {h : ℕ → ℝ≥0} {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {Q : Kernel (OnePoint S) (FellerPath S)} [IsMarkovKernel Q] (hQ : IsFellerFamily T Q)
    {A : Set (OnePoint S)} (hA : MeasurableSet A)
    {X : ℕ → (ℕ → S) → CadlagMap ℝ≥0 (OnePoint S)}
    (hX : ∀ n y t, X n y t = (y ⌊t / h n⌋₊ : OnePoint S))
    (hM : MarkovChainPathsTendstoFrom.{u, v, w} A κ h T) :
    ∀ (ν : ℕ → Measure S) (ν' : Measure (OnePoint S)) [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ν'],
      (∀ᵐ x ∂ν', x ∈ A) →
        TendstoInDistribution (fun _ (x : S) ↦ (x : OnePoint S)) atTop (fun x ↦ x) ν ν' →
          TendstoInDistribution X atTop (fun x : FellerPath S ↦ (⟨x.1, x.2.isCadlag⟩ : CadlagMap ℝ≥0 (OnePoint S)))
            (fun n ↦ (ν n).bind (κ n).pathKernel) (ν'.bind Q) := by
  classical
  intro ν ν' hνprob hν'prob hν'A hνconv
  let f : FellerPath S → CadlagMap ℝ≥0 (OnePoint S) :=
    fun x ↦ ⟨x.1, x.2.isCadlag⟩
  have hXm : ∀ n, Measurable (X n) := measurable_floorMap hX
  let coePath : (ℕ → S) → (ℕ → OnePoint S) := fun y i ↦ (y i : OnePoint S)
  have hcoePath_inj : Function.Injective coePath := by
    intro y z hyz
    funext i
    exact OnePoint.coe_injective (congrFun hyz i)
  let codePath : (ℕ → S) → ℝ := fun y ↦
    MeasureTheory.embeddingReal (ℕ → OnePoint S) (coePath y)
  have hcodePath : Function.Injective codePath :=
    (MeasureTheory.measurableEmbedding_embeddingReal (ℕ → OnePoint S)).injective.comp hcoePath_inj
  have hreal (n : ℕ) : ∃ (W : Type v) (_ : MeasurableSpace W) (p : Measure W) (Y : W → (ℕ → S)),
      IsProbabilityMeasure p ∧ Measurable Y ∧ p.map Y = (ν n).bind (κ n).pathKernel :=
    Kallenberg.Internal.FunctionalConvergence.PathLawTransport.exists_measure_map_eq_of_injective (D := ℕ → S) codePath hcodePath
      ((ν n).bind (κ n).pathKernel)
  choose W mW p Y hp using hreal
  have hprob : ∀ n, IsProbabilityMeasure (p n) := fun n ↦ (hp n).1
  have hpathLaw (n : ℕ) :
      IsPathLaw (fun i j ↦ κ n ^ (j - i)) (ν n) ((ν n).bind (κ n).pathKernel) :=
    (ProbabilityTheory.Kernel.isPathLaw_iff_eq_bind_pathKernel (κ n) (ν n) _).2 rfl
  let Ycoord : ∀ n, ℕ → W n → S := fun n i ω ↦ (Y n ω) i
  choose F hF using fun n ↦
    Kallenberg.Internal.FunctionalConvergence.PathLawTransport.exists_hasTransitionKernels_comp_of_map_eq (I := ℕ) (E := S)
      (W := W n) (D := ℕ → S) (p := p n) (q := (ν n).bind (κ n).pathKernel)
      (m := mW n) (Y := Y n) (hp n).2.1 (hp n).2.2
      (X := fun i (y : ℕ → S) ↦ y i) (F := Filtration.piLE)
      (K := fun i j ↦ κ n ^ (j - i)) (hpathLaw n).hasTransitionKernels
  let Xlift : ∀ n, W n → CadlagMap ℝ≥0 (OnePoint S) := fun n ω ↦ X n (Y n ω)
  have hXlift_floor : ∀ n, ∀ᵐ ω ∂p n, ∀ t,
      Xlift n ω t = (Ycoord n ⌊t / h n⌋₊ ω : OnePoint S) := by
    intro n
    filter_upwards with ω t
    exact hX n (Y n ω) t
  let codeF : FellerPath S → ℝ := fun x ↦
    MeasureTheory.embeddingReal (CadlagMap ℝ≥0 (OnePoint S)) (f x)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext t
    exact congrArg (fun z : CadlagMap ℝ≥0 (OnePoint S) ↦ z t) hxy
  have hcodeF : Function.Injective codeF :=
    (MeasureTheory.measurableEmbedding_embeddingReal (CadlagMap ℝ≥0 (OnePoint S))).injective.comp hf_inj
  have hreal' : ∃ (W' : Type w) (_ : MeasurableSpace W') (p' : Measure W') (Y' : W' → FellerPath S),
      IsProbabilityMeasure p' ∧ Measurable Y' ∧ p'.map Y' = ν'.bind Q :=
    Kallenberg.Internal.FunctionalConvergence.PathLawTransport.exists_measure_map_eq_of_injective (D := FellerPath S) codeF hcodeF (ν'.bind Q)
  choose W' mW' p' Y' hp' using hreal'
  have hprob' : IsProbabilityMeasure p' := hp'.1
  have hcanQ := Kallenberg.isFellerProcess_canonical hQ ν'
  obtain ⟨μQ, hμQ, htransQ⟩ := hcanQ.2.2.exists_kernels
  obtain ⟨F', hF'⟩ :=
    Kallenberg.Internal.FunctionalConvergence.PathLawTransport.exists_hasTransitionKernels_comp_of_map_eq (I := ℝ≥0) (E := OnePoint S)
      (W := W') (D := FellerPath S) (p := p') (q := ν'.bind Q) (m := mW')
      (Y := Y') hp'.2.1 hp'.2.2
      (X := fun t (x : FellerPath S) ↦ x.1 t) (F := fellerFiltration S)
      (K := fun s t ↦ μQ (t - s)) htransQ
  let Zlift : W' → CadlagMap ℝ≥0 (OnePoint S) := fun ω ↦ f (Y' ω)
  have hZproc : IsFellerProcess T (fun t ω ↦ Zlift ω t) F' p' := by
    refine { isFellerSemigroup := hcanQ.2.2.isFellerSemigroup, exists_kernels := ⟨μQ, hμQ, ?_⟩ }
    simpa only [Zlift, f, Function.comp_def, CadlagMap.coe_mk] using hF'
  let eval0 : FellerPath S → OnePoint S := fun x ↦ x.1 0
  have heval0m : Measurable eval0 := (measurable_pi_apply 0).comp measurable_subtype_coe
  have hZ0eq : p'.map (fun ω ↦ Zlift ω 0) = ν' := by
    have hcomp : (fun ω ↦ Zlift ω 0) = eval0 ∘ Y' := rfl
    rw [hcomp, ← Measure.map_map heval0m hp'.2.1, hp'.2.2]
    simpa [eval0] using hcanQ.2.1
  have hZ0m : Measurable fun ω : W' ↦ Zlift ω 0 := by
    have hcomp : (fun ω ↦ Zlift ω 0) = eval0 ∘ Y' := rfl
    rw [hcomp]
    exact heval0m.comp hp'.2.1
  have hZA : ∀ᵐ ω ∂p', Zlift ω 0 ∈ A := by
    have h1 : ∀ᵐ x ∂p'.map (fun ω ↦ Zlift ω 0), x ∈ A := by
      rw [hZ0eq]
      exact hν'A
    exact (MeasureTheory.ae_map_iff hZ0m.aemeasurable hA).1 h1
  have hY0m (n : ℕ) : Measurable fun ω ↦ (Y n ω) 0 := (measurable_pi_apply 0).comp (hp n).2.1
  have hY0eq (n : ℕ) : (p n).map (fun ω ↦ (Y n ω) 0) = ν n := by
    have hcomp : (fun ω ↦ (Y n ω) 0) = (fun y : ℕ → S ↦ y 0) ∘ Y n := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply 0) (hp n).2.1, (hp n).2.2]
    simpa using (hpathLaw n).map_bot
  have hY0coe_eq (n : ℕ) :
      (p n).map (fun ω ↦ (Ycoord n 0 ω : OnePoint S)) =
        (ν n).map (fun x : S ↦ (x : OnePoint S)) := by
    have hcomp : (fun ω ↦ (Ycoord n 0 ω : OnePoint S)) =
        (fun x : S ↦ (x : OnePoint S)) ∘ (fun ω ↦ (Y n ω) 0) := rfl
    rw [hcomp, ← Measure.map_map OnePoint.continuous_coe.measurable (hY0m n), hY0eq n]
  have hconv0 : TendstoInDistribution (fun n ω ↦ (Ycoord n 0 ω : OnePoint S)) atTop
      (fun ω ↦ Zlift ω 0) p p' := by
    refine ⟨fun n ↦ ?_, hZ0m.aemeasurable, ?_⟩
    · exact ((OnePoint.continuous_coe.measurable).comp (hY0m n)).aemeasurable
    · have ht := hνconv.tendsto
      have hfun : (fun n ↦
          (⟨(p n).map (fun ω ↦ (Ycoord n 0 ω : OnePoint S)), inferInstance⟩ :
            ProbabilityMeasure (OnePoint S))) =
          (fun n ↦
          (⟨(ν n).map (fun x : S ↦ (x : OnePoint S)), inferInstance⟩ :
            ProbabilityMeasure (OnePoint S))) := by
        funext n
        exact Subtype.ext (hY0coe_eq n)
      have hlim : (⟨p'.map (fun ω ↦ Zlift ω 0), inferInstance⟩ :
            ProbabilityMeasure (OnePoint S)) =
          (⟨ν'.map id, inferInstance⟩ : ProbabilityMeasure (OnePoint S)) := by
        apply Subtype.ext
        change p'.map (fun ω ↦ Zlift ω 0) = ν'.map id
        rw [hZ0eq, Measure.map_id]
      rw [hfun, hlim]
      exact ht
  have hres := hM W mW p W' mW' p' F F' Ycoord Xlift Zlift
    (fun n ↦ hF n) hXlift_floor hZproc hZA hconv0
  have hXmap (n : ℕ) :
      (p n).map (Xlift n) = ((ν n).bind (κ n).pathKernel).map (X n) := by
    have hcomp : Xlift n = X n ∘ Y n := rfl
    rw [hcomp, ← Measure.map_map (hXm n) (hp n).2.1, (hp n).2.2]
  have hZmap : p'.map Zlift = (ν'.bind Q).map f := by
    have hcomp : Zlift = f ∘ Y' := rfl
    rw [hcomp, ← Measure.map_map CanonicalPaths.measurable_fellerPathToCadlag hp'.2.1, hp'.2.2]
  refine ⟨fun n ↦ (hXm n).aemeasurable, CanonicalPaths.measurable_fellerPathToCadlag.aemeasurable, ?_⟩
  have ht := hres.tendsto
  have hfun : (fun n ↦ (⟨(p n).map (Xlift n), inferInstance⟩ :
      ProbabilityMeasure (CadlagMap ℝ≥0 (OnePoint S)))) =
      (fun n ↦ (⟨((ν n).bind (κ n).pathKernel).map (X n), inferInstance⟩ :
      ProbabilityMeasure (CadlagMap ℝ≥0 (OnePoint S)))) := by
    funext n
    exact Subtype.ext (hXmap n)
  have hlim : (⟨p'.map Zlift, inferInstance⟩ :
      ProbabilityMeasure (CadlagMap ℝ≥0 (OnePoint S))) =
      (⟨(ν'.bind Q).map f, inferInstance⟩ :
      ProbabilityMeasure (CadlagMap ℝ≥0 (OnePoint S))) :=
    Subtype.ext hZmap
  rw [hfun, hlim] at ht
  exact ht

/-- Convergence of the canonical mixtures implies the path-convergence property for arbitrary
realizations. -/
private lemma markovChainPathsTendstoFrom_of_canonical {S : Type u} [TopologicalSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
    [BorelSpace (OnePoint S)] [MeasurableSpace S] [BorelSpace S]
    {κ : ℕ → Kernel S S} [∀ n, IsMarkovKernel (κ n)]
    {h : ℕ → ℝ≥0} {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {Q : Kernel (OnePoint S) (FellerPath S)} [IsMarkovKernel Q] (hQ : IsFellerFamily T Q)
    {A : Set (OnePoint S)} (hA : MeasurableSet A)
    {X : ℕ → (ℕ → S) → CadlagMap ℝ≥0 (OnePoint S)}
    (hX : ∀ n y t, X n y t = (y ⌊t / h n⌋₊ : OnePoint S))
    (hcan : ∀ (ν : ℕ → Measure S) (ν' : Measure (OnePoint S))
      [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ν'],
      (∀ᵐ x ∂ν', x ∈ A) →
        TendstoInDistribution (fun _ (x : S) ↦ (x : OnePoint S)) atTop (fun x ↦ x) ν ν' →
          TendstoInDistribution X atTop (fun x : FellerPath S ↦ (⟨x.1, x.2.isCadlag⟩ : CadlagMap ℝ≥0 (OnePoint S)))
            (fun n ↦ (ν n).bind (κ n).pathKernel) (ν'.bind Q)) :
    MarkovChainPathsTendstoFrom.{u, v, w} A κ h T := by
  classical
  intro Ω m P Ω' m' P' hP hP' F F' Y X' Z hY hXfloor hZproc hZA h0
  let pathY : ∀ n, Ω n → (ℕ → S) := fun n ω i ↦ Y n i ω
  let ν : ℕ → Measure S := fun n ↦ (P n).map (Y n 0)
  let ν' : Measure (OnePoint S) := P'.map (fun ω ↦ Z ω 0)
  let f : FellerPath S → CadlagMap ℝ≥0 (OnePoint S) :=
    fun x ↦ ⟨x.1, x.2.isCadlag⟩
  have hZlaw : Measurable Z ∧ P'.map Z = ((P'.map (fun ω ↦ Z ω 0)).bind Q).map f :=
    Kallenberg.Internal.FunctionalConvergence.CanonicalPaths.measurable_and_map_eq_canonical hQ hZproc
  have hZ0m : Measurable fun ω ↦ Z ω 0 :=
    Kallenberg.measurable_cadlagMap_iff.1 hZlaw.1 0
  have hν'A : ∀ᵐ x ∂ν', x ∈ A := (MeasureTheory.ae_map_iff hZ0m.aemeasurable hA).2 hZA
  have hνconv : TendstoInDistribution (fun _ (x : S) ↦ (x : OnePoint S)) atTop (fun x ↦ x) ν ν' := by
    refine ⟨fun _ ↦ (OnePoint.continuous_coe.measurable).aemeasurable,
      measurable_id.aemeasurable, ?_⟩
    have ht := h0.tendsto
    have hfun : (fun n ↦
        (⟨(P n).map (fun ω ↦ (Y n 0 ω : OnePoint S)), inferInstance⟩ :
          ProbabilityMeasure (OnePoint S))) =
        (fun n ↦
        (⟨(ν n).map (fun x : S ↦ (x : OnePoint S)), inferInstance⟩ :
          ProbabilityMeasure (OnePoint S))) := by
      funext n
      apply Subtype.ext
      change (P n).map (fun ω ↦ (Y n 0 ω : OnePoint S)) =
        (ν n).map (fun x : S ↦ (x : OnePoint S))
      have hcomp : (fun ω ↦ (Y n 0 ω : OnePoint S)) =
          (fun x : S ↦ (x : OnePoint S)) ∘ (Y n 0) := rfl
      rw [hcomp, ← Measure.map_map OnePoint.continuous_coe.measurable (hY n).adapted.measurable]
    have hlim : (⟨P'.map (fun ω ↦ Z ω 0), inferInstance⟩ :
          ProbabilityMeasure (OnePoint S)) =
        (⟨ν'.map id, inferInstance⟩ : ProbabilityMeasure (OnePoint S)) := by
      apply Subtype.ext
      change P'.map (fun ω ↦ Z ω 0) = ν'.map id
      rw [Measure.map_id]
    rw [hfun, hlim] at ht
    exact ht
  have hXm : ∀ n, Measurable (X n) := measurable_floorMap hX
  have hpathY_meas (n : ℕ) : Measurable (pathY n) := by
    rw [measurable_pi_iff]
    intro i
    exact (hY n).adapted.measurable
  have hpathlaw (n : ℕ) :
      (P n).map (pathY n) = (ν n).bind (κ n).pathKernel := by
    have h := Kallenberg.map_path_eq_bind_pathKernel (κ := κ n) (X := Y n) (𝓕 := F n) (hY n)
    simpa [pathY, ν] using h
  have hae (n : ℕ) : X' n =ᵐ[P n] (X n ∘ pathY n) := by
    filter_upwards [hXfloor n] with ω hω
    apply CadlagMap.ext
    intro t
    rw [hω t]
    exact (hX n (pathY n ω) t).symm
  have hXmap (n : ℕ) : (P n).map (X' n) = ((ν n).bind (κ n).pathKernel).map (X n) := by
    rw [Measure.map_congr (hae n), ← Measure.map_map (hXm n) (hpathY_meas n), hpathlaw n]
  have hX'm (n : ℕ) : AEMeasurable (X' n) (P n) :=
    ((hXm n).comp (hpathY_meas n)).aemeasurable.congr (hae n).symm
  have hZmap : P'.map Z = (ν'.bind Q).map f := by
    simpa [ν'] using hZlaw.2
  have hcanRes := hcan ν ν' hν'A hνconv
  refine ⟨hX'm, hZlaw.1.aemeasurable, ?_⟩
  have ht := hcanRes.tendsto
  have hfun : (fun n ↦
      (⟨((ν n).bind (κ n).pathKernel).map (X n), inferInstance⟩ :
        ProbabilityMeasure (CadlagMap ℝ≥0 (OnePoint S)))) =
      (fun n ↦
      (⟨(P n).map (X' n), inferInstance⟩ :
        ProbabilityMeasure (CadlagMap ℝ≥0 (OnePoint S)))) := by
    funext n
    apply Subtype.ext
    change ((ν n).bind (κ n).pathKernel).map (X n) = (P n).map (X' n)
    exact (hXmap n).symm
  have hlim : (⟨(ν'.bind Q).map f, inferInstance⟩ :
        ProbabilityMeasure (CadlagMap ℝ≥0 (OnePoint S))) =
      (⟨P'.map Z, inferInstance⟩ :
        ProbabilityMeasure (CadlagMap ℝ≥0 (OnePoint S))) := by
    apply Subtype.ext
    change (ν'.bind Q).map f = P'.map Z
    exact hZmap.symm
  rw [hfun, hlim] at ht
  exact ht

end ChainModels

open ChainModels in
/-- Check of `MarkovChainPathsTendstoFrom`: it is a property of the path laws of the chains and of
the canonical laws of the semigroup. -/
theorem markovChainPathsTendstoFrom_iff_canonical {S : Type u} [TopologicalSpace S]
    [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
    [BorelSpace (OnePoint S)] [MeasurableSpace S] [BorelSpace S]
    {κ : ℕ → Kernel S S} [∀ n, IsMarkovKernel (κ n)]
    {h : ℕ → ℝ≥0} {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {Q : Kernel (OnePoint S) (FellerPath S)} [IsMarkovKernel Q] (hQ : IsFellerFamily T Q)
    {A : Set (OnePoint S)} (hA : MeasurableSet A)
    {X : ℕ → (ℕ → S) → CadlagMap ℝ≥0 (OnePoint S)}
    (hX : ∀ n y t, X n y t = (y ⌊t / h n⌋₊ : OnePoint S)) :
    MarkovChainPathsTendstoFrom.{u, v, w} A κ h T ↔
      ∀ (ν : ℕ → Measure S) (ν' : Measure (OnePoint S)) [∀ n, IsProbabilityMeasure (ν n)]
        [IsProbabilityMeasure ν'],
        (∀ᵐ x ∂ν', x ∈ A) →
          TendstoInDistribution (fun _ (x : S) ↦ (x : OnePoint S)) atTop (fun x ↦ x) ν ν' →
            TendstoInDistribution X atTop
              (fun x : FellerPath S ↦ (⟨x.1, x.2.isCadlag⟩ : CadlagMap ℝ≥0 (OnePoint S)))
              (fun n ↦ (ν n).bind (κ n).pathKernel) (ν'.bind Q) :=
  ⟨canonical_of_markovChainPathsTendstoFrom hQ hA hX,
    markovChainPathsTendstoFrom_of_canonical hQ hA hX⟩

end Kallenberg.Internal.FunctionalConvergence
