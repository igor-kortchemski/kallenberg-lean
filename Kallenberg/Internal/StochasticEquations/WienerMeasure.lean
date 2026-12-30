/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
import Kallenberg.Internal.LargeDeviations.BrownianPathOscillations

/-! # Wiener measure on the path space

Used for the statements of `Kallenberg.StochasticEquations.FunctionalSolutions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticEquations

/-! ### Brownian motion under an image measure -/

/-- The image of a real Brownian motion under a measurable map is a Brownian motion iff its
composition with the map is one. The continuity set in the target is assumed measurable. -/
private theorem isBrownianReal_map_iff {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} {f : Ω → T} (hf : Measurable f)
    {Y : ℝ≥0 → T → ℝ} (hY : ∀ t, Measurable (Y t))
    (hcont : MeasurableSet {x : T | Continuous fun t ↦ Y t x}) :
    IsBrownianReal Y (P.map f) ↔ IsBrownianReal (fun t ω ↦ Y t (f ω)) P := by
  have hmeas (I : Finset ℝ≥0) : Measurable fun x : T ↦ I.restrict (fun t ↦ Y t x) :=
    measurable_pi_iff.2 fun i ↦ hY i.1
  have hlaw (I : Finset ℝ≥0) :
      HasLaw (fun x : T ↦ I.restrict (fun t ↦ Y t x)) (BrownianReal.projectiveFamily I) (P.map f) ↔
        HasLaw (fun ω : Ω ↦ I.restrict (fun t ↦ Y t (f ω))) (BrownianReal.projectiveFamily I) P := by
    constructor
    · intro h
      refine ⟨h.aemeasurable.comp_measurable hf, ?_⟩
      rw [← h.map_eq]
      exact (AEMeasurable.map_map_of_aemeasurable h.aemeasurable hf.aemeasurable).symm
    · intro h
      refine ⟨(hmeas I).aemeasurable, ?_⟩
      rw [AEMeasurable.map_map_of_aemeasurable (hmeas I).aemeasurable hf.aemeasurable]
      exact h.map_eq
  constructor
  · rintro ⟨hpre, hc⟩
    refine ⟨⟨fun I ↦ (hlaw I).1 (hpre.hasLaw I)⟩, ?_⟩
    exact ae_of_ae_map hf.aemeasurable hc
  · rintro ⟨hpre, hc⟩
    refine ⟨⟨fun I ↦ (hlaw I).2 (hpre.hasLaw I)⟩, ?_⟩
    exact (ae_map_iff hf.aemeasurable hcont).2 hc

/-- Independence of a family of measurable processes is preserved and reflected by a measurable map
on the parameter space. -/
private theorem iIndepFun_map_iff {Ω T ι α : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    [MeasurableSpace α] {P : Measure Ω} {f : Ω → T} (hf : Measurable f)
    {Z : ι → T → α} (hZ : ∀ i, Measurable (Z i)) :
    iIndepFun (fun i x ↦ Z i x) (P.map f) ↔
      iIndepFun (fun i ω ↦ Z i (f ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul, iIndepFun_iff_measure_inter_preimage_eq_mul]
  constructor
  · intro h S sets hsets
    have hm : MeasurableSet (⋂ i ∈ S, (Z i) ⁻¹' sets i) :=
      Finset.measurableSet_biInter S fun i hi ↦ (hZ i) (hsets i hi)
    have hpre : (⋂ i ∈ S, (fun ω ↦ Z i (f ω)) ⁻¹' sets i) =
        f ⁻¹' (⋂ i ∈ S, (Z i) ⁻¹' sets i) := by
      ext ω
      simp
    calc
      P (⋂ i ∈ S, (fun ω ↦ Z i (f ω)) ⁻¹' sets i)
          = P (f ⁻¹' (⋂ i ∈ S, (Z i) ⁻¹' sets i)) := by rw [hpre]
      _ = (P.map f) (⋂ i ∈ S, (Z i) ⁻¹' sets i) :=
          (Measure.map_apply_of_aemeasurable hf.aemeasurable hm).symm
      _ = ∏ i ∈ S, (P.map f) ((Z i) ⁻¹' sets i) := h S (sets := sets) hsets
      _ = ∏ i ∈ S, P ((fun ω ↦ Z i (f ω)) ⁻¹' sets i) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [Measure.map_apply_of_aemeasurable hf.aemeasurable ((hZ i) (hsets i hi))]
          rfl
  · intro h S sets hsets
    have hm : MeasurableSet (⋂ i ∈ S, (Z i) ⁻¹' sets i) :=
      Finset.measurableSet_biInter S fun i hi ↦ (hZ i) (hsets i hi)
    have hpre : (⋂ i ∈ S, (fun ω ↦ Z i (f ω)) ⁻¹' sets i) =
        f ⁻¹' (⋂ i ∈ S, (Z i) ⁻¹' sets i) := by
      ext ω
      simp
    calc
      (P.map f) (⋂ i ∈ S, (Z i) ⁻¹' sets i)
          = P (f ⁻¹' (⋂ i ∈ S, (Z i) ⁻¹' sets i)) :=
              Measure.map_apply_of_aemeasurable hf.aemeasurable hm
      _ = P (⋂ i ∈ S, (fun ω ↦ Z i (f ω)) ⁻¹' sets i) := by rw [hpre]
      _ = ∏ i ∈ S, P ((fun ω ↦ Z i (f ω)) ⁻¹' sets i) := h S (sets := sets) hsets
      _ = ∏ i ∈ S, (P.map f) ((Z i) ⁻¹' sets i) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          rw [Measure.map_apply_of_aemeasurable hf.aemeasurable ((hZ i) (hsets i hi))]
          rfl

/-- A process with values in `ℝ^ι` is a Brownian motion under an image measure iff its composition
with the measurable map is one. The coordinate continuity sets in the target are assumed
measurable. -/
theorem isBrownianVec_map_iff {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    {P : Measure Ω} {f : Ω → T} (hf : Measurable f) {ι : Type*} [Fintype ι]
    {Y : ℝ≥0 → T → EuclideanSpace ℝ ι} (hY : ∀ t, Measurable (Y t))
    (hcont : ∀ i, MeasurableSet {x : T | Continuous fun t ↦ (Y t x) i}) :
    IsBrownianVec Y (P.map f) ↔ IsBrownianVec (fun t ω ↦ Y t (f ω)) P := by
  have hreal (i : ι) :
      IsBrownianReal (fun t x ↦ Y t x i) (P.map f) ↔
        IsBrownianReal (fun t ω ↦ Y t (f ω) i) P := by
    refine isBrownianReal_map_iff hf ?_ (hcont i)
    intro t
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hY t)
  have hZ (i : ι) : Measurable fun x : T ↦ (fun t : ℝ≥0 ↦ Y t x i) :=
    measurable_pi_iff.2 fun t ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hY t)
  have hind : iIndepFun (fun i x (t : ℝ≥0) ↦ Y t x i) (P.map f) ↔
      iIndepFun (fun i ω (t : ℝ≥0) ↦ Y t (f ω) i) P :=
    iIndepFun_map_iff hf hZ
  constructor
  · intro h
    exact ⟨fun i ↦ (hreal i).1 (h.isBrownianReal i), hind.1 h.iIndepFun⟩
  · intro h
    exact ⟨fun i ↦ (hreal i).2 (h.isBrownianReal i), hind.2 h.iIndepFun⟩

/-- A Brownian motion on the path space, pulled back along a measurable map into the path space,
is a Brownian motion on the source. -/
theorem isBrownianVec_eval_map_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ι : Type*}
    [Fintype ι] {β : Ω → C(ℝ≥0, EuclideanSpace ℝ ι)} (hβ : Measurable β) :
    IsBrownianVec (fun t (w : C(ℝ≥0, EuclideanSpace ℝ ι)) ↦ w t) (P.map β) ↔
      IsBrownianVec (fun t ω ↦ β ω t) P := by
  refine isBrownianVec_map_iff (f := β) (Y := fun t w ↦ w t) hβ ?_ ?_
  · intro t
    exact ContinuousMap.measurable_eval t
  · intro i
    have hset : {w : C(ℝ≥0, EuclideanSpace ℝ ι) | Continuous fun t ↦ (w t) i} = Set.univ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp w.continuous
    rw [hset]
    exact MeasurableSet.univ

/-! ### Wiener measure -/

/-- There is a probability measure on the path space under which the evaluation process is a
Brownian motion in `ℝ^r`. -/
private theorem exists_isBrownianVec_eval (r : ℕ) :
    ∃ W : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin r)),
      IsProbabilityMeasure W ∧ IsBrownianVec (fun t w ↦ w t) W := by
  obtain ⟨Ω, mΩ, P, B, hP, hBm, -, hBc, hB⟩ :=
    Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous r
  let β : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)) := fun ω ↦ ⟨fun t ↦ B t ω, hBc ω⟩
  have hβ : Measurable β := ContinuousMap.measurable_iff_eval.2 hBm
  refine ⟨P.map β, ?_, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff hβ.aemeasurable).2 hP
  · exact (isBrownianVec_eval_map_iff hβ).2 hB

/-- Two measures on the path space under which the evaluation process is a Brownian motion are
equal. -/
private theorem eq_of_isBrownianVec_eval {r : ℕ}
    {W W' : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    (hW : IsBrownianVec (fun t w ↦ w t) W)
    (hW' : IsBrownianVec (fun t w ↦ w t) W') : W = W' := by
  have h := Kallenberg.Internal.LargeDeviations.map_continuousMap_eq_of_isBrownianVec
    (P := W) (W := fun w ↦ w) (P' := W') (W' := fun w ↦ w) (by simpa using hW) (by simpa using hW')
  simpa using h

/-- Check of `IsUniversallyAdapted`: there is exactly one law `W` of Brownian motion in `ℝ^r` on
the path space, the Wiener measure. -/
theorem existsUnique_isBrownianVec_eval (r : ℕ) :
    ∃! W : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin r)),
      IsProbabilityMeasure W ∧ IsBrownianVec (fun t w ↦ w t) W := by
  obtain ⟨W, hWprob, hW⟩ := exists_isBrownianVec_eval r
  refine ⟨W, ⟨hWprob, hW⟩, fun W' ⟨_, hW'⟩ ↦ ?_⟩
  exact eq_of_isBrownianVec_eval hW' hW

end Kallenberg.Internal.StochasticEquations
