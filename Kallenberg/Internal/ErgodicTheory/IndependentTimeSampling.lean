/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing

/-! # Auxiliary results: The law of a sample at independent times

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SamplingLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [MeasurableSpace T]

/-- Sampling a jointly measurable process at independent times gives the product sampling law. -/
theorem hasLaw_sample_of_indep {Ω : Type*} {𝓖 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (h𝓖 : 𝓖 ≤ m) {X : T → Ω → S}
    (hX : Measurable[MeasurableSpace.prod inferInstance 𝓖] fun q : T × Ω ↦ X q.1 q.2)
    {τ : ℕ → Ω → T} (hτ : ∀ i, Measurable[m] (τ i))
    (hind : Indep 𝓖 (MeasurableSpace.comap (fun ω i ↦ τ i ω) inferInstance) P) :
    HasLaw (fun ω i ↦ X (τ i ω) ω) (sampleLaw X P (P.map fun ω i ↦ τ i ω)) P := by
  have hτ' : Measurable[m] (fun ω i ↦ τ i ω) := measurable_pi_iff.mpr hτ
  have hι : @Measurable Ω Ω m 𝓖 id := measurable_id'' h𝓖
  have hΦ : @Measurable (Ω × (ℕ → T)) (ℕ → S) (MeasurableSpace.prod 𝓖 inferInstance)
      inferInstance (fun q ↦ fun i ↦ X (q.2 i) q.1) := by
    refine (@measurable_pi_iff (Ω × (ℕ → T)) ℕ (fun _ ↦ S)
      (MeasurableSpace.prod 𝓖 inferInstance) (fun _ ↦ inferInstance)
      (fun q i ↦ X (q.2 i) q.1)).mpr ?_
    intro i
    have hcoord : @Measurable (Ω × (ℕ → T)) (T × Ω)
        (MeasurableSpace.prod 𝓖 inferInstance) (MeasurableSpace.prod inferInstance 𝓖)
        (fun q ↦ (q.2 i, q.1)) := by
      exact (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)
    intro A hA
    exact hcoord (hX hA)
  have hsample : Measurable[m] (fun ω i ↦ X (τ i ω) ω) := by
    rw [measurable_pi_iff]
    intro i
    exact hX.comp ((hτ i).prodMk (measurable_id'' h𝓖))
  have hindfun : @IndepFun Ω Ω (ℕ → T) m 𝓖 inferInstance id (fun ω i ↦ τ i ω) P := by
    apply (@IndepFun_iff_Indep Ω Ω (ℕ → T) m 𝓖 inferInstance id (fun ω i ↦ τ i ω) P).mpr
    simpa only [MeasurableSpace.comap_id] using hind
  have hpair : @Measure.map Ω (Ω × (ℕ → T)) m (MeasurableSpace.prod 𝓖 inferInstance)
      (fun ω ↦ (id ω, fun i ↦ τ i ω)) P =
      @Measure.prod Ω (ℕ → T) 𝓖 inferInstance (@Measure.map Ω Ω m 𝓖 id P)
        (P.map fun ω i ↦ τ i ω) :=
    (indepFun_iff_map_prod_eq_prod_map_map
      (@Measurable.aemeasurable Ω Ω m 𝓖 id P hι) hτ'.aemeasurable).mp hindfun
  let mapτ_isProbabilityMeasure : IsProbabilityMeasure (P.map fun ω i ↦ τ i ω) :=
    (Measure.isProbabilityMeasure_map_iff hτ'.aemeasurable).mpr inferInstance
  refine ⟨hsample.aemeasurable, ?_⟩
  calc
    P.map (fun ω i ↦ X (τ i ω) ω) =
        @Measure.map (Ω × (ℕ → T)) (ℕ → S) (MeasurableSpace.prod 𝓖 inferInstance)
          inferInstance (fun q ↦ fun i ↦ X (q.2 i) q.1)
          (@Measure.map Ω (Ω × (ℕ → T)) m (MeasurableSpace.prod 𝓖 inferInstance)
            (fun ω ↦ (id ω, fun i ↦ τ i ω)) P) := by
      rw [Measure.map_map hΦ (hι.prodMk hτ')]
      rfl
    _ = @Measure.map (Ω × (ℕ → T)) (ℕ → S) (MeasurableSpace.prod 𝓖 inferInstance)
          inferInstance (fun q ↦ fun i ↦ X (q.2 i) q.1)
          (@Measure.prod Ω (ℕ → T) 𝓖 inferInstance (@Measure.map Ω Ω m 𝓖 id P)
            (P.map fun ω i ↦ τ i ω)) := by rw [hpair]
    _ = @Measure.map (Ω × (ℕ → T)) (ℕ → S) (MeasurableSpace.prod 𝓖 inferInstance)
          inferInstance (fun q ↦ fun i ↦ X (q.2 i) q.1)
          (@Measure.map (Ω × (ℕ → T)) (Ω × (ℕ → T))
            (MeasurableSpace.prod m inferInstance) (MeasurableSpace.prod 𝓖 inferInstance)
            (Prod.map id id)
            (@Measure.prod Ω (ℕ → T) m inferInstance P (P.map fun ω i ↦ τ i ω))) := by
      congr 1
      simpa only [Measure.map_id] using
        (@Measure.map_prod_map Ω Ω (ℕ → T) m 𝓖 inferInstance (ℕ → T) inferInstance
          id id P (P.map fun ω i ↦ τ i ω) _ hι measurable_id)
    _ = (P.prod (P.map fun ω i ↦ τ i ω)).map
          ((fun q : Ω × (ℕ → T) ↦ fun i ↦ X (q.2 i) q.1) ∘ Prod.map id id) :=
      Measure.map_map hΦ (hι.prodMap measurable_id)
    _ = sampleLaw X P (P.map fun ω i ↦ τ i ω) := rfl

/-- Check of `sampleLaw`: for a jointly measurable process, the sampling law depends only on the
finite-dimensional laws of the process. -/
theorem sampleLaw_eq_of_identDistrib {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : T → Ω → S} {Y : T → Ω' → S}
    (hX : Measurable fun q : T × Ω ↦ X q.1 q.2)
    (hY : Measurable fun q : T × Ω' ↦ Y q.1 q.2)
    (hXY : IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P')
    (μ : Measure (ℕ → T)) [IsProbabilityMeasure μ] :
    sampleLaw X P μ = sampleLaw Y P' μ := by
  have hΦX : Measurable (fun q : Ω × (ℕ → T) ↦ fun i ↦ X (q.2 i) q.1) := by
    rw [measurable_pi_iff]
    intro i
    have hcoord : Measurable (fun q : Ω × (ℕ → T) ↦ (q.2 i, q.1)) := by
      exact (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)
    intro A hA
    exact hcoord (hX hA)
  have hΦY : Measurable (fun q : Ω' × (ℕ → T) ↦ fun i ↦ Y (q.2 i) q.1) := by
    rw [measurable_pi_iff]
    intro i
    have hcoord : Measurable (fun q : Ω' × (ℕ → T) ↦ (q.2 i, q.1)) := by
      exact (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_fst)
    intro A hA
    exact hcoord (hY hA)
  ext D hD
  rw [sampleLaw, sampleLaw, Measure.map_apply hΦX hD, Measure.map_apply hΦY hD,
    Measure.prod_apply_symm (hΦX hD), Measure.prod_apply_symm (hΦY hD)]
  refine lintegral_congr fun t ↦ ?_
  have he : Measurable (fun (x : T → S) i ↦ x (t i)) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (t i)
  simpa only [Function.comp_def, Set.preimage_preimage] using
    (hXY.comp he).measure_mem_eq hD

end Kallenberg.Internal.ErgodicTheory
