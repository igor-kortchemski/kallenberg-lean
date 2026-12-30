/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.LevyProcesses.SemimartingaleIncrements
public import Kallenberg.Internal.LevyProcesses.Completions
public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Internal.Markov.Groups
public import Kallenberg.Internal.Brownian.FutureIncrements

/-! # The induced augmentation and semimartingales with independent increments (16.10)

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.InducedIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LevyProcesses

/-- A process with independent increments in the book's sense, including independence of the initial
value from every finite increment vector, has future increments independent of its induced
filtration. -/
private lemma hasIndepFutureIncrements_induced_of_indepIncrements {Ω E : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
    {X : ℝ≥0 → Ω → E} (hm : ∀ t, Measurable (X t))
    (hi : HasIndepIncrements X P)
    (h0 : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t →
      IndepFun (X 0) (fun ω (i : Fin n) ↦ X (t i.succ) ω - X (t i.castSucc) ω) P) :
    HasIndepFutureIncrements X (Filtration.induced X hm) P := by
  let instMultiplicativeMeasurableSpace : MeasurableSpace (Multiplicative E) := ‹MeasurableSpace E›
  have instMultiplicativeMul₂ : MeasurableMul₂ (Multiplicative E) :=
    ⟨(measurable_add : Measurable fun p : E × E ↦ p.1 + p.2)⟩
  have instMultiplicativeInv : MeasurableInv (Multiplicative E) :=
    ⟨(measurable_neg : Measurable fun x : E ↦ -x)⟩
  have e (s t : ℝ≥0) (ω : Ω) : (Multiplicative.ofAdd (X s ω))⁻¹ * Multiplicative.ofAdd (X t ω) =
      Multiplicative.ofAdd (X t ω - X s ω) := by
    rw [← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]
  have h1 := (Kallenberg.Internal.Markov.hasFilteredIndepIncrements_induced_iff (P := P)
    (X := fun t ω ↦ Multiplicative.ofAdd (X t ω)) hm).2 fun n t ht ↦ by
      simp only [e]
      exact ⟨hi n t ht, h0 n t ht⟩
  refine Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le.2 ⟨h1.adapted, fun s t hst ↦ ?_⟩
  have h2 := h1.indep hst
  simp only [e] at h2
  exact h2

/-- A process with almost surely right-continuous paths whose future increments are independent of
the filtration `𝓕` has the same property for the usual augmentation of `𝓕`, on the completed space.
-/
private lemma hasIndepFutureIncrements_augmentation_of_isRightContinuous {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) (h : HasIndepFutureIncrements X 𝓕 P) :
    HasIndepFutureIncrements (Ω := NullMeasurableSpace Ω P) X (𝓕.augmentation P) P.completion := by
  have hP' : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  have hle := (Kallenberg.augmentation_isLeast 𝓕 P).1.2.2
  obtain ⟨had, hinc⟩ := Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le.1 h
  have hm (t : ℝ≥0) : Measurable (X t) := (had t).mono (𝓕.le t) le_rfl
  refine (Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le (Ω := NullMeasurableSpace Ω P)
    (P := P.completion)).2 ⟨fun t C hC ↦ hle t _ (had t hC), fun s t hst ↦ ?_⟩
  refine (Indep_iff _ _ _).2 ?_
  rintro _ A ⟨C, hC, rfl⟩ hA
  obtain ⟨B, hB, hAB⟩ := ((Kallenberg.augmentation_eq 𝓕 P s).1 A).1 hA
  change P ((fun ω ↦ X t ω - X s ω) ⁻¹' C ∩ A) = P ((fun ω ↦ X t ω - X s ω) ⁻¹' C) * P A
  have hAB' : ((fun ω ↦ X t ω - X s ω) ⁻¹' C ∩ A : Set Ω) =ᵐ[P]
      ((fun ω ↦ X t ω - X s ω) ⁻¹' C ∩ B : Set Ω) :=
    Filter.EventuallyEqSet.inter EventuallyEq.rfl hAB
  rw [measure_congr hAB, measure_congr hAB']
  obtain ⟨v, -, hv, hv0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  refine measure_inter_of_tendsto_ae (Y := fun n ω ↦ X (t + v n) ω - X (s + v n) ω)
    (fun n ↦ (hm _).sub (hm _)) ((hm t).sub (hm s)) ?_ (fun n D hD ↦ ?_) hC
  · filter_upwards [hc] with ω hω
    have h1 (r : ℝ≥0) : Tendsto (fun n ↦ X (r + v n) ω) atTop (𝓝 (X r ω)) := by
      refine (hω r).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · simpa using hv0.const_add r
      · exact Eventually.of_forall fun n ↦ lt_add_of_pos_right r (hv n)
    exact (h1 t).sub (h1 s)
  · exact (Indep_iff _ _ _).1 (hinc (s + v n) (t + v n) (by gcongr)) _ B ⟨D, hD, rfl⟩
      (hB _ (lt_add_of_pos_right s (hv n)))

/-- Independence of increments in the book's sense is mutual independence of the increments (`hi`)
and independence of the initial value from every finite vector of increments (`h0`). For a process
with almost surely right-continuous paths, it passes to the usual augmentation of the filtration
induced by the process: the increments after `s` are independent of the past up to `s`. Without
right-continuity this can fail, as for `X_0 = 0` and `X_t = Z` for `t > 0`, with `Z` not almost
surely constant. -/
theorem hasIndepFutureIncrements_augmentation_induced_of_hasIndepIncrements
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hm : ∀ t, Measurable (X t))
    (hi : HasIndepIncrements X P)
    (h0 : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t →
      IndepFun (X 0) (fun ω (i : Fin n) ↦ X (t i.succ) ω - X (t i.castSucc) ω) P)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    HasIndepFutureIncrements (Ω := NullMeasurableSpace Ω P) X
      ((Filtration.induced X hm).augmentation P) P.completion := by
  have hFuture : HasIndepFutureIncrements X (Filtration.induced X hm) P :=
    hasIndepFutureIncrements_induced_of_indepIncrements hm hi h0
  exact hasIndepFutureIncrements_augmentation_of_isRightContinuous hc hFuture

/-- [kallenberg2021], Corollary 16.10. An rcll process with independent increments, including
independence of the initial value from every finite increment vector, differs from a vector
semimartingale by a deterministic rcll function. The original process is a semimartingale exactly
when that function has locally finite variation; in that case its expected jump measure satisfies
the displayed local second-moment bound. The only filtration used is the usual augmentation of the
one induced by the process. -/
theorem exists_isVectorSemimartingale_sub_of_hasIndepIncrements
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hm : ∀ t, Measurable (X t))
    (hi : HasIndepIncrements X P)
    (h0 : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t →
      IndepFun (X 0) (fun ω (i : Fin n) ↦ X (t i.succ) ω - X (t i.castSucc) ω) P)
    (hc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    let F := (Filtration.induced X hm).augmentation P
    let V := fun Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) ↦
      IsVectorSemimartingale (Ω := NullMeasurableSpace Ω P) F P.completion
        (fun t ω i ↦ Z t ω i)
    ∃ b : ℝ≥0 → EuclideanSpace ℝ (Fin d), IsCadlag b ∧
      V (fun t ω ↦ X t ω - b t) ∧
      (V X ↔ LocallyBoundedVariationOn b Set.univ) ∧
      (V X → ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ,
        min (‖p.2.val‖ₑ ^ 2) 1 ∂(P.bind (jumpMeasure X)) < ∞) := by
  dsimp only
  have hPcomp : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  let 𝓕 : Filtration ℝ≥0 m := Filtration.induced X hm
  have hFuture : HasIndepFutureIncrements X 𝓕 P :=
    hasIndepFutureIncrements_induced_of_indepIncrements hm hi h0
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω :=
    hc.mono fun _ hω ↦ hω.isRightContinuous
  have hFutureAug : HasIndepFutureIncrements (Ω := NullMeasurableSpace Ω P) X
      (𝓕.augmentation P) P.completion :=
    hasIndepFutureIncrements_augmentation_of_isRightContinuous hrc hFuture
  have hAug := Kallenberg.augmentation_isLeast 𝓕 P
  have hRight : (𝓕.augmentation P).IsRightContinuous := hAug.1.1
  have hcomplete : (𝓕.augmentation P).IsCompleteFor P.completion := hAug.1.2.1
  have hcad : ∀ᵐ ω ∂P.completion, IsCadlag fun t ↦ X t ω := hc
  obtain ⟨b, hb, hXb⟩ :=
    exists_isVectorSemimartingale_sub (P := P.completion) hcomplete hFutureAug hcad
  refine ⟨b, hb, hXb, ?_, ?_⟩
  · exact isVectorSemimartingale_iff_locallyBoundedVariationOn (P := P.completion) hcomplete hb hXb
  · intro hXsem t
    obtain ⟨η, hη_mark, -, hη_ae⟩ :=
      exists_isMarkedPointProcess_ae_eq_jumpMeasure (P := P)
        (X := X) (fun t ↦ (hm t).aemeasurable) hc
    have hint := lintegral_min_enorm_sq_one_lt_top_of_isVectorSemimartingale (P := P.completion)
      hcomplete hFutureAug hcad hXsem hη_ae t
    have hηmeas := hη_mark.measurable
    have hbind : (P.completion).bind (fun ω : NullMeasurableSpace Ω P ↦ η ω) = P.bind (jumpMeasure X) := by
      rw [bind_completion_eq_bind hηmeas]
      exact Measure.bind_congr_right hη_ae
    rwa [hbind] at hint

end Kallenberg.Internal.LevyProcesses
