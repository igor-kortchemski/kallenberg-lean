/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.MaximalMeasureCoupling
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
public import Kallenberg.Internal.ErgodicTheory.FlowInvariantSigmaFields
public import Kallenberg.Internal.ErgodicTheory.MeasurablePathSpaces
public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Internal.LevyProcesses.LebesgueTime
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.Measure.TotalVariation
public import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! # Auxiliary results: Shift coupling and the invariant σ-field: (i') to (iii')

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Shifts of the time in an average over `[0, 1]` -/

/-- The `lebesgueNNReal`-measure of `[0, 1]` is unaffected by a shift, up to the length of the
shifted part: the two-sided estimate behind the change of variables in the time average. -/
private theorem lebesgueNNReal_inter_Icc_shift_le (E : Set ℝ≥0) (h : ℝ≥0) :
    lebesgueNNReal (Set.Icc 0 1 ∩ E) ≤
        lebesgueNNReal (Set.Icc 0 1 ∩ (fun s : ℝ≥0 => s + h) ⁻¹' E) + (min h 1 : ℝ≥0) ∧
      lebesgueNNReal (Set.Icc 0 1 ∩ (fun s : ℝ≥0 => s + h) ⁻¹' E) ≤
        lebesgueNNReal (Set.Icc 0 1 ∩ E) + (min h 1 : ℝ≥0) := by
  let B : Set ℝ≥0 := E ∩ Set.Icc h (1 + h)
  have hpre : Set.Icc 0 1 ∩ (fun s : ℝ≥0 => s + h) ⁻¹' E =
      (fun s : ℝ≥0 => s + h) ⁻¹' B := by
    ext s
    constructor
    · rintro ⟨hs1, hsE⟩
      refine ⟨hsE, le_add_self, ?_⟩
      simpa using add_le_add_right hs1.2 h
    · rintro ⟨hsE, -, hle⟩
      refine ⟨⟨zero_le, ?_⟩, hsE⟩
      simpa using hle
  have hBmeas : B ⊆ Set.Ici h := fun u hu => hu.2.1
  have hmeasB : lebesgueNNReal ((fun s : ℝ≥0 => s + h) ⁻¹' B) = lebesgueNNReal B := by
    change lebesgueNNReal {s : ℝ≥0 | s + h ∈ B} = lebesgueNNReal B
    rw [lebesgueNNReal_preimage_add h B]
    have hBinter : B ∩ Set.Ici h = B := by
      ext x
      constructor
      · exact fun hx => hx.1
      · exact fun hx => ⟨hx, hBmeas hx⟩
    rw [hBinter]
  rw [hpre, hmeasB]
  have hE1 : Set.Icc (0 : ℝ≥0) 1 ∩ E ⊆ Set.Icc 0 1 := Set.inter_subset_left
  have hA : lebesgueNNReal (Set.Icc (0 : ℝ≥0) 1 ∩ E) ≤ 1 := by
    refine (measure_mono hE1).trans ?_
    simp [Kallenberg.Internal.Renewal.lebesgueNNReal_apply_Icc]
  have hB : lebesgueNNReal (E ∩ Set.Icc h (1 + h)) ≤ 1 := by
    refine (measure_mono (Set.inter_subset_right : E ∩ Set.Icc h (1 + h) ⊆ Set.Icc h (1 + h))).trans ?_
    rw [Kallenberg.Internal.Renewal.lebesgueNNReal_apply_Icc]
    have h1 : (1 + h) - h = 1 := by
      exact add_tsub_cancel_right 1 h
    rw [h1]
    norm_num
  by_cases hh : h ≤ 1
  · have hdiffA : (Set.Icc (0 : ℝ≥0) 1 ∩ E) \ (E ∩ Set.Icc h (1 + h)) ⊆ Set.Icc 0 h := by
      intro s hs
      rcases hs with ⟨⟨hs01, hsE⟩, hnot⟩
      have hslt : s < h := by
        by_contra hge
        apply hnot
        exact ⟨hsE, le_of_not_gt hge, hs01.2.trans le_self_add⟩
      exact ⟨hs01.1, hslt.le⟩
    have hdiffB : (E ∩ Set.Icc h (1 + h)) \ (Set.Icc (0 : ℝ≥0) 1 ∩ E) ⊆ Set.Icc 1 (1 + h) := by
      intro s hs
      rcases hs with ⟨⟨hsE, hsI⟩, hnot⟩
      have hgt : 1 < s := by
        by_contra hle
        apply hnot
        exact ⟨⟨zero_le, le_of_not_gt hle⟩, hsE⟩
      exact ⟨hgt.le, hsI.2⟩
    have hmeasA : lebesgueNNReal ((Set.Icc (0 : ℝ≥0) 1 ∩ E) \ (E ∩ Set.Icc h (1 + h))) ≤ h := by
      refine (measure_mono hdiffA).trans ?_
      rw [Kallenberg.Internal.Renewal.lebesgueNNReal_apply_Icc]
      have h1 : h - 0 = h := tsub_zero h
      rw [h1]
    have hmeasB' : lebesgueNNReal ((E ∩ Set.Icc h (1 + h)) \ (Set.Icc (0 : ℝ≥0) 1 ∩ E)) ≤ h := by
      refine (measure_mono hdiffB).trans ?_
      rw [Kallenberg.Internal.Renewal.lebesgueNNReal_apply_Icc]
      have h1 : 1 + h - 1 = h := by
        rw [add_comm, add_tsub_cancel_right]
      rw [h1]
    have hA_le : lebesgueNNReal (Set.Icc (0 : ℝ≥0) 1 ∩ E) ≤
        lebesgueNNReal (E ∩ Set.Icc h (1 + h)) + (min h 1 : ℝ≥0) := by
      have hsub : Set.Icc (0 : ℝ≥0) 1 ∩ E ⊆
          (E ∩ Set.Icc h (1 + h)) ∪ ((Set.Icc (0 : ℝ≥0) 1 ∩ E) \ (E ∩ Set.Icc h (1 + h))) := by
        intro s hs
        by_cases hmem : s ∈ E ∩ Set.Icc h (1 + h)
        · exact Or.inl hmem
        · exact Or.inr ⟨hs, hmem⟩
      have hstep : lebesgueNNReal (Set.Icc (0 : ℝ≥0) 1 ∩ E) ≤
          lebesgueNNReal (E ∩ Set.Icc h (1 + h)) + h := by
        calc
          lebesgueNNReal (Set.Icc (0 : ℝ≥0) 1 ∩ E) ≤
              lebesgueNNReal ((E ∩ Set.Icc h (1 + h)) ∪
                ((Set.Icc (0 : ℝ≥0) 1 ∩ E) \ (E ∩ Set.Icc h (1 + h)))) := measure_mono hsub
          _ ≤ lebesgueNNReal (E ∩ Set.Icc h (1 + h)) +
                lebesgueNNReal ((Set.Icc (0 : ℝ≥0) 1 ∩ E) \ (E ∩ Set.Icc h (1 + h))) :=
            measure_union_le _ _
          _ ≤ lebesgueNNReal (E ∩ Set.Icc h (1 + h)) + h := by
            gcongr
      simpa [min_eq_left hh] using hstep
    have hB_le : lebesgueNNReal (E ∩ Set.Icc h (1 + h)) ≤
        lebesgueNNReal (Set.Icc (0 : ℝ≥0) 1 ∩ E) + (min h 1 : ℝ≥0) := by
      have hsub : E ∩ Set.Icc h (1 + h) ⊆
          (Set.Icc (0 : ℝ≥0) 1 ∩ E) ∪ ((E ∩ Set.Icc h (1 + h)) \ (Set.Icc (0 : ℝ≥0) 1 ∩ E)) := by
        intro s hs
        by_cases hmem : s ∈ Set.Icc (0 : ℝ≥0) 1 ∩ E
        · exact Or.inl hmem
        · exact Or.inr ⟨hs, hmem⟩
      have hstep : lebesgueNNReal (E ∩ Set.Icc h (1 + h)) ≤
          lebesgueNNReal (Set.Icc (0 : ℝ≥0) 1 ∩ E) + h := by
        calc
          lebesgueNNReal (E ∩ Set.Icc h (1 + h)) ≤
              lebesgueNNReal ((Set.Icc (0 : ℝ≥0) 1 ∩ E) ∪
                ((E ∩ Set.Icc h (1 + h)) \ (Set.Icc (0 : ℝ≥0) 1 ∩ E))) := measure_mono hsub
          _ ≤ lebesgueNNReal (Set.Icc (0 : ℝ≥0) 1 ∩ E) +
                lebesgueNNReal ((E ∩ Set.Icc h (1 + h)) \ (Set.Icc (0 : ℝ≥0) 1 ∩ E)) :=
            measure_union_le _ _
          _ ≤ lebesgueNNReal (Set.Icc (0 : ℝ≥0) 1 ∩ E) + h := by
            gcongr
      simpa [min_eq_left hh] using hstep
    exact ⟨hA_le, hB_le⟩
  · have hmin : (min h 1 : ℝ≥0) = 1 := min_eq_right (le_of_not_ge hh)
    constructor
    · rw [hmin]
      exact hA.trans (le_add_self)
    · rw [hmin]
      exact hB.trans (le_add_self)

/-- Deterministic change-of-variables estimate for the time average: shifting the time by `r`
changes the average of an indicator over `[0, 1]` by at most `min (r / t) 1`. -/
private theorem lintegral_indicator_shift_le {U : Type*} [MeasurableSpace U] {θ : ℝ≥0 → U → U}
    (hθ : IsMeasurableFlow θ) {A : Set U} (hA : MeasurableSet A) (x : U) {t r : ℝ≥0} (ht : 0 < t) :
    (∫⁻ s in Set.Icc 0 1, A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t) x) ∂lebesgueNNReal) ≤
        (∫⁻ s in Set.Icc 0 1, A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t + r) x)
          ∂lebesgueNNReal) + ((min (r / t) 1 : ℝ≥0) : ℝ≥0∞) ∧
      (∫⁻ s in Set.Icc 0 1, A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t + r) x)
          ∂lebesgueNNReal) ≤
        (∫⁻ s in Set.Icc 0 1, A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t) x) ∂lebesgueNNReal) +
          ((min (r / t) 1 : ℝ≥0) : ℝ≥0∞) := by
  let E : Set ℝ≥0 := {s : ℝ≥0 | θ (s * t) x ∈ A}
  have hEmeas : MeasurableSet E := by
    have hm : Measurable fun s : ℝ≥0 => θ (s * t) x :=
      hθ.measurable_uncurry.comp (measurable_const.prodMk (measurable_id.mul measurable_const))
    exact hA.preimage hm
  have hleft_real : (∫⁻ s in Set.Icc 0 1, A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t) x)
      ∂lebesgueNNReal) = lebesgueNNReal (Set.Icc 0 1 ∩ E) := by
    have hfun : (fun s : ℝ≥0 => A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t) x)) =
        E.indicator (1 : ℝ≥0 → ℝ≥0∞) := by
      funext s
      by_cases hs : θ (s * t) x ∈ A
      · simp [E, Set.indicator, hs]
      · simp [E, Set.indicator, hs]
    rw [hfun, lintegral_indicator_one hEmeas, Measure.restrict_apply hEmeas, Set.inter_comm]
  have hshift_eq : ∀ s : ℝ≥0, θ (s * t + r) x = θ ((s + r / t) * t) x := by
    intro s
    have h : s * t + r = (s + r / t) * t := by
      rw [add_mul, div_mul_cancel₀ _ ht.ne']
    rw [h]
  have hright_real : (∫⁻ s in Set.Icc 0 1, A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t + r) x)
      ∂lebesgueNNReal) =
      lebesgueNNReal (Set.Icc 0 1 ∩ (fun s : ℝ≥0 => s + r / t) ⁻¹' E) := by
    have hpremeas : MeasurableSet ((fun s : ℝ≥0 => s + r / t) ⁻¹' E) :=
      hEmeas.preimage (measurable_id.add measurable_const)
    have hfun : (fun s : ℝ≥0 => A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t + r) x)) =
        ((fun s : ℝ≥0 => s + r / t) ⁻¹' E).indicator (1 : ℝ≥0 → ℝ≥0∞) := by
      funext s
      rw [hshift_eq s]
      by_cases hs : s + r / t ∈ E
      · have hs' : θ ((s + r / t) * t) x ∈ A := hs
        simp [hs, hs', Set.indicator]
      · have hs' : θ ((s + r / t) * t) x ∉ A := hs
        simp [hs, hs', Set.indicator]
    rw [hfun, lintegral_indicator_one hpremeas, Measure.restrict_apply hpremeas, Set.inter_comm]
  rw [hleft_real, hright_real]
  exact lebesgueNNReal_inter_Icc_shift_le E (r / t)

/-- The time-averaged law of `X` and its shifted version differ by at most the integral of
`min (σ / t) 1`. -/
private theorem timeAveragedMap_shift_le {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : ℝ≥0 → U → U} (hθ : IsMeasurableFlow θ)
    {X : Ω → U} (hX : Measurable X) {σ : Ω → ℝ≥0} (hσ : Measurable σ) {t : ℝ≥0} (ht : 0 < t)
    {A : Set U} (hA : MeasurableSet A) :
    (P.map X).timeAveragedMap θ t A ≤
        (P.map (fun ω => θ (σ ω) (X ω))).timeAveragedMap θ t A +
          (∫⁻ ω, ((min (σ ω / t) 1 : ℝ≥0) : ℝ≥0∞) ∂P) ∧
      (P.map (fun ω => θ (σ ω) (X ω))).timeAveragedMap θ t A ≤
        (P.map X).timeAveragedMap θ t A +
          (∫⁻ ω, ((min (σ ω / t) 1 : ℝ≥0) : ℝ≥0∞) ∂P) := by
  have hPX : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hXmeas : Measurable fun ω : Ω => θ (σ ω) (X ω) := by
    have h1 : Measurable fun ω : Ω => (X ω, σ ω) := hX.prodMk hσ
    exact hθ.measurable_uncurry.comp h1
  have hPZ : IsProbabilityMeasure (P.map (fun ω : Ω => θ (σ ω) (X ω))) :=
    (Measure.isProbabilityMeasure_map_iff hXmeas.aemeasurable).2 inferInstance
  have hfinRes : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Icc 0 1)) := by
    refine ⟨?_⟩
    simp [Kallenberg.Internal.Renewal.lebesgueNNReal_apply_Icc]
  have : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Icc 0 1)) := hfinRes
  have hθs : ∀ s : ℝ≥0, Measurable (fun x : U => θ (s * t) x) := fun s =>
    hθ.measurable_uncurry.comp (measurable_id.prodMk measurable_const)
  have h1 : (P.map X).timeAveragedMap θ t A =
      ∫⁻ s in Set.Icc 0 1, ∫⁻ ω, A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t) (X ω)) ∂P
        ∂lebesgueNNReal := by
    rw [timeAveragedMap_apply hθ (P.map X) t hA]
    refine lintegral_congr fun s => ?_
    rw [Measure.map_apply hX (hA.preimage (hθs s))]
    have hsetm : MeasurableSet (X ⁻¹' (θ (s * t) ⁻¹' A)) := hX (hA.preimage (hθs s))
    rw [← lintegral_indicator_one (μ := P) hsetm]
    refine lintegral_congr fun ω => ?_
    by_cases hω : θ (s * t) (X ω) ∈ A <;> simp [Set.indicator, hω]
  have h2 : (P.map (fun ω : Ω => θ (σ ω) (X ω))).timeAveragedMap θ t A =
      ∫⁻ s in Set.Icc 0 1, ∫⁻ ω, A.indicator (fun _ => (1 : ℝ≥0∞))
        (θ (s * t) (θ (σ ω) (X ω))) ∂P ∂lebesgueNNReal := by
    rw [timeAveragedMap_apply hθ (P.map (fun ω : Ω => θ (σ ω) (X ω))) t hA]
    refine lintegral_congr fun s => ?_
    rw [Measure.map_apply hXmeas (hA.preimage (hθs s))]
    let Z := fun ω : Ω => θ (σ ω) (X ω)
    have hsetm : MeasurableSet (Z ⁻¹' (θ (s * t) ⁻¹' A)) :=
      hXmeas (hA.preimage (hθs s))
    rw [← lintegral_indicator_one (μ := P) hsetm]
    refine lintegral_congr fun ω => ?_
    by_cases hω : θ (s * t) (θ (σ ω) (X ω)) ∈ A <;> simp [Set.indicator, hω, Z]
  have hind : Measurable (A.indicator (fun _ : U => (1 : ℝ≥0∞))) :=
    measurable_const.indicator hA
  have hmeas1 : Measurable (fun p : ℝ≥0 × Ω =>
      A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (p.1 * t) (X p.2))) := by
    have hm : Measurable fun p : ℝ≥0 × Ω => θ (p.1 * t) (X p.2) := by
      have h1 : Measurable fun p : ℝ≥0 × Ω => (X p.2, p.1 * t) :=
        (hX.comp measurable_snd).prodMk (measurable_fst.mul measurable_const)
      exact hθ.measurable_uncurry.comp h1
    exact hind.comp hm
  have hmeas2 : Measurable (fun p : ℝ≥0 × Ω =>
      A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (p.1 * t) (θ (σ p.2) (X p.2)))) := by
    have hm : Measurable fun p : ℝ≥0 × Ω => θ (p.1 * t) (θ (σ p.2) (X p.2)) := by
      have h1 : Measurable fun p : ℝ≥0 × Ω => (θ (σ p.2) (X p.2), p.1 * t) :=
        (hXmeas.comp measurable_snd).prodMk (measurable_fst.mul measurable_const)
      exact hθ.measurable_uncurry.comp h1
    exact hind.comp hm
  have hswap1 : (∫⁻ s in Set.Icc 0 1, ∫⁻ ω,
      A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t) (X ω)) ∂P ∂lebesgueNNReal) =
      ∫⁻ ω, ∫⁻ s in Set.Icc 0 1,
        A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t) (X ω)) ∂lebesgueNNReal ∂P := by
    rw [lintegral_lintegral_swap (μ := lebesgueNNReal.restrict (Set.Icc 0 1)) (ν := P)
      (f := fun s ω => A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t) (X ω)))]
    change AEMeasurable (fun p : ℝ≥0 × Ω =>
      A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (p.1 * t) (X p.2))) _
    exact hmeas1.aemeasurable
  have hswap2 : (∫⁻ s in Set.Icc 0 1, ∫⁻ ω,
      A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t) (θ (σ ω) (X ω))) ∂P ∂lebesgueNNReal) =
      ∫⁻ ω, ∫⁻ s in Set.Icc 0 1,
        A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t) (θ (σ ω) (X ω)))
          ∂lebesgueNNReal ∂P := by
    rw [lintegral_lintegral_swap (μ := lebesgueNNReal.restrict (Set.Icc 0 1)) (ν := P)
      (f := fun s ω => A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t) (θ (σ ω) (X ω))))]
    change AEMeasurable (fun p : ℝ≥0 × Ω =>
      A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (p.1 * t) (θ (σ p.2) (X p.2)))) _
    exact hmeas2.aemeasurable
  have hadd : ∀ ω : Ω, ∀ s : ℝ≥0,
      θ (s * t + σ ω) (X ω) = θ (s * t) (θ (σ ω) (X ω)) := by
    intro ω s
    change θ (s * t + σ ω) (X ω) = (θ (s * t) ∘ θ (σ ω)) (X ω)
    rw [← hθ.add (s * t) (σ ω)]
  have hpoint (ω : Ω) :
      (∫⁻ s in Set.Icc 0 1, A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t) (X ω))
        ∂lebesgueNNReal) ≤
        (∫⁻ s in Set.Icc 0 1, A.indicator (fun _ => (1 : ℝ≥0∞))
          (θ (s * t) (θ (σ ω) (X ω))) ∂lebesgueNNReal) + ((min (σ ω / t) 1 : ℝ≥0) : ℝ≥0∞) := by
    have h := (lintegral_indicator_shift_le hθ hA (X ω) (t := t) (r := σ ω) ht).1
    simpa only [hadd ω] using h
  have hpoint2 (ω : Ω) :
      (∫⁻ s in Set.Icc 0 1, A.indicator (fun _ => (1 : ℝ≥0∞))
          (θ (s * t) (θ (σ ω) (X ω))) ∂lebesgueNNReal) ≤
        (∫⁻ s in Set.Icc 0 1, A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t) (X ω))
          ∂lebesgueNNReal) + ((min (σ ω / t) 1 : ℝ≥0) : ℝ≥0∞) := by
    have h := (lintegral_indicator_shift_le hθ hA (X ω) (t := t) (r := σ ω) ht).2
    simpa only [hadd ω] using h
  have hcmeas : Measurable fun ω : Ω => ((min (σ ω / t) 1 : ℝ≥0) : ℝ≥0∞) := by
    have h1 : Measurable fun ω : Ω => min (σ ω / t) (1 : ℝ≥0) :=
      (hσ.div_const t).min measurable_const
    exact ENNReal.continuous_coe.measurable.comp h1
  constructor
  · rw [h1, hswap1, h2, hswap2]
    calc
      ∫⁻ ω, ∫⁻ s in Set.Icc 0 1, A.indicator (fun _ => (1 : ℝ≥0∞)) (θ (s * t) (X ω))
          ∂lebesgueNNReal ∂P
        ≤ ∫⁻ ω, ((∫⁻ s in Set.Icc 0 1, A.indicator (fun _ => (1 : ℝ≥0∞))
            (θ (s * t) (θ (σ ω) (X ω))) ∂lebesgueNNReal) +
              ((min (σ ω / t) 1 : ℝ≥0) : ℝ≥0∞)) ∂P := lintegral_mono hpoint
      _ = (∫⁻ ω, ∫⁻ s in Set.Icc 0 1, A.indicator (fun _ => (1 : ℝ≥0∞))
            (θ (s * t) (θ (σ ω) (X ω))) ∂lebesgueNNReal ∂P) +
            (∫⁻ ω, ((min (σ ω / t) 1 : ℝ≥0) : ℝ≥0∞) ∂P) := by
          rw [lintegral_add_right _ hcmeas]
  · rw [h1, hswap1, h2, hswap2]
    calc
      ∫⁻ ω, ∫⁻ s in Set.Icc 0 1, A.indicator (fun _ => (1 : ℝ≥0∞))
          (θ (s * t) (θ (σ ω) (X ω))) ∂lebesgueNNReal ∂P
        ≤ ∫⁻ ω, ((∫⁻ s in Set.Icc 0 1, A.indicator (fun _ => (1 : ℝ≥0∞))
            (θ (s * t) (X ω)) ∂lebesgueNNReal) +
              ((min (σ ω / t) 1 : ℝ≥0) : ℝ≥0∞)) ∂P := lintegral_mono hpoint2
      _ = (∫⁻ ω, ∫⁻ s in Set.Icc 0 1, A.indicator (fun _ => (1 : ℝ≥0∞))
            (θ (s * t) (X ω)) ∂lebesgueNNReal ∂P) +
            (∫⁻ ω, ((min (σ ω / t) 1 : ℝ≥0) : ℝ≥0∞) ∂P) := by
          rw [lintegral_add_right _ hcmeas]

/-- The expected truncated ratio `min (σ / t) 1` tends to zero as `t → ∞`. -/
private theorem tendsto_lintegral_min_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : Ω → ℝ≥0} (hσ : Measurable σ) :
    Tendsto (fun t : ℝ≥0 => ∫⁻ ω, ((min (σ ω / t) 1 : ℝ≥0) : ℝ≥0∞) ∂P) atTop (𝓝 0) := by
  let F : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω => ((min (σ ω / t) 1 : ℝ≥0) : ℝ≥0∞)
  have hmeas : ∀ᶠ t : ℝ≥0 in atTop, Measurable (F t) := by
    refine Eventually.of_forall fun t => ?_
    have h1 : Measurable fun ω : Ω => min (σ ω / t) (1 : ℝ≥0) :=
      (hσ.div_const t).min measurable_const
    exact ENNReal.continuous_coe.measurable.comp h1
  have hbound : ∀ᶠ t : ℝ≥0 in atTop, ∀ᵐ ω ∂P, F t ω ≤ 1 := by
    refine Eventually.of_forall fun t => Eventually.of_forall fun ω => ?_
    change ((min (σ ω / t) 1 : ℝ≥0) : ℝ≥0∞) ≤ 1
    exact_mod_cast min_le_right (σ ω / t) 1
  have hfin : ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P ≠ ∞ := by simp
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => F t ω) atTop (𝓝 (0 : ℝ≥0∞)) := by
    refine Eventually.of_forall fun ω => ?_
    set r : ℝ≥0 := σ ω with hr
    have hdiv : Tendsto (fun t : ℝ≥0 => r / t) atTop (𝓝 0) := by
      have hreal : Tendsto (fun t : ℝ≥0 => (r : ℝ) / (t : ℝ)) atTop (𝓝 (0 : ℝ)) :=
        Filter.Tendsto.const_div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id) (r : ℝ)
      have hreal' : Tendsto (fun t : ℝ≥0 => ((r / t : ℝ≥0) : ℝ)) atTop (𝓝 (0 : ℝ)) := by
        simpa [NNReal.coe_div] using hreal
      exact NNReal.tendsto_coe.mp hreal'
    have hmin : Tendsto (fun t : ℝ≥0 => min (r / t) (1 : ℝ≥0)) atTop (𝓝 (0 : ℝ≥0)) := by
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop (max r 1 : ℝ≥0)] with t ht
      have htr : r ≤ t := le_trans (le_max_left _ _) ht
      have htpos : 0 < t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht)
      rw [min_eq_left]
      exact (div_le_one htpos).mpr htr
    have hen : Tendsto (fun t : ℝ≥0 => ((min (r / t) 1 : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      have hcont : Tendsto (fun t : ℝ≥0 => ENNReal.ofNNReal (min (r / t) (1 : ℝ≥0))) atTop
          (𝓝 (ENNReal.ofNNReal 0)) :=
        (ENNReal.continuous_coe.tendsto (0 : ℝ≥0)).comp hmin
      simpa only [ENNReal.coe_zero] using hcont
    simpa only [F, hr] using hen
  have hDCT := tendsto_lintegral_filter_of_dominated_convergence (μ := P) (l := atTop) (F := F)
    (f := fun _ => (0 : ℝ≥0∞)) (bound := fun _ => 1) hmeas hbound hfin hlim
  simpa only [lintegral_zero] using hDCT

/-- An invariant set has the same mass under a time-averaged law. -/
private theorem timeAveragedMap_apply_of_invariant {U : Type*} [MeasurableSpace U] {μ : Measure U}
    [SFinite μ] {θ : ℝ≥0 → U → U} (hθ : IsMeasurableFlow θ) (t : ℝ≥0) {A : Set U}
    (hA : MeasurableSet[MeasurableSpace.jointInvariants θ] A) :
    μ.timeAveragedMap θ t A = μ A := by
  obtain ⟨hAmeas, hAinv⟩ := measurableSet_jointInvariants_iff.mp hA
  rw [timeAveragedMap_apply hθ μ t hAmeas]
  have hfun : (fun s : ℝ≥0 => μ (θ (s * t) ⁻¹' A)) = fun _ => μ A := by
    funext s
    rw [hAinv (s * t)]
  rw [hfun, lintegral_const, Measure.restrict_apply_univ, Kallenberg.Internal.Renewal.lebesgueNNReal_apply_Icc]
  simp

/-- Shifting the time origin does not change whether the occupation time of a set is finite. -/
private theorem lebesgueNNReal_occupancy_shift_lt_top_iff {U : Type*} [MeasurableSpace U]
    {θ : ℝ≥0 → U → U} (hθ : IsMeasurableFlow θ) (A : Set U) (x : U) (h : ℝ≥0) :
    lebesgueNNReal {t : ℝ≥0 | θ t (θ h x) ∈ A} < ∞ ↔
      lebesgueNNReal {t : ℝ≥0 | θ t x ∈ A} < ∞ := by
  let B : Set ℝ≥0 := {u : ℝ≥0 | θ u x ∈ A}
  have hset : {t : ℝ≥0 | θ t (θ h x) ∈ A} = {t : ℝ≥0 | t + h ∈ B} := by
    ext t
    change θ t (θ h x) ∈ A ↔ θ (t + h) x ∈ A
    have hadd : θ (t + h) x = θ t (θ h x) := by
      change θ (t + h) x = (θ t ∘ θ h) x
      rw [← hθ.add t h]
    rw [hadd]
  rw [hset, lebesgueNNReal_preimage_add h B]
  change lebesgueNNReal (B ∩ Set.Ici h) < ∞ ↔ lebesgueNNReal B < ∞
  have hMleN : lebesgueNNReal (B ∩ Set.Ici h) ≤ lebesgueNNReal B :=
    measure_mono Set.inter_subset_left
  have hbound : lebesgueNNReal B ≤ lebesgueNNReal (B ∩ Set.Ici h) + h := by
    have hsub : B ⊆ (B ∩ Set.Ici h) ∪ (B ∩ Set.Iio h) := by
      intro u hu
      by_cases hhu : h ≤ u
      · exact Or.inl ⟨hu, hhu⟩
      · exact Or.inr ⟨hu, lt_of_not_ge hhu⟩
    have hsmall : lebesgueNNReal (B ∩ Set.Iio h) ≤ (h : ℝ≥0∞) := by
      have hsub2 : B ∩ Set.Iio h ⊆ Set.Icc 0 h := by
        intro u hu
        exact ⟨zero_le, hu.2.le⟩
      refine (measure_mono hsub2).trans ?_
      rw [Kallenberg.Internal.Renewal.lebesgueNNReal_apply_Icc]
      have h0 : h - 0 = h := tsub_zero h
      rw [h0]
    calc
      lebesgueNNReal B ≤ lebesgueNNReal ((B ∩ Set.Ici h) ∪ (B ∩ Set.Iio h)) :=
        measure_mono hsub
      _ ≤ lebesgueNNReal (B ∩ Set.Ici h) + lebesgueNNReal (B ∩ Set.Iio h) :=
        measure_union_le _ _
      _ ≤ lebesgueNNReal (B ∩ Set.Ici h) + h := by gcongr
  constructor
  · intro hM
    refine lt_of_le_of_lt hbound ?_
    exact ENNReal.add_lt_top.mpr ⟨hM, ENNReal.coe_lt_top⟩
  · intro hN
    exact lt_of_le_of_lt hMleN hN

/-- The time average of a finite measure is finite. -/
private theorem isFiniteMeasure_timeAveragedMap {U : Type*} [MeasurableSpace U] {μ : Measure U}
    [IsFiniteMeasure μ] {θ : ℝ≥0 → U → U} (hθ : IsMeasurableFlow θ) (t : ℝ≥0) :
    IsFiniteMeasure (μ.timeAveragedMap θ t) := by
  refine ⟨?_⟩
  rw [timeAveragedMap_apply_univ hθ μ t]
  exact measure_lt_top μ Set.univ

/-- Condition (iii') implies condition (i'): the time-averaged laws converge in total variation
only if the original laws agree on the invariant σ-field. -/
private theorem eq_on_jointInvariants_of_tendsto_timeAveraged
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {U : Type w} [MeasurableSpace U] {θ : ℝ≥0 → U → U} (hθ : IsMeasurableFlow θ)
    {X : Ω → U} (hX : Measurable X) {Y : Ω' → U} (hY : Measurable Y)
    (h3 : Tendsto (fun t ↦ etvDist ((P.map X).timeAveragedMap θ t)
      ((P'.map Y).timeAveragedMap θ t)) atTop (𝓝 0)) :
    ∀ A, MeasurableSet[MeasurableSpace.jointInvariants θ] A → P (X ⁻¹' A) = P' (Y ⁻¹' A) := by
  intro A hA
  obtain ⟨hAmeas, -⟩ := measurableSet_jointInvariants_iff.mp hA
  have hPX : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hPY : IsProbabilityMeasure (P'.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hle1 : ∀ t : ℝ≥0, (P.map X) A ≤ (P'.map Y) A +
      etvDist ((P.map X).timeAveragedMap θ t) ((P'.map Y).timeAveragedMap θ t) := by
    intro t
    have hfin1 : IsFiniteMeasure ((P.map X).timeAveragedMap θ t) :=
      isFiniteMeasure_timeAveragedMap hθ t
    have hfin2 : IsFiniteMeasure ((P'.map Y).timeAveragedMap θ t) :=
      isFiniteMeasure_timeAveragedMap hθ t
    have h := Kallenberg.Internal.Measure.apply_le_add_etvDist
      (μ := (P.map X).timeAveragedMap θ t) (ν := (P'.map Y).timeAveragedMap θ t) hAmeas
    rwa [timeAveragedMap_apply_of_invariant hθ t hA,
      timeAveragedMap_apply_of_invariant hθ t hA] at h
  have h1 : (P.map X) A ≤ (P'.map Y) A := by
    have hlim : Tendsto (fun t : ℝ≥0 => (P'.map Y) A +
        etvDist ((P.map X).timeAveragedMap θ t) ((P'.map Y).timeAveragedMap θ t))
        atTop (𝓝 ((P'.map Y) A + 0)) := tendsto_const_nhds.add h3
    have := ge_of_tendsto hlim (Eventually.of_forall hle1)
    simpa using this
  have hle2 : ∀ t : ℝ≥0, (P'.map Y) A ≤ (P.map X) A +
      etvDist ((P'.map Y).timeAveragedMap θ t) ((P.map X).timeAveragedMap θ t) := by
    intro t
    have hfin1 : IsFiniteMeasure ((P'.map Y).timeAveragedMap θ t) :=
      isFiniteMeasure_timeAveragedMap hθ t
    have hfin2 : IsFiniteMeasure ((P.map X).timeAveragedMap θ t) :=
      isFiniteMeasure_timeAveragedMap hθ t
    have h := Kallenberg.Internal.Measure.apply_le_add_etvDist
      (μ := (P'.map Y).timeAveragedMap θ t) (ν := (P.map X).timeAveragedMap θ t) hAmeas
    rwa [timeAveragedMap_apply_of_invariant hθ t hA,
      timeAveragedMap_apply_of_invariant hθ t hA] at h
  have h2 : (P'.map Y) A ≤ (P.map X) A := by
    have h3' : Tendsto (fun t : ℝ≥0 =>
        etvDist ((P'.map Y).timeAveragedMap θ t) ((P.map X).timeAveragedMap θ t))
        atTop (𝓝 0) := by
      simpa only [etvDist_comm] using h3
    have hlim : Tendsto (fun t : ℝ≥0 => (P.map X) A +
        etvDist ((P'.map Y).timeAveragedMap θ t) ((P.map X).timeAveragedMap θ t))
        atTop (𝓝 ((P.map X) A + 0)) := tendsto_const_nhds.add h3'
    have := ge_of_tendsto hlim (Eventually.of_forall hle2)
    simpa using this
  rw [← Measure.map_apply hX hAmeas, ← Measure.map_apply hY hAmeas]
  exact le_antisymm h1 h2

/-- Condition (ii') implies condition (iii'): if the shifted random elements have the same law,
then their time-averaged laws converge in total variation. -/
private theorem tendsto_timeAveraged_of_shift_coupling
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {U : Type w} [MeasurableSpace U] {θ : ℝ≥0 → U → U} (hθ : IsMeasurableFlow θ)
    {X : Ω → U} (hX : Measurable X) {Y : Ω' → U} (hY : Measurable Y)
    (h2 : ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π₁ : Ω₁ → Ω) (σ : Ω₁ → ℝ≥0)
        (Ω₂ : Type v) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (π₂ : Ω₂ → Ω') (τ : Ω₂ → ℝ≥0),
        IsProbabilityMeasure P₁ ∧ MeasurePreserving π₁ P₁ P ∧ Function.Surjective π₁ ∧ Measurable σ ∧
          IsProbabilityMeasure P₂ ∧ MeasurePreserving π₂ P₂ P' ∧ Function.Surjective π₂ ∧ Measurable τ ∧
            IdentDistrib (fun ω ↦ θ (σ ω) (X (π₁ ω))) (fun ω ↦ θ (τ ω) (Y (π₂ ω))) P₁ P₂) :
    Tendsto (fun t ↦ etvDist ((P.map X).timeAveragedMap θ t)
      ((P'.map Y).timeAveragedMap θ t)) atTop (𝓝 0) := by
  obtain ⟨Ω₁, m₁, P₁, π₁, σ, Ω₂, m₂, P₂, π₂, τ,
    hP₁, hπ₁, -, hσ, hP₂, hπ₂, -, hτ, hId⟩ := h2
  let X' : Ω₁ → U := fun ω => X (π₁ ω)
  let Y' : Ω₂ → U := fun ω => Y (π₂ ω)
  let Z : Ω₁ → U := fun ω => θ (σ ω) (X' ω)
  let W : Ω₂ → U := fun ω => θ (τ ω) (Y' ω)
  have hX' : Measurable X' := hX.comp hπ₁.measurable
  have hY' : Measurable Y' := hY.comp hπ₂.measurable
  have hXlaw : P₁.map X' = P.map X := by
    have hmap := Measure.map_map (μ := P₁) hX hπ₁.measurable
    rw [hπ₁.map_eq] at hmap
    simpa [X', Function.comp_def] using hmap.symm
  have hYlaw : P₂.map Y' = P'.map Y := by
    have hmap := Measure.map_map (μ := P₂) hY hπ₂.measurable
    rw [hπ₂.map_eq] at hmap
    simpa [Y', Function.comp_def] using hmap.symm
  have hZ : Measurable Z := by
    have h1 : Measurable fun ω : Ω₁ => (X' ω, σ ω) := hX'.prodMk hσ
    exact hθ.measurable_uncurry.comp h1
  have hW : Measurable W := by
    have h1 : Measurable fun ω : Ω₂ => (Y' ω, τ ω) := hY'.prodMk hτ
    exact hθ.measurable_uncurry.comp h1
  have hPX : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hPY : IsProbabilityMeasure (P'.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  have hPZ : IsProbabilityMeasure (P₁.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 hP₁
  have hPW : IsProbabilityMeasure (P₂.map W) :=
    (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 hP₂
  let Cσ : ℝ≥0 → ℝ≥0∞ := fun t => ∫⁻ ω, ((min (σ ω / t) 1 : ℝ≥0) : ℝ≥0∞) ∂P₁
  let Cτ : ℝ≥0 → ℝ≥0∞ := fun t => ∫⁻ ω, ((min (τ ω / t) 1 : ℝ≥0) : ℝ≥0∞) ∂P₂
  have hCσ : Tendsto Cσ atTop (𝓝 0) := tendsto_lintegral_min_div (P := P₁) hσ
  have hCτ : Tendsto Cτ atTop (𝓝 0) := tendsto_lintegral_min_div (P := P₂) hτ
  have hU : Tendsto (fun t : ℝ≥0 => 2 * Cσ t + 2 * Cτ t) atTop (𝓝 0) := by
    have h2σ : Tendsto (fun t : ℝ≥0 => 2 * Cσ t) atTop (𝓝 (2 * 0)) :=
      ENNReal.Tendsto.const_mul hCσ (Or.inr ENNReal.ofNat_ne_top)
    have h2τ : Tendsto (fun t : ℝ≥0 => 2 * Cτ t) atTop (𝓝 (2 * 0)) :=
      ENNReal.Tendsto.const_mul hCτ (Or.inr ENNReal.ofNat_ne_top)
    have hsum := h2σ.add h2τ
    simpa using hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht1
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hfinMX : IsFiniteMeasure ((P.map X).timeAveragedMap θ t) :=
    isFiniteMeasure_timeAveragedMap hθ t
  have hfinMY : IsFiniteMeasure ((P'.map Y).timeAveragedMap θ t) :=
    isFiniteMeasure_timeAveragedMap hθ t
  have hfinN : IsFiniteMeasure ((P₁.map Z).timeAveragedMap θ t) :=
    isFiniteMeasure_timeAveragedMap hθ t
  have hAX : ∀ A : Set U, MeasurableSet A →
      (P.map X).timeAveragedMap θ t A ≤ (P₁.map Z).timeAveragedMap θ t A + Cσ t ∧
      (P₁.map Z).timeAveragedMap θ t A ≤ (P.map X).timeAveragedMap θ t A + Cσ t := by
    intro A hA
    have h := timeAveragedMap_shift_le (P := P₁) hθ hX' hσ ht hA
    rw [hXlaw] at h
    exact h
  have hAY : ∀ A : Set U, MeasurableSet A →
      (P'.map Y).timeAveragedMap θ t A ≤ (P₂.map W).timeAveragedMap θ t A + Cτ t ∧
      (P₂.map W).timeAveragedMap θ t A ≤ (P'.map Y).timeAveragedMap θ t A + Cτ t := by
    intro A hA
    have h := timeAveragedMap_shift_le (P := P₂) hθ hY' hτ ht hA
    rw [hYlaw] at h
    exact h
  have hAY' : ∀ A : Set U, MeasurableSet A →
      (P'.map Y).timeAveragedMap θ t A ≤ (P₁.map Z).timeAveragedMap θ t A + Cτ t ∧
      (P₁.map Z).timeAveragedMap θ t A ≤ (P'.map Y).timeAveragedMap θ t A + Cτ t := by
    intro A hA
    have h := hAY A hA
    rwa [show P₂.map W = P₁.map Z from hId.map_eq.symm] at h
  have hd1 : etvDist ((P.map X).timeAveragedMap θ t) ((P₁.map Z).timeAveragedMap θ t) ≤
      2 * Cσ t := by
    refine Kallenberg.Internal.Measure.etvDist_le_two_mul_of_forall_le ?_ ?_
    · intro A hA
      exact (hAX A hA).1
    · intro A hA
      exact (hAX A hA).2
  have hd2 : etvDist ((P₁.map Z).timeAveragedMap θ t) ((P'.map Y).timeAveragedMap θ t) ≤
      2 * Cτ t := by
    refine Kallenberg.Internal.Measure.etvDist_le_two_mul_of_forall_le ?_ ?_
    · intro A hA
      exact (hAY' A hA).2
    · intro A hA
      exact (hAY' A hA).1
  exact (etvDist_triangle _ _ _).trans (add_le_add hd1 hd2)

/-- Condition (i') implies condition (ii'): if the laws agree on the invariant σ-field, a
maximal common image produces random times on extensions whose shifts have the same law. -/
private theorem exists_shift_coupling_of_eq_on_jointInvariants
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {U : Type w} [MeasurableSpace U] {θ : ℝ≥0 → U → U} (hθ : IsMeasurableFlow θ)
    {X : Ω → U} (hX : Measurable X) {Y : Ω' → U} (hY : Measurable Y)
    (h1 : ∀ A, MeasurableSet[MeasurableSpace.jointInvariants θ] A →
      P (X ⁻¹' A) = P' (Y ⁻¹' A)) :
    ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π₁ : Ω₁ → Ω) (σ : Ω₁ → ℝ≥0)
        (Ω₂ : Type v) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (π₂ : Ω₂ → Ω') (τ : Ω₂ → ℝ≥0),
        IsProbabilityMeasure P₁ ∧ MeasurePreserving π₁ P₁ P ∧ Function.Surjective π₁ ∧ Measurable σ ∧
          IsProbabilityMeasure P₂ ∧ MeasurePreserving π₂ P₂ P' ∧ Function.Surjective π₂ ∧ Measurable τ ∧
            IdentDistrib (fun ω ↦ θ (σ ω) (X (π₁ ω))) (fun ω ↦ θ (τ ω) (Y (π₂ ω))) P₁ P₂ := by
  let μ₁ : Measure U := P.map X
  let μ₂ : Measure U := P'.map Y
  let p : ℝ≥0 × U → U := fun q => θ q.1 q.2
  have hp : Measurable p := hθ.measurable_uncurry.comp measurable_swap
  have hμ₁ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  have hμ₂ : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).2 inferInstance
  obtain ⟨ν₁, ν₂, hν₁fin, hν₂fin, hmap, hν₁le, hν₂le, hmax⟩ :=
    exists_maximal_pair_map_eq (p := p) hp μ₁ μ₂
  let ρ₁ : Measure U := μ₁ - ν₁.snd
  let ρ₂ : Measure U := μ₂ - ν₂.snd
  have hν₁sndfin : IsFiniteMeasure ν₁.snd := by
    refine ⟨?_⟩
    rw [Measure.snd_univ]
    exact measure_lt_top ν₁ Set.univ
  have hν₂sndfin : IsFiniteMeasure ν₂.snd := by
    refine ⟨?_⟩
    rw [Measure.snd_univ]
    exact measure_lt_top ν₂ Set.univ
  have hρ₁fin : IsFiniteMeasure ρ₁ := isFiniteMeasure_of_le μ₁ Measure.sub_le
  have hρ₂fin : IsFiniteMeasure ρ₂ := isFiniteMeasure_of_le μ₂ Measure.sub_le
  have hsnd_eq : ∀ I : Set U, MeasurableSet[MeasurableSpace.jointInvariants θ] I →
      ν₁.snd I = ν₂.snd I := by
    intro I hI
    obtain ⟨hImeas, hIinv⟩ := measurableSet_jointInvariants_iff.mp hI
    have hpre_eq : p ⁻¹' I = (Prod.snd : ℝ≥0 × U → U) ⁻¹' I := by
      ext q
      constructor
      · intro hq
        change θ q.1 q.2 ∈ I at hq
        exact (Set.ext_iff.mp (hIinv q.1) q.2).mp hq
      · intro hq
        exact (Set.ext_iff.mp (hIinv q.1) q.2).mpr hq
    have hν₁ : ν₁.snd I = (ν₁.map p) I := by
      change (Measure.map (Prod.snd : ℝ≥0 × U → U) ν₁) I = (Measure.map p ν₁) I
      rw [Measure.map_apply measurable_snd hImeas, Measure.map_apply hp hImeas]
      exact congrArg ν₁ hpre_eq.symm
    have hν₂ : ν₂.snd I = (ν₂.map p) I := by
      change (Measure.map (Prod.snd : ℝ≥0 × U → U) ν₂) I = (Measure.map p ν₂) I
      rw [Measure.map_apply measurable_snd hImeas, Measure.map_apply hp hImeas]
      exact congrArg ν₂ hpre_eq.symm
    rw [hν₁, hν₂, hmap]
  have hμ_agree : ∀ I : Set U, MeasurableSet[MeasurableSpace.jointInvariants θ] I →
      μ₁ I = μ₂ I := by
    intro I hI
    obtain ⟨hImeas, -⟩ := measurableSet_jointInvariants_iff.mp hI
    change (P.map X) I = (P'.map Y) I
    rw [Measure.map_apply hX hImeas, Measure.map_apply hY hImeas]
    exact h1 I hI
  have hρ_agree : ∀ I : Set U, MeasurableSet[MeasurableSpace.jointInvariants θ] I →
      ρ₁ I = ρ₂ I := by
    intro I hI
    obtain ⟨hImeas, -⟩ := measurableSet_jointInvariants_iff.mp hI
    have hsnd := hsnd_eq I hI
    change (μ₁ - ν₁.snd) I = (μ₂ - ν₂.snd) I
    rw [Measure.sub_apply hImeas hν₁le, Measure.sub_apply hImeas hν₂le,
      hμ_agree I hI, hsnd]
  have hSigma : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hneL : lebesgueNNReal ≠ 0 := by
    intro h0
    have h1' : lebesgueNNReal (Set.Icc (0 : ℝ≥0) 1) = 0 := by rw [h0]; simp
    simp [Kallenberg.Internal.Renewal.lebesgueNNReal_apply_Icc] at h1'
  have hNeL : NeZero lebesgueNNReal := ⟨hneL⟩
  let l : Measure ℝ≥0 := lebesgueNNReal.toFinite
  have hProbL : IsProbabilityMeasure l := by
    dsimp only [l]
    infer_instance
  have hsing := mutuallySingular_map_prod_of_maximal_pair (p := p) hp
    (ρ₁ := ρ₁) (ρ₂ := ρ₂) hmax l
  rcases hsing with ⟨A, hAmeas, hAzero1, hAzero2⟩
  let S : Set (ℝ≥0 × U) := p ⁻¹' A
  have hSmeas : MeasurableSet S := hp hAmeas
  have hsec_meas : Measurable fun x : U => l ((fun t : ℝ≥0 => (t, x)) ⁻¹' S) :=
    measurable_measure_prodMk_right (μ := l) hSmeas
  have hf1 : ∀ᵐ x ∂ρ₁, lebesgueNNReal {t : ℝ≥0 | θ t x ∈ A} = 0 := by
    have hzero : ∫⁻ x, l ((fun t : ℝ≥0 => (t, x)) ⁻¹' S) ∂ρ₁ = 0 := by
      rw [← Measure.prod_apply_symm hSmeas]
      change (l.prod ρ₁) (p ⁻¹' A) = 0
      rw [← Measure.map_apply hp hAmeas]
      exact hAzero1
    have hzero_ae := (lintegral_eq_zero_iff hsec_meas).mp hzero
    filter_upwards [hzero_ae] with x hx
    have hx'' : l {t : ℝ≥0 | θ t x ∈ A} = 0 := by
      simpa [S, p, Set.preimage] using hx
    change lebesgueNNReal.toFinite {t : ℝ≥0 | θ t x ∈ A} = 0 at hx''
    rwa [toFinite_apply_eq_zero_iff] at hx''
  let Sc : Set (ℝ≥0 × U) := p ⁻¹' Aᶜ
  have hAcmeas : MeasurableSet Aᶜ := hAmeas.compl
  have hScmeas : MeasurableSet Sc := hp hAcmeas
  have hsec_meas2 : Measurable fun x : U => l ((fun t : ℝ≥0 => (t, x)) ⁻¹' Sc) :=
    measurable_measure_prodMk_right (μ := l) hScmeas
  have hf2 : ∀ᵐ x ∂ρ₂, lebesgueNNReal {t : ℝ≥0 | θ t x ∉ A} = 0 := by
    have hzero : ∫⁻ x, l ((fun t : ℝ≥0 => (t, x)) ⁻¹' Sc) ∂ρ₂ = 0 := by
      rw [← Measure.prod_apply_symm hScmeas]
      change (l.prod ρ₂) (p ⁻¹' Aᶜ) = 0
      rw [← Measure.map_apply hp hAcmeas]
      exact hAzero2
    have hzero_ae := (lintegral_eq_zero_iff hsec_meas2).mp hzero
    filter_upwards [hzero_ae] with x hx
    have hx'' : l {t : ℝ≥0 | θ t x ∉ A} = 0 := by
      simpa [Sc, p, Set.preimage] using hx
    change lebesgueNNReal.toFinite {t : ℝ≥0 | θ t x ∉ A} = 0 at hx''
    rwa [toFinite_apply_eq_zero_iff] at hx''
  let occ : U → ℝ≥0∞ := fun x => lebesgueNNReal {t : ℝ≥0 | θ t x ∈ A}
  have hocc_meas : Measurable occ := by
    have hocc_eq : occ = fun x : U => lebesgueNNReal ((fun t : ℝ≥0 => (t, x)) ⁻¹' S) := by
      funext x
      rfl
    rw [hocc_eq]
    exact measurable_measure_prodMk_right (μ := lebesgueNNReal) hSmeas
  let I : Set U := {x : U | occ x < ∞}
  have hImeas : MeasurableSet I := by
    have hpre : I = occ ⁻¹' ({∞} : Set ℝ≥0∞)ᶜ := by
      ext x
      simp only [I, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_singleton_iff, lt_top_iff_ne_top]
    rw [hpre]
    exact (hocc_meas (measurableSet_singleton (∞ : ℝ≥0∞))).compl
  have hIinv : ∀ h : ℝ≥0, θ h ⁻¹' I = I := by
    intro h
    ext x
    change occ (θ h x) < ∞ ↔ occ x < ∞
    exact lebesgueNNReal_occupancy_shift_lt_top_iff hθ A x h
  have hI_joint : MeasurableSet[MeasurableSpace.jointInvariants θ] I :=
    measurableSet_jointInvariants_iff.mpr ⟨hImeas, hIinv⟩
  have hρ₁Icompl : ρ₁ Iᶜ = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hf1] with x hx
    have hxI : x ∈ I := by
      change occ x < ∞
      dsimp only [occ]
      rw [hx]
      exact ENNReal.zero_lt_top
    simpa using hxI
  have hBtop_of_null : ∀ x : U, lebesgueNNReal {t : ℝ≥0 | θ t x ∉ A} = 0 →
      lebesgueNNReal {t : ℝ≥0 | θ t x ∈ A} = ∞ := by
    intro x hx
    have hunion : (Set.univ : Set ℝ≥0) ⊆
        {t : ℝ≥0 | θ t x ∈ A} ∪ {t : ℝ≥0 | θ t x ∉ A} := by
      intro t _
      by_cases ht : θ t x ∈ A
      · exact Or.inl ht
      · exact Or.inr ht
    have hle : lebesgueNNReal (Set.univ : Set ℝ≥0) ≤
        lebesgueNNReal {t : ℝ≥0 | θ t x ∈ A} + lebesgueNNReal {t : ℝ≥0 | θ t x ∉ A} := by
      calc
        lebesgueNNReal (Set.univ : Set ℝ≥0) ≤ lebesgueNNReal
            ({t : ℝ≥0 | θ t x ∈ A} ∪ {t : ℝ≥0 | θ t x ∉ A}) := measure_mono hunion
        _ ≤ _ := measure_union_le _ _
    have htop : lebesgueNNReal (Set.univ : Set ℝ≥0) = ∞ := Kallenberg.Internal.LevyProcesses.lebesgueNNReal_univ
    rw [htop, hx, add_zero] at hle
    exact le_antisymm le_top hle
  have hρ₂I : ρ₂ I = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hf2] with x hx
    have htop := hBtop_of_null x hx
    have hnot : x ∉ I := by
      simp [I, occ, htop]
    exact hnot
  have hρ₁I_univ : ρ₁ I = ρ₁ Set.univ := by
    have h := measure_add_measure_compl (μ := ρ₁) hImeas
    rw [hρ₁Icompl, add_zero] at h
    exact h
  have hρ₁I_zero : ρ₁ I = 0 := by
    rw [hρ_agree I hI_joint, hρ₂I]
  have hρ₁univ_zero : ρ₁ Set.univ = 0 := by
    rw [← hρ₁I_univ, hρ₁I_zero]
  have hρ₁zero : ρ₁ = 0 := Measure.measure_univ_eq_zero.mp hρ₁univ_zero
  have huniv_joint : MeasurableSet[MeasurableSpace.jointInvariants θ] Set.univ :=
    measurableSet_jointInvariants_iff.mpr ⟨MeasurableSet.univ, fun _ => by simp⟩
  have hρ₂univ_zero : ρ₂ Set.univ = 0 := by
    have h := hρ_agree Set.univ huniv_joint
    rw [hρ₁univ_zero] at h
    exact h.symm
  have hρ₂zero : ρ₂ = 0 := Measure.measure_univ_eq_zero.mp hρ₂univ_zero
  have hν₁snd_eq : ν₁.snd = μ₁ := by
    refine Measure.ext fun A hA => ?_
    have hzero := congrArg (fun m : Measure U => m A) hρ₁zero
    change (μ₁ - ν₁.snd) A = 0 at hzero
    rw [Measure.sub_apply hA hν₁le] at hzero
    exact le_antisymm (hν₁le A) (tsub_eq_zero_iff_le.mp hzero)
  have hν₂snd_eq : ν₂.snd = μ₂ := by
    refine Measure.ext fun A hA => ?_
    have hzero := congrArg (fun m : Measure U => m A) hρ₂zero
    change (μ₂ - ν₂.snd) A = 0 at hzero
    rw [Measure.sub_apply hA hν₂le] at hzero
    exact le_antisymm (hν₂le A) (tsub_eq_zero_iff_le.mp hzero)
  obtain ⟨Ω₁, m₁, P₁, π₁, σ, hP₁, hπ₁, hsurj₁, hσ, hlaw₁⟩ :=
    exists_extension_map_prodMk_eq (P := P) (G := ℝ≥0) (mG := inferInstance)
      (X := X) hX hν₁snd_eq
  obtain ⟨Ω₂, m₂, P₂, π₂, τ, hP₂, hπ₂, hsurj₂, hτ, hlaw₂⟩ :=
    exists_extension_map_prodMk_eq (P := P') (G := ℝ≥0) (mG := inferInstance)
      (X := Y) hY hν₂snd_eq
  let Z₁ : Ω₁ → U := fun ω => θ (σ ω) (X (π₁ ω))
  let Z₂ : Ω₂ → U := fun ω => θ (τ ω) (Y (π₂ ω))
  have hpair₁ : Measurable fun ω : Ω₁ => (σ ω, X (π₁ ω)) :=
    hσ.prodMk (hX.comp hπ₁.measurable)
  have hpair₂ : Measurable fun ω : Ω₂ => (τ ω, Y (π₂ ω)) :=
    hτ.prodMk (hY.comp hπ₂.measurable)
  have hZ₁meas : Measurable Z₁ := by
    have hswap : Measurable fun ω : Ω₁ => (X (π₁ ω), σ ω) :=
      (hX.comp hπ₁.measurable).prodMk hσ
    exact hθ.measurable_uncurry.comp hswap
  have hZ₂meas : Measurable Z₂ := by
    have hswap : Measurable fun ω : Ω₂ => (Y (π₂ ω), τ ω) :=
      (hY.comp hπ₂.measurable).prodMk hτ
    exact hθ.measurable_uncurry.comp hswap
  have hZ₁law : P₁.map Z₁ = ν₁.map p := by
    have hcomp : Z₁ = p ∘ (fun ω : Ω₁ => (σ ω, X (π₁ ω))) := by
      funext ω
      rfl
    rw [hcomp, ← Measure.map_map (μ := P₁) hp hpair₁, hlaw₁]
  have hZ₂law : P₂.map Z₂ = ν₂.map p := by
    have hcomp : Z₂ = p ∘ (fun ω : Ω₂ => (τ ω, Y (π₂ ω))) := by
      funext ω
      rfl
    rw [hcomp, ← Measure.map_map (μ := P₂) hp hpair₂, hlaw₂]
  have hIdent : IdentDistrib Z₁ Z₂ P₁ P₂ :=
    ⟨hZ₁meas.aemeasurable, hZ₂meas.aemeasurable,
      hZ₁law.trans (hmap.trans hZ₂law.symm)⟩
  exact ⟨Ω₁, m₁, P₁, π₁, σ, Ω₂, m₂, P₂, π₂, τ, hP₁, hπ₁, hsurj₁, hσ,
    hP₂, hπ₂, hsurj₂, hτ, by simpa [Z₁, Z₂] using hIdent⟩

/-! ### The equivalence of the conditions on the invariant σ-field -/

section Coupling

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {U : Type w} [MeasurableSpace U] {θ : ℝ≥0 → U → U}

/-- [kallenberg2021], Theorem 25.25, (i') to (iii'), in the setting of `jointTail_coupling_tfae`.
Equivalent are: (i') `X` and `Y` have the same law on the invariant σ-field; (ii') `θ_σ X` and
`θ_τ Y` have the same law for some random times `σ, τ ≥ 0`, on extensions of the two probability
spaces; (iii') the total variation distance between `∫_0^1 L(θ_{st} X) ds` and
`∫_0^1 L(θ_{st} Y) ds` tends to `0` as `t → ∞`. -/
theorem jointInvariants_coupling_tfae (hθ : IsMeasurableFlow θ) {X : Ω → U} (hX : Measurable X)
    {Y : Ω' → U} (hY : Measurable Y) :
    [∀ A, MeasurableSet[MeasurableSpace.jointInvariants θ] A → P (X ⁻¹' A) = P' (Y ⁻¹' A),
      ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π₁ : Ω₁ → Ω) (σ : Ω₁ → ℝ≥0)
        (Ω₂ : Type v) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (π₂ : Ω₂ → Ω') (τ : Ω₂ → ℝ≥0),
        IsProbabilityMeasure P₁ ∧ MeasurePreserving π₁ P₁ P ∧ Function.Surjective π₁ ∧ Measurable σ ∧
          IsProbabilityMeasure P₂ ∧ MeasurePreserving π₂ P₂ P' ∧ Function.Surjective π₂ ∧ Measurable τ ∧
            IdentDistrib (fun ω ↦ θ (σ ω) (X (π₁ ω))) (fun ω ↦ θ (τ ω) (Y (π₂ ω))) P₁ P₂,
      Tendsto (fun t ↦ etvDist ((P.map X).timeAveragedMap θ t) ((P'.map Y).timeAveragedMap θ t)) atTop (𝓝 0)].TFAE := by
  tfae_have 1 → 2 := exists_shift_coupling_of_eq_on_jointInvariants hθ hX hY
  tfae_have 2 → 3 := tendsto_timeAveraged_of_shift_coupling hθ hX hY
  tfae_have 3 → 1 := eq_on_jointInvariants_of_tendsto_timeAveraged hθ hX hY
  tfae_finish

end Coupling

end Kallenberg.Internal.ErgodicTheory
