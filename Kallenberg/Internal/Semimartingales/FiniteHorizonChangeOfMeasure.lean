/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.DensityProcessExistence
public import Kallenberg.Internal.Semimartingales.GirsanovTheorem
public import Kallenberg.Internal.Semimartingales.LeftLimitProcesses
public import Kallenberg.Internal.Semimartingales.LocalMartingales
public import Kallenberg.Internal.Semimartingales.LocallyIntegrableVariation
public import Kallenberg.Internal.Semimartingales.PathVariation
public import Kallenberg.Internal.Semimartingales.Predictability
public import Kallenberg.Internal.Semimartingales.StoppedPaths
public import Kallenberg.Internal.Semimartingales.CovariationCompensator
public import Kallenberg.Internal.Semimartingales.DensityProcessChecks

/-! # Change of measure when the filtration is complete on finite horizons

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.ChangeOfMeasure`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Elementary path and horizon helpers -/

/-- For a càdlàg path and a positive time `s` below the horizon `n`, the left limit is unchanged by
the horizon truncation. -/
private lemma leftLim_horizonPath {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {n : ℕ} {s : ℝ≥0}
    (hs : s ≤ (n : ℝ≥0)) :
    Function.leftLim (fun r : ℝ≥0 ↦ x (min r (n : ℝ≥0))) s = Function.leftLim x s := by
  by_cases hs0 : s = 0
  · subst s
    rw [leftLim_eq_of_eq_bot _ (by simp [nhdsWithin, Set.Iio]),
      leftLim_eq_of_eq_bot _ (by simp [nhdsWithin, Set.Iio])]
    simp
  · have hs_pos : 0 < s := pos_iff_ne_zero.mpr hs0
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs_pos⟩
    have hlim : Tendsto x (𝓝[<] s) (𝓝 (Function.leftLim x s)) := hx.tendsto_nhdsLT_leftLim s
    have hlim' : Tendsto (fun r : ℝ≥0 ↦ x (min r (n : ℝ≥0))) (𝓝[<] s)
        (𝓝 (Function.leftLim x s)) := by
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hrlt : r < (n : ℝ≥0) := lt_of_lt_of_le hr hs
      rw [min_eq_left hrlt.le]
    exact leftLim_eq_of_tendsto hlim'

/-- On a finite horizon, a density process restricted to the horizon is still a density process for
the trimmed measures. -/
private lemma densityProcess_horizonFiltration {Ω : Type*} {m : MeasurableSpace Ω}
    {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {n : ℕ} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsDensityProcess 𝓕 P Q Z) (hZcad : ∀ ω, IsCadlag fun t ↦ Z t ω) :
    IsDensityProcess (horizonFiltration 𝓕 n) (P.trim (𝓕.le (n : ℝ≥0)))
      (Q.trim (𝓕.le (n : ℝ≥0))) (fun t ω ↦ Z (min t (n : ℝ≥0)) ω) := by
  refine ⟨?_, Eventually.of_forall fun ω ↦ Kallenberg.Internal.Feller.isCadlag_min_const (hZcad ω) (n : ℝ≥0)⟩
  let nR : ℝ≥0 := n
  refine
    { stronglyAdapted := ?_
      nonneg := ?_
      measure_eq := ?_ }
  · intro t
    rw [horizonFiltration_apply]
    exact hZ.stronglyAdapted (min t nR)
  · intro t
    let s : ℝ≥0 := min t nR
    have hEs : MeasurableSet[𝓕 s] {ω | 0 ≤ Z s ω} :=
      ((hZ.stronglyAdapted s).measurable) measurableSet_Ici
    have hEn : MeasurableSet[𝓕 nR] {ω | 0 ≤ Z s ω} :=
      (𝓕.mono (min_le_right t nR)) _ hEs
    exact ae_of_ae_trim_of_measurableSet hEn (hZ.nonneg s)
  · intro t A hA
    rw [horizonFiltration_apply] at hA
    have hAn : MeasurableSet[𝓕 nR] A := (𝓕.mono (min_le_right t nR)) _ hA
    have hmeasZ : Measurable[𝓕 nR] fun ω ↦ ENNReal.ofReal (Z (min t nR) ω) := by
      have hsm : StronglyMeasurable[𝓕 nR] (fun ω ↦ Z (min t nR) ω) :=
        (hZ.stronglyAdapted (min t nR)).mono (𝓕.mono (min_le_right t nR))
      exact hsm.measurable.ennreal_ofReal
    calc
      (Q.trim (𝓕.le nR)) A = Q A := trim_measurableSet_eq (𝓕.le nR) hAn
      _ = ∫⁻ ω in A, ENNReal.ofReal (Z (min t nR) ω) ∂P :=
        hZ.measure_eq (min t nR) A hA
      _ = ∫⁻ ω in A, ENNReal.ofReal (Z (min t nR) ω) ∂(P.trim (𝓕.le nR)) :=
        (setLIntegral_trim (𝓕.le nR) hmeasZ hAn).symm

/-- Local martingales can be changed on a `P`-null event when the new process is known to be
strongly adapted and right-continuous for every `ω`. -/
private lemma isLocalMartingale_congr_of_progressive {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {M N : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hNad : StronglyAdapted 𝓕 N)
    (hNrc : ∀ ω, IsRightContinuous fun t ↦ N t ω) (hMN : Indistinguishable P M N) :
    IsLocalMartingale 𝓕 P N := by
  obtain ⟨τ, hτ, hmart⟩ := hM.exists_localizing
  have hNprog : IsStronglyProgressive 𝓕 N :=
    isStronglyProgressive_of_isRightContinuous hNad hNrc
  refine ⟨hNad, τ, hτ, fun n ↦ ?_⟩
  have hNst : StronglyAdapted 𝓕
      (fun t ω ↦ stoppedProcess N (τ n) t ω - N 0 ω) := fun t ↦
    ((hNprog.stronglyAdapted_stoppedProcess (hτ.isStoppingTime n) t).sub
      ((hNad 0).mono (𝓕.mono zero_le)))
  refine Martingale.congr (hmart n) hNst fun t ↦ ?_
  filter_upwards [hMN] with ω hω
  simp only [stoppedProcess, hω]

/-- The horizon truncation of a strongly predictable process is strongly predictable for the
horizon filtration. -/
private lemma stronglyPredictable_horizon {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {D : ℝ≥0 → Ω → ℝ} (n : ℕ) (hD : IsStronglyPredictable 𝓕 D) :
    IsStronglyPredictable (horizonFiltration 𝓕 n)
      (fun t ω ↦ D (min t (n : ℝ≥0)) ω) := by
  let 𝒢 := horizonFiltration 𝓕 n
  have hA0 : ∀ A : Set Ω, MeasurableSet[𝓕 0] A → MeasurableSet[𝒢 0] A := by
    intro A hA
    rw [show 𝒢 0 = 𝓕 0 by rw [horizonFiltration_apply, min_eq_left (zero_le : (0 : ℝ≥0) ≤ (n : ℝ≥0))]]
    exact hA
  have hAi : ∀ {i : ℝ≥0}, i < (n : ℝ≥0) → ∀ A : Set Ω, MeasurableSet[𝓕 i] A →
      MeasurableSet[𝒢 i] A := by
    intro i hin A hA
    rw [show 𝒢 i = 𝓕 i by rw [horizonFiltration_apply, min_eq_left hin.le]]
    exact hA
  let φ : ℝ≥0 × Ω → ℝ≥0 × Ω := fun p ↦ (min p.1 (n : ℝ≥0), p.2)
  have hφ : Measurable[𝒢.predictable, 𝓕.predictable] φ := by
    refine measurable_iff_comap_le.2 ?_
    rw [MeasurableSpace.comap_le_iff_le_map]
    refine measurableSpace_le_predictable_of_measurableSet ?_ ?_
    · intro A hA
      change MeasurableSet[𝒢.predictable] (φ ⁻¹' ({0} ×ˢ A))
      by_cases hn : n = 0
      · subst hn
        have huniv : φ ⁻¹' ({0} ×ˢ A) = (Set.univ : Set ℝ≥0) ×ˢ A := by
          ext p
          simp [φ]
        rw [huniv]
        have hset : (Set.univ : Set ℝ≥0) ×ˢ A = ({0} ×ˢ A) ∪ (Set.Ioi 0 ×ˢ A) := by
          ext p
          rcases p with ⟨t, ω⟩
          simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Set.mem_singleton_iff,
            Set.mem_Ioi]
          constructor
          · intro hω
            rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht | ht
            · exact Or.inl ⟨ht.symm, hω⟩
            · exact Or.inr ⟨ht, hω⟩
          · rintro (⟨_, hω⟩ | ⟨_, hω⟩) <;> exact hω
        rw [hset]
        exact MeasurableSet.union
          (measurableSet_predictable_singleton_bot_prod (𝓕 := 𝒢) (hA0 A hA))
          (measurableSet_predictable_Ioi_prod (𝓕 := 𝒢) (i := (0 : ℝ≥0)) (hA0 A hA))
      · have hpre : φ ⁻¹' ({0} ×ˢ A) = ({0} : Set ℝ≥0) ×ˢ A := by
          ext p
          rcases p with ⟨t, ω⟩
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, φ]
          constructor
          · rintro ⟨hmin, hω⟩
            have ht0 : t = 0 := by
              by_contra htn
              have htpos : (0 : ℝ≥0) < t := pos_iff_ne_zero.mpr htn
              have hnpos : (0 : ℝ≥0) < (n : ℝ≥0) := by exact_mod_cast Nat.pos_of_ne_zero hn
              have hpos : (0 : ℝ≥0) < min t (n : ℝ≥0) := lt_min htpos hnpos
              rw [show min t (n : ℝ≥0) = 0 from hmin] at hpos
              exact lt_irrefl 0 hpos
            exact ⟨ht0, hω⟩
          · rintro ⟨rfl, hω⟩
            exact ⟨by simp, hω⟩
        rw [hpre]
        exact measurableSet_predictable_singleton_bot_prod (𝓕 := 𝒢) (hA0 A hA)
    · intro i A hA
      change MeasurableSet[𝒢.predictable] (φ ⁻¹' (Set.Ioi i ×ˢ A))
      by_cases hin : i < (n : ℝ≥0)
      · have hpre : φ ⁻¹' (Set.Ioi i ×ˢ A) = Set.Ioi i ×ˢ A := by
          ext p
          rcases p with ⟨t, ω⟩
          simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, φ]
          constructor
          · rintro ⟨hmin, hω⟩
            exact ⟨lt_of_lt_of_le hmin (min_le_left _ _), hω⟩
          · rintro ⟨hti, hω⟩
            exact ⟨lt_min hti hin, hω⟩
        rw [hpre]
        exact measurableSet_predictable_Ioi_prod (𝓕 := 𝒢) (i := i) (hAi hin A hA)
      · have hempty : φ ⁻¹' (Set.Ioi i ×ˢ A) = ∅ := by
          ext p
          constructor
          · rintro ⟨hmin, _⟩
            have hle : min p.1 (n : ℝ≥0) ≤ i :=
              (min_le_right _ _).trans (le_of_not_gt hin)
            exact absurd hmin (not_lt.2 hle)
          · intro hp
            exact hp.elim
        rw [hempty]
        exact @MeasurableSet.empty (ℝ≥0 × Ω) 𝒢.predictable
  have hcomp : Measurable[𝒢.predictable]
      (Function.uncurry (fun t ω ↦ D (min t (n : ℝ≥0)) ω)) := by
    have hfun : Function.uncurry (fun t ω ↦ D (min t (n : ℝ≥0)) ω) =
        (Function.uncurry D) ∘ φ := rfl
    rw [hfun]
    exact hD.measurable.comp hφ
  exact hcomp.stronglyMeasurable

/-- Local integrable variation is preserved when the process is restricted to a finite horizon. -/
private lemma hasLocallyIntegrableVariation_horizon {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {D : ℝ≥0 → Ω → ℝ} (n : ℕ)
    (hD : HasLocallyIntegrableVariation 𝓕 P D) (hDpred : IsStronglyPredictable 𝓕 D)
    (hDcad : ∀ ω, IsCadlag fun t ↦ D t ω) :
    HasLocallyIntegrableVariation (horizonFiltration 𝓕 n) (P.trim (𝓕.le (n : ℝ≥0)))
      (fun t ω ↦ D (min t (n : ℝ≥0)) ω) := by
  let nR : ℝ≥0 := n
  let Dn : ℝ≥0 → Ω → ℝ := fun t ω ↦ D (min t nR) ω
  let 𝒢 := horizonFiltration 𝓕 n
  have hDn_strong : IsStronglyPredictable 𝒢 Dn := stronglyPredictable_horizon n hDpred
  have hDn_cad : ∀ ω, IsCadlag fun t ↦ Dn t ω := fun ω ↦ Kallenberg.Internal.Feller.isCadlag_min_const (hDcad ω) (n : ℝ≥0)
  have hDn_adapt : Adapted 𝒢 Dn := hDn_strong.stronglyAdapted.adapted
  constructor
  · -- finite variation on the horizon
    let E : Set Ω := {ω | eVariationOn (fun s ↦ D s ω) (Set.Icc 0 nR) = ∞}
    have hEmeas : MeasurableSet[𝓕 nR] E :=
      (Kallenberg.Internal.StochasticCalculus.measurable_eVariationOn_Icc hDpred.stronglyAdapted.adapted
        (fun ω ↦ (hDcad ω).isRightContinuous) nR) (measurableSet_singleton ∞)
    have hEP : P E = 0 := by
      have hae : ∀ᵐ ω ∂P, ω ∉ E := by
        filter_upwards [hD.hasLocallyFiniteVariation] with ω hω
        intro hmem
        have hfin : eVariationOn (fun s ↦ D s ω) (Set.Icc 0 nR) ≠ ∞ := by
          have h := hω 0 nR (Set.mem_univ _) (Set.mem_univ _)
          simpa [BoundedVariationOn, Set.univ_inter] using h
        exact hfin hmem
      rw [ae_iff] at hae
      simpa [E] using hae
    have hEn : P.trim (𝓕.le nR) E = 0 := by
      rw [trim_measurableSet_eq (𝓕.le nR) hEmeas, hEP]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hEn] with ω hω
    intro a b hmemA hmemB
    rw [BoundedVariationOn]
    have hcomp : (fun t : ℝ≥0 ↦ Dn t ω) = (fun t ↦ D t ω) ∘ (fun t : ℝ≥0 ↦ min t nR) := rfl
    have hle : eVariationOn (fun t : ℝ≥0 ↦ Dn t ω) (Set.univ ∩ Set.Icc a b) ≤
        eVariationOn (fun t ↦ D t ω) (Set.Icc 0 nR) := by
      have hminmono : Monotone (fun t : ℝ≥0 ↦ min t nR) :=
        fun x y hxy ↦ min_le_min_right nR hxy
      have h1 := eVariationOn.comp_le_of_monotoneOn (f := fun t ↦ D t ω)
        (s := Set.Icc 0 nR) (t := Set.univ ∩ Set.Icc a b) (φ := fun t : ℝ≥0 ↦ min t nR)
        (hminmono.monotoneOn _)
        (fun x _ ↦ ⟨zero_le, min_le_right _ _⟩)
      simpa [hcomp] using h1
    exact ne_top_of_le_ne_top (by simpa [E] using hω) hle
  · -- transfer the localizing sequence
    obtain ⟨τ, hτ, hτint⟩ := hD.exists_localizing
    let τ' : ℕ → Ω → WithTop ℝ≥0 := fun k ω ↦
      if τ k ω < (nR : WithTop ℝ≥0) then τ k ω else ⊤
    have hτ' : IsLocalizingSequence 𝒢 τ' (P.trim (𝓕.le nR)) :=
      isLocalizingSequence_horizonFiltration (n := n) hτ
    refine ⟨τ', hτ', fun k ↦ ?_⟩
    let S : Ω → ℝ≥0 → ℝ := fun ω t ↦ stoppedProcess D (τ k) t ω
    have hstop_eq : ∀ ω, (fun t ↦ stoppedProcess Dn (τ' k) t ω) =
        fun t ↦ S ω (min t nR) := by
      intro ω
      have hDn_eq : Dn = stoppedProcess D (fun _ : Ω ↦ (nR : WithTop ℝ≥0)) := by
        funext t ω
        simp only [Dn, stoppedProcess, untopA_min_coe]
      have hinf : (τ' k ⊓ fun _ : Ω ↦ (nR : WithTop ℝ≥0)) =
          ((fun _ : Ω ↦ (nR : WithTop ℝ≥0)) ⊓ τ k) := by
        funext ω
        rw [Pi.inf_apply, Pi.inf_apply]
        change (if τ k ω < (nR : WithTop ℝ≥0) then τ k ω else ⊤) ⊓ (nR : WithTop ℝ≥0) =
          (nR : WithTop ℝ≥0) ⊓ τ k ω
        split_ifs with h
        · exact inf_comm _ _
        · have hge : (nR : WithTop ℝ≥0) ≤ τ k ω := le_of_not_gt h
          rw [min_eq_right le_top, min_eq_left hge]
      have h1 : stoppedProcess Dn (τ' k) =
          stoppedProcess D (τ' k ⊓ fun _ : Ω ↦ (nR : WithTop ℝ≥0)) := by
        rw [hDn_eq, stoppedProcess_stoppedProcess]
      have h2 : stoppedProcess (stoppedProcess D (τ k))
          (fun _ : Ω ↦ (nR : WithTop ℝ≥0)) =
          stoppedProcess D ((fun _ : Ω ↦ (nR : WithTop ℝ≥0)) ⊓ τ k) := by
        rw [stoppedProcess_stoppedProcess]
      have h3 : stoppedProcess D (τ' k ⊓ fun _ : Ω ↦ (nR : WithTop ℝ≥0)) =
          stoppedProcess D ((fun _ : Ω ↦ (nR : WithTop ℝ≥0)) ⊓ τ k) := by
        rw [hinf]
      have hfun : stoppedProcess Dn (τ' k) =
          fun t ω => S ω (min t nR) := by
        rw [h1, h3, ← h2]
        rfl
      exact funext fun t ↦ congrFun (congrFun hfun t) ω
    have himg : (fun t : ℝ≥0 ↦ min t nR) '' (Set.univ : Set ℝ≥0) = Set.Icc 0 nR := by
      ext x
      constructor
      · rintro ⟨t, -, rfl⟩
        exact ⟨zero_le, min_le_right _ _⟩
      · intro hx
        refine ⟨x, Set.mem_univ x, ?_⟩
        exact min_eq_left hx.2
    have hf_eq : ∀ ω,
        eVariationOn (fun t ↦ stoppedProcess Dn (τ' k) t ω) Set.univ =
          eVariationOn (S ω) (Set.Icc 0 nR) := by
      intro ω
      rw [hstop_eq ω]
      have hminmono : Monotone (fun t : ℝ≥0 ↦ min t nR) :=
        fun x y hxy ↦ min_le_min_right nR hxy
      have hcomp := eVariationOn.comp_eq_of_monotoneOn (f := S ω)
        (t := (Set.univ : Set ℝ≥0)) (φ := fun t : ℝ≥0 ↦ min t nR)
        (hminmono.monotoneOn _)
      have hcomp' : eVariationOn (fun t ↦ S ω (min t nR)) Set.univ =
          eVariationOn (S ω ∘ fun t : ℝ≥0 ↦ min t nR) Set.univ := rfl
      rw [hcomp', hcomp, himg]
    have hIcc_eq : ∀ ω,
        eVariationOn (fun t ↦ stoppedProcess Dn (τ' k) t ω) (Set.Icc 0 nR) =
          eVariationOn (S ω) (Set.Icc 0 nR) := by
      intro ω
      refine eVariationOn.congr fun t ht ↦ ?_
      have hst : min t nR = t := min_eq_left ht.2
      rw [show stoppedProcess Dn (τ' k) t ω = S ω (min t nR) from congrFun (hstop_eq ω) t, hst]
    have hEqi : (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess Dn (τ' k) t ω) Set.univ) =
        fun ω ↦ eVariationOn (fun t ↦ stoppedProcess Dn (τ' k) t ω) (Set.Icc 0 nR) := by
      funext ω
      rw [hf_eq ω, ← hIcc_eq ω]
    have hAd : Adapted 𝒢 (stoppedProcess Dn (τ' k)) := by
      have hprog : IsStronglyProgressive 𝒢 Dn := hDn_strong.isStronglyProgressive
      exact (hprog.stronglyAdapted_stoppedProcess (hτ'.isStoppingTime k)).adapted
    have hrc : ∀ ω, IsRightContinuous fun t ↦ stoppedProcess Dn (τ' k) t ω := by
      intro ω
      exact isRightContinuous_stoppedProcess ((hDn_cad ω).isRightContinuous) (τ' k)
    have hmeasIcc : Measurable[𝓕 nR]
        (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess Dn (τ' k) t ω) (Set.Icc 0 nR)) := by
      have h := Kallenberg.Internal.StochasticCalculus.measurable_eVariationOn_Icc
        (𝓕 := 𝒢) hAd hrc nR
      have hmeas : (𝒢 nR) = 𝓕 nR := by
        rw [horizonFiltration_apply, min_eq_left le_rfl]
      rwa [hmeas] at h
    have hmeasf : Measurable[𝓕 nR]
        (fun ω ↦ eVariationOn (fun t ↦ stoppedProcess Dn (τ' k) t ω) Set.univ) := by
      rw [hEqi]
      exact hmeasIcc
    calc
      ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess Dn (τ' k) t ω) Set.univ
          ∂(P.trim (𝓕.le nR))
          = ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess Dn (τ' k) t ω) Set.univ ∂P :=
            lintegral_trim (𝓕.le nR) hmeasf
      _ ≤ ∫⁻ ω, eVariationOn (S ω) Set.univ ∂P := by
            refine lintegral_mono fun ω ↦ ?_
            rw [hf_eq ω]
            exact eVariationOn.mono _ (Set.subset_univ _)
      _ < ∞ := hτint k

/-- On a finite horizon, a signed compensator restricted to the horizon is a signed compensator
for the trimmed measure and the horizon filtration. -/
private lemma signedCompensator_horizon {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {X A : ℝ≥0 → Ω → ℝ} (n : ℕ) (h : IsSignedCompensator 𝓕 P X A)
    (hA_pred : IsStronglyPredictable 𝓕 A) (hA_cad : ∀ ω, IsCadlag fun t ↦ A t ω)
    (hX_cad : ∀ ω, IsCadlag fun t ↦ X t ω) :
    IsSignedCompensator (horizonFiltration 𝓕 n) (P.trim (𝓕.le (n : ℝ≥0)))
      (fun t ω ↦ X (min t (n : ℝ≥0)) ω) (fun t ω ↦ A (min t (n : ℝ≥0)) ω) := by
  let nR : ℝ≥0 := n
  let 𝒢 := horizonFiltration 𝓕 n
  let Pn := P.trim (𝓕.le nR)
  let Xn : ℝ≥0 → Ω → ℝ := fun t ω ↦ X (min t nR) ω
  let An : ℝ≥0 → Ω → ℝ := fun t ω ↦ A (min t nR) ω
  have hAn_pred : IsStronglyPredictable 𝒢 An := stronglyPredictable_horizon n hA_pred
  have hAn_adapt : Adapted 𝒢 An := hAn_pred.stronglyAdapted.adapted
  have hAn_cad : ∀ ω, IsCadlag fun t ↦ An t ω := fun ω ↦ Kallenberg.Internal.Feller.isCadlag_min_const (hA_cad ω) (n : ℝ≥0)
  have hXn_cad : ∀ ω, IsCadlag fun t ↦ Xn t ω := fun ω ↦ Kallenberg.Internal.Feller.isCadlag_min_const (hX_cad ω) (n : ℝ≥0)
  refine
    { isCadlag := Eventually.of_forall hXn_cad
      isPredictableProcess := ⟨An, hAn_pred, Eventually.of_forall fun ω t ↦ rfl⟩
      isCadlag_compensator := Eventually.of_forall hAn_cad
      zero := ?_
      hasLocallyIntegrableVariation := hasLocallyIntegrableVariation_horizon n
        h.hasLocallyIntegrableVariation hA_pred hA_cad
      isLocalMartingale := ?_ }
  · have hEmeas : MeasurableSet[𝓕 nR] {ω | A 0 ω = 0} := by
      have h0 : MeasurableSet[𝓕 0] {ω | A 0 ω = 0} :=
        (hA_pred.stronglyAdapted 0).measurable (measurableSet_singleton 0)
      exact (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ nR)) _ h0
    have hE : ∀ᵐ ω ∂P, ω ∈ {ω : Ω | A 0 ω = 0} := h.zero
    filter_upwards [ae_of_ae_trim_of_measurableSet hEmeas hE] with ω hω
    simpa [An, nR] using hω
  · have hM := isLocalMartingale_horizonFiltration_of_isLocalMartingale (P := P) (n := n)
      h.isLocalMartingale
    simpa [Xn, An, nR] using hM

/-- The complete-filter version of the change-of-measure theorem on a finite horizon. -/
private theorem isLocalMartingale_sub_integral_horizon {Ω : Type*} {m : MeasurableSpace Ω}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteOnFiniteHorizons P) {Z M D : ℝ≥0 → Ω → ℝ} (n : ℕ)
    (hZ : IsDensityProcess 𝓕 P Q Z) (hZcad : ∀ ω, IsCadlag fun t ↦ Z t ω)
    (hM : IsLocalMartingale 𝓕 P M) (hMcad : ∀ ω, IsCadlag fun t ↦ M t ω)
    (hD : IsPredictableCovariation 𝓕 P M Z D) (hDpred : IsStronglyPredictable 𝓕 D)
    (hDcad : ∀ ω, IsCadlag fun t ↦ D t ω) :
    let 𝒢 := horizonFiltration 𝓕 n
    let Qn := Q.trim (𝓕.le (n : ℝ≥0))
    IsLocalMartingale 𝒢 Qn
      (fun t ω ↦ M (min t (n : ℝ≥0)) ω -
        finiteVariationIntegral
          (fun s ω ↦ (leftLimProcess (fun r ω ↦ Z (min r (n : ℝ≥0)) ω) s ω)⁻¹)
          (fun t ω ↦ D (min t (n : ℝ≥0)) ω) t ω) := by
  intro 𝒢 Qn
  let Pn := P.trim (𝓕.le (n : ℝ≥0))
  let nR : ℝ≥0 := n
  let Zn : ℝ≥0 → Ω → ℝ := fun t ω ↦ Z (min t nR) ω
  let Mn : ℝ≥0 → Ω → ℝ := fun t ω ↦ M (min t nR) ω
  let Dn : ℝ≥0 → Ω → ℝ := fun t ω ↦ D (min t nR) ω
  have : IsProbabilityMeasure Pn := by
    constructor
    change (P.trim (𝓕.le nR)) Set.univ = 1
    rw [trim_measurableSet_eq (𝓕.le nR) MeasurableSet.univ, measure_univ]
  have : IsProbabilityMeasure Qn := by
    constructor
    change (Q.trim (𝓕.le nR)) Set.univ = 1
    rw [trim_measurableSet_eq (𝓕.le nR) MeasurableSet.univ, measure_univ]
  have : 𝒢.IsRightContinuous := horizonFiltration_isRightContinuous n
  have hGcomp : 𝒢.IsCompleteFor Pn := horizonFiltration_isCompleteFor h𝓕 n
  have hZn : IsDensityProcess 𝒢 Pn Qn Zn := densityProcess_horizonFiltration hZ hZcad
  have hMn : IsLocalMartingale 𝒢 Pn Mn :=
    isLocalMartingale_horizonFiltration_of_isLocalMartingale (P := P) hM
  have hMnCad : ∀ᵐ ω ∂Pn, IsCadlag fun t ↦ Mn t ω :=
    Eventually.of_forall fun ω ↦ Kallenberg.Internal.Feller.isCadlag_min_const (hMcad ω) (n : ℝ≥0)
  have hZnCad : ∀ᵐ ω ∂Pn, IsCadlag fun t ↦ Zn t ω :=
    Eventually.of_forall fun ω ↦ Kallenberg.Internal.Feller.isCadlag_min_const (hZcad ω) (n : ℝ≥0)
  have hZloc : IsLocalMartingale 𝒢 Pn Zn :=
    isLocalMartingale_of_martingale (martingale_and_integral_eq_one_of_isDensityProcess hZn).1
  -- `Dn` is a signed compensator of `Mn * Zn`.
  have hMZ_signed : IsSignedCompensator 𝒢 Pn (fun t ω ↦ Mn t ω * Zn t ω) Dn := by
    have h := signedCompensator_horizon (P := P) (𝓕 := 𝓕) n hD hDpred hDcad
      (fun ω ↦ (hMcad ω).mul (hZcad ω))
    simpa [Mn, Zn, Dn, nR] using h
  have hDnPred : IsStronglyPredictable 𝒢 Dn := stronglyPredictable_horizon n hDpred
  -- Existence of the optional covariation of `Mn` and `Zn`.
  have hMnSem : IsSemimartingale 𝒢 Pn Mn :=
    (isSemimartingale_of_isLocalMartingale_and_linear hGcomp).1 Mn hMn hMnCad
  have hZnSem : IsSemimartingale 𝒢 Pn Zn :=
    (isSemimartingale_of_isLocalMartingale_and_linear hGcomp).1 Zn hZloc hZnCad
  obtain ⟨⟨C, hC⟩, -, hCprops⟩ := exists_isOptionalCovariation_and_unique hGcomp hMnSem hZnSem
  obtain ⟨hC_ad, hC_cad, -, hC_fv⟩ := hCprops C hC
  -- `Dn` is a signed compensator of `C`.
  have hCD : IsSignedCompensator 𝒢 Pn C Dn :=
    (isPredictableCovariation_iff_isSignedCompensator hGcomp hMn hZloc hC Dn).1
      hMZ_signed
  -- The difference `C - Dn` has locally integrable variation.
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ C t ω - Dn t ω
  have hL_ad : Adapted 𝒢 L := hC_ad.sub hDnPred.stronglyAdapted.adapted
  have hL_cad : ∀ᵐ ω ∂Pn, IsCadlag fun t ↦ L t ω := by
    filter_upwards [hC_cad, hCD.isCadlag_compensator] with ω h1 h2
    exact h1.sub h2
  have hL_fv : HasLocallyFiniteVariation Pn L :=
    hasLocallyFiniteVariation_sub hC_fv hCD.hasLocallyIntegrableVariation.hasLocallyFiniteVariation
  have hL_liv : HasLocallyIntegrableVariation 𝒢 Pn L := by
    refine hasLocallyIntegrableVariation_of_abs_pathJump_le hGcomp hL_ad hL_cad hL_fv
      hCD.isLocalMartingale hL_cad (isLocalizingSequence_const_top 𝒢 Pn) (C := fun _ ↦ 1) ?_
    refine Eventually.of_forall fun ω k t _ _ ↦ ?_
    have h1 := abs_nonneg (pathJump (fun s ↦ L s ω) t)
    nlinarith
  -- Put `C` in the form `L + Dn`, which has locally integrable variation.
  let C' : ℝ≥0 → Ω → ℝ := fun t ω ↦ L t ω + Dn t ω
  have hCC' : Indistinguishable Pn C C' := by
    refine Eventually.of_forall fun ω t ↦ ?_
    simp only [C', L]
    ring
  have hC'_opt : IsOptionalCovariation 𝒢 Pn Mn Zn C' :=
    IsOptionalCovariation.congr hGcomp hC (Indistinguishable.refl Pn Mn)
      (Indistinguishable.refl Pn Zn) hCC'
  have hDn_C' : IsSignedCompensator 𝒢 Pn C' Dn :=
    IsSignedCompensator.congr hGcomp hCD hCC' (Indistinguishable.refl Pn Dn)
  have hL_rc : ∀ᵐ ω ∂Pn, IsRightContinuous fun t ↦ L t ω :=
    hL_cad.mono fun ω h ↦ h.isRightContinuous
  have hC'_liv : HasLocallyIntegrableVariation 𝒢 Pn C' :=
    hasLocallyIntegrableVariation_add_of_adapted hGcomp hL_ad hL_rc hL_liv
      hCD.hasLocallyIntegrableVariation
  -- Apply the complete-filter theorem on the horizon.
  have hgir := (isLocalMartingale_sub_integral_of_isDensityProcess hGcomp hZn hMn hMnCad
    hC'_opt hC'_liv).2 Dn hDn_C'
  exact hgir.1

/-- The constant zero path has locally bounded variation. -/
private lemma locallyBoundedVariationOn_zero {α : Type*} [LinearOrder α] {s : Set α} :
    LocallyBoundedVariationOn (fun _ : α ↦ (0 : ℝ)) s := by
  intro a b _ _
  have h : eVariationOn (fun _ : α ↦ (0 : ℝ)) (s ∩ Set.Icc a b) = 0 := by
    rw [eVariationOn.eq_zero_iff]
    intro x _ y _
    simp
  show eVariationOn (fun _ : α ↦ (0 : ℝ)) (s ∩ Set.Icc a b) ≠ ∞
  rw [h]
  exact ENNReal.zero_ne_top

/-- A process constant in time and measurable at time `0` is strongly predictable. -/
private lemma isStronglyPredictable_const_time_of_measurable0 {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {η : Ω → ℝ} (hη : StronglyMeasurable[𝓕 0] η) :
    IsStronglyPredictable 𝓕 (fun _ : ℝ≥0 ↦ η) := by
  have hmeas : Measurable[𝓕.predictable] (Function.uncurry (fun _ : ℝ≥0 ↦ η)) := by
    intro B hB
    have hpre : Function.uncurry (fun _ : ℝ≥0 ↦ η) ⁻¹' B =
        (Set.univ : Set ℝ≥0) ×ˢ (η ⁻¹' B) := by
      ext p
      rcases p with ⟨t, ω⟩
      simp [Function.uncurry]
    rw [hpre]
    have hηB : MeasurableSet[𝓕 0] (η ⁻¹' B) := hη.measurable hB
    have hset : (Set.univ : Set ℝ≥0) ×ˢ (η ⁻¹' B) =
        ({0} ×ˢ (η ⁻¹' B)) ∪ (Set.Ioi 0 ×ˢ (η ⁻¹' B)) := by
      ext p
      rcases p with ⟨t, ω⟩
      simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Set.mem_singleton_iff,
        Set.mem_Ioi]
      constructor
      · intro hω
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht | ht
        · exact Or.inl ⟨ht.symm, hω⟩
        · exact Or.inr ⟨ht, hω⟩
      · rintro (⟨_, hω⟩ | ⟨_, hω⟩) <;> exact hω
    rw [hset]
    exact MeasurableSet.union
      (measurableSet_predictable_singleton_bot_prod hηB)
      (measurableSet_predictable_Ioi_prod (i := (0 : ℝ≥0)) hηB)
  exact hmeas.stronglyMeasurable

/-- The indicator of `{t ≤ τ}` as a function of `t` is left-continuous. -/
private lemma leftContinuous_indicator (T : WithTop ℝ≥0) :
    IsLeftContinuous fun t : ℝ≥0 ↦
      ({x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ T}.indicator fun _ ↦ (1 : ℝ)) t := by
  intro a
  cases T with
  | top =>
      have hconst : (fun t : ℝ≥0 ↦
          ({x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)}.indicator fun _ ↦ (1 : ℝ)) t) =
          fun _ ↦ (1 : ℝ) := by
        funext t
        rw [Set.indicator_of_mem (show t ∈ {x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} from
          show (t : WithTop ℝ≥0) ≤ ⊤ from le_top) (fun _ ↦ (1 : ℝ))]
      rw [hconst]
      exact continuousWithinAt_const
  | coe c =>
      have hset : {x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} = Set.Iic c := by
        ext x; exact WithTop.coe_le_coe
      rw [hset]
      by_cases hac : a ≤ c
      · refine (continuousWithinAt_const (s := Set.Iio a) (x := a) (b := (1 : ℝ))).congr ?_ ?_
        · intro y hy
          have hyc : y ≤ c := le_of_lt (hy.trans_le hac)
          exact Set.indicator_of_mem (show y ∈ Set.Iic c from hyc) (fun _ ↦ (1 : ℝ))
        · exact Set.indicator_of_mem (show a ∈ Set.Iic c from hac) (fun _ ↦ (1 : ℝ))
      · have hca : c < a := lt_of_not_ge hac
        have hev : ∀ᶠ y in 𝓝[Set.Iio a] a,
            (fun t : ℝ≥0 ↦ (Set.Iic c).indicator (fun _ ↦ (1 : ℝ)) t) y = 0 := by
          have hmem : Set.Ioi c ∈ 𝓝 a := isOpen_Ioi.mem_nhds hca
          filter_upwards [nhdsWithin_le_nhds hmem] with y hy
          exact Set.indicator_of_notMem (show y ∉ Set.Iic c from by
            have hcy : c < y := hy
            exact not_le.2 hcy) (fun _ ↦ (1 : ℝ))
        refine (continuousWithinAt_const (s := Set.Iio a) (x := a) (b := (0 : ℝ))).congr_of_eventuallyEq
          hev ?_
        exact Set.indicator_of_notMem (show a ∉ Set.Iic c from by simpa only [Set.mem_Iic, not_le] using hac) (fun _ ↦ (1 : ℝ))

/-- Multiplying a strongly progressive process by the indicator of `{t ≤ τ}` gives a strongly
progressive process. -/
private lemma stronglyProgressive_indicator {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyProgressive 𝓕 (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) := by
  let A : ℝ≥0 → Ω → ℝ := fun t ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator fun _ ↦ (1 : ℝ)
  have hAad : Adapted 𝓕 A := fun t ↦ measurable_const.indicator (hτ.measurableSet_ge t)
  have hAstrong : StronglyAdapted 𝓕 A := hAad.stronglyAdapted
  have hAlc : ∀ ω, IsLeftContinuous fun t ↦ A t ω := by
    intro ω
    have h : (fun t : ℝ≥0 ↦ A t ω) =
        fun t : ℝ≥0 ↦ ({x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ τ ω}.indicator fun _ ↦ (1 : ℝ)) t := rfl
    rw [h]
    exact leftContinuous_indicator (τ ω)
  have hApred : IsStronglyPredictable 𝓕 A :=
    Kallenberg.Internal.Compensator.isStronglyPredictable_of_isLeftContinuous hAstrong hAlc
  have hAprog : IsStronglyProgressive 𝓕 A := hApred.isStronglyProgressive
  have hmul : IsStronglyProgressive 𝓕 fun t ω ↦ V t ω * A t ω := hV.mul hAprog
  convert hmul using 1
  funext t ω
  simpa [A] using (Set.indicator_mul_right (s := {x : Ω | (t : WithTop ℝ≥0) ≤ τ x})
    (f := V t) (g := fun _ ↦ (1 : ℝ)) (i := ω))

/-- The horizon version of `M - Z_-⁻¹ · D`, then stopped at the horizon, is the horizon truncation
of `M - Z_-¹ · D`. -/
private lemma horizonTransform_eq_stoppedProcess {Ω : Type*}
    {Z M D : ℝ≥0 → Ω → ℝ} (n : ℕ)
    (hZcad : ∀ ω, IsCadlag fun t ↦ Z t ω) (hDcad : ∀ ω, IsCadlag fun t ↦ D t ω)
    (hDvar : ∀ ω, LocallyBoundedVariationOn (fun t ↦ D t ω) Set.univ) :
    let nR : ℝ≥0 := n
    let V : ℝ≥0 → Ω → ℝ := fun s ω ↦ (leftLimProcess Z s ω)⁻¹
    let Zn : ℝ≥0 → Ω → ℝ := fun t ω ↦ Z (min t nR) ω
    let Mn : ℝ≥0 → Ω → ℝ := fun t ω ↦ M (min t nR) ω
    let Dn : ℝ≥0 → Ω → ℝ := fun t ω ↦ D (min t nR) ω
    let H : ℝ≥0 → Ω → ℝ := fun t ω ↦ Mn t ω -
      finiteVariationIntegral (fun s ω ↦ (leftLimProcess Zn s ω)⁻¹) Dn t ω
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω - finiteVariationIntegral V D t ω
    (fun t ω ↦ H (min t nR) ω) = stoppedProcess Y (fun _ : Ω ↦ (nR : WithTop ℝ≥0)) := by
  intro nR V Zn Mn Dn H Y
  funext t ω
  let s : ℝ≥0 := min t nR
  have hsle : s ≤ nR := min_le_right t nR
  have hmin_s : min s nR = s := min_eq_left hsle
  have hDn_eq : Dn = stoppedProcess D (fun _ : Ω ↦ (nR : WithTop ℝ≥0)) := by
    funext r ω
    simp only [Dn, stoppedProcess, untopA_min_coe]
  have hVn_eq : (fun r ω ↦ (leftLimProcess Zn r ω)⁻¹) =
      (fun r ω ↦ (leftLimProcess (fun u ω ↦ Z (min u nR) ω) r ω)⁻¹) := rfl
  have hstop_int : finiteVariationIntegral (fun r ω ↦ (leftLimProcess Zn r ω)⁻¹) Dn s ω =
      finiteVariationIntegral (fun r ω ↦ (leftLimProcess Zn r ω)⁻¹) D s ω := by
    rw [hDn_eq, Kallenberg.Internal.StochasticCalculus.finiteVariationIntegral_stoppedProcess
      (hDvar ω) ((hDcad ω).isRightContinuous)]
    simp only [stoppedProcess, untopA_min_coe, hmin_s]
  have hint_eq : finiteVariationIntegral (fun r ω ↦ (leftLimProcess Zn r ω)⁻¹) D s ω =
      finiteVariationIntegral V D s ω := by
    refine Kallenberg.Internal.StochasticCalculus.pathIntegral_congr (fun r ↦ D r ω) ?_
    intro r hr0 hrs
    have hrn : r ≤ nR := le_trans hrs hsle
    have hleft := leftLim_horizonPath (hZcad ω) hrn
    simp only [Zn, V, leftLimProcess]
    rw [show Function.leftLim (fun u : ℝ≥0 ↦ Z (min u nR) ω) r =
        Function.leftLim (fun u : ℝ≥0 ↦ Z u ω) r from hleft]
  simp only [stoppedProcess, untopA_min_coe]
  change M (min (min t nR) nR) ω - finiteVariationIntegral (fun r ω ↦ (leftLimProcess Zn r ω)⁻¹) Dn (min t nR) ω =
    M (min t nR) ω - finiteVariationIntegral V D (min t nR) ω
  rw [min_assoc, min_self, hstop_int, hint_eq]

/-- Stopping a local martingale at an optional time preserves being a local martingale if the
stopped process is strongly progressive. -/
private lemma isLocalMartingale_stoppedProcess_of_progressive {Ω : Type*}
    {m : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 Q M)
    (hMrc : ∀ᵐ ω ∂Q, IsRightContinuous fun t ↦ M t ω)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hSprog : IsStronglyProgressive 𝓕 (stoppedProcess M τ)) :
    IsLocalMartingale 𝓕 Q (stoppedProcess M τ) := by
  obtain ⟨σ, hσ, hmart⟩ := hM.exists_localizing
  refine ⟨hSprog.stronglyAdapted, σ, hσ, fun j ↦ ?_⟩
  let Mj : ℝ≥0 → Ω → ℝ := fun t ω ↦ stoppedProcess M (σ j) t ω - M 0 ω
  have hMj : Martingale Mj 𝓕 Q := hmart j
  have hMj_rc : ∀ᵐ ω ∂Q, IsRightContinuous fun t ↦ Mj t ω := by
    filter_upwards [hMrc] with ω hω
    exact (isRightContinuous_stoppedProcess hω (σ j)).sub (IsRightContinuous.const (c := M 0 ω))
  have hEqMj : stoppedProcess Mj τ = fun t ω =>
      stoppedProcess (stoppedProcess M τ) (σ j) t ω - M 0 ω := by
    funext t ω
    simp only [Mj, stoppedProcess_sub_const, stoppedProcess_stoppedProcess]
    rw [inf_comm]
  have hMτσ : StronglyAdapted 𝓕 (stoppedProcess Mj τ) := by
    have hAdσ : StronglyAdapted 𝓕 (stoppedProcess (stoppedProcess M τ) (σ j)) :=
      hSprog.stronglyAdapted_stoppedProcess (hσ.isStoppingTime j)
    rw [hEqMj]
    exact hAdσ.sub (fun t ↦ (hM.stronglyAdapted 0).mono (𝓕.mono zero_le))
  have hstop := martingale_stoppedProcess_of_isRightContinuous hMj hMj_rc hτ hMτσ
  have heq2 : (fun t ω => stoppedProcess (stoppedProcess M τ) (σ j) t ω -
      stoppedProcess M τ 0 ω) = stoppedProcess Mj τ := by
    funext t ω
    have hpt := congrFun (congrFun hEqMj t) ω
    rw [stoppedProcess_zero_time]
    exact hpt.symm
  rw [heq2]
  exact hstop

/-- Stopping twice at two optional times commutes. -/
private lemma stoppedProcess_swap {Ω : Type*} {E : Type*} {X : ℝ≥0 → Ω → E}
    (τ σ : Ω → WithTop ℝ≥0) :
    stoppedProcess (stoppedProcess X τ) σ = stoppedProcess (stoppedProcess X σ) τ := by
  rw [stoppedProcess_stoppedProcess, stoppedProcess_stoppedProcess, inf_comm]

/-- Stopping `M - V · D` at an optional time gives `M` stopped, minus the integral of the
indicator of `{s ≤ τ}` times `V` against `D`. -/
private lemma stoppedProcess_sub_finiteVariationIntegral_eq {Ω : Type*}
    (M V D : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :
    stoppedProcess (fun t ω ↦ M t ω - finiteVariationIntegral V D t ω) τ =
      fun t ω ↦ stoppedProcess M τ t ω -
        finiteVariationIntegral (fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then V s ω else 0) D t ω := by
  funext t ω
  simp only [stoppedProcess, finiteVariationIntegral]
  congr 1
  cases h : τ ω with
  | top =>
      have hfun : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0) then V s ω else 0) =
          fun s ↦ V s ω := by
        funext s
        exact ite_eq_left (le_top : (s : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0))
      rw [hfun]
      simp only [min_top_right]
      rfl
  | coe c =>
      have hfun : (fun s : ℝ≥0 ↦ if (s : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0) then V s ω else 0) =
          (Set.Iic c).indicator (fun s ↦ V s ω) := by
        funext s
        rw [Set.indicator]
        by_cases hs : s ≤ c
        · rw [ite_eq_left (WithTop.coe_le_coe.2 hs), ite_eq_left (show s ∈ Set.Iic c from hs)]
        · rw [ite_eq_right (fun hle ↦ hs (WithTop.coe_le_coe.1 hle)),
            ite_eq_right (show s ∉ Set.Iic c from hs)]
      rw [hfun]
      simp only [untopA_min_coe]
      exact (Kallenberg.Internal.StochasticCalculus.pathIntegral_indicator_Iic
        (fun s ↦ V s ω) (fun s ↦ D s ω) c t).symm

/-- A predictable covariation can be modified on a countable union of null events of finite
horizons so that its paths are regular and of locally finite variation for every `ω`, without
changing its class for `P` or `Q`. -/
private lemma exists_good_modification_of_predictableCovariation {Ω : Type*}
    {m : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    (h𝓕 : 𝓕.IsCompleteOnFiniteHorizons P)
    {Z M D : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕 P Q Z) (hZcad : ∀ ω, IsCadlag fun t ↦ Z t ω)
    (hM : IsLocalMartingale 𝓕 P M) (hMcad : ∀ ω, IsCadlag fun t ↦ M t ω)
    (hD : IsPredictableCovariation 𝓕 P M Z D) (hDpred : IsStronglyPredictable 𝓕 D)
    (hDcad : ∀ ω, IsCadlag fun t ↦ D t ω) :
    ∃ (N : Set Ω) (D' : ℝ≥0 → Ω → ℝ),
      (∀ S : Set Ω, S ⊆ N → MeasurableSet[𝓕 0] S) ∧ Q N = 0 ∧
        IsPredictableCovariation 𝓕 P M Z D' ∧ IsStronglyPredictable 𝓕 D' ∧
        (∀ ω, IsCadlag fun t ↦ D' t ω) ∧
        (∀ ω, LocallyBoundedVariationOn (fun t ↦ D' t ω) Set.univ) ∧
        (∀ ω, ω ∉ N → ∀ t, D' t ω = D t ω) ∧
        Indistinguishable P D D' ∧ Indistinguishable Q D D' := by
  classical
  let E : ℕ → Set Ω := fun m ↦
    {ω | eVariationOn (fun s ↦ D s ω) (Set.Icc 0 (m : ℝ≥0)) = ∞}
  have hEmeas : ∀ m : ℕ, MeasurableSet[𝓕 (m : ℝ≥0)] (E m) := by
    intro m
    have hmeas : Measurable[𝓕 (m : ℝ≥0)]
        (fun ω ↦ eVariationOn (fun s ↦ D s ω) (Set.Icc 0 (m : ℝ≥0))) :=
      Kallenberg.Internal.StochasticCalculus.measurable_eVariationOn_Icc hDpred.stronglyAdapted.adapted
        (fun ω ↦ (hDcad ω).isRightContinuous) (m : ℝ≥0)
    exact hmeas (measurableSet_singleton ∞)
  have hEP : ∀ m : ℕ, P (E m) = 0 := by
    intro m
    have hae : ∀ᵐ ω ∂P, eVariationOn (fun s ↦ D s ω) (Set.Icc 0 (m : ℝ≥0)) ≠ ∞ :=
      hD.hasLocallyIntegrableVariation.hasLocallyFiniteVariation.mono fun ω hω ↦ by
        simpa only [BoundedVariationOn, Set.univ_inter] using
          hω 0 (m : ℝ≥0) (Set.mem_univ _) (Set.mem_univ _)
    simpa [E] using ae_iff.mp hae
  let N : Set Ω := ⋃ m : ℕ, E m
  have hNall : ∀ S : Set Ω, S ⊆ N → MeasurableSet[𝓕 0] S :=
    h𝓕 E (fun m ↦ ⟨hEmeas m, hEP m⟩)
  have hNmeas : MeasurableSet[𝓕 0] N := hNall N (Set.Subset.refl _)
  have hNP : P N = 0 := measure_iUnion_null hEP
  have hNQ : Q N = 0 := hZ.toIsLocalDensity.absolutelyContinuous_on hNmeas hNP
  have hDvar_Nc : ∀ ω, ω ∉ N → LocallyBoundedVariationOn (fun t ↦ D t ω) Set.univ := by
    intro ω hω a b _ _
    rw [BoundedVariationOn, Set.univ_inter]
    obtain ⟨m, hm⟩ := exists_nat_ge (b : ℝ)
    have hbm : b ≤ (m : ℝ≥0) := by exact_mod_cast hm
    have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ≥0) (m : ℝ≥0) := by
      intro s hs
      exact ⟨zero_le, hs.2.trans hbm⟩
    have hfin : eVariationOn (fun s ↦ D s ω) (Set.Icc 0 (m : ℝ≥0)) ≠ ∞ := by
      intro hEq
      exact hω (Set.mem_iUnion.mpr ⟨m, hEq⟩)
    exact ne_top_of_le_ne_top hfin (eVariationOn.mono _ hsub)
  let D' : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else D t ω
  have hDD'P : Indistinguishable P D D' := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hNP] with ω hω t
    simp [D', hω]
  have hDD'Q : Indistinguishable Q D D' := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hNQ] with ω hω t
    simp [D', hω]
  let η : Ω → ℝ := fun ω ↦ if ω ∈ N then 0 else 1
  have hηmeas : StronglyMeasurable[𝓕 0] η := by
    have hm : Measurable[𝓕 0] η :=
      Measurable.ite hNmeas measurable_const measurable_const
    exact hm.stronglyMeasurable
  have hηpred : IsStronglyPredictable 𝓕 (fun _ : ℝ≥0 ↦ η) :=
    isStronglyPredictable_const_time_of_measurable0 hηmeas
  have hD'pred : IsStronglyPredictable 𝓕 D' := by
    have hmul : IsStronglyPredictable 𝓕 (fun t ω ↦ D t ω * η ω) :=
      isStronglyPredictable_mul hDpred hηpred
    convert hmul using 1
    funext t ω
    by_cases h : ω ∈ N <;> simp [D', η, h]
  have hD'cad : ∀ ω, IsCadlag fun t ↦ D' t ω := by
    intro ω
    by_cases h : ω ∈ N
    · have hfun : (fun t ↦ D' t ω) = fun _ ↦ (0 : ℝ) := by
        funext t; simp [D', h]
      rw [hfun]
      exact IsCadlag.const
    · have hfun : (fun t ↦ D' t ω) = fun t ↦ D t ω := by
        funext t; simp [D', h]
      rw [hfun]
      exact hDcad ω
  have hD'var : ∀ ω, LocallyBoundedVariationOn (fun t ↦ D' t ω) Set.univ := by
    intro ω
    by_cases h : ω ∈ N
    · have hfun : (fun t ↦ D' t ω) = fun _ ↦ (0 : ℝ) := by
        funext t; simp [D', h]
      rw [hfun]
      exact locallyBoundedVariationOn_zero
    · have hfun : (fun t ↦ D' t ω) = fun t ↦ D t ω := by
        funext t; simp [D', h]
      rw [hfun]
      exact hDvar_Nc ω h
  have hD'liv : HasLocallyIntegrableVariation 𝓕 P D' :=
    hasLocallyIntegrableVariation_congr hD.hasLocallyIntegrableVariation hDD'P
  have hD'off : ∀ ω, ω ∉ N → ∀ t, D' t ω = D t ω := by
    intro ω hω t
    simp [D', hω]
  refine ⟨N, D', hNall, hNQ, ?_, hD'pred, hD'cad, hD'var, hD'off, hDD'P, hDD'Q⟩
  have hMZ_cad : ∀ ω, IsCadlag fun t ↦ M t ω * Z t ω := fun ω ↦ (hMcad ω).mul (hZcad ω)
  refine
    { isCadlag := Eventually.of_forall hMZ_cad
      isPredictableProcess := ⟨D', hD'pred, Eventually.of_forall fun _ _ ↦ rfl⟩
      isCadlag_compensator := Eventually.of_forall hD'cad
      zero := ?_
      hasLocallyIntegrableVariation := hD'liv
      isLocalMartingale := ?_ }
  · filter_upwards [hD.zero] with ω hω
    by_cases h : ω ∈ N <;> simp [D', h, hω]
  · have hTarget_ind : Indistinguishable P (fun t ω ↦ M t ω * Z t ω - D t ω)
        (fun t ω ↦ M t ω * Z t ω - D' t ω) := by
      filter_upwards [hDD'P] with ω hω t
      rw [hω t]
    have hTarget_ad : StronglyAdapted 𝓕 (fun t ω ↦ M t ω * Z t ω - D' t ω) := fun t ↦
      ((hM.stronglyAdapted t).mul (hZ.stronglyAdapted t)).sub (hD'pred.stronglyAdapted t)
    have hTarget_rc : ∀ ω, IsRightContinuous fun t ↦ M t ω * Z t ω - D' t ω := fun ω ↦
      (hMZ_cad ω).isRightContinuous.sub (hD'cad ω).isRightContinuous
    exact isLocalMartingale_congr_of_progressive hD.isLocalMartingale hTarget_ad hTarget_rc hTarget_ind

/-- On every finite horizon, the change-of-measure transform of `M` and `D`, extended to a stopped
process on the whole line, is a local martingale for `Q`. -/
private lemma isLocalMartingale_stoppedProcess_of_completeOnFiniteHorizons {Ω : Type*}
    {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteOnFiniteHorizons P) {Z M D : ℝ≥0 → Ω → ℝ}
    (hZ : IsDensityProcess 𝓕 P Q Z) (hZcad : ∀ ω, IsCadlag fun t ↦ Z t ω)
    (hM : IsLocalMartingale 𝓕 P M) (hMcad : ∀ ω, IsCadlag fun t ↦ M t ω)
    (hD : IsPredictableCovariation 𝓕 P M Z D) (hDpred : IsStronglyPredictable 𝓕 D)
    (hDcad : ∀ ω, IsCadlag fun t ↦ D t ω)
    (hDvar : ∀ ω, LocallyBoundedVariationOn (fun t ↦ D t ω) Set.univ) (n : ℕ) :
    let nR : ℝ≥0 := n
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω -
      finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D t ω
    IsLocalMartingale 𝓕 Q (stoppedProcess Y (fun _ : Ω ↦ (nR : WithTop ℝ≥0))) := by
  intro nR Y
  let 𝒢 := horizonFiltration 𝓕 n
  let Qn := Q.trim (𝓕.le (n : ℝ≥0))
  let H : ℝ≥0 → Ω → ℝ := fun t ω ↦ M (min t nR) ω -
    finiteVariationIntegral
      (fun s ω ↦ (leftLimProcess (fun r ω ↦ Z (min r nR) ω) s ω)⁻¹)
      (fun t ω ↦ D (min t nR) ω) t ω
  have hHor : IsLocalMartingale 𝒢 Qn H := by
    have h := isLocalMartingale_sub_integral_horizon h𝓕 (Z := Z) (M := M) (D := D) n
      hZ hZcad hM hMcad hD hDpred hDcad
    simpa [H, nR, 𝒢, Qn] using h
  have hTrans := isLocalMartingale_of_isLocalMartingale_horizonFiltration (P := Q) (n := n) hHor
  have hEq := horizonTransform_eq_stoppedProcess (Z := Z) (M := M) (D := D) n hZcad hDcad hDvar
  dsimp only at hEq
  rw [← hEq]
  exact hTrans

/-- The level times of the density process give a `Q`-localizing sequence with a pointwise lower
bound on the left limits. The filtration need not be complete. -/
private lemma exists_isLocalizingSequence_level_of_isCompleteOnFiniteHorizons {Ω : Type*}
    {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsDensityProcess 𝓕 P Q Z) (hZcad : ∀ ω, IsCadlag fun t ↦ Z t ω) :
    ∃ T : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 T Q ∧
      ∀ (k : ℕ) (ω : Ω) (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ T k ω →
        1 / ((k : ℝ) + 1) ≤ leftLimProcess Z s ω := by
  let c : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let T : ℕ → Ω → WithTop ℝ≥0 := fun k ↦ hittingPos Z (Set.Iio (c k))
  refine ⟨T, ?_, ?_⟩
  · refine ⟨⟨fun k ↦ ?_, ?_⟩, ?_⟩
    · have hweak : IsWeaklyOptional 𝓕 (T k) :=
        Kallenberg.Internal.Martingale.isWeaklyOptional_hittingPos_of_isOpen
          hZ.toIsLocalDensity.stronglyAdapted.adapted
          (fun ω ↦ (hZcad ω).isRightContinuous) measurableSet_Iio isOpen_Iio
      rw [← Filtration.IsRightContinuous.eq (𝓕 := 𝓕)]
      exact (Kallenberg.Internal.Martingale.isWeaklyOptional_iff).1 hweak
    · filter_upwards [(ae_exists_pos_le_of_isDensityProcess_of_forall_isCadlag hZ hZcad).1] with ω hω
      refine WithTop.tendsto_nhds_top_iff _ |>.2 fun a ↦ ?_
      obtain ⟨c0, hc0, hc0le⟩ := hω (a + 1)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hc0
      filter_upwards [eventually_ge_atTop N] with k hk
      refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 (lt_add_one a)) (le_sInf ?_)
      rintro _ ⟨r, ⟨hr0, hrB⟩, rfl⟩
      rw [WithTop.coe_le_coe]
      by_contra hle
      have hra1 : r ≤ a + 1 := (lt_of_not_ge hle).le
      have hZc : c0 ≤ Z r ω := (hc0le r hra1).1
      have hck : c k ≤ c N := by
        dsimp [c]
        exact Nat.one_div_le_one_div hk
      have hckc : c k < c0 := lt_of_le_of_lt hck hN
      have hrB' : Z r ω < c k := hrB
      linarith
    · filter_upwards with ω k l hkl
      have hck : c l ≤ c k := by
        dsimp [c]
        exact Nat.one_div_le_one_div hkl
      refine sInf_le_sInf (Set.image_mono fun r hr ↦ ?_)
      exact ⟨hr.1, lt_of_lt_of_le hr.2 hck⟩
  · intro k ω s hs0 hsle
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
    have hlim : Tendsto (fun r : ℝ≥0 ↦ Z r ω) (𝓝[<] s) (𝓝 (Function.leftLim (fun r : ℝ≥0 ↦ Z r ω) s)) :=
      (hZcad ω).tendsto_nhdsLT_leftLim s
    refine ge_of_tendsto hlim ?_
    have hmem : Set.Ioi (0 : ℝ≥0) ∈ 𝓝 s := (isOpen_Ioi).mem_nhds hs0
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hmem] with r hrs hrpos
    refine le_of_not_gt fun hlt ↦ ?_
    have hrIn : r ∈ ({t : ℝ≥0 | 0 < t ∧ Z t ω ∈ Set.Iio (c k)}) :=
      ⟨hrpos, hlt⟩
    have hTle : T k ω ≤ (r : WithTop ℝ≥0) := by
      exact sInf_le ⟨r, hrIn, rfl⟩
    have hltT : (r : WithTop ℝ≥0) < T k ω :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.2 (show r < s from hrs)) hsle
    exact absurd hltT (not_lt.2 hTle)

/-- Without completeness of the filtration, the transform `M - Z_-⁻¹ · D` has regular paths
almost surely for `Q` when `D` is regular and of locally finite variation for every `ω`. -/
private lemma ae_isCadlag_sub_finiteVariationIntegral_of_isCompleteOnFiniteHorizons {Ω : Type*}
    {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {Z : ℝ≥0 → Ω → ℝ} {M D : ℝ≥0 → Ω → ℝ}
    (hZ : IsDensityProcess 𝓕 P Q Z) (hZcad : ∀ ω, IsCadlag fun t ↦ Z t ω)
    (hMcad : ∀ ω, IsCadlag fun t ↦ M t ω) (hDadapt : Adapted 𝓕 D)
    (hDcad : ∀ ω, IsCadlag fun t ↦ D t ω) (hDvarP : HasLocallyFiniteVariation P D)
    (hDvarAll : ∀ ω, LocallyBoundedVariationOn (fun t ↦ D t ω) Set.univ) :
    ∀ᵐ ω ∂Q, IsCadlag fun t ↦ M t ω -
      finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D t ω := by
  have hleftProg : IsStronglyProgressive 𝓕 (leftLimProcess Z) :=
    (isStronglyPredictable_leftLimProcess hZ.stronglyAdapted hZcad).isStronglyProgressive
  have hVprog : IsStronglyProgressive 𝓕 (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) := fun t ↦
    (hleftProg t).measurable.inv.stronglyMeasurable
  have hintQ := (ae_exists_pos_le_of_isDensityProcess_of_forall_isCadlag hZ hZcad).2
    D hDadapt hDcad hDvarP
  filter_upwards [hintQ] with ω hint
  have hm : Measurable fun s : ℝ≥0 ↦ (leftLimProcess Z s ω)⁻¹ :=
    measurable_section_of_isStronglyProgressive hVprog ω
  have hv : ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 ↦ (leftLimProcess Z s ω)⁻¹)
      (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ D s ω) := fun t ↦
    integrableOn_of_lintegral_lt_top hm (hint t)
  have hGv : LocallyBoundedVariationOn
      (finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D · ω) Set.univ :=
    locallyBoundedVariationOn_pathIntegral (hDvarAll ω) ((hDcad ω).isRightContinuous) hv
  have hGrc : IsRightContinuous
      (finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D · ω) :=
    isRightContinuous_pathIntegral (hDvarAll ω) ((hDcad ω).isRightContinuous) hv
  have hGcad : IsCadlag
      (finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D · ω) :=
    isCadlag_of_isRightContinuous_of_locallyBoundedVariationOn hGv hGrc
  exact (hMcad ω).sub hGcad

/-- Stopping the transform `M - Z_-⁻¹ · D` at a density level time gives a strongly progressive
process with right-continuous paths for every `ω`. -/
private lemma stoppedProcess_level_progressive {Ω : Type*} {m : MeasurableSpace Ω}
    {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {Z M D : ℝ≥0 → Ω → ℝ}
    (hZ : IsDensityProcess 𝓕 P Q Z) (hZcad : ∀ ω, IsCadlag fun t ↦ Z t ω)
    (hM : IsLocalMartingale 𝓕 P M) (hMcad : ∀ ω, IsCadlag fun t ↦ M t ω)
    (hDpred : IsStronglyPredictable 𝓕 D) (hDcad : ∀ ω, IsCadlag fun t ↦ D t ω)
    (hDvarAll : ∀ ω, LocallyBoundedVariationOn (fun t ↦ D t ω) Set.univ)
    (T : ℕ → Ω → WithTop ℝ≥0) (hT : IsLocalizingSequence 𝓕 T Q)
    (hTle : ∀ (k : ℕ) (ω : Ω) (s : ℝ≥0), 0 < s → (s : WithTop ℝ≥0) ≤ T k ω →
      1 / ((k : ℝ) + 1) ≤ leftLimProcess Z s ω) (k : ℕ) :
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω -
      finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D t ω
    IsStronglyProgressive 𝓕 (stoppedProcess Y (T k)) ∧
      (∀ ω, IsRightContinuous fun t ↦ stoppedProcess Y (T k) t ω) := by
  intro Y
  let V : ℝ≥0 → Ω → ℝ := fun s ω ↦ (leftLimProcess Z s ω)⁻¹
  have hleftProg : IsStronglyProgressive 𝓕 (leftLimProcess Z) :=
    (isStronglyPredictable_leftLimProcess hZ.stronglyAdapted hZcad).isStronglyProgressive
  have hVprog : IsStronglyProgressive 𝓕 V := fun t ↦
    (hleftProg t).measurable.inv.stronglyMeasurable
  let Vk : ℝ≥0 → Ω → ℝ := fun s ω ↦
    if (s : WithTop ℝ≥0) ≤ T k ω then V s ω else 0
  have hVkprog : IsStronglyProgressive 𝓕 Vk := by
    have h := stronglyProgressive_indicator hVprog (hT.isStoppingTime k)
    convert h using 1
    funext t ω
    simp only [Vk, V, Set.indicator_apply, Set.mem_ofPred_eq]
  have hTstop : IsStoppingTime 𝓕 (T k) := hT.isStoppingTime k
  have hDadapt : Adapted 𝓕 D := hDpred.stronglyAdapted.adapted
  have hVk_int : ∀ ω, ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 ↦ Vk s ω)
      (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ D s ω) := by
    intro ω t
    have hsec : Measurable fun s : ℝ≥0 ↦ Vk s ω :=
      measurable_section_of_isStronglyProgressive hVkprog ω
    have hconst : IntegrableOn (fun _ : ℝ≥0 ↦ ((k : ℝ) + 1)) (Set.Ioc 0 t)
        (pathVariationMeasure fun s ↦ D s ω) :=
      integrableOn_const (by simpa using (pathVariationMeasure_Ioc_lt_top (hDvarAll ω)
        ((hDcad ω).isRightContinuous) t).ne) (by simp)
    refine hconst.mono' hsec.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hspos : 0 < s := hs.1
    by_cases hle : (s : WithTop ℝ≥0) ≤ T k ω
    · have hVeq : Vk s ω = (leftLimProcess Z s ω)⁻¹ := by
        change (if (s : WithTop ℝ≥0) ≤ T k ω then V s ω else 0) = V s ω
        exact ite_eq_left hle
      have hc := hTle k ω s hspos hle
      have hcpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
      have hlpos : 0 < leftLimProcess Z s ω := lt_of_lt_of_le hcpos hc
      rw [hVeq, Real.norm_eq_abs, abs_inv, abs_of_pos hlpos]
      have hinv : (leftLimProcess Z s ω)⁻¹ ≤ ((k : ℝ) + 1) := by
        calc (leftLimProcess Z s ω)⁻¹ ≤ (1 / ((k : ℝ) + 1))⁻¹ :=
              inv_anti₀ hcpos hc
          _ = (k : ℝ) + 1 := by field_simp
      exact hinv
    · have hVeq : Vk s ω = 0 := by
        change (if (s : WithTop ℝ≥0) ≤ T k ω then V s ω else 0) = 0
        exact ite_eq_right hle
      rw [hVeq]
      simpa using (show (0 : ℝ) ≤ (k : ℝ) + 1 by positivity)
  have hGk_cad : ∀ ω, IsCadlag fun t ↦ finiteVariationIntegral Vk D t ω := by
    intro ω
    have hv := hVk_int ω
    have hGv := locallyBoundedVariationOn_pathIntegral (hDvarAll ω) ((hDcad ω).isRightContinuous) hv
    have hGrc := isRightContinuous_pathIntegral (hDvarAll ω) ((hDcad ω).isRightContinuous) hv
    exact isCadlag_of_isRightContinuous_of_locallyBoundedVariationOn hGv hGrc
  have hGk_cad_all : ∀ ω, IsRightContinuous fun t ↦ finiteVariationIntegral Vk D t ω :=
    fun ω ↦ (hGk_cad ω).isRightContinuous
  have hGk_ad : Adapted 𝓕 (finiteVariationIntegral Vk D) :=
    adapted_finiteVariationIntegral_of_isCadlag hDadapt (fun ω ↦ (hDcad ω).isRightContinuous)
      hDvarAll hVkprog
  have hY_eq : stoppedProcess Y (T k) = fun t ω ↦
      stoppedProcess M (T k) t ω - finiteVariationIntegral Vk D t ω := by
    have h := stoppedProcess_sub_finiteVariationIntegral_eq M V D (T k)
    simpa [Y, Vk, V] using h
  have hMad : StronglyAdapted 𝓕 M := hM.stronglyAdapted
  have hMprog : IsStronglyProgressive 𝓕 M :=
    isStronglyProgressive_of_isRightContinuous hMad (fun ω ↦ (hMcad ω).isRightContinuous)
  have hMstop : StronglyAdapted 𝓕 (stoppedProcess M (T k)) :=
    hMprog.stronglyAdapted_stoppedProcess hTstop
  have hSad : StronglyAdapted 𝓕 (stoppedProcess Y (T k)) := by
    rw [hY_eq]
    exact hMstop.sub (fun t ↦ (hGk_ad t).stronglyMeasurable)
  have hSrc : ∀ ω, IsRightContinuous fun t ↦ stoppedProcess Y (T k) t ω := by
    intro ω
    rw [show (fun t ↦ stoppedProcess Y (T k) t ω) =
        fun t ↦ stoppedProcess M (T k) t ω - finiteVariationIntegral Vk D t ω from
      funext fun t ↦ congrFun (congrFun hY_eq t) ω]
    exact (isRightContinuous_stoppedProcess ((hMcad ω).isRightContinuous) (T k)).sub
      (hGk_cad_all ω)
  exact ⟨isStronglyProgressive_of_isRightContinuous hSad hSrc, hSrc⟩

/-- If all horizon-stopped processes are local martingales for `Q` and the stopped process at a
density level time is progressive, then that stopped process is a local martingale for `Q`. -/
private lemma isLocalMartingale_level_stoppedProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {Q : Measure Ω} [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {Y : ℝ≥0 → Ω → ℝ} {T : ℕ → Ω → WithTop ℝ≥0} (hT : IsLocalizingSequence 𝓕 T Q) (k : ℕ)
    (hSprog : IsStronglyProgressive 𝓕 (stoppedProcess Y (T k)))
    (hSrc : ∀ ω, IsRightContinuous fun t ↦ stoppedProcess Y (T k) t ω)
    (hYrc : ∀ᵐ ω ∂Q, IsRightContinuous fun t ↦ Y t ω)
    (hYnat : ∀ n : ℕ, IsLocalMartingale 𝓕 Q
      (stoppedProcess Y (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0)))) :
    IsLocalMartingale 𝓕 Q (stoppedProcess Y (T k)) := by
  let S : ℝ≥0 → Ω → ℝ := stoppedProcess Y (T k)
  refine isLocalMartingale_of_forall_stoppedProcess_of_rc hSprog.stronglyAdapted hSrc
    (Kallenberg.Internal.StochasticCalculus.isLocalizingSequence_natCast 𝓕 Q) fun n ↦ ?_
  let c : Ω → WithTop ℝ≥0 := fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)
  let M : ℝ≥0 → Ω → ℝ := stoppedProcess Y c
  have hMrc : ∀ᵐ ω ∂Q, IsRightContinuous fun t ↦ M t ω := by
    filter_upwards [hYrc] with ω hω
    exact isRightContinuous_stoppedProcess hω c
  have hTstop : IsStoppingTime 𝓕 (T k) := hT.isStoppingTime k
  have hswap := stoppedProcess_swap (X := Y) (T k) c
  have hprogM : IsStronglyProgressive 𝓕 (stoppedProcess M (T k)) := by
    have h := hSprog.stoppedProcess (isStoppingTime_const 𝓕 (n : ℝ≥0))
    have hc : c = fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0) := rfl
    rw [← hc] at h
    rwa [hswap] at h
  have hLM := isLocalMartingale_stoppedProcess_of_progressive (hYnat n) hMrc hTstop hprogM
  change IsLocalMartingale 𝓕 Q (stoppedProcess (stoppedProcess Y (T k)) c)
  rwa [hswap]

/-- Strong adaptedness is preserved by changing a process arbitrarily on a set all of whose
subsets are measurable at time `0`. -/
private lemma stronglyAdapted_of_eq_off_allSubsetsMeasurable {Ω : Type*}
    {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {N : Set Ω}
    (hN : ∀ S : Set Ω, S ⊆ N → MeasurableSet[𝓕 0] S)
    {A B : ℝ≥0 → Ω → ℝ} (hB : StronglyAdapted 𝓕 B)
    (hAB : ∀ ω, ω ∉ N → ∀ t, A t ω = B t ω) :
    StronglyAdapted 𝓕 A := by
  intro t
  apply Measurable.stronglyMeasurable
  intro Bset hBset
  have hNmeas : MeasurableSet[𝓕 0] N := hN N (Set.Subset.refl N)
  have hNt : MeasurableSet[𝓕 t] N := (𝓕.mono zero_le) _ hNmeas
  have hBpre : MeasurableSet[𝓕 t] (B t ⁻¹' Bset) := (hB t).measurable hBset
  have hsub : ((A t) ⁻¹' Bset ∩ N) ⊆ N := Set.inter_subset_right
  have hsubmeas : MeasurableSet[𝓕 0] ((A t) ⁻¹' Bset ∩ N) := hN _ hsub
  have hsubt : MeasurableSet[𝓕 t] ((A t) ⁻¹' Bset ∩ N) := (𝓕.mono zero_le) _ hsubmeas
  have hEq : (A t) ⁻¹' Bset = (B t ⁻¹' Bset \ N) ∪ ((A t) ⁻¹' Bset ∩ N) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
    constructor
    · intro hω
      by_cases hmem : ω ∈ N
      · exact Or.inr ⟨hω, hmem⟩
      · exact Or.inl ⟨by rwa [← hAB ω hmem t], hmem⟩
    · rintro (⟨hω, hmem⟩ | ⟨hω, _⟩)
      · by_cases hmem' : ω ∈ N
        · exact absurd hmem' hmem
        · rwa [hAB ω hmem' t]
      · exact hω
  rw [hEq]
  exact (hBpre.diff hNt).union hsubt

/-- A local martingale can be replaced by a `Q`-indistinguishable strongly adapted process if all
of its stopped processes are strongly adapted. -/
private lemma isLocalMartingale_congr_of_stops {Ω : Type*} {m : MeasurableSpace Ω}
    {Q : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {M N : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 Q M) (hNad : StronglyAdapted 𝓕 N)
    (hMN : Indistinguishable Q M N)
    (hNst : ∀ (σ : Ω → WithTop ℝ≥0), IsStoppingTime 𝓕 σ →
      StronglyAdapted 𝓕 (stoppedProcess N σ)) :
    IsLocalMartingale 𝓕 Q N := by
  obtain ⟨τ, hτ, hmart⟩ := hM.exists_localizing
  refine ⟨hNad, τ, hτ, fun n ↦ ?_⟩
  have hNst_n : StronglyAdapted 𝓕
      (fun t ω ↦ stoppedProcess N (τ n) t ω - N 0 ω) := fun t ↦
    ((hNst (τ n) (hτ.isStoppingTime n)) t).sub ((hNad 0).mono (𝓕.mono zero_le))
  refine Martingale.congr (hmart n) hNst_n fun t ↦ ?_
  filter_upwards [hMN] with ω hω
  simp only [stoppedProcess, hω]

/-- [kallenberg2021], Theorem 20.9, when `𝓕` is only complete on finite horizons. -/
theorem isLocalMartingale_sub_integral_of_isCompleteOnFiniteHorizons {Ω : Type*}
    {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteOnFiniteHorizons P) {Z M D : ℝ≥0 → Ω → ℝ}
    (hZ : IsDensityProcess 𝓕 P Q Z) (hZcad : ∀ ω, IsCadlag fun t ↦ Z t ω)
    (hM : IsLocalMartingale 𝓕 P M) (hMcad : ∀ ω, IsCadlag fun t ↦ M t ω)
    (hD : IsPredictableCovariation 𝓕 P M Z D) (hDpred : IsStronglyPredictable 𝓕 D)
    (hDcad : ∀ ω, IsCadlag fun t ↦ D t ω) :
    IsLocalMartingale 𝓕 Q
        (fun t ω ↦ M t ω - finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D t ω) ∧
      ∀ᵐ ω ∂Q,
        IsCadlag fun t ↦ M t ω - finiteVariationIntegral (fun s ω ↦ (leftLimProcess Z s ω)⁻¹) D t ω := by
  let V : ℝ≥0 → Ω → ℝ := fun s ω ↦ (leftLimProcess Z s ω)⁻¹
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω - finiteVariationIntegral V D t ω
  obtain ⟨N, D', hNall, hNQ, hD'PC, hD'pred, hD'cad, hD'varAll, hD'off, hDD'P, hDD'Q⟩ :=
    exists_good_modification_of_predictableCovariation h𝓕 hZ hZcad hM hMcad hD hDpred hDcad
  let Y' : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω - finiteVariationIntegral V D' t ω
  have hVprog : IsStronglyProgressive 𝓕 V := by
    have hleftProg : IsStronglyProgressive 𝓕 (leftLimProcess Z) :=
      (isStronglyPredictable_leftLimProcess hZ.stronglyAdapted hZcad).isStronglyProgressive
    exact fun t ↦ (hleftProg t).measurable.inv.stronglyMeasurable
  have hD'adapt : Adapted 𝓕 D' := hD'pred.stronglyAdapted.adapted
  have hG'ad : Adapted 𝓕 (finiteVariationIntegral V D') :=
    adapted_finiteVariationIntegral_of_isCadlag hD'adapt (fun ω ↦ (hD'cad ω).isRightContinuous)
      hD'varAll hVprog
  have hY'ad : StronglyAdapted 𝓕 Y' := fun t ↦
    ((hM.stronglyAdapted t).sub (hG'ad t).stronglyMeasurable)
  have hY'cad : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ Y' t ω := by
    have h := ae_isCadlag_sub_finiteVariationIntegral_of_isCompleteOnFiniteHorizons hZ hZcad
      hMcad hD'adapt hD'cad hD'PC.hasLocallyIntegrableVariation.hasLocallyFiniteVariation hD'varAll
    simpa [Y', V] using h
  have hY'nat : ∀ n : ℕ, IsLocalMartingale 𝓕 Q
      (stoppedProcess Y' (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0))) := by
    intro n
    have h := isLocalMartingale_stoppedProcess_of_completeOnFiniteHorizons (Z := Z) (M := M)
      (D := D') h𝓕 hZ hZcad hM hMcad hD'PC hD'pred hD'cad hD'varAll n
    simpa [Y', V] using h
  obtain ⟨T, hT, hTle⟩ :=
    exists_isLocalizingSequence_level_of_isCompleteOnFiniteHorizons hZ hZcad
  have hS'prog : ∀ k : ℕ, IsStronglyProgressive 𝓕 (stoppedProcess Y' (T k)) := by
    intro k
    have h := (stoppedProcess_level_progressive (Q := Q) (Z := Z) (M := M) (D := D')
      hZ hZcad hM hMcad hD'pred hD'cad hD'varAll T hT (by
        intro k ω s hs hsle
        exact hTle k ω s hs hsle) k).1
    simpa [Y', V] using h
  have hS'rc : ∀ k : ℕ, ∀ ω, IsRightContinuous fun t ↦ stoppedProcess Y' (T k) t ω := by
    intro k ω
    have h := (stoppedProcess_level_progressive (Q := Q) (Z := Z) (M := M) (D := D')
      hZ hZcad hM hMcad hD'pred hD'cad hD'varAll T hT (by
        intro k' ω' s hs hsle
        exact hTle k' ω' s hs hsle) k).2 ω
    simpa [Y', V] using h
  have hS'LM : ∀ k : ℕ, IsLocalMartingale 𝓕 Q (stoppedProcess Y' (T k)) := by
    intro k
    exact isLocalMartingale_level_stoppedProcess hT k (hS'prog k) (hS'rc k)
      (hY'cad.mono fun ω h ↦ h.isRightContinuous) hY'nat
  -- Glue the stopped local martingales at the level times to obtain the local martingale `Y'`.
  have hY'st : ∀ (k : ℕ) (σ : Ω → WithTop ℝ≥0), IsStoppingTime 𝓕 σ →
      StronglyAdapted 𝓕 (stoppedProcess (stoppedProcess Y' (T k)) σ) :=
    fun k σ hσ ↦ (hS'prog k).stronglyAdapted_stoppedProcess hσ
  have hY'LM : IsLocalMartingale 𝓕 Q Y' :=
    isLocalMartingale_of_stronglyAdapted_stoppedProcess hY'ad
      (hY'cad.mono fun ω h ↦ h.isRightContinuous) hT hS'LM hY'st
  -- Off `N`, the original process and the modified one coincide.
  have hYoff : ∀ ω, ω ∉ N → ∀ t, Y t ω = Y' t ω := by
    intro ω hω t
    have hDfun : (fun s : ℝ≥0 ↦ D' s ω) = fun s ↦ D s ω := by
      funext s
      exact hD'off ω hω s
    simp only [Y, Y', finiteVariationIntegral]
    rw [hDfun]
  have hSoff : ∀ (k : ℕ) (ω : Ω), ω ∉ N → ∀ t,
      stoppedProcess Y (T k) t ω = stoppedProcess Y' (T k) t ω := by
    intro k ω hω t
    simp only [stoppedProcess]
    exact hYoff ω hω _
  have hS_ad : ∀ k : ℕ, StronglyAdapted 𝓕 (stoppedProcess Y (T k)) := by
    intro k
    exact stronglyAdapted_of_eq_off_allSubsetsMeasurable hNall (hS'prog k).stronglyAdapted
      (hSoff k)
  have hS_stops : ∀ (k : ℕ) (σ : Ω → WithTop ℝ≥0), IsStoppingTime 𝓕 σ →
      StronglyAdapted 𝓕 (stoppedProcess (stoppedProcess Y (T k)) σ) := by
    intro k σ hσ
    have hB : StronglyAdapted 𝓕 (stoppedProcess (stoppedProcess Y' (T k)) σ) :=
      (hS'prog k).stronglyAdapted_stoppedProcess hσ
    refine stronglyAdapted_of_eq_off_allSubsetsMeasurable hNall hB ?_
    intro ω hω t
    simp only [stoppedProcess]
    exact hYoff ω hω _
  have hSLM : ∀ k : ℕ, IsLocalMartingale 𝓕 Q (stoppedProcess Y (T k)) := by
    intro k
    have hMN : Indistinguishable Q (stoppedProcess Y' (T k)) (stoppedProcess Y (T k)) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hNQ] with ω hω t
      exact (hSoff k ω hω t).symm
    exact isLocalMartingale_congr_of_stops (hS'LM k) (hS_ad k) hMN (hS_stops k)
  -- Original process: adapted off the totally measurable `P`-null event `N`, regular for `Q`.
  have hYad : StronglyAdapted 𝓕 Y :=
    stronglyAdapted_of_eq_off_allSubsetsMeasurable hNall hY'ad hYoff
  have hYcad : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ Y t ω := by
    filter_upwards [hY'cad, measure_eq_zero_iff_ae_notMem.1 hNQ] with ω hcad hω
    have hfun : (fun t ↦ Y t ω) = fun t ↦ Y' t ω := funext fun t ↦ hYoff ω hω t
    rwa [hfun]
  have hYrc : ∀ᵐ ω ∂Q, IsRightContinuous fun t ↦ Y t ω :=
    hYcad.mono fun ω h ↦ h.isRightContinuous
  have hYLM : IsLocalMartingale 𝓕 Q Y :=
    isLocalMartingale_of_stronglyAdapted_stoppedProcess hYad hYrc hT hSLM hS_stops
  exact ⟨hYLM, hYcad⟩

end Kallenberg.Internal.Semimartingales
