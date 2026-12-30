/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.GirsanovIntegrals
public import Kallenberg.Internal.BrownianCalculus.GeneralGirsanovSemimartingales
public import Kallenberg.Internal.BrownianCalculus.PathAlgebra

/-! # Auxiliary results: stochastic integrals under the change of measure, no completeness

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Girsanov`.

For every time `T`, the probability `R T = Z_T · P` on the space completed for `P` is equal to `Q`
on `𝓕 T`, and the results for a complete filtration apply to it. The transformed local martingales,
their covariations and the Stieltjes integrals have versions progressive for `𝓕`. Their properties
up to the time `T` are events of `𝓕 T`, so they pass from `R T` to `Q`. The integral for `Q` is then
identified by its covariations. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

/-! ### Stieltjes integrals up to a time, as variables measurable at that time -/

section Regular

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

private lemma locallyBoundedVariationOn_min {x : ℝ≥0 → ℝ} {T : ℝ≥0} (h : eVariationOn x (Set.Icc 0 T) ≠ ∞) :
    LocallyBoundedVariationOn (fun t ↦ x (min t T)) Set.univ := by
  intro a b _ _
  exact ne_top_of_le_ne_top h (eVariationOn.comp_le_of_monotoneOn x (fun t ↦ min t T)
    (fun _ _ _ _ hst ↦ min_le_min_right T hst) fun s _ ↦ ⟨zero_le, min_le_right _ _⟩)

/-- If all the values of `D` are measurable for `𝓕 T`, and `D` is regular for every `ω`, the
integrals of a progressive `V` over `(0, T]` are measurable for `𝓕 T`. -/
private lemma measurable_integrals_of_regular {D V : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hD : ∀ t, Measurable[𝓕 T] (D t))
    (hDc : ∀ ω, Continuous fun t ↦ D t ω) (hDv : ∀ ω, LocallyBoundedVariationOn (fun t ↦ D t ω) Set.univ)
    (hV : IsStronglyProgressive 𝓕 V) :
    (Measurable[𝓕 T] fun ω ↦ ∫⁻ s in Set.Ioc 0 T, ‖V s ω‖ₑ ∂pathVariationMeasure fun s ↦ D s ω) ∧
      Measurable[𝓕 T] (finiteVariationIntegral V D T) := by
  let 𝓖 : Filtration ℝ≥0 m := ⟨fun t ↦ 𝓕 (max t T), fun _ _ h ↦ 𝓕.mono (max_le_max_right T h), fun _ ↦ 𝓕.le _⟩
  have h𝓖 : 𝓖 T ≤ 𝓕 T := 𝓕.mono (max_self T).le
  have hD𝓖 : Adapted 𝓖 D := fun t ↦ (hD t).mono (𝓕.mono (le_max_right _ _)) le_rfl
  have hV𝓖 : IsStronglyProgressive 𝓖 V := fun t ↦
    (hV t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (𝓕.mono (le_max_left t T))))
  have hrc (ω : Ω) : IsRightContinuous fun t ↦ D t ω := (hDc ω).isRightContinuous
  have hF := Kallenberg.Internal.Semimartingales.adapted_increasingIntegral_of_isCadlag (V := fun s ω ↦ ‖V s ω‖ₑ)
    (adapted_pathVariation hD𝓖 hrc) (fun ω ↦ monotone_pathVariation (hDv ω))
    (fun ω ↦ isRightContinuous_pathVariation (hDv ω) (hrc ω)) (fun t ↦ continuous_enorm.comp_stronglyMeasurable (hV𝓖 t)) T
  have hJ := Kallenberg.Internal.Semimartingales.adapted_finiteVariationIntegral_of_isCadlag hD𝓖 hrc hDv hV𝓖 T
  exact ⟨hF.mono h𝓖 le_rfl, hJ.mono h𝓖 le_rfl⟩

/-- Let `A` be adapted and `V` progressive, and let `G` be an event of `𝓕 T` on which `A` is
continuous on `[0, T]`. There are an event `H ⊆ G` of `𝓕 T`, on which `A` has finite variation on
`[0, T]`, and variables `F` and `J`, measurable for `𝓕 T`, with the following property. If `ω` is in
`G` and `A` is equal on `[0, T]` to a continuous path `c` of locally finite variation, then `ω` is
in `H`, and `F = ∫_0^T |V| |dc|` and `J = ∫_0^T V dc` at `ω`. -/
theorem exists_measurable_integrals {A V : ℝ≥0 → Ω → ℝ} (hA : Adapted 𝓕 A) (hV : IsStronglyProgressive 𝓕 V) {T : ℝ≥0} {G : Set Ω}
    (hG : MeasurableSet[𝓕 T] G) (hGc : ∀ ω ∈ G, ContinuousOn (fun t ↦ A t ω) (Set.Icc 0 T)) :
    ∃ (H : Set Ω) (F : Ω → ℝ≥0∞) (J : Ω → ℝ), MeasurableSet[𝓕 T] H ∧ Measurable[𝓕 T] F ∧ Measurable[𝓕 T] J ∧
      (∀ ω ∈ H, ω ∈ G ∧ eVariationOn (fun t ↦ A t ω) (Set.Icc 0 T) ≠ ∞) ∧
      ∀ (ω : Ω) (c : ℝ≥0 → ℝ), ω ∈ G → (∀ t ≤ T, A t ω = c t) → Continuous c → LocallyBoundedVariationOn c Set.univ →
        ω ∈ H ∧ F ω = ∫⁻ s in Set.Ioc 0 T, ‖V s ω‖ₑ ∂pathVariationMeasure c ∧ J ω = pathIntegral (fun s ↦ V s ω) c T := by
  classical
  obtain ⟨E, hE, hEv⟩ := exists_measurableSet_eVariationOn_ne_top hA T
  let H : Set Ω := G ∩ E
  have hH : MeasurableSet[𝓕 T] H := hG.inter hE
  let D : ℝ≥0 → Ω → ℝ := fun t ↦ H.indicator (A (min t T))
  have hD (t : ℝ≥0) : Measurable[𝓕 T] (D t) := ((hA (min t T)).mono (𝓕.mono (min_le_right _ _)) le_rfl).indicator hH
  have hDc (ω : Ω) : Continuous fun t ↦ D t ω := by
    by_cases hω : ω ∈ H
    · simp only [D, Set.indicator_of_mem hω]
      exact (hGc ω hω.1).comp_continuous (continuous_id.min continuous_const) fun t ↦ ⟨zero_le, min_le_right _ _⟩
    · simp only [D, Set.indicator_of_notMem hω]
      exact continuous_const
  have hDv (ω : Ω) : LocallyBoundedVariationOn (fun t ↦ D t ω) Set.univ := by
    by_cases hω : ω ∈ H
    · simp only [D, Set.indicator_of_mem hω]
      exact locallyBoundedVariationOn_min (x := fun t ↦ A t ω) ((hEv ω (hGc ω hω.1)).1 hω.2)
    · simp only [D, Set.indicator_of_notMem hω]
      exact locallyBoundedVariationOn_zero
  obtain ⟨hF, hJ⟩ := measurable_integrals_of_regular hD hDc hDv hV
  refine ⟨H, _, _, hH, hF, hJ, fun ω hω ↦ ⟨hω.1, (hEv ω (hGc ω hω.1)).1 hω.2⟩, fun ω c hω hAc hc hcv ↦ ?_⟩
  have hωH : ω ∈ H := by
    refine ⟨hω, (hEv ω (hGc ω hω)).2 ?_⟩
    rw [eVariationOn.congr fun t ht ↦ hAc t ht.2]
    exact eVariationOn_Icc_ne_top hcv _ _
  have hDω : (fun t ↦ D t ω) = fun t ↦ c (min t T) := by
    funext t
    simp only [D, Set.indicator_of_mem hωH]
    exact hAc _ (min_le_right _ _)
  refine ⟨hωH, ?_, ?_⟩
  · change ∫⁻ s in Set.Ioc 0 T, ‖V s ω‖ₑ ∂pathVariationMeasure (fun t ↦ D t ω) = _
    rw [hDω, pathVariationMeasure_stop hcv hc.isRightContinuous, Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Iic, min_self]
  · change pathIntegral (fun s ↦ V s ω) (fun t ↦ D t ω) T = _
    rw [hDω, pathIntegral_stop hcv hc.isRightContinuous, min_self]

end Regular

/-! ### Transfer to a measure equal on the σ-field at each time -/

section Transfer

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P Q : Measure Ω} {R : ℝ≥0 → Measure (NullMeasurableSpace Ω P)}

/-- An event of `𝓕 T` which is almost sure for `R T` is almost sure for `Q`, if the two are equal on
`𝓕 T`. -/
private lemma ae_of_ae_of_eq_on (hRQ : ∀ (T : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 T] A → R T A = Q A) {T : ℝ≥0} {E : Set Ω}
    (hE : MeasurableSet[𝓕 T] E) (h : ∀ᵐ ω ∂R T, ω ∈ E) : ∀ᵐ ω ∂Q, ω ∈ E := by
  have h1 : Q Eᶜ = 0 := (hRQ T _ hE.compl).symm.trans h
  exact h1

/-- The process `A` is a version of a path of locally finite variation up to the time `T`, almost
surely for `R`: the event `G` holds, and `A = c` on `[0, T]` with `c` continuous of locally finite
variation. -/
private def AgreesUpTo (R : Measure (NullMeasurableSpace Ω P)) (T : ℝ≥0) (G : Set Ω) (A c : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂R, ω ∈ G ∧ (∀ t ≤ T, A t ω = c t ω) ∧ (Continuous fun t ↦ c t ω) ∧ LocallyBoundedVariationOn (fun t ↦ c t ω) Set.univ

variable {A V : ℝ≥0 → Ω → ℝ} {G : ℝ≥0 → Set Ω}

private lemma ae_continuous_and_variation (hRQ : ∀ (T : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 T] A → R T A = Q A) (hA : Adapted 𝓕 A)
    (hG : ∀ T, MeasurableSet[𝓕 T] (G T)) (hGc : ∀ T, ∀ ω ∈ G T, ContinuousOn (fun t ↦ A t ω) (Set.Icc 0 T))
    (h : ∀ T, ∃ c, AgreesUpTo (R T) T (G T) A c) :
    ∀ᵐ ω ∂Q, (∀ n : ℕ, ω ∈ G n) ∧ (Continuous fun t ↦ A t ω) ∧ LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ := by
  have h0 : IsStronglyProgressive 𝓕 fun _ _ ↦ (0 : ℝ) := fun _ ↦ stronglyMeasurable_const
  have h1 (n : ℕ) : ∀ᵐ ω ∂Q, ω ∈ G n ∧ eVariationOn (fun t ↦ A t ω) (Set.Icc 0 (n : ℝ≥0)) ≠ ∞ := by
    obtain ⟨H, F, J, hH, -, -, hHG, hHc⟩ := exists_measurable_integrals hA h0 (hG n) (hGc n)
    obtain ⟨c, hc⟩ := h n
    refine (ae_of_ae_of_eq_on hRQ hH ?_).mono hHG
    filter_upwards [hc] with ω hω
    exact (hHc ω _ hω.1 hω.2.1 hω.2.2.1 hω.2.2.2).1
  filter_upwards [ae_all_iff.2 h1] with ω hω
  exact ⟨fun n ↦ (hω n).1, continuous_of_forall_nat_continuousOn fun n ↦ hGc _ ω (hω n).1,
    locallyBoundedVariationOn_of_forall_nat_ne_top fun n ↦ (hω n).2⟩

private lemma ae_forall_lintegral_lt_top (hRQ : ∀ (T : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 T] A → R T A = Q A) (hA : Adapted 𝓕 A)
    (hV : IsStronglyProgressive 𝓕 V)
    (hG : ∀ T, MeasurableSet[𝓕 T] (G T)) (hGc : ∀ T, ∀ ω ∈ G T, ContinuousOn (fun t ↦ A t ω) (Set.Icc 0 T))
    (h : ∀ T, ∃ c, AgreesUpTo (R T) T (G T) A c ∧
      ∀ᵐ ω ∂R T, ∫⁻ s in Set.Ioc 0 T, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ c s ω) < ∞) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω) < ∞ := by
  have hreg := ae_continuous_and_variation hRQ hA hG hGc fun T ↦ (h T).imp fun _ hc ↦ hc.1
  have h1 (n : ℕ) : ∀ᵐ ω ∂Q, ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω) < ∞ := by
    obtain ⟨H, F, J, -, hF, -, -, hHc⟩ := exists_measurable_integrals hA hV (hG n) (hGc n)
    obtain ⟨c, hc, hcV⟩ := h n
    have h2 : ∀ᵐ ω ∂Q, ω ∈ {ω | F ω < ∞} := by
      refine ae_of_ae_of_eq_on hRQ (hF measurableSet_Iio) ?_
      filter_upwards [hc, hcV] with ω hω hωV
      exact (hHc ω _ hω.1 hω.2.1 hω.2.2.1 hω.2.2.2).2.1.trans_lt hωV
    filter_upwards [h2, hreg] with ω hω hωr
    exact (hHc ω _ (hωr.1 n) (fun _ _ ↦ rfl) hωr.2.1 hωr.2.2).2.1.symm.trans_lt hω
  filter_upwards [ae_all_iff.2 h1] with ω hω t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (lintegral_mono_set (Set.Ioc_subset_Ioc_right hn)).trans_lt (hω n)

private lemma forall_ae_eq_finiteVariationIntegral (hRQ : ∀ (T : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 T] A → R T A = Q A) (hA : Adapted 𝓕 A)
    (hV : IsStronglyProgressive 𝓕 V)
    (hG : ∀ T, MeasurableSet[𝓕 T] (G T)) (hGc : ∀ T, ∀ ω ∈ G T, ContinuousOn (fun t ↦ A t ω) (Set.Icc 0 T)) {e : ℝ≥0 → Ω → ℝ}
    (he : Adapted 𝓕 e) (h : ∀ T, ∃ c, AgreesUpTo (R T) T (G T) A c ∧ ∀ᵐ ω ∂R T, e T ω = finiteVariationIntegral V c T ω) (T : ℝ≥0) :
    e T =ᵐ[Q] finiteVariationIntegral V A T := by
  have hreg := ae_continuous_and_variation hRQ hA hG hGc fun T ↦ (h T).imp fun _ hc ↦ hc.1
  obtain ⟨H, F, J, hH, -, hJ, hHG, hHc⟩ := exists_measurable_integrals hA hV (hG T) (hGc T)
  obtain ⟨c, hc, hcV⟩ := h T
  have h2 : ∀ᵐ ω ∂Q, ω ∈ H ∩ {ω | e T ω = J ω} := by
    refine ae_of_ae_of_eq_on hRQ (hH.inter (measurableSet_eq_fun (he T) hJ)) ?_
    filter_upwards [hc, hcV] with ω hω hωV
    obtain ⟨h3, -, h4⟩ := hHc ω _ hω.1 hω.2.1 hω.2.2.1 hω.2.2.2
    exact ⟨h3, hωV.trans h4.symm⟩
  filter_upwards [h2, hreg] with ω hω hωr
  exact hω.2.trans (hHc ω _ (hHG ω hω.1).1 (fun _ _ ↦ rfl) hωr.2.1 hωr.2.2).2.2

variable [𝓕.IsRightContinuous] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Let `R T` be equal to `Q` on `𝓕 T`, for every `T`. Let `N` be progressive for `𝓕`, continuous
almost surely for `Q`, and equal on `[0, T]`, almost surely for `R T`, to a local martingale for
`R T`, on the completed space. Then `N` is a local martingale for `𝓕` and `Q`. -/
private lemma isLocalMartingale_of_agrees (hRp : ∀ T, IsProbabilityMeasure (R T)) (hRP : ∀ T, R T ≪ P.completion)
    (hRQ : ∀ (T : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 T] A → R T A = Q A) {N : ℝ≥0 → Ω → ℝ} (hN : IsStronglyProgressive 𝓕 N)
    (hNc : ∀ᵐ ω ∂Q, Continuous fun t ↦ N t ω)
    (h : ∀ T, ∃ L : ℝ≥0 → Ω → ℝ, IsLocalMartingale ((𝓕.completed P).completed (R T)) (R T).completion L ∧
      ∀ᵐ ω ∂R T, ∀ t ≤ T, N t ω = L t ω) : IsLocalMartingale 𝓕 Q N := by
  have hrc : (𝓕.completed P).IsRightContinuous := (isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := 𝓕)).1
  refine Kallenberg.Internal.Semimartingales.isLocalMartingale_of_isLocalMartingale_stoppedProcess_nat hN.stronglyAdapted
    (hNc.mono fun ω h ↦ h.isRightContinuous) (fun τ hτ ↦ hN.stronglyAdapted_stoppedProcess hτ) fun n ↦ ?_
  obtain ⟨L, hL, hNL⟩ := h n
  have := hRp n
  have hRc : IsProbabilityMeasure (R n).completion := isProbabilityMeasure_completion _
  have h1 : IsLocalMartingale (𝓕.completed P) (R n) (stoppedProcess N fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) :=
    isLocalMartingale_stoppedProcess_const_of_completed (P := R n) (Q := R n) (R := (R n).completion) (Measure.AbsolutelyContinuous.refl _)
      (fun B _ ↦ Measure.completion_apply (R n) B) (isStronglyProgressive_completed hN) hL hNL
  have h2 := isLocalMartingale_stoppedProcess_const_of_completed (hRP n) (hRQ n) hN h1 (.of_forall fun ω t ht ↦ by
    simp only [stoppedProcess, untopA_min_coe, min_eq_left ht])
  exact h2

/-- Transfer of a covariation from the measures `R T` to `Q`. -/
private lemma isCovariation_of_agrees (hRp : ∀ T, IsProbabilityMeasure (R T)) (hRP : ∀ T, R T ≪ P.completion)
    (hRQ : ∀ (T : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 T] A → R T A = Q A) {N N' b C : ℝ≥0 → Ω → ℝ} (hN : IsStronglyProgressive 𝓕 N)
    (hNc : ∀ᵐ ω ∂Q, Continuous fun t ↦ N t ω) (hN' : IsStronglyProgressive 𝓕 N') (hN'c : ∀ᵐ ω ∂Q, Continuous fun t ↦ N' t ω)
    (hb : IsStronglyProgressive 𝓕 b) (hG : ∀ T, MeasurableSet[𝓕 T] (G T))
    (hGc : ∀ T, ∀ ω ∈ G T, ContinuousOn (fun t ↦ b t ω) (Set.Icc 0 T)) (hbC : ∀ T, AgreesUpTo (R T) T (G T) b C)
    (h : ∀ T, ∃ L L' : ℝ≥0 → Ω → ℝ, IsCovariation ((𝓕.completed P).completed (R T)) (R T).completion L L' C ∧
      (∀ᵐ ω ∂R T, ∀ t ≤ T, N t ω = L t ω) ∧ ∀ᵐ ω ∂R T, ∀ t ≤ T, N' t ω = L' t ω) : IsCovariation 𝓕 Q N N' b := by
  have hreg := ae_continuous_and_variation hRQ hb.stronglyAdapted.adapted hG hGc fun T ↦ ⟨C, hbC T⟩
  refine ⟨hreg.mono fun ω h ↦ h.2.1, ?_, hreg.mono fun ω h ↦ h.2.2, ?_⟩
  · obtain ⟨L, L', hL, -⟩ := h 0
    refine ae_of_ae_of_eq_on hRQ (E := {ω | b 0 ω = 0}) ((hb.stronglyAdapted 0).measurable (measurableSet_singleton 0)) ?_
    have h0 : ∀ᵐ ω ∂R 0, C 0 ω = 0 := hL.zero
    filter_upwards [hbC 0, h0] with ω h1 h2
    exact (h1.2.1 0 le_rfl).trans h2
  · refine isLocalMartingale_of_agrees hRp hRP hRQ (fun t ↦ ((hN t).mul (hN' t)).sub (hb t)) ?_ fun T ↦ ?_
    · filter_upwards [hNc, hN'c, hreg] with ω h1 h2 h3 using (h1.mul h2).sub h3.2.1
    · obtain ⟨L, L', hL, h1, h2⟩ := h T
      refine ⟨_, hL.isLocalMartingale, ?_⟩
      filter_upwards [h1, h2, hbC T] with ω h3 h4 h5 t ht
      rw [h3 t ht, h4 t ht, h5.2.1 t ht]

omit [𝓕.IsRightContinuous] [IsProbabilityMeasure P] in
/-- A progressive version for `𝓕` of a process of locally finite variation. -/
private lemma exists_version_agrees (hRP : ∀ T, R T ≪ P.completion) {C : ℝ≥0 → Ω → ℝ} (hC : Adapted (𝓕.completed P) C)
    (hCc : ∀ᵐ ω ∂P.completion, Continuous fun t ↦ C t ω) (hCv : HasLocallyFiniteVariation P.completion C) :
    ∃ (b : ℝ≥0 → Ω → ℝ) (G : ℝ≥0 → Set Ω), IsStronglyProgressive 𝓕 b ∧ (∀ T, MeasurableSet[𝓕 T] (G T)) ∧
      (∀ T, ∀ ω ∈ G T, ContinuousOn (fun t ↦ b t ω) (Set.Icc 0 T)) ∧ ∀ T, AgreesUpTo (R T) T (G T) b C := by
  obtain ⟨b, G, hb, hG, hGc, h⟩ := exists_progressive_version_of_adapted_completed hC
  refine ⟨b, G, hb, hG, hGc, fun T ↦ ?_⟩
  filter_upwards [(hRP T).ae_le h, (hRP T).ae_le hCc, (hRP T).ae_le hCv] with ω h1 h2 h3
  obtain ⟨h4, h5⟩ := h1 T h2.continuousOn
  exact ⟨h4, h5, h2, h3⟩

end Transfer

/-! ### The transformed processes for the measures `Z_T · P` -/

section Girsanov

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-- For a continuous local martingale `M` for `P`, there is a process `N`, progressive for `𝓕`,
which is a version up to the time `T` of the transformed process `M - Z⁻¹ · [M, Z]`, computed with
`Z` stopped at `T`, almost surely for `Z_T · P`, for every `T`. -/
private lemma exists_version_girsanovTransform (hZ : StronglyAdapted 𝓕 Z) (hZm : IsContinuousLocalMartingale (𝓕.completed P) P.completion Z)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) {R : ℝ≥0 → Measure (NullMeasurableSpace Ω P)} (hRp : ∀ T, IsProbabilityMeasure (R T))
    (hRP : ∀ T, R T ≪ P.completion)
    (hRZ : ∀ T : ℝ≥0, IsLocalDensity (𝓕.completed P) P.completion (R T) (stoppedProcess Z fun _ ↦ (T : WithTop ℝ≥0)))
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale (𝓕.completed P) P.completion M) :
    ∃ (N : ℝ≥0 → Ω → ℝ) (G : ℝ≥0 → Set Ω), IsStronglyProgressive 𝓕 N ∧ (∀ T, MeasurableSet[𝓕 T] (G T)) ∧
      (∀ T, ∀ ω ∈ G T, ContinuousOn (fun t ↦ N t ω) (Set.Icc 0 T)) ∧
      ∀ T : ℝ≥0, ∃ C, IsCovariation (𝓕.completed P) P.completion M (stoppedProcess Z fun _ ↦ (T : WithTop ℝ≥0)) C ∧
        ∀ᵐ ω ∂R T, ω ∈ G T ∧ ∀ t ≤ T, N t ω = girsanovTransform M (stoppedProcess Z fun _ ↦ (T : WithTop ℝ≥0)) C t ω := by
  obtain ⟨hrc, hcomp⟩ := isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := 𝓕)
  have hPc : IsProbabilityMeasure P.completion := isProbabilityMeasure_completion _
  obtain ⟨C, hC, hCr⟩ := exists_isCovariation hcomp hZm hM
  have hCad : StronglyAdapted (𝓕.completed P) C := stronglyAdapted_of_isCovariation hZm.stronglyAdapted hM.stronglyAdapted hC
  let Y : ℝ≥0 → Ω → ℝ := girsanovTransform M Z C
  have hYad : StronglyAdapted (𝓕.completed P) Y := stronglyAdapted_girsanovTransform hM.stronglyAdapted (stronglyAdapted_completed hZ) hZc hCad
    (fun ω ↦ (hCr ω).1) fun ω ↦ (hCr ω).2.2
  have hCT (T : ℝ≥0) : IsCovariation (𝓕.completed P) P.completion M (stoppedProcess Z fun _ ↦ (T : WithTop ℝ≥0))
      (stoppedProcess C fun _ ↦ (T : WithTop ℝ≥0)) :=
    isCovariation_comm.1 (isCovariation_stoppedProcess hcomp hZm hM hC (isStoppingTime_const (𝓕.completed P) T)).1
  have hYeq (T : ℝ≥0) (ω : Ω) (t : ℝ≥0) (ht : t ≤ T) :
      girsanovTransform M (stoppedProcess Z fun _ ↦ (T : WithTop ℝ≥0)) (stoppedProcess C fun _ ↦ (T : WithTop ℝ≥0)) t ω = Y t ω := by
    change M t ω - _ = M t ω - _
    rw [finiteVariationIntegral_stoppedProcess_eq _ _ (hCr ω).2.2 (hCr ω).1.isRightContinuous]
    simp only [stoppedProcess, untopA_min_coe, min_eq_left ht, finiteVariationIntegral]
    congr 1
    exact pathIntegral_congr _ fun s _ hs ↦ by rw [min_eq_left (hs.trans ht)]
  obtain ⟨N, G, hN, hG, hGc, hNY⟩ := exists_progressive_version_of_adapted_completed hYad.adapted
  refine ⟨N, G, hN, hG, hGc, fun T ↦ ⟨_, hCT T, ?_⟩⟩
  have hcont := (isContinuousLocalMartingale_girsanovTransform hcomp (hRZ T) (.of_forall fun ω ↦ continuous_stoppedProcess (hZc ω) _) hM
    (hCT T)).continuous
  filter_upwards [(hRP T).ae_le hNY, hcont] with ω h1 h2
  obtain ⟨h3, h4⟩ := h1 T (h2.continuousOn.congr fun t ht ↦ (hYeq T ω t ht.2).symm)
  exact ⟨h3, fun t ht ↦ (h4 t ht).trans (hYeq T ω t ht).symm⟩

/-- For a complete filtration: the decomposition of `X` for `Q`, the covariations of the transforms
of `M` and `I = V · M`, and the integral of `V` for `X`. -/
private lemma exists_drift_and_isCovariation_girsanovTransform (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {X M A V I B C D : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hAV : IsVariationIntegrand 𝓕 P A V) (hI : IsStochasticIntegral 𝓕 P M V I) (hB : IsCovariation 𝓕 P M M B)
    (hC : IsCovariation 𝓕 P M Z C) (hD : IsCovariation 𝓕 P I Z D) :
    ∃ A' : ℝ≥0 → Ω → ℝ,
      IsContinuousSemimartingaleDecomposition (𝓕.completed Q) Q.completion X (girsanovTransform M Z C) A' ∧
      IsVariationIntegrand (𝓕.completed Q) Q.completion A' V ∧
      IsContinuousLocalMartingale (𝓕.completed Q) Q.completion (girsanovTransform I Z D) ∧
      IsCovariation (𝓕.completed Q) Q.completion (girsanovTransform M Z C) (girsanovTransform M Z C) B ∧
      IsCovariation (𝓕.completed Q) Q.completion (girsanovTransform I Z D) (girsanovTransform M Z C) (finiteVariationIntegral V B) ∧
      IsCovariation (𝓕.completed Q) Q.completion (girsanovTransform I Z D) (girsanovTransform I Z D)
        (finiteVariationIntegral V (finiteVariationIntegral V B)) ∧
      ∀ Y : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X V Y →
        Indistinguishable Q Y fun t ω ↦ girsanovTransform I Z D t ω + finiteVariationIntegral V A' t ω := by
  have hcomp := isRightContinuous_completed_and_isContinuousLocalMartingale_completed (Q := Q) (𝓕 := 𝓕)
  have nodeRightContinuous : (𝓕.completed Q).IsRightContinuous := hcomp.1
  have nodeProbability : IsProbabilityMeasure Q.completion := isProbabilityMeasure_completion _
  have hM := hI.integrator
  have hIm := hI.isContinuousLocalMartingale
  have hIM := hI.isCovariation M B hM hB
  have hII := hI.isCovariation I _ hIm (isCovariation_comm.1 hIM)
  have hXt := isContinuousSemimartingaleDecomposition_completed (isContinuousSemimartingaleDecomposition_of_isLocalDensity h𝓕 hZ hZc hX hC)
  have hIt := isStochasticIntegral_completed_girsanovTransform h𝓕 hZ hZc hI hC hD
  have hAt : IsVariationIntegrand (𝓕.completed Q) Q.completion
      (fun t ω ↦ A t ω + finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C t ω) V := by
    refine ⟨isStronglyProgressive_completed hAV.isStronglyProgressive, ae_completion_iff.2 ?_⟩
    filter_upwards [ae_forall_integrableOn_and_finiteVariationIntegral_drift h𝓕 hZ hZc hM hI.integrand hX.continuous_variation
      hX.hasLocallyFiniteVariation hAV hC] with ω h t
    exact (h t).1.2
  refine ⟨_, hXt, hAt, hIt.isContinuousLocalMartingale, isCovariation_completed_girsanovTransform h𝓕 hZ hZc hM hM hC hC hB,
    isCovariation_completed_girsanovTransform h𝓕 hZ hZc hIm hM hD hC hIM,
    isCovariation_completed_girsanovTransform h𝓕 hZ hZc hIm hIm hD hD hII, fun Y hY ↦ ?_⟩
  have h1 := ((isSemimartingaleIntegrand_and_isSemimartingaleIntegral_completed h𝓕 hZ hZc ⟨M, A, hX, hI.integrand, hAV⟩).2 Y hY Y).2
    (Indistinguishable.refl Q Y)
  exact indistinguishable_completion_iff.1 ((isSemimartingaleIntegral_iff_of_decomposition hcomp.2.1 hXt hIt hAt
    (.of_forall fun _ ↦ .of_forall fun _ ↦ rfl)).1 h1)

end Girsanov

/-! ### The integral of a semi-martingale -/

section Main

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-- For a nondecreasing continuous path, `∫ V² db` is the integral of `|V²|` for the measure of the
variation of `b`. -/
private lemma lintegral_sq_eq_increasingIntegral {V b : ℝ≥0 → Ω → ℝ} {ω : Ω} (hb : Monotone fun t ↦ b t ω) (hbc : Continuous fun t ↦ b t ω)
    (t : ℝ≥0) : ∫⁻ s in Set.Ioc 0 t, ‖V s ω ^ 2‖ₑ ∂pathVariationMeasure (fun s ↦ b s ω) =
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) b t ω := by
  rw [((pathIntegral_spec (locallyBoundedVariationOn_of_monotone hb) hbc.isRightContinuous).2.2.2 hb).1]
  simp only [increasingIntegral, enorm_pow]

/-- [kallenberg2021], Proposition 19.21 (ii), with no completeness: let `Z` and the semi-martingale
`X` be continuous for every `ω`, and `V` progressive for `𝓕`. If `V` is in `L_P(X)`, it is in
`L_Q(X)`. If a version `Y` of the integral for `P` is adapted to `𝓕` and continuous for every `ω`,
then it is a version of the integral for `Q`. -/
theorem isSemimartingaleIntegrand_and_isSemimartingaleIntegral_completed_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ ω, Continuous fun t ↦ Z t ω) {X V : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) (hVp : IsStronglyProgressive 𝓕 V)
    (hV : IsSemimartingaleIntegrand (𝓕.completed P) P.completion X V) :
    IsSemimartingaleIntegrand (𝓕.completed Q) Q.completion X V ∧ ∀ Y : ℝ≥0 → Ω → ℝ, Adapted 𝓕 Y → (∀ ω, Continuous fun t ↦ Y t ω) →
      IsSemimartingaleIntegral (𝓕.completed P) P.completion X V Y →
        ∀ Y' : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral (𝓕.completed Q) Q.completion X V Y' ↔ Indistinguishable Q Y' Y := by
  obtain ⟨hrcP, hcompP⟩ := isRightContinuous_and_isCompleteFor_completed (Q := P) (𝓕 := 𝓕)
  obtain ⟨hrcQ, hcompQ⟩ := isRightContinuous_and_isCompleteFor_completed (Q := Q) (𝓕 := 𝓕)
  have hPc : IsProbabilityMeasure P.completion := isProbabilityMeasure_completion _
  have hQc : IsProbabilityMeasure Q.completion := isProbabilityMeasure_completion _
  have hXad : Adapted 𝓕 X := by
    obtain ⟨_, _, h⟩ := hX
    exact h.adapted
  have hZm : IsContinuousLocalMartingale (𝓕.completed P) P.completion Z := isContinuousLocalMartingale_completed
    ⟨isLocalMartingale_of_martingale (martingale_of_isLocalDensity hZ), .of_forall hZc⟩
  -- the processes for `P`
  obtain ⟨M, A, hdec, hMV, hAV⟩ := hV
  have hM := hdec.isContinuousLocalMartingale
  obtain ⟨I, hI, -⟩ := exists_isStochasticIntegral hcompP hM hMV
  have hIm := hI.isContinuousLocalMartingale
  obtain ⟨B, hB, -⟩ := exists_isCovariation hcompP hM hM
  have hU := hI.isCovariation M B hM hB
  have hW := hI.isCovariation I _ hIm (isCovariation_comm.1 hU)
  have hBV : ∀ᵐ ω ∂P.completion, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖V s ω ^ 2‖ₑ ∂pathVariationMeasure (fun s ↦ B s ω) < ∞ := by
    filter_upwards [(((isMartingaleIntegrand_iff_and_stepProcess hcompP hM hB).1 V).1 hMV).2, hB.continuous,
      (isCovariation_self_monotone hcompP hM).1 B hB] with ω h1 h2 h3 t
    exact (lintegral_sq_eq_increasingIntegral (Ω := Ω) (V := V) h3 h2 t).trans_lt (h1 t)
  -- the measures `Z_T · P`, and versions progressive for `𝓕`
  choose R hRp hRP hRQ hRZ using exists_isLocalDensity_completed_stoppedProcess hZ
  obtain ⟨N, G, hN, hG, hGc, hNT⟩ := exists_version_girsanovTransform hZ.stronglyAdapted hZm hZc hRp hRP hRZ hM
  obtain ⟨J, K, hJ, hK, hKc, hJT⟩ := exists_version_girsanovTransform hZ.stronglyAdapted hZm hZc hRp hRP hRZ hIm
  obtain ⟨b, Gb, hb, hGb, hGbc, hbB⟩ := exists_version_agrees hRP
    (stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hB).adapted hB.continuous hB.hasLocallyFiniteVariation
  obtain ⟨u, Gu, hu, hGu, hGuc, huU⟩ := exists_version_agrees hRP
    (stronglyAdapted_of_isCovariation hIm.stronglyAdapted hM.stronglyAdapted hU).adapted hU.continuous hU.hasLocallyFiniteVariation
  obtain ⟨w, Gw, hw, hGw, hGwc, hwW⟩ := exists_version_agrees hRP
    (stronglyAdapted_of_isCovariation hIm.stronglyAdapted hIm.stronglyAdapted hW).adapted hW.continuous hW.hasLocallyFiniteVariation
  choose C hC hNC using hNT
  choose C' hC' hJC using hJT
  have hZTc (T : ℝ≥0) : ∀ᵐ ω ∂P.completion, Continuous fun t ↦ stoppedProcess Z (fun _ ↦ (T : WithTop ℝ≥0)) t ω :=
    .of_forall fun ω ↦ continuous_stoppedProcess (hZc ω) _
  choose A' hdec' hAV' hIm' hcMM hcIM hcII hYint using fun T ↦ exists_drift_and_isCovariation_girsanovTransform hcompP (hRZ T) (hZTc T)
    hdec hAV hI hB (hC T) (hC' T)
  have hNag (T : ℝ≥0) : ∀ᵐ ω ∂R T, ∀ t ≤ T, N t ω = girsanovTransform M (stoppedProcess Z fun _ ↦ (T : WithTop ℝ≥0)) (C T) t ω :=
    (hNC T).mono fun ω h ↦ h.2
  have hJag (T : ℝ≥0) : ∀ᵐ ω ∂R T, ∀ t ≤ T, J t ω = girsanovTransform I (stoppedProcess Z fun _ ↦ (T : WithTop ℝ≥0)) (C' T) t ω :=
    (hJC T).mono fun ω h ↦ h.2
  -- the local martingales for `Q`
  have hNc : ∀ᵐ ω ∂Q, Continuous fun t ↦ N t ω := by
    filter_upwards [ae_all_iff.2 fun n : ℕ ↦ ae_of_ae_of_eq_on hRQ (hG n) ((hNC n).mono fun ω h ↦ h.1)] with ω hω
    exact continuous_of_forall_nat_continuousOn fun n ↦ hGc _ ω (hω n)
  have hJc : ∀ᵐ ω ∂Q, Continuous fun t ↦ J t ω := by
    filter_upwards [ae_all_iff.2 fun n : ℕ ↦ ae_of_ae_of_eq_on hRQ (hK n) ((hJC n).mono fun ω h ↦ h.1)] with ω hω
    exact continuous_of_forall_nat_continuousOn fun n ↦ hKc _ ω (hω n)
  have hNl : IsContinuousLocalMartingale 𝓕 Q N := ⟨isLocalMartingale_of_agrees hRp hRP hRQ hN hNc fun T ↦
    ⟨_, (hdec' T).isContinuousLocalMartingale.toIsLocalMartingale, hNag T⟩, hNc⟩
  have hJl : IsContinuousLocalMartingale 𝓕 Q J := ⟨isLocalMartingale_of_agrees hRp hRP hRQ hJ hJc fun T ↦
    ⟨_, (hIm' T).toIsLocalMartingale, hJag T⟩, hJc⟩
  have hbQ := isCovariation_completed (isCovariation_of_agrees hRp hRP hRQ hN hNc hN hNc hb hGb hGbc hbB fun T ↦
    ⟨_, _, hcMM T, hNag T, hNag T⟩)
  have huQ := isCovariation_completed (isCovariation_of_agrees hRp hRP hRQ hJ hJc hN hNc hu hGu hGuc huU fun T ↦
    ⟨_, _, hcIM T, hJag T, hNag T⟩)
  have hwQ := isCovariation_completed (isCovariation_of_agrees hRp hRP hRQ hJ hJc hJ hJc hw hGw hGwc hwW fun T ↦
    ⟨_, _, hcII T, hJag T, hJag T⟩)
  have hNl' := isContinuousLocalMartingale_completed hNl
  have hJl' := isContinuousLocalMartingale_completed hJl
  -- the drift for `Q`
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω - N t ω
  have hDad : Adapted 𝓕 D := fun t ↦ (hXad t).sub (hN.stronglyAdapted t).measurable
  have hDc (T : ℝ≥0) (ω : Ω) (hω : ω ∈ G T) : ContinuousOn (fun t ↦ D t ω) (Set.Icc 0 T) := (hXc ω).continuousOn.sub (hGc T ω hω)
  have hDA (T : ℝ≥0) : AgreesUpTo (R T) T (G T) D (A' T) := by
    have h1 : ∀ᵐ ω ∂R T, Continuous fun t ↦ A' T t ω := (hdec' T).continuous_variation
    have h2 : ∀ᵐ ω ∂R T, LocallyBoundedVariationOn (fun t ↦ A' T t ω) Set.univ := (hdec' T).hasLocallyFiniteVariation
    have h3 : ∀ᵐ ω ∂R T, ∀ t, X t ω = girsanovTransform M (stoppedProcess Z fun _ ↦ (T : WithTop ℝ≥0)) (C T) t ω + A' T t ω :=
      (hdec' T).indistinguishable
    filter_upwards [hNC T, h1, h2, h3] with ω h4 h5 h6 h7
    refine ⟨h4.1, fun t ht ↦ ?_, h5, h6⟩
    exact (congrArg₂ (· - ·) (h7 t) (h4.2 t ht)).trans (add_sub_cancel_left _ _)
  have hDr := ae_continuous_and_variation hRQ hDad hG hDc fun T ↦ ⟨_, hDA T⟩
  have hD0 : ∀ᵐ ω ∂Q, D 0 ω = 0 := by
    refine ae_of_ae_of_eq_on hRQ (E := {ω | D 0 ω = 0}) (hDad 0 (measurableSet_singleton 0)) ?_
    have h1 : ∀ᵐ ω ∂R 0, A' 0 0 ω = 0 := (hdec' 0).zero_variation
    filter_upwards [hDA 0, h1] with ω h2 h3
    exact (h2.2.1 0 le_rfl).trans h3
  have hXQ : IsContinuousSemimartingaleDecomposition (𝓕.completed Q) Q.completion X N D :=
    isContinuousSemimartingaleDecomposition_completed ⟨hXad, hNl, hDad, hDr.mono fun ω h ↦ h.2.1, hD0, hDr.mono fun ω h ↦ h.2.2,
      .of_forall fun ω t ↦ (add_sub_cancel (N t ω) (X t ω)).symm⟩
  -- the integrands for `Q`
  have hVp' : IsStronglyProgressive (𝓕.completed Q) V := isStronglyProgressive_completed hVp
  have hDV : IsVariationIntegrand (𝓕.completed Q) Q.completion D V := by
    refine ⟨hVp', ae_completion_iff.2 (ae_forall_lintegral_lt_top hRQ hDad hVp hG hDc fun T ↦ ⟨_, hDA T, ?_⟩)⟩
    have h1 : ∀ᵐ ω ∂R T, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A' T s ω) < ∞ := (hAV' T).lt_top
    exact h1.mono fun ω h ↦ h T
  have hNV : IsMartingaleIntegrand (𝓕.completed Q) Q.completion N V := by
    refine ((isMartingaleIntegrand_iff_and_stepProcess hcompQ hNl' hbQ).1 V).2 ⟨hVp', ?_⟩
    have h1 := ae_forall_lintegral_lt_top hRQ hb.stronglyAdapted.adapted (V := fun s ω ↦ V s ω ^ 2) (fun t ↦ (hVp t).pow 2) hGb hGbc
      fun T ↦ ⟨B, hbB T, Eventually.mono ((hRP T).ae_le hBV) fun ω h ↦ h T⟩
    filter_upwards [ae_completion_iff.2 h1, hbQ.continuous, (isCovariation_self_monotone hcompQ hNl').1 b hbQ] with ω h2 h3 h4 t
    exact (lintegral_sq_eq_increasingIntegral (Ω := Ω) (V := V) h4 h3 t).symm.trans_lt (h2 t)
  -- the covariations of `J` for `Q` are Stieltjes integrals
  have hbV := isVariationIntegrand_covariation hcompQ hNl' hNl' hNV hbQ
  have huV := isVariationIntegrand_covariation hcompQ hNl' hJl' hNV (isCovariation_comm.1 huQ)
  have hub : Indistinguishable Q.completion u (finiteVariationIntegral V b) := by
    have h1 := finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation hcompQ
      (adapted_completed hb.stronglyAdapted.adapted) hbQ.continuous hbQ.hasLocallyFiniteVariation hbV
    exact indistinguishable_completion_iff.2 (indistinguishable_of_forall_ae_eq (ae_completion_iff.1 huQ.continuous)
      (ae_completion_iff.1 h1.2.1) (forall_ae_eq_finiteVariationIntegral hRQ hb.stronglyAdapted.adapted hVp hGb hGbc
        hu.stronglyAdapted.adapted fun T ↦ ⟨B, hbB T, (huU T).mono fun ω h ↦ h.2.1 T le_rfl⟩))
  have hwu : Indistinguishable Q.completion w (finiteVariationIntegral V u) := by
    have h1 := finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation hcompQ
      (adapted_completed hu.stronglyAdapted.adapted) huQ.continuous huQ.hasLocallyFiniteVariation huV
    exact indistinguishable_completion_iff.2 (indistinguishable_of_forall_ae_eq (ae_completion_iff.1 hwQ.continuous)
      (ae_completion_iff.1 h1.2.1) (forall_ae_eq_finiteVariationIntegral hRQ hu.stronglyAdapted.adapted hVp hGu hGuc
        hw.stronglyAdapted.adapted fun T ↦ ⟨_, huU T, (hwW T).mono fun ω h ↦ h.2.1 T le_rfl⟩))
  have hwb : Indistinguishable Q.completion w (finiteVariationIntegral V (finiteVariationIntegral V b)) :=
    hwu.trans (finiteVariationIntegral_congr_of_indistinguishable hub)
  -- the integral for `Q`
  have hJ0 : ∀ᵐ ω ∂Q, J 0 ω = 0 := by
    refine ae_of_ae_of_eq_on hRQ (E := {ω | J 0 ω = 0}) ((hJ.stronglyAdapted 0).measurable (measurableSet_singleton 0)) ?_
    filter_upwards [hJag 0, (hRP 0).ae_le hI.zero] with ω h1 h2
    exact (h1 0 le_rfl).trans ((congrArg₂ (· - ·) h2 (pathIntegral_zero_time _ _)).trans (sub_zero 0))
  have hJint : IsStochasticIntegral (𝓕.completed Q) Q.completion N V J := isStochasticIntegral_of_isCovariation hcompQ hNl' hNV hJl'
    (ae_completion_iff.2 hJ0) hbQ
    (IsCovariation.congr hcompQ huQ (Indistinguishable.refl _ _) (Indistinguishable.refl _ _) hub)
    (IsCovariation.congr hcompQ hwQ (Indistinguishable.refl _ _) (Indistinguishable.refl _ _) hwb)
  refine ⟨⟨N, D, hXQ, hNV, hDV⟩, fun Y hYad hYc hY Y' ↦ ?_⟩
  -- `Y` is a version of the integral for `Q`
  have hYT (T : ℝ≥0) : (fun ω ↦ Y T ω - J T ω) =ᵐ[Q] finiteVariationIntegral V D T := by
    refine forall_ae_eq_finiteVariationIntegral hRQ hDad hVp hG hDc (e := fun t ω ↦ Y t ω - J t ω)
      (fun t ↦ (hYad t).sub (hJ.stronglyAdapted t).measurable) (fun T ↦ ⟨_, hDA T, ?_⟩) T
    filter_upwards [hYint T Y hY, hJag T] with ω h1 h2
    exact (congrArg₂ (· - ·) (h1 T) (h2 T le_rfl)).trans (add_sub_cancel_left _ _)
  have hDVc := (finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation hcompQ
    (adapted_completed hDad) hXQ.continuous_variation hXQ.hasLocallyFiniteVariation hDV).2.1
  have hYQ : Indistinguishable Q Y fun t ω ↦ J t ω + finiteVariationIntegral V D t ω := by
    refine indistinguishable_of_forall_ae_eq (.of_forall hYc) ?_ fun T ↦ ?_
    · filter_upwards [hJc, ae_completion_iff.1 hDVc] with ω h1 h2 using h1.add h2
    · filter_upwards [hYT T] with ω h
      rw [← h, add_sub_cancel]
  have hiff := isSemimartingaleIntegral_iff_of_decomposition (Y := Y') hcompQ hXQ hJint hDV (.of_forall fun _ ↦ .of_forall fun _ ↦ rfl)
  exact ⟨fun h ↦ (indistinguishable_completion_iff.1 (hiff.1 h)).trans hYQ.symm,
    fun h ↦ hiff.2 (indistinguishable_completion_iff.2 (h.trans hYQ))⟩

end Main

end Kallenberg.Internal.BrownianCalculus
