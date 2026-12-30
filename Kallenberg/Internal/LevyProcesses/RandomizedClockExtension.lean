/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.RandomizedPoissonClock
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Mathlib.Probability.Independence.InfinitePi
public import Kallenberg.Internal.LevyProcesses.SigmaFields
public import Kallenberg.Internal.Compensator.Doleans

/-! # The randomized clock on an extension of the probability space

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.RandomTimeChange`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.LevyProcesses

/-! ### Passing to the completed product space -/

/-- A measure-preserving map is measure preserving onto the completed space. -/
private theorem measurePreserving_completion_nullMeasurable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν) :
    MeasurePreserving (α := NullMeasurableSpace α μ) f μ.completion ν := by
  have h1 : Measurable (α := NullMeasurableSpace α μ) f := fun A hA ↦ (hf.measurable hA).nullMeasurableSet
  refine ⟨h1, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply h1 hA]
  exact hf.measure_preimage hA.nullMeasurableSet

/-- Independence for a measure and for its completion are the same. -/
private theorem indep_completion_nullMeasurable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : MeasurableSpace α} (h : Indep A B μ) :
    Indep A B μ.completion :=
  (Indep_iff _ _ _).2 fun a b ha hb ↦ (Indep_iff _ _ _).1 h a b ha hb

/-! ### The augmented pull-back filtration -/

section PullbackAugmentation

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The product probability with a sequence of uniform variables on `[0, 1]`. -/
private noncomputable def productMeasure (P : Measure Ω) :
    Measure (Ω × (ℕ → unitInterval)) :=
  P.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))

/-- The pull-back of a filtration by the projection of the product with a sequence of uniforms. -/
private noncomputable def productFiltration (𝓕 : Filtration ℝ≥0 m) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × (ℕ → unitInterval))) :=
  𝓕.comap (Prod.fst : Ω × (ℕ → unitInterval) → Ω) measurable_fst

/-- The usual augmentation of the pull-back filtration on the completed product space. -/
private noncomputable def productAugmentation (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace
      (NullMeasurableSpace (Ω × (ℕ → unitInterval)) (productMeasure P))) :=
  (productFiltration 𝓕).augmentation (productMeasure P)

/-- The product probability is a probability measure. -/
private lemma isProbabilityMeasure_productMeasure :
    IsProbabilityMeasure (productMeasure P) :=
  inferInstanceAs (IsProbabilityMeasure (P.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))))

/-- The completion of the product probability is a probability measure. -/
private lemma isProbabilityMeasure_productMeasure_completion :
    IsProbabilityMeasure (productMeasure P).completion :=
  ⟨by
    change (productMeasure P) Set.univ = 1
    exact (isProbabilityMeasure_productMeasure (P := P)).measure_univ⟩

/-- The projection from the completed product space to the original space. -/
private def productProjection (P : Measure Ω) :
    NullMeasurableSpace (Ω × (ℕ → unitInterval)) (productMeasure P) → Ω :=
  fun ω ↦ Prod.fst ω

omit [𝓕.IsRightContinuous] in
/-- The pull-back of an event of `𝓕 t` by the projection is an event of the augmented filtration. -/
private lemma measurableSet_augmentation_comap {t : ℝ≥0} {G : Set Ω} (hG : MeasurableSet[𝓕 t] G) :
    MeasurableSet[(productAugmentation P 𝓕) t]
      (productProjection P ⁻¹' G) := by
  have hmem : MeasurableSet[(productFiltration 𝓕) t]
      (Prod.fst ⁻¹' G : Set (Ω × (ℕ → unitInterval))) :=
    ⟨G, hG, rfl⟩
  exact ((@Kallenberg.augmentation_isLeast (Ω × (ℕ → unitInterval))
    (inferInstance : MeasurableSpace (Ω × (ℕ → unitInterval))) (productFiltration 𝓕) (productMeasure P)
    (isProbabilityMeasure_productMeasure)).1.2.2 t _ hmem)

omit [𝓕.IsRightContinuous] in
/-- The projection is measurable from every augmented time to the corresponding time of `𝓕`. -/
private lemma measurable_augmentation_projection {t : ℝ≥0} :
    Measurable[(productAugmentation P 𝓕) t, 𝓕 t] (productProjection P) :=
  fun _ hG ↦ measurableSet_augmentation_comap hG

omit [𝓕.IsRightContinuous] in
/-- The augmentation of the pull-back filtration is right-continuous and complete for the completed
measure. -/
private lemma augmentation_rightContinuous_and_complete :
    (productAugmentation P 𝓕).IsRightContinuous ∧
      (productAugmentation P 𝓕).IsCompleteFor (productMeasure P).completion := by
  obtain ⟨⟨hrc, hcomp, -⟩, -⟩ := @Kallenberg.augmentation_isLeast (Ω × (ℕ → unitInterval))
    (inferInstance : MeasurableSpace (Ω × (ℕ → unitInterval))) (productFiltration 𝓕)
    (productMeasure P) (isProbabilityMeasure_productMeasure)
  exact ⟨hrc, hcomp⟩

/-- An event of the augmented filtration is almost surely equal to the pull-back of an event of the
original filtration. -/
private lemma exists_augmentation_eq_comap {t : ℝ≥0}
    {A : Set (NullMeasurableSpace (Ω × (ℕ → unitInterval)) (productMeasure P))}
    (hA : MeasurableSet[(productAugmentation P 𝓕) t] A) :
    ∃ G : Set Ω, MeasurableSet[𝓕 t] G ∧
      A =ᵐ[(productMeasure P).completion] (productProjection P ⁻¹' G) := by
  have haug := (@Kallenberg.augmentation_eq (Ω × (ℕ → unitInterval))
    (inferInstance : MeasurableSpace (Ω × (ℕ → unitInterval))) (productFiltration 𝓕) (productMeasure P)
    (isProbabilityMeasure_productMeasure) t).1 A
  obtain ⟨B, hB, hAB⟩ := haug.mp hA
  have h𝓗rc : (productFiltration 𝓕).IsRightContinuous :=
    Kallenberg.Internal.BrownianCalculus.isRightContinuous_comap (Ω' := Ω × (ℕ → unitInterval))
      (m' := inferInstance) (𝓕 := 𝓕) (π := Prod.fst) measurable_fst Prod.fst_surjective
  have hRt : (productFiltration 𝓕) t = ⨅ u > t, (productFiltration 𝓕) u := by
    calc (productFiltration 𝓕) t = (productFiltration 𝓕).rightCont t := by
          rw [Filtration.IsRightContinuous.eq]
      _ = ⨅ u > t, (productFiltration 𝓕) u := by rw [Filtration.rightCont_eq]
  have hBmeas : MeasurableSet[(𝓕 t).comap (Prod.fst : Ω × (ℕ → unitInterval) → Ω)] B := by
    change MeasurableSet[(productFiltration 𝓕) t] B
    rw [hRt]
    simp only [MeasurableSpace.measurableSet_iInf]
    exact fun u hu ↦ hB u hu
  obtain ⟨G, hG, hGpre⟩ := hBmeas
  refine ⟨G, hG, ?_⟩
  have hGpre_proj : productProjection P ⁻¹' G = B := by
    change (Prod.fst : Ω × (ℕ → unitInterval) → Ω) ⁻¹' G = B
    exact hGpre
  rw [hGpre_proj]
  exact hAB

omit [IsProbabilityMeasure P] in
/-- The projection from the completed product space is measurable to the original space. -/
private lemma measurable_productProjection : Measurable (productProjection P) :=
  fun _ hA ↦ (measurable_fst hA).nullMeasurableSet

omit [IsProbabilityMeasure P] in
/-- A random measure composed with the projection is a random measure. -/
private lemma isTimeRandomMeasure_comp {ξ : Ω → Measure ℝ≥0} (hξ : IsTimeRandomMeasure ξ) :
    IsTimeRandomMeasure (fun ω' ↦ ξ (productProjection P ω')) where
  measurable := hξ.measurable.comp measurable_productProjection
  measure_zero := fun ω' ↦ hξ.measure_zero (productProjection P ω')
  isBoundedlyFinite := fun ω' ↦ hξ.isBoundedlyFinite (productProjection P ω')

omit [𝓕.IsRightContinuous] in
/-- An increasing process composed with the projection is an increasing process for the augmented
filtration. -/
private lemma isIncreasingProcess_comp {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) :
    IsIncreasingProcess (productAugmentation P 𝓕) (fun t ω' ↦ A t (productProjection P ω')) where
  adapted t := (hA.adapted t).comp (measurable_augmentation_projection (P := P) (𝓕 := 𝓕) (t := t))
  zero ω' := hA.zero (productProjection P ω')
  mono ω' := hA.mono (productProjection P ω')
  isRightContinuous ω' := hA.isRightContinuous (productProjection P ω')

/-- The predictable σ-field of a comap filtration is pulled back from that of the original
filtration. -/
private lemma measurable_predictable_comap_map {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {𝓕 : Filtration ℝ≥0 m} {π : Ω' → Ω} (hπ : Measurable π) :
    Measurable[(𝓕.comap π hπ).predictable, 𝓕.predictable]
      (fun p : ℝ≥0 × Ω' ↦ (p.1, π p.2)) := by
  rw [measurable_iff_le_map, Filtration.predictable]
  refine MeasurableSpace.generateFrom_le ?_
  rintro s (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · exact measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕.comap π hπ) ⟨A, hA, rfl⟩
  · exact measurableSet_predictable_Ioi_prod (𝓕 := 𝓕.comap π hπ) ⟨A, hA, rfl⟩

omit [𝓕.IsRightContinuous] in
/-- A predictable process composed with the projection stays predictable for the augmented
filtration. -/
private lemma isStronglyPredictable_comp {A : ℝ≥0 → Ω → ℝ} (hA : IsStronglyPredictable 𝓕 A) :
    IsStronglyPredictable (productAugmentation P 𝓕) (fun t ω' ↦ A t (productProjection P ω')) := by
  have hAm : Measurable[𝓕.predictable] (Function.uncurry A) := hA.measurable
  have hφ : Measurable[(productFiltration 𝓕).predictable, 𝓕.predictable]
      (fun p : ℝ≥0 × (Ω × (ℕ → unitInterval)) ↦ (p.1, Prod.fst p.2)) :=
    measurable_predictable_comap_map (𝓕 := 𝓕) (π := Prod.fst) measurable_fst
  have hcomp : Measurable[(productFiltration 𝓕).predictable]
      (fun p : ℝ≥0 × (Ω × (ℕ → unitInterval)) ↦ Function.uncurry A (p.1, Prod.fst p.2)) :=
    hAm.comp hφ
  have hle_fil : ∀ t, (productFiltration 𝓕) t ≤ (productAugmentation P 𝓕) t := fun t A hA ↦
    ((@Kallenberg.augmentation_isLeast (Ω × (ℕ → unitInterval))
      (inferInstance : MeasurableSpace (Ω × (ℕ → unitInterval))) (productFiltration 𝓕)
      (productMeasure P) (isProbabilityMeasure_productMeasure)).1.2.2 t A hA)
  have hle_pred : (productFiltration 𝓕).predictable ≤ (productAugmentation P 𝓕).predictable :=
    predictable_mono_of_le hle_fil
  have hfinal : Measurable[(productAugmentation P 𝓕).predictable]
      (Function.uncurry fun t ω' ↦ A t (productProjection P ω')) :=
    hcomp.mono hle_pred le_rfl
  exact hfinal.stronglyMeasurable

end PullbackAugmentation

/-! ### Transport of stopping times, integrability and martingales -/

section ProcessTransport

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- The terminal value of a stopped increasing process is measurable. -/
private lemma measurable_terminalValue_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable (terminalValue (stoppedProcess A τ)) := by
  have h1 : terminalValue (stoppedProcess A τ) =
      fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (stoppedProcess A τ (n : ℝ≥0) ω) :=
    funext fun ω ↦ Kallenberg.Internal.Compensator.terminalValue_eq_iSup_natCast
      (fun ω ↦ Kallenberg.Internal.StochasticCalculus.monotone_stoppedProcess (hA.mono ω)) ω
  rw [h1]
  have h2 := Kallenberg.Internal.StochasticCalculus.stronglyAdapted_stoppedProcess_of_rc h𝓕
    (fun t ↦ (hA.adapted t).stronglyMeasurable) (Filter.Eventually.of_forall hA.isRightContinuous) hτ
  exact Measurable.iSup fun n ↦ (((h2 n).mono (𝓕.le _)).measurable).ennreal_ofReal

end ProcessTransport

section PullbackTransport

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] in
/-- The projection from the completed product space is measure preserving. -/
private lemma measurePreserving_productProjection :
    MeasurePreserving (productProjection P) (productMeasure P).completion P :=
  @measurePreserving_completion_nullMeasurable (Ω × (ℕ → unitInterval)) Ω
    (Prod.instMeasurableSpace) m (productMeasure P) P (productProjection P)
    (measurePreserving_fst (μ := P)
      (ν := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)))

omit [𝓕.IsRightContinuous] in
/-- A localizing sequence on the original space pulls back to a localizing sequence for the
augmented filtration. -/
private lemma isLocalizingSequence_comp {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : IsLocalizingSequence 𝓕 τ P) :
    IsLocalizingSequence (productAugmentation P 𝓕)
      (fun n ω' ↦ τ n (productProjection P ω')) (productMeasure P).completion := by
  have hπ := measurePreserving_productProjection (P := P)
  refine
    { isStoppingTime := fun n i ↦ measurableSet_augmentation_comap (hτ.isStoppingTime n i)
      tendsto_top := hπ.quasiMeasurePreserving.ae hτ.tendsto_top
      mono := hπ.quasiMeasurePreserving.ae hτ.mono }

omit [IsProbabilityMeasure P] in
/-- Stopping a process composed with the projection is the composition of the stopped process. -/
private lemma stoppedProcess_comp {A : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} :
    stoppedProcess (fun t ω' ↦ A t (productProjection P ω'))
        (fun ω' ↦ τ (productProjection P ω')) =
      fun t ω' ↦ stoppedProcess A τ t (productProjection P ω') :=
  rfl

omit [IsProbabilityMeasure P] in
/-- An integrable limit passes to the composition with the projection. -/
private lemma hasIntegrableLimit_comp {B : ℝ≥0 → Ω → ℝ} (hB : HasIntegrableLimit P B)
    (hmeas : Measurable (terminalValue B)) :
    HasIntegrableLimit (productMeasure P).completion
      (fun t ω' ↦ B t (productProjection P ω')) := by
  have hπ := measurePreserving_productProjection (P := P)
  unfold HasIntegrableLimit at hB ⊢
  change ∫⁻ ω', terminalValue B (productProjection P ω') ∂(productMeasure P).completion < ∞
  rw [hπ.lintegral_comp hmeas]
  exact hB

omit [𝓕.IsRightContinuous] in
/-- Local integrability of an increasing process passes to the composition with the projection. -/
private lemma hasLocallyIntegrableLimit_comp (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) (hAint : HasLocallyIntegrableLimit 𝓕 P A) :
    HasLocallyIntegrableLimit (productAugmentation P 𝓕) (productMeasure P).completion
      (fun t ω' ↦ A t (productProjection P ω')) := by
  obtain ⟨τ, hτloc, hτint⟩ := hAint
  refine ⟨fun n ω' ↦ τ n (productProjection P ω'), isLocalizingSequence_comp hτloc, fun n ↦ ?_⟩
  have hmeas : Measurable (terminalValue (stoppedProcess A (τ n))) :=
    measurable_terminalValue_stoppedProcess h𝓕 hA (hτloc.isStoppingTime n)
  have hcomp := hasIntegrableLimit_comp (P := P) (hτint n) hmeas
  rw [stoppedProcess_comp]
  exact hcomp
omit [IsProbabilityMeasure P] in
/-- The integral over the preimage of a set under the projection is the integral over the set. -/
private lemma setIntegral_productProjection_preimage {A : Set Ω} (hA : MeasurableSet A)
    {g : Ω → ℝ} (hg : Integrable g P) :
    ∫ ω' in productProjection P ⁻¹' A, g (productProjection P ω') ∂(productMeasure P).completion
      = ∫ ω in A, g ω ∂P := by
  have hπ := measurePreserving_productProjection (P := P)
  have hmeas : MeasurableSet (α := NullMeasurableSpace (Ω × (ℕ → unitInterval)) (productMeasure P))
      (productProjection P ⁻¹' A) := hπ.measurable hA
  rw [← integral_indicator hmeas, ← integral_indicator hA]
  have hind : (productProjection P ⁻¹' A).indicator (fun ω' ↦ g (productProjection P ω')) =
      (A.indicator g) ∘ productProjection P := by
    funext ω'
    exact Set.indicator_comp_right (productProjection P) (g := g)
  rw [hind]
  have hig : Integrable (A.indicator g) P := hg.indicator hA
  have hae : AEStronglyMeasurable (A.indicator g)
      (Measure.map (productProjection P) (productMeasure P).completion) := by
    rw [hπ.map_eq]
    exact hig.aestronglyMeasurable
  calc ∫ x, (A.indicator g) (productProjection P x) ∂(productMeasure P).completion
      = ∫ y, (A.indicator g) y ∂(Measure.map (productProjection P) (productMeasure P).completion) :=
        (integral_map hπ.measurable.aemeasurable hae).symm
    _ = ∫ y, (A.indicator g) y ∂P := by rw [hπ.map_eq]

/-- A martingale composed with the projection is a martingale for the augmented filtration. -/
private lemma martingale_comp_augmentation {N : ℝ≥0 → Ω → ℝ} (hN : Martingale N 𝓕 P) :
    Martingale (fun t ω' ↦ N t (productProjection P ω')) (productAugmentation P 𝓕)
      (productMeasure P).completion := by
  have hstrong : StronglyAdapted (productAugmentation P 𝓕)
      (fun t ω' ↦ N t (productProjection P ω')) := fun t ↦ by
    have hmeas : Measurable[(productAugmentation P 𝓕) t] (fun ω' ↦ N t (productProjection P ω')) :=
      ((hN.stronglyAdapted t).measurable).comp
        (measurable_augmentation_projection (P := P) (𝓕 := 𝓕) (t := t))
    exact hmeas.stronglyMeasurable
  refine ⟨hstrong, fun i j hij ↦ ?_⟩
  have hπ := measurePreserving_productProjection (P := P)
  have hf : Integrable (fun ω' ↦ N j (productProjection P ω')) (productMeasure P).completion :=
    hπ.integrable_comp_of_integrable (hN.integrable j)
  have hg : Integrable (fun ω' ↦ N i (productProjection P ω')) (productMeasure P).completion :=
    hπ.integrable_comp_of_integrable (hN.integrable i)
  have hcond := hN.condExp_ae_eq hij
  have hm : (productAugmentation P 𝓕) i ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace (Ω × (ℕ → unitInterval)) (productMeasure P))) :=
    (productAugmentation P 𝓕).le i
  have hprob : IsProbabilityMeasure (productMeasure P).completion :=
    isProbabilityMeasure_productMeasure_completion
  have : IsFiniteMeasure ((productMeasure P).completion.trim hm) := isFiniteMeasure_trim hm
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    (μ := (productMeasure P).completion) (m := (productAugmentation P 𝓕) i)
    (m₀ := inferInstance) hm hf ?_ ?_ ?_).symm
  · intro s _ _
    exact hg.integrableOn
  · intro s hs _
    obtain ⟨G, hG, hsG⟩ := exists_augmentation_eq_comap (P := P) (𝓕 := 𝓕) (t := i) hs
    have hGm : MeasurableSet G := (𝓕.le i) G hG
    rw [setIntegral_congr_set hsG, setIntegral_congr_set hsG,
      setIntegral_productProjection_preimage hGm (hN.integrable i),
      setIntegral_productProjection_preimage hGm (hN.integrable j)]
    have h1 : ∫ ω in G, N i ω ∂P = ∫ ω in G, (P[N j | 𝓕 i]) ω ∂P :=
      setIntegral_congr_ae hGm (hcond.symm.mono fun x hx _ ↦ hx)
    have h2 : ∫ ω in G, (P[N j | 𝓕 i]) ω ∂P = ∫ ω in G, N j ω ∂P :=
      setIntegral_condExp (μ := P) (m := 𝓕 i) (f := N j) (s := G)
        (𝓕.le i) (hN.integrable j) hG
    exact h1.trans h2
  · exact (hstrong i).aestronglyMeasurable

/-- A local martingale composed with the projection is a local martingale for the augmented
filtration. -/
private lemma isLocalMartingale_comp {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) :
    IsLocalMartingale (productAugmentation P 𝓕) (productMeasure P).completion
      (fun t ω' ↦ M t (productProjection P ω')) where
  stronglyAdapted t := by
    have hmeas : Measurable[(productAugmentation P 𝓕) t] (fun ω' ↦ M t (productProjection P ω')) :=
      ((hM.stronglyAdapted t).measurable).comp
        (measurable_augmentation_projection (P := P) (𝓕 := 𝓕) (t := t))
    exact hmeas.stronglyMeasurable
  exists_localizing := by
    obtain ⟨τ, hτloc, hτmart⟩ := hM.exists_localizing
    refine ⟨fun n ω' ↦ τ n (productProjection P ω'), isLocalizingSequence_comp hτloc, fun n ↦ ?_⟩
    have hcomp := martingale_comp_augmentation (P := P) (𝓕 := 𝓕) (hτmart n)
    have hfun : (fun t ω' ↦ stoppedProcess (fun t ω' ↦ M t (productProjection P ω'))
          (fun ω' ↦ τ n (productProjection P ω')) t ω'
        - (fun t ω' ↦ M t (productProjection P ω')) 0 ω') =
        (fun t ω' ↦ stoppedProcess M (τ n) t (productProjection P ω')
          - M 0 (productProjection P ω')) := by
      funext t ω'
      rw [stoppedProcess_comp]
    rw [hfun]
    exact hcomp

/-- A compensator on the original space composes with the projection to a compensator for the
augmented filtration. -/
private lemma isCompensator_comp (h𝓕 : 𝓕.IsCompleteFor P) {ξ η : Ω → Measure ℝ≥0}
    (hη : IsTimeCompensator 𝓕 P ξ η) :
    IsCompensator (productAugmentation P 𝓕) (productMeasure P).completion
      (fun t ω' ↦ massProcess ξ t (productProjection P ω'))
      (fun t ω' ↦ massProcess η t (productProjection P ω')) where
  isIncreasingProcess := isIncreasingProcess_comp hη.isCompensator.isIncreasingProcess
  hasLocallyIntegrableLimit := hasLocallyIntegrableLimit_comp h𝓕
    hη.isCompensator.isIncreasingProcess hη.isCompensator.hasLocallyIntegrableLimit
  isPredictable := isStronglyPredictable_comp hη.isCompensator.isPredictable
  isLocalMartingale := by
    convert isLocalMartingale_comp hη.isCompensator.isLocalMartingale using 1
  isRightContinuous := by
    have hπ := measurePreserving_productProjection (P := P)
    exact hπ.quasiMeasurePreserving.ae hη.isCompensator.isRightContinuous

/-- A time compensator on the original space composes with the projection to a time compensator for
the augmented filtration. -/
private lemma isTimeCompensator_comp (h𝓕 : 𝓕.IsCompleteFor P) {ξ η : Ω → Measure ℝ≥0}
    (hη : IsTimeCompensator 𝓕 P ξ η) :
    IsTimeCompensator (productAugmentation P 𝓕) (productMeasure P).completion
      (fun ω' ↦ ξ (productProjection P ω')) (fun ω' ↦ η (productProjection P ω')) where
  source := isTimeRandomMeasure_comp hη.source
  isTimeRandomMeasure := isTimeRandomMeasure_comp hη.isTimeRandomMeasure
  isCompensator := isCompensator_comp h𝓕 hη

end PullbackTransport

section UniformCoordinates

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The sequence of uniform coordinates on the completed product space. -/
private def productUniforms (P : Measure Ω) :
    NullMeasurableSpace (Ω × (ℕ → unitInterval)) (productMeasure P) → (ℕ → unitInterval) :=
  fun ω' ↦ Prod.snd ω'

/-- A single uniform coordinate on the completed product space. -/
private def productCoordinate (P : Measure Ω) (j : ℕ) :
    NullMeasurableSpace (Ω × (ℕ → unitInterval)) (productMeasure P) → unitInterval :=
  fun ω' ↦ Prod.snd ω' j

/-- The uniform coordinates are measure preserving. -/
private lemma measurePreserving_productUniforms :
    MeasurePreserving (productUniforms P) (productMeasure P).completion
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) := by
  have hsnd : MeasurePreserving
      (Prod.snd : Ω × (ℕ → unitInterval) → (ℕ → unitInterval)) (productMeasure P)
      (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) :=
    @measurePreserving_snd Ω (ℕ → unitInterval) m _
      P (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) _ _
  exact @measurePreserving_completion_nullMeasurable (Ω × (ℕ → unitInterval)) (ℕ → unitInterval)
    (Prod.instMeasurableSpace) (inferInstance : MeasurableSpace (ℕ → unitInterval))
    (productMeasure P) (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))
    (productUniforms P) hsnd

/-- Every uniform coordinate is measurable. -/
private lemma measurable_productCoordinate (j : ℕ) : Measurable (productCoordinate P j) :=
  (measurable_pi_apply j).comp (measurePreserving_productUniforms (P := P)).measurable

/-- Every uniform coordinate has law the uniform law on `[0, 1]`. -/
private lemma hasLaw_productCoordinate (j : ℕ) :
    HasLaw (productCoordinate P j) (volume : Measure unitInterval) (productMeasure P).completion :=
  ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval)) j).comp
    (measurePreserving_productUniforms (P := P))).hasLaw

/-- The uniform coordinates are independent. -/
private lemma iIndepFun_productCoordinate :
    iIndepFun (fun j ω' ↦ productCoordinate P j ω') (productMeasure P).completion := by
  have : IsProbabilityMeasure (productMeasure P).completion :=
    isProbabilityMeasure_productMeasure_completion
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map
    (P := (productMeasure P).completion) (X := fun j ω' ↦ productCoordinate P j ω') ?_).2 ?_
  · exact measurable_productCoordinate
  · have hmap : (fun ω' j ↦ productCoordinate P j ω') = productUniforms P := by
      funext ω' j
      rfl
    rw [hmap, (measurePreserving_productUniforms (P := P)).map_eq]
    congr 1
    funext j
    exact ((hasLaw_productCoordinate (P := P) j).map_eq).symm

/-- The uniform coordinates are independent of the projection. -/
private lemma indepFun_productCoordinate_productProjection :
    IndepFun (fun ω' j ↦ productCoordinate P j ω') (productProjection P)
      (productMeasure P).completion := by
  have hprod : (fun ω : Ω × (ℕ → unitInterval) ↦ ω.1) ⟂ᵢ[productMeasure P]
      (fun ω : Ω × (ℕ → unitInterval) ↦ ω.2) :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hInd : Indep (MeasurableSpace.comap (fun ω : Ω × (ℕ → unitInterval) ↦ ω.1) inferInstance)
      (MeasurableSpace.comap (fun ω : Ω × (ℕ → unitInterval) ↦ ω.2) inferInstance)
      (productMeasure P) :=
    (IndepFun_iff_Indep _ _ _).1 hprod
  have hInd' := indep_completion_nullMeasurable hInd
  exact (IndepFun_iff_Indep _ _ _).2 hInd'.symm

/-- The σ-field of sets almost surely equal to a measurable set of a given σ-field. -/
@[instance_reducible]
private def aeMeasurableSpaceOf {α : Type*} [inst : MeasurableSpace α] (s : MeasurableSpace α)
    (μ : @Measure α inst) : MeasurableSpace α where
  MeasurableSet' A := ∃ B, MeasurableSet[s] B ∧ A =ᵐ[μ] B
  measurableSet_empty := ⟨∅, s.measurableSet_empty, by simp⟩
  measurableSet_compl := by
    rintro A ⟨B, hB, hAB⟩
    exact ⟨Bᶜ, s.measurableSet_compl _ hB, hAB.compl⟩
  measurableSet_iUnion := by
    intro f hf
    choose B hB hAB using hf
    exact ⟨⋃ i, B i, s.measurableSet_iUnion _ hB, EventuallyEqSet.countable_iUnion hAB⟩

omit [IsProbabilityMeasure P] in
/-- Independence passes to a σ-field whose events are almost surely equal to events of a given
independent σ-field. -/
private lemma indep_productCoordinate_of_le_aeMeasurableSpace
    {A : MeasurableSpace (NullMeasurableSpace (Ω × (ℕ → unitInterval)) (productMeasure P))}
    (hA : Indep A (MeasurableSpace.comap (productProjection P) m) (productMeasure P).completion)
    {B : MeasurableSpace (NullMeasurableSpace (Ω × (ℕ → unitInterval)) (productMeasure P))}
    (hBC : ∀ s, MeasurableSet[B] s →
      ∃ t, MeasurableSet[MeasurableSpace.comap (productProjection P) m] t ∧
        s =ᵐ[(productMeasure P).completion] t) :
    Indep A B (productMeasure P).completion := by
  refine (Indep_iff _ _ _).2 ?_
  intro s u hs hu
  obtain ⟨t, ht, hut⟩ := hBC u hu
  have hsu : s ∩ u =ᵐ[(productMeasure P).completion] s ∩ t :=
    ae_eq_set_inter (ae_eq_refl s) hut
  rw [measure_congr hsu, measure_congr hut]
  exact (Indep_iff _ _ _).1 hA s t hs ht

/-- The uniform coordinates are independent of the supremum of the augmented filtration. -/
private lemma indep_productCoordinate_sup_productAugmentation :
    Indep (MeasurableSpace.comap (fun ω' j ↦ productCoordinate P j ω') inferInstance)
      (⨆ t, (productAugmentation P 𝓕) t) (productMeasure P).completion := by
  have hbase : Indep (MeasurableSpace.comap (fun ω' j ↦ productCoordinate P j ω') inferInstance)
      (MeasurableSpace.comap (productProjection P) m) (productMeasure P).completion :=
    (IndepFun_iff_Indep _ _ _).1 (indepFun_productCoordinate_productProjection (P := P))
  have hle : (⨆ t, (productAugmentation P 𝓕) t) ≤
      aeMeasurableSpaceOf (MeasurableSpace.comap (productProjection P) m)
        (productMeasure P).completion := by
    refine iSup_le fun t ↦ ?_
    intro A hA
    obtain ⟨G, hG, hAG⟩ := exists_augmentation_eq_comap (P := P) (𝓕 := 𝓕) (t := t) hA
    exact ⟨productProjection P ⁻¹' G, ⟨G, (𝓕.le t) G hG, rfl⟩, hAG⟩
  have hBC : ∀ s, MeasurableSet[⨆ t, (productAugmentation P 𝓕) t] s →
      ∃ t, MeasurableSet[MeasurableSpace.comap (productProjection P) m] t ∧
        s =ᵐ[(productMeasure P).completion] t := by
    intro s hs
    exact hle s hs
  exact indep_productCoordinate_of_le_aeMeasurableSpace hbase hBC

end UniformCoordinates

section MainTheorem

/-- [kallenberg2021], Theorem 15.18, without assuming that the uniform variables exist on the given
space: they exist on an extension of the probability space, independent of the whole given σ-field,
and the image of `ξ` under the randomized clock is a unit rate Poisson process on the extension. -/
theorem exists_isPoissonProcess_map_randomizedClock {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {ξ η : Ω → Measure ℝ≥0}
    (hη : IsTimeCompensator 𝓕 P ξ η) {τ : ℕ → Ω → ℝ≥0}
    (hmono : ∀ᵐ ω ∂P, StrictMono fun j ↦ τ j ω)
    (hsum : ∀ᵐ ω ∂P, ξ ω = Measure.sum fun j ↦ Measure.dirac (τ j ω)) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ϑ : ℕ → Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ j, Measurable (ϑ j)) ∧
        (∀ j, HasLaw (ϑ j) volume P') ∧ iIndepFun ϑ P' ∧ IndepFun (fun ω j ↦ ϑ j ω) π P' ∧
          (∀ᵐ ω ∂P', ∀ t, Measure.randomizedClock (η (π ω)) (clockWeight (fun j ↦ τ j (π ω)) fun j ↦ ϑ j ω) t < ∞) ∧
            IsPoissonProcess (fun ω ↦ (ξ (π ω)).map fun t ↦
              (Measure.randomizedClock (η (π ω)) (clockWeight (fun j ↦ τ j (π ω)) fun j ↦ ϑ j ω) t).toNNReal)
              lebesgueNNReal P' := by
  classical
  have hprob : IsProbabilityMeasure (productMeasure P).completion :=
    isProbabilityMeasure_productMeasure_completion
  have hmp : MeasurePreserving (productProjection P) (productMeasure P).completion P :=
    measurePreserving_productProjection
  have hsurj : Function.Surjective (productProjection P) := Prod.fst_surjective
  have hϑmeas : ∀ j, Measurable (fun ω' ↦ productCoordinate P j ω') :=
    fun j ↦ measurable_productCoordinate j
  have hϑlaw : ∀ j, HasLaw (fun ω' ↦ productCoordinate P j ω') volume
      (productMeasure P).completion :=
    fun j ↦ hasLaw_productCoordinate j
  have hϑiid : iIndepFun (fun j ω' ↦ productCoordinate P j ω') (productMeasure P).completion :=
    iIndepFun_productCoordinate
  have hϑind : IndepFun (fun ω' j ↦ productCoordinate P j ω') (productProjection P)
      (productMeasure P).completion :=
    indepFun_productCoordinate_productProjection
  have hAug := augmentation_rightContinuous_and_complete (P := P) (𝓕 := 𝓕)
  have h𝓕'rc : (productAugmentation P 𝓕).IsRightContinuous := hAug.1
  have h𝓕'comp : (productAugmentation P 𝓕).IsCompleteFor (productMeasure P).completion := hAug.2
  have hη' : IsTimeCompensator (productAugmentation P 𝓕) (productMeasure P).completion
      (fun ω' ↦ ξ (productProjection P ω')) (fun ω' ↦ η (productProjection P ω')) :=
    isTimeCompensator_comp h𝓕 hη
  have hmono' : ∀ᵐ ω' ∂(productMeasure P).completion, StrictMono fun j ↦ τ j (productProjection P ω') :=
    hmp.quasiMeasurePreserving.ae hmono
  have hsum' : ∀ᵐ ω' ∂(productMeasure P).completion, ξ (productProjection P ω') =
      Measure.sum fun j ↦ Measure.dirac (τ j (productProjection P ω')) :=
    hmp.quasiMeasurePreserving.ae hsum
  have hϑindSup : Indep (MeasurableSpace.comap (fun ω' j ↦ productCoordinate P j ω') inferInstance)
      (⨆ t, (productAugmentation P 𝓕) t) (productMeasure P).completion :=
    indep_productCoordinate_sup_productAugmentation
  have : IsProbabilityMeasure (productMeasure P).completion := hprob
  have : (productAugmentation P 𝓕).IsRightContinuous := h𝓕'rc
  have hmain := isPoissonProcess_map_randomizedClock (P := (productMeasure P).completion)
    (𝓕 := productAugmentation P 𝓕) h𝓕'comp hη' hmono' hsum' hϑmeas hϑlaw hϑiid hϑindSup
  exact ⟨NullMeasurableSpace (Ω × (ℕ → unitInterval)) (productMeasure P),
    (inferInstance : MeasurableSpace (NullMeasurableSpace (Ω × (ℕ → unitInterval)) (productMeasure P))),
    (productMeasure P).completion, productProjection P, fun j ω' ↦ productCoordinate P j ω',
    hprob, hmp, hsurj, hϑmeas, hϑlaw, hϑiid, hϑind, hmain.1, hmain.2⟩

end MainTheorem

end Kallenberg.Internal.LevyProcesses
