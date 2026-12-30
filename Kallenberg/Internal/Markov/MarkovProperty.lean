/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Kernel.CompProdEqIff
public import Kallenberg.Internal.Conditioning.ConditionalIndependenceProperties
public import Kallenberg.Internal.Conditioning.Disintegration
public import Kallenberg.Markov.Definitions
public import Kallenberg.Internal.Markov.Kernels

/-! # Auxiliary results: formulas (1) and (3), 11.1

Lemmas for the proofs of the statements of `Kallenberg.Markov.Basic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.Conditioning
open scoped ENNReal NNReal

namespace Kallenberg.Internal.Markov

/-! ### Conditional probabilities and conditional independence -/

section General

variable {Ω S T : Type*} {𝓖 𝓚 𝓕 𝓕' 𝓗 : MeasurableSpace Ω} {m : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] [MeasurableSpace S] [MeasurableSpace T]

/-- [kallenberg2021], Theorem 8.9, when the conditioning σ-field `𝓖` is contained in `𝓕`:
conditional independence says that `P(H | 𝓕) = P(H | 𝓖)` a.s. for every `H ∈ 𝓗`. -/
theorem condIndepField_iff_of_le (h𝓖 : 𝓖 ≤ 𝓕) (h𝓕 : 𝓕 ≤ m) (h𝓗 : 𝓗 ≤ m) :
    CondIndepField 𝓖 𝓕 𝓗 P ↔ ∀ H, MeasurableSet[𝓗] H → P⟦H | 𝓕⟧ =ᵐ[P] P⟦H | 𝓖⟧ := by
  rw [condIndepField_iff_condExp_sup_ae_eq h𝓕 (h𝓖.trans h𝓕) h𝓗, sup_eq_left.2 h𝓖]

/-- A version of a conditional expectation given `𝓕` that is measurable for a smaller σ-field `𝓖` is
a version of the conditional expectation given `𝓖`. -/
theorem condExp_ae_eq_of_le (h𝓖 : 𝓖 ≤ 𝓕) (h𝓕 : 𝓕 ≤ m) {f g : Ω → ℝ} (hg : StronglyMeasurable[𝓖] g)
    (h : P[f | 𝓕] =ᵐ[P] g) : P[f | 𝓖] =ᵐ[P] g := by
  have hint : Integrable g P := integrable_condExp.congr h
  calc
    P[f | 𝓖] =ᵐ[P] P[P[f | 𝓕] | 𝓖] := (condExp_condExp_of_le h𝓖 h𝓕).symm
    _ =ᵐ[P] P[g | 𝓖] := condExp_congr_ae h
    _ = g := condExp_of_stronglyMeasurable (h𝓖.trans h𝓕) hg hint

/-- The conditioning σ-field may be enlarged within the σ-field that is conditionally independent.
-/
theorem condIndepField_of_between (h𝓖 : 𝓖 ≤ 𝓚) (h𝓚 : 𝓚 ≤ 𝓕) (h𝓕' : 𝓕' ≤ 𝓕) (h𝓕 : 𝓕 ≤ m)
    (h𝓗 : 𝓗 ≤ m) (h : CondIndepField 𝓖 𝓕 𝓗 P) : CondIndepField 𝓚 𝓕' 𝓗 P := by
  have h1 : CondIndepField 𝓖 𝓗 (𝓚 ⊔ 𝓕') P :=
    condIndepField_comm.1 (condIndepField_mono (sup_le h𝓚 h𝓕') le_rfl h)
  have h2 := ((condIndepField_sup_iff (h𝓚.trans h𝓕) (h𝓕'.trans h𝓕)
    (h𝓖.trans (h𝓚.trans h𝓕)) h𝓗).1 h1).2
  rw [sup_eq_right.2 h𝓖] at h2
  exact condIndepField_comm.1 h2

/-- The kernel `κ` gives the conditional probabilities of `η` given `𝓖`, through a `𝓖`-measurable
`ξ`, iff on each event of `𝓖` the law of `η` is the image by `κ` of the law of `ξ`. -/
theorem condProb_ae_eq_iff_map_restrict (h𝓖 : 𝓖 ≤ m) {ξ : Ω → S} {η : Ω → T}
    (hξ : Measurable[𝓖] ξ) (hη : Measurable η) (κ : Kernel S T) [IsMarkovKernel κ] :
    (∀ ⦃B⦄, MeasurableSet B → P⟦η ⁻¹' B | 𝓖⟧ =ᵐ[P] fun ω ↦ (κ (ξ ω)).real B) ↔
      ∀ A, MeasurableSet[𝓖] A → (P.restrict A).map η = κ ∘ₘ (P.restrict A).map ξ := by
  have hξm : Measurable ξ := hξ.mono h𝓖 le_rfl
  have hker (A : Set Ω) {B : Set T} (hB : MeasurableSet B) :
      ∫ ω in A, (κ (ξ ω)).real B ∂P = ((κ ∘ₘ (P.restrict A).map ξ) B).toReal := by
    rw [Measure.bind_apply hB κ.aemeasurable, lintegral_map (κ.measurable_coe hB) hξm]
    exact integral_toReal ((κ.measurable_coe hB).comp hξm).aemeasurable
      (ae_of_all _ fun ω ↦ measure_lt_top _ _)
  have hind (A : Set Ω) {B : Set T} (hB : MeasurableSet B) :
      ∫ ω in A, (η ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ((P.restrict A).map η B).toReal := by
    rw [integral_indicator_const _ (hη hB), smul_eq_mul, mul_one, Measure.map_apply hη hB]
    rfl
  have hmeas {B : Set T} (hB : MeasurableSet B) :
      StronglyMeasurable[𝓖] fun ω ↦ (κ (ξ ω)).real B :=
    ((κ.measurable_coe hB).ennreal_toReal.comp hξ).stronglyMeasurable
  constructor
  · intro h A hA
    refine Measure.ext fun B hB ↦ ?_
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
    rw [← hind A hB, ← hker A hB,
      ← setIntegral_condExp h𝓖 (integrable_indicator_one (hη hB)) hA]
    exact setIntegral_congr_ae (h𝓖 A hA) ((h hB).mono fun ω hω _ ↦ hω)
  · intro h B hB
    have hint : Integrable (fun ω ↦ (κ (ξ ω)).real B) P :=
      Integrable.of_bound ((hmeas hB).mono h𝓖).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact measureReal_le_one)
    refine (ae_eq_condExp_of_forall_setIntegral_eq h𝓖 (integrable_indicator_one (hη hB))
      (fun _ _ _ ↦ hint.integrableOn) (fun A hA _ ↦ ?_) (hmeas hB).aestronglyMeasurable).symm
    rw [hker A hB, hind A hB, h A hA]

/-- Converse of [kallenberg2021], Theorem 8.5(i): a kernel that gives the conditional probabilities
of `η` given `ξ` disintegrates the law of `(ξ, η)`. -/
theorem hasCondDistrib_of_condProb_ae_eq {ξ : Ω → S} {η : Ω → T} (hξ : Measurable ξ)
    (hη : Measurable η) (κ : Kernel S T) [IsMarkovKernel κ]
    (h : ∀ ⦃B⦄, MeasurableSet B →
      P⟦η ⁻¹' B | MeasurableSpace.comap ξ inferInstance⟧ =ᵐ[P] fun ω ↦ (κ (ξ ω)).real B) :
    HasCondDistrib η ξ κ P := by
  refine ⟨(hξ.prodMk hη).aemeasurable, Measure.ext_prod fun {A B} hA hB ↦ ?_⟩
  have h1 := (condProb_ae_eq_iff_map_restrict hξ.comap_le (comap_measurable ξ) hη κ).1 h
    (ξ ⁻¹' A) ⟨A, hA, rfl⟩
  have h2 := congrArg (fun ν : Measure T ↦ ν B) h1
  simp only [Measure.map_apply hη hB, Measure.restrict_apply (hη hB),
    Measure.bind_apply hB κ.aemeasurable, ← Measure.restrict_map hξ hA] at h2
  rw [Measure.map_apply (hξ.prodMk hη) (hA.prod hB), Measure.compProd_apply_prod hA hB, ← h2,
    Set.inter_comm]
  rfl

/-- Conditional independence from a supremum of σ-fields may be checked on finite subfamilies. -/
theorem condIndepField_biSup_of_finset {ι : Type*} {𝓐 : ι → MeasurableSpace Ω} {I : Set ι}
    (h𝓖 : 𝓖 ≤ m) (h𝓕 : 𝓕 ≤ m) (h𝓐 : ∀ i, 𝓐 i ≤ m) (hle : 𝓖 ≤ ⨆ i ∈ I, 𝓐 i)
    (h : ∀ J : Finset ι, ↑J ⊆ I → CondIndepField 𝓖 𝓕 (⨆ i ∈ J, 𝓐 i) P) :
    CondIndepField 𝓖 𝓕 (⨆ i ∈ I, 𝓐 i) P := by
  have hI : ⨆ i ∈ I, 𝓐 i ≤ m := iSup₂_le fun i _ ↦ h𝓐 i
  refine condIndepField_comm.1 ((condIndepField_iff_of_le hle hI h𝓕).2 fun F hF ↦ ?_)
  have hFint : Integrable (F.indicator fun _ ↦ (1 : ℝ)) P := integrable_indicator_one (h𝓕 F hF)
  have hbasic (J : Finset ι) (hJ : ↑J ⊆ I) {A : Set Ω} (hA : MeasurableSet[⨆ i ∈ J, 𝓐 i] A) :
      ∫ ω in A, (P⟦F | 𝓖⟧) ω ∂P = ∫ ω in A, F.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
    have hJm : ⨆ i ∈ J, 𝓐 i ≤ m := iSup₂_le fun i _ ↦ h𝓐 i
    have h1 := (condIndepField_iff_condExp_sup_ae_eq hJm h𝓖 h𝓕).1
      (condIndepField_comm.1 (h J hJ)) F hF
    rw [← setIntegral_condExp (sup_le hJm h𝓖) hFint
      ((le_sup_left : ⨆ i ∈ J, 𝓐 i ≤ (⨆ i ∈ J, 𝓐 i) ⊔ 𝓖) A hA)]
    exact setIntegral_congr_ae (hJm A hA) (h1.symm.mono fun ω hω _ ↦ hω)
  have huniv : ∫ ω, (P⟦F | 𝓖⟧) ω ∂P = ∫ ω, F.indicator (fun _ ↦ (1 : ℝ)) ω ∂P :=
    integral_condExp h𝓖
  refine (ae_eq_condExp_of_forall_setIntegral_eq hI hFint
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_)
    (stronglyMeasurable_condExp.mono hle).aestronglyMeasurable).symm
  induction A, hA using MeasurableSpace.induction_on_inter
    (generateFrom_piiUnionInter_measurableSet 𝓐 I).symm
    (isPiSystem_piiUnionInter _ (fun i ↦ (𝓐 i).isPiSystem_measurableSet) I) with
  | empty => simp
  | basic A hA =>
    obtain ⟨J, hJ, f, hf, rfl⟩ := hA
    refine hbasic J hJ (Finset.measurableSet_biInter _ fun i hi ↦ ?_)
    exact (le_iSup₂ (f := fun i (_ : i ∈ J) ↦ 𝓐 i) i hi) _ (hf i hi)
  | compl A hA ih =>
    rw [setIntegral_compl (hI A hA) integrable_condExp, setIntegral_compl (hI A hA) hFint,
      ih (measure_lt_top _ _), huniv]
  | iUnion A hd hA ih =>
    rw [integral_iUnion (fun i ↦ hI _ (hA i)) hd integrable_condExp.integrableOn,
      integral_iUnion (fun i ↦ hI _ (hA i)) hd hFint.integrableOn]
    exact tsum_congr fun i ↦ ih i (measure_lt_top _ _)

end General

/-! ### Bridges between the three layers -/

section Layers

variable {Ω ι S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι] [MeasurableSpace S] {X : ι → Ω → S} {𝓕 : Filtration ι m}
  {μ μ' : ι → ι → Kernel S S}

-- The unused instance is kept, so that the type is that of the main statement.
set_option linter.unusedSectionVars false in
/-- [kallenberg2021], after formula (1): the Markov property for a filtration implies it for any
smaller one to which the process is adapted. The weakest version is that of the induced filtration.
-/
theorem isMarkovProcess_of_le {𝓖 : Filtration ι m} (hX : IsMarkovProcess X 𝓕 P) (h : 𝓖 ≤ 𝓕)
    (hadapted : Adapted 𝓖 X) : IsMarkovProcess X 𝓖 P :=
  ⟨hadapted, fun t _ htv ↦ condIndepField_mono (h t) le_rfl (hX.condIndep htv)⟩

/-- [kallenberg2021], after formula (1): transition kernels for a filtration are transition kernels
for any smaller one to which the process is adapted. -/
theorem hasTransitionKernels_of_le {𝓖 : Filtration ι m} (hX : HasTransitionKernels X 𝓕 μ P)
    (h : 𝓖 ≤ 𝓕) (hadapted : Adapted 𝓖 X) : HasTransitionKernels X 𝓖 μ P := by
  refine ⟨hadapted, hX.isMarkovKernel, fun s t hst B hB ↦ ?_⟩
  exact condExp_ae_eq_of_le (h s) (𝓕.le s)
    (((μ s t).measurable_coe hB).ennreal_toReal.comp (hadapted s)).stronglyMeasurable
    (hX.condProb hst hB)

/-- [kallenberg2021], formula (3), from the second layer to the first and back: the `μ s t` are
transition kernels of `X` iff `X` is Markov and `μ s t` is the conditional distribution of `X t`
given `X s`. -/
theorem hasTransitionKernels_iff (hμ : ∀ ⦃s t⦄, s ≤ t → IsMarkovKernel (μ s t)) :
    HasTransitionKernels X 𝓕 μ P ↔
      IsMarkovProcess X 𝓕 P ∧ ∀ ⦃s t⦄, s ≤ t → HasCondDistrib (X t) (X s) (μ s t) P := by
  constructor
  · intro hX
    have hm (t : ι) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
    have hcond ⦃s t : ι⦄ (hst : s ≤ t) ⦃B : Set S⦄ (hB : MeasurableSet B) :
        P⟦X t ⁻¹' B | MeasurableSpace.comap (X s) inferInstance⟧ =ᵐ[P]
          fun ω ↦ (μ s t (X s ω)).real B :=
      condExp_ae_eq_of_le (hX.adapted s).comap_le (𝓕.le s)
        (((μ s t).measurable_coe hB).ennreal_toReal.comp
          (comap_measurable (X s))).stronglyMeasurable (hX.condProb hst hB)
    refine ⟨⟨hX.adapted, fun s t hst ↦ ?_⟩, fun s t hst ↦ ?_⟩
    · refine (condIndepField_iff_of_le (hX.adapted s).comap_le (𝓕.le s) (hm t).comap_le).2 ?_
      rintro _ ⟨B, hB, rfl⟩
      exact (hX.condProb hst hB).trans (hcond hst hB).symm
    · have := hμ hst
      exact hasCondDistrib_of_condProb_ae_eq (hm s) (hm t) _ (hcond hst)
  · rintro ⟨hX, hdis⟩
    have hm (t : ι) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
    refine ⟨hX.adapted, hμ, fun s t hst B hB ↦ ?_⟩
    have := hμ hst
    exact ((condIndepField_iff_of_le (hX.adapted s).comap_le (𝓕.le s) (hm t).comap_le).1
      (hX.condIndep hst) _ ⟨B, hB, rfl⟩).trans
        (condExp_indicator_ae_eq_of_disintegration (hm s) (hm t) (hdis hst).map_eq hB)

/-- [kallenberg2021], formula (3), from the first layer to the second: a Markov process in a Borel
space has transition kernels. -/
theorem exists_hasTransitionKernels [StandardBorelSpace S] (hX : IsMarkovProcess X 𝓕 P) :
    ∃ μ : ι → ι → Kernel S S, HasTransitionKernels X 𝓕 μ P := by
  have hm (t : ι) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  choose μ hμ hdis _ using fun s t : ι ↦ exists_disintegration (P := P) (hm s) (hm t)
  exact ⟨μ, (hasTransitionKernels_iff fun s t _ ↦ hμ s t).2
    ⟨hX, fun s t _ ↦ ⟨((hm s).prodMk (hm t)).aemeasurable, hdis s t⟩⟩⟩

/-- The transition kernels of a process are unique almost everywhere: `μ s t` for the law of `X s`.
-/
theorem hasTransitionKernels_ae_unique [MeasurableSpace.CountablyGenerated S]
    (hX : HasTransitionKernels X 𝓕 μ P) (hX' : HasTransitionKernels X 𝓕 μ' P) {s t : ι}
    (hst : s ≤ t) : μ s t =ᵐ[P.map (X s)] μ' s t := by
  have := hX.isMarkovKernel hst
  have := hX'.isMarkovKernel hst
  have h := ((hasTransitionKernels_iff hX.isMarkovKernel).1 hX).2 hst
  have h' := ((hasTransitionKernels_iff hX'.isMarkovKernel).1 hX').2 hst
  exact Kernel.ae_eq_of_compProd_eq (h.map_eq.symm.trans h'.map_eq)

/-- The kernels at equal times are the identity almost everywhere. A transition system asks for it
at every point. -/
theorem hasTransitionKernels_self_ae_eq_id [MeasurableSpace.CountablyGenerated S]
    (hX : HasTransitionKernels X 𝓕 μ P) (t : ι) : μ t t =ᵐ[P.map (X t)] Kernel.id := by
  have := hX.isMarkovKernel (le_refl t)
  have hm : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  have h := ((hasTransitionKernels_iff hX.isMarkovKernel).1 hX).2 (le_refl t)
  refine Kernel.ae_eq_of_compProd_eq (h.map_eq.symm.trans (Eq.trans ?_ Measure.compProd_id.symm))
  exact (Measure.map_map (measurable_id.prodMk measurable_id) hm).symm

/-- [kallenberg2021], before Theorem 11.4, in discrete time: `X` has the transition system built on
the one-step kernels `κ` iff it is adapted and `P(X (n + 1) ∈ B | 𝓕 n) = κ n (X n, B)` a.s. -/
theorem hasTransitionKernels_ofSteps_iff {X : ℕ → Ω → S} {𝓕 : Filtration ℕ m} (κ : ℕ → Kernel S S)
    [∀ n, IsMarkovKernel (κ n)] :
    HasTransitionKernels X 𝓕 (Kernel.ofSteps κ) P ↔
      Adapted 𝓕 X ∧ ∀ n B, MeasurableSet B →
        P⟦X (n + 1) ⁻¹' B | 𝓕 n⟧ =ᵐ[P] fun ω ↦ (κ n (X n ω)).real B := by
  obtain ⟨hsys, hstep⟩ := isTransitionSystem_ofSteps κ
  constructor
  · refine fun hX ↦ ⟨hX.adapted, fun n B hB ↦ ?_⟩
    simpa only [hstep] using hX.condProb n.le_succ hB
  · rintro ⟨hadapted, h⟩
    have hm (n : ℕ) : Measurable (X n) := (hadapted n).mono (𝓕.le n) le_rfl
    refine ⟨hadapted, hsys.isMarkovKernel, fun s t hst ↦ ?_⟩
    have := hsys.isMarkovKernel hst
    refine (condProb_ae_eq_iff_map_restrict (𝓕.le s) (hadapted s) (hm t) _).2 fun A hA ↦ ?_
    clear this
    induction t, hst using Nat.le_induction with
    | base => rw [hsys.refl, Measure.id_comp]
    | succ n hn ih =>
      rw [(condProb_ae_eq_iff_map_restrict (𝓕.le n) (hadapted n) (hm (n + 1)) (κ n)).1 (h n) A
        (𝓕.mono hn A hA), ih, Measure.comp_assoc, hsys.comp hn n.le_succ, hstep]

/-- [kallenberg2021], before Theorem 11.4, from the second layer to the third in discrete time: any
versions of the one-step kernels of a process generate an exact transition system for it. -/
theorem hasTransitionKernels_ofSteps_self {X : ℕ → Ω → S} {𝓕 : Filtration ℕ m}
    {μ : ℕ → ℕ → Kernel S S} (hX : HasTransitionKernels X 𝓕 μ P) :
    Kernel.IsTransitionSystem (Kernel.ofSteps fun n ↦ μ n (n + 1)) ∧
      HasTransitionKernels X 𝓕 (Kernel.ofSteps fun n ↦ μ n (n + 1)) P := by
  have (n : ℕ) : IsMarkovKernel (μ n (n + 1)) := hX.isMarkovKernel n.le_succ
  exact ⟨(isTransitionSystem_ofSteps fun n ↦ μ n (n + 1)).1,
    (hasTransitionKernels_ofSteps_iff fun n ↦ μ n (n + 1)).2
      ⟨hX.adapted, fun n _ hB ↦ hX.condProb n.le_succ hB⟩⟩

end Layers

/-! ### 11.1 -/

section Basic

variable {Ω ι S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι] [MeasurableSpace S] {X : ι → Ω → S} {𝓕 : Filtration ι m}

/-- [kallenberg2021], Lemma 11.1, for finitely many future times. -/
private theorem condIndepField_finset_future(hX : IsMarkovProcess X 𝓕 P) (t : ι) (J : Finset ι)
    (hJ : ∀ i ∈ J, t ≤ i) :
    CondIndepField (MeasurableSpace.comap (X t) inferInstance) (𝓕 t)
      (⨆ i ∈ J, MeasurableSpace.comap (X i) inferInstance) P := by
  have hle (i : ι) : MeasurableSpace.comap (X i) inferInstance ≤ 𝓕 i := (hX.adapted i).comap_le
  have hm (i : ι) : MeasurableSpace.comap (X i) inferInstance ≤ m := (hle i).trans (𝓕.le i)
  induction J using Finset.induction_on_max with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot]
    refine condIndepField_mono le_rfl bot_le (hX.condIndep (le_refl t))
  | insert a J ha ih =>
    have hJ' : ∀ i ∈ J, t ≤ i := fun i hi ↦ hJ i (Finset.mem_insert_of_mem hi)
    have hta : t ≤ a := hJ a (Finset.mem_insert_self a J)
    have hJm : ⨆ i ∈ J, MeasurableSpace.comap (X i) inferInstance ≤ m := iSup₂_le fun i _ ↦ hm i
    rw [Finset.iSup_insert, sup_comm]
    refine (condIndepField_sup_iff hJm (hm a) (hm t) (𝓕.le t)).2 ⟨ih hJ', ?_⟩
    -- the last time `b` before `a`, among `t` and the times of `J`
    obtain ⟨b, hb, hbmax⟩ := (insert t J).exists_max_image id ⟨t, Finset.mem_insert_self t J⟩
    simp only [id] at hbmax
    have htb : t ≤ b := hbmax t (Finset.mem_insert_self t J)
    have hba : b ≤ a := by
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact hta
      · exact (ha b hb).le
    refine condIndepField_of_between ?_ (sup_le ((hle t).trans (𝓕.mono htb)) ?_) (𝓕.mono htb)
      (𝓕.le b) (hm a) (hX.condIndep hba)
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · exact le_sup_left
      · exact (le_iSup₂ (f := fun i (_ : i ∈ J) ↦ MeasurableSpace.comap (X i) inferInstance)
          b hb).trans le_sup_right
    · exact iSup₂_le fun i hi ↦
        (hle i).trans (𝓕.mono (hbmax i (Finset.mem_insert_of_mem hi)))

/-- [kallenberg2021], Lemma 11.1, extended Markov property: `𝓕 t` and the whole future `X u`,
`u ≥ t`, are conditionally independent given `X t`. -/
theorem condIndepField_iSup_future (hX : IsMarkovProcess X 𝓕 P) (t : ι) :
    CondIndepField (MeasurableSpace.comap (X t) inferInstance) (𝓕 t)
      (⨆ v ≥ t, MeasurableSpace.comap (X v) inferInstance) P := by
  have hm (i : ι) : MeasurableSpace.comap (X i) inferInstance ≤ m :=
    (hX.adapted i).comap_le.trans (𝓕.le i)
  exact condIndepField_biSup_of_finset (I := {v | v ≥ t}) (hm t) (𝓕.le t) hm
    (le_iSup₂ (f := fun v (_ : v ∈ {v | v ≥ t}) ↦ MeasurableSpace.comap (X v) inferInstance)
      t (le_refl t))
    fun J hJ ↦ condIndepField_finset_future hX t J fun _ hi ↦ hJ hi

/-- [kallenberg2021], Lemma 11.1, footnote: on `ℕ` or `ℝ≥0`, `𝓕 t` and the shifted process `θ_t X`
are conditionally independent given `X t`. -/
theorem condIndepField_shiftPath {ι : Type*} [AddCommMonoid ι] [LinearOrder ι]
    [IsOrderedCancelAddMonoid ι] [CanonicallyOrderedAdd ι] {X : ι → Ω → S} {𝓕 : Filtration ι m}
    (hX : IsMarkovProcess X 𝓕 P) (t : ι) :
    CondIndepField (MeasurableSpace.comap (X t) inferInstance) (𝓕 t)
      (MeasurableSpace.comap (fun ω ↦ shiftPath t fun s ↦ X s ω) inferInstance) P := by
  refine condIndepField_mono le_rfl ?_ (condIndepField_iSup_future hX t)
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le fun s ↦ ?_
  exact le_iSup₂ (f := fun v (_ : v ≥ t) ↦ MeasurableSpace.comap (X v) inferInstance)
    (s + t) le_add_self

end Basic

end Kallenberg.Internal.Markov
