/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.Semimartingales.JointPast
-- `import all` for the private `condIndepField_of_le_eventuallyMeasurableSpace`, `exists_measurable_path`
import all Kallenberg.Internal.Semimartingales.JointPast
public import Kallenberg.Internal.Semimartingales.Pullback
public import Kallenberg.Internal.Semimartingales.PastFields
import Kallenberg.Measure.Localized
import Kallenberg.Internal.InfinitelyDivisible.LevyIto
import Kallenberg.Internal.Conditioning.ConditionalIndependence
import Kallenberg.Martingale.HittingTimes
import Kallenberg.Brownian.PathProperties
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.PointProcesses.PoissonIntegralChecks
import Kallenberg.Internal.PointProcesses.PoissonLaw
import Kallenberg.Internal.PointProcesses.Laws
import Kallenberg.BrownianCalculus.DefinitionChecks
import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
-- `import all` for the private `indep_completion`, `measurePreserving_completion`
import all Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
import Kallenberg.Internal.Exchangeability.ConditionalIndependenceCalculus
-- `import all` for the private `eventuallyMeasurableSpace_mono`, `comap_le_eventuallyMeasurableSpace_of_ae_eq`
import all Kallenberg.Internal.Exchangeability.ShellFieldProperties
-- `import all` for the private `timePast_mono`
import all Kallenberg.Internal.Semimartingales.BrownianClock
import Kallenberg.Internal.ErgodicTheory.BirkhoffPointwiseConvergence
import Kallenberg.Internal.FunctionalConvergence.EmbeddingBrownianPaths
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Auxiliary results: Realization for localized marks

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialConstruction`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.Semimartingales.CoxExtension

/-! ### The raw Cox measure coordinate -/

/-- The set of boundedly finite measures on `ℝ≥0 × S` with no mass at time `0`. -/
private def goodSet (S : Type*) [MeasurableSpace S] [Bornology S] : Set (Measure (ℝ≥0 × S)) :=
  {μ | μ.IsBoundedlyFinite ∧ μ ({0} ×ˢ (Set.univ : Set S)) = 0}

private lemma measurableSet_goodSet (S : Type*) [MeasurableSpace S] [Bornology S] [LocalizedSpace S] :
    MeasurableSet (goodSet S) := by
  have hA : MeasurableSet ({0} ×ˢ (Set.univ : Set S) : Set (ℝ≥0 × S)) :=
    (measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ
  have h0 : MeasurableSet {μ : Measure (ℝ≥0 × S) | μ ({0} ×ˢ (Set.univ : Set S)) = 0} :=
    (Measure.measurable_coe (α := ℝ≥0 × S) hA)
      (measurableSet_singleton (0 : ℝ≥0∞))
  exact BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.inter h0

/-- Replace a measure on `ℝ≥0 × S` by `0` if it is not boundedly finite or has mass at time `0`. -/
private noncomputable def goodMeasure {S : Type*} [MeasurableSpace S] [Bornology S]
    (μ : Measure (ℝ≥0 × S)) : Measure (ℝ≥0 × S) := by
  classical
  exact if μ ∈ goodSet S then μ else 0

private lemma goodMeasure_mem {S : Type*} [MeasurableSpace S] [Bornology S]
    (μ : Measure (ℝ≥0 × S)) : goodMeasure μ ∈ goodSet S := by
  classical
  unfold goodMeasure
  split_ifs with h
  · exact h
  · exact ⟨inferInstance, by simp⟩

private lemma goodMeasure_isBoundedlyFinite {S : Type*} [MeasurableSpace S] [Bornology S]
    (μ : Measure (ℝ≥0 × S)) : (goodMeasure μ).IsBoundedlyFinite :=
  (goodMeasure_mem μ).1

private lemma goodMeasure_singleton_zero {S : Type*} [MeasurableSpace S] [Bornology S]
    (μ : Measure (ℝ≥0 × S)) : goodMeasure μ ({0} ×ˢ (Set.univ : Set S)) = 0 :=
  (goodMeasure_mem μ).2

private lemma goodMeasure_eq_self {S : Type*} [MeasurableSpace S] [Bornology S]
    {μ : Measure (ℝ≥0 × S)} (hμ : μ ∈ goodSet S) : goodMeasure μ = μ := by
  classical
  unfold goodMeasure
  simp [hμ]

private lemma measurable_goodMeasure {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S] :
    Measurable (goodMeasure (S := S)) := by
  classical
  exact Measurable.ite (measurableSet_goodSet S) measurable_id measurable_const

/-! ### Almost everywhere properties of the Poisson coordinate -/

private lemma ae_mem_goodSet_poissonKernel {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {μ : Measure (ℝ≥0 × S)} (hμ : μ.IsBoundedlyFinite)
    (hμ0 : μ ({0} ×ˢ (Set.univ : Set S)) = 0) :
    ∀ᵐ ν ∂poissonKernel (ℝ≥0 × S) μ, ν ∈ goodSet S := by
  have hκ : IsPoissonKernel (poissonKernel (ℝ≥0 × S)) :=
    (Kallenberg.isPoissonKernel_poissonKernel (S := ℝ≥0 × S)).1
  have hproc : IsPoissonProcess (fun ν : Measure (ℝ≥0 × S) => ν) μ
      (poissonKernel (ℝ≥0 × S) μ) := hκ.isPoissonProcess μ hμ
  have hfin : ∀ᵐ ν ∂poissonKernel (ℝ≥0 × S) μ, ν.IsBoundedlyFinite :=
    Kallenberg.ae_isBoundedlyFinite_of_isPoissonProcess hproc
  have hA : MeasurableSet ({0} ×ˢ (Set.univ : Set S) : Set (ℝ≥0 × S)) :=
    (measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ
  have hlin : ∫⁻ ν, ν ({0} ×ˢ (Set.univ : Set S)) ∂poissonKernel (ℝ≥0 × S) μ =
      μ ({0} ×ˢ (Set.univ : Set S)) :=
    Kallenberg.Internal.PointProcesses.lintegral_apply_of_isPoissonProcess hproc hA
  rw [hμ0] at hlin
  have hmeas : Measurable fun ν : Measure (ℝ≥0 × S) => ν ({0} ×ˢ (Set.univ : Set S)) :=
    Measure.measurable_coe hA
  have hzero : ∀ᵐ ν ∂poissonKernel (ℝ≥0 × S) μ, ν ({0} ×ˢ (Set.univ : Set S)) = 0 :=
    (lintegral_eq_zero_iff hmeas).1 hlin
  filter_upwards [hfin, hzero] with ν h1 h2
  exact ⟨h1, h2⟩

private lemma ae_goodMeasure_eq_snd_compProd {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {η : Ω → Measure (ℝ≥0 × S)}
    (hη : IsMarkedRandomMeasure η) :
    ∀ᵐ z ∂(P ⊗ₘ (poissonKernel (ℝ≥0 × S)).comap η hη.measurable), goodMeasure z.2 = z.2 := by
  have hset : MeasurableSet {z : Ω × Measure (ℝ≥0 × S) | z.2 ∈ goodSet S} :=
    (measurableSet_goodSet S).preimage measurable_snd
  have hκmarkov : IsMarkovKernel (poissonKernel (ℝ≥0 × S)) :=
    (Kallenberg.isPoissonKernel_poissonKernel (S := ℝ≥0 × S)).1.isMarkovKernel
  have hKmarkov : IsMarkovKernel ((poissonKernel (ℝ≥0 × S)).comap η hη.measurable) := by
    infer_instance
  have hae : ∀ᵐ z ∂(P ⊗ₘ (poissonKernel (ℝ≥0 × S)).comap η hη.measurable), z.2 ∈ goodSet S := by
    rw [Measure.ae_compProd_iff hset]
    filter_upwards with ω
    exact ae_mem_goodSet_poissonKernel (hη.isBoundedlyFinite ω) (hη.measure_zero ω)
  filter_upwards [hae] with z hz
  exact goodMeasure_eq_self hz

/-- An event of the augmentation of a pull-back filtration is almost surely equal to an event of the
pull-back at the same time. -/
private lemma exists_ae_eq_of_augmentation {Ω Ωraw : Type*} [MeasurableSpace Ωraw] {m : MeasurableSpace Ω} {P : Measure Ωraw}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {π : Ωraw → Ω}
    (hπ : Measurable π) (hsurj : Function.Surjective π) {t : ℝ≥0}
    {A : Set (NullMeasurableSpace Ωraw P)}
    (hA : MeasurableSet[(𝓕.comap π hπ).augmentation P t] A) :
    ∃ B : Set (NullMeasurableSpace Ωraw P),
      MeasurableSet[MeasurableSpace.comap (fun z : NullMeasurableSpace Ωraw P => π z) (𝓕 t)] B ∧
        A =ᵐ[P] B := by
  obtain ⟨B, hB, hAB⟩ := ((Kallenberg.augmentation_eq (𝓕.comap π hπ) P t).1 A).1 hA
  have hrc : (𝓕.comap π hπ).IsRightContinuous :=
    Kallenberg.Internal.BrownianCalculus.isRightContinuous_comap hπ hsurj
  have hBt_raw : MeasurableSet[𝓕.comap π hπ t] B := by
    rw [← hrc.eq, Filtration.rightCont_eq]
    simp only [MeasurableSpace.measurableSet_iInf]
    intro u hu
    exact hB u hu
  refine ⟨B, ?_, hAB⟩
  exact hBt_raw

/-- Conditional expectations agree when every event of the second σ-field equals almost surely an
event of the first. -/
private lemma condExp_eq_of_ae_eq_sigma {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m0 m1 : MeasurableSpace Ω} (h0 : m0 ≤ m) (h1 : m1 ≤ m) (hle : m0 ≤ m1)
    (hae : ∀ A, MeasurableSet[m1] A → ∃ B, MeasurableSet[m0] B ∧ A =ᵐ[P] B)
    {f : Ω → ℝ} (hf : Integrable f P) :
    P[f | m1] =ᵐ[P] P[f | m0] := by
  have : IsFiniteMeasure (P.trim h1) := isFiniteMeasure_trim h1
  refine (ae_eq_condExp_of_forall_setIntegral_eq h1 hf (fun s _ _ => integrable_condExp.integrableOn)
    (fun s hs _ => ?_) (stronglyMeasurable_condExp.mono hle).aestronglyMeasurable).symm
  obtain ⟨B, hB, hsB⟩ := hae s hs
  rw [setIntegral_congr_set hsB, setIntegral_congr_set hsB]
  exact setIntegral_condExp h0 hf hB

private lemma indep_of_le_eventuallyMeasurableSpace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A B A' B' : MeasurableSpace Ω} (h : Indep A B P)
    (hA : A' ≤ @eventuallyMeasurableSpace Ω A (ae P) inferInstance)
    (hB : B' ≤ @eventuallyMeasurableSpace Ω B (ae P) inferInstance) :
    Indep A' B' P := by
  rw [Indep_iff] at h ⊢
  intro s t hs ht
  obtain ⟨s₀, hs₀, hss₀⟩ := hA s hs
  obtain ⟨t₀, ht₀, htt₀⟩ := hB t ht
  have h1 : P (s ∩ t) = P (s₀ ∩ t₀) := measure_congr (ae_eq_set_inter hss₀ htt₀)
  have h2 : P s = P s₀ := measure_congr hss₀
  have h3 : P t = P t₀ := measure_congr htt₀
  rw [h1, h s₀ t₀ hs₀ ht₀, ← h2, ← h3]

/-- Under a composition product with the Poisson kernel pulled back along `η`, the Poisson
coordinate is conditionally independent of the original space given `η`. -/
private lemma condIndepField_compProd_poissonKernel {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {η : Ω → Measure (ℝ≥0 × S)} (hη : IsMarkedRandomMeasure η) :
    CondIndepField
      (MeasurableSpace.comap (fun u : Ω × Measure (ℝ≥0 × S) => η u.1) inferInstance)
      (MeasurableSpace.comap (fun u : Ω × Measure (ℝ≥0 × S) => goodMeasure u.2) inferInstance)
      (MeasurableSpace.comap (Prod.fst : Ω × Measure (ℝ≥0 × S) → Ω) (⨆ t, 𝓕 t))
      (P ⊗ₘ (poissonKernel (ℝ≥0 × S)).comap η hη.measurable) := by
  let T := ℝ≥0 × S
  let κ : Kernel (Measure T) (Measure T) := poissonKernel T
  have hκmarkov : IsMarkovKernel κ :=
    (Kallenberg.isPoissonKernel_poissonKernel (S := T)).1.isMarkovKernel
  let K : Kernel Ω (Measure T) := κ.comap η hη.measurable
  have hKmarkov : IsMarkovKernel K := by infer_instance
  let P₁ : Measure (Ω × Measure T) := P ⊗ₘ K
  have hP₁ : IsProbabilityMeasure P₁ := inferInstance
  let η₁ : Ω × Measure T → Measure T := fun u => η u.1
  let ζ₁ : Ω × Measure T → Measure T := fun u => goodMeasure u.2
  have hη₁_meas : Measurable η₁ := hη.measurable.comp measurable_fst
  have hζ₁_meas : Measurable ζ₁ :=
    (measurable_goodMeasure (S := S)).comp measurable_snd
  have hfst_meas : Measurable (Prod.fst : Ω × Measure T → Ω) := measurable_fst
  have hfst_mp : MeasurePreserving (Prod.fst : Ω × Measure T → Ω) P₁ P :=
    ⟨measurable_fst, Measure.fst_compProd P K⟩
  have hη₁_le : MeasurableSpace.comap η₁ inferInstance ≤ (inferInstance : MeasurableSpace (Ω × Measure T)) :=
    hη₁_meas.comap_le
  have hζ₁_le : MeasurableSpace.comap ζ₁ inferInstance ≤ (inferInstance : MeasurableSpace (Ω × Measure T)) :=
    hζ₁_meas.comap_le
  have h𝓗_le : MeasurableSpace.comap (Prod.fst : Ω × Measure T → Ω) (⨆ t, 𝓕 t) ≤
      (inferInstance : MeasurableSpace (Ω × Measure T)) :=
    (MeasurableSpace.comap_mono (iSup_le 𝓕.le)).trans (measurable_iff_comap_le.1 hfst_meas)
  have hζ₁_ae : ∀ᵐ u ∂P₁, ζ₁ u = u.2 := by
    simpa [ζ₁, P₁, K, T] using CoxExtension.ae_goodMeasure_eq_snd_compProd hη
  refine (Kallenberg.Internal.Conditioning.condIndepField_iff_condExp_sup_ae_eq hζ₁_le hη₁_le h𝓗_le).2 ?_
  intro H hH
  obtain ⟨H₀, hH₀_meas, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hH
  have hH₀_meas_m : MeasurableSet H₀ := (iSup_le 𝓕.le) H₀ hH₀_meas
  let f₁ : Ω × Measure T → ℝ := (Prod.fst ⁻¹' H₀).indicator (fun _ => (1 : ℝ))
  let g₀ : Ω → ℝ := P[H₀.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap η inferInstance]
  let g : Ω × Measure T → ℝ := fun u => g₀ u.1
  have hf₁_meas : MeasurableSet (Prod.fst ⁻¹' H₀ : Set (Ω × Measure T)) := hfst_meas hH₀_meas_m
  have hg₀_int : Integrable g₀ P := integrable_condExp
  have hg_int : Integrable g P₁ := by
    simpa [g, Function.comp_def] using hfst_mp.integrable_comp_of_integrable hg₀_int
  have hf₁_int : Integrable f₁ P₁ := Kallenberg.Internal.Conditioning.integrable_indicator_one hf₁_meas
  have hleft : P₁[f₁ | MeasurableSpace.comap η₁ inferInstance] =ᵐ[P₁] g := by
    have h := Kallenberg.Internal.ErgodicTheory.condExp_comp_measurePreserving
      (P := P) (P' := P₁) (π := (Prod.fst : Ω × Measure T → Ω))
      hη.measurable.comap_le hfst_mp (f := H₀.indicator (fun _ => (1 : ℝ)))
      (Kallenberg.Internal.Conditioning.integrable_indicator_one hH₀_meas_m)
    have hind : (H₀.indicator (fun _ => (1 : ℝ))) ∘ (Prod.fst : Ω × Measure T → Ω) =
        (Prod.fst ⁻¹' H₀).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : x.1 ∈ H₀ <;> simp [Set.indicator, Set.mem_preimage, hx]
    rw [hind] at h
    simpa [g, g₀, η₁, Function.comp_def, MeasurableSpace.comap_comp] using h
  have hright : P₁[f₁ | MeasurableSpace.comap ζ₁ inferInstance ⊔
      MeasurableSpace.comap η₁ inferInstance] =ᵐ[P₁] g := by
    have hle : MeasurableSpace.comap ζ₁ inferInstance ⊔ MeasurableSpace.comap η₁ inferInstance ≤
        (inferInstance : MeasurableSpace (Ω × Measure T)) := sup_le hζ₁_le hη₁_le
    have hgm : AEStronglyMeasurable[MeasurableSpace.comap ζ₁ inferInstance ⊔
        MeasurableSpace.comap η₁ inferInstance] g P₁ := by
      obtain ⟨ψ, hψ, hψ_eq⟩ :=
        Kallenberg.Internal.Conditioning.exists_measurable_comp_of_stronglyMeasurable_comap
          (η := η) (f := g₀) stronglyMeasurable_condExp
      have hg_meas : Measurable[MeasurableSpace.comap η₁ inferInstance] g := by
        have hcomp : g = ψ ∘ η₁ := by
          funext u
          dsimp [g, η₁, Function.comp_def]
          exact congrFun hψ_eq u.1
        rw [hcomp]
        exact hψ.comp (comap_measurable η₁)
      have hstr : StronglyMeasurable[MeasurableSpace.comap ζ₁ inferInstance ⊔
          MeasurableSpace.comap η₁ inferInstance] g :=
        StronglyMeasurable.mono (m' := MeasurableSpace.comap η₁ inferInstance)
          (m := MeasurableSpace.comap ζ₁ inferInstance ⊔ MeasurableSpace.comap η₁ inferInstance)
          hg_meas.stronglyMeasurable le_sup_right
      exact hstr.aestronglyMeasurable
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle hf₁_int (fun s _ _ => hg_int.integrableOn)
      (fun s hs _ => ?_) hgm).symm
    refine Kallenberg.Internal.Conditioning.setIntegral_eq_of_forall_inter hζ₁_le hη₁_le hg_int hf₁_int ?_ hs
    intro F G hF hG
    obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hF
    obtain ⟨A, hA, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hG
    rw [Set.inter_comm]
    let A' : Set Ω := η ⁻¹' A
    have hA'_m : MeasurableSet A' := hη.measurable hA
    have hG_ae : ζ₁ ⁻¹' B =ᵐ[P₁] (Prod.snd : Ω × Measure T → Measure T) ⁻¹' B := by
      filter_upwards [hζ₁_ae] with u hu
      simp only [Set.mem_preimage]
      rw [hu]
    have hF_eq : η₁ ⁻¹' A = (Prod.fst : Ω × Measure T → Ω) ⁻¹' A' := rfl
    have hG0 : (Prod.fst : Ω × Measure T → Ω) ⁻¹' A' ∩
        (Prod.snd : Ω × Measure T → Measure T) ⁻¹' B = A' ×ˢ B := by
      ext ⟨ω, μ⟩; simp [A']
    have hset_ae : η₁ ⁻¹' A ∩ ζ₁ ⁻¹' B =ᵐ[P₁] A' ×ˢ B := by
      rw [hF_eq]
      have h := ae_eq_set_inter (ae_eq_refl ((Prod.fst : Ω × Measure T → Ω) ⁻¹' A')) hG_ae
      refine (show (Prod.fst : Ω × Measure T → Ω) ⁻¹' A' ∩ ζ₁ ⁻¹' B =ᵐ[P₁]
          (Prod.fst : Ω × Measure T → Ω) ⁻¹' A' ∩
            (Prod.snd : Ω × Measure T → Measure T) ⁻¹' B from h).trans ?_
      rw [hG0]
    have hInt1 : IntegrableOn g (A' ×ˢ B) P₁ := hg_int.integrableOn
    have hInt2 : IntegrableOn f₁ (A' ×ˢ B) P₁ := hf₁_int.integrableOn
    -- LHS
    let φ : Ω → ℝ := fun ω => (κ (η ω) B).toReal
    have hφ_meas : Measurable φ :=
      ((κ.measurable_coe hB).comp hη.measurable).ennreal_toReal
    have hφ_str : StronglyMeasurable[MeasurableSpace.comap η inferInstance] φ :=
      (((κ.measurable_coe hB).ennreal_toReal).comp (comap_measurable η)).stronglyMeasurable
    have hφ_int : Integrable φ P := by
      refine Integrable.of_bound hφ_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact measureReal_le_one
    have hφH0_int : Integrable (φ * H₀.indicator (fun _ => (1 : ℝ))) P := by
      refine Integrable.of_bound ((hφ_meas.mul (measurable_const.indicator hH₀_meas_m))).aestronglyMeasurable 1 ?_
      filter_upwards with ω
      change |φ ω * (H₀.indicator (fun _ => (1 : ℝ))) ω| ≤ 1
      rw [abs_mul]
      have h1 : |φ ω| ≤ 1 := by
        rw [abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ (κ (η ω) B).toReal), ← measureReal_def]
        exact measureReal_le_one
      have h2 : |(H₀.indicator (fun _ => (1 : ℝ))) ω| ≤ 1 := by
        by_cases hω : ω ∈ H₀ <;> simp [Set.indicator, hω]
      calc |φ ω| * |(H₀.indicator (fun _ => (1 : ℝ))) ω|
          ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hcond_mul : P[φ * H₀.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap η inferInstance] =ᵐ[P]
        φ * g₀ :=
      condExp_mul_of_stronglyMeasurable_left hφ_str hφH0_int (Kallenberg.Internal.Conditioning.integrable_indicator_one hH₀_meas_m)
    have hA'_η : MeasurableSet[MeasurableSpace.comap η inferInstance] A' :=
      MeasurableSpace.measurableSet_comap.2 ⟨A, hA, rfl⟩
    have hLHS1 : ∫ u in A' ×ˢ B, g u ∂P₁ = ∫ ω in A', g₀ ω * φ ω ∂P := by
      rw [show (∫ u in A' ×ˢ B, g u ∂P₁) = ∫ u in A' ×ˢ B, g u ∂(P ⊗ₘ K) from rfl]
      rw [Measure.setIntegral_compProd hA'_m hB hInt1]
      refine setIntegral_congr_fun hA'_m fun ω _ => ?_
      have hinner : ∫ μ in B, g (ω, μ) ∂K ω = g₀ ω * (K ω B).toReal := by
        have : (fun μ : Measure T => g (ω, μ)) = fun _ => g₀ ω := by funext μ; rfl
        rw [this, setIntegral_const, smul_eq_mul, measureReal_def, mul_comm]
      rw [hinner]
      rfl
    have hRHS1 : ∫ u in A' ×ˢ B, f₁ u ∂P₁ = ∫ ω in A' ∩ H₀, φ ω ∂P := by
      have hrect : A' ×ˢ B ∩ (Prod.fst ⁻¹' H₀ : Set (Ω × Measure T)) = (A' ∩ H₀) ×ˢ B := by
        ext ⟨ω, μ⟩; simp [and_left_comm, and_comm]
      have hf1_eq : ∫ u in A' ×ˢ B, f₁ u ∂P₁ =
          ∫ u in (A' ∩ H₀) ×ˢ B, (1 : ℝ) ∂P₁ := by
        dsimp [f₁]
        rw [setIntegral_indicator hf₁_meas]
        rw [hrect]
      rw [hf1_eq]
      have hInt3 : IntegrableOn (fun _ : Ω × Measure T => (1 : ℝ)) ((A' ∩ H₀) ×ˢ B) P₁ :=
        (integrable_const (1 : ℝ)).integrableOn
      rw [show (∫ u in (A' ∩ H₀) ×ˢ B, (1 : ℝ) ∂P₁) =
          ∫ u in (A' ∩ H₀) ×ˢ B, (1 : ℝ) ∂(P ⊗ₘ K) from rfl]
      rw [Measure.setIntegral_compProd (hA'_m.inter hH₀_meas_m) hB hInt3]
      refine setIntegral_congr_fun (hA'_m.inter hH₀_meas_m) fun ω _ => ?_
      have hinner : ∫ μ in B, (1 : ℝ) ∂K ω = φ ω := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
        rfl
      rw [hinner]
    have hmain : ∫ ω in A', g₀ ω * φ ω ∂P = ∫ ω in A' ∩ H₀, φ ω ∂P := by
      have h1 : ∫ ω in A', g₀ ω * φ ω ∂P = ∫ ω in A', φ ω * g₀ ω ∂P :=
        setIntegral_congr_fun hA'_m fun ω _ => mul_comm _ _
      have h2 : ∫ ω in A', φ ω * g₀ ω ∂P =
          ∫ ω in A', (P[φ * H₀.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap η inferInstance]) ω ∂P := by
        refine setIntegral_congr_ae hA'_m ?_
        filter_upwards [hcond_mul] with ω hω _
        exact hω.symm
      have h3 : ∫ ω in A', (P[φ * H₀.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap η inferInstance]) ω ∂P =
          ∫ ω in A', φ ω * (H₀.indicator (fun _ => (1 : ℝ))) ω ∂P :=
        setIntegral_condExp hη.measurable.comap_le hφH0_int hA'_η
      have h4 : ∫ ω in A', φ ω * (H₀.indicator (fun _ => (1 : ℝ))) ω ∂P =
          ∫ ω in A' ∩ H₀, φ ω ∂P := by
        have hfun : (fun ω => φ ω * (H₀.indicator (fun _ => (1 : ℝ))) ω) = H₀.indicator φ := by
          funext ω; by_cases hω : ω ∈ H₀ <;> simp [Set.indicator, hω]
        rw [hfun, setIntegral_indicator hH₀_meas_m]
      exact h1.trans (h2.trans (h3.trans h4))
    have htotal1 : ∫ u in η₁ ⁻¹' A ∩ ζ₁ ⁻¹' B, g u ∂P₁ = ∫ u in A' ×ˢ B, g u ∂P₁ := by
      rw [setIntegral_congr_set hset_ae]
    have htotal2 : ∫ u in η₁ ⁻¹' A ∩ ζ₁ ⁻¹' B, f₁ u ∂P₁ = ∫ u in A' ×ˢ B, f₁ u ∂P₁ := by
      rw [setIntegral_congr_set hset_ae]
    rw [htotal1, htotal2, hLHS1, hRHS1, hmain]
  exact hright.trans hleft.symm

private lemma timePast_le {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    {ζ : Ω → Measure (ℝ≥0 × S)} (hζ : Measurable ζ) (t : ℝ≥0) :
    timePast ζ t ≤ m := by
  have hmeasR : Measurable fun ν : Measure (ℝ≥0 × S) =>
      ν.restrict (Set.Iic t ×ˢ (Set.univ : Set S)) :=
    Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ)
  exact measurable_iff_comap_le.1 (hmeasR.comp hζ)

/-- The filtration generated by `𝓕`, the past of `ζ` and the past of `N`. -/
private lemma measurable_eventually_of_ae_eq {Ω β : Type*} {m : MeasurableSpace Ω} {mβ : MeasurableSpace β}
    {P : Measure Ω} {f : NullMeasurableSpace Ω P → β} {g : Ω → β}
    (hg : @Measurable Ω β m mβ g) (hfg : f =ᵐ[P] g) :
    @Measurable (NullMeasurableSpace Ω P) β inferInstance mβ f := by
  intro s hs
  exact ⟨g ⁻¹' s, hg hs, hfg.preimage s⟩

private noncomputable def rawJointFiltration {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    (𝓕 : Filtration ℝ≥0 m) (ζ : Ω → Measure (ℝ≥0 × S)) (N : ℝ≥0 → Ω → ℝ)
    (hζ : Measurable ζ) (hN : ∀ t, Measurable (N t)) : Filtration ℝ≥0 m where
  seq t := jointPast 𝓕 ζ N t
  mono' s t hst := by
    refine sup_le (sup_le ((𝓕.mono hst).trans (le_sup_left.trans le_sup_left))
      ((BrownianClock.timePast_mono ζ hst).trans (le_sup_right.trans le_sup_left))) ?_
    refine le_trans ?_ le_sup_right
    refine iSup_le fun u => iSup_le fun hu => ?_
    exact le_iSup₂_of_le (f := fun s (_ : s ≤ t) => MeasurableSpace.comap (N s) inferInstance)
      u (le_trans hu hst) le_rfl
  le' t := by
    refine sup_le (sup_le (𝓕.le t) (timePast_le hζ t)) ?_
    refine iSup_le fun s => iSup_le fun _ => ?_
    exact (hN s).comap_le

end Kallenberg.Internal.Semimartingales.CoxExtension

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.Semimartingales.CoxExtension

/-- [kallenberg2021], Lemma 16.21: on a standard extension of `(Ω, 𝓕, P)`, there exist a Cox process
`ζ` directed by `η`, a Brownian motion `B`, and a right-continuous complete filtration `𝓖` which is
a standard extension of `𝓕` and in which `M`, `ξ`, `ζ` and `B ∘ V` satisfy
`IsCoxBrownianConstruction`. -/
theorem exists_isCoxBrownianConstruction {Ω : Type u} {S : Type v} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {M V : ℝ≥0 → Ω → ℝ} {ξ η : Ω → Measure (ℝ≥0 × S)} (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsCovariation 𝓕 P M M V)
    (hη : IsCompensatorMeasure 𝓕 P ξ η) (hη0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, η ω ({t} ×ˢ Set.univ) = 0) :
    ∃ (Ω' : Type (max u v)) (m' : MeasurableSpace Ω') (P' : Measure Ω') (𝓕' 𝓖 : Filtration ℝ≥0 m') (π : Ω' → Ω)
      (ζ : Ω' → Measure (ℝ≥0 × S)) (B : ℝ≥0 → Ω' → ℝ), IsProbabilityMeasure P' ∧ IsStandardExtensionBy 𝓕 P 𝓕' P' π ∧
        IsStandardExtensionBy 𝓕 P 𝓖 P' π ∧
        IsCoxBrownianConstruction 𝓕' 𝓖 P' (fun t ω ↦ M t (π ω)) (fun t ω ↦ V t (π ω)) (fun ω ↦ ξ (π ω)) (fun ω ↦ η (π ω)) ζ B := by
  classical
  -- an auxiliary Brownian motion on a factor of universe `0`
  obtain ⟨E, mE, ν, W, hν, hWm, hW0, hWstat, hWind, hWlaw, hWhold⟩ := Kallenberg.exists_brownianMotion
  have : IsProbabilityMeasure ν := hν
  have hWb : IsBrownianReal W ν :=
    Kallenberg.isBrownianReal_iff.2 ⟨ae_of_all _ hW0, hWstat, hWind, hWlaw, hWhold⟩
  have hE : Nonempty E := MeasureTheory.nonempty_of_isProbabilityMeasure ν
  -- the raw product: `P ⊗ₘ poissonKernel ∘ η`, then a Brownian path
  let κ : Kernel (Measure (ℝ≥0 × S)) (Measure (ℝ≥0 × S)) := poissonKernel (ℝ≥0 × S)
  have hκ : IsPoissonKernel κ := (Kallenberg.isPoissonKernel_poissonKernel (S := ℝ≥0 × S)).1
  have : IsMarkovKernel κ := hκ.isMarkovKernel
  let hηm : IsMarkedRandomMeasure η := hη.isMarkedRandomMeasure
  let K : Kernel Ω (Measure (ℝ≥0 × S)) := κ.comap η hηm.measurable
  have : IsMarkovKernel K := inferInstance
  let Ω₁ : Type (max u v) := Ω × Measure (ℝ≥0 × S)
  let P₁ : Measure Ω₁ := P ⊗ₘ K
  have : IsProbabilityMeasure P₁ := inferInstance
  let P_raw : Measure (Ω₁ × E) := P₁.prod ν
  have : IsProbabilityMeasure P_raw := inferInstance
  let π_raw : Ω₁ × E → Ω := fun z => z.1.1
  have hπ_raw_meas : Measurable π_raw := measurable_fst.comp measurable_fst
  have hπ_raw_surj : Function.Surjective π_raw := by
    intro ω
    obtain ⟨e⟩ := hE
    exact ⟨((ω, 0), e), rfl⟩
  have hπ_raw_mp : MeasurePreserving π_raw P_raw P := by
    have h1 : MeasurePreserving (fun u : Ω₁ => u.1) P₁ P :=
      ⟨measurable_fst, Measure.fst_compProd P K⟩
    have h2 : MeasurePreserving (fun z : Ω₁ × E => z.1) P_raw P₁ := measurePreserving_fst
    exact h1.comp h2
  -- the completed space
  let Ω' : Type (max u v) := NullMeasurableSpace (Ω₁ × E) P_raw
  let P' : Measure Ω' := P_raw.completion
  have : IsProbabilityMeasure P' := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P_raw
  let π : Ω' → Ω := fun z => π_raw z
  let σ : Ω' → E := fun z => (show Ω₁ × E from z).2
  let ρ : Ω' → Ω₁ := fun z => (show Ω₁ × E from z).1
  have hπmp : MeasurePreserving π P' P := Kallenberg.Internal.BrownianCalculus.measurePreserving_completion hπ_raw_mp
  have hπsurj : Function.Surjective π := hπ_raw_surj
  -- the pulled filtrations and the augmentation
  let 𝓕_raw : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω₁ × E)) :=
    𝓕.comap π_raw hπ_raw_meas
  have h𝓕_raw_rc : 𝓕_raw.IsRightContinuous :=
    Kallenberg.Internal.BrownianCalculus.isRightContinuous_comap hπ_raw_meas hπ_raw_surj
  let 𝓕₀ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω') := 𝓕.comap π hπmp.measurable
  let 𝓕' : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω') := 𝓕_raw.augmentation P_raw
  have h𝓕'rc : 𝓕'.IsRightContinuous := (Kallenberg.augmentation_isLeast 𝓕_raw P_raw).1.1
  have h𝓕'comp : 𝓕'.IsCompleteFor P' := (Kallenberg.augmentation_isLeast 𝓕_raw P_raw).1.2.1
  have h𝓕_raw_le_aug : ∀ t A, MeasurableSet[𝓕_raw t] A → MeasurableSet[𝓕' t] A :=
    (Kallenberg.augmentation_isLeast 𝓕_raw P_raw).1.2.2
  have h𝓕₀_le_𝓕' : ∀ t, 𝓕₀ t ≤ 𝓕' t := by
    intro t
    change 𝓕_raw t ≤ 𝓕_raw.augmentation P_raw t
    exact h𝓕_raw_le_aug t
  have h𝓕₀_std : IsStandardExtension 𝓕₀ 𝓕' P' := by
    refine (Kallenberg.Internal.BrownianCalculus.isStandardExtension_iff_condExp h𝓕₀_le_𝓕').2 ?_
    intro ξ _ hξint t
    have h0le : 𝓕₀ t ≤ (inferInstance : MeasurableSpace Ω') := 𝓕₀.le t
    have h1le : 𝓕' t ≤ (inferInstance : MeasurableSpace Ω') := 𝓕'.le t
    have hae : ∀ A, MeasurableSet[𝓕' t] A → ∃ B, MeasurableSet[𝓕₀ t] B ∧ A =ᵐ[P'] B := by
      intro A hA
      obtain ⟨B, hB, hAB⟩ :=
        CoxExtension.exists_ae_eq_of_augmentation (𝓕 := 𝓕) (π := π_raw) hπ_raw_meas hπ_raw_surj (t := t) hA
      exact ⟨B, hB, hAB⟩
    exact condExp_eq_of_ae_eq_sigma h0le h1le (h𝓕₀_le_𝓕' t) hae hξint
  have h𝓕'std : IsStandardExtensionBy 𝓕 P 𝓕' P' π :=
    { measurePreserving := hπmp
      surjective := hπsurj
      isRightContinuous := h𝓕'rc
      isCompleteFor := h𝓕'comp
      isStandardExtension := h𝓕₀_std }
  -- the Cox coordinate and the Brownian motion
  let ζ : Ω' → Measure (ℝ≥0 × S) := fun z => goodMeasure (ρ z).2
  let η' : Ω' → Measure (ℝ≥0 × S) := fun z => η (π z)
  let B : ℝ≥0 → Ω' → ℝ := fun t z => W t (σ z)
  have hζ_ae : ∀ᵐ z ∂P', ζ z = (ρ z).2 := by
    have h1 : ∀ᵐ u ∂P₁, goodMeasure u.2 = u.2 := CoxExtension.ae_goodMeasure_eq_snd_compProd hηm
    have h2 : ∀ᵐ z ∂P_raw, goodMeasure (ρ z).2 = (ρ z).2 :=
      (measurePreserving_fst (μ := P₁) (ν := ν)).quasiMeasurePreserving.ae h1
    exact h2
  have hζ_meas_raw : @Measurable (Ω₁ × E) (Measure (ℝ≥0 × S)) inferInstance _ (fun z => goodMeasure z.1.2) :=
    (measurable_goodMeasure (S := S)).comp (measurable_snd.comp measurable_fst)
  have hζ_meas : Measurable ζ := hζ_meas_raw.mono le_eventuallyMeasurableSpace le_rfl
  have hη'_meas : Measurable η' := hηm.measurable.comp hπmp.measurable
  have hζ_marked : IsMarkedRandomMeasure ζ :=
    { measurable := hζ_meas
      measure_zero := fun z => goodMeasure_singleton_zero (z.1.2)
      isBoundedlyFinite := fun z => goodMeasure_isBoundedlyFinite (z.1.2) }
  have hη'_random : IsRandomMeasure η' P' :=
    { measurable := hη'_meas
      ae_isBoundedlyFinite := ae_of_all _ fun z => hηm.isBoundedlyFinite (π z) }
  have hζ_cond : HasCondDistrib ζ η' κ P' := by
    let η_raw : Ω₁ × E → Measure (ℝ≥0 × S) := fun z => η z.1.1
    let ζ_raw : Ω₁ × E → Measure (ℝ≥0 × S) := fun z => goodMeasure z.1.2
    have hmap_eta : P_raw.map η_raw = P.map η := by
      have hcompη : η_raw = η ∘ π_raw := rfl
      rw [hcompη, ← Measure.map_map hηm.measurable hπ_raw_meas, hπ_raw_mp.map_eq]
    have hmap_pairs : P_raw.map (fun z : Ω₁ × E => (η_raw z, ζ_raw z)) = (P_raw.map η_raw) ⊗ₘ κ := by
      have hζ_ae_still : (fun z : Ω₁ × E => (η_raw z, ζ_raw z)) =ᵐ[P_raw]
          (fun z : Ω₁ × E => (η z.1.1, z.1.2)) := by
        filter_upwards [hζ_ae] with z hz
        exact congrArg (fun μ => (η_raw z, μ)) hz
      rw [Measure.map_congr hζ_ae_still]
      have hcomp : (fun z : Ω₁ × E => (η z.1.1, z.1.2)) =
          (Prod.map η id) ∘ (Prod.fst : Ω₁ × E → Ω₁) := rfl
      rw [hcomp, ← Measure.map_map (hηm.measurable.prodMap measurable_id) measurable_fst,
        measurePreserving_fst.map_eq, hmap_eta]
      exact Kallenberg.Internal.PointProcesses.map_compProd_comap (P := P) (κ := κ) hηm.measurable
    have hpair_meas_raw : Measurable fun z : Ω₁ × E => (η_raw z, ζ_raw z) :=
      (hηm.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_goodMeasure (S := S)).comp (measurable_snd.comp measurable_fst))
    have hη_raw_meas : Measurable η_raw := hηm.measurable.comp (measurable_fst.comp measurable_fst)
    have hf_meas : Measurable fun z : Ω' => (η' z, ζ z) := hη'_meas.prodMk hζ_meas
    refine ⟨hf_meas.aemeasurable, ?_⟩
    have hstep1 : P'.map (fun z : Ω' => (η' z, ζ z)) =
        P_raw.map (fun z : Ω₁ × E => (η_raw z, ζ_raw z)) :=
      Kallenberg.Internal.BrownianCalculus.map_completion_eq P_raw hpair_meas_raw.aemeasurable
    have hstep2 : P'.map η' = P_raw.map η_raw :=
      Kallenberg.Internal.BrownianCalculus.map_completion_eq P_raw hη_raw_meas.aemeasurable
    rw [hstep1, hmap_pairs, hstep2]
  have hζ_cox : IsCoxProcess ζ η' P' := ⟨hη'_random, hζ_meas, hζ_cond⟩
  -- a measurable continuous version of the Brownian path
  obtain ⟨Wc, hWcm, hWc_eq⟩ :=
    JointPast.exists_measurable_path (P := ν) (B := W) (fun t => (hWm t).aemeasurable) hWb.cont
  have hWc_real : IsBrownianReal (fun t (e : E) => Wc e t) ν :=
    ⟨hWb.toIsPreBrownianReal.congr fun t => hWc_eq.mono fun e he => he t,
      ae_of_all _ fun e => (Wc e).continuous⟩
  have hBc_raw : IsBrownianReal (fun t (z : Ω₁ × E) => Wc z.2 t) P_raw := by
    have hmap_snd : P_raw.map (Prod.snd : Ω₁ × E → E) = ν :=
      (measurePreserving_snd (μ := P₁) (ν := ν)).map_eq
    have hiff := Kallenberg.Internal.FunctionalConvergence.isBrownianReal_map_iff (P := P_raw)
      (W := (Prod.snd : Ω₁ × E → E)) measurable_snd (B := fun t (e : E) => Wc e t)
      (fun t => (ContinuousMap.measurable_eval t).comp hWcm)
      (fun e => (Wc e).continuous)
    rw [hmap_snd] at hiff
    exact hiff.1 hWc_real
  have hBc_compl : IsBrownianReal (fun t (z : Ω') => Wc z.2 t) P' :=
    Kallenberg.Internal.BrownianCalculus.isBrownianReal_completion hBc_raw
  have hσ_mp : MeasurePreserving σ P' ν :=
    Kallenberg.Internal.BrownianCalculus.measurePreserving_completion
      (measurePreserving_snd (μ := P₁) (ν := ν))
  have hB_eq_Bc : ∀ᵐ z ∂P', ∀ t : ℝ≥0, B t z = Wc (σ z) t :=
    hσ_mp.quasiMeasurePreserving.ae hWc_eq
  have hB_real : IsBrownianReal B P' := by
    refine ⟨hBc_compl.toIsPreBrownianReal.congr fun t => ?_, ?_⟩
    · filter_upwards [hB_eq_Bc] with z hz
      exact (hz t).symm
    · filter_upwards [hB_eq_Bc] with z hz
      rw [show (fun t : ℝ≥0 => B t z) = fun t => Wc (σ z) t from funext hz]
      exact (Wc (σ z)).continuous
  have hpi_path_meas : Measurable fun w : C(ℝ≥0, ℝ) => fun t : ℝ≥0 => w t :=
    measurable_pi_iff.2 fun t => ContinuousMap.measurable_eval t
  have hBpath_le_sigma : MeasurableSpace.comap (fun z (t : ℝ≥0) => B t z) inferInstance ≤
      @eventuallyMeasurableSpace Ω' (MeasurableSpace.comap (Prod.snd : Ω₁ × E → E) inferInstance) (ae P') inferInstance := by
    have hfg : (fun z (t : ℝ≥0) => B t z) =ᵐ[P'] (fun z (t : ℝ≥0) => Wc (Prod.snd z) t) := by
      filter_upwards [hB_eq_Bc] with z hz
      funext t
      exact hz t
    refine (Kallenberg.Internal.Exchangeability.comap_le_eventuallyMeasurableSpace_of_ae_eq hfg.symm).trans ?_
    refine Kallenberg.Internal.Exchangeability.eventuallyMeasurableSpace_mono ?_
    have h1 : MeasurableSpace.comap (fun z (t : ℝ≥0) => Wc (Prod.snd z) t) inferInstance ≤
        MeasurableSpace.comap (fun z : Ω₁ × E => Wc (Prod.snd z)) inferInstance := by
      have hcomp : (fun z (t : ℝ≥0) => Wc (Prod.snd z) t) =
          (fun w : C(ℝ≥0, ℝ) => fun t : ℝ≥0 => w t) ∘ (fun z : Ω₁ × E => Wc (Prod.snd z)) := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.1 hpi_path_meas)
    have h2 : MeasurableSpace.comap (fun z : Ω₁ × E => Wc (Prod.snd z)) inferInstance ≤
        MeasurableSpace.comap (Prod.snd : Ω₁ × E → E) inferInstance := by
      have hcomp : (fun z : Ω₁ × E => Wc (Prod.snd z)) = Wc ∘ Prod.snd := rfl
      rw [hcomp, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_iff_comap_le.1 hWcm)
    exact h1.trans h2
  -- conditional independence of the Cox coordinate and the original space given `η`
  have hcond_Ω₁ : CondIndepField
      (MeasurableSpace.comap (fun u : Ω × Measure (ℝ≥0 × S) => η u.1) inferInstance)
      (MeasurableSpace.comap (fun u : Ω × Measure (ℝ≥0 × S) => goodMeasure u.2) inferInstance)
      (MeasurableSpace.comap (Prod.fst : Ω × Measure (ℝ≥0 × S) → Ω) (⨆ t, 𝓕 t)) P₁ :=
    CoxExtension.condIndepField_compProd_poissonKernel hηm
  have hcond_raw : CondIndepField
      (MeasurableSpace.comap (fun z : Ω₁ × E => η z.1.1) inferInstance)
      (MeasurableSpace.comap (fun z : Ω₁ × E => goodMeasure z.1.2) inferInstance)
      (MeasurableSpace.comap π_raw (⨆ t, 𝓕 t)) P_raw := by
    have hη₁_meas : Measurable fun u : Ω₁ => η u.1 := hηm.measurable.comp measurable_fst
    have hζ₁_meas : Measurable fun u : Ω₁ => goodMeasure u.2 :=
      (measurable_goodMeasure (S := S)).comp measurable_snd
    have h𝓗₁_le : MeasurableSpace.comap (Prod.fst : Ω₁ → Ω) (⨆ t, 𝓕 t) ≤
        (inferInstance : MeasurableSpace Ω₁) :=
      (MeasurableSpace.comap_mono (iSup_le 𝓕.le)).trans (measurable_iff_comap_le.1 measurable_fst)
    have h := Kallenberg.Internal.Exchangeability.condIndepField_comap_of_measurePreserving
      (P := P₁) (P' := P_raw) (π := (Prod.fst : Ω₁ × E → Ω₁))
      (measurePreserving_fst (μ := P₁) (ν := ν))
      hη₁_meas.comap_le hζ₁_meas.comap_le h𝓗₁_le hcond_Ω₁
    simpa only [MeasurableSpace.comap_comp, Function.comp_def, π_raw] using h
  have hm_raw : (inferInstance : MeasurableSpace (Ω₁ × E)) ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace (Ω₁ × E) P_raw)) :=
    le_eventuallyMeasurableSpace
  have hid_mp : @MeasurePreserving (NullMeasurableSpace (Ω₁ × E) P_raw) (Ω₁ × E)
      (inferInstance : MeasurableSpace (NullMeasurableSpace (Ω₁ × E) P_raw))
      (inferInstance : MeasurableSpace (Ω₁ × E)) id P_raw.completion P_raw :=
    ⟨measurable_id'' hm_raw,
      (Kallenberg.Internal.BrownianCalculus.map_completion_eq P_raw aemeasurable_id).trans Measure.map_id⟩
  have hcond_P' : CondIndepField
      (MeasurableSpace.comap η' inferInstance)
      (MeasurableSpace.comap ζ inferInstance)
      (MeasurableSpace.comap π_raw (⨆ t, 𝓕 t)) P' := by
    have hη_raw_meas : Measurable fun z : Ω₁ × E => η z.1.1 :=
      hηm.measurable.comp (measurable_fst.comp measurable_fst)
    have hζ_raw_meas : Measurable fun z : Ω₁ × E => goodMeasure z.1.2 :=
      (measurable_goodMeasure (S := S)).comp (measurable_snd.comp measurable_fst)
    have h𝓗_raw_le : MeasurableSpace.comap π_raw (⨆ t, 𝓕 t) ≤
        (inferInstance : MeasurableSpace (Ω₁ × E)) :=
      (MeasurableSpace.comap_mono (iSup_le 𝓕.le)).trans (measurable_iff_comap_le.1 hπ_raw_meas)
    have h := Kallenberg.Internal.Exchangeability.condIndepField_comap_of_measurePreserving
      (P := P_raw) (P' := P_raw.completion) (π := @id (NullMeasurableSpace (Ω₁ × E) P_raw))
      hid_mp hη_raw_meas.comap_le hζ_raw_meas.comap_le h𝓗_raw_le hcond_raw
    have h2 (𝓜 : MeasurableSpace (Ω₁ × E)) :
        @MeasurableSpace.comap (@NullMeasurableSpace (Ω₁ × E) Prod.instMeasurableSpace P_raw)
          (Ω₁ × E) id 𝓜 = 𝓜 :=
      @MeasurableSpace.comap_id (Ω₁ × E) 𝓜
    rw [h2, h2, h2] at h
    exact h
  have h𝓕'_le_eventually : ∀ t, 𝓕' t ≤
      @eventuallyMeasurableSpace Ω' (MeasurableSpace.comap π_raw (⨆ t, 𝓕 t)) (ae P') inferInstance := by
    intro t A hA
    obtain ⟨B, hB, hAB⟩ :=
      CoxExtension.exists_ae_eq_of_augmentation (𝓕 := 𝓕) (π := π_raw) hπ_raw_meas hπ_raw_surj (t := t) hA
    have hbase_le : MeasurableSpace.comap (fun z : Ω' => π z) (𝓕 t) ≤
        MeasurableSpace.comap π_raw (⨆ t, 𝓕 t) :=
      MeasurableSpace.comap_mono (le_iSup (fun s => (𝓕 s : MeasurableSpace Ω)) t)
    exact ⟨B, hbase_le B hB, hAB⟩
  have hcond_indep_swap : CondIndepField (MeasurableSpace.comap η' inferInstance)
      (MeasurableSpace.comap π_raw (⨆ t, 𝓕 t)) (MeasurableSpace.comap ζ inferInstance) P' :=
    Kallenberg.Internal.Conditioning.condIndepField_comm.1 hcond_P'
  have hcond_join_swap : CondIndepField (MeasurableSpace.comap η' inferInstance)
      (⨆ t, 𝓕' t) (MeasurableSpace.comap ζ inferInstance) P' :=
    JointPast.condIndepField_of_le_eventuallyMeasurableSpace hcond_indep_swap
      (iSup_le h𝓕'_le_eventually)
  have hcondIndep : CondIndepField (MeasurableSpace.comap η' inferInstance)
      (MeasurableSpace.comap ζ inferInstance) (⨆ t, 𝓕' t) P' :=
    Kallenberg.Internal.Conditioning.condIndepField_comm.1 hcond_join_swap
  -- independence of the Brownian motion from everything else
  have hbase_indep_raw : Indep (MeasurableSpace.comap (Prod.fst : Ω₁ × E → Ω₁) inferInstance)
      (MeasurableSpace.comap (Prod.snd : Ω₁ × E → E) inferInstance) P_raw :=
    (IndepFun_iff_Indep _ _ _).1 (indepFun_prod (X := id) (Y := id) measurable_id measurable_id)
  have hbase_indep : Indep (MeasurableSpace.comap (Prod.snd : Ω₁ × E → E) inferInstance)
      (MeasurableSpace.comap (Prod.fst : Ω₁ × E → Ω₁) inferInstance) P' := by
    have h := Kallenberg.Internal.BrownianCalculus.indep_completion hbase_indep_raw
    exact h.symm
  have hζ_comap_le : MeasurableSpace.comap ζ inferInstance ≤
      MeasurableSpace.comap (Prod.fst : Ω₁ × E → Ω₁) inferInstance := by
    change MeasurableSpace.comap (fun z : Ω₁ × E => goodMeasure (Prod.fst z).2) inferInstance ≤
      MeasurableSpace.comap (Prod.fst : Ω₁ × E → Ω₁) inferInstance
    have hf : Measurable fun u : Ω₁ => goodMeasure u.2 :=
      (measurable_goodMeasure (S := S)).comp measurable_snd
    have hcomp : (fun z : Ω₁ × E => goodMeasure (Prod.fst z).2) =
        (fun u : Ω₁ => goodMeasure u.2) ∘ (Prod.fst : Ω₁ × E → Ω₁) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_iff_comap_le.1 hf)
  have h𝓗base_le_ρ : MeasurableSpace.comap π_raw (⨆ t, 𝓕 t) ≤
      MeasurableSpace.comap (Prod.fst : Ω₁ × E → Ω₁) inferInstance := by
    have hcomp : π_raw = (Prod.fst : Ω₁ → Ω) ∘ (Prod.fst : Ω₁ × E → Ω₁) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      ((MeasurableSpace.comap_mono (iSup_le 𝓕.le)).trans (measurable_iff_comap_le.1 measurable_fst))
  have hjoin_le_ρ : (⨆ t, 𝓕' t) ≤
      @eventuallyMeasurableSpace Ω' (MeasurableSpace.comap (Prod.fst : Ω₁ × E → Ω₁) inferInstance)
        (ae P') inferInstance := by
    refine iSup_le fun t => ?_
    exact (h𝓕'_le_eventually t).trans (Kallenberg.Internal.Exchangeability.eventuallyMeasurableSpace_mono h𝓗base_le_ρ)
  have hB'_le_ρ : (MeasurableSpace.comap ζ inferInstance ⊔ ⨆ t, 𝓕' t) ≤
      @eventuallyMeasurableSpace Ω' (MeasurableSpace.comap (Prod.fst : Ω₁ × E → Ω₁) inferInstance)
        (ae P') inferInstance :=
    sup_le (hζ_comap_le.trans (le_eventuallyMeasurableSpace
      (m := MeasurableSpace.comap (Prod.fst : Ω₁ × E → Ω₁) inferInstance) (l := ae P'))) hjoin_le_ρ
  have hind : Indep (MeasurableSpace.comap (fun z (t : ℝ≥0) => B t z) inferInstance)
      (MeasurableSpace.comap ζ inferInstance ⊔ ⨆ t, 𝓕' t) P' :=
    CoxExtension.indep_of_le_eventuallyMeasurableSpace hbase_indep hBpath_le_sigma hB'_le_ρ
  -- the pulled-back clock and the joint-past filtration
  let V' : ℝ≥0 → Ω' → ℝ := fun t z => V t (π z)
  let N : ℝ≥0 → Ω' → ℝ := clockedProcess B V'
  have hV_adapted : StronglyAdapted 𝓕 V :=
    Kallenberg.stronglyAdapted_of_isCovariation hM.stronglyAdapted hM.stronglyAdapted hV
  have hV_raw_meas : ∀ s : ℝ≥0, Measurable fun z : Ω₁ × E => V s z.1.1 := fun s =>
    ((hV_adapted s).measurable.mono (𝓕.le s) le_rfl).comp (measurable_fst.comp measurable_fst)
  have hNhat_raw (s : ℝ≥0) : Measurable fun z : Ω₁ × E =>
      Wc z.2 ((V s z.1.1).toNNReal) :=
    Kallenberg.Internal.FunctionalConvergence.measurable_eval_path
      (hWcm.comp measurable_snd) (hV_raw_meas s).real_toNNReal
  have hN_eq_Nhat (s : ℝ≥0) : clockedProcess B V' s =ᵐ[P'] fun z : Ω₁ × E =>
      Wc z.2 ((V s z.1.1).toNNReal) := by
    filter_upwards [hB_eq_Bc] with z hz
    have := hz ((V' s z).toNNReal)
    simpa [clockedProcess, V', B, σ, π, π_raw] using this
  have hN_meas (s : ℝ≥0) : Measurable (clockedProcess B V' s) :=
    CoxExtension.measurable_eventually_of_ae_eq (P := P_raw) (m := inferInstance)
      (mβ := inferInstance) (f := clockedProcess B V' s)
      (g := fun z : Ω₁ × E => Wc z.2 ((V s z.1.1).toNNReal))
      (hNhat_raw s) (hN_eq_Nhat s)
  let 𝓙raw : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω') :=
    CoxExtension.rawJointFiltration 𝓕' ζ N hζ_meas hN_meas
  let 𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω') := 𝓙raw.rightCont
  have h𝓖rc : 𝓖.IsRightContinuous := inferInstance
  have h𝓕'_le_J : ∀ t : ℝ≥0, 𝓕' t ≤ 𝓙raw t := fun _ => le_sup_left.trans le_sup_left
  have hle_raw : ∀ t : ℝ≥0, 𝓙raw t ≤ 𝓖 t := Filtration.le_rightCont 𝓙raw
  have h𝓖comp : 𝓖.IsCompleteFor P' :=
    { isComplete := inferInstance
      measurableSet_of_null := fun t A hA =>
        hle_raw t A (h𝓕'_le_J t A (h𝓕'comp.measurableSet_of_null t A hA)) }
  have hrightCont_eq : ∀ s : ℝ≥0, 𝓖 s = ⨅ u > s, 𝓙raw u := fun s =>
    Filtration.rightCont_eq 𝓙raw s
  have hjointPast_le : ∀ t : ℝ≥0, jointPast 𝓕' ζ N t ≤ 𝓖 t := fun t => hle_raw t
  have hle_jointPast : ∀ s t : ℝ≥0, s < t → 𝓖 s ≤ jointPast 𝓕' ζ N t := by
    intro s t hst
    rw [hrightCont_eq s]
    exact iInf₂_le_of_le t hst le_rfl
  have hM_pull := Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_comp_of_isStandardExtensionBy
    (M := M) (N := M) (V := M) (C := V) (J := M) h𝓕 h𝓕'std hM hM
  have hξ'_comp : IsCompensatorMeasure 𝓕' P' (fun ω => ξ (π ω)) (fun ω => η (π ω)) :=
    Pullback.marks h𝓕'std hη
  have hη0' : ∀ᵐ z ∂P', ∀ t : ℝ≥0, η (π z) ({t} ×ˢ Set.univ) = 0 :=
    hπmp.quasiMeasurePreserving.ae hη0
  have hCox : IsCoxBrownianConstruction 𝓕' 𝓖 P' (fun t ω => M t (π ω)) (fun t ω => V t (π ω))
      (fun ω => ξ (π ω)) (fun ω => η (π ω)) ζ B :=
    { isContinuousLocalMartingale := hM_pull.1
      isCovariation := hM_pull.2.1 hV
      isCompensatorMeasure := hξ'_comp
      measure_singleton_prod := hη0'
      isCoxProcess := hζ_cox
      isMarkedRandomMeasure := hζ_marked
      condIndepField := hcondIndep
      isBrownianReal := hB_real
      indep := hind
      jointPast_le := hjointPast_le
      le_jointPast := hle_jointPast }
  have hstd'_G : IsStandardExtension 𝓕' 𝓖 P' :=
    JointPast.extension hCox
  have hle₀_G : ∀ t, 𝓕₀ t ≤ 𝓖 t := fun t =>
    (h𝓕₀_le_𝓕' t).trans (hstd'_G.le t)
  have hstd₀_G : IsStandardExtension 𝓕₀ 𝓖 P' := by
    refine (Kallenberg.Internal.BrownianCalculus.isStandardExtension_iff_condExp hle₀_G).2 ?_
    intro ξ hξ hξint t
    have hξ' : StronglyMeasurable[⨆ s, 𝓕' s] ξ :=
      hξ.mono (iSup_mono fun s => h𝓕₀_le_𝓕' s)
    have h1 := (Kallenberg.Internal.BrownianCalculus.isStandardExtension_iff_condExp
      (𝓕 := 𝓕') (𝓖 := 𝓖) hstd'_G.le).1 hstd'_G ξ hξ' hξint t
    have h2 := (Kallenberg.Internal.BrownianCalculus.isStandardExtension_iff_condExp
      (𝓕 := 𝓕₀) (𝓖 := 𝓕') h𝓕₀_le_𝓕').1 h𝓕₀_std ξ hξ hξint t
    exact h1.trans h2
  have h𝓖std : IsStandardExtensionBy 𝓕 P 𝓖 P' π :=
    { measurePreserving := hπmp
      surjective := hπsurj
      isRightContinuous := h𝓖rc
      isCompleteFor := h𝓖comp
      isStandardExtension := hstd₀_G }
  exact ⟨Ω', inferInstance, P', 𝓕', 𝓖, π, ζ, B, inferInstance, h𝓕'std, h𝓖std, hCox⟩
end Kallenberg.Internal.Semimartingales
