/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Conditioning.ConditionalExpectation
public import Kallenberg.Markov.Definitions
public import Kallenberg.Markov.PathSpaceDefinitions
public import Kallenberg.Internal.Markov.MarkovProperty
public import Kallenberg.Internal.Markov.PathLaws
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner

/-! # Auxiliary results ([kallenberg2021], 11.9, 11.10)

Lemmas for the proofs of the statements of `Kallenberg.Markov.StrongMarkov`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.Conditioning
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Markov

/-! ### The definition at a finite time -/

/-- At a finite random time `τ`, `HasStrongMarkovAt` says `P(θ_τ X ∈ A | 𝓖) = P_{X_τ}(A)` a.s. -/
private theorem hasStrongMarkovAt_coe_iff {Ω ι S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    [Add ι] {X : ι → Ω → S} {Q : Kernel S (ι → S)} {P : Measure Ω} {𝓖 : MeasurableSpace Ω}
    (τ : Ω → ι) :
    HasStrongMarkovAt X Q (fun ω ↦ (τ ω : WithTop ι)) 𝓖 P ↔
      ∀ A, MeasurableSet A →
        P⟦(fun ω ↦ shiftPath (τ ω) fun s ↦ X s ω) ⁻¹' A | 𝓖⟧ =ᵐ[P]
          fun ω ↦ (Q (X (τ ω) ω)).real A := by
  have hset (A : Set (ι → S)) :
      {ω | shiftPath (τ ω) (fun s ↦ X s ω) ∈ A ∧ (τ ω : WithTop ι) ≠ ⊤} =
        (fun ω ↦ shiftPath (τ ω) fun s ↦ X s ω) ⁻¹' A := by
    ext ω
    simp
  constructor
  · intro h A hA
    have h1 := h τ hA fun _ _ ↦ rfl
    rw [hset] at h1
    exact h1.mono fun ω hω ↦ hω WithTop.coe_ne_top
  · intro h σ A hA hσ
    obtain rfl : σ = τ := funext fun ω ↦ (WithTop.coe_injective (hσ ω WithTop.coe_ne_top)).symm
    rw [hset]
    exact (h A hA).mono fun ω hω _ ↦ hω

/-- At a fixed time `t`, `HasStrongMarkovAt` is the Markov property `P(θ_t X ∈ A | 𝓖) = P_{X_t}(A)`
a.s. -/
theorem hasStrongMarkovAt_const_iff {Ω ι S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] [Add ι]
    {X : ι → Ω → S} {Q : Kernel S (ι → S)} {P : Measure Ω} {𝓖 : MeasurableSpace Ω} (t : ι) :
    HasStrongMarkovAt X Q (fun _ ↦ (t : WithTop ι)) 𝓖 P ↔
      ∀ A, MeasurableSet A →
        P⟦(fun ω ↦ shiftPath t fun s ↦ X s ω) ⁻¹' A | 𝓖⟧ =ᵐ[P] fun ω ↦ (Q (X t ω)).real A :=
  hasStrongMarkovAt_coe_iff fun _ ↦ t

/-! ### Optional times with countably many values -/

section CountableRange

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [LinearOrder ι]
  {𝓕 : Filtration ι m} {τ : Ω → WithTop ι}

/-- On `{τ = t}` the σ-fields `𝓕_τ` and `𝓕 t` have the same traces. -/
private theorem measurableSet_eq_inter_iff (hτ : IsStoppingTime 𝓕 τ) (t : ι) (B : Set Ω) :
    MeasurableSet[hτ.ambientSpace] ({ω | τ ω = t} ∩ B) ↔
      MeasurableSet[𝓕 t] ({ω | τ ω = t} ∩ B) := by
  constructor
  · intro h
    have he : {ω | τ ω = t} ∩ B ∩ {ω | τ ω ≤ t} = {ω | τ ω = t} ∩ B :=
      Set.inter_eq_left.2 fun ω hω ↦ le_of_eq hω.1
    exact he ▸ h.2 t
  · intro h
    refine ⟨𝓕.le t _ h, fun s ↦ ?_⟩
    by_cases hts : t ≤ s
    · have he : {ω | τ ω = t} ∩ B ∩ {ω | τ ω ≤ s} = {ω | τ ω = t} ∩ B :=
        Set.inter_eq_left.2 fun ω hω ↦ (le_of_eq hω.1).trans (WithTop.coe_le_coe.2 hts)
      rw [he]
      exact 𝓕.mono hts _ h
    · convert @MeasurableSet.empty Ω (𝓕 s) using 1
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro ⟨h1, -⟩ h2
      rw [h1] at h2
      exact hts (WithTop.coe_le_coe.1 h2)

/-- The event `{τ = t}` belongs to `𝓕_τ`. -/
private theorem measurableSet_ambientSpace_eq (hτ : IsStoppingTime 𝓕 τ)
    (hcount : (Set.range τ).Countable) (t : ι) : MeasurableSet[hτ.ambientSpace] {ω | τ ω = t} := by
  have h := (measurableSet_eq_inter_iff hτ t Set.univ).2
    (by simpa using hτ.measurableSet_eq_of_countable_range hcount t)
  simpa using h

omit [LinearOrder ι] in
/-- The finite values of `τ` form a countable set. -/
private theorem countable_finite_values (hcount : (Set.range τ).Countable) :
    {t : ι | (t : WithTop ι) ∈ Set.range τ}.Countable :=
  hcount.preimage WithTop.coe_injective

omit [LinearOrder ι] in
/-- The part of an event in `{τ < ∞}` is the union of its parts in the events `{τ = t}`. -/
private theorem inter_ne_top_eq_biUnion (B : Set Ω) (C : ι → Set Ω)
    (h : ∀ (t : ι) ω, τ ω = t → (ω ∈ B ↔ ω ∈ C t)) :
    {ω | ω ∈ B ∧ τ ω ≠ ⊤} = ⋃ t ∈ {t : ι | (t : WithTop ι) ∈ Set.range τ}, {ω | τ ω = t} ∩ C t := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
  constructor
  · rintro ⟨hB, hω⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hω
    exact ⟨t, ⟨ω, ht.symm⟩, ht.symm, (h t ω ht.symm).1 hB⟩
  · rintro ⟨t, -, ht, hC⟩
    exact ⟨(h t ω ht).2 hC, ht ▸ WithTop.coe_ne_top⟩

omit [LinearOrder ι] in
/-- A property holds a.s. on `{τ < ∞}` if it holds a.s. on each event `{τ = t}`. -/
private theorem ae_ne_top_of_forall_eq (hcount : (Set.range τ).Countable) {p : Ω → Prop}
    (h : ∀ t : ι, ∀ᵐ ω ∂P, τ ω = t → p ω) : ∀ᵐ ω ∂P, τ ω ≠ ⊤ → p ω := by
  filter_upwards [(ae_ball_iff (countable_finite_values hcount)).2 fun t _ ↦ h t] with ω hω hne
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
  exact hω t ⟨ω, ht.symm⟩ ht.symm

end CountableRange

/-- [kallenberg2021], after Proposition 11.9: for an optional time `τ` with countably many values,
the event `{τ < ∞}` belongs to `𝓕_τ`, and two integrable variables equal on `{τ < ∞}` have the same
conditional expectation given `𝓕_τ` there. So the values chosen where `τ = ∞` play no role in 11.9.
-/
theorem condExp_ambientSpace_ae_eq_of_eq_on_ne_top {Ω ι : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [LinearOrder ι] {𝓕 : Filtration ι m} {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) (hcount : (Set.range τ).Countable) :
    MeasurableSet[hτ.ambientSpace] {ω | τ ω ≠ ⊤} ∧
      ∀ ξ η : Ω → ℝ, Integrable ξ P → Integrable η P → (∀ᵐ ω ∂P, τ ω ≠ ⊤ → ξ ω = η ω) →
        ∀ᵐ ω ∂P, τ ω ≠ ⊤ → (P[ξ | hτ.ambientSpace]) ω = (P[η | hτ.ambientSpace]) ω := by
  have hle : hτ.ambientSpace ≤ m := fun _ hA ↦ hA.1
  have hT : MeasurableSet[hτ.ambientSpace] {ω | τ ω ≠ ⊤} := by
    have h := inter_ne_top_eq_biUnion (τ := τ) Set.univ (fun _ ↦ Set.univ) fun _ _ _ ↦ Iff.rfl
    simp only [Set.mem_univ, true_and, Set.inter_univ] at h
    rw [h]
    exact MeasurableSet.biUnion (countable_finite_values hcount) fun t _ ↦
      measurableSet_ambientSpace_eq hτ hcount t
  refine ⟨hT, fun ξ η hξ hη h ↦ ?_⟩
  exact ae_imp_of_ae_restrict (condExp_ae_eq_restrict_of_eq_on hle hle hξ hη hT hT
    (fun _ ↦ Iff.rfl) ((ae_restrict_iff' (hle _ hT)).2 h))

/-! ### From events to functions -/

/-- [kallenberg2021], Proposition 11.9: the strong Markov property for events gives it for functions
of the shifted path, bounded or with values in `[0, ∞]`: `E(ξ(θ_τ X) | 𝓖) = E_{X_τ} ξ` a.s. on
`{τ < ∞}`. The events `{θ_τ X ∈ A, τ < ∞}` are assumed measurable. -/
theorem HasStrongMarkovAt_condExp_ae_eq {Ω ι S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    [Add ι] {X : ι → Ω → S} {Q : Kernel S (ι → S)} [IsMarkovKernel Q] {τ : Ω → WithTop ι}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m)
    (hX : HasStrongMarkovAt X Q τ 𝓖 P) {σ : Ω → ι} (hσ : ∀ ω, τ ω ≠ ⊤ → τ ω = σ ω)
    (hθ : ∀ A, MeasurableSet A →
      MeasurableSet[m] {ω | shiftPath (σ ω) (fun t ↦ X t ω) ∈ A ∧ τ ω ≠ ⊤}) :
    (∀ ξ : (ι → S) → ℝ, Measurable ξ → (∃ C, ∀ x, |ξ x| ≤ C) → ∀ᵐ ω ∂P, τ ω ≠ ⊤ →
      (P[{ω | τ ω ≠ ⊤}.indicator fun ω ↦ ξ (shiftPath (σ ω) fun t ↦ X t ω) | 𝓖]) ω =
        ∫ y, ξ y ∂Q (X (σ ω) ω)) ∧
    ∀ ξ : (ι → S) → ℝ≥0∞, Measurable ξ → ∀ᵐ ω ∂P, τ ω ≠ ⊤ →
      (P⁻[{ω | τ ω ≠ ⊤}.indicator fun ω ↦ ξ (shiftPath (σ ω) fun t ↦ X t ω) | 𝓖]) ω =
        ∫⁻ y, ξ y ∂Q (X (σ ω) ω) := by
  have hT : MeasurableSet[m] {ω | τ ω ≠ ⊤} := by
    have h := hθ Set.univ MeasurableSet.univ
    simp only [Set.mem_univ, true_and] at h
    exact h
  -- measurability of `ξ(θ_τ X)` on `{τ < ∞}`
  have hmeas {ξ : (ι → S) → ℝ≥0∞} (hξ : Measurable ξ) :
      Measurable[m] ({ω | τ ω ≠ ⊤}.indicator fun ω ↦ ξ (shiftPath (σ ω) fun t ↦ X t ω)) := by
    intro B hB
    by_cases h0 : (0 : ℝ≥0∞) ∈ B
    · convert (hθ _ (hξ hB)).union hT.compl using 1
      ext ω
      by_cases h1 : τ ω = ⊤ <;> simp [h1, h0]
    · convert hθ _ (hξ hB) using 1
      ext ω
      by_cases h1 : τ ω = ⊤ <;> simp [h1, h0]
  -- the formula for functions with values in `[0, ∞]`
  have hL : ∀ ξ : (ι → S) → ℝ≥0∞, Measurable ξ → ∀ᵐ ω ∂P, τ ω ≠ ⊤ →
      (P⁻[{ω | τ ω ≠ ⊤}.indicator fun ω ↦ ξ (shiftPath (σ ω) fun t ↦ X t ω) | 𝓖]) ω =
        ∫⁻ y, ξ y ∂Q (X (σ ω) ω) := by
    intro ξ hξ
    refine Measurable.ennreal_induction (motive := fun ξ : (ι → S) → ℝ≥0∞ ↦ ∀ᵐ ω ∂P, τ ω ≠ ⊤ →
      (P⁻[{ω | τ ω ≠ ⊤}.indicator fun ω ↦ ξ (shiftPath (σ ω) fun t ↦ X t ω) | 𝓖]) ω =
        ∫⁻ y, ξ y ∂Q (X (σ ω) ω)) (fun c A hA ↦ ?_) (fun f g _ hf hg hf' hg' ↦ ?_)
      (fun f hf hmono h ↦ ?_) hξ
    · have hB := hθ A hA
      have h1 : ({ω | τ ω ≠ ⊤}.indicator fun ω ↦
          A.indicator (fun _ ↦ c) (shiftPath (σ ω) fun t ↦ X t ω)) =
          c • fun ω ↦ ENNReal.ofReal
            ({ω | shiftPath (σ ω) (fun t ↦ X t ω) ∈ A ∧ τ ω ≠ ⊤}.indicator (fun _ ↦ (1 : ℝ)) ω) := by
        ext ω
        by_cases h1 : τ ω = ⊤ <;> by_cases h2 : shiftPath (σ ω) (fun t ↦ X t ω) ∈ A <;>
          simp [h1, h2]
      have hint : Integrable ({ω | shiftPath (σ ω) (fun t ↦ X t ω) ∈ A ∧ τ ω ≠ ⊤}.indicator
          (fun _ ↦ (1 : ℝ))) P := integrable_indicator_one hB
      rw [h1]
      filter_upwards [hX σ hA hσ, condLExp_smul (mΩ := 𝓖) _ hint.aemeasurable.ennreal_ofReal c,
        condLExp_ofReal 𝓖 hint (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)]
        with ω h2 h3 h4 hω
      rw [h3, Pi.smul_apply, h4, h2 hω, lintegral_indicator_const hA, smul_eq_mul,
        ofReal_measureReal]
    · have h1 : ({ω | τ ω ≠ ⊤}.indicator fun ω ↦ (f + g) (shiftPath (σ ω) fun t ↦ X t ω)) =
          ({ω | τ ω ≠ ⊤}.indicator fun ω ↦ f (shiftPath (σ ω) fun t ↦ X t ω)) +
            {ω | τ ω ≠ ⊤}.indicator fun ω ↦ g (shiftPath (σ ω) fun t ↦ X t ω) :=
        Set.indicator_add _ _ _
      rw [h1]
      filter_upwards [hf', hg', condLExp_add_left (mΩ := 𝓖) (P := P)
        ({ω | τ ω ≠ ⊤}.indicator fun ω ↦ g (shiftPath (σ ω) fun t ↦ X t ω))
        (hmeas hf).aemeasurable] with ω h2 h3 h4 hω
      rw [h4, Pi.add_apply, h2 hω, h3 hω]
      exact (lintegral_add_left hf _).symm
    · have h1 : ({ω | τ ω ≠ ⊤}.indicator fun ω ↦ ⨆ n, f n (shiftPath (σ ω) fun t ↦ X t ω)) =
          fun ω ↦ ⨆ n, ({ω | τ ω ≠ ⊤}.indicator fun ω ↦ f n (shiftPath (σ ω) fun t ↦ X t ω)) ω := by
        ext ω
        by_cases h1 : τ ω = ⊤ <;> simp [h1]
      rw [h1]
      filter_upwards [ae_all_iff.2 h, (condLExp_iSup_of_monotone (P := P) h𝓖
        (fun n ↦ (hmeas (hf n)).aemeasurable) (ae_of_all _ fun ω i j hij ↦
          Set.indicator_le_indicator (hmono hij _))).2] with ω h2 h3 hω
      rw [h3, lintegral_iSup hf hmono]
      exact iSup_congr fun n ↦ h2 n hω
  refine ⟨fun ξ hξ ⟨C, hC⟩ ↦ ?_, hL⟩
  -- bounded functions: apply the formula to `ξ + C` and to the constant `1`
  have hpos (x : ι → S) : 0 ≤ ξ x + C := by linarith [neg_le_of_abs_le (hC x)]
  have hf : Measurable fun x ↦ ENNReal.ofReal (ξ x + C) := (hξ.add_const C).ennreal_ofReal
  have hfC (x : ι → S) : ENNReal.ofReal (ξ x + C) ≤ ENNReal.ofReal (C + C) :=
    ENNReal.ofReal_le_ofReal (by linarith [le_of_abs_le (hC x)])
  have hfin : ∫⁻ ω, ({ω | τ ω ≠ ⊤}.indicator fun ω ↦
      ENNReal.ofReal (ξ (shiftPath (σ ω) fun t ↦ X t ω) + C)) ω ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (C + C)) ENNReal.ofReal_ne_top ?_
    calc
      _ ≤ ∫⁻ _, ENNReal.ofReal (C + C) ∂P :=
        lintegral_mono fun ω ↦ Set.indicator_le (fun ω _ ↦ hfC _) ω
      _ = _ := by simp
  have hone : Integrable ({ω | τ ω ≠ ⊤}.indicator fun _ ↦ (1 : ℝ)) P := integrable_indicator_one hT
  have hint : Integrable (fun ω ↦ (({ω | τ ω ≠ ⊤}.indicator fun ω ↦
      ENNReal.ofReal (ξ (shiftPath (σ ω) fun t ↦ X t ω) + C)) ω).toReal) P :=
    integrable_toReal_of_lintegral_ne_top (hmeas hf).aemeasurable hfin
  have hdecomp : ({ω | τ ω ≠ ⊤}.indicator fun ω ↦ ξ (shiftPath (σ ω) fun t ↦ X t ω)) =
      (fun ω ↦ (({ω | τ ω ≠ ⊤}.indicator fun ω ↦
        ENNReal.ofReal (ξ (shiftPath (σ ω) fun t ↦ X t ω) + C)) ω).toReal) -
        C • {ω | τ ω ≠ ⊤}.indicator fun _ ↦ (1 : ℝ) := by
    ext ω
    by_cases h1 : τ ω = ⊤ <;> simp [h1, ENNReal.toReal_ofReal (hpos _)]
  have h1T := hX σ MeasurableSet.univ hσ
  simp only [Set.mem_univ, true_and, probReal_univ] at h1T
  rw [hdecomp]
  filter_upwards [hL _ hf, h1T, toReal_condLExp 𝓖 (hmeas hf).aemeasurable hfin,
    condExp_sub hint (hone.smul C) 𝓖, condExp_smul (μ := P) C
      ({ω | τ ω ≠ ⊤}.indicator fun _ ↦ (1 : ℝ)) 𝓖] with ω h1 h2 h3 h4 h5 hω
  have hξint : Integrable ξ (Q (X (σ ω) ω)) :=
    Integrable.of_bound hξ.aestronglyMeasurable C (ae_of_all _ fun x ↦ by simpa using hC x)
  rw [h4, Pi.sub_apply, h5, Pi.smul_apply, h2 hω, ← h3, h1 hω,
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hpos) (hξ.add_const C).aestronglyMeasurable,
    integral_add hξint (integrable_const C)]
  simp

/-! ### 11.9 (i): fixed times, then times with countably many values -/

section StrongMarkov

variable {ι S : Type*} [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι]
  [CanonicallyOrderedAdd ι] [OrderBot ι] [Sub ι] [OrderedSub ι] [MeasurableSpace S]
  {μ : ι → Kernel S S} {Q : Kernel S (ι → S)}

omit [IsOrderedCancelAddMonoid ι] [CanonicallyOrderedAdd ι] [OrderedSub ι] [AddCommMonoid ι]
  [LinearOrder ι] [OrderBot ι] [Sub ι] in
/-- The shifted process at a fixed time is measurable. -/
private theorem measurable_shiftPath_const [Add ι] {Ω : Type*} {m : MeasurableSpace Ω} {X : ι → Ω → S}
    (hX : ∀ t, Measurable (X t)) (t : ι) : Measurable fun ω ↦ shiftPath t fun s ↦ X s ω :=
  Measurable.of_eval fun s ↦ hX (s + t)

omit [AddCommMonoid ι] [IsOrderedCancelAddMonoid ι] [CanonicallyOrderedAdd ι] [OrderedSub ι] in
/-- The path laws form a probability kernel. -/
private theorem isMarkovKernel_pathLaw
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) : IsMarkovKernel Q :=
  ⟨fun x ↦ (hQ x).isProbabilityMeasure⟩

/-- Under the law conditioned by an event `F` of `𝓕 t`, the shifted process `θ_t X` is Markov with
the same transition kernels, so its law on `F` is the mixture of the path laws by the law of `X t`
on `F`. -/
private theorem map_restrict_shiftPath_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → S} {𝓕 : Filtration ι m}
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) (t : ι) {F : Set Ω}
    (hF : MeasurableSet[𝓕 t] F) :
    (P.restrict F).map (fun ω ↦ shiftPath t fun s ↦ X s ω) = Q ∘ₘ (P.restrict F).map (X t) := by
  have hm (s : ι) : Measurable (X s) := (hX.adapted s).mono (𝓕.le s) le_rfl
  have hFm : MeasurableSet F := 𝓕.le t F hF
  rcases eq_or_ne (P F) 0 with h0 | h0
  · simp [Measure.restrict_eq_zero.2 h0]
  have hP' : IsProbabilityMeasure (cond P F) := cond_isProbabilityMeasure h0
  let 𝓕' : Filtration ι m :=
    { seq := fun s ↦ 𝓕 (s + t)
      mono' := fun _ _ hrs ↦ 𝓕.mono (add_le_add_left hrs t)
      le' := fun s ↦ 𝓕.le (s + t) }
  have hY : HasTransitionKernels (fun s ↦ X (s + t)) 𝓕' (fun s t ↦ μ (t - s)) (cond P F) := by
    refine ⟨fun s ↦ hX.adapted (s + t), hX.isMarkovKernel, fun r s hrs ↦ ?_⟩
    have hrs' : r + t ≤ s + t := add_le_add_left hrs t
    have hM := hX.isMarkovKernel hrs
    have hM' := hX.isMarkovKernel hrs'
    refine (condProb_ae_eq_iff_map_restrict (𝓕'.le r) (hX.adapted (r + t)) (hm (s + t)) _).2
      fun A hA ↦ ?_
    have h1 := (condProb_ae_eq_iff_map_restrict (𝓕.le (r + t)) (hX.adapted (r + t)) (hm (s + t))
      _).1 (hX.condProb hrs') (A ∩ F) (MeasurableSet.inter hA (𝓕.mono le_add_self F hF))
    simp only [add_tsub_add_eq_tsub_right] at h1
    rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict (𝓕.le (r + t) A hA),
      Measure.map_smul _ (hm _).aemeasurable, Measure.map_smul _ (hm _).aemeasurable, h1,
      Measure.comp_smul]
  have hlaw := isPathLaw_map hY
  have hbot : (⊥ : ι) + t = t := by rw [bot_eq_zero', zero_add]
  simp only [hbot] at hlaw
  have hmap : (cond P F).map (fun ω ↦ shiftPath t fun s ↦ X s ω) = Q ∘ₘ (cond P F).map (X t) := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.bind_apply hA Q.aemeasurable]
    exact (pathLaw_mixture hQ).2 _ _ hlaw A hA
  have hc : P.restrict F = P F • cond P F := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel h0 (measure_ne_top P F), one_smul]
  rw [hc, Measure.map_smul _ (measurable_shiftPath_const hm t).aemeasurable,
    Measure.map_smul _ (hm t).aemeasurable, hmap, Measure.comp_smul]

/-- [kallenberg2021], Proposition 11.9 (i), at a fixed time `t`. -/
private theorem condProb_shiftPath_ae_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → S} {𝓕 : Filtration ι m}
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) (t : ι) {A : Set (ι → S)}
    (hA : MeasurableSet A) :
    P⟦(fun ω ↦ shiftPath t fun s ↦ X s ω) ⁻¹' A | 𝓕 t⟧ =ᵐ[P] fun ω ↦ (Q (X t ω)).real A := by
  have := isMarkovKernel_pathLaw hQ
  have hm (s : ι) : Measurable (X s) := (hX.adapted s).mono (𝓕.le s) le_rfl
  exact (condProb_ae_eq_iff_map_restrict (𝓕.le t) (hX.adapted t) (measurable_shiftPath_const hm t)
    Q).2 (fun F hF ↦ map_restrict_shiftPath_eq hX hQ t hF) hA

omit [IsOrderedCancelAddMonoid ι] [CanonicallyOrderedAdd ι] [OrderedSub ι] [OrderBot ι] [Sub ι] in
/-- The events `{θ_τ X ∈ A, τ < ∞}` are measurable when `τ` has countably many values. -/
private theorem measurableSet_shiftPath_mem {Ω : Type*} {m : MeasurableSpace Ω} {X : ι → Ω → S}
    {𝓕 : Filtration ι m} (hX : ∀ t, Measurable (X t)) {τ : Ω → WithTop ι} (hτ : IsStoppingTime 𝓕 τ)
    (hcount : (Set.range τ).Countable) {σ : Ω → ι} (hσ : ∀ ω, τ ω ≠ ⊤ → τ ω = σ ω)
    {A : Set (ι → S)} (hA : MeasurableSet A) :
    MeasurableSet {ω | shiftPath (σ ω) (fun t ↦ X t ω) ∈ A ∧ τ ω ≠ ⊤} := by
  have h := inter_ne_top_eq_biUnion (τ := τ) {ω | shiftPath (σ ω) (fun t ↦ X t ω) ∈ A}
    (fun t ↦ (fun ω ↦ shiftPath t fun s ↦ X s ω) ⁻¹' A) fun t ω hω ↦ by
      have h1 : σ ω = t := WithTop.coe_injective ((hσ ω (hω ▸ WithTop.coe_ne_top)).symm.trans hω)
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, h1]
  simp only [Set.mem_ofPred_eq] at h
  rw [h]
  exact MeasurableSet.biUnion (countable_finite_values hcount) fun t _ ↦
    (𝓕.le t _ (hτ.measurableSet_eq_of_countable_range hcount t)).inter
      (measurable_shiftPath_const hX t hA)

/-- [kallenberg2021], Proposition 11.9 (i), strong Markov property: let `X` be a time-homogeneous
Markov process with transition kernels `μ t`, and let `Q x` be the path law `P_x` started from `x`.
At an optional time `τ` with countably many values, possibly infinite,
`P(θ_τ X ∈ A | 𝓕_τ) = P_{X_τ}(A)` a.s. on `{τ < ∞}`, for every measurable set `A` of paths. The time
sets `ℕ` and `ℝ≥0` are covered. -/
theorem hasStrongMarkovAt_of_countable_range {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → S} {𝓕 : Filtration ι m}
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) (hcount : (Set.range τ).Countable) :
    HasStrongMarkovAt X Q τ hτ.ambientSpace P := by
  intro σ A hA hσ
  have hm (s : ι) : Measurable (X s) := (hX.adapted s).mono (𝓕.le s) le_rfl
  refine ae_ne_top_of_forall_eq hcount fun t ↦ ?_
  have ht := hτ.measurableSet_eq_of_countable_range hcount t
  have hστ (ω : Ω) (hω : τ ω = t) : σ ω = t :=
    WithTop.coe_injective ((hσ ω (hω ▸ WithTop.coe_ne_top)).symm.trans hω)
  have h1 := ae_imp_of_ae_restrict (condExp_ae_eq_restrict_of_eq_on (P := P)
    (𝓕 := hτ.ambientSpace) (𝓖 := 𝓕 t) (fun _ hB ↦ hB.1) (𝓕.le t)
    (integrable_indicator_one (measurableSet_shiftPath_mem hm hτ hcount hσ hA))
    (integrable_indicator_one (measurable_shiftPath_const hm t hA))
    (measurableSet_ambientSpace_eq hτ hcount t) ht (measurableSet_eq_inter_iff hτ t)
    ((ae_restrict_iff' (𝓕.le t _ ht)).2 (ae_of_all _ fun ω hω ↦ by
      have hω' : τ ω = t := hω
      have hmem : ω ∈ {ω | shiftPath (σ ω) (fun t ↦ X t ω) ∈ A ∧ τ ω ≠ ⊤} ↔
          ω ∈ (fun ω ↦ shiftPath t fun s ↦ X s ω) ⁻¹' A := by
        simp [hω', hστ ω hω']
      by_cases h : ω ∈ (fun ω ↦ shiftPath t fun s ↦ X s ω) ⁻¹' A
      · rw [Set.indicator_of_mem (hmem.2 h), Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem (mt hmem.1 h), Set.indicator_of_notMem h])))
  filter_upwards [h1, condProb_shiftPath_ae_eq hX hQ t hA] with ω h2 h3 hω
  rw [hστ ω hω]
  exact (h2 hω).trans h3

/-! ### 11.9 (ii) -/

/-- [kallenberg2021], Proposition 11.9 (ii), bounded variables: on the path space `ι → S` with its
induced filtration and the law `P_ν`, `E_ν(ξ ∘ θ_τ | 𝓕_τ) = E_{X_τ} ξ` a.s. on `{τ < ∞}`, for an
optional time `τ` with countably many values and a bounded random variable `ξ`. The function `σ`
names the finite values of `τ`, and `ξ ∘ θ_τ` is replaced by `0` where `τ = ∞`. -/
theorem condExp_comp_shiftPath_ae_eq
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {ν : Measure S}
    {Pν : Measure (ι → S)} (hPν : IsPathLaw (fun s t ↦ μ (t - s)) ν Pν) {τ : (ι → S) → WithTop ι}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ι ↦ S)) τ) (hcount : (Set.range τ).Countable)
    {σ : (ι → S) → ι} (hσ : ∀ x, τ x ≠ ⊤ → τ x = σ x) {ξ : (ι → S) → ℝ} (hξ : Measurable ξ)
    (hbdd : ∃ C, ∀ x, |ξ x| ≤ C) :
    ∀ᵐ x ∂Pν, τ x ≠ ⊤ →
      (Pν[{x | τ x ≠ ⊤}.indicator fun x ↦ ξ (shiftPath (σ x) x) | hτ.ambientSpace]) x =
        ∫ y, ξ y ∂Q (x (σ x)) := by
  have := hPν.isProbabilityMeasure
  have := isMarkovKernel_pathLaw hQ
  have hle : hτ.ambientSpace ≤ MeasurableSpace.pi := fun _ hB ↦ hB.1
  exact (HasStrongMarkovAt_condExp_ae_eq hle
    (hasStrongMarkovAt_of_countable_range hPν.hasTransitionKernels hQ hτ hcount) hσ fun _ hA ↦
      measurableSet_shiftPath_mem (fun t ↦ measurable_pi_apply t) hτ hcount hσ hA).1 ξ hξ hbdd

/-- [kallenberg2021], Proposition 11.9 (ii), non-negative variables: the same formula for a random
variable `ξ` with values in `[0, ∞]`, with the conditional expectation of such variables. Both sides
may be infinite. -/
theorem condLExp_comp_shiftPath_ae_eq
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {ν : Measure S}
    {Pν : Measure (ι → S)} (hPν : IsPathLaw (fun s t ↦ μ (t - s)) ν Pν) {τ : (ι → S) → WithTop ι}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ι ↦ S)) τ) (hcount : (Set.range τ).Countable)
    {σ : (ι → S) → ι} (hσ : ∀ x, τ x ≠ ⊤ → τ x = σ x) {ξ : (ι → S) → ℝ≥0∞} (hξ : Measurable ξ) :
    ∀ᵐ x ∂Pν, τ x ≠ ⊤ →
      (Pν⁻[{x | τ x ≠ ⊤}.indicator fun x ↦ ξ (shiftPath (σ x) x) | hτ.ambientSpace]) x =
        ∫⁻ y, ξ y ∂Q (x (σ x)) := by
  have := hPν.isProbabilityMeasure
  have := isMarkovKernel_pathLaw hQ
  have hle : hτ.ambientSpace ≤ MeasurableSpace.pi := fun _ hB ↦ hB.1
  exact (HasStrongMarkovAt_condExp_ae_eq hle
    (hasStrongMarkovAt_of_countable_range hPν.hasTransitionKernels hQ hτ hcount) hσ fun _ hA ↦
      measurableSet_shiftPath_mem (fun t ↦ measurable_pi_apply t) hτ hcount hσ hA).2 ξ hξ

end StrongMarkov

/-! ### Conditioning on a completed σ-field -/

section Completion

variable {Ω S T : Type*} {𝓖 : MeasurableSpace Ω} {m : MeasurableSpace Ω} {P : Measure Ω}
  [MeasurableSpace S] [MeasurableSpace T]

/-- The events of the ambient σ-field that belong to the completion of `𝓖`. -/
@[instance_reducible]
private noncomputable def complField (P : Measure Ω) (h𝓖 : 𝓖 ≤ m) : MeasurableSpace Ω :=
  P.completionWithin 𝓖 h𝓖 ⊓ m

private theorem complField_le (h𝓖 : 𝓖 ≤ m) : complField P h𝓖 ≤ m := inf_le_right

private theorem le_complField (h𝓖 : 𝓖 ≤ m) : 𝓖 ≤ complField P h𝓖 :=
  le_inf (P.le_completionWithin 𝓖 h𝓖) h𝓖

/-- An event of the completion is a.s. equal to an event of `𝓖`. -/
private theorem exists_ae_eq_of_complField (h𝓖 : 𝓖 ≤ m) {A : Set Ω}
    (hA : MeasurableSet[complField P h𝓖] A) : ∃ B, MeasurableSet[𝓖] B ∧ A =ᵐ[P] B :=
  (inf_le_left : complField P h𝓖 ≤ P.completionWithin 𝓖 h𝓖) A hA

/-- Conditional expectations given `𝓖` and given its completion agree a.s. -/
private theorem condExp_complField_ae_eq [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ m) {f : Ω → ℝ}
    (hf : Integrable f P) : P[f | 𝓖] =ᵐ[P] P[f | complField P h𝓖] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq (complField_le h𝓖) hf
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_)
    (stronglyMeasurable_condExp.mono (le_complField h𝓖)).aestronglyMeasurable
  obtain ⟨B, hB, hAB⟩ := exists_ae_eq_of_complField h𝓖 hA
  rw [setIntegral_congr_set hAB, setIntegral_congr_set hAB, setIntegral_condExp h𝓖 hf hB]

/-- The kernel `κ` gives the conditional probabilities of `η` given `𝓖`, through a variable `ξ`
measurable for the completion of `𝓖`, iff on each event of the completion the law of `η` is the
image by `κ` of the law of `ξ`. -/
private theorem condProb_ae_eq_iff_map_restrict_complField [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ m)
    {ξ : Ω → S} {η : Ω → T} (hξ : Measurable[complField P h𝓖] ξ) (hη : Measurable η) (κ : Kernel S T)
    [IsMarkovKernel κ] :
    (∀ B, MeasurableSet B → P⟦η ⁻¹' B | 𝓖⟧ =ᵐ[P] fun ω ↦ (κ (ξ ω)).real B) ↔
      ∀ A, MeasurableSet[complField P h𝓖] A →
        (P.restrict A).map η = κ ∘ₘ (P.restrict A).map ξ := by
  rw [← condProb_ae_eq_iff_map_restrict (complField_le h𝓖) hξ hη κ]
  have h (B : Set T) (hB : MeasurableSet B) :=
    condExp_complField_ae_eq (P := P) h𝓖 (integrable_indicator_one (hη hB))
  exact ⟨fun H B hB ↦ (h B hB).symm.trans (H B hB), fun H B hB ↦ (h B hB).trans (H hB)⟩

end Completion

/-! ### 11.10 -/

section Homogeneous

variable {ι S : Type*} [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι]
  [CanonicallyOrderedAdd ι] [OrderBot ι] [Sub ι] [OrderedSub ι] [AddCommGroup S] [MeasurableSpace S]
  [MeasurableAdd₂ S] [MeasurableNeg S] {μ : ι → Kernel S S} {Q : Kernel S (ι → S)}

-- The unused instances are kept, so that the type is that of the main statement.
set_option linter.unusedSectionVars false in
/-- [kallenberg2021], Theorem 11.10 (i): for transition kernels `μ t` on a measurable Abelian group
which are invariant, `μ t (x, B) = μ t (0, B - x)`, the path laws satisfy `P_x(A) = P_0(A - x)`.
Here `A - x` is the set of the paths `y` such that `y + x`, translated by `x` at all times, belongs
to `A`. -/
theorem pathLaw_apply_eq_translate
    (hμ : ∀ t x B, MeasurableSet B → μ t x B = μ t 0 {y | y + x ∈ B})
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) (x : S) {A : Set (ι → S)}
    (hA : MeasurableSet A) : Q x A = Q 0 {y | (fun t ↦ y t + x) ∈ A} := by
  have := (hQ 0).isProbabilityMeasure
  have h0 := (hQ 0).hasTransitionKernels
  have hadd : Measurable fun z : S ↦ z + x := measurable_id.add_const x
  have htr : Measurable fun (y : ι → S) t ↦ y t + x :=
    Measurable.of_eval fun t ↦ hadd.comp (measurable_pi_apply t)
  have hY : HasTransitionKernels (fun t (y : ι → S) ↦ y t + x) Filtration.piLE
      (fun s t ↦ μ (t - s)) (Q 0) := by
    refine ⟨fun t ↦ hadd.comp (h0.adapted t), h0.isMarkovKernel, fun s t hst B hB ↦ ?_⟩
    refine (h0.condProb hst (hadd hB)).trans (ae_of_all _ fun y ↦ ?_)
    simp only [Measure.real]
    rw [hμ (t - s) (y s) _ (hadd hB), hμ (t - s) (y s + x) _ hB]
    simp only [Set.mem_preimage, add_assoc]
  have hlaw := isPathLaw_map hY
  have hbot : (Q 0).map (fun y : ι → S ↦ y ⊥ + x) = Measure.dirac x := by
    have h := congrArg (Measure.map fun z : S ↦ z + x) (hQ 0).map_bot
    rw [Measure.map_map hadd (measurable_pi_apply ⊥), Measure.map_dirac' hadd, zero_add] at h
    exact h
  rw [hbot] at hlaw
  have h := (pathLaw_mixture hQ).2 _ _ hlaw A hA
  rw [lintegral_dirac' x (Q.measurable_coe hA), Measure.map_apply htr hA] at h
  exact h.symm

omit [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι] [CanonicallyOrderedAdd ι]
  [OrderBot ι] [Sub ι] [OrderedSub ι] in
/-- If `Y` has, on the events of the completion of `𝓖`, the mixture of the laws `Q x` by the law of
`ζ`, and `Q x` is the translate of `Q 0`, then `Y - ζ` has the law `Q 0` and is independent of `𝓖`.
-/
private theorem measure_increment_inter {Ω : Type*} {𝓖 m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [IsMarkovKernel Q] (h𝓖 : 𝓖 ≤ m)
    (hQ : ∀ x A, MeasurableSet A → Q x A = Q 0 {y | (fun t ↦ y t + x) ∈ A})
    {ζ : Ω → S} {Y : Ω → ι → S} (hζ : Measurable[complField P h𝓖] ζ) (hY : Measurable Y)
    (h : ∀ A, MeasurableSet[complField P h𝓖] A →
      (P.restrict A).map Y = Q ∘ₘ (P.restrict A).map ζ)
    {F : Set Ω} (hF : MeasurableSet[complField P h𝓖] F) {G : Set (ι → S)} (hG : MeasurableSet G) :
    P ((fun ω t ↦ Y ω t - ζ ω) ⁻¹' G ∩ F) = P F * Q 0 G := by
  have hζm : Measurable ζ := hζ.mono (complField_le h𝓖) le_rfl
  have hφ : Measurable fun (p : S × (ι → S)) t ↦ p.2 t - p.1 :=
    Measurable.of_eval fun t ↦ ((measurable_pi_apply t).comp measurable_snd).sub measurable_fst
  have h1 := congrArg (fun ρ ↦ ρ ((fun (p : S × (ι → S)) t ↦ p.2 t - p.1) ⁻¹' G))
    (map_prodMk_restrict_eq_compProd (complField_le h𝓖) hζ hY Q h hF)
  simp only [Measure.map_apply (hζm.prodMk hY) (hφ hG), Measure.compProd_apply (hφ hG)] at h1
  have h2 (x : S) : Q x (Prod.mk x ⁻¹' ((fun (p : S × (ι → S)) t ↦ p.2 t - p.1) ⁻¹' G)) =
      Q 0 G := by
    rw [hQ x _ (measurable_prodMk_left (hφ hG))]
    simp only [Set.mem_preimage, add_sub_cancel_right]
    rfl
  simp only [h2, lintegral_const, Measure.map_apply hζm MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ] at h1
  rw [Measure.restrict_apply (hζm.prodMk hY (hφ hG)), mul_comm] at h1
  exact h1

omit [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι] [CanonicallyOrderedAdd ι]
  [OrderBot ι] [Sub ι] [OrderedSub ι] in
/-- Converse of `measure_increment_inter`. -/
private theorem map_restrict_of_measure_increment_inter {Ω : Type*} {𝓖 m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [IsMarkovKernel Q] (h𝓖 : 𝓖 ≤ m)
    (hQ : ∀ x A, MeasurableSet A → Q x A = Q 0 {y | (fun t ↦ y t + x) ∈ A})
    {ζ : Ω → S} {Y : Ω → ι → S} (hζ : Measurable[complField P h𝓖] ζ) (hY : Measurable Y)
    (h : ∀ F, MeasurableSet[complField P h𝓖] F → ∀ G, MeasurableSet G →
      P ((fun ω t ↦ Y ω t - ζ ω) ⁻¹' G ∩ F) = P F * Q 0 G)
    {F : Set Ω} (hF : MeasurableSet[complField P h𝓖] F) :
    (P.restrict F).map Y = Q ∘ₘ (P.restrict F).map ζ := by
  have hζm : Measurable ζ := hζ.mono (complField_le h𝓖) le_rfl
  have hΔ : Measurable fun ω t ↦ Y ω t - ζ ω :=
    Measurable.of_eval fun t ↦ ((measurable_pi_apply t).comp hY).sub hζm
  have hψ : Measurable fun (p : S × (ι → S)) t ↦ p.2 t + p.1 :=
    Measurable.of_eval fun t ↦ ((measurable_pi_apply t).comp measurable_snd).add measurable_fst
  have h1 := map_prodMk_restrict_eq_compProd (P := P) (complField_le h𝓖) hζ hΔ
    (Kernel.const S (Q 0)) (fun A hA ↦ Measure.ext fun G hG ↦ by
      rw [Measure.map_apply hΔ hG, Measure.restrict_apply (hΔ hG), h A hA G hG, Measure.const_comp,
        Measure.map_apply hζm MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ,
        Measure.smul_apply, smul_eq_mul]) hF
  refine Measure.ext fun A hA ↦ ?_
  have h2 := congrArg (fun ρ ↦ ρ ((fun (p : S × (ι → S)) t ↦ p.2 t + p.1) ⁻¹' A)) h1
  simp only [Measure.map_apply (hζm.prodMk hΔ) (hψ hA), Measure.compProd_apply (hψ hA),
    Kernel.const_apply] at h2
  have h3 : (fun ω ↦ (ζ ω, fun t ↦ Y ω t - ζ ω)) ⁻¹'
      ((fun (p : S × (ι → S)) t ↦ p.2 t + p.1) ⁻¹' A) = Y ⁻¹' A := by
    ext ω
    simp
  rw [h3] at h2
  rw [Measure.map_apply hY hA, h2, Measure.bind_apply hA Q.aemeasurable]
  exact lintegral_congr fun x ↦ (hQ x A hA).symm

/-- [kallenberg2021], Theorem 11.10 (ii): for a Markov process `X` in a measurable Abelian group,
homogeneous in space and in time, the strong Markov property holds at a finite optional time `τ` iff
`X_τ` is almost surely `𝓕_τ`-measurable, that is, measurable for `𝓕_τ` completed by the null sets,
and `θ_τ X - X_τ` has the law of `X - X_0` and is independent of `𝓕_τ`. The process `θ_τ X` is
assumed measurable: this is automatic for countable time sets, and for right-continuous paths in a
metric space. -/
theorem hasStrongMarkovAt_iff_indep_increments {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → S} {𝓕 : Filtration ι m}
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hμ : ∀ t x B, MeasurableSet B → μ t x B = μ t 0 {y | y + x ∈ B})
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {τ : Ω → ι}
    (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ι))
    (hθ : Measurable fun ω ↦ shiftPath (τ ω) fun t ↦ X t ω) :
    HasStrongMarkovAt X Q (fun ω ↦ (τ ω : WithTop ι)) hτ.ambientSpace P ↔
      Measurable[P.completionWithin hτ.ambientSpace fun _ hA ↦ hA.1] (fun ω ↦ X (τ ω) ω) ∧
        IdentDistrib (fun ω t ↦ X t ω - X 0 ω)
          (fun ω t ↦ shiftPath (τ ω) (fun s ↦ X s ω) t - X (τ ω) ω) P P ∧
        Indep (MeasurableSpace.comap
          (fun ω t ↦ shiftPath (τ ω) (fun s ↦ X s ω) t - X (τ ω) ω) inferInstance)
          hτ.ambientSpace P := by
  have := isMarkovKernel_pathLaw hQ
  have hle : hτ.ambientSpace ≤ m := fun _ hA ↦ hA.1
  have hm (t : ι) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  have htr (x : S) (A : Set (ι → S)) (hA : MeasurableSet A) := pathLaw_apply_eq_translate hμ hQ x hA
  have hζm : Measurable fun ω ↦ X (τ ω) ω := by
    have h := (measurable_pi_apply (0 : ι)).comp hθ
    simpa only [Function.comp_def, shiftPath, zero_add] using h
  have hΔ : Measurable fun ω t ↦ shiftPath (τ ω) (fun s ↦ X s ω) t - X (τ ω) ω :=
    Measurable.of_eval fun t ↦ ((measurable_pi_apply t).comp hθ).sub hζm
  have hΔ0 : Measurable fun ω t ↦ X t ω - X 0 ω := Measurable.of_eval fun t ↦ (hm t).sub (hm 0)
  -- the law of `X - X 0` is `P_0`, by the Markov property at time `0`
  have hlaw0 : P.map (fun ω t ↦ X t ω - X 0 ω) = Q 0 := by
    have hX0 : Measurable[complField P (𝓕.le 0)] (X 0) :=
      (hX.adapted 0).mono (le_complField (𝓕.le 0)) le_rfl
    have h := (condProb_ae_eq_iff_map_restrict_complField (𝓕.le 0) hX0
      (measurable_shiftPath_const hm 0) Q).1 fun A hA ↦ condProb_shiftPath_ae_eq hX hQ 0 hA
    refine Measure.ext fun G hG ↦ ?_
    have h1 := measure_increment_inter (𝓕.le 0) htr hX0 (measurable_shiftPath_const hm 0) h
      MeasurableSet.univ hG
    simp only [shiftPath, add_zero, Set.inter_univ, measure_univ, one_mul] at h1
    rw [Measure.map_apply hΔ0 hG, h1]
  rw [hasStrongMarkovAt_coe_iff]
  constructor
  · intro h
    -- the values at time `0` of the shifted path
    have hζc : Measurable[P.completionWithin hτ.ambientSpace hle] fun ω ↦ X (τ ω) ω := by
      intro B hB
      have hA : MeasurableSet {y : ι → S | y 0 ∈ B} := measurable_pi_apply (0 : ι) hB
      refine ⟨(P⟦(fun ω ↦ shiftPath (τ ω) fun s ↦ X s ω) ⁻¹' {y | y 0 ∈ B} | hτ.ambientSpace⟧) ⁻¹' {1},
        stronglyMeasurable_condExp.measurable (measurableSet_singleton (1 : ℝ)), ?_⟩
      filter_upwards [h _ hA] with ω hω
      have h0 : (Q (X (τ ω) ω)).real {y : ι → S | y 0 ∈ B} =
          B.indicator (fun _ ↦ (1 : ℝ)) (X (τ ω) ω) := by
        have h1 := congrArg (fun ρ : Measure S ↦ ρ B) (hQ (X (τ ω) ω)).map_bot
        have hev : Measurable fun y : ι → S ↦ y 0 := measurable_pi_apply 0
        simp only [bot_eq_zero', Measure.dirac_apply' _ hB] at h1
        rw [Measure.map_apply hev hB] at h1
        rw [Measure.real, show {y : ι → S | y 0 ∈ B} = (fun y : ι → S ↦ y 0) ⁻¹' B from rfl, h1]
        by_cases hmem : X (τ ω) ω ∈ B <;> simp [hmem]
      rw [h0] at hω
      refine propext ?_
      change X (τ ω) ω ∈ B ↔ _ = (1 : ℝ)
      rw [hω]
      by_cases hmem : X (τ ω) ω ∈ B <;> simp [hmem]
    have hζ : Measurable[complField P hle] fun ω ↦ X (τ ω) ω := fun B hB ↦
      MeasurableSpace.measurableSet_inf.2 ⟨hζc hB, hζm hB⟩
    have hinc {F : Set Ω} (hF : MeasurableSet[complField P hle] F) {G : Set (ι → S)}
        (hG : MeasurableSet G) := measure_increment_inter hle htr hζ hθ
      ((condProb_ae_eq_iff_map_restrict_complField hle hζ hθ Q).1 h) hF hG
    have hlaw {G : Set (ι → S)} (hG : MeasurableSet G) :
        P ((fun ω t ↦ shiftPath (τ ω) (fun s ↦ X s ω) t - X (τ ω) ω) ⁻¹' G) = Q 0 G := by
      have h1 := hinc MeasurableSet.univ hG
      rwa [Set.inter_univ, measure_univ, one_mul] at h1
    refine ⟨hζc, ⟨hΔ0.aemeasurable, hΔ.aemeasurable, ?_⟩, ?_⟩
    · rw [hlaw0]
      exact Measure.ext fun G hG ↦ by rw [Measure.map_apply hΔ hG, hlaw hG]
    · rw [Indep_iff]
      rintro _ F ⟨G, hG, rfl⟩ hF
      rw [hinc (le_complField hle F hF) hG, hlaw hG, mul_comm]
  · rintro ⟨hζc, hident, hindep⟩
    have hζ : Measurable[complField P hle] fun ω ↦ X (τ ω) ω := fun B hB ↦
      MeasurableSpace.measurableSet_inf.2 ⟨hζc hB, hζm hB⟩
    refine (condProb_ae_eq_iff_map_restrict_complField hle hζ hθ Q).2 fun F hF ↦
      map_restrict_of_measure_increment_inter hle htr hζ hθ (fun F hF G hG ↦ ?_) hF
    obtain ⟨F', hF', hFF'⟩ := exists_ae_eq_of_complField hle hF
    rw [measure_congr (EventuallyEqSet.inter EventuallyEq.rfl hFF'), measure_congr hFF', ← hlaw0,
      hident.map_eq, Measure.map_apply hΔ hG, (Indep_iff _ _ _).1 hindep _ F' ⟨G, hG, rfl⟩ hF', mul_comm]

end Homogeneous

end Kallenberg.Internal.Markov
