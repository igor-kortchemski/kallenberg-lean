/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.DefinitionsStrongSolution

/-! # Auxiliary results: Strong solutions on arbitrary filtrations

Lemmas for the proofs of the statements of `Kallenberg.StochasticEquations.FiltrationSolutions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.StochasticEquations

variable {d r : ℕ} {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ} {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}

/-! ### Checks of the definition -/

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
  {ξ : Ω → Fin d → ℝ} {X : Ω → C(ℝ≥0, Fin d → ℝ)}

/-- A process adapted to the completion of a filtration has an indistinguishable strongly
predictable representative that starts at any given measurable initial value. -/
private theorem exists_isStronglyPredictable_of_adapted_completed
    (hX : Adapted (𝓕.completed P) (fun t ω ↦ X ω t)) (hξ : Measurable[𝓕 0] ξ)
    (h0 : ∀ᵐ ω ∂P, X ω 0 = ξ ω) :
    ∃ Y : ℝ≥0 → Ω → Fin d → ℝ, IsStronglyPredictable 𝓕 Y ∧ (∀ ω, Y 0 ω = ξ ω) ∧
      Indistinguishable P (fun t ω ↦ X ω t) Y := by
  classical
  have h (t : ℝ≥0) := (P.measurable_completionWithin_iff (𝓕 t) (𝓕.le _) (fun ω ↦ X ω t)).1 (hX t)
  choose U hU hXU using h
  let q : ℕ → ℕ → ℝ≥0 := fun n k ↦ (k : ℝ≥0) / 2 ^ n
  let κ : ℕ → ℝ≥0 → ℕ := fun n t ↦ ⌈2 ^ n * t⌉₊ - 1
  let Yn : ℕ → ℝ≥0 × Ω → Fin d → ℝ := fun n p ↦ if p.1 = 0 then ξ p.2 else U (q n (κ n p.1)) p.2
  let Z : ℝ≥0 × Ω → Fin d → ℝ := fun p ↦ if p.1 = 0 then ξ p.2 else limUnder atTop fun n ↦ Yn n p
  have hpos : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | p.1 = 0} := by
    have := measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕) (s := Set.univ) MeasurableSet.univ
    convert this using 1
    ext p; simp
  have hκ : ∀ n k (t : ℝ≥0), t ≠ 0 → (κ n t = k ↔ t ∈ Set.Ioc (q n k) (q n (k + 1))) := by
    intro n k t ht
    have ht' : 0 < 2 ^ n * t := by positivity
    have hc : 0 < ⌈2 ^ n * t⌉₊ := Nat.ceil_pos.2 ht'
    have : κ n t = k ↔ ⌈2 ^ n * t⌉₊ = k + 1 := by simp only [κ]; omega
    rw [this, Nat.ceil_eq_iff (by omega)]
    simp only [q, Set.mem_Ioc]
    rw [div_lt_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    simp [mul_comm]
  have hYn : ∀ n, Measurable[𝓕.predictable] (Yn n) := by
    intro n s hs
    have h1 : MeasurableSet[𝓕.predictable] (({⊥} : Set ℝ≥0) ×ˢ (ξ ⁻¹' s)) :=
      measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕) (hξ hs)
    have h2 : MeasurableSet[𝓕.predictable] (⋃ k : ℕ, Set.Ioc (q n k) (q n (k + 1)) ×ˢ (U (q n k) ⁻¹' s)) :=
      MeasurableSet.iUnion fun k ↦ measurableSet_predictable_Ioc_prod _ _ (hU _ hs)
    convert h1.union h2 using 1
    ext p
    by_cases hp : p.1 = 0
    · simp [Yn, hp]
    · simp only [Yn, hp, Set.mem_preimage, ite_false, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_iUnion]
      have : ¬ p.1 = ⊥ := hp
      simp only [this, false_and, false_or]
      constructor
      · intro h; exact ⟨_, (hκ n _ _ hp).1 rfl, h⟩
      · rintro ⟨k, hk, h⟩; rw [(hκ n k _ hp).2 hk]; exact h
  have hZ : IsStronglyPredictable 𝓕 fun t ω ↦ Z (t, ω) := by
    let filtrationTransferPredictable : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    have hlim : Measurable fun p ↦ limUnder atTop fun n ↦ Yn n p :=
      (StronglyMeasurable.limUnder (l := atTop) (f := Yn) fun n ↦ (hYn n).stronglyMeasurable).measurable
    have h1 : Measurable Z := by
      have : Z = fun p ↦ if p ∈ {p : ℝ≥0 × Ω | p.1 = 0} then Yn 0 p else limUnder atTop fun n ↦ Yn n p := by
        funext p; by_cases hp : p.1 = 0 <;> simp [Z, Yn, hp]
      rw [this]
      exact Measurable.ite hpos (hYn 0) hlim
    exact h1.stronglyMeasurable
  refine ⟨fun t ω ↦ Z (t, ω), hZ, fun ω ↦ by simp [Z], ?_⟩
  · filter_upwards [h0, ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦ hXU (q n k)] with ω h1 h2 t
    by_cases ht : t = 0
    · subst ht; simp [Z, h1]
    · simp only [Z, ht, ite_false]
      symm
      apply Tendsto.limUnder_eq
      simp only [Yn, ht, ite_false]
      have h3 : ∀ n, U (q n (κ n t)) ω = X ω (q n (κ n t)) := fun n ↦ (h2 n _).symm
      simp only [h3]
      refine ((X ω).continuous.tendsto t).comp ?_
      have hb : ∀ n, q n (κ n t) ≤ t ∧ t ≤ q n (κ n t) + (1 / 2) ^ n := fun n ↦ by
        have := (hκ n _ _ ht).1 rfl
        refine ⟨this.1.le, this.2.trans (le_of_eq ?_)⟩
        simp only [q]; push_cast; rw [add_div]; simp
      have hl : Tendsto (fun n : ℕ ↦ t - (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 t) := by
        have : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) :=
          NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by rw [← NNReal.coe_lt_coe]; norm_num)
        simpa using (tendsto_const_nhds (x := t)).sub this
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
        (fun n ↦ tsub_le_iff_right.2 (hb n).2) fun n ↦ (hb n).1

/-- Check of `IsStrongSolution`: the predictable process in the definition exists as soon as the
other three conditions hold, for any filtration and any `𝓕 0`-measurable `ξ`. -/
theorem isStrongSolution_iff_of_measurable_initial (hξ : Measurable[𝓕 0] ξ) :
    IsStrongSolution σ b 𝓕 P B ξ X ↔ Adapted (𝓕.completed P) (fun t ω ↦ X ω t) ∧
      IsSDESolution (Ω := NullMeasurableSpace Ω P) σ b (𝓕.augmentation P) P.completion B X ∧ ∀ᵐ ω ∂P, X ω 0 = ξ ω :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2, exists_isStronglyPredictable_of_adapted_completed h.1 hξ h.2.2⟩⟩

/-- The property of being a solution does not depend on the choice of the measurable space on the
underlying set, when the measures and filtrations agree. -/
private theorem isSDESolution_congr_measurableSpace {m₁ m₂ : MeasurableSpace Ω} (hm : m₁ = m₂) {P₁ : @Measure Ω m₁} {P₂ : @Measure Ω m₂}
    {𝓕₁ : @Filtration Ω ℝ≥0 _ m₁} {𝓕₂ : @Filtration Ω ℝ≥0 _ m₂} (hP : ∀ s, P₁ s = P₂ s) (h𝓕 : ∀ t, 𝓕₁ t = 𝓕₂ t) :
    IsSDESolution σ b 𝓕₁ P₁ B X ↔ IsSDESolution σ b 𝓕₂ P₂ B X := by
  subst hm
  obtain rfl : P₁ = P₂ := Measure.ext fun s _ ↦ hP s
  obtain rfl : 𝓕₁ = 𝓕₂ := Filtration.ext (funext h𝓕)
  rfl

/-- For a complete filtration, completing each time-`t` σ-field with respect to the ambient measure
does not change it. -/
private theorem completionWithin_eq_of_isCompleteFor (h𝓕 : 𝓕.IsCompleteFor P) (t : ℝ≥0) :
    P.completionWithin (𝓕 t) (𝓕.le t) = 𝓕 t := by
  refine le_antisymm ?_ (P.le_completionWithin _ _)
  rintro A ⟨C, hC, h⟩
  have h1 : P (A \ C) = 0 := (ae_eq_set.1 h).1
  have h2 : P (C \ A) = 0 := (ae_eq_set.1 h).2
  have : A = (C \ (C \ A)) ∪ (A \ C) := by ext x; simp only [Set.mem_union, Set.mem_sdiff]; tauto
  rw [this]
  exact (hC.diff (h𝓕.2 t _ h2)).union (h𝓕.2 t _ h1)

/-- Check of `IsStrongSolution`: for a right-continuous and complete filtration, a strong solution
is a solution in the sense of `IsSDESolution` that starts at `ξ` almost surely, as in the definition
of `StrongExistence`. -/
theorem isStrongSolution_iff_isSDESolution [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (hξ : Measurable[𝓕 0] ξ) :
    IsStrongSolution σ b 𝓕 P B ξ X ↔ IsSDESolution σ b 𝓕 P B X ∧ ∀ᵐ ω ∂P, X ω 0 = ξ ω := by
  have hrc : 𝓕.rightCont = 𝓕 := Filtration.IsRightContinuous.eq
  have hm : (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) = m := by
    refine le_antisymm (fun A hA ↦ ?_) fun A hA ↦ MeasurableSet.nullMeasurableSet hA
    exact @NullMeasurableSet.measurable_of_complete Ω m P A hA h𝓕.1
  have key : IsSDESolution (Ω := NullMeasurableSpace Ω P) σ b (𝓕.augmentation P) P.completion B X ↔ IsSDESolution σ b 𝓕 P B X := by
    refine isSDESolution_congr_measurableSpace (Ω := Ω) hm (fun s ↦ rfl) fun t ↦ ?_
    change P.completionWithin (𝓕.rightCont t) (𝓕.rightCont.le t) = _
    simp only [hrc]
    exact completionWithin_eq_of_isCompleteFor h𝓕 t
  rw [isStrongSolution_iff_of_measurable_initial hξ, key]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun t ↦ ?_, h⟩⟩
  exact Measurable.mono (h.1.adapted t) (P.le_completionWithin (𝓕 t) (𝓕.le t)) le_rfl

end Checks

/-! ### Transfer of a functional solution -/

section Transfer

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {X : Ω → C(ℝ≥0, Fin d → ℝ)}

/-- [kallenberg2021], Lemma 32.15 (ii), for a complete filtration that need not be right-continuous.
Let `(X, B)` solve the equation `(σ, b)`, where `X` is adapted to the complete filtration induced by
`X_0` and `B`, and let `F` be any Borel measurable map with `X = F(X_0, B)` almost surely; it exists
by part (i), `exists_measurable_eq_comp_initial_brownian`. Let `𝓕'` be a complete filtration, `B'`
an `𝓕'`-Brownian motion and `ξ` an `𝓕' 0`-measurable vector with the law of `X_0`. Then
`X' = F(ξ, B')` is adapted to `𝓕'` itself, it solves the equation with `B'` for the right-continuous
filtration `𝓕'⁺`, and it starts at `ξ` almost surely. -/
theorem adapted_and_isSDESolution_rightCont_comp_of_isCompleteFor (hX : IsSDESolution σ b 𝓕 P B X)
    (hadapted : ∀ t : ℝ≥0, Measurable[(driverFiltration d r t).comap (fun ω ↦ (X ω 0, B ω)) ⊔
      MeasurableSpace.generateFrom {A | P A = 0}] fun ω ↦ X ω t)
    {F : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)) → C(ℝ≥0, Fin d → ℝ)} (hF : Measurable F)
    (hXF : ∀ᵐ ω ∂P, X ω = F (X ω 0, B ω)) {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {𝓕' : Filtration ℝ≥0 m'} (h𝓕' : 𝓕'.IsCompleteFor P') {B' : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    (hB' : IsFiltrationBrownianVec 𝓕' P' fun t ω ↦ B' ω t) {ξ : Ω' → Fin d → ℝ} (hξm : Measurable[𝓕' 0] ξ)
    (hξ : P'.map ξ = P.map fun ω ↦ X ω 0) :
    Adapted 𝓕' (fun t ω ↦ F (ξ ω, B' ω) t) ∧ IsSDESolution σ b 𝓕'.rightCont P' B' (fun ω ↦ F (ξ ω, B' ω)) ∧
      ∀ᵐ ω ∂P', F (ξ ω, B' ω) 0 = ξ ω := by
  have hT : IsBasicTriple 𝓕'.rightCont P' B' ξ := by
    refine ⟨inferInstance, ⟨h𝓕'.1, fun t A hA ↦ 𝓕'.le_rightCont t A (h𝓕'.2 t A hA)⟩, ⟨hB'.1, ?_⟩, hξm.mono (𝓕'.le_rightCont 0) le_rfl⟩
    exact Kallenberg.Internal.LevyProcesses.hasIndepFutureIncrements_rightCont
      (ae_of_all _ fun ω ↦ (B' ω).continuous.isRightContinuous) hB'.hasIndepFutureIncrements
  obtain ⟨h1, h2, h3⟩ := isSDESolution_comp_of_isBasicTriple hX.isSDEImageBefore.isProgressiveFunctional_sigma
    hX.isSDEImageBefore.isProgressiveFunctional_b hX hadapted hF hXF hT hξ
  exact ⟨Kallenberg.Internal.StochasticEquations.adapted_of_adapted_rightCont h𝓕' h1 hξm h3, h2, h3⟩

/-- In the setting of [kallenberg2021], Lemma 32.15 (ii), let `(X, B)` solve `(σ, b)` with `X`
adapted to the completed filtration induced by `X_0` and `B`. Let `F` be any Borel measurable map
with `X = F(X_0, B)` almost surely. For every filtration `𝓕'`, every `𝓕'`-Brownian motion `B'` and
every `𝓕' 0`-measurable `ξ` with the law of `X_0`, `X' = F(ξ, B')` is a strong solution in the sense
of `IsStrongSolution`. It is adapted to the completion of `𝓕'` and agrees, almost surely at all
times together, with an `𝓕'`-adapted process. For an example in which no choice of `F` makes `X'`
itself `𝓕'`-adapted, see `exists_isSDESolution_forall_functional_not_adapted`. -/
theorem isStrongSolution_comp (hX : IsSDESolution σ b 𝓕 P B X)
    (hadapted : ∀ t : ℝ≥0, Measurable[(driverFiltration d r t).comap (fun ω ↦ (X ω 0, B ω)) ⊔
      MeasurableSpace.generateFrom {A | P A = 0}] fun ω ↦ X ω t)
    {F : (Fin d → ℝ) × C(ℝ≥0, EuclideanSpace ℝ (Fin r)) → C(ℝ≥0, Fin d → ℝ)} (hF : Measurable F)
    (hXF : ∀ᵐ ω ∂P, X ω = F (X ω 0, B ω)) {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {𝓕' : Filtration ℝ≥0 m'} {B' : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    (hB' : IsFiltrationBrownianVec 𝓕' P' fun t ω ↦ B' ω t) {ξ : Ω' → Fin d → ℝ} (hξm : Measurable[𝓕' 0] ξ)
    (hξ : P'.map ξ = P.map fun ω ↦ X ω 0) :
    IsStrongSolution σ b 𝓕' P' B' ξ fun ω ↦ F (ξ ω, B' ω) := by
  obtain ⟨⟨hRC, hC, hle⟩, -⟩ := Kallenberg.augmentation_isLeast 𝓕' P'
  have hP' : IsProbabilityMeasure P'.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P'
  have hT : IsBasicTriple (Ω := NullMeasurableSpace Ω' P') (𝓕'.augmentation P') P'.completion B' ξ :=
    ⟨hRC, hC, Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianVec_augmentation hB', hξm.mono (hle 0) le_rfl⟩
  have hξ' : P'.completion.map (fun ω : NullMeasurableSpace Ω' P' ↦ ξ ω) = P.map fun ω ↦ X ω 0 := by
    rw [← hξ]
    exact Kallenberg.Internal.BrownianCalculus.map_completion_eq P' (hξm.mono (𝓕'.le 0) le_rfl).aemeasurable
  obtain ⟨h1, h2, h3⟩ := isSDESolution_comp_of_isBasicTriple hX.isSDEImageBefore.isProgressiveFunctional_sigma
    hX.isSDEImageBefore.isProgressiveFunctional_b hX hadapted hF hXF hT hξ'
  have h3' : ∀ᵐ ω ∂P', F (ξ ω, B' ω) 0 = ξ ω := h3
  have hcc : (𝓕'.completed P').IsCompleteFor P'.completion :=
    ⟨hC.1, fun t A hA ↦ ⟨∅, @MeasurableSet.empty _ (𝓕' t), (ae_eq_empty (μ := P')).2 hA⟩⟩
  have hrc : ∀ t, 𝓕'.augmentation P' t = (𝓕'.completed P').rightCont t := fun t ↦ by
    rw [Filtration.rightCont_eq]; exact (Kallenberg.augmentation_eq 𝓕' P' t).2
  have h1' : Adapted (𝓕'.completed P').rightCont fun t ω ↦ F (ξ ω, B' ω) t := fun t ↦ (h1 t).mono (hrc t).le le_rfl
  have h4 : Adapted (𝓕'.completed P') fun t ω ↦ F (ξ ω, B' ω) t :=
    Kallenberg.Internal.StochasticEquations.adapted_of_adapted_rightCont (Ω := NullMeasurableSpace Ω' P') hcc h1'
      (Measurable.mono hξm (P'.le_completionWithin (𝓕' 0) (𝓕'.le 0)) le_rfl) h3
  exact (isStrongSolution_iff_of_measurable_initial hξm).2 ⟨h4, h2, h3'⟩

end Transfer

/-! ### Strong existence and uniqueness in law -/

/-- In the setting of [kallenberg2021], Theorem 32.14 (i) (Yamada and Watanabe), let `σ` and `b` be
progressive, with weak existence and pathwise uniqueness for `(σ, b)` from every fixed point. Let
`μ` be any initial probability law. For every filtration `𝓕`, every `𝓕`-Brownian motion `B` and
every `𝓕 0`-measurable `ξ` with law `μ`, there is a strong solution in the sense of
`IsStrongSolution`. Uniqueness in law holds for `μ`. A solution with continuous paths at every
sample point and adapted to `𝓕` itself need not exist. See
`exists_pathwiseUniqueness_forall_modification_not_adapted`. -/
theorem exists_isStrongSolution_and_uniquenessInLaw_of_pathwiseUniqueness (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hex : ∀ x, WeakExistence σ b (Measure.dirac x)) (huniq : ∀ x, PathwiseUniqueness σ b (Measure.dirac x))
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] :
    (∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r)))
        (ξ : Ω → Fin d → ℝ), IsProbabilityMeasure P → IsFiltrationBrownianVec 𝓕 P (fun t ω ↦ B ω t) → Measurable[𝓕 0] ξ →
          P.map ξ = μ → ∃ X : Ω → C(ℝ≥0, Fin d → ℝ), IsStrongSolution σ b 𝓕 P B ξ X) ∧
      UniquenessInLaw σ b μ := by
  obtain ⟨hs, hu⟩ := strongExistence_and_uniquenessInLaw_of_pathwiseUniqueness hσ hb hex huniq μ
  refine ⟨fun Ω m P 𝓕 B ξ hP hB hξm hξ ↦ ?_, hu⟩
  obtain ⟨⟨hRC, hC, hle⟩, -⟩ := Kallenberg.augmentation_isLeast 𝓕 P
  have hP' : IsProbabilityMeasure P.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P
  have hcc : (𝓕.completed P).IsCompleteFor P.completion :=
    ⟨hC.1, fun t A hA ↦ ⟨∅, @MeasurableSet.empty _ (𝓕 t), (ae_eq_empty (μ := P)).2 hA⟩⟩
  have hrc : ∀ t, 𝓕.augmentation P t = (𝓕.completed P).rightCont t := fun t ↦ by
    rw [Filtration.rightCont_eq]; exact (Kallenberg.augmentation_eq 𝓕 P t).2
  have hrc' : 𝓕.augmentation P = (𝓕.completed P).rightCont := Filtration.ext (funext hrc)
  have hBa := Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianVec_augmentation hB
  have hBc : IsFiltrationBrownianVec (𝓕.completed P) P.completion fun t ω ↦ B ω t := by
    refine ⟨hBa.1, ⟨fun t ↦ Measurable.mono (hB.2.1 t) (P.le_completionWithin (𝓕 t) (𝓕.le t)) le_rfl, fun s ↦ ?_⟩⟩
    refine indep_of_indep_of_le_right (hBa.2.2 s) ?_
    rw [hrc]; exact (𝓕.completed P).le_rightCont s
  have hξ' : P.completion.map (fun ω : NullMeasurableSpace Ω P ↦ ξ ω) = μ := by
    rw [← hξ]
    exact Kallenberg.Internal.BrownianCalculus.map_completion_eq P (hξm.mono (𝓕.le 0) le_rfl).aemeasurable
  obtain ⟨X, h1, h2, h3⟩ := exists_isSDESolution_of_strongExistence (Ω := NullMeasurableSpace Ω P) hσ hb hcc hBc
    (Measurable.mono hξm (P.le_completionWithin (𝓕 0) (𝓕.le 0)) le_rfl) (by rw [hξ']; exact hs)
  rw [← hrc'] at h1
  exact ⟨X, (isStrongSolution_iff_of_measurable_initial hξm).2 ⟨h2, h1, h3⟩⟩

end Kallenberg.Internal.StochasticEquations
