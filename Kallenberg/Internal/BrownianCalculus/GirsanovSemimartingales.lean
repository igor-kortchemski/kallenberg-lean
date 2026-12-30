/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.GirsanovDriftTransformation
public import Kallenberg.Internal.StochasticCalculus.CovariationPartitionLimits

/-! # Auxiliary results

Semi-martingales and covariations under the change of measure, complete filtration.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Girsanov`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

section SemimartingaleDecomposition

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The Stieltjes integral `Z⁻¹ · C` is adapted when `Z` is continuous almost surely for `P` and `C`
is a covariation of continuous local martingales. -/
private lemma adapted_finiteVariationIntegral_inv_of_isCovariation (h𝓕 : 𝓕.IsCompleteFor P)
    {M C : ℝ≥0 → Ω → ℝ} (hM : StronglyAdapted 𝓕 M) (hZ : StronglyAdapted 𝓕 Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) (hC : IsCovariation 𝓕 P M Z C) :
    Adapted 𝓕 (finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C) := by
  obtain ⟨Z', hZ'ad, hZ'c, hZZ'⟩ := exists_continuous_indistinguishable h𝓕 hZ hZc
  have hCad : StronglyAdapted 𝓕 C := stronglyAdapted_of_isCovariation hM hZ hC
  obtain ⟨C', hC'ad, hC'reg, hCC'⟩ := exists_continuous_indistinguishable_of_ae h𝓕 hCad hC.continuous
    (p := fun x ↦ x 0 = 0 ∧ LocallyBoundedVariationOn x Set.univ)
    ⟨rfl, locallyBoundedVariationOn_zero⟩ (hC.zero.and hC.hasLocallyFiniteVariation)
  let J' : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun s ω ↦ (Z' s ω)⁻¹) C'
  have hZ'prog : IsStronglyProgressive 𝓕 fun s ω ↦ (Z' s ω)⁻¹ := fun t ↦
    ((hZ'ad.isStronglyProgressive_of_continuous hZ'c) t).measurable.inv.stronglyMeasurable
  have hJ'ad : Adapted 𝓕 J' :=
    Kallenberg.Internal.Semimartingales.adapted_finiteVariationIntegral_of_isCadlag
      (fun t ↦ (hC'ad t).measurable) (fun ω ↦ (hC'reg ω).1.isRightContinuous)
      (fun ω ↦ (hC'reg ω).2.2) hZ'prog
  have hJJ' : Indistinguishable P J' (finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C) := by
    filter_upwards [hZZ', hCC'] with ω h1 h2 t
    simp only [J', finiteVariationIntegral, h1, h2]
  exact (stronglyAdapted_of_indistinguishable h𝓕 hJ'ad.stronglyAdapted hJJ').adapted

/-- [kallenberg2021], Proposition 19.21 (i), decomposition: if `Q = Z_t · P` on `𝓕 t` for every `t`,
where `Z` is continuous almost surely for `P`, and `X = M + A` is a continuous semi-martingale for
`P` with `C = [M, Z]`, then `X = (M - Z⁻¹ · C) + (A + Z⁻¹ · C)` is a continuous semi-martingale for
`Q` and the same filtration. -/
theorem isContinuousSemimartingaleDecomposition_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P)
    (hZ : IsLocalDensity 𝓕 P Q Z) (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω)
    {X M A C : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hC : IsCovariation 𝓕 P M Z C) :
    IsContinuousSemimartingaleDecomposition 𝓕 Q X (girsanovTransform M Z C)
      (fun t ω ↦ A t ω + finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C t ω) := by
  let J : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C
  have hQP : Q ≪ P := (absolutelyContinuous_and_uniformIntegrable_of_isLocalDensity h𝓕 hZ).1
  have hJ_ad : Adapted 𝓕 J :=
    adapted_finiteVariationIntegral_inv_of_isCovariation h𝓕 hX.isContinuousLocalMartingale.stronglyAdapted
      hZ.stronglyAdapted hZc hC
  have hlocal : IsContinuousLocalMartingale 𝓕 Q (girsanovTransform M Z C) :=
    isContinuousLocalMartingale_girsanovTransform h𝓕 hZ hZc hX.isContinuousLocalMartingale hC
  have hZcQ : ∀ᵐ ω ∂Q, Continuous fun t ↦ Z t ω := hQP.ae_le hZc
  have hCcQ : ∀ᵐ ω ∂Q, Continuous fun t ↦ C t ω := hQP.ae_le hC.continuous
  have hCvQ : ∀ᵐ ω ∂Q, LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ :=
    hQP.ae_le hC.hasLocallyFiniteVariation
  have hfinQ : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t, ‖(Z s ω)⁻¹‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) < ∞ :=
    ae_forall_lintegral_inv_lt_top_of_isLocalDensity h𝓕 hZ hZc hC.continuous hC.hasLocallyFiniteVariation
  have hJcQ : ∀ᵐ ω ∂Q, Continuous fun t ↦ J t ω := by
    filter_upwards [hZcQ, hCcQ, hCvQ, hfinQ] with ω hZω hCω hCvω hfinω
    have hInt : ∀ t : ℝ≥0, IntegrableOn (fun s ↦ (Z s ω)⁻¹) (Set.Ioc 0 t)
        (pathVariationMeasure (fun s ↦ C s ω)) := fun t ↦
      integrableOn_of_lintegral_lt_top hZω.measurable.inv (hfinω t)
    exact continuous_pathIntegral hCvω hCω hInt
  have hJvQ : ∀ᵐ ω ∂Q, LocallyBoundedVariationOn (fun t ↦ J t ω) Set.univ := by
    filter_upwards [hZcQ, hCcQ, hCvQ, hfinQ] with ω hZω hCω hCvω hfinω
    have hInt : ∀ t : ℝ≥0, IntegrableOn (fun s ↦ (Z s ω)⁻¹) (Set.Ioc 0 t)
        (pathVariationMeasure (fun s ↦ C s ω)) := fun t ↦
      integrableOn_of_lintegral_lt_top hZω.measurable.inv (hfinω t)
    exact locallyBoundedVariationOn_pathIntegral hCvω hCω.isRightContinuous hInt
  have hAcQ : ∀ᵐ ω ∂Q, Continuous fun t ↦ A t ω := hQP.ae_le hX.continuous_variation
  have hA0Q : ∀ᵐ ω ∂Q, A 0 ω = 0 := hQP.ae_le hX.zero_variation
  have hAvQ : ∀ᵐ ω ∂Q, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ :=
    hQP.ae_le hX.hasLocallyFiniteVariation
  have hJ0 : ∀ ω, J 0 ω = 0 := fun ω ↦ pathIntegral_zero_time _ _
  have hÃad : Adapted 𝓕 (fun t ω ↦ A t ω + J t ω) := hX.adapted_variation.add hJ_ad
  have hÃcQ : ∀ᵐ ω ∂Q, Continuous fun t ↦ A t ω + J t ω := by
    filter_upwards [hAcQ, hJcQ] with ω h1 h2 using h1.add h2
  have hÃ0Q : ∀ᵐ ω ∂Q, A 0 ω + J 0 ω = 0 := by
    filter_upwards [hA0Q] with ω h; rw [h, hJ0]
    simp
  have hÃvQ : ∀ᵐ ω ∂Q, LocallyBoundedVariationOn (fun t ↦ A t ω + J t ω) Set.univ := by
    filter_upwards [hAvQ, hJvQ] with ω h1 h2 using locallyBoundedVariationOn_add h1 h2
  have hXindQ : Indistinguishable Q X (fun t ω ↦ M t ω + A t ω) := hQP.ae_le hX.indistinguishable
  have hind : Indistinguishable Q X
      (fun t ω ↦ girsanovTransform M Z C t ω + (A t ω + J t ω)) := by
    filter_upwards [hXindQ] with ω hω t
    rw [hω t]
    simp only [girsanovTransform, J]
    ring
  exact
    { adapted := hX.adapted
      isContinuousLocalMartingale := hlocal
      adapted_variation := hÃad
      continuous_variation := hÃcQ
      zero_variation := hÃ0Q
      hasLocallyFiniteVariation := hÃvQ
      indistinguishable := hind }

/-- [kallenberg2021], Proposition 19.21 (i), existence of the decomposition: if `Q = Z_t · P` on
`𝓕 t` for every `t`, where `Z` is continuous almost surely for `P`, and `X` is a continuous
semi-martingale for `P`, then there are a decomposition `X = M + A` for `P`, a covariation
`C = [M, Z]`, and a decomposition `X = (M - Z⁻¹ · C) + (A + Z⁻¹ · C)` for `Q`. -/
theorem exists_isContinuousSemimartingaleDecomposition_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P)
    (hZ : IsLocalDensity 𝓕 P Q Z) (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X) :
    ∃ M A C : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition 𝓕 P X M A ∧
      IsCovariation 𝓕 P M Z C ∧
      IsContinuousSemimartingaleDecomposition 𝓕 Q X (girsanovTransform M Z C)
        (fun t ω ↦ A t ω + finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C t ω) := by
  obtain ⟨M, A, hXdec⟩ := hX
  have hZm : IsContinuousLocalMartingale 𝓕 P Z :=
    ⟨isLocalMartingale_of_martingale (martingale_of_isLocalDensity hZ), hZc⟩
  obtain ⟨C, hC, -⟩ := exists_isCovariation h𝓕 hXdec.isContinuousLocalMartingale hZm
  exact ⟨M, A, C, hXdec, hC,
    isContinuousSemimartingaleDecomposition_of_isLocalDensity h𝓕 hZ hZc hXdec hC⟩

/-- [kallenberg2021], Proposition 19.21 (i): if `Q = Z_t · P` on `𝓕 t` for every `t`, where `Z` is
continuous almost surely for `P`, then a continuous semi-martingale `X` for `P` is one for `Q`, with
the same filtration. -/
theorem isContinuousSemimartingale_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {X : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X) :
    IsContinuousSemimartingale 𝓕 Q X := by
  obtain ⟨M, A, C, -, -, hQ⟩ :=
    exists_isContinuousSemimartingaleDecomposition_of_isLocalDensity h𝓕 hZ hZc hX
  exact ⟨_, _, hQ⟩

end SemimartingaleDecomposition

section Covariation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-- Convergence in measure for a finite measure transfers along absolute continuity of measures. -/
private lemma tendstoInMeasure_of_absolutelyContinuous {E : Type*} [PseudoEMetricSpace E]
    (hQP : Q ≪ P) {f : ℕ → Ω → E} {g : Ω → E} (hf : ∀ n, StronglyMeasurable[m] (f n))
    (h : TendstoInMeasure P f atTop g) : TendstoInMeasure Q f atTop g := by
  rw [exists_seq_tendstoInMeasure_atTop_iff (fun n ↦ (hf n).aestronglyMeasurable)]
  intro ns hns
  obtain ⟨ns', hns', haeP⟩ :=
    (exists_seq_tendstoInMeasure_atTop_iff (fun n ↦ (hf n).aestronglyMeasurable)).mp h ns hns
  exact ⟨ns', hns', hQP.ae_le haeP⟩

/-- [kallenberg2021], Proposition 19.21 (i), `[X]_P = [X]_Q` almost surely for `Q`, and more
generally `[X, Y]_P = [X, Y]_Q`. If `C` is a version of `[X, Y]` for `P`, then the versions of
`[X, Y]` for `Q` are the processes equal to `C` almost surely for `Q`, at all times together. The
covariation for `Q` is taken for the filtration completed for `Q`. -/
theorem isSemimartingaleCovariation_completed_iff_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {X Y C : ℝ≥0 → Ω → ℝ} (hC : IsSemimartingaleCovariation 𝓕 P X Y C)
    (C' : ℝ≥0 → Ω → ℝ) :
    IsSemimartingaleCovariation (𝓕.completed Q) Q.completion X Y C' ↔ Indistinguishable Q C' C := by
  have hC_saved : IsSemimartingaleCovariation 𝓕 P X Y C := hC
  obtain ⟨M, A, N, B, hXdec, hYdec, hCov⟩ := hC
  have hQP : Q ≪ P := (absolutelyContinuous_and_uniformIntegrable_of_isLocalDensity h𝓕 hZ).1
  have hXsemP : IsContinuousSemimartingale 𝓕 P X := ⟨M, A, hXdec⟩
  have hYsemP : IsContinuousSemimartingale 𝓕 P Y := ⟨N, B, hYdec⟩
  have hXQ : IsContinuousSemimartingale 𝓕 Q X :=
    isContinuousSemimartingale_of_isLocalDensity h𝓕 hZ hZc hXsemP
  have hYQ : IsContinuousSemimartingale 𝓕 Q Y :=
    isContinuousSemimartingale_of_isLocalDensity h𝓕 hZ hZc hYsemP
  have hcomp :=
    isRightContinuous_completed_and_isContinuousLocalMartingale_completed (Q := Q) (𝓕 := 𝓕)
  have nodeRightContinuousCompleted : (𝓕.completed Q).IsRightContinuous := hcomp.1
  have nodeProbabilityMeasureCompletion : IsProbabilityMeasure Q.completion :=
    ⟨(Measure.completion_apply Q Set.univ).trans measure_univ⟩
  have hXcomp : IsContinuousSemimartingale (𝓕.completed Q) Q.completion X := (hcomp.2.2 X).2 hXQ
  have hYcomp : IsContinuousSemimartingale (𝓕.completed Q) Q.completion Y := (hcomp.2.2 Y).2 hYQ
  have huniq := exists_isSemimartingaleCovariation_and_unique (P := Q.completion) (𝓕 := 𝓕.completed Q)
    hcomp.2.1 hXcomp hYcomp
  obtain ⟨C₁, hC₁⟩ := huniq.1
  have hC₁_saved : IsSemimartingaleCovariation (𝓕.completed Q) Q.completion X Y C₁ := hC₁
  obtain ⟨M₁, A₁, N₁, B₁, hXdec₁, hYdec₁, hCov₁⟩ := hC₁
  -- The same partition sums converge to `C t` for `P` and to `C₁ t` for `Q.completion`.
  have hpoint : ∀ t : ℝ≥0, C t =ᵐ[Q] C₁ t := by
    intro t
    let F : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range (2 ^ n),
      (X (dyadicPartition t n (k + 1)) ω - X (dyadicPartition t n k) ω) *
        (Y (dyadicPartition t n (k + 1)) ω - Y (dyadicPartition t n k) ω)
    have hFP : TendstoInMeasure P F atTop (fun ω ↦ C t ω) :=
      tendstoInMeasure_sum_increments h𝓕 hC_saved (fun n ↦ dyadicPartition_zero t n)
        (fun n ↦ dyadicPartition_top t n) (fun n k _ ↦ dyadicPartition_mono t n (Nat.le_succ k))
        (tendsto_dyadicPartition_mesh t)
    have hFmeas : ∀ n, StronglyMeasurable[m] (F n) := by
      intro n
      have hXmeas : ∀ s : ℝ≥0, StronglyMeasurable[m] (X s) := fun s ↦
        (hXdec.adapted s).stronglyMeasurable.mono (𝓕.le s)
      have hYmeas : ∀ s : ℝ≥0, StronglyMeasurable[m] (Y s) := fun s ↦
        (hYdec.adapted s).stronglyMeasurable.mono (𝓕.le s)
      let g : ℕ → Ω → ℝ := fun k ω ↦
        (X (dyadicPartition t n (k + 1)) ω - X (dyadicPartition t n k) ω) *
          (Y (dyadicPartition t n (k + 1)) ω - Y (dyadicPartition t n k) ω)
      have hg : ∀ k, StronglyMeasurable[m] (g k) := fun k ↦
        ((hXmeas (dyadicPartition t n (k + 1))).sub (hXmeas (dyadicPartition t n k))).mul
          ((hYmeas (dyadicPartition t n (k + 1))).sub (hYmeas (dyadicPartition t n k)))
      have hsum : StronglyMeasurable[m] (∑ k ∈ Finset.range (2 ^ n), g k) :=
        Finset.stronglyMeasurable_sum (Finset.range (2 ^ n)) fun k _ ↦ hg k
      have hEq : (∑ k ∈ Finset.range (2 ^ n), g k) = fun ω ↦ ∑ k ∈ Finset.range (2 ^ n), g k ω := by
        funext ω
        simp only [Finset.sum_apply]
      rw [hEq] at hsum
      simpa only [F, g] using hsum
    have hFQ : TendstoInMeasure Q F atTop (fun ω ↦ C t ω) :=
      tendstoInMeasure_of_absolutelyContinuous hQP hFmeas hFP
    have hFQcomp : TendstoInMeasure Q.completion F atTop (fun ω ↦ C₁ t ω) :=
      tendstoInMeasure_sum_increments hcomp.2.1 (C := C₁) hC₁_saved (fun n ↦ dyadicPartition_zero t n)
        (fun n ↦ dyadicPartition_top t n) (fun n k _ ↦ dyadicPartition_mono t n (Nat.le_succ k))
        (tendsto_dyadicPartition_mesh t)
    exact tendstoInMeasure_ae_unique hFQ hFQcomp
  have hCcQ : ∀ᵐ ω ∂Q, Continuous fun t ↦ C t ω := hQP.ae_le hCov.continuous
  have hC₁cQ : ∀ᵐ ω ∂Q, Continuous fun t ↦ C₁ t ω := ae_completion_iff.mp hCov₁.continuous
  have hC₁C : Indistinguishable Q C₁ C :=
    (indistinguishable_of_forall_ae_eq hCcQ hC₁cQ hpoint).symm
  constructor
  · intro hC'
    have hC'C₁ : Indistinguishable Q.completion C' C₁ := huniq.2 C' C₁ hC' hC₁_saved
    have hC'C₁Q : Indistinguishable Q C' C₁ := indistinguishable_completion_iff.mp hC'C₁
    exact hC'C₁Q.trans hC₁C
  · intro hC'C
    have hC₁C'Q : Indistinguishable Q C₁ C' := hC₁C.trans hC'C.symm
    have hC₁C'comp : Indistinguishable Q.completion C₁ C' := indistinguishable_completion_iff.mpr hC₁C'Q
    exact isSemimartingaleCovariation_congr hcomp.2.1 hC₁_saved
      (Indistinguishable.refl Q.completion X) (Indistinguishable.refl Q.completion Y) hC₁C'comp

end Covariation

end Kallenberg.Internal.BrownianCalculus
