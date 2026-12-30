/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Probability.StrongLaw
public import Kallenberg.Internal.Measure.OrbitMeasures
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.ConditionalProductLaws

/-! # Auxiliary results: Law of large numbers, uniqueness of the directing measure

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.DeFinetti`: the joint law of
a conditionally i.i.d. family and its directing measure, the law of large numbers, the uniqueness of
the directing measure, its identification as a conditional law given the invariant σ-field, and the
exchangeable pair that is not mixed i.i.d. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.Exchangeability

section JointLaw

variable {Ω ι S : Type*} [MeasurableSpace S] {𝓖 m : MeasurableSpace Ω} {P : Measure Ω}

/-- A family that is conditionally i.i.d. with the law `η` given some σ-field is directed by `η`. -/
theorem isIIDDirectedBy_of_isConditionallyIID [IsProbabilityMeasure P] {X : ι → Ω → S} {η : Ω → Measure S}
    (h : IsConditionallyIID 𝓖 X η P) : IsIIDDirectedBy X η P := by
  have hη : Measurable[m] η := h.measurable.mono h.le le_rfl
  have hηc : Measurable[MeasurableSpace.comap η inferInstance] η := comap_measurable η
  have hν1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (Measure.infinitePi fun _ : ι ↦ η ω) := by
    filter_upwards [h.ae_isProbabilityMeasure] with ω hω
    infer_instance
  refine ⟨hη.comap_le, hηc, h.ae_isProbabilityMeasure, ?_⟩
  refine (hasConditionalLaw_iff_measure_inter_eq hη.comap_le h.hasConditionalLaw.aemeasurable
    (measurable_infinitePi_const.comp hηc) hν1).2 fun B hB G hG ↦ ?_
  exact (hasConditionalLaw_iff_measure_inter_eq h.le h.hasConditionalLaw.aemeasurable
    (measurable_infinitePi_const.comp h.measurable) hν1).1 h.hasConditionalLaw B hB G (h.measurable.comap_le G hG)

/-- A conditionally i.i.d. family has the conditional distribution `μ ↦ μ^∞` given its directing
measure, in the sense of `HasCondDistrib`. -/
private lemma exists_kernel_hasCondDistrib [IsProbabilityMeasure P] {X : ι → Ω → S} {η : Ω → Measure S}
    (h : IsConditionallyIID 𝓖 X η P) : ∃ κ : Kernel (Measure S) (ι → S), IsFiniteKernel κ ∧
      (∀ μ : Measure S, κ μ = Measure.infinitePi fun _ : ι ↦ μ) ∧ HasCondDistrib (fun ω i ↦ X i ω) η κ P := by
  let κ : Kernel (Measure S) (ι → S) := ⟨fun μ ↦ Measure.infinitePi fun _ : ι ↦ μ, measurable_infinitePi_const⟩
  refine ⟨κ, ⟨1, ENNReal.one_lt_top, fun μ ↦ ?_⟩, fun _ ↦ rfl,
    (isIIDDirectedBy_iff_hasCondDistrib (κ := κ) (h.measurable.mono h.le le_rfl) h.ae_isProbabilityMeasure fun _ ↦ rfl).1
      (isIIDDirectedBy_of_isConditionallyIID h)⟩
  change Measure.infinitePi (fun _ : ι ↦ μ) Set.univ ≤ 1
  by_cases hμ : ∀ _ : ι, IsProbabilityMeasure μ
  · exact prob_le_one
  · rw [Measure.infinitePi, dite_eq_right hμ]
    simp

/-- Joint law of the directing measure and the family, for functions: if `X` is conditionally i.i.d.
with the law `η`, then `E F (η, X) = E ∫ F (η, x) η^∞(dx)` for all measurable `F ≥ 0`. -/
theorem lintegral_prodMk_of_isConditionallyIID [IsProbabilityMeasure P] {X : ι → Ω → S} {η : Ω → Measure S}
    (h : IsConditionallyIID 𝓖 X η P) {F : Measure S × (ι → S) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (η ω, fun i ↦ X i ω) ∂P = ∫⁻ ω, ∫⁻ x, F (η ω, x) ∂(Measure.infinitePi fun _ : ι ↦ η ω) ∂P := by
  obtain ⟨κ, hκfin, hκ, hc⟩ := exists_kernel_hasCondDistrib h
  rw [← lintegral_map' hF.aemeasurable hc.aemeasurable, hc.map_eq, Measure.lintegral_compProd hF,
    lintegral_map hF.lintegral_kernel_prod_right' (h.measurable.mono h.le le_rfl)]
  simp only [hκ]

/-- Joint law of the directing measure and the family: if `X` is conditionally i.i.d. with the law
`η`, then `P ((η, X) ∈ D) = ∫ η^∞ {x | (η, x) ∈ D} dP` for all measurable `D`. -/
theorem measure_prodMk_mem_of_isConditionallyIID [IsProbabilityMeasure P] {X : ι → Ω → S} {η : Ω → Measure S}
    (h : IsConditionallyIID 𝓖 X η P) {D : Set (Measure S × (ι → S))} (hD : MeasurableSet D) :
    P {ω | (η ω, fun i ↦ X i ω) ∈ D} = ∫⁻ ω, Measure.infinitePi (fun _ : ι ↦ η ω) {x | (η ω, x) ∈ D} ∂P := by
  obtain ⟨κ, hκfin, hκ, hc⟩ := exists_kernel_hasCondDistrib h
  have h1 := Measure.map_apply_of_aemeasurable hc.aemeasurable hD
  rw [hc.map_eq, Measure.compProd_apply hD,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hD) (h.measurable.mono h.le le_rfl)] at h1
  simp only [hκ] at h1
  exact h1.symm

/-- If `X` is conditionally i.i.d. with the law `η`, and if for almost every `ω` a measurable
property `D` of the pair `(η ω, x)` holds for `η(ω)^∞`-almost every `x`, then `(η, X)` has the
property `D` almost surely. -/
theorem ae_prodMk_mem_of_isConditionallyIID [IsProbabilityMeasure P] {X : ι → Ω → S} {η : Ω → Measure S}
    (h : IsConditionallyIID 𝓖 X η P) {D : Set (Measure S × (ι → S))} (hD : MeasurableSet D)
    (hηD : ∀ᵐ ω ∂P, ∀ᵐ x ∂Measure.infinitePi fun _ : ι ↦ η ω, (η ω, x) ∈ D) :
    ∀ᵐ ω ∂P, (η ω, fun i ↦ X i ω) ∈ D := by
  rw [ae_iff]
  have h1 := measure_prodMk_mem_of_isConditionallyIID h hD.compl
  refine h1.trans ?_
  rw [lintegral_congr_ae (g := fun _ ↦ 0), lintegral_zero]
  filter_upwards [hηD] with ω hω
  exact ae_iff.1 hω

end JointLaw

section LawOfLargeNumbers

variable {S : Type*} [MeasurableSpace S]

/-- The proportion of the first `n` terms of `x` in `B` is a measurable function of the sequence
`x`. -/
private lemma measurable_average {B : Set S} (hB : MeasurableSet B) (n : ℕ) :
    Measurable fun x : ℕ → S ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ)) (x k) :=
  (Finset.measurable_sum _ fun k _ ↦ (measurable_const.indicator hB).comp (measurable_pi_apply k)).const_mul _

/-- The law of large numbers for the proportion of the terms in `B` of an i.i.d. sequence with the
law `μ`, on the space of sequences. -/
theorem ae_tendsto_average_indicator_infinitePi (μ : Measure S) [IsProbabilityMeasure μ] {B : Set S} (hB : MeasurableSet B) :
    ∀ᵐ x ∂Measure.infinitePi fun _ : ℕ ↦ μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ)) (x k)) atTop (𝓝 (μ.real B)) := by
  have hf : Measurable (B.indicator fun _ ↦ (1 : ℝ)) := measurable_const.indicator hB
  have hev : ∀ i : ℕ, MeasurePreserving (fun x : ℕ → S ↦ x i) (Measure.infinitePi fun _ : ℕ ↦ μ) μ :=
    fun i ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) i
  have hint : Integrable (B.indicator fun _ ↦ (1 : ℝ)) μ := (integrable_const 1).indicator hB
  have h := strong_law_ae_real (μ := Measure.infinitePi fun _ : ℕ ↦ μ)
    (fun (i : ℕ) (x : ℕ → S) ↦ B.indicator (fun _ ↦ (1 : ℝ)) (x i))
    ((hev 0).integrable_comp_of_integrable hint)
    (fun i j hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ ↦ B.indicator fun _ ↦ (1 : ℝ)) fun _ ↦ hf).indepFun hij)
    (fun i ↦ ⟨(hf.comp (measurable_pi_apply i)).aemeasurable, (hf.comp (measurable_pi_apply 0)).aemeasurable, by
      have h1 : ∀ i : ℕ, (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun x ↦ B.indicator (fun _ ↦ (1 : ℝ)) (x i)) =
          μ.map (B.indicator fun _ ↦ (1 : ℝ)) := fun i ↦
        (Measure.map_map hf (measurable_pi_apply i)).symm.trans (by rw [(hev i).map_eq])
      rw [h1, h1]⟩)
  have hE : ∫ x : ℕ → S, B.indicator (fun _ ↦ (1 : ℝ)) (x 0) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) = μ.real B := by
    have h2 := integral_map (μ := Measure.infinitePi fun _ : ℕ ↦ μ) (hev 0).aemeasurable
      (f := B.indicator fun _ ↦ (1 : ℝ)) hf.aestronglyMeasurable
    rw [← h2, (hev 0).map_eq, integral_indicator_const _ hB, smul_eq_mul, mul_one]
  rw [hE] at h
  filter_upwards [h] with x hx
  exact hx.congr fun n ↦ by rw [div_eq_inv_mul]

variable {Ω : Type*} {𝓖 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Step for [kallenberg2021], Theorem 27.2: the law of large numbers for a sequence that is
conditionally i.i.d. with the law `η` given any σ-field: the proportion of the terms
`ξ 0, …, ξ (n - 1)` in `B` tends to `η B` almost surely. The sequence `ξ` is only almost everywhere
measurable, which is part of the hypothesis. -/
theorem ae_tendsto_average_indicator_of_isConditionallyIID {ξ : ℕ → Ω → S} {η : Ω → Measure S} (hη : IsConditionallyIID 𝓖 ξ η P)
    {B : Set S} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ)) (ξ k ω)) atTop
      (𝓝 ((η ω).real B)) := by
  have hD : MeasurableSet {p : Measure S × (ℕ → S) | Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ)) (p.2 k)) atTop (𝓝 (p.1.real B))} :=
    measurableSet_tendsto_fun (fun n ↦ (measurable_average hB n).comp measurable_snd)
      ((Measure.measurable_coe hB).ennreal_toReal.comp measurable_fst)
  exact ae_prodMk_mem_of_isConditionallyIID hη hD
    (hη.ae_isProbabilityMeasure.mono fun ω _ ↦ ae_tendsto_average_indicator_infinitePi (η ω) hB)

/-- [kallenberg2021], proof of Theorem 27.2: by the law of large numbers, the proportion of the
terms `ξ 0, …, ξ (n - 1)` in `B` tends to `η B` almost surely. The space `S` is any measurable
space. -/
theorem ae_tendsto_average_indicator_of_isIIDDirectedBy {ξ : ℕ → Ω → S} {η : Ω → Measure S}
    (hη : IsIIDDirectedBy ξ η P) {B : Set S} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ)) (ξ k ω)) atTop
      (𝓝 ((η ω).real B)) :=
  ae_tendsto_average_indicator_of_isConditionallyIID hη hB

/-- Step for [kallenberg2021], Theorem 27.2, last assertion: if a sequence is conditionally i.i.d.
with the laws `η` and `η'`, given two σ-fields that may differ, then `η = η'` almost surely. The
σ-field of `S` is countably generated. -/
theorem ae_eq_of_isConditionallyIID [MeasurableSpace.CountablyGenerated S] {𝓖' : MeasurableSpace Ω} {ξ : ℕ → Ω → S}
    {η η' : Ω → Measure S} (hη : IsConditionallyIID 𝓖 ξ η P) (hη' : IsConditionallyIID 𝓖' ξ η' P) : η =ᵐ[P] η' := by
  obtain ⟨C, hCc, hCpi, hCgen⟩ := Kallenberg.Internal.Measure.exists_countable_isPiSystem_generateFrom S
  have hCm : ∀ B ∈ C, MeasurableSet B := fun B hB ↦ by
    rw [hCgen]
    exact MeasurableSpace.measurableSet_generateFrom hB
  have hall : ∀ᵐ ω ∂P, ∀ B ∈ C, (η ω).real B = (η' ω).real B := by
    rw [ae_ball_iff hCc]
    intro B hB
    filter_upwards [ae_tendsto_average_indicator_of_isConditionallyIID hη (hCm B hB),
      ae_tendsto_average_indicator_of_isConditionallyIID hη' (hCm B hB)] with ω h1 h2
    exact tendsto_nhds_unique h1 h2
  filter_upwards [hall, hη.ae_isProbabilityMeasure, hη'.ae_isProbabilityMeasure] with ω h h1 h2
  refine ext_of_generate_finite C hCgen hCpi (fun B hB ↦ ?_) (by rw [measure_univ, measure_univ])
  exact (measureReal_eq_measureReal_iff).1 (h B hB)

/-- [kallenberg2021], Theorem 27.2, last assertion: the directing random measure is almost surely
unique. It is enough that the σ-field of `S` is countably generated, as in a Borel space. -/
theorem ae_eq_of_isIIDDirectedBy [MeasurableSpace.CountablyGenerated S] {ξ : ℕ → Ω → S} {η η' : Ω → Measure S} (hη : IsIIDDirectedBy ξ η P)
    (hη' : IsIIDDirectedBy ξ η' P) : η =ᵐ[P] η' :=
  ae_eq_of_isConditionallyIID hη hη'

end LawOfLargeNumbers

section InvariantField

variable {S : Type*} [MeasurableSpace S]

omit [MeasurableSpace S] in
/-- The averages of a bounded function along a sequence and along the shifted sequence have the same
limits. -/
private lemma tendsto_average_shiftPath_iff {f : S → ℝ} (hf : ∀ s, |f s| ≤ 1) (x : ℕ → S) (l : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (shiftPath 1 x k)) atTop (𝓝 l) ↔
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (x k)) atTop (𝓝 l) := by
  have hdiff : ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (shiftPath 1 x k) =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (x k) + (n : ℝ)⁻¹ * (f (x n) - f (x 0)) := by
    intro n
    have h1 := Finset.sum_range_succ (fun k ↦ f (x k)) n
    rw [Finset.sum_range_succ'] at h1
    have h2 : ∑ k ∈ Finset.range n, f (shiftPath 1 x k) = ∑ k ∈ Finset.range n, f (x (k + 1)) := rfl
    rw [h2, ← mul_add, eq_sub_of_add_eq h1]
    ring
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (f (x n) - f (x 0))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ ↦ (n : ℝ)⁻¹ * 2) (fun n ↦ ?_)
      (by simpa using tendsto_inv_atTop_nhds_zero_nat.mul_const (2 : ℝ))
    rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹), Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := abs_le.1 (hf (x n))
    have h2 := abs_le.1 (hf (x 0))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  simp only [hdiff]
  constructor
  · intro h
    simpa using h.sub h0
  · intro h
    simpa using h.add h0

/-- The limit of the proportion of the terms in `B` (with an arbitrary value if there is no limit)
is measurable for the invariant σ-field of the space of sequences. -/
private lemma measurable_limUnder_average {B : Set S} (hB : MeasurableSet B) :
    Measurable[MeasurableSpace.invariants (shiftPath 1 : (ℕ → S) → ℕ → S)] fun x : ℕ → S ↦
      limUnder atTop fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ)) (x k) := by
  refine MeasurableSpace.measurable_invariants_dom.2 ⟨(StronglyMeasurable.limUnder fun n ↦ (measurable_average hB n).stronglyMeasurable).measurable,
    fun s _ ↦ ?_⟩
  congr 1
  funext x
  have hbd : ∀ s, |B.indicator (fun _ ↦ (1 : ℝ)) s| ≤ 1 := fun s ↦ by
    by_cases hs : s ∈ B <;> simp [hs]
  have h : (fun l ↦ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ)) (shiftPath 1 x k))
      atTop (𝓝 l)) =
      fun l ↦ Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ)) (x k)) atTop (𝓝 l) :=
    funext fun l ↦ propext (tendsto_average_shiftPath_iff hbd x l)
  exact congrArg Classical.epsilon h

/-- Under the law `μ^∞`, the first term is independent of the shift invariant events. -/
private lemma infinitePi_eval_zero_inter_of_shift_invariant (μ : Measure S) [IsProbabilityMeasure μ] {B : Set S} (hB : MeasurableSet B)
    {C : Set (ℕ → S)} (hC : MeasurableSet C) (hinv : shiftPath 1 ⁻¹' C = C) :
    (Measure.infinitePi fun _ : ℕ ↦ μ) ((fun x ↦ x 0) ⁻¹' B ∩ C) = μ B * (Measure.infinitePi fun _ : ℕ ↦ μ) C := by
  have hind : iIndepFun (fun (i : ℕ) (x : ℕ → S) ↦ x i) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have h0 : MeasurableSet[⨆ i ∈ ({0} : Set ℕ), MeasurableSpace.comap (fun x : ℕ → S ↦ x i) inferInstance]
      ((fun x : ℕ → S ↦ x 0) ⁻¹' B) :=
    le_iSup₂ (f := fun i (_ : i ∈ ({0} : Set ℕ)) ↦ MeasurableSpace.comap (fun x : ℕ → S ↦ x i) inferInstance) 0 rfl _ ⟨B, hB, rfl⟩
  have h1 : MeasurableSet[⨆ i ∈ Set.Ici 1, MeasurableSpace.comap (fun x : ℕ → S ↦ x i) inferInstance]
      ((shiftPath 1 : (ℕ → S) → ℕ → S) ⁻¹' C) := by
    refine (@Measurable.of_eval _ _ _ (_) _ _ fun i ↦ ?_) hC
    refine Measurable.mono (comap_measurable _) ?_ le_rfl
    exact le_iSup₂ (f := fun i (_ : i ∈ Set.Ici 1) ↦ MeasurableSpace.comap (fun x : ℕ → S ↦ x i) inferInstance) (i + 1)
      (Nat.le_add_left 1 i)
  have hI := indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hind.iIndep (S := {0}) (T := Set.Ici 1) (by simp)
  have h2 := (Indep_iff _ _ _).1 hI _ _ h0 h1
  rw [hinv] at h2
  rw [h2, (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) 0).measure_preimage hB.nullMeasurableSet]

variable {Ω : Type*} {𝓖 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Theorem 27.2, last assertion: if `ξ` is conditionally i.i.d. with the law `η`
given any σ-field, then `η` is the conditional law of the first term `ξ 0` given the invariant
σ-field of `ξ`. -/
theorem hasConditionalLaw_shiftInvariantField_of_isConditionallyIID {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable[m] (ξ k)) {η : Ω → Measure S}
    (hη : IsConditionallyIID 𝓖 ξ η P) : HasConditionalLaw (shiftInvariantField ξ) (ξ 0) η P := by
  have hξm : Measurable[m] fun ω k ↦ ξ k ω := measurable_pi_iff.2 hξ
  have hηm : Measurable[m] η := hη.measurable.mono hη.le le_rfl
  have hle : shiftInvariantField ξ ≤ m := by
    rintro _ ⟨C, hC, rfl⟩
    exact hξm hC.1
  refine ⟨(hξ 0).aemeasurable, fun B hB ↦ ?_⟩
  have hηB : Measurable[m] fun ω ↦ η ω B := (Measure.measurable_coe hB).comp hηm
  have hint : Integrable (fun ω ↦ (η ω).real B) P := by
    refine Integrable.of_bound hηB.ennreal_toReal.aestronglyMeasurable 1 ?_
    filter_upwards [hη.ae_isProbabilityMeasure] with ω hω
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hkey : ∀ C : Set (ℕ → S), MeasurableSet C → shiftPath 1 ⁻¹' C = C →
      ∫⁻ ω in (fun ω k ↦ ξ k ω) ⁻¹' C, η ω B ∂P = P (ξ 0 ⁻¹' B ∩ (fun ω k ↦ ξ k ω) ⁻¹' C) := by
    intro C hC hinv
    have hF : Measurable ((Set.univ ×ˢ C).indicator fun p : Measure S × (ℕ → S) ↦ p.1 B) :=
      ((Measure.measurable_coe hB).comp measurable_fst).indicator (MeasurableSet.univ.prod hC)
    have hD : MeasurableSet {p : Measure S × (ℕ → S) | p.2 ∈ (fun x ↦ x 0) ⁻¹' B ∩ C} :=
      measurable_snd ((measurable_pi_apply 0 hB).inter hC)
    have h1 := lintegral_prodMk_of_isConditionallyIID hη hF
    have h2 := measure_prodMk_mem_of_isConditionallyIID hη hD
    have h3 : ∫⁻ ω in (fun ω k ↦ ξ k ω) ⁻¹' C, η ω B ∂P =
        ∫⁻ ω, (Set.univ ×ˢ C).indicator (fun p : Measure S × (ℕ → S) ↦ p.1 B) (η ω, fun k ↦ ξ k ω) ∂P := by
      rw [← lintegral_indicator (hξm hC)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases h : (fun k ↦ ξ k ω) ∈ C <;> simp [Set.indicator, h]
    rw [h3, h1]
    refine Eq.trans (lintegral_congr_ae ?_) h2.symm
    filter_upwards [hη.ae_isProbabilityMeasure] with ω hω
    have h4 : ∀ x : ℕ → S, (Set.univ ×ˢ C).indicator (fun p : Measure S × (ℕ → S) ↦ p.1 B) (η ω, x) =
        C.indicator (fun _ ↦ η ω B) x := fun x ↦ by
      by_cases h : x ∈ C <;> simp [Set.indicator, h]
    simp only [h4]
    rw [lintegral_indicator_const hC]
    exact (infinitePi_eval_zero_inter_of_shift_invariant (η ω) hB hC hinv).symm
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle ((integrable_const 1).indicator (hξ 0 hB)) (fun G _ _ ↦ hint.integrableOn)
    (fun G hG _ ↦ ?_) ?_).symm
  · obtain ⟨C, hC, rfl⟩ := hG
    have h5 := integral_toReal (μ := P.restrict ((fun ω k ↦ ξ k ω) ⁻¹' C)) hηB.aemeasurable (by
      filter_upwards [ae_restrict_of_ae hη.ae_isProbabilityMeasure] with ω hω
      exact measure_lt_top _ _)
    refine h5.trans ?_
    rw [hkey C hC.1 hC.2, integral_indicator (hξ 0 hB), setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
      Measure.restrict_apply (hξ 0 hB)]
  · have hg : Measurable[shiftInvariantField ξ] fun ω ↦
        limUnder atTop fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B.indicator (fun _ ↦ (1 : ℝ)) (ξ k ω) := by
      intro s hs
      exact ⟨_, measurable_limUnder_average hB hs, rfl⟩
    refine ⟨_, hg.stronglyMeasurable, ?_⟩
    filter_upwards [ae_tendsto_average_indicator_of_isConditionallyIID hη hB] with ω hω
    exact hω.limUnder_eq.symm

/-- [kallenberg2021], Theorem 27.2, last assertion: the directing random measure is the conditional
law of the first term `ξ 0` given the invariant σ-field of `ξ`. This holds in any measurable space.
-/
theorem hasConditionalLaw_shiftInvariantField_of_isIIDDirectedBy {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable[m] (ξ k))
    {η : Ω → Measure S} (hη : IsIIDDirectedBy ξ η P) : HasConditionalLaw (shiftInvariantField ξ) (ξ 0) η P :=
  hasConditionalLaw_shiftInvariantField_of_isConditionallyIID hξ hη

end InvariantField

section FiniteSequences

/-- [kallenberg2021], before Lemma 27.5: Theorem 27.2 fails for finite sequences. There are two
exchangeable random variables, for example `(1, -1)` or `(-1, 1)` with probability `1/2` each, that
are not mixed i.i.d. -/
theorem exists_isExchangeable_not_isMixedIID :
    ∃ Q : Measure (Fin 2 → ℝ), IsProbabilityMeasure Q ∧ IsExchangeable (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i) Q ∧
      ¬ IsMixedIID (fun (i : Fin 2) (x : Fin 2 → ℝ) ↦ x i) Q := by
  let Q : Measure (Fin 2 → ℝ) := (2⁻¹ : ℝ≥0∞) • Measure.dirac ![1, -1] + (2⁻¹ : ℝ≥0∞) • Measure.dirac ![-1, 1]
  have hperm : ∀ π : Equiv.Perm (Fin 2), Q.map (fun x i ↦ x (π i)) = Q := by
    intro π
    have hm : Measurable fun (x : Fin 2 → ℝ) (i : Fin 2) ↦ x (π i) := Measurable.of_eval fun i ↦ measurable_pi_apply (π i)
    have hπ : π = 1 ∨ π = Equiv.swap 0 1 := by
      clear hm
      revert π
      decide
    rcases hπ with rfl | rfl
    · exact Measure.map_id
    · have e1 : (fun i ↦ (![1, -1] : Fin 2 → ℝ) (Equiv.swap 0 1 i)) = ![-1, 1] := by
        funext i
        fin_cases i <;> simp
      have e2 : (fun i ↦ (![-1, 1] : Fin 2 → ℝ) (Equiv.swap 0 1 i)) = ![1, -1] := by
        funext i
        fin_cases i <;> simp
      simp only [Q]
      rw [Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul, Measure.map_dirac' hm, Measure.map_dirac' hm, e1, e2, add_comm]
      all_goals exact hm.aemeasurable
  refine ⟨Q, ⟨?_⟩, ?_, ?_⟩
  · simp [Q, ENNReal.inv_two_add_inv_two]
  · rintro _ ⟨π, rfl⟩ _ ⟨τ, rfl⟩
    exact ⟨(Measurable.of_eval fun i ↦ measurable_pi_apply (π i)).aemeasurable,
      (Measurable.of_eval fun i ↦ measurable_pi_apply (τ i)).aemeasurable, (hperm π).trans (hperm τ).symm⟩
  · rintro ⟨-, R, hR, hmap⟩
    have hpos : MeasurableSet (Set.Ioi (0 : ℝ)) := measurableSet_Ioi
    have hbox : ∀ s : Finset (Fin 2), Q ((s : Set (Fin 2)).pi fun _ ↦ Set.Ioi 0) =
        ∫⁻ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Set.Ioi 0) ^ s.card ∂R := by
      intro s
      have hs : MeasurableSet ((s : Set (Fin 2)).pi fun _ ↦ Set.Ioi (0 : ℝ)) := .pi s.countable_toSet fun _ _ ↦ hpos
      have hQ : Q = R.bind fun μ ↦ Measure.infinitePi fun _ : Fin 2 ↦ (μ : Measure ℝ) := Measure.map_id.symm.trans hmap
      rw [hQ, Measure.bind_apply hs measurable_infinitePi_const_coe.aemeasurable]
      refine lintegral_congr fun μ ↦ ?_
      rw [Measure.infinitePi_pi _ fun _ _ ↦ hpos, Finset.prod_const]
    have hm : Measurable fun μ : ProbabilityMeasure ℝ ↦ (μ : Measure ℝ) (Set.Ioi 0) :=
      (Measure.measurable_coe hpos).comp measurable_subtype_coe
    have h2 := hbox {0, 1}
    have h1 := hbox {0}
    have hs2 : MeasurableSet ((({0, 1} : Finset (Fin 2)) : Set (Fin 2)).pi fun _ ↦ Set.Ioi (0 : ℝ)) :=
      .pi (Finset.countable_toSet _) fun _ _ ↦ hpos
    have hs1 : MeasurableSet ((({0} : Finset (Fin 2)) : Set (Fin 2)).pi fun _ ↦ Set.Ioi (0 : ℝ)) :=
      .pi (Finset.countable_toSet _) fun _ _ ↦ hpos
    have hQ2 : Q ((({0, 1} : Finset (Fin 2)) : Set (Fin 2)).pi fun _ ↦ Set.Ioi (0 : ℝ)) = 0 := by
      simp only [Q, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs2]
      simp [Set.indicator]
    have hQ1 : Q ((({0} : Finset (Fin 2)) : Set (Fin 2)).pi fun _ ↦ Set.Ioi (0 : ℝ)) = 2⁻¹ := by
      simp only [Q, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ hs1]
      simp [Set.indicator]
    rw [hQ2] at h2
    rw [hQ1] at h1
    have h0 := (lintegral_eq_zero_iff (hm.pow_const _)).1 h2.symm
    have h3 : ∫⁻ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) (Set.Ioi 0) ^ ({0} : Finset (Fin 2)).card ∂R = 0 := by
      rw [lintegral_eq_zero_iff (hm.pow_const _)]
      filter_upwards [h0] with μ hμ
      have h4 : (μ : Measure ℝ) (Set.Ioi 0) = 0 := eq_zero_of_pow_eq_zero hμ
      simp [h4]
    rw [h3] at h1
    simp at h1

end FiniteSequences

end Kallenberg.Internal.Exchangeability
