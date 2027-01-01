/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.Conditioning.Extension
public import Kallenberg.Internal.JumpProcess.Paths
public import Kallenberg.JumpProcess.MeasurableDiagonal
public import Mathlib.Tactic.DeriveCountable

/-! # Proofs for `Kallenberg.ErgodicTheory.PathwiseShiftCoupling`

The statements are in `Kallenberg.ErgodicTheory.PathwiseShiftCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory.PathwiseShiftCoupling

/-! ### 25.25: a change of variables in the time -/

section Coupling

/-- Fubini and the change of variables `t = T + r`. -/
private lemma setLIntegral_measure_shift_eq {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → ℝ≥0} (hT : Measurable T) {Z : Ω × ℝ≥0 → E} (hZ : Measurable Z) {D : Set E} (hD : MeasurableSet D) {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ t in B, P {ω | (T ω : ℝ) ≤ t ∧ Z (ω, (t - T ω).toNNReal) ∈ D} =
      ∫⁻ r : ℝ, P {ω | r + T ω ∈ B ∧ 0 ≤ r ∧ Z (ω, r.toNNReal) ∈ D} := by
  have hT' : Measurable fun p : ℝ × Ω ↦ (T p.2 : ℝ) := (hT.comp measurable_snd).coe_nnreal_real
  let A : Set (ℝ × Ω) := {p | p.1 ∈ B ∧ (T p.2 : ℝ) ≤ p.1 ∧ Z (p.2, (p.1 - T p.2).toNNReal) ∈ D}
  let A' : Set (ℝ × Ω) := {p | p.1 + T p.2 ∈ B ∧ 0 ≤ p.1 ∧ Z (p.2, p.1.toNNReal) ∈ D}
  have hA : MeasurableSet A :=
    (measurable_fst hB).inter ((measurableSet_le hT' measurable_fst).inter
      ((hZ.comp (measurable_snd.prodMk (measurable_fst.sub hT').real_toNNReal)) hD))
  have hA' : MeasurableSet A' :=
    ((measurable_fst.add hT') hB).inter ((measurableSet_le measurable_const measurable_fst).inter
      ((hZ.comp (measurable_snd.prodMk measurable_fst.real_toNNReal)) hD))
  have h1 : ∫⁻ t in B, P {ω | (T ω : ℝ) ≤ t ∧ Z (ω, (t - T ω).toNNReal) ∈ D} = ∫⁻ t : ℝ, ∫⁻ ω, A.indicator 1 (t, ω) ∂P := by
    rw [← lintegral_indicator hB]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ B
    · rw [Set.indicator_of_mem ht]
      change _ = ∫⁻ ω, (Prod.mk t ⁻¹' A).indicator 1 ω ∂P
      rw [lintegral_indicator_one (measurable_prodMk_left hA)]
      congr 1
      ext ω
      simp [A, ht]
    · rw [Set.indicator_of_notMem ht]
      symm
      simp [A, ht]
  have h2 : ∫⁻ r : ℝ, P {ω | r + T ω ∈ B ∧ 0 ≤ r ∧ Z (ω, r.toNNReal) ∈ D} = ∫⁻ r : ℝ, ∫⁻ ω, A'.indicator 1 (r, ω) ∂P := by
    refine lintegral_congr fun r ↦ ?_
    change _ = ∫⁻ ω, (Prod.mk r ⁻¹' A').indicator 1 ω ∂P
    rw [lintegral_indicator_one (measurable_prodMk_left hA')]
    rfl
  have hm : Measurable (A.indicator (1 : ℝ × Ω → ℝ≥0∞)) := measurable_one.indicator hA
  have hm' : Measurable (A'.indicator (1 : ℝ × Ω → ℝ≥0∞)) := measurable_one.indicator hA'
  rw [h1, h2, lintegral_lintegral_swap (f := fun t ω ↦ A.indicator (1 : ℝ × Ω → ℝ≥0∞) (t, ω)) hm.aemeasurable,
    lintegral_lintegral_swap (f := fun t ω ↦ A'.indicator (1 : ℝ × Ω → ℝ≥0∞) (t, ω)) hm'.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  rw [← lintegral_sub_right_eq_self (fun r ↦ A'.indicator (1 : ℝ × Ω → ℝ≥0∞) (r, ω)) (T ω : ℝ)]
  refine lintegral_congr fun t ↦ ?_
  have hiff : (t, ω) ∈ A ↔ (t - (T ω : ℝ), ω) ∈ A' := by simp [A, A']
  by_cases h : (t, ω) ∈ A
  · simp [h, hiff.1 h]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' ↦ h (hiff.2 h')]

private lemma measurable_measure_shift {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : Ω → ℝ≥0} (hT : Measurable T) {Z : Ω × ℝ≥0 → E} (hZ : Measurable Z) {D : Set E} (hD : MeasurableSet D) :
    Measurable fun t : ℝ ↦ P {ω | (T ω : ℝ) ≤ t ∧ Z (ω, (t - T ω).toNNReal) ∈ D} := by
  have hT' : Measurable fun p : ℝ × Ω ↦ (T p.2 : ℝ) := (hT.comp measurable_snd).coe_nnreal_real
  have hA : MeasurableSet {p : ℝ × Ω | (T p.2 : ℝ) ≤ p.1 ∧ Z (p.2, (p.1 - T p.2).toNNReal) ∈ D} :=
    (measurableSet_le hT' measurable_fst).inter ((hZ.comp (measurable_snd.prodMk (measurable_fst.sub hT').real_toNNReal)) hD)
  exact measurable_measure_prodMk_left hA

private lemma add_toNNReal_sub {a : ℝ≥0} {t : ℝ} (h : (a : ℝ) ≤ t) : a + (t - a).toNNReal = t.toNNReal := by
  apply NNReal.coe_injective
  rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.2 h), Real.coe_toNNReal _ (a.2.trans h)]
  ring

/-- If `(T, Z_r)` and `(τ, V_r)` have the same law for every `r`, then for almost every `t` the
variables `Z_{t - T}` and `V_{t - τ}` have the same law on the events `T ≤ t` and `τ ≤ t`. -/
private lemma ae_forall_measure_shift_eq {Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E] [StandardBorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {T : Ω → ℝ≥0} (hT : Measurable T) {τ : Ω' → ℝ≥0}
    (hτ : Measurable τ) {Z : Ω × ℝ≥0 → E} (hZ : Measurable Z) {V : Ω' × ℝ≥0 → E} (hV : Measurable V)
    (h : ∀ r, IdentDistrib (fun ω ↦ (T ω, Z (ω, r))) (fun ω ↦ (τ ω, V (ω, r))) P P') :
    ∀ᵐ t : ℝ, ∀ D : Set E, MeasurableSet D →
      P {ω | (T ω : ℝ) ≤ t ∧ Z (ω, (t - T ω).toNNReal) ∈ D} = P' {ω | (τ ω : ℝ) ≤ t ∧ V (ω, (t - τ ω).toNNReal) ∈ D} := by
  have key : ∀ D : Set E, MeasurableSet D → ∀ᵐ t : ℝ,
      P {ω | (T ω : ℝ) ≤ t ∧ Z (ω, (t - T ω).toNNReal) ∈ D} = P' {ω | (τ ω : ℝ) ≤ t ∧ V (ω, (t - τ ω).toNNReal) ∈ D} := by
    intro D hD
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_measure_shift hT hZ hD) (measurable_measure_shift hτ hV hD) fun B hB _ ↦ ?_
    rw [setLIntegral_measure_shift_eq hT hZ hD hB, setLIntegral_measure_shift_eq hτ hV hD hB]
    refine lintegral_congr fun r ↦ ?_
    have hC : MeasurableSet {q : ℝ≥0 × E | r + q.1 ∈ B ∧ 0 ≤ r ∧ q.2 ∈ D} :=
      ((measurable_const.add measurable_fst.coe_nnreal_real) hB).inter ((MeasurableSet.const _).inter (measurable_snd hD))
    exact (h r.toNNReal).measure_mem_eq hC
  let e : E → ℝ := embeddingReal E
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal E
  have hall : ∀ᵐ t : ℝ, ∀ q : ℚ, P {ω | (T ω : ℝ) ≤ t ∧ Z (ω, (t - T ω).toNNReal) ∈ e ⁻¹' Set.Iic (q : ℝ)} =
      P' {ω | (τ ω : ℝ) ≤ t ∧ V (ω, (t - τ ω).toNNReal) ∈ e ⁻¹' Set.Iic (q : ℝ)} :=
    ae_all_iff.2 fun q ↦ key _ (he.measurable measurableSet_Iic)
  filter_upwards [hall, key _ MeasurableSet.univ] with t ht htu D hD
  have hZt : Measurable fun ω ↦ e (Z (ω, (t - T ω).toNNReal)) :=
    he.measurable.comp (hZ.comp (measurable_id.prodMk (measurable_const.sub hT.coe_nnreal_real).real_toNNReal))
  have hVt : Measurable fun ω ↦ e (V (ω, (t - τ ω).toNNReal)) :=
    he.measurable.comp (hV.comp (measurable_id.prodMk (measurable_const.sub hτ.coe_nnreal_real).real_toNNReal))
  have happ : ∀ C : Set ℝ, MeasurableSet C → (P.restrict {ω | (T ω : ℝ) ≤ t}).map (fun ω ↦ e (Z (ω, (t - T ω).toNNReal))) C =
      P {ω | (T ω : ℝ) ≤ t ∧ Z (ω, (t - T ω).toNNReal) ∈ e ⁻¹' C} := by
    intro C hC
    rw [Measure.map_apply hZt hC, Measure.restrict_apply (hZt hC), Set.inter_comm]
    rfl
  have happ' : ∀ C : Set ℝ, MeasurableSet C → (P'.restrict {ω | (τ ω : ℝ) ≤ t}).map (fun ω ↦ e (V (ω, (t - τ ω).toNNReal))) C =
      P' {ω | (τ ω : ℝ) ≤ t ∧ V (ω, (t - τ ω).toNNReal) ∈ e ⁻¹' C} := by
    intro C hC
    rw [Measure.map_apply hVt hC, Measure.restrict_apply (hVt hC), Set.inter_comm]
    rfl
  have heq : (P.restrict {ω | (T ω : ℝ) ≤ t}).map (fun ω ↦ e (Z (ω, (t - T ω).toNNReal))) =
      (P'.restrict {ω | (τ ω : ℝ) ≤ t}).map (fun ω ↦ e (V (ω, (t - τ ω).toNNReal))) := by
    refine ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat ?_ ?_
    · intro C hC
      obtain ⟨q, rfl⟩ := Set.mem_iUnion.1 hC
      rw [happ _ measurableSet_Iic, happ' _ measurableSet_Iic]
      exact ht q
    · rw [happ _ MeasurableSet.univ, happ' _ MeasurableSet.univ]
      simpa using htu
  have := congrArg (fun ν : Measure ℝ ↦ ν (e '' D)) heq
  simp only [happ _ (he.measurableSet_image.2 hD), happ' _ (he.measurableSet_image.2 hD), he.injective.preimage_image] at this
  exact this

/-- The coupling, from a transferred pair: if `(T, θ_σ X, Y')` has the law of `(τ, θ_τ Y, Y)`, the
two processes meet after an additional time. -/
private lemma exists_shift_add_eq {Ω Ω' U : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace U] [StandardBorelSpace U]
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {θ : ℝ≥0 → U → U}
    (hθ : ∀ t, Measurable (θ t)) (hadd : ∀ s t, θ (s + t) = θ s ∘ θ t)
    {X : Ω → U} (hX : Measurable fun p : Ω × ℝ≥0 ↦ θ p.2 (X p.1)) {Y : Ω' → U} (hY : Measurable Y)
    (hYθ : Measurable fun p : Ω' × ℝ≥0 ↦ θ p.2 (Y p.1)) {σ T : Ω → ℝ≥0} (hσ : Measurable σ) (hT : Measurable T) {τ : Ω' → ℝ≥0} (hτ : Measurable τ)
    {Y' : Ω → U} (hY' : Measurable Y')
    (h : IdentDistrib (fun ω ↦ (T ω, θ (σ ω) (X ω), Y' ω)) (fun ω ↦ (τ ω, θ (τ ω) (Y ω), Y ω)) P P') :
    ∃ δ : Ω → ℝ≥0, Measurable δ ∧ ∀ᵐ ω ∂P, θ (σ ω + δ ω) (X ω) = θ (T ω + δ ω) (Y' ω) := by
  let Z : Ω × ℝ≥0 → U × U := fun p ↦ (θ (σ p.1 + p.2) (X p.1), Y' p.1)
  let V : Ω' × ℝ≥0 → U × U := fun p ↦ (θ (τ p.1 + p.2) (Y p.1), Y p.1)
  have hZ : Measurable Z :=
    (hX.comp (measurable_fst.prodMk ((hσ.comp measurable_fst).add measurable_snd))).prodMk (hY'.comp measurable_fst)
  have hV : Measurable V :=
    (hYθ.comp (measurable_fst.prodMk ((hτ.comp measurable_fst).add measurable_snd))).prodMk (hY.comp measurable_fst)
  have hlaw : ∀ r, IdentDistrib (fun ω ↦ (T ω, Z (ω, r))) (fun ω ↦ (τ ω, V (ω, r))) P P' := by
    intro r
    have hg : Measurable fun q : ℝ≥0 × U × U ↦ (q.1, θ r q.2.1, q.2.2) :=
      measurable_fst.prodMk (((hθ r).comp measurable_snd.fst).prodMk measurable_snd.snd)
    have h1 := h.comp hg
    have h2 : ∀ s x, θ (s + r) x = θ r (θ s x) := fun s x ↦ by rw [add_comm, hadd]; rfl
    simpa only [Function.comp_def, Z, V, h2] using h1
  have hae := ae_forall_measure_shift_eq hT hτ hZ hV hlaw
  have hex : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧ P {ω | (T ω : ℝ) ≤ t ∧ θ (σ ω + (t - T ω).toNNReal) (X ω) ≠ θ t.toNNReal (Y' ω)} = 0 := by
    intro n
    have hne : ((volume : Measure ℝ).restrict (Set.Ici (n : ℝ))) ≠ 0 := by
      rw [Ne, Measure.restrict_eq_zero, Real.volume_Ici]
      exact ENNReal.top_ne_zero
    have : (ae ((volume : Measure ℝ).restrict (Set.Ici (n : ℝ)))).NeBot := ae_neBot.2 hne
    obtain ⟨t, ht, htn⟩ := ((ae_restrict_of_ae hae).and (ae_restrict_mem (measurableSet_Ici (a := (n : ℝ))))).exists
    refine ⟨t, htn, ?_⟩
    have hD : MeasurableSet {q : U × U | q.1 ≠ θ t.toNNReal q.2} :=
      (measurableSet_eq_fun measurable_fst ((hθ _).comp measurable_snd)).compl
    have h1 := ht _ hD
    have h2 : {ω | (τ ω : ℝ) ≤ t ∧ V (ω, (t - τ ω).toNNReal) ∈ {q : U × U | q.1 ≠ θ t.toNNReal q.2}} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not, V]
      intro hle
      rw [add_toNNReal_sub hle]
    rw [h2, measure_empty] at h1
    exact h1
  choose t htn ht0 using hex
  refine ⟨fun ω ↦ (t ⌈T ω⌉₊ - T ω).toNNReal, ?_, ?_⟩
  · exact (((measurable_of_countable t).comp (Nat.measurable_ceil.comp hT)).sub hT.coe_nnreal_real).real_toNNReal
  · have hall : ∀ᵐ ω ∂P, ∀ n, ¬ ((T ω : ℝ) ≤ t n ∧ θ (σ ω + (t n - T ω).toNNReal) (X ω) ≠ θ (t n).toNNReal (Y' ω)) :=
      ae_all_iff.2 fun n ↦ measure_eq_zero_iff_ae_notMem.1 (ht0 n)
    filter_upwards [hall] with ω hω
    have hle : (T ω : ℝ) ≤ t ⌈T ω⌉₊ := by
      refine le_trans ?_ (htn _)
      exact_mod_cast Nat.le_ceil (T ω)
    have h3 := hω ⌈T ω⌉₊
    simp only [hle, true_and, not_not] at h3
    rw [h3, add_toNNReal_sub hle]

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type v} {m' : MeasurableSpace Ω'}
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {U : Type w} [MeasurableSpace U] [StandardBorelSpace U] {θ : ℝ≥0 → U → U}

theorem exists_extension_shift_eq_of_identDistrib_prodMk (hθ : ∀ t, Measurable (θ t)) (hadd : ∀ s t, θ (s + t) = θ s ∘ θ t)
    {X : Ω → U} (hX : Measurable fun p : Ω × ℝ≥0 ↦ θ p.2 (X p.1)) {Y : Ω' → U} (hY : Measurable Y)
    (hYθ : Measurable fun p : Ω' × ℝ≥0 ↦ θ p.2 (Y p.1)) {σ : Ω → ℝ≥0} (hσ : Measurable σ) {τ : Ω' → ℝ≥0} (hτ : Measurable τ)
    (h : IdentDistrib (fun ω ↦ (σ ω, θ (σ ω) (X ω))) (fun ω ↦ (τ ω, θ (τ ω) (Y ω))) P P') :
    ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω) (Y' : Ω₁ → U) (δ : Ω₁ → ℝ≥0),
      IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P ∧ Function.Surjective π ∧ Measurable Y' ∧ Measurable δ ∧
        IdentDistrib (fun ω ↦ (σ (π ω), Y' ω)) (fun ω ↦ (τ ω, Y ω)) P₁ P' ∧
          ∀ᵐ ω ∂P₁, θ (σ (π ω) + δ ω) (X (π ω)) = θ (σ (π ω) + δ ω) (Y' ω) := by
  have hσX : Measurable fun ω ↦ (σ ω, θ (σ ω) (X ω)) := hσ.prodMk (hX.comp (measurable_id.prodMk hσ))
  have hτY : Measurable fun ω ↦ (τ ω, θ (τ ω) (Y ω)) := hτ.prodMk (hYθ.comp (measurable_id.prodMk hτ))
  obtain ⟨Ω₁, m₁, P₁, π, Y', hP₁, hπ, hsurj, hY', hid, -⟩ :=
    Kallenberg.Internal.Conditioning.exists_extension_transfer hτY hY hσX (measurable_const (a := ())) h
  have hassoc : Measurable fun q : (ℝ≥0 × U) × U ↦ (q.1.1, q.1.2, q.2) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  obtain ⟨δ, hδ, hae⟩ := exists_shift_add_eq (X := fun ω ↦ X (π ω)) hθ hadd
    (hX.comp ((hπ.measurable.comp measurable_fst).prodMk measurable_snd)) hY hYθ (hσ.comp hπ.measurable) (hσ.comp hπ.measurable) hτ hY'
    (hid.comp hassoc)
  exact ⟨Ω₁, m₁, P₁, π, Y', δ, hP₁, hπ, hsurj, hY', hδ, hid.comp (measurable_fst.fst.prodMk measurable_snd), hae⟩

theorem exists_extension_shift_eq_of_identDistrib_shift (hθ : ∀ t, Measurable (θ t)) (hadd : ∀ s t, θ (s + t) = θ s ∘ θ t)
    {X : Ω → U} (hX : Measurable fun p : Ω × ℝ≥0 ↦ θ p.2 (X p.1)) {Y : Ω' → U} (hY : Measurable Y)
    (hYθ : Measurable fun p : Ω' × ℝ≥0 ↦ θ p.2 (Y p.1)) {σ : Ω → ℝ≥0} (hσ : Measurable σ) {τ : Ω' → ℝ≥0} (hτ : Measurable τ)
    (h : IdentDistrib (fun ω ↦ θ (σ ω) (X ω)) (fun ω ↦ θ (τ ω) (Y ω)) P P') :
    ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω) (Y' : Ω₁ → U) (τ' δ : Ω₁ → ℝ≥0),
      IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P ∧ Function.Surjective π ∧ Measurable Y' ∧ Measurable τ' ∧ Measurable δ ∧
        IdentDistrib (fun ω ↦ (τ' ω, Y' ω)) (fun ω ↦ (τ ω, Y ω)) P₁ P' ∧
          ∀ᵐ ω ∂P₁, θ (σ (π ω) + δ ω) (X (π ω)) = θ (τ' ω + δ ω) (Y' ω) := by
  have hσX : Measurable fun ω ↦ θ (σ ω) (X ω) := hX.comp (measurable_id.prodMk hσ)
  have hτY : Measurable fun ω ↦ θ (τ ω) (Y ω) := hYθ.comp (measurable_id.prodMk hτ)
  obtain ⟨Ω₁, m₁, P₁, π, η, hP₁, hπ, hsurj, hη, hid, -⟩ :=
    Kallenberg.Internal.Conditioning.exists_extension_transfer hτY (hτ.prodMk hY) hσX (measurable_const (a := ())) h
  have hassoc : Measurable fun q : U × ℝ≥0 × U ↦ (q.2.1, q.1, q.2.2) :=
    measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
  obtain ⟨δ, hδ, hae⟩ := exists_shift_add_eq (X := fun ω ↦ X (π ω)) hθ hadd
    (hX.comp ((hπ.measurable.comp measurable_fst).prodMk measurable_snd)) hY hYθ (hσ.comp hπ.measurable) hη.fst hτ hη.snd
    (hid.comp hassoc)
  exact ⟨Ω₁, m₁, P₁, π, fun ω ↦ (η ω).2, fun ω ↦ (η ω).1, δ, hP₁, hπ, hsurj, hη.snd, hη.fst, hδ, hid.comp measurable_snd, hae⟩

end Coupling

end Kallenberg.Internal.ErgodicTheory.PathwiseShiftCoupling
