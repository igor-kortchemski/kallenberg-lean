/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Measure.Extension
public import Kallenberg.Invariance.Groups
public import Kallenberg.Internal.Conditioning.Extension
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Sub

/-! # Auxiliary results

Maximal pairs of measures with the same image; the extension in 25.26 is needed.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftCoupling`.

* `exists_maximal_pair_map_eq`: a maximal pair of measures on `G × S` with the same image and with
  second marginals dominated by given measures.
* `exists_le_le_map_eq_of_not_mutuallySingular`: the common part of two images can be lifted. Its
  consequences for the residuals of a maximal pair are `mutuallySingular_map_of_maximal_pair` and
  `mutuallySingular_map_prod_of_maximal_pair`.
* `exists_extension_map_prodMk_eq`: a law on `G × S` whose second marginal is the law of `X` is the
  law of a pair `(σ, X)` on an extension. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

/-! ### A maximal pair of measures with the same image -/

section MaximalPair

variable {G S S' : Type*} {mG : MeasurableSpace G} {mS : MeasurableSpace S} {mS' : MeasurableSpace S'}

/-- If `τ n` is removed from `ρ n` at each step `n`, then the sum of the `τ n` is dominated by the
initial measure, and what remains in the end is dominated by each `ρ n`. -/
private theorem sum_le_and_sub_sum_le {μ : Measure S} [IsFiniteMeasure μ] {ρ τ : ℕ → Measure S} (h₀ : ρ 0 = μ) (hτ : ∀ n, τ n ≤ ρ n)
    (hρ : ∀ n, ρ (n + 1) = ρ n - τ n) : Measure.sum τ ≤ μ ∧ ∀ n, μ - Measure.sum τ ≤ ρ n := by
  have hle (n : ℕ) : ρ n ≤ μ := by
    induction n with
    | zero => exact h₀.le
    | succ n ih => exact (hρ n).le.trans (Measure.sub_le.trans ih)
  have hfin (n : ℕ) : IsFiniteMeasure (τ n) := isFiniteMeasure_of_le μ ((hτ n).trans (hle n))
  have hsum (n : ℕ) : ρ n + ∑ i ∈ Finset.range n, τ i = μ := by
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range n, τ i), ← add_assoc, hρ n, Measure.sub_add_cancel_of_le (hτ n), ih]
  constructor
  · refine Measure.le_iff.2 fun s hs ↦ ?_
    rw [Measure.sum_apply _ hs]
    refine ENNReal.tsum_le_of_sum_range_le fun n ↦ ?_
    calc ∑ i ∈ Finset.range n, τ i s = (∑ i ∈ Finset.range n, τ i) s := by simp
      _ ≤ (ρ n + ∑ i ∈ Finset.range n, τ i) s := by
        rw [Measure.add_apply]
        exact le_add_self
      _ = μ s := by rw [hsum n]
  · intro n
    refine Measure.sub_le_of_le_add ?_
    refine Measure.le_iff.2 fun s hs ↦ ?_
    calc μ s = ρ n s + ∑ i ∈ Finset.range n, τ i s := by
          conv_lhs => rw [← hsum n]
          simp
      _ ≤ ρ n s + ∑' i, τ i s := by gcongr; exact ENNReal.sum_le_tsum _
      _ = (ρ n + Measure.sum τ) s := by rw [Measure.add_apply, Measure.sum_apply _ hs]

/-- One step of the exhaustion: a pair with the same image, whose mass is at least half of the
largest possible mass. -/
private theorem exists_pair_map_eq_half (p : G × S → S') (ρ₁ ρ₂ : Measure S) [IsFiniteMeasure ρ₁] :
    ∃ ν : Measure (G × S) × Measure (G × S), ν.1.map p = ν.2.map p ∧ ν.1.snd ≤ ρ₁ ∧ ν.2.snd ≤ ρ₂ ∧
      ∀ κ₁ κ₂ : Measure (G × S), κ₁.map p = κ₂.map p → κ₁.snd ≤ ρ₁ → κ₂.snd ≤ ρ₂ → κ₁ Set.univ ≤ 2 * ν.1 Set.univ := by
  let A : Set ℝ≥0∞ := {x | ∃ κ₁ κ₂ : Measure (G × S), κ₁.map p = κ₂.map p ∧ κ₁.snd ≤ ρ₁ ∧ κ₂.snd ≤ ρ₂ ∧ κ₁ Set.univ = x}
  have hA : sSup A ≤ ρ₁ Set.univ := by
    refine sSup_le ?_
    rintro _ ⟨κ₁, κ₂, -, h₁, -, rfl⟩
    rw [← Measure.snd_univ]
    exact h₁ _
  by_cases h0 : sSup A = 0
  · refine ⟨(0, 0), rfl, ?_, ?_, fun κ₁ κ₂ h h₁ h₂ ↦ ?_⟩
    · simpa using Measure.zero_le ρ₁
    · simpa using Measure.zero_le ρ₂
    · exact ((le_sSup (show κ₁ Set.univ ∈ A from ⟨κ₁, κ₂, h, h₁, h₂, rfl⟩)).trans h0.le).trans zero_le
  · have hlt : sSup A / 2 < sSup A := ENNReal.half_lt_self h0 (hA.trans_lt (measure_lt_top _ _)).ne
    obtain ⟨_, ⟨ν₁, ν₂, h, h₁, h₂, rfl⟩, hν⟩ := lt_sSup_iff.1 hlt
    refine ⟨(ν₁, ν₂), h, h₁, h₂, fun κ₁ κ₂ h' h₁' h₂' ↦ ?_⟩
    calc κ₁ Set.univ ≤ sSup A := le_sSup ⟨κ₁, κ₂, h', h₁', h₂', rfl⟩
      _ = 2 * (sSup A / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
      _ ≤ 2 * ν₁ Set.univ := by gcongr

/-- Used for [kallenberg2021], Theorems 25.25 and 25.26: let `p` be a measurable map on `G × S`, and
let `μ₁`, `μ₂` be finite measures on `S`. Among the pairs of measures on `G × S` that have the same
image under `p`, and whose second marginals are dominated by `μ₁` and `μ₂`, there is one that is
maximal: only the pair `(0, 0)` has these properties for the residuals `μ₁ - ν₁.snd` and
`μ₂ - ν₂.snd`. -/
theorem exists_maximal_pair_map_eq {p : G × S → S'} (hp : Measurable p) (μ₁ μ₂ : Measure S) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    ∃ ν₁ ν₂ : Measure (G × S), IsFiniteMeasure ν₁ ∧ IsFiniteMeasure ν₂ ∧ ν₁.map p = ν₂.map p ∧ ν₁.snd ≤ μ₁ ∧ ν₂.snd ≤ μ₂ ∧
      ∀ κ₁ κ₂ : Measure (G × S), κ₁.map p = κ₂.map p → κ₁.snd ≤ μ₁ - ν₁.snd → κ₂.snd ≤ μ₂ - ν₂.snd → κ₁ = 0 ∧ κ₂ = 0 := by
  have hstep (ρ : Measure S × Measure S) : ∃ ν : Measure (G × S) × Measure (G × S), IsFiniteMeasure ρ.1 →
      ν.1.map p = ν.2.map p ∧ ν.1.snd ≤ ρ.1 ∧ ν.2.snd ≤ ρ.2 ∧
        ∀ κ₁ κ₂ : Measure (G × S), κ₁.map p = κ₂.map p → κ₁.snd ≤ ρ.1 → κ₂.snd ≤ ρ.2 → κ₁ Set.univ ≤ 2 * ν.1 Set.univ := by
    by_cases h : IsFiniteMeasure ρ.1
    · obtain ⟨ν, hν⟩ := exists_pair_map_eq_half p ρ.1 ρ.2
      exact ⟨ν, fun _ ↦ hν⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose F hF using hstep
  let r : ℕ → Measure S × Measure S := fun n ↦
    Nat.rec (μ₁, μ₂) (fun _ ρ ↦ (ρ.1 - (F ρ).1.snd, ρ.2 - (F ρ).2.snd)) n
  have hr (n : ℕ) : r (n + 1) = ((r n).1 - (F (r n)).1.snd, (r n).2 - (F (r n)).2.snd) := rfl
  have hfin (n : ℕ) : IsFiniteMeasure (r n).1 := by
    induction n with
    | zero => exact ‹IsFiniteMeasure μ₁›
    | succ n ih => exact isFiniteMeasure_of_le (r n).1 (by rw [hr n]; exact Measure.sub_le)
  have hν (n : ℕ) := hF (r n) (hfin n)
  obtain ⟨hle₁, hres₁⟩ := sum_le_and_sub_sum_le (μ := μ₁) (ρ := fun n ↦ (r n).1) (τ := fun n ↦ (F (r n)).1.snd) rfl
    (fun n ↦ (hν n).2.1) (fun n ↦ by rw [hr n])
  obtain ⟨hle₂, hres₂⟩ := sum_le_and_sub_sum_le (μ := μ₂) (ρ := fun n ↦ (r n).2) (τ := fun n ↦ (F (r n)).2.snd) rfl
    (fun n ↦ (hν n).2.2.1) (fun n ↦ by rw [hr n])
  rw [← Measure.snd_sum] at hle₁ hle₂
  simp only [← Measure.snd_sum] at hres₁ hres₂
  have hmass₁ : Measure.sum (fun n ↦ (F (r n)).1) Set.univ < ∞ := by
    rw [← Measure.snd_univ]
    exact (hle₁ _).trans_lt (measure_lt_top _ _)
  have hmass₂ : Measure.sum (fun n ↦ (F (r n)).2) Set.univ < ∞ := by
    rw [← Measure.snd_univ]
    exact (hle₂ _).trans_lt (measure_lt_top _ _)
  refine ⟨Measure.sum fun n ↦ (F (r n)).1, Measure.sum fun n ↦ (F (r n)).2, ⟨hmass₁⟩, ⟨hmass₂⟩, ?_, hle₁, hle₂,
    fun κ₁ κ₂ h h₁ h₂ ↦ ?_⟩
  · rw [Measure.map_sum hp.aemeasurable, Measure.map_sum hp.aemeasurable]
    congr 1
    exact funext fun n ↦ (hν n).1
  · have hbound (n : ℕ) : κ₁ Set.univ ≤ 2 * (F (r n)).1 Set.univ :=
      (hν n).2.2.2 κ₁ κ₂ h (h₁.trans (hres₁ n)) (h₂.trans (hres₂ n))
    have hlim : Tendsto (fun n ↦ 2 * (F (r n)).1 Set.univ) atTop (𝓝 (2 * 0)) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofNat_ne_top)
      refine ENNReal.tendsto_atTop_zero_of_tsum_ne_top ?_
      rw [← Measure.sum_apply _ MeasurableSet.univ]
      exact hmass₁.ne
    rw [mul_zero] at hlim
    have hκ₁ : κ₁ = 0 := Measure.measure_univ_eq_zero.1 (nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim hbound))
    refine ⟨hκ₁, ?_⟩
    rw [hκ₁, Measure.map_zero] at h
    exact (Measure.map_eq_zero_iff hp.aemeasurable).1 h.symm

/-! ### Lifting of the common part of two images -/

/-- Used for [kallenberg2021], Theorems 25.25 and 25.26: if the images under `f` of two finite
measures `χ₁` and `χ₂` are not mutually singular, there are nonzero measures `ν₁ ≤ χ₁` and `ν₂ ≤ χ₂`
with the same image under `f`. -/
theorem exists_le_le_map_eq_of_not_mutuallySingular {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {f : α → β}
    (hf : Measurable f) {χ₁ χ₂ : Measure α} [IsFiniteMeasure χ₁] [IsFiniteMeasure χ₂] (h : ¬ χ₁.map f ⟂ₘ χ₂.map f) :
    ∃ ν₁ ν₂ : Measure α, ν₁ ≤ χ₁ ∧ ν₂ ≤ χ₂ ∧ ν₁ ≠ 0 ∧ ν₂ ≠ 0 ∧ ν₁.map f = ν₂.map f := by
  have hne : χ₁.map f ⊓ χ₂.map f ≠ 0 := fun h0 ↦ h (MeasureTheory.Measure.mutuallySingular_of_disjoint (disjoint_iff.2 h0))
  have hfin : IsFiniteMeasure (χ₁.map f ⊓ χ₂.map f) := isFiniteMeasure_of_le (χ₁.map f) inf_le_left
  obtain ⟨ν₁, hν₁, h₁⟩ := Kallenberg.exists_submeasure_with_map χ₁ (χ₁.map f ⊓ χ₂.map f) f hf inf_le_left
  obtain ⟨ν₂, hν₂, h₂⟩ := Kallenberg.exists_submeasure_with_map χ₂ (χ₁.map f ⊓ χ₂.map f) f hf inf_le_right
  refine ⟨ν₁, ν₂, hν₁, hν₂, ?_, ?_, h₁.trans h₂.symm⟩
  · rintro rfl
    exact hne (by rw [← h₁, Measure.map_zero])
  · rintro rfl
    exact hne (by rw [← h₂, Measure.map_zero])

/-- Used for [kallenberg2021], Theorems 25.25 and 25.26: let `ρ₁` and `ρ₂` be measures on `S` such
that only the pair `(0, 0)` has the same image under `p` and second marginals dominated by `ρ₁` and
`ρ₂`, as the residuals in `exists_maximal_pair_map_eq`. If the second marginals of `χ₁` and `χ₂` are
dominated by `ρ₁` and `ρ₂`, then the images of `χ₁` and `χ₂` are mutually singular. -/
theorem mutuallySingular_map_of_maximal_pair {p : G × S → S'} (hp : Measurable p) {ρ₁ ρ₂ : Measure S}
    (hmax : ∀ κ₁ κ₂ : Measure (G × S), κ₁.map p = κ₂.map p → κ₁.snd ≤ ρ₁ → κ₂.snd ≤ ρ₂ → κ₁ = 0 ∧ κ₂ = 0)
    {χ₁ χ₂ : Measure (G × S)} [IsFiniteMeasure χ₁] [IsFiniteMeasure χ₂] (h₁ : χ₁.snd ≤ ρ₁) (h₂ : χ₂.snd ≤ ρ₂) :
    χ₁.map p ⟂ₘ χ₂.map p := by
  by_contra h
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hne, -, heq⟩ := exists_le_le_map_eq_of_not_mutuallySingular hp h
  exact hne (hmax ν₁ ν₂ heq ((Measure.snd_mono hν₁).trans h₁) ((Measure.snd_mono hν₂).trans h₂)).1

/-- Used for [kallenberg2021], Theorems 25.25 and 25.26: for the residuals `ρ₁` and `ρ₂` of a
maximal pair, as in `exists_maximal_pair_map_eq`, and for a probability measure `l` on `G`, the
images under `p` of `l ⊗ ρ₁` and `l ⊗ ρ₂` are mutually singular. -/
theorem mutuallySingular_map_prod_of_maximal_pair {p : G × S → S'} (hp : Measurable p) {ρ₁ ρ₂ : Measure S} [IsFiniteMeasure ρ₁]
    [IsFiniteMeasure ρ₂]
    (hmax : ∀ κ₁ κ₂ : Measure (G × S), κ₁.map p = κ₂.map p → κ₁.snd ≤ ρ₁ → κ₂.snd ≤ ρ₂ → κ₁ = 0 ∧ κ₂ = 0)
    (l : Measure G) [IsProbabilityMeasure l] : (l.prod ρ₁).map p ⟂ₘ (l.prod ρ₂).map p :=
  mutuallySingular_map_of_maximal_pair hp hmax Measure.snd_prod.le Measure.snd_prod.le

end MaximalPair

/-! ### Realization of a law on an extension -/

/-- Used for [kallenberg2021], Theorems 25.25 and 25.26, a form of Theorem 8.17: let `ν` be a
measure on `G × S`, where `G` is a Borel space and `S` is any measurable space, and let the second
marginal of `ν` be the law of `X`. On an extension of the probability space of `X`, there is a
random element `σ` of `G` such that `(σ, X)` has the law `ν`. -/
theorem exists_extension_map_prodMk_eq {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {G : Type v}
    {mG : MeasurableSpace G} [StandardBorelSpace G] {S : Type w} {mS : MeasurableSpace S} {X : Ω → S} (hX : Measurable X)
    {ν : Measure (G × S)} (hν : ν.snd = P.map X) :
    ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω) (σ : Ω₁ → G),
      IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P ∧ Function.Surjective π ∧ Measurable σ ∧
        P₁.map (fun ω ↦ (σ ω, X (π ω))) = ν := by
  have hν1 : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [← Measure.snd_univ, hν, Measure.map_apply hX MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hid : IdentDistrib X (Prod.snd : G × S → S) P ν := ⟨hX.aemeasurable, measurable_snd.aemeasurable, hν.symm⟩
  obtain ⟨Ω₁, m₁, P₁, π, σ, hP₁, hπ, hsurj, hσ, h, -⟩ :=
    Kallenberg.Internal.Conditioning.exists_extension_transfer (P₀ := ν) measurable_snd measurable_fst hX hX hid
  refine ⟨Ω₁, m₁, P₁, π, σ, hP₁, hπ, hsurj, hσ, ?_⟩
  have h' := (h.comp measurable_swap).map_eq
  exact h'.trans Measure.map_id

/-! ### The extension is needed -/

/-- In Theorem 25.26 the extension of the probability space is needed: let the group `{1, -1}` act
on itself by multiplication, let `ξ = 1` on a space with one point, and let `η` be uniform on
`{1, -1}`. Only the empty set and the whole space are invariant, but `γ ξ` is constant for every `γ`
defined on the space of `ξ`. -/
theorem exists_eq_on_invariantsSMul_forall_not_identDistrib_smul :
    ∃ (ξ : Unit → ℤˣ) (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (η : Ω₀ → ℤˣ), IsProbabilityMeasure P₀ ∧
      Measurable η ∧ (∀ A, MeasurableSet[MeasurableSpace.invariantsSMul ℤˣ ℤˣ] A → Measure.dirac () (ξ ⁻¹' A) = P₀ (η ⁻¹' A)) ∧
        ∀ γ : Unit → ℤˣ, ¬ IdentDistrib (fun ω ↦ γ ω • ξ ω) η (Measure.dirac ()) P₀ := by
  have hsing : MeasurableSingletonClass ℤˣ := by
    refine ⟨fun a ↦ ?_⟩
    have ha : ({a} : Set ℤˣ) = Units.val ⁻¹' {(a : ℤ)} := by ext b; simp [Units.val_inj]
    rw [ha]
    exact measurableSet_preimage (comap_measurable _) (MeasurableSet.singleton _)
  have hsmul : MeasurableSMul₂ ℤˣ ℤˣ := ⟨measurable_of_finite _⟩
  let P₀ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  let η : Bool → ℤˣ := fun b ↦ if b then 1 else -1
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by simp [P₀, ENNReal.inv_two_add_inv_two]⟩
  refine ⟨fun _ ↦ 1, Bool, inferInstance, P₀, η, hP₀, measurable_of_finite _, fun A hA ↦ ?_, fun γ h ↦ ?_⟩
  · have hinv := (MeasurableSpace.measurableSet_invariantsSMul.1 hA).2
    have hmem (a b : ℤˣ) (ha : a ∈ A) : b ∈ A := by
      have h1 : b ∈ ((a * b⁻¹) • · : ℤˣ → ℤˣ) ⁻¹' A := by
        change a * b⁻¹ * b ∈ A
        rwa [inv_mul_cancel_right]
      rwa [hinv] at h1
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    · have hA' : A = Set.univ := Set.eq_univ_of_forall fun b ↦ hmem a b ha
      rw [hA', Set.preimage_univ, Set.preimage_univ, measure_univ, measure_univ]
  · have hs : MeasurableSet ({γ ()} : Set ℤˣ) := MeasurableSet.singleton _
    have h1 := h.measure_mem_eq hs
    have h2 : Measure.dirac () ((fun ω ↦ γ ω • (1 : ℤˣ)) ⁻¹' {γ ()}) = 1 := by simp
    rw [h2] at h1
    have h3 : P₀ (η ⁻¹' {γ ()}) = 2⁻¹ := by
      rcases Int.units_eq_one_or (γ ()) with h | h <;> simp [h, P₀, η]
    rw [h3] at h1
    exact ENNReal.one_lt_two.ne (by simpa using congrArg (·⁻¹) h1)

end Kallenberg.Internal.ErgodicTheory
