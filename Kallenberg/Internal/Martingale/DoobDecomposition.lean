/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Martingale.Base
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Probability.Martingale.Centering

/-! # Auxiliary results ([kallenberg2021], 9.10, 9.11)

Proofs of 9.10 (Doob decomposition) and 9.11 (convex maps) of
`Kallenberg.Martingale.OptionalSampling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Martingale

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### 9.10: Doob decomposition -/

/-- [kallenberg2021], Lemma 9.10, existence: an integrable adapted sequence is the sum of a
martingale and a predictable sequence that starts at `0`. -/
theorem exists_martingale_add_predictable {𝓕 : Filtration ℕ m} {X : ℕ → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hint : ∀ n, Integrable (X n) P) :
    ∃ M A : ℕ → Ω → ℝ, Martingale M 𝓕 P ∧ IsStronglyPredictable 𝓕 A ∧ A 0 = 0 ∧
      ∀ n ω, X n ω = M n ω + A n ω :=
  ⟨martingalePart X 𝓕 P, predictablePart X 𝓕 P, martingale_martingalePart hX hint,
    isPredictable_predictablePart, predictablePart_zero, fun n ω ↦
      (congrFun (congrFun (martingalePart_add_predictablePart 𝓕 P X) n) ω).symm⟩

/-- [kallenberg2021], Lemma 9.10, uniqueness: two decompositions of the same sequence, each valid
almost surely, agree almost surely for all times at once. -/
theorem martingale_add_predictable_unique {𝓕 : Filtration ℕ m} {X M M' A A' : ℕ → Ω → ℝ}
    (hM : Martingale M 𝓕 P) (hA : IsStronglyPredictable 𝓕 A) (hA0 : A 0 =ᵐ[P] 0)
    (hX : ∀ n, X n =ᵐ[P] M n + A n)
    (hM' : Martingale M' 𝓕 P) (hA' : IsStronglyPredictable 𝓕 A') (hA0' : A' 0 =ᵐ[P] 0)
    (hX' : ∀ n, X n =ᵐ[P] M' n + A' n) :
    ∀ᵐ ω ∂P, ∀ n, M n ω = M' n ω ∧ A n ω = A' n ω := by
  have hD : Martingale (M - M') 𝓕 P := hM.sub hM'
  have hDA (n : ℕ) : (M - M') n =ᵐ[P] A' n - A n := by
    filter_upwards [hX n, hX' n] with ω h h'
    simp only [Pi.add_apply, Pi.sub_apply] at *
    linarith
  have hzero (n : ℕ) : (M - M') n =ᵐ[P] 0 := by
    induction n with
    | zero =>
      filter_upwards [hDA 0, hA0, hA0'] with ω h h0 h0'
      rw [h, Pi.sub_apply, h0, h0', Pi.zero_apply, sub_zero]
    | succ n ih =>
      have hcond : P[A' (n + 1) - A (n + 1) | 𝓕 n] = A' (n + 1) - A (n + 1) :=
        condExp_of_stronglyMeasurable (𝓕.le n)
          ((hA'.measurable_add_one n).sub (hA.measurable_add_one n))
          ((hD.integrable (n + 1)).congr (hDA (n + 1)))
      have h1 : P[(M - M') (n + 1) | 𝓕 n] =ᵐ[P] A' (n + 1) - A (n + 1) :=
        (condExp_congr_ae (hDA (n + 1))).trans hcond.eventuallyEq
      exact (hDA (n + 1)).trans (h1.symm.trans ((hD.condExp_ae_eq n.le_succ).trans ih))
  rw [ae_all_iff]
  intro n
  filter_upwards [hzero n, hDA n] with ω h h'
  simp only [Pi.sub_apply, Pi.zero_apply] at h h'
  constructor <;> linarith

/-- [kallenberg2021], Lemma 9.10, last assertion: `X = M + A` is a sub-martingale iff `A` is almost
surely non-decreasing. -/
theorem submartingale_iff_ae_monotone {𝓕 : Filtration ℕ m} {X M A : ℕ → Ω → ℝ}
    (hXad : StronglyAdapted 𝓕 X) (hint : ∀ n, Integrable (X n) P) (hM : Martingale M 𝓕 P)
    (hA : IsStronglyPredictable 𝓕 A) (hA0 : A 0 =ᵐ[P] 0) (hX : ∀ n, X n =ᵐ[P] M n + A n) :
    Submartingale X 𝓕 P ↔ ∀ᵐ ω ∂P, Monotone fun n ↦ A n ω := by
  have hXA (n : ℕ) : (X - M) n =ᵐ[P] A n := by
    filter_upwards [hX n] with ω h
    simp [h]
  have hAint (n : ℕ) : Integrable (A n) P := ((hint n).sub (hM.integrable n)).congr (hXA n)
  constructor
  · intro hsub
    have hAsub : Submartingale A 𝓕 P := (hsub.sub_martingale hM).congr hA.stronglyAdapted hXA
    filter_upwards [hAsub.monotone_predictablePart, hA0,
      ae_all_iff.2 fun n ↦ hA.predictablePart_eq hAint n] with ω hmono h0 heq i j hij
    have h := hmono hij
    simpa [heq, h0] using h
  · intro hmono
    have hAsub : Submartingale A 𝓕 P := by
      refine ⟨hA.stronglyAdapted, fun i j hij ↦ ?_, hAint⟩
      have h : P[A i | 𝓕 i] ≤ᵐ[P] P[A j | 𝓕 i] := condExp_mono (hAint i) (hAint j) <| by
        filter_upwards [hmono] with ω hω using hω hij
      rwa [condExp_of_stronglyMeasurable (𝓕.le i) (hA.stronglyAdapted i) (hAint i)] at h
    exact (hAsub.add_martingale hM).congr hXad fun n ↦ by
      filter_upwards [hX n] with ω h
      simp [h, add_comm]

/-! ### 9.11: convex functions of martingales and sub-martingales -/

/-- A map to `ℝᵈ` with strongly measurable coordinates is strongly measurable. -/
private lemma stronglyMeasurable_of_coord {α : Type*} {_ : MeasurableSpace α} {d : ℕ}
    {g : α → EuclideanSpace ℝ (Fin d)} (hg : ∀ k, StronglyMeasurable fun a ↦ g a k) :
    StronglyMeasurable g :=
  (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ).comp_stronglyMeasurable
    (measurable_pi_iff.2 fun k ↦ (hg k).measurable).stronglyMeasurable

/-- [kallenberg2021], Lemma 9.11 (i): an integrable convex function of a martingale in `ℝᵈ` is a
sub-martingale. As in the book, a martingale in `ℝᵈ` is a process whose coordinates are martingales;
the index set is arbitrary. -/
theorem submartingale_convexOn_comp {ι : Type*} [Preorder ι] {𝓕 : Filtration ι m} {d : ℕ}
    {M : ι → Ω → EuclideanSpace ℝ (Fin d)} (hM : ∀ k, Martingale (fun t ω ↦ M t ω k) 𝓕 P)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hint : ∀ t, Integrable (fun ω ↦ f (M t ω)) P) :
    Submartingale (fun t ω ↦ f (M t ω)) 𝓕 P := by
  have hfc : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  have hMad (t : ι) : StronglyMeasurable[𝓕 t] (M t) :=
    stronglyMeasurable_of_coord fun k ↦ (hM k).stronglyAdapted t
  have hMint (t : ι) : Integrable (M t) P := Integrable.of_eval_piLp fun k ↦ (hM k).integrable t
  refine ⟨fun t ↦ hfc.comp_stronglyMeasurable (hMad t), fun s t hst ↦ ?_, hint⟩
  have hcond : ∀ᵐ ω ∂P, ∀ k, (P[M t | 𝓕 s]) ω k = M s ω k := by
    rw [ae_all_iff]
    intro k
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) k).comp_condExp_comm (m := 𝓕 s) (hMint t),
      (hM k).condExp_ae_eq hst] with ω h1 h2
    exact h1.trans h2
  filter_upwards [hf.map_condExp_le_of_finiteDimensional (𝓕.le s) (hMint t) (hint t), hcond]
    with ω h1 h2
  have h3 : (P[M t | 𝓕 s]) ω = M s ω := PiLp.ext h2
  rw [Function.comp_apply, h3] at h1
  exact h1

/-- [kallenberg2021], Lemma 9.11 (ii): an integrable non-decreasing convex function of a real
sub-martingale is a sub-martingale. -/
theorem submartingale_monotone_convexOn_comp {ι : Type*} [Preorder ι] {𝓕 : Filtration ι m}
    {M : ι → Ω → ℝ} (hM : Submartingale M 𝓕 P) {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hmono : Monotone f) (hint : ∀ t, Integrable (fun ω ↦ f (M t ω)) P) :
    Submartingale (fun t ω ↦ f (M t ω)) 𝓕 P := by
  have hfc : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  refine ⟨fun t ↦ hfc.comp_stronglyMeasurable (hM.stronglyAdapted t), fun s t hst ↦ ?_, hint⟩
  filter_upwards [hf.map_condExp_le_of_finiteDimensional (𝓕.le s) (hM.integrable t) (hint t),
    hM.ae_le_condExp hst] with ω h1 h2
  exact (hmono h2).trans h1

end Kallenberg.Internal.Martingale
