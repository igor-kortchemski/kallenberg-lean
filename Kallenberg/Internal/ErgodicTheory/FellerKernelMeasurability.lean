/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.Feller.SemigroupContinuityEquations
public import Kallenberg.Internal.Feller.TransitionOperatorChecks
public import Kallenberg.Internal.Feller.ZeroAtInfty
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.Topology.Compactness.SigmaCompact

/-! # Auxiliary results: joint measurability of Feller kernels; comparison of the two resolvents

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ConservativeFeller`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.ErgodicTheory

section Helpers

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] {κ : ℝ≥0 → Kernel S S}

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
/-- A compactly supported continuous real function on `S` is a continuous function vanishing at
infinity. -/
private noncomputable def zeroAtInftyOfCompactSupport (f : C(S, ℝ)) (hf : HasCompactSupport f) : C₀(S, ℝ) where
  toContinuousMap := f
  zero_at_infty' := hf.is_zero_at_infty

omit [MeasurableSpace S] [BorelSpace S] in
/-- For an open set `U`, there is a sequence of `[0,1]`-valued functions in `C₀(S)` converging
pointwise to the indicator of `U`. -/
private lemma exists_seq_tendsto_indicator_of_isOpen {U : Set S} (hU : IsOpen U) :
    ∃ g : ℕ → C₀(S, ℝ), (∀ n x, g n x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (U.indicator (1 : S → ℝ) x)) := by
  classical
  have : LocallyCompactSpace ↥U := hU.locallyCompactSpace
  let K : CompactExhaustion ↥U := CompactExhaustion.choice ↥U
  let K' : ℕ → Set S := fun n ↦ Subtype.val '' (K n)
  have hK'compact : ∀ n, IsCompact (K' n) := fun n ↦ (K.isCompact n).image continuous_subtype_val
  have hK'subset : ∀ n, K' n ⊆ U := by
    rintro n _ ⟨y, _, rfl⟩
    exact y.2
  let L : ℕ → Set S := fun n ↦ ⋃ k ∈ Finset.range (n + 1), K' k
  have hLcompact : ∀ n, IsCompact (L n) := fun n ↦
    Finset.isCompact_biUnion (Finset.range (n + 1)) (fun k _ ↦ hK'compact k)
  have hLsubset : ∀ n, L n ⊆ U := fun n ↦
    Set.iUnion₂_subset (fun k _ ↦ hK'subset k)
  have H : ∀ n, ∃ f : C(S, ℝ), Set.EqOn f 1 (L n) ∧ Set.EqOn f 0 Uᶜ ∧
      HasCompactSupport f ∧ ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    exists_continuous_one_zero_of_isCompact (hLcompact n) hU.isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr (hLsubset n))
  choose f hf_one hf_zero hf_comp hf_range using H
  let g : ℕ → C₀(S, ℝ) := fun n ↦ zeroAtInftyOfCompactSupport (f n) (hf_comp n)
  refine ⟨g, ?_, ?_⟩
  · intro n x
    exact hf_range n x
  · intro x
    by_cases hx : x ∈ U
    · have hxU : (⟨x, hx⟩ : ↥U) ∈ ⋃ n, K n := by
        rw [K.iUnion_eq]
        exact Set.mem_univ _
      rcases Set.mem_iUnion.1 hxU with ⟨N, hN⟩
      have hxK'N : x ∈ K' N := ⟨⟨x, hx⟩, hN, rfl⟩
      have hev : ∀ᶠ n in atTop, g n x = 1 := by
        refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
        have hxLn : x ∈ L n := by
          refine Set.mem_iUnion₂.2 ⟨N, ?_, hxK'N⟩
          exact Finset.mem_range.2 (Nat.lt_succ_of_le hn)
        have h1 : (f n) x = 1 := hf_one n hxLn
        change (f n) x = 1
        exact h1
      have hlim : Tendsto (fun n ↦ g n x) atTop (𝓝 (1 : ℝ)) :=
        tendsto_const_nhds.congr' (hev.mono fun n hn ↦ hn.symm)
      simpa only [Set.indicator_of_mem hx, Pi.one_apply] using hlim
    · have hev : ∀ᶠ n in atTop, g n x = 0 := by
        refine Filter.Eventually.of_forall fun n ↦ ?_
        have h0 : (f n) x = 0 := hf_zero n (Set.mem_compl hx)
        change (f n) x = 0
        exact h0
      have hlim : Tendsto (fun n ↦ g n x) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.congr' (hev.mono fun n hn ↦ hn.symm)
      simpa only [Set.indicator_of_notMem hx] using hlim

/-- For a Feller semigroup `T` on `C₀(S)` associated with kernels `κ` of mass at most one, the
measure of an open set `U` under `κ t x` is jointly measurable in `(t, x)`. -/
private lemma measurable_kernel_measure_of_isOpen
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hT : IsFellerSemigroup T)
    (hmass : ∀ t x, κ t x Set.univ ≤ 1)
    (hTκ : ∀ t (f : C₀(S, ℝ)) (x : S), T t f x = (κ t).transitionOp f x)
    {U : Set S} (hU : IsOpen U) :
    Measurable fun p : ℝ≥0 × S ↦ κ p.1 p.2 U := by
  obtain ⟨g, hg_range, hg_tendsto⟩ := exists_seq_tendsto_indicator_of_isOpen (S := S) hU
  have h_pointwise : ∀ p : ℝ≥0 × S,
      Tendsto (fun n ↦ T p.1 (g n) p.2) atTop (𝓝 ((κ p.1 p.2).real U)) := by
    rintro ⟨t, x⟩
    dsimp only
    have : IsFiniteMeasure (κ t x) := ⟨(hmass t x).trans_lt ENNReal.one_lt_top⟩
    have hconv := tendsto_integral_of_dominated_convergence (μ := κ t x)
      (F := fun n y ↦ g n y) (f := U.indicator (1 : S → ℝ))
      (bound := fun _ : S ↦ (1 : ℝ))
      (fun n ↦ (g n).continuous.aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun n ↦ Filter.Eventually.of_forall fun y ↦ by
        have hy := hg_range n y
        rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
        exact hy.2)
      (Filter.Eventually.of_forall hg_tendsto)
    have hfun : (fun n ↦ T t (g n) x) = fun n ↦ ∫ y, g n y ∂(κ t x) := by
      funext n
      exact hTκ t (g n) x
    rw [← hfun, integral_indicator_one hU.measurableSet] at hconv
    exact hconv
  have h_cont : ∀ n, Continuous fun p : ℝ≥0 × S ↦ T p.1 (g n) p.2 := by
    intro n
    have htime : Continuous fun t : ℝ≥0 ↦ T t (g n) :=
      (Kallenberg.Internal.Feller.continuous_and_sub_eq_integral hT).1 (g n)
    have heval : Continuous fun q : C₀(S, ℝ) × S ↦ q.1 q.2 :=
      Kallenberg.Internal.Feller.continuous_eval_zeroAtInfty
    exact heval.comp ((htime.comp continuous_fst).prodMk continuous_snd)
  have h_meas_real : Measurable fun p : ℝ≥0 × S ↦ (κ p.1 p.2).real U := by
    refine measurable_of_tendsto_metrizable
      (f := fun n (p : ℝ≥0 × S) ↦ T p.1 (g n) p.2) (g := fun (p : ℝ≥0 × S) ↦ (κ p.1 p.2).real U)
      (fun n ↦ (h_cont n).measurable) ?_
    exact tendsto_pi_nhds.mpr h_pointwise
  have h_meas_enn : Measurable fun p : ℝ≥0 × S ↦ ENNReal.ofReal ((κ p.1 p.2).real U) :=
    ENNReal.measurable_ofReal.comp h_meas_real
  convert h_meas_enn using 1
  funext p
  have hne : κ p.1 p.2 U ≠ ∞ := by
    have hle : κ p.1 p.2 U ≤ 1 := (measure_mono (Set.subset_univ U)).trans (hmass p.1 p.2)
    exact (hle.trans_lt ENNReal.one_lt_top).ne
  rw [Measure.real_def, ENNReal.ofReal_toReal hne]

/-- Joint measurability of the transition kernels of a Feller semigroup with subprobability kernels.
-/
theorem measurable_uncurry_kernel_of_isFellerSemigroup
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hT : IsFellerSemigroup T)
    (hmass : ∀ t x, κ t x Set.univ ≤ 1)
    (hTκ : ∀ t (f : C₀(S, ℝ)) (x : S), T t f x = (κ t).transitionOp f x)
    {B : Set S} (hB : MeasurableSet B) :
    Measurable fun p : ℝ≥0 × S ↦ κ p.1 p.2 B := by
  let C : ∀ B : Set S, MeasurableSet B → Prop := fun B _ ↦
    Measurable fun p : ℝ≥0 × S ↦ κ p.1 p.2 B
  have h_eq : (inferInstance : MeasurableSpace S) =
      MeasurableSpace.generateFrom {U : Set S | IsOpen U} :=
    BorelSpace.measurable_eq
  refine MeasurableSpace.induction_on_inter (C := C) (s := {U : Set S | IsOpen U}) h_eq isPiSystem_isOpen
    ?_ ?_ ?_ ?_ B hB
  · change Measurable fun p : ℝ≥0 × S ↦ κ p.1 p.2 ∅
    simp only [measure_empty]
    exact measurable_const
  · intro U hU
    exact measurable_kernel_measure_of_isOpen hT hmass hTκ hU
  · intro B hBm hB
    change Measurable fun p : ℝ≥0 × S ↦ κ p.1 p.2 Bᶜ
    have hrealB : Measurable fun p : ℝ≥0 × S ↦ (κ p.1 p.2).real B :=
      ENNReal.measurable_toReal.comp hB
    have hrealUniv : Measurable fun p : ℝ≥0 × S ↦ (κ p.1 p.2).real Set.univ :=
      ENNReal.measurable_toReal.comp (measurable_kernel_measure_of_isOpen hT hmass hTκ isOpen_univ)
    have hsub : Measurable fun p : ℝ≥0 × S ↦
        (κ p.1 p.2).real Set.univ - (κ p.1 p.2).real B := hrealUniv.sub hrealB
    have hofReal : Measurable fun p : ℝ≥0 × S ↦
        ENNReal.ofReal ((κ p.1 p.2).real Set.univ - (κ p.1 p.2).real B) :=
      ENNReal.measurable_ofReal.comp hsub
    convert hofReal using 1
    funext p
    have : IsFiniteMeasure (κ p.1 p.2) := ⟨(hmass p.1 p.2).trans_lt ENNReal.one_lt_top⟩
    have hne : κ p.1 p.2 Bᶜ ≠ ∞ := by
      have hle : κ p.1 p.2 Bᶜ ≤ 1 := (measure_mono (Set.subset_univ Bᶜ)).trans (hmass p.1 p.2)
      exact (hle.trans_lt ENNReal.one_lt_top).ne
    rw [← ENNReal.ofReal_toReal hne, ← Measure.real_def, measureReal_compl hBm]
  · intro f hdisj hfm ih
    change Measurable fun p : ℝ≥0 × S ↦ κ p.1 p.2 (⋃ i, f i)
    have htsum : Measurable fun p : ℝ≥0 × S ↦ ∑' i : ℕ, κ p.1 p.2 (f i) :=
      Measurable.tsum ih
    convert htsum using 1
    funext p
    exact measure_iUnion hdisj hfm

/-- For `a > 0` and `f ≥ 0` in `C₀(S)`, the resolvent on functions with values in `[0, ∞]` is the
resolvent of Chapter 17. -/
theorem semigroupResolvent_eq_fellerResolvent {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hT : IsFellerSemigroup T) (hκ : IsFellerTransitionSemigroup κ)
    (hTκ : ∀ t f x, T t f x = (κ t).transitionOp f x) {a : ℝ≥0} (ha : 0 < a) {f : C₀(S, ℝ)} (hf : ∀ x, 0 ≤ f x) (x : S) :
    semigroupResolvent κ a (fun y ↦ ENNReal.ofReal (f y)) x = ENNReal.ofReal (fellerResolvent T a f x) := by
  have ha_real : (0 : ℝ) < (a : ℝ) := NNReal.coe_pos.mpr ha
  have hf_meas : Measurable (f : S → ℝ) := f.continuous.measurable
  have hf_bound : ∃ C, ∀ y, |f y| ≤ C :=
    ⟨‖f‖, fun y ↦ by simpa [Real.norm_eq_abs] using Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty f y⟩
  have hκ_eq : ∀ t : ℝ≥0,
      (κ t).transitionOpENNReal (fun y ↦ ENNReal.ofReal (f y)) x = ENNReal.ofReal (T t f x) := by
    intro t
    have : IsMarkovKernel (κ t) := hκ.isTransitionSemigroup.isMarkovKernel t
    rw [hTκ t f x]
    exact (Kallenberg.Internal.Feller.transitionOpENNReal_measurable_and_eq (κ t)).2 f hf_meas hf_bound hf x
  have h_int_eq : Integrable (fun t : ℝ≥0 ↦ Real.exp (-(a * t)) * T t f x) lebesgueNNReal := by
    have h := Kallenberg.Internal.Feller.integrable_weighted_semigroup_apply hT (lam := (a : ℝ)) ha_real f x
    simpa only [NNReal.coe_mul, neg_mul] using h
  have h_lintegral : ∫⁻ t, ENNReal.ofReal (Real.exp (-(a * t))) *
      (κ t).transitionOpENNReal (fun y ↦ ENNReal.ofReal (f y)) x ∂lebesgueNNReal =
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(a * t)) * T t f x) ∂lebesgueNNReal := by
    apply lintegral_congr
    intro t
    rw [hκ_eq t, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have h_nonneg : 0 ≤ᵐ[lebesgueNNReal] (fun t : ℝ≥0 ↦ Real.exp (-(a * t)) * T t f x) :=
    Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le (hT.nonneg t f hf x)
  have h_ofReal_int : ENNReal.ofReal (∫ t : ℝ≥0, Real.exp (-(a * t)) * T t f x ∂lebesgueNNReal) =
      ∫⁻ t : ℝ≥0, ENNReal.ofReal (Real.exp (-(a * t)) * T t f x) ∂lebesgueNNReal :=
    ofReal_integral_eq_lintegral_ofReal h_int_eq h_nonneg
  have h_res : fellerResolvent T a f x =
      ∫ t : ℝ≥0, Real.exp (-(a * t)) * T t f x ∂lebesgueNNReal := by
    have h := (Kallenberg.Internal.Feller.fellerResolvent_apply hT ha_real f x).2.2
    simpa only [NNReal.coe_mul, neg_mul] using h
  calc
    semigroupResolvent κ a (fun y ↦ ENNReal.ofReal (f y)) x
        = ∫⁻ t, ENNReal.ofReal (Real.exp (-(a * t))) *
            (κ t).transitionOpENNReal (fun y ↦ ENNReal.ofReal (f y)) x ∂lebesgueNNReal := rfl
    _ = ∫⁻ t, ENNReal.ofReal (Real.exp (-(a * t)) * T t f x) ∂lebesgueNNReal := h_lintegral
    _ = ENNReal.ofReal (∫ t : ℝ≥0, Real.exp (-(a * t)) * T t f x ∂lebesgueNNReal) := h_ofReal_int.symm
    _ = ENNReal.ofReal (fellerResolvent T a f x) := by rw [h_res]

/-- The transition kernels of a conservative Feller semigroup are measurable in the pair of the time
and the state. -/
theorem measurable_uncurry_of_isFellerTransitionSemigroup (hκ : IsFellerTransitionSemigroup κ) {B : Set S} (hB : MeasurableSet B) :
    Measurable fun p : ℝ≥0 × S ↦ κ p.1 p.2 B := by
  obtain ⟨T, hT, hTκ⟩ := hκ.exists_isFellerSemigroup
  have hmass : ∀ t x, κ t x Set.univ ≤ 1 := by
    intro t x
    have : IsMarkovKernel (κ t) := hκ.isTransitionSemigroup.isMarkovKernel t
    exact le_of_eq (by simp)
  exact measurable_uncurry_kernel_of_isFellerSemigroup hT hmass hTκ hB

end Helpers

end Kallenberg.Internal.ErgodicTheory
