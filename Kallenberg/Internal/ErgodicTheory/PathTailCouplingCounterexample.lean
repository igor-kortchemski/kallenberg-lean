/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Auxiliary results: The tail coupling fails on the space of all paths

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- For a fixed time `s` and a uniform time `ω` on `[0, 1]`, the point `s + ω` is almost surely not
rational. -/
private theorem ae_not_mem_range_rat_add (s : ℝ≥0) :
    ∀ᵐ ω : unitInterval ∂(volume : Measure unitInterval),
      ¬ ((s + unitInterval.toNNReal ω : ℝ≥0) : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hinj : Function.Injective (fun ω : unitInterval => (s : ℝ) + (ω : ℝ)) := by
    intro a b hab
    exact Subtype.ext (add_left_cancel hab)
  have hcount :
      (((fun ω : unitInterval => (s : ℝ) + (ω : ℝ)) ⁻¹' Set.range ((↑) : ℚ → ℝ))).Countable :=
    (Set.countable_range ((↑) : ℚ → ℝ)).preimage hinj
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) (hcount.measure_zero volume)
  simpa [unitInterval.coe_toNNReal] using hω

/-- Counterexample to [kallenberg2021], Theorem 25.25, read for all jointly measurable processes:
(ii) implies neither (i) nor (iii) on the space of all paths. Let `X_t` be `1` if `t` is rational
and `0` otherwise, let `Y = 0`, and let `σ = τ` be uniform on `[0, 1]`. Then `(σ, θ_σ X)` and
`(τ, θ_τ Y)` have the same law, but the laws of `X` and `Y` differ on the tail σ-field, and the laws
of `θ_t X` and `θ_t Y` do not get close in total variation. -/
theorem exists_identDistrib_shiftPath_not_tendsto_etvDist :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : ℝ≥0 → Ω → ℝ) (σ τ : Ω → ℝ≥0),
      IsProbabilityMeasure P ∧ (Measurable fun q : ℝ≥0 × Ω ↦ X q.1 q.2) ∧ (Measurable fun q : ℝ≥0 × Ω ↦ Y q.1 q.2) ∧
        Measurable σ ∧ Measurable τ ∧
        IdentDistrib (fun ω ↦ (σ ω, shiftPath (σ ω) fun t ↦ X t ω)) (fun ω ↦ (τ ω, shiftPath (τ ω) fun t ↦ Y t ω)) P P ∧
        (∃ A, MeasurableSet[MeasurableSpace.jointTail fun t : ℝ≥0 ↦ shiftPath (S := ℝ) t] A ∧
          P {ω | (fun t ↦ X t ω) ∈ A} ≠ P {ω | (fun t ↦ Y t ω) ∈ A}) ∧
        ¬ Tendsto (fun t : ℝ≥0 ↦ etvDist (P.map fun ω ↦ shiftPath t fun s ↦ X s ω) (P.map fun ω ↦ shiftPath t fun s ↦ Y s ω))
          atTop (𝓝 0) := by
  classical
  let Ω := unitInterval
  let P : Measure Ω := volume
  let σ : Ω → ℝ≥0 := unitInterval.toNNReal
  let τ : Ω → ℝ≥0 := unitInterval.toNNReal
  let X : ℝ≥0 → Ω → ℝ := fun t _ =>
    if (t : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) then (1 : ℝ) else 0
  let Y : ℝ≥0 → Ω → ℝ := fun _ _ => 0
  have hratSet : MeasurableSet {t : ℝ≥0 | (t : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)} := by
    have hcount : ({t : ℝ≥0 | (t : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)} : Set ℝ≥0).Countable :=
      (Set.countable_range ((↑) : ℚ → ℝ)).preimage NNReal.coe_injective
    exact hcount.measurableSet
  have hXjoint : Measurable fun q : ℝ≥0 × Ω => X q.1 q.2 := by
    have hset : MeasurableSet {q : ℝ≥0 × Ω | ((q.1 : ℝ≥0) : ℝ) ∈ Set.range ((↑) : ℚ → ℝ)} :=
      hratSet.preimage measurable_fst
    have h : Measurable fun q : ℝ≥0 × Ω =>
        (if ((q.1 : ℝ≥0) : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) then (1 : ℝ) else 0) :=
      Measurable.ite hset
        (measurable_const : Measurable fun _ : ℝ≥0 × Ω => (1 : ℝ))
        (measurable_const : Measurable fun _ : ℝ≥0 × Ω => (0 : ℝ))
    simpa [X] using h
  have hYjoint : Measurable fun q : ℝ≥0 × Ω => Y q.1 q.2 := by
    simp [Y]
  have hσ : Measurable σ := by
    simpa [σ] using unitInterval.toNNReal_continuous.measurable
  have hτ : Measurable τ := by
    simpa [τ] using unitInterval.toNNReal_continuous.measurable
  refine ⟨Ω, inferInstance, P, X, Y, σ, τ, ?_, hXjoint, hYjoint, hσ, hτ, ?_, ?_, ?_⟩
  · -- probability measure
    infer_instance
  · -- IdentDistrib of the pairs (σ, θ_σ X) and (τ, θ_τ Y)
    let Z : Option ℝ≥0 → Ω → ℝ := fun i =>
      i.elim (fun ω => (σ ω : ℝ)) (fun s ω => X (s + σ ω) ω)
    let W : Option ℝ≥0 → Ω → ℝ := fun i =>
      i.elim (fun ω => (τ ω : ℝ)) (fun s ω => Y (s + τ ω) ω)
    have hZcoord : ∀ i : Option ℝ≥0, Measurable fun ω : Ω => Z i ω := by
      intro i
      cases i with
      | none => exact hσ.coe_nnreal_real
      | some s =>
          have hpair : Measurable fun ω : Ω => (s + σ ω, ω) :=
            (measurable_const.add hσ).prodMk measurable_id
          simpa only [Z, Option.elim_some, Function.comp_def] using hXjoint.comp hpair
    have hWcoord : ∀ i : Option ℝ≥0, Measurable fun ω : Ω => W i ω := by
      intro i
      cases i with
      | none => exact hτ.coe_nnreal_real
      | some s =>
          have hpair : Measurable fun ω : Ω => (s + τ ω, ω) :=
            (measurable_const.add hτ).prodMk measurable_id
          simpa only [W, Option.elim_some, Function.comp_def] using hYjoint.comp hpair
    have hZ : Measurable fun ω : Ω => (Z · ω) := measurable_pi_iff.2 hZcoord
    have hW : Measurable fun ω : Ω => (W · ω) := measurable_pi_iff.2 hWcoord
    have h_each : ∀ i : Option ℝ≥0, Z i =ᵐ[P] W i := by
      intro i
      cases i with
      | none =>
          filter_upwards with ω
          rfl
      | some s =>
          filter_upwards [ae_not_mem_range_rat_add s] with ω hω
          simp only [Z, W, X, Y, σ, τ, Option.elim_some]
          rw [ite_eq_right hω]
    have h_fd : ∀ I : Finset (Option ℝ≥0),
        IdentDistrib (fun ω : Ω => I.restrict (Z · ω)) (fun ω : Ω => I.restrict (W · ω)) P P := by
      intro I
      refine IdentDistrib.of_ae_eq ?_ ?_
      · exact (Finset.measurable_restrict I).comp_aemeasurable hZ.aemeasurable
      · have h_all : ∀ᵐ ω ∂P, ∀ i ∈ I, Z i ω = W i ω := by
          rw [Filter.eventually_all_finset]
          exact fun i _ => h_each i
        filter_upwards [h_all] with ω hω
        funext i
        exact hω i i.2
    have hZW : IdentDistrib (fun ω : Ω => (Z · ω)) (fun ω : Ω => (W · ω)) P P :=
      (identDistrib_iff_forall_finset_identDistrib (P := P) (X := Z) (Y := W)
        hZ.aemeasurable hW.aemeasurable).2 h_fd
    let Φ : (Option ℝ≥0 → ℝ) → ℝ≥0 × (ℝ≥0 → ℝ) :=
      fun f => (Real.toNNReal (f none), fun s => f (some s))
    have hΦ : Measurable Φ := by
      refine Measurable.prodMk ?_ ?_
      · exact measurable_real_toNNReal.comp (measurable_pi_apply none)
      · exact measurable_pi_iff.2 fun s => measurable_pi_apply (some s)
    have hΦZ : IdentDistrib (Φ ∘ fun ω : Ω => (Z · ω)) (Φ ∘ fun ω : Ω => (W · ω)) P P :=
      hZW.comp hΦ
    have h1 : (Φ ∘ fun ω : Ω => (Z · ω)) =
        fun ω : Ω => (σ ω, shiftPath (σ ω) fun t => X t ω) := by
      funext ω
      rw [Prod.mk.injEq]
      constructor
      · change Real.toNNReal (σ ω : ℝ) = σ ω
        exact Real.toNNReal_coe
      · funext s
        rfl
    have h2 : (Φ ∘ fun ω : Ω => (W · ω)) =
        fun ω : Ω => (τ ω, shiftPath (τ ω) fun t => Y t ω) := by
      funext ω
      rw [Prod.mk.injEq]
      constructor
      · change Real.toNNReal (τ ω : ℝ) = τ ω
        exact Real.toNNReal_coe
      · funext s
        rfl
    rw [h1, h2] at hΦZ
    exact hΦZ
  · -- the tail event
    let A : Set (ℝ≥0 → ℝ) := {x | ∃ᶠ n : ℕ in atTop, x (n : ℝ≥0) = 1}
    refine ⟨A, ?_, ?_⟩
    · -- A is in the tail σ-field
      rw [MeasurableSpace.jointTail, MeasurableSpace.measurableSet_iInf]
      intro t
      rw [MeasurableSpace.measurableSet_comap]
      refine ⟨{y : ℝ≥0 → ℝ | ∃ᶠ n : ℕ in atTop, y ((n : ℝ≥0) - t) = 1}, ?_, ?_⟩
      · -- measurability of the ambient set
        have hset : {y : ℝ≥0 → ℝ | ∃ᶠ n : ℕ in atTop, y ((n : ℝ≥0) - t) = 1} =
            Filter.limsup (fun n : ℕ => {y : ℝ≥0 → ℝ | y ((n : ℝ≥0) - t) = 1}) atTop := by
          ext y
          simp only [Set.mem_ofPred_eq, Filter.mem_limsup_iff_frequently_mem]
        rw [hset]
        refine MeasurableSet.measurableSet_limsup fun n => ?_
        exact (measurableSet_singleton (1 : ℝ)).preimage (measurable_pi_apply ((n : ℝ≥0) - t))
      · -- the preimage equals A
        ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, shiftPath]
        have hev : ∀ᶠ n : ℕ in atTop, t ≤ (n : ℝ≥0) := by
          obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
          refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
          exact_mod_cast hN.trans (by exact_mod_cast hn : (N : ℝ) ≤ (n : ℝ))
        constructor
        · intro h
          have h' : ∃ᶠ n : ℕ in atTop, t ≤ (n : ℝ≥0) ∧ x (n : ℝ≥0) = 1 := by
            refine (h.and_eventually hev).mono ?_
            rintro n ⟨hP, hn⟩
            refine ⟨hn, ?_⟩
            rwa [tsub_add_cancel_of_le hn] at hP
          exact h'.mono fun n hn => hn.2
        · intro h
          have h' : ∃ᶠ n : ℕ in atTop, t ≤ (n : ℝ≥0) ∧ x (n : ℝ≥0) = 1 :=
            (h.and_eventually hev).mono fun n hn => ⟨hn.2, hn.1⟩
          refine h'.mono ?_
          rintro n ⟨hn, hx⟩
          rwa [tsub_add_cancel_of_le hn]
    · -- the probabilities differ
      have hrat_nat : ∀ n : ℕ, ((n : ℝ≥0) : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := by
        intro n
        refine ⟨(n : ℚ), ?_⟩
        simp
      have hXmem : ∀ ω : Ω, (fun t : ℝ≥0 => X t ω) ∈ A := by
        intro ω
        change ∃ᶠ n : ℕ in atTop, X (n : ℝ≥0) ω = 1
        rw [Filter.frequently_atTop]
        intro m
        refine ⟨m, le_rfl, ?_⟩
        dsimp only [X]
        exact ite_eq_left (hrat_nat m)
      have hYnot : ∀ ω : Ω, (fun t : ℝ≥0 => Y t ω) ∉ A := by
        intro ω h
        change ∃ᶠ n : ℕ in atTop, Y (n : ℝ≥0) ω = 1 at h
        rw [Filter.frequently_atTop] at h
        obtain ⟨n, -, hn⟩ := h 0
        simp [Y] at hn
      have hXpre : {ω : Ω | (fun t : ℝ≥0 => X t ω) ∈ A} = Set.univ := by
        ext ω
        simp [hXmem ω]
      have hYpre : {ω : Ω | (fun t : ℝ≥0 => Y t ω) ∈ A} = ∅ := by
        ext ω
        simp [hYnot ω]
      rw [hXpre, hYpre, measure_univ, measure_empty]
      exact one_ne_zero
  · -- no convergence in total variation
    intro hlim
    have hge : ∀ t : ℝ≥0,
        (1 : ℝ≥0∞) ≤ etvDist (P.map fun ω => shiftPath t fun s => X s ω)
          (P.map fun ω => shiftPath t fun s => Y s ω) := by
      intro t
      obtain ⟨q, hqt, -⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + 1 by linarith)
      have hq0 : 0 ≤ (q : ℝ) := le_of_lt (lt_of_le_of_lt t.coe_nonneg hqt)
      let qnn : ℝ≥0 := Real.toNNReal (q : ℝ)
      have hqnn : ((qnn : ℝ≥0) : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq0
      have htq : t ≤ qnn := by
        rw [← NNReal.coe_le_coe, hqnn]
        exact hqt.le
      let s : ℝ≥0 := qnn - t
      have hst : s + t = qnn := tsub_add_cancel_of_le htq
      have hrat : ((s + t : ℝ≥0) : ℝ) ∈ Set.range ((↑) : ℚ → ℝ) := by
        refine ⟨q, ?_⟩
        rw [hst, hqnn]
      let B : Set (ℝ≥0 → ℝ) := {x | x s = 1}
      have hB : MeasurableSet B :=
        measurableSet_eq_fun (measurable_pi_apply s) measurable_const
      have hXmeas : Measurable fun ω : Ω => shiftPath t fun r => X r ω := by
        refine measurable_pi_iff.2 fun u => ?_
        have hpair : Measurable fun ω : Ω => (u + t, ω) :=
          (measurable_const.add measurable_const).prodMk measurable_id
        simpa [shiftPath, Function.comp_def] using hXjoint.comp hpair
      have hYmeas : Measurable fun ω : Ω => shiftPath t fun r => Y r ω := by
        refine measurable_pi_iff.2 fun u => ?_
        exact measurable_const
      have hXpre : (fun ω : Ω => shiftPath t fun r => X r ω) ⁻¹' B = Set.univ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_univ, iff_true, B, Set.mem_ofPred_eq, shiftPath]
        dsimp only [X]
        exact ite_eq_left hrat
      have hYpre : (fun ω : Ω => shiftPath t fun r => Y r ω) ⁻¹' B = ∅ := by
        ext ω
        simp [B, Y, shiftPath]
      have hXmass : (P.map fun ω => shiftPath t fun s => X s ω) B = 1 := by
        rw [Measure.map_apply hXmeas hB, hXpre, measure_univ]
      have hYmass : (P.map fun ω => shiftPath t fun s => Y s ω) B = 0 := by
        rw [Measure.map_apply hYmeas hB, hYpre, measure_empty]
      have hle := Kallenberg.Internal.Measure.apply_le_add_etvDist
        (μ := P.map fun ω => shiftPath t fun s => X s ω)
        (ν := P.map fun ω => shiftPath t fun s => Y s ω) hB
      rw [hXmass, hYmass, zero_add] at hle
      exact hle
    have h1le0 : (1 : ℝ≥0∞) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hge)
    exact one_ne_zero (le_antisymm h1le0 zero_le)

end Kallenberg.Internal.ErgodicTheory
