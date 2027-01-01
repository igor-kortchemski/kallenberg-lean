/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.Disintegration
public import Kallenberg.Martingale.Definitions
public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.PalmMeasures.Definitions
public import Mathlib.Algebra.Module.PUnit
import Kallenberg.Martingale.OptionalTimes
import Kallenberg.Internal.Exchangeability.ArrayUniform
import Kallenberg.LevyProcesses.DefinitionChecks
import Kallenberg.Internal.LevyProcesses.PoissonProcesses

/-! # Proofs of the counterexamples for degenerate cases

The statements are in `Kallenberg.Counterexamples.DegenerateCases`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Counterexamples.DegenerateCases

open Kallenberg

/-! ### 3.4: disintegration -/

/-- Test proof of `Kallenberg.exists_sigmaFinite_fst_not_exists_isMarkovKernel`. -/
theorem exists_sigmaFinite_fst_not_exists_isMarkovKernel :
    ∃ ρ : Measure (Unit × Empty), ρ = 0 ∧ StandardBorelSpace Unit ∧ StandardBorelSpace Empty ∧ SigmaFinite ρ ∧ SigmaFinite ρ.fst ∧
      ¬ ∃ μ : Kernel Unit Empty, IsMarkovKernel μ := by
  refine ⟨0, rfl, inferInstance, inferInstance, inferInstance, by rw [Measure.fst_zero]; infer_instance, ?_⟩
  rintro ⟨μ, hμ⟩
  have := hμ.isProbabilityMeasure ()
  exact (nonempty_of_isProbabilityMeasure (μ ())).elim fun x ↦ x.elim

/-- Test proof of `Kallenberg.exists_sigmaFinite_fst_not_exists_ae_measure_univ_le`. -/
theorem exists_sigmaFinite_fst_not_exists_ae_measure_univ_le :
    ∃ (ρ : Measure (ℕ × Unit)) (ν : Measure ℕ) (μ : Kernel ℕ Unit), ν = Measure.count ∧ (∀ n, μ n Set.univ = n + 1) ∧
      SigmaFinite ρ ∧ SigmaFinite ν ∧ (ν ≪ ρ.fst ∧ ρ.fst ≪ ν) ∧ IsSFiniteKernel μ ∧ μ.IsJointlySigmaFinite ∧ ρ = ν ⊗ₘ μ ∧
        SigmaFinite ρ.fst ∧ ¬ ∃ C : ℝ≥0, ∀ᵐ n ∂ν, μ n Set.univ ≤ C := by
  have hfm : Measurable (Function.uncurry fun (n : ℕ) (_ : Unit) ↦ (n : ℝ≥0∞) + 1) := measurable_of_countable _
  let μ : Kernel ℕ Unit := (Kernel.const ℕ (Measure.dirac ())).withDensity fun n _ ↦ (n : ℝ≥0∞) + 1
  have hs : IsSFiniteKernel μ := Kernel.IsSFiniteKernel.withDensity _ fun n _ ↦ by finiteness
  have hmass : ∀ n, μ n Set.univ = n + 1 := fun n ↦ by
    rw [Kernel.withDensity_apply' _ hfm, setLIntegral_univ]
    simp
  have hfst : (Measure.count ⊗ₘ μ).fst = Measure.count.withDensity fun n : ℕ ↦ (n : ℝ≥0∞) + 1 := by
    ext A hA
    rw [Measure.fst_apply hA, withDensity_apply _ hA, ← Set.prod_univ, Measure.compProd_apply_prod hA MeasurableSet.univ]
    simp only [hmass]
  have hσ : SigmaFinite (Measure.count ⊗ₘ μ).fst := by
    rw [hfst]
    exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun n ↦ by finiteness)
  refine ⟨_, _, μ, rfl, hmass, SigmaFinite.of_map _ measurable_fst.aemeasurable hσ, inferInstance, ⟨?_, ?_⟩, hs,
    ⟨fun _ ↦ 1, measurable_const, fun _ ↦ one_pos, fun n ↦ ?_⟩, rfl, hσ, ?_⟩
  · rw [hfst]
    exact withDensity_absolutelyContinuous' (measurable_of_countable _).aemeasurable (ae_of_all _ fun n ↦ by simp)
  · rw [hfst]
    exact withDensity_absolutelyContinuous _ _
  · rw [lintegral_one, hmass]
    finiteness
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have h := Measure.ae_count_iff.1 hC n
    rw [hmass] at h
    have h' : (n : ℝ≥0) + 1 ≤ C := by exact_mod_cast h
    exact absurd (hn.trans_le (le_self_add.trans h')) (lt_irrefl _)

/-! ### 9.1: optional times -/

/-- Test proof of `Kallenberg.exists_isStoppingTime_top_iSup_lt_ambientSpace`. -/
theorem exists_isStoppingTime_top_iSup_lt_ambientSpace :
    ∃ 𝓕 : Filtration ℕ (inferInstance : MeasurableSpace I), (∀ n, 𝓕 n = ⊥) ∧
      ∃ h : IsStoppingTime 𝓕 (fun _ ↦ (⊤ : WithTop ℕ)), (⨆ n, 𝓕 n) < h.ambientSpace := by
  let 𝓕 : Filtration ℕ (inferInstance : MeasurableSpace I) := ⟨fun _ ↦ ⊥, monotone_const, fun _ ↦ bot_le⟩
  obtain ⟨h, hh⟩ := ambientSpace_top 𝓕
  refine ⟨𝓕, fun _ ↦ rfl, h, ?_⟩
  rw [hh, show ⨆ n, 𝓕 n = ⊥ from iSup_const, bot_lt_iff_ne_bot]
  intro hbot
  have h0 : MeasurableSet[⊥] ({0} : Set I) := by
    rw [← hbot]
    exact measurableSet_singleton 0
  rcases MeasurableSpace.measurableSet_bot_iff.1 h0 with h0 | h0
  · exact Set.singleton_ne_empty _ h0
  · have h1 : (1 : I) ∈ ({0} : Set I) := h0 ▸ Set.mem_univ _
    exact one_ne_zero h1

/-! ### 15.13: multivariate Poisson criteria -/

section Poisson

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Test proof of
`Kallenberg.exists_isPoissonProcess_hasIndepMarkedMasses_not_exists_isRandomization`. -/
theorem exists_isPoissonProcess_hasIndepMarkedMasses_not_exists_isRandomization :
    ∃ ξ : Ω → Measure (Unit × Empty), (∀ ω, ξ ω = 0) ∧ IsPointProcess ξ P ∧ IsRandomMeasure (fun ω ↦ (ξ ω).fst) P ∧
      (∀ᵐ ω ∂P, (ξ ω).fst.IsSimplePointMeasure) ∧ (∀ s, P.bind (fun ω ↦ (ξ ω).fst) {s} = 0) ∧
      (∃ μ : Measure (Unit × Empty), μ.IsBoundedlyFinite ∧ IsPoissonProcess ξ μ P) ∧
      HasIndepMarkedMasses ξ P ∧
      ¬ ∃ ν : Kernel Unit Empty, IsMarkovKernel ν ∧
        (∃ μ : Measure Unit, μ.IsBoundedlyFinite ∧ IsPoissonProcess (fun ω ↦ (ξ ω).fst) μ P) ∧
          IsRandomization ξ (fun ω ↦ (ξ ω).fst) ν P := by
  have hb {S : Type} [MeasurableSpace S] [Bornology S] : (0 : Measure S).IsBoundedlyFinite := ⟨fun B _ ↦ by simp⟩
  have hp {S : Type} [MeasurableSpace S] [Bornology S] : IsPointProcess (fun _ : Ω ↦ (0 : Measure S)) P :=
    ⟨⟨measurable_const, ae_of_all _ fun _ ↦ hb⟩, ae_of_all _ fun _ B _ _ ↦ ⟨0, by simp⟩⟩
  refine ⟨fun _ ↦ 0, fun _ ↦ rfl, hp, ?_, ?_, ?_, ⟨0, hb, Internal.LevyProcesses.isPoissonProcess_zero⟩, ?_, ?_⟩
  · simp only [Measure.fst_zero]
    exact hp.toIsRandomMeasure
  · simp only [Measure.fst_zero]
    exact ae_of_all _ fun _ ↦ ⟨fun B _ _ ↦ ⟨0, by simp⟩, fun s ↦ Or.inl (by simp)⟩
  · intro s
    simp only [Measure.fst_zero]
    rw [Measure.bind_apply (measurableSet_singleton s) aemeasurable_const]
    simp
  · intro n B _ _ _
    exact Internal.LevyProcesses.iIndepFun_of_const fun i ↦ (0 : Measure (Unit × Empty)).marksOver (B i)
  · rintro ⟨ν, hν, -⟩
    have := hν.isProbabilityMeasure ()
    exact (nonempty_of_isProbabilityMeasure (ν ())).elim fun x ↦ x.elim

end Poisson

/-! ### 16.13: extended subordinators -/

section Subordinators

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Test proof of `Kallenberg.exists_condExp_indicator_sub_eq_not_exists_isKilledSubordinator_pos`.
-/
theorem exists_condExp_indicator_sub_eq_not_exists_isKilledSubordinator_pos :
    ∃ (X : ℝ≥0 → Ω → ℝ≥0∞) (hXm : ∀ t, Measurable (X t)), (∀ t ω, X t ω = 0) ∧
      (∀ ω, Monotone fun t ↦ X t ω) ∧ (∀ ω, IsRightContinuous fun t ↦ X t ω) ∧
      (∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B}) ∧
      IsExtendedSubordinator X P ∧
      ¬ ∃ (Y : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (q : ℝ≥0), 0 < q ∧ IsKilledSubordinator X Y ζ q P := by
  have hL : IsSubordinator (fun _ _ ↦ 0 : ℝ≥0 → Ω → ℝ) P := by
    refine ⟨⟨ae_of_all _ fun _ ↦ rfl, fun _ _ _ ↦ IdentDistrib.refl aemeasurable_const, fun n t _ ↦ ?_, fun t ↦ ?_⟩,
      fun _ ↦ ae_of_all _ fun _ ↦ le_rfl⟩
    · exact Internal.LevyProcesses.iIndepFun_of_const fun _ : Fin n ↦ (0 : ℝ) - 0
    · intro ε hε
      simp [hε.not_ge]
  refine ⟨fun _ _ ↦ 0, fun _ ↦ measurable_const, fun _ _ ↦ rfl, fun _ ↦ monotone_const, fun _ t ↦ continuousWithinAt_const, ?_, ?_, ?_⟩
  · intro s t _ _ B hB
    have hle : Filtration.induced (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ≥0∞)) (fun _ ↦ measurable_const) s ≤ m := Filtration.le _ s
    by_cases h : (0 : ℝ≥0∞) ∈ B
    · simp [h, condExp_const hle]
    · simp [h]
  · simpa using isExtendedSubordinator_of_isSubordinator hL (ae_of_all _ fun _ ↦ monotone_const)
      (ae_of_all _ fun _ t ↦ continuousWithinAt_const)
  · rintro ⟨Y, ζ, q, hq, hk⟩
    have h1 : ∀ᵐ ω ∂P, ((1 : ℝ≥0) : ℝ≥0∞) < ζ ω := by
      filter_upwards [hk.ae_eq] with ω h
      by_contra hle
      exact ENNReal.zero_ne_top ((h 1).2 (not_lt.1 hle))
    have h2 : P {ω | ((1 : ℝ≥0) : ℝ≥0∞) < ζ ω} = 1 := by
      rw [← measure_univ (μ := P)]
      exact measure_congr (eventuallyEqSet_univ.2 h1)
    rw [hk.measure_lt 1] at h2
    have h3 : ENNReal.ofReal (Real.exp (-(q * (1 : ℝ≥0)))) < 1 := by
      rw [ENNReal.ofReal_lt_one]
      simpa using hq
    exact h3.ne h2

end Subordinators

/-! ### 28.3: equivalent coding functions -/

/-- Test proof of `Kallenberg.exists_identDistrib_offDiag_not_exists_forall_eq`. -/
theorem exists_identDistrib_offDiag_not_exists_forall_eq :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ ξ' : SetIndex ℕ (2 : ℕ) → Ω → I) (f g : I × I × I × I → ℝ),
      IsUniformFamily (Sum.elim ξ ξ') P ∧ f = {p | p.2.1 = p.2.2.1}.indicator 1 ∧ g = 0 ∧ Measurable f ∧ Measurable g ∧
      (∃ ξ₁ : SetIndex ℕ (2 : ℕ) → Ω → I, IsUniformFamily ξ₁ P ∧ ∀ i j, i ≠ j → ∀ᵐ ω ∂P,
        f (ξ .empty ω, ξ (.single i) ω, ξ (.single j) ω, ξ (.pair i j) ω) =
          g (ξ₁ .empty ω, ξ₁ (.single i) ω, ξ₁ (.single j) ω, ξ₁ (.pair i j) ω)) ∧
      IdentDistrib
        (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ f (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω))
        (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ g (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω)) P P ∧
      (¬ ∃ (T T' : I → I) (U U' : I × I → I) (V V' : (I × I × I) × I → I), ∀ ω i j, i ≠ j →
        f (T (ξ .empty ω), U (ξ .empty ω, ξ (.single i) ω), U (ξ .empty ω, ξ (.single j) ω),
            V ((ξ .empty ω, ξ (.single i) ω, ξ (.single j) ω), ξ (.pair i j) ω)) =
          g (T' (ξ .empty ω), U' (ξ .empty ω, ξ (.single i) ω), U' (ξ .empty ω, ξ (.single j) ω),
            V' ((ξ .empty ω, ξ (.single i) ω, ξ (.single j) ω), ξ (.pair i j) ω))) ∧
      ¬ ∃ (T : I × I → I) (U : (I × I) × I × I → I) (V : ((I × I) × (I × I) × I × I) × I × I → I), ∀ ω i j, i ≠ j →
        f (ξ .empty ω, ξ (.single i) ω, ξ (.single j) ω, ξ (.pair i j) ω) =
          g (T (ξ .empty ω, ξ' .empty ω), U ((ξ .empty ω, ξ' .empty ω), ξ (.single i) ω, ξ' (.single i) ω),
            U ((ξ .empty ω, ξ' .empty ω), ξ (.single j) ω, ξ' (.single j) ω),
            V (((ξ .empty ω, ξ' .empty ω), (ξ (.single i) ω, ξ' (.single i) ω), ξ (.single j) ω, ξ' (.single j) ω),
              ξ (.pair i j) ω, ξ' (.pair i j) ω)) := by
  let P : Measure (SetIndex ℕ (2 : ℕ) ⊕ SetIndex ℕ (2 : ℕ) → I) := Measure.infinitePi fun _ ↦ (volume : Measure I)
  have hU : IsUniformFamily (fun k (ω : SetIndex ℕ (2 : ℕ) ⊕ SetIndex ℕ (2 : ℕ) → I) ↦ ω k) P :=
    ⟨fun k ↦ measurable_pi_apply k, fun k ↦ (measurePreserving_eval_infinitePi (fun _ ↦ (volume : Measure I)) k).hasLaw,
      iIndepFun_infinitePi (X := fun _ (x : I) ↦ x) fun _ ↦ measurable_id⟩
  have hξ : IsUniformFamily (fun J (ω : SetIndex ℕ (2 : ℕ) ⊕ SetIndex ℕ (2 : ℕ) → I) ↦ ω (.inl J)) P :=
    ⟨fun J ↦ hU.measurable _, fun J ↦ hU.hasLaw _, hU.iIndepFun.precomp Sum.inl_injective⟩
  have hf : Measurable ({p : I × I × I × I | p.2.1 = p.2.2.1}.indicator (1 : I × I × I × I → ℝ)) :=
    measurable_one.indicator (measurableSet_eq_fun (by fun_prop) (by fun_prop))
  have hae : ∀ i j : ℕ, i ≠ j → ∀ᵐ ω ∂P, ω (.inl (.single i)) ≠ ω (.inl (.single j)) := fun i j hij ↦
    Internal.Exchangeability.ae_ne_of_isUniformFamily hξ fun h ↦ hij (Finset.singleton_injective (congrArg Subtype.val h))
  refine ⟨_, inferInstance, P, fun J ω ↦ ω (.inl J), fun J ω ↦ ω (.inr J), _, 0, ?_, rfl, rfl, hf, measurable_zero,
    ⟨_, hξ, fun i j hij ↦ ?_⟩, ?_, ?_, ?_⟩
  · convert hU using 1
    funext k
    cases k <;> rfl
  · filter_upwards [hae i j hij] with ω h
    simp [Set.indicator, h]
  · refine IdentDistrib.of_ae_eq ?_ ?_
    · refine (measurable_pi_iff.2 fun t ↦ hf.comp ?_).aemeasurable
      exact (hξ.measurable _).prodMk ((hξ.measurable _).prodMk ((hξ.measurable _).prodMk (hξ.measurable _)))
    · filter_upwards [ae_all_iff.2 fun t : {t : ℕ × ℕ // t.1 ≠ t.2} ↦ hae t.1.1 t.1.2 t.2] with ω h
      funext t
      simp [Set.indicator, h t]
  · rintro ⟨T, T', U, U', V, V', h⟩
    simpa [Set.indicator] using h (fun _ ↦ 0) 0 1 zero_ne_one
  · rintro ⟨T, U, V, h⟩
    simpa [Set.indicator] using h (fun _ ↦ 0) 0 1 zero_ne_one

/-! ### 31.2, 3.14 and 31.5: Haar measure, and approximations at the origin -/

section Palm

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Test proof of `Kallenberg.exists_isSMulStationaryPair_not_isSupportingMeasure`. -/
theorem exists_isSMulStationaryPair_not_isSupportingMeasure {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    [Bornology G] [LocalizedSpace G] (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam] :
    ∃ (ξ : Ω → Measure G) (η : Ω → Unit), (∀ ω, ξ ω = 0) ∧ lam.HasNormalizing G ∧ IsRandomMeasure ξ P ∧ Measurable η ∧
      (∀ B, MeasurableSet B → lam B < ∞ → ∀ᵐ ω ∂P, ξ ω B < ∞) ∧ IsSMulStationaryPair G ξ η P ∧
      SigmaFinite (campbellMeasure ξ η P) ∧ ¬ IsSupportingMeasure lam ξ P := by
  have hb : P.bind (fun _ : Ω ↦ (0 : Measure G)) = 0 := by
    rw [Measure.bind_const, smul_zero]
  refine ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, ?_, ⟨measurable_const, ae_of_all _ fun _ ↦ ⟨fun B _ ↦ by simp⟩⟩, measurable_const,
    fun B _ _ ↦ ae_of_all _ fun _ ↦ by simp, fun r ↦ ?_, ?_, fun h ↦ ?_⟩
  · obtain ⟨f, hf0, hfm, hf⟩ := exists_pos_lintegral_lt_of_sigmaFinite lam one_ne_zero
    refine ⟨f, hfm, hf0, fun s ↦ ?_⟩
    have h : ∫⁻ r, (f (r • s) : ℝ≥0∞) ∂lam = ∫⁻ r, (f r : ℝ≥0∞) ∂(lam.map (· * s)) :=
      (lintegral_map hfm.coe_nnreal_ennreal (measurable_mul_const s)).symm
    rw [h, (Measure.modularHom_spec lam).2.2.2 s, lintegral_smul_measure]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (hf.trans ENNReal.one_lt_top)
  · simp only [Measure.smulPair, Measure.map_zero]
    exact IdentDistrib.refl aemeasurable_const
  · simp only [campbellMeasure, Measure.map_zero, Measure.bind_const, smul_zero]
    infer_instance
  · have h0 := h.absolutelyContinuous
    rw [hb, Measure.absolutelyContinuous_zero_iff] at h0
    exact NeZero.ne lam h0

/-- Test proof of `Kallenberg.exists_isVAddStationaryPair_not_exists_measure_eq_one`. -/
theorem exists_isVAddStationaryPair_not_exists_measure_eq_one [IsProbabilityMeasure P] :
    ∃ (lam : Measure ℤ) (ξ : Ω → Measure ℤ) (η : Ω → Unit), lam = (2 : ℝ≥0∞) • Measure.count ∧ (∀ ω, ξ ω = Measure.count) ∧
      SigmaFinite lam ∧ lam.IsAddLeftInvariant ∧ lam ≠ 0 ∧
      (∃ g : ℤ → ℝ≥0, Measurable g ∧ (∀ s, 0 < g s) ∧ ∀ s, ∫⁻ r, g (r + s) ∂lam < ∞) ∧
      IsRandomMeasure ξ P ∧ Measurable η ∧ (∀ B, lam B < ∞ → ∀ᵐ ω ∂P, ξ ω B < ∞) ∧ IsVAddStationaryPair ℤ ξ η P ∧
      SigmaFinite (campbellMeasure ξ η P) ∧ VAddInvariantMeasure ℤ (ℤ × Unit) (campbellMeasure ξ η P) ∧
      IsSupportingMeasure lam ξ P ∧ ¬ ∃ B : Set ℤ, lam B = 1 := by
  have hc : ∀ r : ℤ, (Measure.count : Measure ℤ).map (r + ·) = Measure.count := fun r ↦ map_add_left_eq_self _ r
  have hinv : ((2 : ℝ≥0∞) • (Measure.count : Measure ℤ)).IsAddLeftInvariant :=
    ⟨fun r ↦ by rw [Measure.map_smul _ (measurable_const_add r).aemeasurable, hc]⟩
  have hσ : SigmaFinite ((2 : ℝ≥0∞) • (Measure.count : Measure ℤ)) := by
    rw [← withDensity_const]
    exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ by finiteness)
  have hcm : campbellMeasure (fun _ : Ω ↦ (Measure.count : Measure ℤ)) (fun _ ↦ ()) P = Measure.count.map fun s ↦ (s, ()) := by
    rw [campbellMeasure, Measure.bind_const, measure_univ, one_smul]
  have he : Measurable fun s : ℤ ↦ (s, ()) := by fun_prop
  refine ⟨_, fun _ ↦ Measure.count, fun _ ↦ (), rfl, fun _ ↦ rfl, hσ, hinv, ?_, ?_, ?_, measurable_const, ?_, fun r ↦ ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    simpa using congrArg (fun μ : Measure ℤ ↦ μ {0}) h
  · obtain ⟨g, hg0, hgm, hg⟩ := exists_pos_lintegral_lt_of_sigmaFinite ((2 : ℝ≥0∞) • (Measure.count : Measure ℤ)) one_ne_zero
    refine ⟨g, hgm, hg0, fun s ↦ ?_⟩
    simp only [add_comm _ s]
    rw [lintegral_add_left_eq_self (fun r ↦ (g r : ℝ≥0∞)) s]
    exact hg.trans ENNReal.one_lt_top
  · refine ⟨measurable_const, ae_of_all _ fun _ ↦ ⟨fun B hB ↦ ?_⟩⟩
    exact Measure.count_apply_lt_top.2 (hB.isCompact_closure.finite_of_discrete.subset subset_closure)
  · intro B hB
    refine ae_of_all _ fun _ ↦ ?_
    rw [Measure.smul_apply, smul_eq_mul] at hB
    exact lt_of_le_of_lt (le_mul_of_one_le_left' one_le_two) hB
  · simp only [Measure.vaddPair, vadd_eq_add, hc]
    exact IdentDistrib.refl aemeasurable_const
  · rw [hcm]
    refine SigmaFinite.of_map _ measurable_fst.aemeasurable ?_
    rw [Measure.map_map measurable_fst he, show (Prod.fst ∘ fun s : ℤ ↦ (s, ())) = id from rfl, Measure.map_id]
    infer_instance
  · rw [hcm]
    refine ⟨fun r s hs ↦ ?_⟩
    rw [Measure.map_apply he (MeasurableSet.of_discrete), Measure.map_apply he hs]
    conv_rhs => rw [← hc r, Measure.map_apply (measurable_const_add r) (he hs)]
    rfl
  · have hb : P.bind (fun _ ↦ (Measure.count : Measure ℤ)) = Measure.count := by
      rw [Measure.bind_const, measure_univ, one_smul]
    refine ⟨hσ, ?_, ?_⟩
    · rw [hb]
      exact Measure.smul_absolutelyContinuous
    · rw [hb]
      exact Measure.absolutelyContinuous_smul two_ne_zero
  · rintro ⟨B, hB⟩
    rw [Measure.smul_apply, smul_eq_mul] at hB
    rcases B.finite_or_infinite with h | h
    · rw [Measure.count_apply_finite B h] at hB
      have : 2 * h.toFinset.card = 1 := by exact_mod_cast hB
      omega
    · rw [Measure.count_apply_infinite h] at hB
      simp at hB

/-- Test proof of `Kallenberg.exists_isVAddStationaryPair_not_tendsto_measure_apply_div`. -/
theorem exists_isVAddStationaryPair_not_tendsto_measure_apply_div (d : ℕ) :
    ∃ (ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))) (η : Ω → Unit) (B : ℕ → Set (EuclideanSpace ℝ (Fin d))),
      (∀ ω, ξ ω = 0) ∧ (∀ n, B n = Metric.ball 0 (1 / (n + 1))) ∧
      IsPointProcess ξ P ∧ (∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) ∧ Measurable η ∧
      IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P ∧
      (∀ n, MeasurableSet (B n)) ∧ (∀ n, volume (B n) ≠ 0) ∧ (∀ ε > 0, ∀ᶠ n in atTop, B n ⊆ Metric.ball 0 ε) ∧ P.bind ξ (B 0) ≠ ∞ ∧
      (∀ n, P {ω | ξ ω (B n) = 1} = 0 ∧ P {ω | 0 < ξ ω (B n)} = 0 ∧ P.bind ξ (B n) = 0) ∧
      ¬ Tendsto (fun n ↦ P {ω | ξ ω (B n) = 1} / P {ω | 0 < ξ ω (B n)}) atTop (𝓝 1) ∧
      ¬ Tendsto (fun n ↦ P {ω | 0 < ξ ω (B n)} / P.bind ξ (B n)) atTop (𝓝 1) := by
  have hb : P.bind (fun _ : Ω ↦ (0 : Measure (EuclideanSpace ℝ (Fin d)))) = 0 := by
    rw [Measure.bind_const, smul_zero]
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n ↦ by positivity
  refine ⟨fun _ ↦ 0, fun _ ↦ (), fun n ↦ Metric.ball 0 (1 / (n + 1)), fun _ ↦ rfl, fun _ ↦ rfl,
    ⟨⟨measurable_const, ae_of_all _ fun _ ↦ ⟨fun B _ ↦ by simp⟩⟩, ae_of_all _ fun _ B _ _ ↦ ⟨0, by simp⟩⟩,
    ae_of_all _ fun _ ↦ ⟨fun B _ _ ↦ ⟨0, by simp⟩, fun s ↦ Or.inl (by simp)⟩, measurable_const, fun r ↦ ?_,
    fun n ↦ measurableSet_ball, fun n ↦ (Metric.measure_ball_pos volume 0 (hpos n)).ne', fun ε hε ↦ ?_, by simp [hb],
    fun n ↦ ⟨by simp, by simp, by simp [hb]⟩, ?_, ?_⟩
  · simp only [Measure.vaddPair, Measure.map_zero]
    exact IdentDistrib.refl aemeasurable_const
  · filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε] with n hn
    exact Metric.ball_subset_ball hn.le
  · simp
  · simp [hb]

end Palm

end Kallenberg.Internal.Counterexamples.DegenerateCases
