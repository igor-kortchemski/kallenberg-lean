/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
import Kallenberg.Internal.Markov.Shift
import Kallenberg.Martingale.Definitions
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Cadlag
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The strong Markov property of Lévy processes

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.SemimartingaleIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-! ### Finite-dimensional laws of shifted increments -/

section FiniteDimensional

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [OpensMeasurableSpace E] [SecondCountableTopology E] [MeasurableSub₂ E]
  [IsProbabilityMeasure P]

/-- The order embedding `(0, t₁, ..., tₙ)` of a finite set of nonnegative times. -/
private noncomputable def orderEmbWithBot (I : Finset ℝ≥0) (i : Fin (I.card + 1)) : ℝ≥0 :=
  if h : i = 0 then 0 else I.orderEmbOfFin rfl (i.pred h)

private lemma orderEmbWithBot_of_ne_zero (I : Finset ℝ≥0) (i : Fin (I.card + 1)) (hi : i ≠ 0) :
    orderEmbWithBot I i = I.orderEmbOfFin rfl (i.pred hi) := by
  rw [orderEmbWithBot, dite_eq_right hi]

private lemma monotone_orderEmbWithBot (I : Finset ℝ≥0) : Monotone (orderEmbWithBot I) := by
  intro i j hij
  obtain rfl | hi := eq_or_ne i 0
  · simp [orderEmbWithBot]
  rw [orderEmbWithBot_of_ne_zero I i hi, orderEmbWithBot_of_ne_zero I j (by grind)]
  exact OrderEmbedding.monotone _ (by simpa)

/-- A continuous linear map sending the vector of increments to the vector of values on `I`. -/
private noncomputable def incrementsToRestrict (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Finset ℝ≥0) : (Fin I.card → E) →L[ℝ] (I → E) :=
  { toFun x i := ∑ j ≤ (I.orderIsoOfFin rfl).symm i, x j
    map_add' x y := by
      ext i
      simp only [Pi.add_apply]
      exact Finset.sum_add_distrib
    map_smul' c x := by
      ext i
      simp only [Pi.smul_apply]
      exact (Finset.smul_sum).symm
    cont := by fun_prop }

omit [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
  [MeasurableSub₂ E] [IsProbabilityMeasure P] in
private lemma incrementsToRestrict_increments_ae_eq_restrict {X : ℝ≥0 → Ω → E}
    (h : ∀ᵐ ω ∂P, X 0 ω = 0) (I : Finset ℝ≥0) :
    (fun ω ↦ I.restrict (fun t : ℝ≥0 ↦ X t ω)) =ᵐ[P]
      (incrementsToRestrict E I) ∘
        (fun ω i ↦ X (orderEmbWithBot I i.succ) ω - X (orderEmbWithBot I i.castSucc) ω) := by
  filter_upwards [h] with ω hω
  ext t
  simp only [Finset.restrict, incrementsToRestrict, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, Function.comp_apply]
  rw [Fin.sum_Iic_sub _ (fun j ↦ X (orderEmbWithBot I j) ω)]
  simp [hω, orderEmbWithBot, ← Finset.coe_orderIsoOfFin_apply]

omit [IsProbabilityMeasure P] in
/-- The finite-dimensional laws of the increments after a fixed time `q` are those of `X`. -/
private theorem map_restrict_shift_eq {X : ℝ≥0 → Ω → E} (hX : IsLevyProcess X P)
    (hXm : ∀ t, Measurable (X t)) (q : ℝ≥0) (I : Finset ℝ≥0) :
    P.map (fun ω (i : I) ↦ X (q + (i : ℝ≥0)) ω - X q ω) =
      P.map (fun ω (i : I) ↦ X (i : ℝ≥0) ω) := by
  let t : Fin (I.card + 1) → ℝ≥0 := orderEmbWithBot I
  let A : Fin I.card → Ω → E := fun i ω ↦ X (t i.succ) ω - X (t i.castSucc) ω
  let B : Fin I.card → Ω → E := fun i ω ↦ X (q + t i.succ) ω - X (q + t i.castSucc) ω
  have hAmeas (i : Fin I.card) : Measurable (A i) :=
    (hXm _).sub (hXm _)
  have hBmeas (i : Fin I.card) : Measurable (B i) :=
    (hXm _).sub (hXm _)
  have hAindep : iIndepFun A P :=
    hX.hasIndepIncrements I.card t (monotone_orderEmbWithBot I)
  have hBindep : iIndepFun B P := by
    refine hX.hasIndepIncrements I.card (fun i ↦ q + t i) ?_
    intro i j hij
    simpa only [add_comm] using add_le_add_left (monotone_orderEmbWithBot I hij) q
  have hlaw (i : Fin I.card) : P.map (A i) = P.map (B i) := by
    have hle : t i.castSucc ≤ t i.succ := monotone_orderEmbWithBot I (Fin.castSucc_le_succ i)
    have hstat := hX.hasStationaryIncrements (t i.castSucc) (q + t i.castSucc)
      (t i.succ - t i.castSucc)
    have h1 : t i.castSucc + (t i.succ - t i.castSucc) = t i.succ :=
      add_tsub_cancel_of_le hle
    have h2 : q + t i.castSucc + (t i.succ - t i.castSucc) = q + t i.succ := by
      rw [add_assoc, add_tsub_cancel_of_le hle]
    rw [h1, h2] at hstat
    exact hstat.map_eq
  have hAae : AEMeasurable (fun ω (i : Fin I.card) ↦ A i ω) P :=
    aemeasurable_pi_iff.2 fun i ↦ (hAmeas i).aemeasurable
  have hBae : AEMeasurable (fun ω (i : Fin I.card) ↦ B i ω) P :=
    aemeasurable_pi_iff.2 fun i ↦ (hBmeas i).aemeasurable
  have hmapAB : P.map (fun ω (i : Fin I.card) ↦ A i ω) = P.map (fun ω (i : Fin I.card) ↦ B i ω) := by
    have h1 := hAindep.map_fun_eq_pi_map fun i ↦ (hAmeas i).aemeasurable
    have h2 := hBindep.map_fun_eq_pi_map fun i ↦ (hBmeas i).aemeasurable
    rw [h1, h2]
    congr 1
    funext i
    exact hlaw i
  let C := incrementsToRestrict E I
  have hCmeas : Measurable C := C.continuous.measurable
  have hmapC : P.map (fun ω ↦ C (fun i ↦ A i ω)) = P.map (fun ω ↦ C (fun i ↦ B i ω)) := by
    have h1 := congrArg (fun ν => Measure.map C ν) hmapAB
    rw [AEMeasurable.map_map_of_aemeasurable hCmeas.aemeasurable hAae,
      AEMeasurable.map_map_of_aemeasurable hCmeas.aemeasurable hBae] at h1
    simpa only [Function.comp_def] using h1
  have hZA : (fun ω ↦ I.restrict (fun t : ℝ≥0 ↦ X t ω)) =ᵐ[P]
      fun ω ↦ C (fun i ↦ A i ω) := by
    have h := incrementsToRestrict_increments_ae_eq_restrict (P := P) (X := X) hX.zero I
    refine h.mono fun ω hω ↦ ?_
    simpa only [Function.comp_def, C, A, t] using hω
  let Z : ℝ≥0 → Ω → E := fun s ω ↦ X (q + s) ω - X q ω
  have hZzero : ∀ᵐ ω ∂P, Z 0 ω = 0 := ae_of_all P fun ω ↦ by simp [Z]
  have hZB : (fun ω ↦ I.restrict (fun t : ℝ≥0 ↦ X (q + t) ω - X q ω)) =ᵐ[P]
      fun ω ↦ C (fun i ↦ B i ω) := by
    have h := incrementsToRestrict_increments_ae_eq_restrict (P := P) (X := Z) hZzero I
    refine h.mono fun ω hω ↦ ?_
    simp only [Function.comp_def] at hω
    change I.restrict (fun t : ℝ≥0 ↦ Z t ω) = C (fun i ↦ B i ω)
    rw [hω]
    congr 1
    funext i
    simp only [Z, B, t]
    abel
  have hmapA : P.map (fun ω ↦ C (fun i ↦ A i ω)) =
      P.map (fun ω (i : I) ↦ X (i : ℝ≥0) ω) := by
    simpa only [Finset.restrict_def] using (Measure.map_congr hZA).symm
  calc
    P.map (fun ω (i : I) ↦ X (q + (i : ℝ≥0)) ω - X q ω)
        = P.map (fun ω ↦ C (fun i ↦ B i ω)) := by
          simpa only [Finset.restrict_def] using Measure.map_congr hZB
    _ = P.map (fun ω ↦ C (fun i ↦ A i ω)) := hmapC.symm
    _ = P.map (fun ω (i : I) ↦ X (i : ℝ≥0) ω) := hmapA

/-- The law of the increments after a fixed time `q` is that of `X`. -/
private theorem map_shift_eq_map {X : ℝ≥0 → Ω → E} (hX : IsLevyProcess X P)
    (hXm : ∀ t, Measurable (X t)) (q : ℝ≥0) :
    P.map (fun ω (t : ℝ≥0) ↦ X (q + t) ω - X q ω) =
      P.map (fun ω (t : ℝ≥0) ↦ X t ω) := by
  have hXpath : Measurable (fun ω (t : ℝ≥0) ↦ X t ω) := measurable_pi_iff.2 hXm
  have hShiftPath : Measurable (fun ω (t : ℝ≥0) ↦ X (q + t) ω - X q ω) :=
    measurable_pi_iff.2 fun t ↦ (hXm _).sub (hXm _)
  refine (map_eq_iff_forall_finset_map_restrict_eq hShiftPath.aemeasurable hXpath.aemeasurable).2 fun I ↦ ?_
  simpa only [Finset.restrict_def] using map_restrict_shift_eq hX hXm q I

end FiniteDimensional

/-! ### Almost sure measurability of the shifted increments -/

section Measurability

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [MeasurableSub₂ E]
  [IsProbabilityMeasure P]

/-- The shifted increments of a process with almost surely right-continuous paths are almost
everywhere measurable. -/
private theorem aemeasurable_increments_of_measurable {X : ℝ≥0 → Ω → E}
    (hXm : ∀ t, Measurable (X t))
    (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    {ρ : Ω → ℝ≥0} (hρ : Measurable ρ) :
    AEMeasurable (fun ω (t : ℝ≥0) ↦ X (ρ ω + t) ω - X (ρ ω) ω) P := by
  classical
  obtain ⟨N, hNsub, hNm, hPN⟩ := exists_measurable_superset_of_null (ae_iff.1 hright)
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let Y : ℝ≥0 → Ω → E := fun t ω ↦ if ω ∈ N then 0 else X t ω
  have hYm (t : ℝ≥0) : Measurable (Y t) := Measurable.ite hNm measurable_const (hXm t)
  have hYright (ω : Ω) : IsRightContinuous fun t ↦ Y t ω := by
    by_cases hω : ω ∈ N
    · simp only [Y, ite_eq_left hω]
      exact continuous_const.isRightContinuous
    · have hr : IsRightContinuous fun t ↦ X t ω := by
        by_contra h
        exact hω (hNsub h)
      simpa only [Y, ite_eq_right hω] using hr
  have hθ : Measurable fun ω ↦ shiftPath (ρ ω) (fun t ↦ Y t ω) :=
    Kallenberg.Internal.Markov.measurable_shiftPath_of_isRightContinuous hYm hYright hρ
  have hΦ : Measurable fun (y : ℝ≥0 → E) (t : ℝ≥0) ↦ y t - y 0 :=
    measurable_pi_iff.2 fun t ↦ (measurable_pi_apply t).sub (measurable_pi_apply 0)
  have hmeas : Measurable fun ω (t : ℝ≥0) ↦ Y (ρ ω + t) ω - Y (ρ ω) ω := by
    convert hΦ.comp hθ using 1
    funext ω t
    simp only [Function.comp_apply, shiftPath, zero_add, add_comm t]
  have hae : (fun ω (t : ℝ≥0) ↦ Y (ρ ω + t) ω - Y (ρ ω) ω) =ᵐ[P]
      fun ω (t : ℝ≥0) ↦ X (ρ ω + t) ω - X (ρ ω) ω := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hPN] with ω hω
    funext t
    simp only [Y, ite_eq_right hω]
  exact hmeas.aemeasurable.congr hae

end Measurability

/-! ### The increments after a time with countably many values -/

section CountableRange

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace E] [Sub E] [MeasurableSub₂ E]

omit [IsProbabilityMeasure P] in
/-- Step for [kallenberg2021], after Corollary 16.10, for a time `ρ` with countably many values: on
an event `A` of the σ-field of the stopping time, the increments after `ρ` have the law of `X`,
multiplied by `P(A)`. -/
private theorem map_restrict_increments_of_countable_range {𝓕 : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → E} (hXm : ∀ t, Measurable (X t))
    (hX𝓕 : HasIndepFutureIncrements X 𝓕 P)
    (hshift : ∀ q : ℝ≥0, P.map (fun ω (t : ℝ≥0) ↦ X (q + t) ω - X q ω) =
      P.map (fun ω (t : ℝ≥0) ↦ X t ω))
    {ρ : Ω → ℝ≥0} (hcount : (Set.range ρ).Countable)
    (hΔρ : AEMeasurable (fun ω (t : ℝ≥0) ↦ X (ρ ω + t) ω - X (ρ ω) ω) P)
    {A : Set Ω} (hA : MeasurableSet A)
    (hAq : ∀ q : ℝ≥0, MeasurableSet[𝓕 q] (A ∩ {ω | ρ ω = q})) :
    (P.restrict A).map (fun ω (t : ℝ≥0) ↦ X (ρ ω + t) ω - X (ρ ω) ω) =
      P A • P.map (fun ω (t : ℝ≥0) ↦ X t ω) := by
  classical
  let D : Set ℝ≥0 := Set.range ρ
  let Δρ : Ω → ℝ≥0 → E := fun ω t ↦ X (ρ ω + t) ω - X (ρ ω) ω
  let G : ℝ≥0 → Ω → ℝ≥0 → E := fun q ω t ↦ X (q + t) ω - X q ω
  let B : ℝ≥0 → Set Ω := fun q ↦ A ∩ {ω | ρ ω = q}
  have hD : D.Countable := hcount
  have hBmeas (q : ℝ≥0) : MeasurableSet (B q) := 𝓕.le q _ (hAq q)
  have hdisj : D.PairwiseDisjoint B := by
    intro q₁ _ q₂ _ hne
    refine Set.disjoint_left.2 fun ω h1 h2 ↦ hne ?_
    exact h1.2.symm.trans h2.2
  have hun : A = ⋃ q ∈ D, B q := by
    ext ω
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hωA
      exact ⟨ρ ω, ⟨ω, rfl⟩, hωA, rfl⟩
    · rintro ⟨q, -, hωA, -⟩
      exact hωA
  have hGmeas (q : ℝ≥0) : Measurable (G q) :=
    measurable_pi_iff.2 fun t ↦ (hXm _).sub (hXm _)
  have hXpath : Measurable (fun ω (t : ℝ≥0) ↦ X t ω) := measurable_pi_iff.2 hXm
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hΔρ.restrict hS, Measure.restrict_apply₀' hA.nullMeasurableSet,
    Measure.smul_apply, smul_eq_mul]
  have hun' : Δρ ⁻¹' S ∩ A = ⋃ q ∈ D, G q ⁻¹' S ∩ B q := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq,
      exists_prop, B, Δρ, G]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨ρ ω, ⟨ω, rfl⟩, h1, h2, rfl⟩
    · rintro ⟨q, -, h1, h2, hq⟩
      refine ⟨?_, h2⟩
      rw [hq]
      exact h1
  rw [hun', measure_biUnion hD
    (fun q₁ h₁ q₂ h₂ hne ↦ (hdisj h₁ h₂ hne).mono Set.inter_subset_right Set.inter_subset_right)
    (fun q _ ↦ (hGmeas q hS).inter (hBmeas q))]
  conv_rhs => rw [hun, measure_biUnion hD hdisj (fun q _ ↦ hBmeas q), ← ENNReal.tsum_mul_right]
  refine tsum_congr fun q ↦ ?_
  have hInd := (Indep_iff (MeasurableSpace.comap (G (q : ℝ≥0)) inferInstance)
    (𝓕 (q : ℝ≥0)) P).1 (hX𝓕.indep (q : ℝ≥0))
  calc
    P (G (q : ℝ≥0) ⁻¹' S ∩ B (q : ℝ≥0)) = P (G (q : ℝ≥0) ⁻¹' S) * P (B (q : ℝ≥0)) :=
      hInd (G (q : ℝ≥0) ⁻¹' S) (B (q : ℝ≥0)) ⟨S, hS, rfl⟩ (hAq (q : ℝ≥0))
    _ = P (B (q : ℝ≥0)) * P (G (q : ℝ≥0) ⁻¹' S) := mul_comm _ _
    _ = P (B (q : ℝ≥0)) * P.map (fun ω (t : ℝ≥0) ↦ X t ω) S := by
      rw [← Measure.map_apply (hGmeas (q : ℝ≥0)) hS, hshift (q : ℝ≥0),
        Measure.map_apply hXpath hS]

end CountableRange

/-! ### From measure restrictions to identical distribution and independence -/

section SetIntegralOfMap

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The integral form of a measure identity on a restriction. -/
private theorem setIntegral_eq_of_map_restrict_eq {T : Type*} [MeasurableSpace T] {Δ : Ω → T}
    (hΔ : AEMeasurable Δ P) {μ : Measure T} {H : Set Ω} (h : (P.restrict H).map Δ = P H • μ)
    {g : T → ℝ} (hg : Measurable g) :
    ∫ ω in H, g (Δ ω) ∂P = P.real H * ∫ y, g y ∂μ := by
  rw [← integral_map (f := g) hΔ.restrict hg.aestronglyMeasurable, h, integral_smul_measure,
    smul_eq_mul]
  rfl

end SetIntegralOfMap

section EqualityFromMeasure

variable {Ω E : Type*} {𝓖 : MeasurableSpace Ω} {m : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- A process `Δ` has the law of `X` and is independent of `𝓖` if on each event of `𝓖` its law is
`P(F)` times that of `X`. -/
private theorem identDistrib_and_indep_of_map_restrict_eq {X : ℝ≥0 → Ω → E} [MeasurableSpace E]
    (hXm : ∀ t, Measurable (X t)) (h𝓖 : 𝓖 ≤ m) {Δ : Ω → ℝ≥0 → E} (hΔ : AEMeasurable Δ P)
    (h : ∀ F, MeasurableSet[𝓖] F → (P.restrict F).map Δ = P F • P.map (fun ω (t : ℝ≥0) ↦ X t ω)) :
    IdentDistrib Δ (fun ω (t : ℝ≥0) ↦ X t ω) P P ∧
      Indep (MeasurableSpace.comap Δ inferInstance) 𝓖 P := by
  have hXpath : Measurable (fun ω (t : ℝ≥0) ↦ X t ω) := measurable_pi_iff.2 hXm
  have h1 := h Set.univ MeasurableSet.univ
  rw [Measure.restrict_univ, measure_univ, one_smul] at h1
  refine ⟨⟨hΔ, hXpath.aemeasurable, h1⟩, (Indep_iff _ _ _).2 ?_⟩
  rintro _ F ⟨G, hG, rfl⟩ hF
  have h2 := congrArg (fun ν : Measure (ℝ≥0 → E) ↦ ν G) (h F hF)
  simp only [Measure.map_apply_of_aemeasurable hΔ.restrict hG, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply₀' (h𝓖 F hF).nullMeasurableSet] at h2
  rw [h2, ← h1, Measure.map_apply_of_aemeasurable hΔ hG, mul_comm]

end EqualityFromMeasure

/-! ### Right-continuous grid approximation of a nonnegative time -/

section GridApproximation

variable {Ω : Type*}

/-- The mesh of the grid used to approximate a stopping time from above. -/
private noncomputable def timeGridStep (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

/-- The reciprocal of the mesh `timeGridStep n`. -/
private noncomputable def timeGridScale (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + 1

private lemma timeGridScale_pos (n : ℕ) : 0 < timeGridScale n := by
  unfold timeGridScale
  positivity

/-- The smallest grid point strictly larger than `t`. -/
private noncomputable def stoppingTimeGrid (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((Nat.floor (timeGridScale n * t) : ℝ≥0) + 1) / timeGridScale n

private lemma stoppingTimeGrid_gt (n : ℕ) (t : ℝ≥0) : t < stoppingTimeGrid n t := by
  unfold stoppingTimeGrid timeGridScale
  rw [lt_div_iff₀ (by positivity), mul_comm]
  exact Nat.lt_floor_add_one _

private lemma stoppingTimeGrid_le (n : ℕ) (t : ℝ≥0) :
    stoppingTimeGrid n t ≤ t + timeGridStep n := by
  unfold stoppingTimeGrid timeGridStep timeGridScale
  have hpos : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
  have h : (t + 1 / ((n : ℝ≥0) + 1)) * ((n : ℝ≥0) + 1) = ((n : ℝ≥0) + 1) * t + 1 := by
    rw [add_mul, one_div, inv_mul_cancel₀ hpos.ne', mul_comm t]
  rw [div_le_iff₀ hpos, h]
  exact add_le_add_left (Nat.floor_le zero_le) 1

private lemma stoppingTimeGrid_tendsto (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ stoppingTimeGrid n t) atTop (𝓝 t) := by
  have hu : Tendsto (fun n : ℕ ↦ timeGridStep n) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ ↦ t + timeGridStep n) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t) (f := atTop)).add hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ (stoppingTimeGrid_gt n t).le) (fun n ↦ stoppingTimeGrid_le n t)

private lemma natCast_sub_one_add_one_nnreal (k : ℕ) (hk : 1 ≤ k) :
    ((k - 1 : ℕ) : ℝ≥0) + 1 = (k : ℝ≥0) :=
  mod_cast Nat.sub_add_cancel hk

end GridApproximation

section GridStoppingTime

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0}

private lemma stoppingTimeGrid_countable (n : ℕ) :
    (Set.range fun ω ↦ stoppingTimeGrid n (τ ω)).Countable := by
  refine (Set.countable_range (fun k : ℕ ↦ (k : ℝ≥0) / timeGridScale n)).mono ?_
  rintro _ ⟨ω, rfl⟩
  refine ⟨Nat.floor (timeGridScale n * τ ω) + 1, ?_⟩
  simp only [stoppingTimeGrid, Nat.cast_add, Nat.cast_one]

private lemma stoppingTimeGrid_isStoppingTime
    (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)) (n : ℕ) :
    IsStoppingTime 𝓕 fun ω ↦ (stoppingTimeGrid n (τ ω) : WithTop ℝ≥0) := by
  intro q
  let r : ℝ≥0 := (Nat.floor (q * timeGridScale n) : ℝ≥0) / timeGridScale n
  have hrq : r ≤ q := by
    rw [div_le_iff₀ (timeGridScale_pos n)]
    exact Nat.floor_le (mul_nonneg q.coe_nonneg (timeGridScale_pos n).le)
  have hset : {ω | (stoppingTimeGrid n (τ ω) : WithTop ℝ≥0) ≤ q} =
      {ω | (τ ω : WithTop ℝ≥0) < (r : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, WithTop.coe_lt_coe]
    have hs : 0 < timeGridScale n := timeGridScale_pos n
    unfold stoppingTimeGrid
    change ((Nat.floor (timeGridScale n * τ ω) : ℝ≥0) + 1) / timeGridScale n ≤ q ↔
      τ ω < (Nat.floor (q * timeGridScale n) : ℝ≥0) / timeGridScale n
    rw [div_le_iff₀ hs, lt_div_iff₀ hs]
    have hcast : ((Nat.floor (timeGridScale n * τ ω) : ℝ≥0) + 1) =
        ((Nat.floor (timeGridScale n * τ ω) + 1 : ℕ) : ℝ≥0) := by push_cast; norm_num
    rw [hcast, ← Nat.le_floor_iff (α := ℝ≥0) (mul_nonneg q.coe_nonneg hs.le),
      ← Nat.lt_iff_add_one_le, Nat.floor_lt (R := ℝ≥0) (mul_nonneg hs.le (τ ω).coe_nonneg),
      mul_comm (timeGridScale n) (τ ω)]
  rw [hset]
  exact 𝓕.mono hrq _ (hτ.measurableSet_lt r)

private lemma stoppingTimeGrid_eq_iff {n : ℕ} {q : ℝ≥0}
    (hq : q ∈ Set.range fun ω ↦ stoppingTimeGrid n (τ ω)) (t : ℝ≥0) :
    stoppingTimeGrid n t = q ↔ q - timeGridStep n ≤ t ∧ t < q := by
  obtain ⟨ω₀, hω₀⟩ := hq
  let k := Nat.floor (timeGridScale n * τ ω₀) + 1
  have hkpos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hscale := timeGridScale_pos n
  have hq_eq : q = (k : ℝ≥0) / timeGridScale n := by
    rw [← hω₀]
    simp only [stoppingTimeGrid, k, Nat.cast_add, Nat.cast_one]
  have hstep_le_q : timeGridStep n ≤ q := by
    rw [hq_eq]
    simp only [timeGridStep, timeGridScale]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hkpos
  have hq_step : q - timeGridStep n = ((k - 1 : ℕ) : ℝ≥0) / timeGridScale n := by
    rw [tsub_eq_iff_eq_add_of_le hstep_le_q, hq_eq]
    rw [← natCast_sub_one_add_one_nnreal k hkpos]
    simp only [timeGridStep, timeGridScale, add_div]
  constructor
  · intro hst
    have hst' := hst
    rw [hq_eq] at hst'
    have hnum : ((Nat.floor (timeGridScale n * t) + 1 : ℕ) : ℝ≥0) = (k : ℝ≥0) := by
      apply (div_left_inj' hscale.ne').1
      have h1 : stoppingTimeGrid n t = (k : ℝ≥0) / timeGridScale n := hst'
      simpa only [stoppingTimeGrid, Nat.cast_add, Nat.cast_one] using h1
    have hk_eq : Nat.floor (timeGridScale n * t) + 1 = k := Nat.cast_injective hnum
    have hf : Nat.floor (timeGridScale n * t) = k - 1 := by omega
    have hfloor := (Nat.floor_eq_iff (R := ℝ≥0)
      (mul_nonneg hscale.le t.coe_nonneg)).1 hf
    constructor
    · rw [hq_step, div_le_iff₀ hscale]
      have h := hfloor.1
      rwa [mul_comm (timeGridScale n) t] at h
    · rw [hq_eq, lt_div_iff₀ hscale]
      have h := hfloor.2
      rw [natCast_sub_one_add_one_nnreal k hkpos] at h
      rwa [mul_comm (timeGridScale n) t] at h
  · rintro ⟨hge, hlt⟩
    have hge' := hge
    rw [hq_step] at hge'
    have hlt' := hlt
    rw [hq_eq] at hlt'
    have h1 : ((k - 1 : ℕ) : ℝ≥0) ≤ timeGridScale n * t := by
      have h := (div_le_iff₀ hscale).1 hge'
      rwa [mul_comm t (timeGridScale n)] at h
    have h2 : timeGridScale n * t < (k : ℝ≥0) := by
      have h := (lt_div_iff₀ hscale).1 hlt'
      rwa [mul_comm t (timeGridScale n)] at h
    have hfloor : Nat.floor (timeGridScale n * t) = k - 1 := by
      have h3 : k - 1 ≤ Nat.floor (timeGridScale n * t) :=
        (Nat.le_floor_iff (α := ℝ≥0) (mul_nonneg hscale.le t.coe_nonneg)).2 h1
      have h4 : Nat.floor (timeGridScale n * t) < k :=
        (Nat.floor_lt (R := ℝ≥0) (mul_nonneg hscale.le t.coe_nonneg)).2 h2
      omega
    rw [hq_eq]
    have hL : ((Nat.floor (timeGridScale n * t) : ℝ≥0) + 1) =
        ((Nat.floor (timeGridScale n * t) + 1 : ℕ) : ℝ≥0) := by push_cast; norm_num
    have hnum : ((Nat.floor (timeGridScale n * t) + 1 : ℕ) : ℝ≥0) = (k : ℝ≥0) := by
      rw [hfloor, Nat.cast_add, Nat.cast_one, natCast_sub_one_add_one_nnreal k hkpos]
    rw [stoppingTimeGrid, hL, hnum]

end GridStoppingTime

/-! ### Events strictly before a stopping time -/

section AmbientSpaceInter

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

private lemma measurableSet_ambientSpace_inter_lt {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω} (hA : MeasurableSet[hτ.ambientSpace] A) (r : ℝ≥0) :
    MeasurableSet[𝓕 r] (A ∩ {ω | τ ω < (r : WithTop ℝ≥0)}) := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ r) with rfl | hr
  · have hEq : A ∩ {ω | τ ω < ((0 : ℝ≥0) : WithTop ℝ≥0)} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _
      cases h : τ ω with
      | top => exact not_lt_of_ge le_top
      | coe t => exact not_lt_of_ge (WithTop.coe_le_coe.2 (zero_le : (0 : ℝ≥0) ≤ t))
    rw [hEq]
    exact @MeasurableSet.empty Ω (𝓕 0)
  let s : ℕ → ℝ≥0 := fun n ↦ r * (n : ℝ≥0) / ((n : ℝ≥0) + 1)
  have hs_lt (n : ℕ) : s n < r := by
    unfold s
    rw [div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hr
  have hs_tendsto : Tendsto s atTop (𝓝 r) := by
    have h := tendsto_natCast_div_add_atTop (𝕜 := ℝ≥0) 1
    have hmul := (tendsto_const_nhds (x := r) (f := atTop)).mul h
    simpa [s, mul_comm, mul_div_assoc] using hmul
  have hset_union : {ω | τ ω < (r : WithTop ℝ≥0)} =
      ⋃ n : ℕ, {ω | τ ω ≤ (s n : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hlt
      obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, τ ω = t := by
        cases h : τ ω with
        | top => rw [h] at hlt; exact absurd hlt (not_lt_of_ge le_top)
        | coe t => exact ⟨t, rfl⟩
      rw [ht] at hlt ⊢
      have htlt : t < r := WithTop.coe_lt_coe.1 hlt
      have hev : ∀ᶠ n in atTop, t < s n :=
        hs_tendsto.eventually (eventually_gt_nhds htlt)
      obtain ⟨n, hn⟩ := hev.exists
      exact ⟨n, WithTop.coe_le_coe.2 hn.le⟩
    · rintro ⟨n, hn⟩
      exact hn.trans_lt (WithTop.coe_lt_coe.2 (hs_lt n))
  have hEq : A ∩ {ω | τ ω < (r : WithTop ℝ≥0)} =
      ⋃ n : ℕ, A ∩ {ω | τ ω ≤ (s n : WithTop ℝ≥0)} := by
    rw [← Set.inter_iUnion, hset_union]
  rw [hEq]
  exact MeasurableSet.iUnion fun n ↦ 𝓕.mono (hs_lt n).le _ (hA.2 (s n))

private lemma stoppingTimeGrid_ambient_inter {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0))
    {A : Set Ω} (hA : MeasurableSet[hτ.ambientSpace] A) (n : ℕ) (q : ℝ≥0) :
    MeasurableSet[𝓕 q] (A ∩ {ω | stoppingTimeGrid n (τ ω) = q}) := by
  by_cases hq : q ∈ Set.range fun ω ↦ stoppingTimeGrid n (τ ω)
  · have hset : {ω | stoppingTimeGrid n (τ ω) = q} =
        {ω | q - timeGridStep n ≤ τ ω ∧ τ ω < q} := by
      ext ω
      exact stoppingTimeGrid_eq_iff (τ := τ) hq (τ ω)
    have hEq : A ∩ {ω | stoppingTimeGrid n (τ ω) = q} =
        (A ∩ {ω | (τ ω : WithTop ℝ≥0) < (q : WithTop ℝ≥0)}) \
          (A ∩ {ω | (τ ω : WithTop ℝ≥0) <
            ((q - timeGridStep n : ℝ≥0) : WithTop ℝ≥0)}) := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_sdiff, hset, WithTop.coe_lt_coe]
      constructor
      · rintro ⟨hAω, hge, hlt⟩
        exact ⟨⟨hAω, hlt⟩, fun h ↦ not_lt_of_ge hge h.2⟩
      · rintro ⟨⟨hAω, hlt⟩, hnot⟩
        have hge : q - timeGridStep n ≤ τ ω := le_of_not_gt (fun h ↦ hnot ⟨hAω, h⟩)
        exact ⟨hAω, hge, hlt⟩
    have h1 := measurableSet_ambientSpace_inter_lt hτ hA q
    have h2' := measurableSet_ambientSpace_inter_lt hτ hA (q - timeGridStep n)
    have h2 : MeasurableSet[𝓕 q]
        (A ∩ {ω | (τ ω : WithTop ℝ≥0) <
          ((q - timeGridStep n : ℝ≥0) : WithTop ℝ≥0)}) :=
      𝓕.mono tsub_le_self _ h2'
    rw [hEq]
    exact h1.diff h2
  · have hempty : {ω | stoppingTimeGrid n (τ ω) = q} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hω ↦ hq ⟨ω, hω⟩
    simp [hempty]

end AmbientSpaceInter

/-! ### The strong Markov property -/

section StrongMarkov

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {d : ℕ}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], after Corollary 16.10, the strong Markov property: let `X` be a Lévy process
for `𝓕`, with almost surely right-continuous paths, and let `τ` be a finite optional time. Then the
process `X_{τ + t} - X_τ` has the law of `X` and is independent of `𝓕_τ`. -/
theorem identDistrib_and_indep_of_isLevyProcess_of_isStoppingTime
    (hX : IsLevyProcess X P) (hX𝓕 : HasIndepFutureIncrements X 𝓕 P)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    IdentDistrib (fun ω t ↦ X (τ ω + t) ω - X (τ ω) ω) (fun ω t ↦ X t ω) P P ∧
      Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X (τ ω + t) ω - X (τ ω) ω) inferInstance)
        hτ.ambientSpace P := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let Δ : Ω → ℝ≥0 → E := fun ω t ↦ X (τ ω + t) ω - X (τ ω) ω
  let Δn : ℕ → Ω → ℝ≥0 → E := fun n ω t ↦
    X (stoppingTimeGrid n (τ ω) + t) ω - X (stoppingTimeGrid n (τ ω)) ω
  have hτm : Measurable τ := by
    simpa only [WithTop.untopD_coe] using hτ.measurable'.untopD 0
  have hXm : ∀ t, Measurable (X t) := fun t ↦ (hX𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hXpath : Measurable (fun ω (t : ℝ≥0) ↦ X t ω) := measurable_pi_iff.2 hXm
  have hshift : ∀ q : ℝ≥0, P.map (fun ω (t : ℝ≥0) ↦ X (q + t) ω - X q ω) =
      P.map (fun ω (t : ℝ≥0) ↦ X t ω) := fun q ↦ map_shift_eq_map hX hXm q
  have hgrid_stop (n : ℕ) := stoppingTimeGrid_isStoppingTime (𝓕 := 𝓕) hτ n
  have hgrid_meas (n : ℕ) : Measurable fun ω ↦ stoppingTimeGrid n (τ ω) := by
    simpa only [WithTop.untopD_coe] using (hgrid_stop n).measurable'.untopD 0
  have hΔ : AEMeasurable Δ P := aemeasurable_increments_of_measurable hXm hright hτm
  have hΔn (n : ℕ) : AEMeasurable (Δn n) P :=
    aemeasurable_increments_of_measurable hXm hright (hgrid_meas n)
  obtain ⟨N, hNsub, hNm, hPN⟩ := exists_measurable_superset_of_null (ae_iff.1 hright)
  have hright_off : ∀ ω ∉ N, IsRightContinuous fun t ↦ X t ω := by
    intro ω hω
    by_contra h
    exact hω (hNsub h)
  have hconv_eval : ∀ (ω : Ω) (hω : ω ∉ N) (t : ℝ≥0),
      Tendsto (fun n : ℕ ↦ X (stoppingTimeGrid n (τ ω) + t) ω) atTop
        (𝓝 (X (τ ω + t) ω)) := by
    intro ω hω t
    have hadd : Tendsto (fun n : ℕ ↦ stoppingTimeGrid n (τ ω) + t) atTop
        (𝓝[>] (τ ω + t)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨(stoppingTimeGrid_tendsto (τ ω)).add_const t, ?_⟩
      exact Filter.Eventually.of_forall fun n ↦
        Set.mem_Ioi.mpr (by
          simpa only [add_comm] using add_lt_add_left (stoppingTimeGrid_gt n (τ ω)) t)
    exact ((hright_off ω hω (τ ω + t)).tendsto).comp hadd
  have hmap_restrict : ∀ (A : Set Ω), MeasurableSet[hτ.ambientSpace] A →
      (P.restrict A).map Δ = P A • P.map (fun ω (t : ℝ≥0) ↦ X t ω) := by
    intro A hA
    have hmapn (n : ℕ) : (P.restrict A).map (Δn n) =
        P A • P.map (fun ω (t : ℝ≥0) ↦ X t ω) :=
      map_restrict_increments_of_countable_range hXm hX𝓕 hshift
        (stoppingTimeGrid_countable (τ := τ) n) (hΔn n) hA.1
        (fun q ↦ stoppingTimeGrid_ambient_inter hτ hA n q)
    have hAfm : MeasurableSet A := hA.1
    have hfin : IsFiniteMeasure (P A • P.map (fun ω (t : ℝ≥0) ↦ X t ω)) :=
      Measure.smul_finite _ (measure_ne_top P A)
    have hfinJ : ∀ J : Finset ℝ≥0, IsFiniteMeasure
        ((P A • P.map (fun ω (t : ℝ≥0) ↦ X t ω)).map J.restrict) := fun J ↦ by
      constructor
      rw [Measure.map_apply (Finset.measurable_restrict J) MeasurableSet.univ]
      exact measure_lt_top (P A • P.map (fun ω (t : ℝ≥0) ↦ X t ω)) Set.univ
    refine IsProjectiveLimit.unique (P := fun J : Finset ℝ≥0 ↦
      (P A • P.map (fun ω (t : ℝ≥0) ↦ X t ω)).map J.restrict) (fun J ↦ ?_) fun J ↦ rfl
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
    have hJ : Measurable (J.restrict (π := fun _ : ℝ≥0 ↦ EuclideanSpace ℝ (Fin d))) :=
      Finset.measurable_restrict J
    have hg : Measurable fun y : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ g (J.restrict y) :=
      g.continuous.measurable.comp hJ
    have hconv : Tendsto (fun n : ℕ ↦ ∫ ω in A, g (J.restrict (Δn n ω)) ∂P) atTop
        (𝓝 (∫ ω in A, g (J.restrict (Δ ω)) ∂P)) := by
      simp only [← integral_indicator hAfm]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖) (fun n ↦ ?_)
        (integrable_const _) (fun n ↦ ae_of_all _ fun ω ↦ ?_) ?_
      · exact ((g.continuous.measurable.comp hJ).comp_aemeasurable (hΔn n)).aestronglyMeasurable.indicator hAfm
      · exact (norm_indicator_le_norm_self _ _).trans (g.norm_coe_le_norm _)
      · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hPN] with ω hω
        by_cases hωA : ω ∈ A
        · have hcomp : Tendsto (fun n : ℕ ↦ g (J.restrict (Δn n ω))) atTop
              (𝓝 (g (J.restrict (Δ ω)))) := by
            refine (g.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun t : J ↦ ?_)
            exact ((hconv_eval ω hω (t : ℝ≥0)).sub (by
              simpa using hconv_eval ω hω 0))
          simpa only [Set.indicator_of_mem hωA] using hcomp
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards with n
          simp only [Set.indicator_of_notMem hωA]
    have hn (n : ℕ) := setIntegral_eq_of_map_restrict_eq (hΔn n) (hmapn n) hg
    have h1 := hconv
    simp only [hn] at h1
    have h2 : ∫ ω in A, g (J.restrict (Δ ω)) ∂P =
        P.real A * ∫ y, g (J.restrict y) ∂(P.map fun ω (t : ℝ≥0) ↦ X t ω) :=
      tendsto_nhds_unique h1 tendsto_const_nhds
    rw [integral_map hJ.aemeasurable g.continuous.measurable.aestronglyMeasurable,
      integral_map hJ.aemeasurable g.continuous.measurable.aestronglyMeasurable,
      integral_map (f := fun y ↦ g (J.restrict y)) hΔ.restrict hg.aestronglyMeasurable, h2,
      integral_smul_measure, smul_eq_mul]
    rfl
  have hresult := identDistrib_and_indep_of_map_restrict_eq (P := P) (𝓖 := hτ.ambientSpace)
    (X := X) hXm (fun _ hA ↦ hA.1) hΔ hmap_restrict
  simpa only [Δ] using hresult

end StrongMarkov

end Kallenberg.Internal.LevyProcesses
