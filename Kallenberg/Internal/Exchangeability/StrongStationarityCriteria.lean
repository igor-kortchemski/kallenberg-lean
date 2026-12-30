/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.SequenceRestrict
public import Kallenberg.Internal.Exchangeability.SequenceStopping
public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.InvarianceLawChecks
public import Kallenberg.Internal.Exchangeability.FinitePatternExchangeability
public import Kallenberg.Internal.Exchangeability.DeFinettiRepresentation

/-! # Auxiliary results: Strong stationarity of infinite sequences

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.StrongStationarity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.Exchangeability

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℕ m}

/-- For a sequence `ξ`, the one-step shift invariance property: on every event `A` of the past
`𝓕 n`, the shifted sequence `θ_n ξ` and its one-step shift `θ_{n+1} ξ` have the same law. -/
def IsFiltrationOneStepShiftInvariant [MeasurableSpace S] (𝓕 : Filtration ℕ m) (ξ : ℕ → Ω → S)
    (P : Measure Ω) : Prop :=
  ∀ (n : ℕ) (A : Set Ω), MeasurableSet[𝓕 n] A →
    (P.restrict A).map (fun ω i ↦ ξ (i + n) ω) =
      (P.restrict A).map (fun ω i ↦ ξ (i + (n + 1)) ω)

private lemma map_shift_add_of_oneStep [MeasurableSpace S] {ξ : ℕ → Ω → S}
    (hH : IsFiltrationOneStepShiftInvariant 𝓕 ξ P) (n t : ℕ) {A : Set Ω}
    (hA : MeasurableSet[𝓕 n] A) :
    (P.restrict A).map (fun ω i ↦ ξ (i + n) ω) =
      (P.restrict A).map (fun ω i ↦ ξ (i + (n + t)) ω) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hAt : MeasurableSet[𝓕 (n + t)] A := 𝓕.mono (Nat.le_add_right n t) A hA
      have hstep := hH (n + t) A hAt
      calc
        (P.restrict A).map (fun ω i ↦ ξ (i + n) ω)
            = (P.restrict A).map (fun ω i ↦ ξ (i + (n + t)) ω) := ih
        _ = (P.restrict A).map (fun ω i ↦ ξ (i + ((n + t) + 1)) ω) := hstep
        _ = (P.restrict A).map (fun ω i ↦ ξ (i + (n + (t + 1))) ω) := by rfl

private lemma map_shift_apply_eq_of_oneStep [MeasurableSpace S] {ξ : ℕ → Ω → S}
    (had : ∀ k, Measurable (ξ k)) (hH : IsFiltrationOneStepShiftInvariant 𝓕 ξ P)
    (n : ℕ) {D : Set Ω} (hD : MeasurableSet[𝓕 n] D) {B : Set (ℕ → S)} (hB : MeasurableSet B) :
    P ((fun ω i ↦ ξ (i + (n + 1)) ω) ⁻¹' B ∩ D) =
      P ((fun ω i ↦ ξ (i + n) ω) ⁻¹' B ∩ D) := by
  have hθ0 : Measurable (fun ω (i : ℕ) ↦ ξ (i + n) ω) :=
    measurable_pi_iff.mpr fun i ↦ had (i + n)
  have hθ1 : Measurable (fun ω (i : ℕ) ↦ ξ (i + (n + 1)) ω) :=
    measurable_pi_iff.mpr fun i ↦ had (i + (n + 1))
  have hmap := congrArg (fun μ : Measure (ℕ → S) ↦ μ B) (hH n D hD)
  rw [Measure.map_apply hθ0 hB, Measure.map_apply hθ1 hB,
    Measure.restrict_apply (hθ0 hB), Measure.restrict_apply (hθ1 hB)] at hmap
  simpa [Set.inter_comm] using hmap.symm

private lemma measure_shift_min_eq_of_oneStep [IsProbabilityMeasure P] [MeasurableSpace S]
    {ξ : ℕ → Ω → S} (had : ∀ k, Measurable[𝓕 (k + 1)] (ξ k))
    (hH : IsFiltrationOneStepShiftInvariant 𝓕 ξ P)
    {τ : Ω → ℕ} (hτ : IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ℕ)))
    {B : Set (ℕ → S)} (hB : MeasurableSet B) :
    ∀ M : ℕ, P ((fun ω i ↦ ξ (i + min (τ ω) M) ω) ⁻¹' B) =
      P ((fun ω i ↦ ξ i ω) ⁻¹' B) := by
  have hadamb : ∀ k, Measurable (ξ k) := fun k ↦ (had k).mono (𝓕.le (k + 1)) le_rfl
  let fM : ℕ → Ω → (ℕ → S) := fun M ω i ↦ ξ (i + min (τ ω) M) ω
  have hfM : ∀ M, Measurable (fM M) := fun M ↦
    measurable_shift_of_measurable hadamb ((measurable_of_isStoppingTime_nat hτ).min measurable_const)
  intro M
  induction M with
  | zero =>
      change P ((fM 0) ⁻¹' B) = P ((fun ω i ↦ ξ i ω) ⁻¹' B)
      have hfun : fM 0 = fun ω i ↦ ξ i ω := by
        funext ω i
        simp [fM]
      rw [hfun]
  | succ M ih =>
      change P ((fM (M + 1)) ⁻¹' B) = P ((fun ω i ↦ ξ i ω) ⁻¹' B)
      change P ((fM M) ⁻¹' B) = P ((fun ω i ↦ ξ i ω) ⁻¹' B) at ih
      let A : Set Ω := {ω | τ ω ≤ M}
      let D : Set Ω := Aᶜ
      have hA : MeasurableSet[𝓕 M] A := by
        have := hτ M
        convert this using 1
        ext ω
        simp [A]
      have hD : MeasurableSet[𝓕 M] D := hA.compl
      have hfA : ∀ ω ∈ A, fM (M + 1) ω = fM M ω := by
        intro ω hω
        have hle : τ ω ≤ M := hω
        funext i
        simp only [fM]
        rw [min_eq_left (hle.trans (Nat.le_succ M)), min_eq_left hle]
      have hfD1 : ∀ ω ∈ D, fM (M + 1) ω = fun i ↦ ξ (i + (M + 1)) ω := by
        intro ω hω
        have hlt : M < τ ω := by
          simp only [D, A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
          exact hω
        have hle : M + 1 ≤ τ ω := hlt
        funext i
        simp only [fM]
        rw [min_eq_right hle]
      have hfD0 : ∀ ω ∈ D, fM M ω = fun i ↦ ξ (i + M) ω := by
        intro ω hω
        have hlt : M < τ ω := by
          simp only [D, A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
          exact hω
        have hle : M ≤ τ ω := Nat.le_of_lt hlt
        funext i
        simp only [fM]
        rw [min_eq_right hle]
      have hmeasA1 : MeasurableSet (A ∩ (fM (M + 1)) ⁻¹' B) :=
        (𝓕.le M) _ hA |>.inter ((hfM (M + 1)) hB)
      have hmeasD1 : MeasurableSet (D ∩ (fM (M + 1)) ⁻¹' B) :=
        (𝓕.le M) _ hD |>.inter ((hfM (M + 1)) hB)
      have hmeasA0 : MeasurableSet (A ∩ (fM M) ⁻¹' B) :=
        (𝓕.le M) _ hA |>.inter ((hfM M) hB)
      have hmeasD0 : MeasurableSet (D ∩ (fM M) ⁻¹' B) :=
        (𝓕.le M) _ hD |>.inter ((hfM M) hB)
      have hspl1 : P (A ∩ (fM (M + 1)) ⁻¹' B) + P (D ∩ (fM (M + 1)) ⁻¹' B) =
          P ((fM (M + 1)) ⁻¹' B) := by
        have hunion : (A ∩ (fM (M + 1)) ⁻¹' B) ∪ (D ∩ (fM (M + 1)) ⁻¹' B) =
            (fM (M + 1)) ⁻¹' B := by
          rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
        have hdisj : Disjoint (A ∩ (fM (M + 1)) ⁻¹' B) (D ∩ (fM (M + 1)) ⁻¹' B) := by
          rw [Set.disjoint_left]
          intro ω h1 h2
          exact h2.1 h1.1
        rw [← measure_union hdisj hmeasD1, hunion]
      have hspl0 : P (A ∩ (fM M) ⁻¹' B) + P (D ∩ (fM M) ⁻¹' B) =
          P ((fM M) ⁻¹' B) := by
        have hunion : (A ∩ (fM M) ⁻¹' B) ∪ (D ∩ (fM M) ⁻¹' B) = (fM M) ⁻¹' B := by
          rw [← Set.union_inter_distrib_right, Set.union_compl_self, Set.univ_inter]
        have hdisj : Disjoint (A ∩ (fM M) ⁻¹' B) (D ∩ (fM M) ⁻¹' B) := by
          rw [Set.disjoint_left]
          intro ω h1 h2
          exact h2.1 h1.1
        rw [← measure_union hdisj hmeasD0, hunion]
      have hApart : P (A ∩ (fM (M + 1)) ⁻¹' B) = P (A ∩ (fM M) ⁻¹' B) := by
        have hset : A ∩ (fM (M + 1)) ⁻¹' B = A ∩ (fM M) ⁻¹' B := by
          ext ω
          constructor
          · rintro ⟨hωA, hωB⟩
            refine ⟨hωA, ?_⟩
            change fM M ω ∈ B
            rw [← hfA ω hωA]
            exact hωB
          · rintro ⟨hωA, hωB⟩
            refine ⟨hωA, ?_⟩
            change fM (M + 1) ω ∈ B
            rw [hfA ω hωA]
            exact hωB
        rw [hset]
      have hDpart : P (D ∩ (fM (M + 1)) ⁻¹' B) = P (D ∩ (fM M) ⁻¹' B) := by
        have hset1 : D ∩ (fM (M + 1)) ⁻¹' B =
            D ∩ (fun ω i ↦ ξ (i + (M + 1)) ω) ⁻¹' B := by
          ext ω
          by_cases hω : ω ∈ D
          · simp only [Set.mem_inter_iff, Set.mem_preimage, hω, true_and]
            rw [hfD1 ω hω]
          · simp [hω]
        have hset0 : D ∩ (fM M) ⁻¹' B =
            D ∩ (fun ω i ↦ ξ (i + M) ω) ⁻¹' B := by
          ext ω
          by_cases hω : ω ∈ D
          · simp only [Set.mem_inter_iff, Set.mem_preimage, hω, true_and]
            rw [hfD0 ω hω]
          · simp [hω]
        rw [hset1, hset0]
        simpa [Set.inter_comm] using map_shift_apply_eq_of_oneStep hadamb hH M hD hB
      calc
        P ((fM (M + 1)) ⁻¹' B)
            = P (A ∩ (fM (M + 1)) ⁻¹' B) + P (D ∩ (fM (M + 1)) ⁻¹' B) := hspl1.symm
        _ = P (A ∩ (fM M) ⁻¹' B) + P (D ∩ (fM M) ⁻¹' B) := by rw [hApart, hDpart]
        _ = P ((fM M) ⁻¹' B) := hspl0
        _ = P ((fun ω i ↦ ξ i ω) ⁻¹' B) := ih

private lemma condExp_shift_eq_of_oneStep [IsProbabilityMeasure P] [MeasurableSpace S]
    {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable[𝓕 (k + 1)] (ξ k))
    (hH : IsFiltrationOneStepShiftInvariant 𝓕 ξ P)
    (n : ℕ) {B : Set (ℕ → S)} (hB : MeasurableSet B) :
    P⟦(fun ω i ↦ ξ (i + n) ω) ⁻¹' B | 𝓕 n⟧ =ᵐ[P]
      P⟦(fun ω i ↦ ξ (i + (n + 1)) ω) ⁻¹' B | 𝓕 n⟧ := by
  have hadamb : ∀ k, Measurable (ξ k) := fun k ↦ (hξ k).mono (𝓕.le (k + 1)) le_rfl
  let Y0 : Ω → (ℕ → S) := fun ω i ↦ ξ (i + n) ω
  let Y1 : Ω → (ℕ → S) := fun ω i ↦ ξ (i + (n + 1)) ω
  have hY0 : Measurable Y0 := measurable_pi_iff.mpr fun i ↦ hadamb (i + n)
  have hY1 : Measurable Y1 := measurable_pi_iff.mpr fun i ↦ hadamb (i + (n + 1))
  have hint0 : Integrable ((Y0 ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hY0 hB)
  have hint1 : Integrable ((Y1 ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator (hY1 hB)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (μ := P) (m := 𝓕 n) (𝓕.le n) hint0
    (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_ stronglyMeasurable_condExp.aestronglyMeasurable).symm
  intro s hs _
  rw [setIntegral_condExp (𝓕.le n) hint1 hs,
    setIntegral_indicator_preimage hY1.aemeasurable hB, setIntegral_indicator_preimage hY0.aemeasurable hB]
  have hm := congrArg ENNReal.toReal (map_shift_apply_eq_of_oneStep hadamb hH n hs hB)
  simpa [measureReal_def] using hm

private lemma prediction_measureReal_le_one [IsProbabilityMeasure P] [MeasurableSpace S]
    {ξ : ℕ → Ω → S} {π : ℕ → Ω → Measure (ℕ → S)} (hπ : IsPredictionSequence 𝓕 ξ π P)
    (n : ℕ) {B : Set (ℕ → S)} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂P, (π n ω).real B ≤ 1 := by
  let Y : Ω → (ℕ → S) := fun ω i ↦ ξ (i + n) ω
  let g : Ω → ℝ := (Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))
  have hbound : ∀ᵐ ω ∂P, g ω ≤ 1 :=
    Eventually.of_forall fun ω ↦ by
      by_cases h : Y ω ∈ B <;> simp [g, h]
  have hcond := condExp_le_nonneg_const (μ := P) (m := 𝓕 n) (f := g) (c := 1)
    zero_le_one hbound
  have hlam := (hπ.hasConditionalLaw n).condExp_eq B hB
  filter_upwards [hcond, hlam] with ω h1 h2
  rw [← h2]
  exact h1

private lemma prediction_measureReal_integrable [IsProbabilityMeasure P] [MeasurableSpace S]
    {ξ : ℕ → Ω → S} {π : ℕ → Ω → Measure (ℕ → S)} (hπ : IsPredictionSequence 𝓕 ξ π P)
    (n : ℕ) {B : Set (ℕ → S)} (hB : MeasurableSet B) :
    Integrable (fun ω ↦ (π n ω).real B) P := by
  have hle := prediction_measureReal_le_one hπ n hB
  have hm : Measurable (fun ω ↦ (π n ω).real B) :=
    (((Measure.measurable_coe hB).comp (hπ.measurable n)).ennreal_toReal).mono (𝓕.le n) le_rfl
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [hle] with ω hω
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact hω

private lemma identDistrib_comp_strictMono_of_oneStep [IsProbabilityMeasure P] [MeasurableSpace S]
    {ξ : ℕ → Ω → S} (had : ∀ k, Measurable[𝓕 (k + 1)] (ξ k))
    (hH : IsFiltrationOneStepShiftInvariant 𝓕 ξ P) :
    ∀ (r : ℕ) (n : ℕ) (A : Set Ω), MeasurableSet[𝓕 n] A →
      ∀ (k : Fin r → ℕ), StrictMono k →
        IdentDistrib (fun ω (i : Fin r) ↦ ξ (k i + n) ω)
          (fun ω (i : Fin r) ↦ ξ (i + n) ω) (P.restrict A) (P.restrict A) := by
  have hadamb : ∀ k, Measurable (ξ k) := fun k ↦ (had k).mono (𝓕.le (k + 1)) le_rfl
  intro r
  induction r with
  | zero =>
      intro n A hA k hk
      have hEq : (fun ω (i : Fin 0) ↦ ξ (k i + n) ω) =
          (fun ω (i : Fin 0) ↦ ξ (i + n) ω) := by
        funext ω i
        exact Fin.elim0 i
      rw [hEq]
      exact IdentDistrib.refl ((measurable_pi_iff.mpr fun i : Fin 0 ↦ hadamb (i + n)).aemeasurable.mono_measure
        Measure.restrict_le_self)
  | succ r ih =>
      have hzero : ∀ (n : ℕ) (A : Set Ω), MeasurableSet[𝓕 n] A →
          ∀ (k : Fin (r + 1) → ℕ), StrictMono k → k 0 = 0 →
            IdentDistrib (fun ω (i : Fin (r + 1)) ↦ ξ (k i + n) ω)
              (fun ω (i : Fin (r + 1)) ↦ ξ (i + n) ω) (P.restrict A) (P.restrict A) := by
        intro n A hA k hk hk0
        let Y : Ω → Fin (r + 1) → S := fun ω i ↦ ξ (k i + n) ω
        let X : Ω → Fin (r + 1) → S := fun ω i ↦ ξ (i + n) ω
        have hY : Measurable Y := measurable_pi_iff.mpr fun i ↦ hadamb (k i + n)
        have hX : Measurable X := measurable_pi_iff.mpr fun i ↦ hadamb (i + n)
        refine ⟨hY.aemeasurable.mono_measure Measure.restrict_le_self,
          hX.aemeasurable.mono_measure Measure.restrict_le_self, ?_⟩
        apply MeasureTheory.ext_of_generate_finite
          (Set.pi Set.univ '' Set.pi Set.univ (fun _ : Fin (r + 1) ↦ {s : Set S | MeasurableSet s}))
          generateFrom_pi.symm isPiSystem_pi
        · intro s hs
          rcases hs with ⟨t, ht, rfl⟩
          have htmeas : ∀ i, MeasurableSet (t i) := fun i ↦ ht i (Set.mem_univ i)
          let A' : Set Ω := A ∩ (fun ω ↦ ξ n ω) ⁻¹' t 0
          have hA' : MeasurableSet[𝓕 (n + 1)] A' :=
            (𝓕.mono (Nat.le_succ n) A hA).inter ((had n) (htmeas 0))
          let k' : Fin r → ℕ := fun j ↦ k j.succ - 1
          have hk_succ_pos : ∀ j : Fin r, 1 ≤ k j.succ := by
            intro j
            have hlt := hk (Fin.succ_pos j)
            rw [hk0] at hlt
            omega
          have hk' : StrictMono k' := by
            intro a b hab
            have hab' : (a.succ : Fin (r + 1)).val < (b.succ : Fin (r + 1)).val :=
              Nat.succ_lt_succ hab
            have hlab : a.succ < b.succ := Fin.lt_def.mpr hab'
            have h2 := hk hlab
            have h1 := hk_succ_pos a
            dsimp [k']
            omega
          let Y' : Ω → Fin r → S := fun ω j ↦ ξ (k j.succ + n) ω
          let X' : Ω → Fin r → S := fun ω j ↦ ξ (j.succ + n) ω
          have hIH := ih (n + 1) A' hA' k' hk'
          have hfun1 : (fun ω (j : Fin r) ↦ ξ (k' j + (n + 1)) ω) = Y' := by
            funext ω j
            simp only [Y', k']
            congr 1
            have h1 := hk_succ_pos j
            omega
          have hfun2 : (fun ω (j : Fin r) ↦ ξ (j + (n + 1)) ω) = X' := by
            funext ω j
            simp only [X']
            congr 1
            rw [Fin.val_succ]
            omega
          rw [hfun1, hfun2] at hIH
          have hY' : Measurable Y' := measurable_pi_iff.mpr fun j ↦ hadamb (k j.succ + n)
          have hX' : Measurable X' := measurable_pi_iff.mpr fun j ↦ hadamb (j.succ + n)
          let box' : Set (Fin r → S) := Set.pi Set.univ (fun j : Fin r ↦ t j.succ)
          have hbox : MeasurableSet box' :=
            MeasurableSet.pi Set.countable_univ (fun j _ ↦ htmeas j.succ)
          have hpreY' : MeasurableSet (Y' ⁻¹' box') := hY' hbox
          have hpreX' : MeasurableSet (X' ⁻¹' box') := hX' hbox
          have hsetY : (Y ⁻¹' Set.pi Set.univ t) ∩ A = (Y' ⁻¹' box') ∩ A' := by
            ext ω
            simp only [Y, Y', A', box', Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
              forall_true_left]
            constructor
            · rintro ⟨hYmem, hAω⟩
              refine ⟨?_, ⟨hAω, ?_⟩⟩
              · intro j
                exact hYmem j.succ
              · simpa [hk0] using hYmem 0
            · rintro ⟨hYmem, hAω, hA0⟩
              refine ⟨?_, hAω⟩
              intro i
              induction i using Fin.cases with
              | zero => simpa [hk0] using hA0
              | succ j => exact hYmem j
          have hsetX : (X ⁻¹' Set.pi Set.univ t) ∩ A = (X' ⁻¹' box') ∩ A' := by
            ext ω
            simp only [X, X', A', box', Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
              forall_true_left]
            constructor
            · rintro ⟨hXmem, hAω⟩
              refine ⟨?_, ⟨hAω, ?_⟩⟩
              · intro j
                exact hXmem j.succ
              · simpa using hXmem 0
            · rintro ⟨hXmem, hAω, hA0⟩
              refine ⟨?_, hAω⟩
              intro i
              induction i using Fin.cases with
              | zero => simpa using hA0
              | succ j => exact hXmem j
          have htbox : MeasurableSet (Set.pi Set.univ t) :=
            MeasurableSet.pi Set.countable_univ (fun i _ ↦ htmeas i)
          change ((P.restrict A).map Y) (Set.pi Set.univ t) =
            ((P.restrict A).map X) (Set.pi Set.univ t)
          rw [Measure.map_apply hY htbox, Measure.map_apply hX htbox,
            Measure.restrict_apply (hY htbox), Measure.restrict_apply (hX htbox), hsetY, hsetX,
            ← Measure.restrict_apply hpreY', ← Measure.restrict_apply hpreX']
          exact hIH.measure_mem_eq hbox
        · rw [Measure.map_apply hY MeasurableSet.univ, Measure.map_apply hX MeasurableSet.univ]
          simp
      intro n A hA k hk
      let k0 := k 0
      have hki : ∀ i : Fin (r + 1), k0 ≤ k i := fun i ↦ by
        exact hk.monotone (show (0 : Fin (r + 1)) ≤ i from Fin.zero_le i)
      let l : Fin (r + 1) → ℕ := fun i ↦ k i - k0
      have hl : StrictMono l := by
        intro a b hab
        have hlt := hk hab
        have ha := hki a
        dsimp [l]
        omega
      have hl0 : l 0 = 0 := by
        dsimp [l]
        omega
      have hAl : MeasurableSet[𝓕 (n + k0)] A :=
        𝓕.mono (Nat.le_add_right n k0) A hA
      have hz := hzero (n + k0) A hAl l hl hl0
      have hfunY : (fun ω (i : Fin (r + 1)) ↦ ξ (l i + (n + k0)) ω) =
          (fun ω (i : Fin (r + 1)) ↦ ξ (k i + n) ω) := by
        funext ω i
        congr 1
        dsimp [l]
        have ha := hki i
        omega
      rw [hfunY] at hz
      have hiter := map_shift_add_of_oneStep hH n k0 hA
      let u : (ℕ → S) → (Fin (r + 1) → S) := fun s i ↦ s i
      have hu : Measurable u := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)
      have hθnk : Measurable (fun ω (i : ℕ) ↦ ξ (i + (n + k0)) ω) :=
        measurable_pi_iff.mpr fun i ↦ hadamb (i + (n + k0))
      have hθn : Measurable (fun ω (i : ℕ) ↦ ξ (i + n) ω) :=
        measurable_pi_iff.mpr fun i ↦ hadamb (i + n)
      have hcomp : (P.restrict A).map (fun ω (i : Fin (r + 1)) ↦ ξ (i + (n + k0)) ω) =
          (P.restrict A).map (fun ω (i : Fin (r + 1)) ↦ ξ (i + n) ω) := by
        calc
          (P.restrict A).map (fun ω (i : Fin (r + 1)) ↦ ξ (i + (n + k0)) ω)
              = ((P.restrict A).map (fun ω (i : ℕ) ↦ ξ (i + (n + k0)) ω)).map u := by
                  rw [Measure.map_map hu hθnk]
                  rfl
          _ = ((P.restrict A).map (fun ω (i : ℕ) ↦ ξ (i + n) ω)).map u := by rw [hiter]
          _ = (P.restrict A).map (fun ω (i : Fin (r + 1)) ↦ ξ (i + n) ω) := by
                  rw [Measure.map_map hu hθn]
                  rfl
      have hX : Measurable (fun ω (i : Fin (r + 1)) ↦ ξ (i + n) ω) :=
        measurable_pi_iff.mpr fun i ↦ hadamb (i + n)
      refine ⟨hz.aemeasurable_fst, hX.aemeasurable.mono_measure Measure.restrict_le_self, ?_⟩
      exact hz.map_eq.trans hcomp

/-- The one-step shift-invariance criterion for an adapted sequence: `IsFiltrationContractable` is
equivalent to adaptedness together with the one-step identity on the past events. -/
theorem isFiltrationContractable_iff_measurable_and_oneStep [IsProbabilityMeasure P] [MeasurableSpace S]
    {ξ : ℕ → Ω → S} :
    IsFiltrationContractable 𝓕 ξ P ↔
      (∀ k, Measurable[𝓕 (k + 1)] (ξ k)) ∧ IsFiltrationOneStepShiftInvariant 𝓕 ξ P := by
  constructor
  · intro h
    refine ⟨h.measurable, ?_⟩
    intro n A hA
    have hc : IsContractable (fun i ↦ ξ (i + n)) (P.restrict A) := h.isContractableGiven n A hA
    have hdist := (isContractable_iff_forall_strictMono_of_isFiniteMeasure (P := P.restrict A)).mp hc
      (fun i ↦ i + 1) (fun a b hab ↦ Nat.add_lt_add_right hab 1)
    have hEqFun : (fun ω (i : ℕ) ↦ ξ ((i + 1) + n) ω) =
        (fun ω (i : ℕ) ↦ ξ (i + (n + 1)) ω) := by
      funext ω i
      congr 1
      omega
    rw [hEqFun] at hdist
    exact hdist.map_eq.symm
  · rintro ⟨had, hH⟩
    refine ⟨had, fun n A hA ↦ ?_⟩
    intro r f hf g hg
    have hfI := identDistrib_comp_strictMono_of_oneStep had hH r n A hA f hf
    have hgI := identDistrib_comp_strictMono_of_oneStep had hH r n A hA g hg
    exact hfI.trans hgI.symm

/-- For an adapted sequence, the one-step shift-invariance property is equivalent to strong
stationarity. -/
theorem isFiltrationOneStepShiftInvariant_iff_isStronglyStationary [IsProbabilityMeasure P]
    [MeasurableSpace S] {ξ : ℕ → Ω → S} (had : ∀ k, Measurable[𝓕 (k + 1)] (ξ k)) :
    IsFiltrationOneStepShiftInvariant 𝓕 ξ P ↔ IsStronglyStationary 𝓕 ξ P := by
  have hadamb : ∀ k, Measurable (ξ k) := fun k ↦ (had k).mono (𝓕.le (k + 1)) le_rfl
  constructor
  · intro hH
    refine ⟨had, ?_⟩
    intro τ hτ
    let f : Ω → (ℕ → S) := fun ω i ↦ ξ (i + τ ω) ω
    let g : Ω → (ℕ → S) := fun ω i ↦ ξ i ω
    have hf : Measurable f := measurable_shift_of_measurable hadamb (measurable_of_isStoppingTime_nat hτ)
    have hg : Measurable g := measurable_pi_iff.mpr hadamb
    apply IdentDistrib.mk hf.aemeasurable hg.aemeasurable
    apply Measure.ext
    intro B hB
    let AM : ℕ → Set Ω := fun M ↦ (fun ω i ↦ ξ (i + min (τ ω) M) ω) ⁻¹' B
    have hAM : ∀ M, MeasurableSet (AM M) := fun M ↦ by
      exact (measurable_shift_of_measurable hadamb ((measurable_of_isStoppingTime_nat hτ).min measurable_const)) hB
    have h_lim : ∀ ω : Ω, ∀ᶠ M in atTop, ω ∈ AM M ↔ ω ∈ f ⁻¹' B := by
      intro ω
      refine Filter.eventually_atTop.mpr ⟨τ ω, fun M hM ↦ ?_⟩
      have hmin : min (τ ω) M = τ ω := min_eq_left hM
      have hfun : (fun i ↦ ξ (i + min (τ ω) M) ω) = f ω := by
        funext i
        simp only [f]
        rw [hmin]
      change (fun i ↦ ξ (i + min (τ ω) M) ω) ∈ B ↔ f ω ∈ B
      rw [hfun]
    have htend : Tendsto (fun M ↦ P (AM M)) atTop (𝓝 (P (f ⁻¹' B))) :=
      tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure (L := atTop) (A := f ⁻¹' B)
        P hAM h_lim
    have hconst : Tendsto (fun M ↦ P (AM M)) atTop (𝓝 (P (g ⁻¹' B))) := by
      have hfun : (fun M ↦ P (AM M)) = fun _ ↦ P (g ⁻¹' B) := by
        funext M
        exact measure_shift_min_eq_of_oneStep had hH hτ hB M
      rw [hfun]
      exact tendsto_const_nhds
    have hmem : P (f ⁻¹' B) = P (g ⁻¹' B) := tendsto_nhds_unique htend hconst
    rw [Measure.map_apply hf hB, Measure.map_apply hg hB]
    exact hmem
  · intro hstat n A hA
    classical
    let τ : Ω → ℕ := fun ω ↦ if ω ∈ A then n else n + 1
    have hτstop : IsStoppingTime 𝓕 (fun ω ↦ (τ ω : WithTop ℕ)) := isStoppingTime_ite_const (Nat.le_succ n) hA
    have hτn1 : IsStoppingTime 𝓕 (fun _ : Ω ↦ ((n + 1 : ℕ) : WithTop ℕ)) :=
      isStoppingTime_const 𝓕 (n + 1)
    let f : Ω → (ℕ → S) := fun ω i ↦ ξ (i + τ ω) ω
    let g : Ω → (ℕ → S) := fun ω i ↦ ξ (i + (n + 1)) ω
    let h : Ω → (ℕ → S) := fun ω i ↦ ξ (i + n) ω
    have hAamb : MeasurableSet A := (𝓕.le n) A hA
    have hf : Measurable f := measurable_shift_of_measurable hadamb (measurable_of_isStoppingTime_nat hτstop)
    have hg : Measurable g := measurable_pi_iff.mpr fun i ↦ hadamb (i + (n + 1))
    have hfg : IdentDistrib f g P P := by
      have h1 : IdentDistrib f (fun ω i ↦ ξ i ω) P P := hstat.identDistrib τ hτstop
      have h2 : IdentDistrib g (fun ω i ↦ ξ i ω) P P :=
        hstat.identDistrib (fun _ ↦ n + 1) hτn1
      exact h1.trans h2.symm
    have h_eq : ∀ ω ∈ A, f ω = h ω := by
      intro ω hω
      have hτval : τ ω = n := by simp [τ, hω]
      funext i
      simp only [f, h, hτval]
    have h_eq_compl : ∀ ω ∈ Aᶜ, f ω = g ω := by
      intro ω hω
      have hnot : ω ∉ A := hω
      have hτval : τ ω = n + 1 := by simp [τ, hnot]
      funext i
      simp only [f, g, hτval]
    have hhf : h =ᵐ[P.restrict A] f := (ae_restrict_iff' hAamb).2 (.of_forall fun ω hω ↦ (h_eq ω hω).symm)
    exact (Measure.map_congr hhf).trans (map_restrict_eq_of_map_eq_of_eq_compl hf hg hAamb h_eq_compl hfg.map_eq)

/-- [kallenberg2021], Corollary 27.6, the part that holds in any measurable space: an infinite
sequence is `𝓕`-contractable iff it is `𝓕`-stationary. -/
theorem isFiltrationContractable_iff_isStronglyStationary [IsProbabilityMeasure P]
    [MeasurableSpace S] {ξ : ℕ → Ω → S} :
    IsFiltrationContractable 𝓕 ξ P ↔ IsStronglyStationary 𝓕 ξ P := by
  rw [isFiltrationContractable_iff_measurable_and_oneStep]
  constructor
  · rintro ⟨had, hH⟩
    exact (isFiltrationOneStepShiftInvariant_iff_isStronglyStationary had).mp hH
  · intro hstat
    exact ⟨hstat.measurable,
      (isFiltrationOneStepShiftInvariant_iff_isStronglyStationary hstat.measurable).mpr hstat⟩

/-- For a sequence in a standard Borel space, the filtered exchangeability property is equivalent
to filtered contractability. -/
theorem isFiltrationExchangeable_iff_isFiltrationContractable [IsProbabilityMeasure P]
    [MeasurableSpace S] [StandardBorelSpace S] {ξ : ℕ → Ω → S} :
    IsFiltrationExchangeable 𝓕 ξ P ↔ IsFiltrationContractable 𝓕 ξ P := by
  constructor
  · intro h
    exact ⟨h.measurable, fun n A hA ↦ isContractable_of_isExchangeable (h.isExchangeableGiven n A hA)⟩
  · intro h
    refine ⟨h.measurable, fun n A hA ↦ ?_⟩
    let X : ℕ → Ω → S := fun i ↦ ξ (i + n)
    let Q₀ : Measure Ω := P.restrict A
    have hXm : ∀ i, Measurable (X i) := fun i ↦
      (h.measurable (i + n)).mono (𝓕.le (i + n + 1)) le_rfl
    have hc : IsContractable X Q₀ := h.isContractableGiven n A hA
    by_cases hzero : P A = 0
    · have hQ₀ : Q₀ = 0 := Measure.restrict_eq_zero.mpr hzero
      rw [isExchangeable_iff_forall_perm]
      intro π
      change IdentDistrib (fun ω i ↦ X (π i) ω) (fun ω i ↦ X i ω) Q₀ Q₀
      rw [hQ₀]
      exact ⟨aemeasurable_zero_measure, aemeasurable_zero_measure, by simp⟩
    · let c : ℝ≥0∞ := (P A)⁻¹
      let Q : Measure Ω := c • Q₀
      have hPAfin : P A ≠ ∞ := measure_ne_top P A
      have hQuniv : Q Set.univ = 1 := by
        dsimp [Q, Q₀, c]
        rw [Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hzero hPAfin]
      have hQprob : IsProbabilityMeasure Q := ⟨hQuniv⟩
      have hcQ : IsContractable X Q := by
        intro r f hf g hg
        have hdist := hc r f hf g hg
        have hfm : Measurable (fun ω (i : Fin r) ↦ X (f i) ω) :=
          measurable_pi_iff.mpr fun i ↦ hXm (f i)
        have hgm : Measurable (fun ω (i : Fin r) ↦ X (g i) ω) :=
          measurable_pi_iff.mpr fun i ↦ hXm (g i)
        refine ⟨hfm.aemeasurable, hgm.aemeasurable, ?_⟩
        change Measure.map (fun ω (i : Fin r) ↦ X (f i) ω) (c • Q₀) =
          Measure.map (fun ω (i : Fin r) ↦ X (g i) ω) (c • Q₀)
        rw [Measure.map_smul c hfm.aemeasurable, Measure.map_smul c hgm.aemeasurable]
        rw [hdist.map_eq]
      have hexQ : IsExchangeable X Q :=
        ((isExchangeable_isContractable_isMixedIID_exists_isIIDDirectedBy_tfae (P := Q) hXm).out 2 1).mp hcQ
      have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr hPAfin
      have hctop : c ≠ ∞ := ENNReal.inv_ne_top.mpr hzero
      have hXseq : Measurable (fun ω (i : ℕ) ↦ X i ω) := measurable_pi_iff.mpr hXm
      rw [isExchangeable_iff_forall_perm]
      intro π
      have hXπm : ∀ i, Measurable (X (π i)) := fun i ↦ hXm (π i)
      have hXπseq : Measurable (fun ω (i : ℕ) ↦ X (π i) ω) := measurable_pi_iff.mpr hXπm
      refine ⟨hXπseq.aemeasurable, hXseq.aemeasurable, ?_⟩
      have hπQ := (isExchangeable_iff_forall_perm.mp hexQ) π
      apply Measure.ext
      intro B hB
      have hval := congrArg (fun μ : Measure (ℕ → S) ↦ μ B) hπQ.map_eq
      have hmapπ : Q.map (fun ω (i : ℕ) ↦ X (π i) ω) =
          c • Q₀.map (fun ω (i : ℕ) ↦ X (π i) ω) := by
        dsimp [Q]
        exact Measure.map_smul c hXπseq.aemeasurable
      have hmapX : Q.map (fun ω (i : ℕ) ↦ X i ω) = c • Q₀.map (fun ω (i : ℕ) ↦ X i ω) := by
        dsimp [Q]
        exact Measure.map_smul c hXseq.aemeasurable
      rw [hmapπ, hmapX, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul] at hval
      have hcancel : (Measure.map (fun ω (i : ℕ) ↦ X (π i) ω) Q₀) B =
          (Measure.map (fun ω (i : ℕ) ↦ X i ω) Q₀) B :=
        (ENNReal.mul_right_inj hc0 hctop).mp hval
      simpa [Q₀] using hcancel

/-- For an adapted sequence with a prediction sequence, strong stationarity is equivalent to each
real-valued one-point prediction mass being a martingale. -/
theorem isStronglyStationary_iff_forall_martingale_real [IsProbabilityMeasure P]
    [MeasurableSpace S] {ξ : ℕ → Ω → S} {π : ℕ → Ω → Measure (ℕ → S)}
    (hξ : ∀ k, Measurable[𝓕 (k + 1)] (ξ k))
    (hπ : IsPredictionSequence 𝓕 ξ π P) :
    IsStronglyStationary 𝓕 ξ P ↔
      ∀ B, MeasurableSet B → Martingale (fun n ω ↦ (π n ω).real B) 𝓕 P := by
  have hadamb : ∀ k, Measurable (ξ k) := fun k ↦ (hξ k).mono (𝓕.le (k + 1)) le_rfl
  rw [← isFiltrationOneStepShiftInvariant_iff_isStronglyStationary hξ]
  constructor
  · intro hH B hB
    let fB : ℕ → Ω → ℝ := fun n ω ↦ (π n ω).real B
    have hmeasB : ∀ n, Measurable[𝓕 n] (fB n) := fun n ↦
      ((Measure.measurable_coe hB).comp (hπ.measurable n)).ennreal_toReal
    have hint : ∀ n, Integrable (fB n) P := fun n ↦
      prediction_measureReal_integrable hπ n hB
    have hcond : ∀ n, fB n =ᵐ[P] P[fB (n + 1) | 𝓕 n] := by
      intro n
      let Y : Ω → (ℕ → S) := fun ω i ↦ ξ (i + (n + 1)) ω
      have hYm : Measurable Y := measurable_pi_iff.mpr fun i ↦ hadamb (i + (n + 1))
      have hI1 : Integrable ((Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))) P :=
        (integrable_const (1 : ℝ)).indicator (hYm hB)
      have hlamn := (hπ.hasConditionalLaw n).condExp_eq B hB
      have hlamn1 := (hπ.hasConditionalLaw (n + 1)).condExp_eq B hB
      have htower := condExp_condExp_of_le (μ := P)
        (f := (Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)))
        (𝓕.mono (Nat.le_succ n)) (𝓕.le (n + 1))
      have houter : P[fB (n + 1) | 𝓕 n] =ᵐ[P]
          P[P[(Y ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) | 𝓕 (n + 1)] | 𝓕 n] :=
        condExp_congr_ae hlamn1.symm
      have hshift := condExp_shift_eq_of_oneStep hξ hH n hB
      exact hlamn.symm.trans (hshift.trans (htower.symm.trans houter.symm))
    exact martingale_nat (fun n ↦ (hmeasB n).stronglyMeasurable) hint hcond
  · intro hM n A hA
    have hAamb : MeasurableSet A := (𝓕.le n) A hA
    have hA' : MeasurableSet[𝓕 (n + 1)] A := 𝓕.mono (Nat.le_succ n) A hA
    apply Measure.ext
    intro B hB
    let Y0 : Ω → (ℕ → S) := fun ω i ↦ ξ (i + n) ω
    let Y1 : Ω → (ℕ → S) := fun ω i ↦ ξ (i + (n + 1)) ω
    have hY0 : Measurable Y0 := measurable_pi_iff.mpr fun i ↦ hadamb (i + n)
    have hY1 : Measurable Y1 := measurable_pi_iff.mpr fun i ↦ hadamb (i + (n + 1))
    rw [Measure.map_apply hY0 hB, Measure.map_apply hY1 hB,
      Measure.restrict_apply (hY0 hB), Measure.restrict_apply (hY1 hB)]
    let fB : ℕ → Ω → ℝ := fun m ω ↦ (π m ω).real B
    let I0 : Ω → ℝ := (Y0 ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))
    let I1 : Ω → ℝ := (Y1 ⁻¹' B).indicator (fun _ ↦ (1 : ℝ))
    have hintI0 : Integrable I0 P := (integrable_const (1 : ℝ)).indicator (hY0 hB)
    have hintI1 : Integrable I1 P := (integrable_const (1 : ℝ)).indicator (hY1 hB)
    have hintf0 : Integrable (fB n) P := prediction_measureReal_integrable hπ n hB
    have hintf1 : Integrable (fB (n + 1)) P := prediction_measureReal_integrable hπ (n + 1) hB
    have hlamn := (hπ.hasConditionalLaw n).condExp_eq B hB
    have hlamn1 := (hπ.hasConditionalLaw (n + 1)).condExp_eq B hB
    have hm := hM B hB
    have hmart := hm.2 n (n + 1) (Nat.le_succ n)
    have hI0int := setIntegral_indicator_preimage (μ := P) (G := A) hY0.aemeasurable hB
    have hI1int := setIntegral_indicator_preimage (μ := P) (G := A) hY1.aemeasurable hB
    have hreal : P.real (Y0 ⁻¹' B ∩ A) = P.real (Y1 ⁻¹' B ∩ A) := by
      rw [← hI0int, ← hI1int]
      calc
        ∫ ω in A, I0 ω ∂P = ∫ ω in A, P[I0 | 𝓕 n] ω ∂P :=
          (setIntegral_condExp (𝓕.le n) hintI0 hA).symm
        _ = ∫ ω in A, fB n ω ∂P := setIntegral_congr_ae hAamb
          (hlamn.mono fun _ h _ ↦ h)
        _ = ∫ ω in A, P[fB (n + 1) | 𝓕 n] ω ∂P := setIntegral_congr_ae hAamb
          (hmart.symm.mono fun _ h _ ↦ h)
        _ = ∫ ω in A, fB (n + 1) ω ∂P := setIntegral_condExp (𝓕.le n) hintf1 hA
        _ = ∫ ω in A, P[I1 | 𝓕 (n + 1)] ω ∂P := setIntegral_congr_ae hAamb
          (hlamn1.symm.mono fun _ h _ ↦ h)
        _ = ∫ ω in A, I1 ω ∂P := setIntegral_condExp (𝓕.le (n + 1)) hintI1 hA'
    exact (measureReal_eq_measureReal_iff (measure_ne_top P _) (measure_ne_top P _)).mp hreal

end Kallenberg.Internal.Exchangeability
