/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.IdentDistribIndep
public import Kallenberg.Internal.Process.Independence
public import Kallenberg.Brownian.BridgeDefinitions
public import Kallenberg.RandomWalk.LadderDefinitions

/-! # Auxiliary results ([kallenberg2021], 12.10, 12.11 and formula (4))

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.WaldReflection`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.RandomWalk

/-! ### Checks of the definitions -/

section Checks

variable {Ω E : Type*}

/-- Check of `halfLastReturn`: for a sequence started at `0`, it is the maximum of the set in the
book. -/
theorem isGreatest_halfLastReturn [Zero E] {x : ℕ → E} (hx : x 0 = 0) (n : ℕ) :
    IsGreatest {k | k ≤ n ∧ x (2 * k) = 0} (halfLastReturn x n) := by
  have hb : BddAbove {k | k ≤ n ∧ x (2 * k) = 0} := ⟨n, fun k hk ↦ hk.1⟩
  exact ⟨Nat.sSup_mem ⟨0, Nat.zero_le n, hx⟩ hb, fun k hk ↦ le_csSup hb hk⟩

/-- Check of `reflectedAt`: it is `X n` for `n ≤ τ`, and `X_τ - (X n - X_τ)` from the time `τ` on.
-/
theorem reflectedAt_eq {ι : Type*} [LinearOrder ι] [Nonempty ι] [AddCommGroup E] (X : ι → Ω → E)
    (τ : Ω → WithTop ι) (n : ι) (ω : Ω) :
    ((n : WithTop ι) ≤ τ ω → reflectedAt X τ n ω = X n ω) ∧
      ∀ s : ι, τ ω = s → s ≤ n → reflectedAt X τ n ω = X s ω - (X n ω - X s ω) := by
  refine ⟨fun h ↦ ?_, fun s hs hsn ↦ ?_⟩
  · rw [reflectedAt, stoppedProcess_eq_of_le h, sub_self, sub_zero]
  · have h : τ ω ≤ n := by rw [hs]; exact WithTop.coe_le_coe.2 hsn
    rw [reflectedAt, stoppedProcess_eq_of_ge h, hs]
    rfl

/-- Check of `reflectedAt`: for real processes on `ℝ≥0`, it is the process of Lemma 14.14. -/
theorem reflectedAt_eq_reflectedProcess (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) :
    reflectedAt X τ = reflectedProcess X τ := rfl

end Checks

/-! ### The steps of a random walk -/

section Steps

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [AddCommGroup E] [MeasurableSpace E]
  {X : ℕ → Ω → E}

/-- Two families of distinct steps of a random walk, with the same countable index set, have the
same law. -/
theorem identDistrib_steps_of_injective (hX : IsRandomWalk X P) {ι : Type*} [Countable ι] {f g : ι → ℕ}
    (hf : f.Injective) (hg : g.Injective) :
    IdentDistrib (fun ω i ↦ X (f i + 1) ω - X (f i) ω) (fun ω i ↦ X (g i + 1) ω - X (g i) ω) P P :=
  IdentDistrib.pi (fun i ↦ (hX.identDistrib_step (f i)).trans (hX.identDistrib_step (g i)).symm)
    (hX.iIndepFun_step.precomp hf) (hX.iIndepFun_step.precomp hg)

/-- A random walk is almost surely the sequence of partial sums of its steps. -/
theorem ae_forall_eq_sum_steps (hX : IsRandomWalk X P) :
    ∀ᵐ ω ∂P, ∀ n, X n ω = ∑ k ∈ Finset.range n, (X (k + 1) ω - X k ω) := by
  filter_upwards [hX.zero_ae] with ω h n
  rw [Finset.sum_range_sub (fun k ↦ X k ω), h, sub_zero]

/-- Each step of a random walk has the law of the variable at time `1`. -/
theorem identDistrib_step_one (hX : IsRandomWalk X P) (n : ℕ) :
    IdentDistrib (fun ω ↦ X (n + 1) ω - X n ω) (X 1) P P := by
  refine (hX.identDistrib_step n).trans (.of_ae_eq (hX.identDistrib_step n).aemeasurable_snd ?_)
  filter_upwards [hX.zero_ae] with ω h
  rw [h, sub_zero]

variable [MeasurableAdd₂ E]

/-- The variables of a random walk are measurable up to null sets. -/
theorem aemeasurable_of_isRandomWalk (hX : IsRandomWalk X P) (n : ℕ) : AEMeasurable (X n) P := by
  have h : AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range n, (X (k + 1) ω - X k ω)) P :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦ (hX.identDistrib_step k).aemeasurable_fst
  refine h.congr ?_
  filter_upwards [ae_forall_eq_sum_steps hX] with ω hω
  exact (hω n).symm

/-- The map from a sequence to its partial sums is measurable. -/
private theorem measurable_partialSums :
    Measurable fun (x : ℕ → E) (n : ℕ) ↦ ∑ k ∈ Finset.range n, x k :=
  Measurable.of_eval fun _ ↦ Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply k

/-- For a random walk `X`, the walk `X (m + j) - X m` after the time `m` has the law of `X`. -/
theorem identDistrib_shift (hX : IsRandomWalk X P) (m : ℕ) :
    IdentDistrib (fun ω (j : ℕ) ↦ X (m + j) ω - X m ω) (fun ω j ↦ X j ω) P P := by
  have h := (identDistrib_steps_of_injective hX (add_right_injective m)
    Function.injective_id).comp measurable_partialSums
  have e : (fun ω (j : ℕ) ↦ X (m + j) ω - X m ω) = (fun x n ↦ ∑ k ∈ Finset.range n, x k) ∘
      fun ω (i : ℕ) ↦ X (m + i + 1) ω - X (m + i) ω := by
    funext ω j
    exact (Finset.sum_range_sub (fun k ↦ X (m + k) ω) j).symm
  rw [e]
  refine h.trans (.of_ae_eq h.aemeasurable_snd ?_)
  filter_upwards [ae_forall_eq_sum_steps hX] with ω hω
  funext j
  exact (hω j).symm

/-- For a random walk `X`, the variables `X 0, …, X m` are independent of the `X (m + j) - X m`,
`j ≤ n`. -/
theorem indepFun_past_future (hX : IsRandomWalk X P) (m n : ℕ) :
    IndepFun (fun ω (i : Fin (m + 1)) ↦ X i ω) (fun ω (j : Fin (n + 1)) ↦ X (m + j) ω - X m ω) P := by
  have hd : Disjoint (Finset.range m) (Finset.Ico m (m + n)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_range, Finset.mem_Ico] at ha hb
    omega
  have h := hX.iIndepFun_step.indepFun_finset₀ _ _ hd
    fun k ↦ (hX.identDistrib_step k).aemeasurable_fst
  have hφ : Measurable fun (x : Finset.range m → E) (i : Fin (m + 1)) ↦
      ∑ k : Fin i, x ⟨k, Finset.mem_range.2 (by omega)⟩ :=
    Measurable.of_eval fun i ↦ Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply _
  have hψ : Measurable fun (x : Finset.Ico m (m + n) → E) (j : Fin (n + 1)) ↦
      ∑ k : Fin j, x ⟨m + k, Finset.mem_Ico.2 (by omega)⟩ :=
    Measurable.of_eval fun i ↦ Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply _
  refine (h.comp hφ hψ).congr ?_ ?_
  · filter_upwards [ae_forall_eq_sum_steps hX] with ω hω
    funext i
    rw [hω i, Finset.sum_range]
    rfl
  · refine .of_forall fun ω ↦ funext fun j ↦ ?_
    have e := Finset.sum_range_sub (fun k ↦ X (m + k) ω) j
    rw [Finset.sum_range] at e
    exact e

end Steps

/-! ### Formula (4): reversal of the steps, and 12.11: the reflection principle -/

section Reflection

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [AddCommGroup E]
  [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]

set_option linter.unusedSectionVars false in
/-- [kallenberg2021], after formula (4): for any random walk, `(ξ₁, …, ξ_n)` and `(ξ_n, …, ξ₁)` have
the same law. The book's `ξ_j` is `X j - X (j - 1)`. -/
theorem identDistrib_steps_rev {X : ℕ → Ω → E} (hX : IsRandomWalk X P) (n : ℕ) :
    IdentDistrib (fun ω (i : Fin n) ↦ X ((i : ℕ) + 1) ω - X (i : ℕ) ω)
      (fun ω (i : Fin n) ↦ X (n - (i : ℕ)) ω - X (n - 1 - (i : ℕ)) ω) P P := by
  have h := identDistrib_steps_of_injective hX (f := fun i : Fin n ↦ (i : ℕ))
    (g := fun i : Fin n ↦ n - 1 - (i : ℕ)) Fin.val_injective (fun i j hij ↦ by
      have : n - 1 - (i : ℕ) = n - 1 - (j : ℕ) := hij
      omega)
  have e (i : Fin n) : n - 1 - (i : ℕ) + 1 = n - i := by omega
  simpa only [e] using h

/-- [kallenberg2021], formula (4): for any random walk, `(X_1, …, X_n)` has the law of
`(X_n - X_{n-1}, …, X_n - X_0)`. The coordinate `i = 0, …, n - 1` is `X (i + 1)` on the left and
`X n - X (n - 1 - i)` on the right. -/
theorem identDistrib_reversed {X : ℕ → Ω → E} (hX : IsRandomWalk X P) (n : ℕ) :
    IdentDistrib (fun ω (i : Fin n) ↦ X ((i : ℕ) + 1) ω)
      (fun ω (i : Fin n) ↦ X n ω - X (n - 1 - (i : ℕ)) ω) P P := by
  have hu : Measurable fun (x : Fin n → E) (i : Fin n) ↦ ∑ j : Fin ((i : ℕ) + 1), x ⟨j, by omega⟩ :=
    Measurable.of_eval fun i ↦ Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply _
  have h := (identDistrib_steps_rev hX n).comp hu
  have e : (fun ω (i : Fin n) ↦ X n ω - X (n - 1 - (i : ℕ)) ω) =
      (fun (x : Fin n → E) (i : Fin n) ↦ ∑ j : Fin ((i : ℕ) + 1), x ⟨j, by omega⟩) ∘
        fun ω (i : Fin n) ↦ X (n - (i : ℕ)) ω - X (n - 1 - (i : ℕ)) ω := by
    funext ω i
    have e := Finset.sum_range_sub' (fun k ↦ X (n - k) ω) ((i : ℕ) + 1)
    rw [Finset.sum_range] at e
    have e' (k : ℕ) : n - 1 - k = n - (k + 1) := by omega
    simp only [Function.comp_apply, e']
    exact e.symm
  rw [e]
  refine IdentDistrib.trans (.symm (.of_ae_eq h.aemeasurable_fst ?_)) h
  filter_upwards [ae_forall_eq_sum_steps hX] with ω hω
  funext i
  rw [hω, Finset.sum_range]
  rfl

omit [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E] in
/-- The steps of the reflected process: the sign changes after the time `τ`. -/
private theorem reflectedAt_succ_sub (X : ℕ → Ω → E) (τ : Ω → WithTop ℕ) (n : ℕ) (ω : Ω) :
    reflectedAt X τ (n + 1) ω - reflectedAt X τ n ω =
      if (n : WithTop ℕ) < τ ω then X (n + 1) ω - X n ω else -(X (n + 1) ω - X n ω) := by
  split_ifs with h
  · have h1 : ((n + 1 : ℕ) : WithTop ℕ) ≤ τ ω := by
      obtain h' | ⟨s, hs⟩ := (eq_or_ne (τ ω) ⊤).imp_right WithTop.ne_top_iff_exists.1
      · rw [h']
        exact le_top
      · rw [← hs] at h ⊢
        exact WithTop.coe_le_coe.2 (WithTop.coe_lt_coe.1 h)
    rw [(reflectedAt_eq X τ n ω).1 h.le, (reflectedAt_eq X τ (n + 1) ω).1 h1]
  · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (WithTop.coe_ne_top) (not_lt.1 h))
    have hsn : s ≤ n := by
      have h' := not_lt.1 h
      rw [← hs] at h'
      exact WithTop.coe_le_coe.1 h'
    rw [(reflectedAt_eq X τ n ω).2 s hs.symm hsn,
      (reflectedAt_eq X τ (n + 1) ω).2 s hs.symm (hsn.trans n.le_succ)]
    abel

omit [MeasurableAdd₂ E] [IsProbabilityMeasure P] in
/-- The step `n` of the reflected walk is independent of `𝓕 n`, with the law of the step of the
walk. -/
private theorem measure_inter_reflected_step {X : ℕ → Ω → E} {𝓕 : Filtration ℕ m}
    (hX : IsRandomWalkFor X 𝓕 P) (hsymm : IdentDistrib (X 1) (fun ω ↦ -X 1 ω) P P) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝓕 τ) (n : ℕ) {F : Set Ω} (hF : MeasurableSet[𝓕 n] F) {A : Set E}
    (hA : MeasurableSet A) :
    P (F ∩ (fun ω ↦ reflectedAt X τ (n + 1) ω - reflectedAt X τ n ω) ⁻¹' A) =
      P F * P ((fun ω ↦ X (n + 1) ω - X n ω) ⁻¹' A) := by
  have hG : MeasurableSet[𝓕 n] {ω | (n : WithTop ℕ) < τ ω} := hτ.measurableSet_gt n
  have key {H : Set Ω} {B : Set E} (hH : MeasurableSet[𝓕 n] H) (hB : MeasurableSet B) :
      P (H ∩ (fun ω ↦ X (n + 1) ω - X n ω) ⁻¹' B) = P H * P ((fun ω ↦ X (n + 1) ω - X n ω) ⁻¹' B) :=
    (Indep_iff _ _ _).1 (hX.indep_step n) _ _ hH ⟨B, hB, rfl⟩
  have hs : P ((fun ω ↦ X (n + 1) ω - X n ω) ⁻¹' (Neg.neg ⁻¹' A)) =
      P ((fun ω ↦ X (n + 1) ω - X n ω) ⁻¹' A) := by
    have h1 := identDistrib_step_one hX.isRandomWalk n
    rw [h1.measure_mem_eq hA, h1.measure_mem_eq (measurable_neg hA), hsymm.measure_mem_eq hA]
    rfl
  have e1 : F ∩ (fun ω ↦ reflectedAt X τ (n + 1) ω - reflectedAt X τ n ω) ⁻¹' A ∩
      {ω | (n : WithTop ℕ) < τ ω} =
        F ∩ {ω | (n : WithTop ℕ) < τ ω} ∩ (fun ω ↦ X (n + 1) ω - X n ω) ⁻¹' A := by
    ext ω
    by_cases h : (n : WithTop ℕ) < τ ω <;> simp [reflectedAt_succ_sub, h]
  have e2 : (F ∩ (fun ω ↦ reflectedAt X τ (n + 1) ω - reflectedAt X τ n ω) ⁻¹' A) \
      {ω | (n : WithTop ℕ) < τ ω} =
        (F \ {ω | (n : WithTop ℕ) < τ ω}) ∩ (fun ω ↦ X (n + 1) ω - X n ω) ⁻¹' (Neg.neg ⁻¹' A) := by
    ext ω
    by_cases h : (n : WithTop ℕ) < τ ω <;> simp [reflectedAt_succ_sub, h]
  rw [← measure_inter_add_sdiff (F ∩ _) (𝓕.le n _ hG), e1, e2, key (hF.inter hG) hA,
    key (hF.diff hG) (measurable_neg hA), hs, ← add_mul, measure_inter_add_sdiff _ (𝓕.le n _ hG)]

/-- The reflection principle, for a time with values in `WithTop ℕ`. -/
private theorem identDistrib_reflectedAt_aux {X : ℕ → Ω → E} {𝓕 : Filtration ℕ m}
    (hX : IsRandomWalkFor X 𝓕 P) (hsymm : IdentDistrib (X 1) (fun ω ↦ -X 1 ω) P P) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝓕 τ) :
    IdentDistrib (fun ω n ↦ reflectedAt X τ n ω) (fun ω n ↦ X n ω) P P := by
  have hW := hX.isRandomWalk
  have hstep (n : ℕ) : Measurable[𝓕 (n + 1)] fun ω ↦ X (n + 1) ω - X n ω := by
    simp_rw [sub_eq_add_neg]
    exact (hX.adapted (n + 1)).add ((hX.adapted n).mono (𝓕.mono n.le_succ) le_rfl).neg
  have hηm (n : ℕ) : Measurable[𝓕 (n + 1)] fun ω ↦ reflectedAt X τ (n + 1) ω - reflectedAt X τ n ω := by
    simp_rw [reflectedAt_succ_sub]
    exact Measurable.ite (𝓕.mono n.le_succ _ (hτ.measurableSet_gt n)) (hstep n) (hstep n).neg
  have hηl (n : ℕ) : IdentDistrib (fun ω ↦ reflectedAt X τ (n + 1) ω - reflectedAt X τ n ω)
      (fun ω ↦ X (n + 1) ω - X n ω) P P := by
    have h1 := (hηm n).mono (𝓕.le _) le_rfl
    have h2 := (hstep n).mono (𝓕.le _) le_rfl
    refine ⟨h1.aemeasurable, h2.aemeasurable, Measure.ext fun A hA ↦ ?_⟩
    have h := measure_inter_reflected_step hX hsymm hτ n (F := Set.univ) MeasurableSet.univ hA
    rwa [Set.univ_inter, measure_univ, one_mul, ← Measure.map_apply h1 hA, ← Measure.map_apply h2 hA] at h
  have hηi : iIndepFun (fun n ω ↦ reflectedAt X τ (n + 1) ω - reflectedAt X τ n ω) P := by
    refine iIndep_of_indep_initialSegments fun n ↦ ?_
    refine indep_of_indep_of_le_left (m₁ := 𝓕 (n + 1)) ?_ (iSup₂_le fun k hk ↦ Measurable.comap_le ?_)
    · refine (Indep_iff _ _ _).2 ?_
      rintro F _ hF ⟨A, hA, rfl⟩
      have h := (hηl (n + 1)).measure_mem_eq hA
      rw [measure_inter_reflected_step hX hsymm hτ (n + 1) hF hA, ← h]
    · exact (hηm k).mono (𝓕.mono (Nat.succ_le_succ hk)) le_rfl
  have h := (IdentDistrib.pi hηl hηi hW.iIndepFun_step).comp measurable_partialSums
  refine (IdentDistrib.symm (.of_ae_eq h.aemeasurable_fst ?_)).trans
    (h.trans (.of_ae_eq h.aemeasurable_snd ?_))
  · filter_upwards [hW.zero_ae] with ω h0
    funext n
    have e : reflectedAt X τ 0 ω = 0 := by
      rw [(reflectedAt_eq X τ 0 ω).1 bot_le, h0]
    exact (Finset.sum_range_sub (fun k ↦ reflectedAt X τ k ω) n).trans (by rw [e, sub_zero])
  · filter_upwards [ae_forall_eq_sum_steps hW] with ω hω
    funext n
    exact (hω n).symm

/-- [kallenberg2021], Lemma 12.11 (reflection principle, André): let `X` be an `𝓕`-random walk whose
steps have a symmetric law, and `τ` an `𝓕`-optional time, possibly infinite. Then the process
reflected at `τ`, `X_{n ∧ τ} - (X n - X_{n ∧ τ})`, has the law of `X` on the space of sequences. The
values are in any measurable abelian group, for example `ℝᵈ`, `ℝ` or `ℤ`. The optional times of the
filtration induced by `X` are covered, by `isRandomWalkFor_induced`. -/
theorem identDistrib_reflectedAt {X : ℕ → Ω → E} {𝓕 : Filtration ℕ m} (hX : IsRandomWalkFor X 𝓕 P)
    (hsymm : IdentDistrib (X 1) (fun ω ↦ -X 1 ω) P P) {τ : Ω → ℕ∞} (hτ : IsStoppingTime 𝓕 τ) :
    IdentDistrib (fun ω n ↦ reflectedAt X τ n ω) (fun ω n ↦ X n ω) P P :=
  identDistrib_reflectedAt_aux hX hsymm hτ

end Reflection

/-! ### Formula (3): the law of the simple, symmetric random walk -/

section SimpleWalk

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Two sets with almost surely the same points have the same measure. -/
private theorem measure_eq_of_ae_iff {s t : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s ↔ ω ∈ t) : P s = P t :=
  measure_congr (eventuallyEqSet_iff.2 h)

/-- Two sets with almost surely the same points have the same real measure. -/
private theorem measureReal_eq_of_ae_iff {s t : Set Ω} (h : ∀ᵐ ω ∂P, ω ∈ s ↔ ω ∈ t) :
    P.real s = P.real t :=
  congrArg ENNReal.toReal (measure_eq_of_ae_iff h)

variable [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- The first step of a simple, symmetric random walk is `1` or `-1`, each with probability `1/2`.
-/
theorem measure_eq_one_and_neg_one_of_isSimpleSymmetricWalk (hX : IsSimpleSymmetricWalk X P) :
    P {ω | X 1 ω = 1} = 1 / 2 ∧ P {ω | X 1 ω = -1} = 1 / 2 := by
  have hm := aemeasurable_of_isRandomWalk hX.isRandomWalk 1
  have h1 : P {ω | X 1 ω = 1} = P {ω | X 1 ω = -1} := by
    refine (hX.symmetric.measure_mem_eq (measurableSet_singleton 1)).trans (congrArg P ?_)
    ext ω
    exact neg_eq_iff_eq_neg
  have h2 : P ({ω | X 1 ω = 1} ∪ {ω | X 1 ω = -1}) = 1 := by
    rw [← measure_univ (μ := P)]
    refine measure_eq_of_ae_iff ?_
    filter_upwards [hX.abs_eq_one] with ω h
    exact ⟨fun _ ↦ trivial, fun _ ↦ eq_or_eq_neg_of_abs_eq h⟩
  have hd : Disjoint {ω | X 1 ω = 1} {ω | X 1 ω = -1} := by
    refine Set.disjoint_left.2 fun ω (h : X 1 ω = 1) (h' : X 1 ω = -1) ↦ ?_
    linarith
  have hn : NullMeasurableSet {ω | X 1 ω = -1} P :=
    hm.nullMeasurableSet_preimage (measurableSet_singleton (-1))
  rw [measure_union₀ hn hd.aedisjoint, ← h1, ← mul_two] at h2
  have h3 : P {ω | X 1 ω = 1} = 1 / 2 := by
    rw [one_div]
    exact ENNReal.eq_inv_of_mul_eq_one_left h2
  exact ⟨h3, h1 ▸ h3⟩

/-- The law of a simple, symmetric random walk at time `n + 1`, from its law at time `n`. -/
private theorem measureReal_succ_eq (hX : IsSimpleSymmetricWalk X P) (n : ℕ) (x : ℝ) :
    P.real {ω | X (n + 1) ω = x} =
      1 / 2 * P.real {ω | X n ω = x - 1} + 1 / 2 * P.real {ω | X n ω = x + 1} := by
  have hW := hX.isRandomWalk
  obtain ⟨hp, hq⟩ := measure_eq_one_and_neg_one_of_isSimpleSymmetricWalk hX
  have hind : IndepFun (X n) (fun ω ↦ X (n + 1) ω - X n ω) P :=
    (indepFun_past_future hW n 1).comp (φ := fun x : Fin (n + 1) → ℝ ↦ x (Fin.last n))
      (ψ := fun y : Fin (1 + 1) → ℝ ↦ y (Fin.last 1)) (measurable_pi_apply _) (measurable_pi_apply _)
  have hl (s : ℝ) : P {ω | X (n + 1) ω - X n ω = s} = P {ω | X 1 ω = s} :=
    (identDistrib_step_one hW n).measure_mem_eq (measurableSet_singleton s)
  have key (a s : ℝ) (hs : P {ω | X 1 ω = s} = 1 / 2) :
      P.real ({ω | X n ω = a} ∩ {ω | X (n + 1) ω - X n ω = s}) = 1 / 2 * P.real {ω | X n ω = a} := by
    have h : P ({ω | X n ω = a} ∩ {ω | X (n + 1) ω - X n ω = s}) =
        P {ω | X n ω = a} * P {ω | X (n + 1) ω - X n ω = s} :=
      hind.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton a) (measurableSet_singleton s)
    rw [measureReal_def, h, hl, hs, ENNReal.toReal_mul, mul_comm, measureReal_def]
    simp
  have hstep : ∀ᵐ ω ∂P, X (n + 1) ω - X n ω = 1 ∨ X (n + 1) ω - X n ω = -1 := by
    refine (identDistrib_step_one hW n).symm.ae_snd (p := fun y ↦ y = 1 ∨ y = -1)
      ((measurableSet_singleton 1).union (measurableSet_singleton (-1))) ?_
    filter_upwards [hX.abs_eq_one] with ω h using eq_or_eq_neg_of_abs_eq h
  have hn : NullMeasurableSet {ω | X (n + 1) ω - X n ω = 1} P :=
    (hW.identDistrib_step n).aemeasurable_fst.nullMeasurableSet_preimage (measurableSet_singleton 1)
  rw [← measureReal_inter_add_sdiff₀ hn, ← key _ 1 hp, ← key _ (-1) hq]
  congr 1
  · refine measureReal_eq_of_ae_iff (.of_forall fun ω ↦ ?_)
    constructor
    · rintro ⟨h1 : X (n + 1) ω = x, h2 : X (n + 1) ω - X n ω = 1⟩
      exact ⟨show X n ω = x - 1 by linarith, h2⟩
    · rintro ⟨h1 : X n ω = x - 1, h2 : X (n + 1) ω - X n ω = 1⟩
      exact ⟨show X (n + 1) ω = x by linarith, h2⟩
  · refine measureReal_eq_of_ae_iff ?_
    filter_upwards [hstep] with ω hω
    constructor
    · rintro ⟨h1 : X (n + 1) ω = x, h2 : ¬ X (n + 1) ω - X n ω = 1⟩
      have h3 := hω.resolve_left h2
      exact ⟨show X n ω = x + 1 by linarith, h3⟩
    · rintro ⟨h1 : X n ω = x + 1, h2 : X (n + 1) ω - X n ω = -1⟩
      exact ⟨show X (n + 1) ω = x by linarith, show ¬ X (n + 1) ω - X n ω = 1 by rw [h2]; norm_num⟩

/-- The binomial law of a simple, symmetric random walk at time `n`. -/
private theorem measureReal_eq_choose (hX : IsSimpleSymmetricWalk X P) (n : ℕ) :
    (∀ j : ℕ, P.real {ω | X n ω = 2 * j - n} = (2⁻¹ : ℝ) ^ n * (n.choose j : ℝ)) ∧
      ∀ x < -(n : ℝ), P.real {ω | X n ω = x} = 0 := by
  induction n with
  | zero =>
    have h0 (x : ℝ) (hx : x ≠ 0) : P.real {ω | X 0 ω = x} = 0 := by
      rw [← measureReal_empty (μ := P)]
      refine measureReal_eq_of_ae_iff ?_
      filter_upwards [hX.isRandomWalk.zero_ae] with ω h
      exact ⟨fun h' : X 0 ω = x ↦ hx (h'.symm.trans h), fun h' ↦ h'.elim⟩
    refine ⟨fun j ↦ ?_, fun x hx ↦ h0 x (by simpa using hx.ne)⟩
    cases j with
    | zero =>
      have h1 : P.real {ω | X 0 ω = 2 * (0 : ℕ) - (0 : ℕ)} = P.real Set.univ := by
        refine measureReal_eq_of_ae_iff ?_
        filter_upwards [hX.isRandomWalk.zero_ae] with ω h
        exact ⟨fun _ ↦ trivial, fun _ ↦ show X 0 ω = _ by rw [h]; simp⟩
      rw [h1]
      simp
    | succ j =>
      have hj : (0 : ℝ) < 2 * ((j + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) := by
        push_cast
        have : (0 : ℝ) ≤ j := j.cast_nonneg
        linarith
      rw [h0 _ hj.ne']
      simp
  | succ n ih =>
    refine ⟨fun j ↦ ?_, fun x hx ↦ ?_⟩
    · rw [measureReal_succ_eq hX]
      cases j with
      | zero =>
        have e : 2 * ((0 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) + 1 = 2 * ((0 : ℕ) : ℝ) - n := by push_cast; ring
        rw [e, ih.1 0, ih.2 _ (by push_cast; linarith)]
        simp only [Nat.choose_zero_right]
        ring
      | succ j =>
        have e1 : 2 * ((j + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) - 1 = 2 * (j : ℝ) - n := by push_cast; ring
        have e2 : 2 * ((j + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) + 1 = 2 * ((j + 1 : ℕ) : ℝ) - n := by
          push_cast; ring
        rw [e1, e2, ih.1 j, ih.1 (j + 1), Nat.choose_succ_succ]
        push_cast
        ring
    · push_cast at hx
      rw [measureReal_succ_eq hX, ih.2 _ (by linarith), ih.2 _ (by linarith)]
      ring

/-- [kallenberg2021], formula (3): for a simple, symmetric random walk,
`P(X_{2n} = 0) = u_n = 2^{-2n} (2n choose n)` for every `n ≥ 0`. -/
theorem measureReal_eq_zero_eq_returnProb (hX : IsSimpleSymmetricWalk X P) (n : ℕ) :
    P.real {ω | X (2 * n) ω = 0} = returnProb n := by
  have h := (measureReal_eq_choose hX (2 * n)).1 n
  have e : 2 * (n : ℝ) - ((2 * n : ℕ) : ℝ) = 0 := by push_cast; ring
  rwa [e] at h

end SimpleWalk

/-! ### The convolution of the numbers `u_n` -/

/-- The convolution of the central binomial coefficients with themselves is `4 ^ n`. -/
theorem sum_antidiagonal_centralBinom_mul (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, p.1.centralBinom * p.2.centralBinom = 4 ^ n := by
  have hT (n : ℕ) : 2 * ∑ p ∈ Finset.antidiagonal n, p.1 * (p.1.centralBinom * p.2.centralBinom) =
      n * ∑ p ∈ Finset.antidiagonal n, p.1.centralBinom * p.2.centralBinom := by
    have h := Finset.Nat.sum_antidiagonal_swap (n := n)
      (f := fun p : ℕ × ℕ ↦ p.1 * (p.1.centralBinom * p.2.centralBinom))
    rw [two_mul]
    nth_rw 1 [← h]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.1 hp]
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hT (n + 1)
    rw [Finset.Nat.sum_antidiagonal_succ] at h1
    have h2 : ∑ p ∈ Finset.antidiagonal n,
        (p.1 + 1) * ((p.1 + 1).centralBinom * p.2.centralBinom) =
          4 * ∑ p ∈ Finset.antidiagonal n, p.1 * (p.1.centralBinom * p.2.centralBinom) +
            2 * ∑ p ∈ Finset.antidiagonal n, p.1.centralBinom * p.2.centralBinom := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← mul_assoc, Nat.succ_mul_centralBinom_succ]
      ring
    have h3 := hT n
    refine Nat.eq_of_mul_eq_mul_left n.succ_pos ?_
    rw [Nat.succ_eq_add_one, ← h1]
    simp only [zero_mul, zero_add]
    rw [h2]
    rw [ih] at h3 ⊢
    rw [pow_succ]
    linarith

/-- [kallenberg2021], formula (3): the numbers `u_n` have `∑ u_k u_{n-k} = 1`, a sum over
`0 ≤ k ≤ n`. -/
theorem sum_returnProb_mul (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), returnProb k * returnProb (n - k) = 1 := by
  have h := sum_antidiagonal_centralBinom_mul n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  have h' : ∑ k ∈ Finset.range (n + 1), ((k.centralBinom : ℝ) * ((n - k).centralBinom : ℝ)) = 4 ^ n := by
    exact_mod_cast h
  have hu (k : ℕ) : returnProb k = (4⁻¹ : ℝ) ^ k * (k.centralBinom : ℝ) := by
    rw [returnProb, pow_mul, Nat.centralBinom_eq_two_mul_choose]
    norm_num
  have e : ∑ k ∈ Finset.range (n + 1), returnProb k * returnProb (n - k) =
      ∑ k ∈ Finset.range (n + 1), (4⁻¹ : ℝ) ^ n * ((k.centralBinom : ℝ) * ((n - k).centralBinom : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hp : (4⁻¹ : ℝ) ^ n = 4⁻¹ ^ k * 4⁻¹ ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
    rw [hu, hu, hp]
    ring
  rw [e, ← Finset.mul_sum, h', ← mul_pow]
  norm_num

/-! ### 12.10: the last return -/

section LastReturn

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- For a sequence started at `0`, the last return is `k` iff the sequence is `0` at `2k` and not at
the later even times up to `2n`. -/
private theorem halfLastReturn_eq_iff {x : ℕ → ℝ} (hx : x 0 = 0) {k n : ℕ} (hk : k ≤ n) :
    halfLastReturn x n = k ↔ x (2 * k) = 0 ∧ ∀ i, 1 ≤ i → i ≤ n - k → x (2 * k + 2 * i) - x (2 * k) ≠ 0 := by
  have hG := isGreatest_halfLastReturn hx n
  constructor
  · rintro rfl
    refine ⟨hG.1.2, fun i hi hin h ↦ ?_⟩
    rw [hG.1.2, sub_zero, ← mul_add] at h
    have h' := hG.2 (show halfLastReturn x n + i ∈ {k | k ≤ n ∧ x (2 * k) = 0} from ⟨by omega, h⟩)
    omega
  · rintro ⟨h0, h⟩
    refine hG.unique ⟨⟨hk, h0⟩, fun j hj ↦ ?_⟩
    by_contra hkj
    refine h (j - k) (by omega) (Nat.sub_le_sub_right hj.1 k) ?_
    rw [← mul_add, Nat.add_sub_cancel' (not_le.1 hkj).le, hj.2, h0, sub_zero]

variable [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- The Markov property at the time `2k`: a return at `2k`, and then no return for `r` even times.
-/
private theorem measureReal_return_inter (hX : IsRandomWalk X P) (k r : ℕ) :
    P.real {ω | X (2 * k) ω = 0 ∧ ∀ i, 1 ≤ i → i ≤ r → X (2 * k + 2 * i) ω - X (2 * k) ω ≠ 0} =
      P.real {ω | X (2 * k) ω = 0} * P.real {ω | ∀ i, 1 ≤ i → i ≤ r → X (2 * i) ω ≠ 0} := by
  have hB : MeasurableSet (⋂ (i : ℕ) (_ : 1 ≤ i) (h : i ≤ r),
      (fun y : Fin (2 * r + 1) → ℝ ↦ y ⟨2 * i, by omega⟩) ⁻¹' {0}ᶜ) :=
    .iInter fun i ↦ .iInter fun _ ↦ .iInter fun _ ↦
      measurable_pi_apply _ (measurableSet_singleton 0).compl
  have hB' : MeasurableSet (⋂ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ r),
      (fun y : ℕ → ℝ ↦ y (2 * i)) ⁻¹' {0}ᶜ) :=
    .iInter fun i ↦ .iInter fun _ ↦ .iInter fun _ ↦
      measurable_pi_apply _ (measurableSet_singleton 0).compl
  have h1 := (indepFun_past_future hX (2 * k) (2 * r)).measure_inter_preimage_eq_mul _ _
    (measurable_pi_apply (Fin.last (2 * k)) (measurableSet_singleton 0)) hB
  have h2 := (identDistrib_shift hX (2 * k)).measure_mem_eq hB'
  have e2 : {ω | ∀ i, 1 ≤ i → i ≤ r → X (2 * k + 2 * i) ω - X (2 * k) ω ≠ 0} =
      (fun ω (j : Fin (2 * r + 1)) ↦ X (2 * k + j) ω - X (2 * k) ω) ⁻¹'
        ⋂ (i : ℕ) (_ : 1 ≤ i) (h : i ≤ r),
          (fun y : Fin (2 * r + 1) → ℝ ↦ y ⟨2 * i, by omega⟩) ⁻¹' {0}ᶜ := by
    ext ω
    simp
  have e3 : {ω | ∀ i, 1 ≤ i → i ≤ r → X (2 * k + 2 * i) ω - X (2 * k) ω ≠ 0} =
      (fun ω (j : ℕ) ↦ X (2 * k + j) ω - X (2 * k) ω) ⁻¹'
        ⋂ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ r), (fun y : ℕ → ℝ ↦ y (2 * i)) ⁻¹' {0}ᶜ := by
    ext ω
    simp
  have e4 : {ω | ∀ i, 1 ≤ i → i ≤ r → X (2 * i) ω ≠ 0} =
      (fun ω (j : ℕ) ↦ X j ω) ⁻¹'
        ⋂ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ r), (fun y : ℕ → ℝ ↦ y (2 * i)) ⁻¹' {0}ᶜ := by
    ext ω
    simp
  rw [← e3, ← e4] at h2
  rw [← e2, h2] at h1
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal h1

/-- The probability that the last return is `k`, from the probability of no return in the remaining
time. -/
private theorem measureReal_halfLastReturn_eq_mul (hX : IsSimpleSymmetricWalk X P) {k n : ℕ} (hk : k ≤ n) :
    P.real {ω | halfLastReturn (fun j ↦ X j ω) n = k} =
      returnProb k * P.real {ω | ∀ i, 1 ≤ i → i ≤ n - k → X (2 * i) ω ≠ 0} := by
  rw [← measureReal_eq_zero_eq_returnProb hX, ← measureReal_return_inter hX.isRandomWalk]
  refine measureReal_eq_of_ae_iff ?_
  filter_upwards [hX.isRandomWalk.zero_ae] with ω h
  exact halfLastReturn_eq_iff h hk

/-- The last return takes one of the values `0, …, n`. -/
private theorem sum_measureReal_halfLastReturn (hX : IsRandomWalk X P) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), P.real {ω | halfLastReturn (fun j ↦ X j ω) n = k} = 1 := by
  have hm (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      NullMeasurableSet {ω | halfLastReturn (fun j ↦ X j ω) n = k} P := by
    have h1 : NullMeasurableSet ({ω | X (2 * k) ω = 0} ∩ ⋂ (i : ℕ) (_ : 1 ≤ i) (_ : i ≤ n - k),
        (fun ω ↦ X (2 * k + 2 * i) ω - X (2 * k) ω) ⁻¹' {0}ᶜ) P := by
      refine ((aemeasurable_of_isRandomWalk hX _).nullMeasurableSet_preimage
        (measurableSet_singleton 0)).inter (.iInter fun i ↦ .iInter fun _ ↦ .iInter fun _ ↦ ?_)
      exact ((aemeasurable_of_isRandomWalk hX _).sub
        (aemeasurable_of_isRandomWalk hX _)).nullMeasurableSet_preimage (measurableSet_singleton 0).compl
    refine h1.congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hX.zero_ae] with ω h
    refine Iff.trans ?_ (halfLastReturn_eq_iff h (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).symm
    simp
  have hd : Set.Pairwise (Finset.range (n + 1) : Set ℕ)
      (Function.onFun (AEDisjoint P) fun k ↦ {ω | halfLastReturn (fun j ↦ X j ω) n = k}) := by
    refine fun k _ l _ hkl ↦ Disjoint.aedisjoint (Set.disjoint_left.2 ?_)
    intro ω (h : halfLastReturn (fun j ↦ X j ω) n = k) (h' : halfLastReturn (fun j ↦ X j ω) n = l)
    exact hkl (h.symm.trans h')
  have h := measure_biUnion_finset₀ hd hm
  have hu : P (⋃ k ∈ Finset.range (n + 1), {ω | halfLastReturn (fun j ↦ X j ω) n = k}) = 1 := by
    rw [← measure_univ (μ := P)]
    refine measure_eq_of_ae_iff ?_
    filter_upwards [hX.zero_ae] with ω h0
    refine ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion₂.2 ⟨halfLastReturn (fun j ↦ X j ω) n, ?_, rfl⟩⟩
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (isGreatest_halfLastReturn (x := fun j ↦ X j ω) h0 n).1.1)
  have h' := congrArg ENNReal.toReal (hu.symm.trans h)
  rw [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, ENNReal.toReal_one] at h'
  exact h'.symm

/-- [kallenberg2021], in the proof of Theorem 12.10: a simple, symmetric random walk has no return
to `0` up to time `2n` with probability `u_n`. -/
theorem measureReal_forall_ne_zero_eq_returnProb (hX : IsSimpleSymmetricWalk X P) (n : ℕ) :
    P.real {ω | ∀ i, 1 ≤ i → i ≤ n → X (2 * i) ω ≠ 0} = returnProb n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := sum_measureReal_halfLastReturn hX.isRandomWalk n
    rw [Finset.sum_congr rfl fun k hk ↦
      measureReal_halfLastReturn_eq_mul hX (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)),
      ← sum_returnProb_mul n, Finset.sum_range_succ', Finset.sum_range_succ',
      Finset.sum_congr rfl fun k hk ↦ by
        rw [ih (n - (k + 1)) (by have := Finset.mem_range.1 hk; omega)]] at h1
    have h0 : returnProb 0 = 1 := by simp [returnProb]
    simpa [h0] using h1

/-- [kallenberg2021], Theorem 12.10 (Feller): for a simple, symmetric random walk, let `σ_n` be the
largest `k ≤ n` with `X_{2k} = 0`. Then `P(σ_n = k) = u_k u_{n-k}` for `0 ≤ k ≤ n`. -/
theorem measureReal_halfLastReturn_eq (hX : IsSimpleSymmetricWalk X P) {k n : ℕ} (hk : k ≤ n) :
    P.real {ω | halfLastReturn (fun j ↦ X j ω) n = k} = returnProb k * returnProb (n - k) := by
  rw [measureReal_halfLastReturn_eq_mul hX hk, measureReal_forall_ne_zero_eq_returnProb hX]

end LastReturn

/-! ### Integer-valued simple, symmetric random walks -/

section IntCast

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- An integer-valued process is a random walk iff it is one in `ℝ`. -/
theorem isRandomWalk_intCast_iff {Y : ℕ → Ω → ℤ} :
    IsRandomWalk (fun n ω ↦ (Y n ω : ℝ)) P ↔ IsRandomWalk Y P := by
  have hc : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have e (n : ℕ) : (fun ω ↦ Y (n + 1) ω - Y n ω) = Int.floor ∘ fun ω ↦ (Y (n + 1) ω : ℝ) - Y n ω := by
    funext ω
    rw [Function.comp_apply, ← Int.cast_sub, Int.floor_intCast]
  have e' (n : ℕ) : (fun ω ↦ (Y (n + 1) ω : ℝ) - Y n ω) = Int.cast ∘ fun ω ↦ Y (n + 1) ω - Y n ω :=
    funext fun ω ↦ (Int.cast_sub _ _).symm
  constructor
  · intro h
    refine ⟨?_, ?_, fun n ↦ ?_⟩
    · filter_upwards [h.zero_ae] with ω h0
      exact Int.cast_eq_zero.1 h0
    · rw [show (fun n ω ↦ Y (n + 1) ω - Y n ω) = _ from funext e]
      exact h.iIndepFun_step.comp (fun _ ↦ Int.floor) fun _ ↦ Int.measurable_floor
    · rw [e n, show (fun ω ↦ Y 1 ω - Y 0 ω) = _ from e 0]
      exact (h.identDistrib_step n).comp Int.measurable_floor
  · intro h
    refine ⟨?_, ?_, fun n ↦ ?_⟩
    · filter_upwards [h.zero_ae] with ω h0
      rw [h0, Int.cast_zero]
    · rw [show (fun n ω ↦ (Y (n + 1) ω : ℝ) - Y n ω) = _ from funext e']
      exact h.iIndepFun_step.comp (fun _ ↦ Int.cast) fun _ ↦ hc
    · rw [e' n, show (fun ω ↦ (Y 1 ω : ℝ) - Y 0 ω) = _ from e' 0]
      exact (h.identDistrib_step n).comp hc

/-- Check of `IsSimpleSymmetricWalk`: an integer-valued process is, in `ℝ`, a simple, symmetric
random walk iff it is a random walk with steps `1` and `-1`, each of probability `1/2`. -/
theorem isSimpleSymmetricWalk_intCast_iff {Y : ℕ → Ω → ℤ} :
    IsSimpleSymmetricWalk (fun n ω ↦ (Y n ω : ℝ)) P ↔
      IsRandomWalk Y P ∧ P {ω | Y 1 ω = 1} = 1 / 2 ∧ P {ω | Y 1 ω = -1} = 1 / 2 := by
  have e1 : {ω | (Y 1 ω : ℝ) = 1} = {ω | Y 1 ω = 1} := by
    ext ω
    exact Int.cast_eq_one
  have e2 : {ω | (Y 1 ω : ℝ) = -1} = {ω | Y 1 ω = -1} := by
    ext ω
    change (Y 1 ω : ℝ) = -1 ↔ Y 1 ω = -1
    exact_mod_cast Iff.rfl
  constructor
  · intro h
    have h' := measure_eq_one_and_neg_one_of_isSimpleSymmetricWalk h
    rw [e1, e2] at h'
    exact ⟨isRandomWalk_intCast_iff.1 h.isRandomWalk, h'⟩
  · rintro ⟨hY, h1, h2⟩
    have hm := aemeasurable_of_isRandomWalk hY 1
    have hn (a : ℤ) : NullMeasurableSet {ω | Y 1 ω = a} P :=
      hm.nullMeasurableSet_preimage (measurableSet_singleton a)
    have hd : Disjoint {ω | Y 1 ω = 1} {ω | Y 1 ω = -1} := by
      refine Set.disjoint_left.2 fun ω (h : Y 1 ω = 1) (h' : Y 1 ω = -1) ↦ ?_
      omega
    have hu : P ({ω | Y 1 ω = 1} ∪ {ω | Y 1 ω = -1})ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff₀ ((hn 1).union (hn (-1))), measure_union₀ (hn (-1)) hd.aedisjoint, h1, h2,
        ENNReal.add_halves]
    have hpm : ∀ᵐ ω ∂P, Y 1 ω = 1 ∨ Y 1 ω = -1 := hu
    have hz (a : ℤ) (ha : a ≠ 1) (ha' : a ≠ -1) : P {ω | Y 1 ω = a} = 0 := by
      rw [← measure_empty (μ := P)]
      refine measure_eq_of_ae_iff ?_
      filter_upwards [hpm] with ω h
      refine ⟨fun h' : Y 1 ω = a ↦ ?_, fun h' ↦ h'.elim⟩
      rcases h with h | h
      · exact ha (h'.symm.trans h)
      · exact ha' (h'.symm.trans h)
    have hs : IdentDistrib (Y 1) (fun ω ↦ -Y 1 ω) P P := by
      have hm' : AEMeasurable (fun ω ↦ -Y 1 ω) P := hm.neg
      refine ⟨hm, hm', Measure.ext_of_singleton fun a ↦ ?_⟩
      rw [Measure.map_apply_of_aemeasurable hm (measurableSet_singleton a),
        Measure.map_apply_of_aemeasurable hm' (measurableSet_singleton a)]
      have e : (fun ω ↦ -Y 1 ω) ⁻¹' {a} = {ω | Y 1 ω = -a} := by
        ext ω
        exact neg_eq_iff_eq_neg
      rw [e]
      change P {ω | Y 1 ω = a} = _
      by_cases ha : a = 1
      · rw [ha, h1, h2]
      by_cases ha' : a = -1
      · rw [ha', h2, neg_neg, h1]
      rw [hz a ha ha', hz (-a) (by omega) (by omega)]
    refine ⟨isRandomWalk_intCast_iff.2 hY, ?_, ?_⟩
    · filter_upwards [hpm] with ω h
      rcases h with h | h <;> simp [h]
    · have h := hs.comp (measurable_of_countable (Int.cast : ℤ → ℝ))
      have e : (fun ω ↦ -(Y 1 ω : ℝ)) = Int.cast ∘ fun ω ↦ -Y 1 ω := funext fun ω ↦ (Int.cast_neg _).symm
      rw [e]
      exact h

end IntCast

end Kallenberg.Internal.RandomWalk
