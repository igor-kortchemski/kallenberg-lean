/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Process.HewittSavage
public import Kallenberg.Conditioning.Disintegration
public import Kallenberg.Martingale.Convergence
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.ConditionalProductLaws
public import Kallenberg.Internal.Exchangeability.DirectingMeasureLaw
public import Kallenberg.Internal.Exchangeability.InvarianceLawChecks
public import Kallenberg.Internal.Exchangeability.FinitePatternExchangeability

/-! # Auxiliary results: The theorem of de Finetti and Ryll-Nardzewski

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.DeFinetti`. A contractable
sequence is conditionally i.i.d. given its tail σ-field, by reverse martingale convergence; the
statements for the invariant σ-field and for the σ-field of the permutation invariant events follow
from the joint law of the sequence and its directing measure, and from the zero-one law of Hewitt
and Savage. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.Exchangeability

section ConditionalLaws

variable {Ω S : Type*} [MeasurableSpace S] {𝓖 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A random element of a Borel space has a conditional law given any σ-field `𝓖`, which is
`𝓖`-measurable and everywhere a probability measure. -/
theorem exists_measurable_hasConditionalLaw [StandardBorelSpace S] (h𝓖 : 𝓖 ≤ m) {Y : Ω → S} (hY : Measurable[m] Y) :
    ∃ η : Ω → Measure S, Measurable[𝓖] η ∧ (∀ ω, IsProbabilityMeasure (η ω)) ∧ HasConditionalLaw 𝓖 Y η P := by
  have hne : Nonempty S := (nonempty_of_isProbabilityMeasure P).map Y
  have hid : @Measurable Ω Ω m 𝓖 id := measurable_id.mono h𝓖 le_rfl
  refine ⟨fun ω ↦ @condDistrib Ω Ω S _ _ _ m 𝓖 Y id P _ ω, @Kernel.measurable Ω S 𝓖 _ _, fun ω ↦ inferInstance,
    hY.aemeasurable, fun B hB ↦ ?_⟩
  have h := @condDistrib_ae_eq_condExp Ω Ω S _ _ _ m P _ id Y 𝓖 B hid hY hB
  rw [MeasurableSpace.comap_id] at h
  exact h.symm

omit [IsProbabilityMeasure P] in
/-- Conditional laws given the same σ-field are almost surely equal, if the σ-field of the space of
values is countably generated. -/
theorem ae_eq_of_hasConditionalLaw [MeasurableSpace.CountablyGenerated S] {Y : Ω → S} {η η' : Ω → Measure S}
    (hη1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (η ω)) (hη1' : ∀ᵐ ω ∂P, IsProbabilityMeasure (η' ω)) (hη : HasConditionalLaw 𝓖 Y η P)
    (hη' : HasConditionalLaw 𝓖 Y η' P) : η =ᵐ[P] η' := by
  obtain ⟨C, hCc, hCpi, hCgen⟩ := Kallenberg.Internal.Measure.exists_countable_isPiSystem_generateFrom S
  have hCm : ∀ B ∈ C, MeasurableSet B := fun B hB ↦ by
    rw [hCgen]
    exact MeasurableSpace.measurableSet_generateFrom hB
  have hall : ∀ᵐ ω ∂P, ∀ B ∈ C, (η ω).real B = (η' ω).real B := by
    rw [ae_ball_iff hCc]
    exact fun B hB ↦ (hη.condExp_eq B (hCm B hB)).symm.trans (hη'.condExp_eq B (hCm B hB))
  filter_upwards [hall, hη1, hη1'] with ω h h1 h2
  refine ext_of_generate_finite C hCgen hCpi (fun B hB ↦ ?_) (by rw [measure_univ, measure_univ])
  exact (measureReal_eq_measureReal_iff).1 (h B hB)

/-- A directing measure may be replaced by an almost surely equal measurable one: if `X` is
conditionally i.i.d. with the law `η` given some σ-field, and `η' = η` almost surely, then `X` is
directed by `η'`. -/
theorem isIIDDirectedBy_of_ae_eq {ι : Type*} {X : ι → Ω → S} {η η' : Ω → Measure S} (h : IsConditionallyIID 𝓖 X η P)
    (hη' : Measurable[m] η') (heq : η =ᵐ[P] η') : IsIIDDirectedBy X η' P := by
  have hd := isIIDDirectedBy_of_isConditionallyIID h
  have hηm : Measurable[m] η := h.measurable.mono h.le le_rfl
  have hX := h.hasConditionalLaw.aemeasurable
  have hν : ∀ ζ : Ω → Measure S, (∀ᵐ ω ∂P, IsProbabilityMeasure (ζ ω)) →
      ∀ᵐ ω ∂P, IsProbabilityMeasure (Measure.infinitePi fun _ : ι ↦ ζ ω) := fun ζ hζ ↦ by
    filter_upwards [hζ] with ω hω
    infer_instance
  have hη1' : ∀ᵐ ω ∂P, IsProbabilityMeasure (η' ω) := by
    filter_upwards [h.ae_isProbabilityMeasure, heq] with ω h1 h2
    rwa [← h2]
  refine ⟨hη'.comap_le, comap_measurable η', hη1', ?_⟩
  refine (hasConditionalLaw_iff_measure_inter_eq hη'.comap_le hX (measurable_infinitePi_const.comp (comap_measurable η'))
    (hν _ hη1')).2 ?_
  rintro B hB _ ⟨A, hA, rfl⟩
  have hset : η ⁻¹' A =ᵐ[P] η' ⁻¹' A := by
    filter_upwards [heq] with ω hω
    exact congrArg (· ∈ A) hω
  have h1 := (hasConditionalLaw_iff_measure_inter_eq hηm.comap_le hX (measurable_infinitePi_const.comp (comap_measurable η))
    (hν _ h.ae_isProbabilityMeasure)).1 hd.hasConditionalLaw B hB _ ⟨A, hA, rfl⟩
  rw [← measure_congr (hset.inter (ae_eq_refl _)), h1, ← setLIntegral_congr hset]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [heq] with ω hω
  simp only [Function.comp_apply, hω]

end ConditionalLaws

section Tail

variable {Ω S : Type*} [MeasurableSpace S]

/-- The σ-field `σ(θ_n ξ)` generated by the terms `ξ n, ξ (n + 1), …` of a sequence. -/
@[local instance_reducible]
def futureField (ξ : ℕ → Ω → S) (n : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (k : ℕ) ↦ ξ (n + k) ω) MeasurableSpace.pi

/-- The tail σ-field `⋂ n, σ(θ_n ξ)` of a sequence. -/
@[local instance_reducible]
def tailField (ξ : ℕ → Ω → S) : MeasurableSpace Ω := ⨅ n, futureField ξ n

/-- The term `ξ k` is measurable for `σ(θ_n ξ)` if `n ≤ k`. -/
theorem measurable_futureField {ξ : ℕ → Ω → S} {n k : ℕ} (h : n ≤ k) : Measurable[futureField ξ n] (ξ k) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (measurable_pi_apply i).comp (comap_measurable fun ω (k : ℕ) ↦ ξ (n + k) ω)

/-- The σ-fields `σ(θ_n ξ)` decrease in `n`. -/
theorem futureField_antitone (ξ : ℕ → Ω → S) : Antitone (futureField ξ) := by
  intro n N h
  exact Measurable.comap_le (@Measurable.of_eval _ _ _ (_) _ _ fun k ↦ measurable_futureField (h.trans (Nat.le_add_right N k)))

/-- The tail σ-field is contained in every `σ(θ_n ξ)`. -/
theorem tailField_le_futureField (ξ : ℕ → Ω → S) (n : ℕ) : tailField ξ ≤ futureField ξ n := iInf_le _ n

variable {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → S}

/-- The σ-field `σ(θ_n ξ)` is contained in the ambient σ-field. -/
theorem futureField_le (hξ : ∀ k, Measurable[m] (ξ k)) (n : ℕ) : futureField ξ n ≤ m :=
  Measurable.comap_le (measurable_pi_iff.2 fun k ↦ hξ (n + k))

/-- The tail σ-field is contained in the ambient σ-field. -/
theorem tailField_le (hξ : ∀ k, Measurable[m] (ξ k)) : tailField ξ ≤ m := (tailField_le_futureField ξ 0).trans (futureField_le hξ 0)

variable [IsProbabilityMeasure P]

/-- For a contractable sequence, the pairs `(ξ i, θ_N ξ)` with `i < N` have all the same law. -/
theorem identDistrib_prodMk_future_of_isContractable (hc : IsContractable ξ P) {i j N M : ℕ} (hi : i < N) (hj : j < M) :
    IdentDistrib (fun ω ↦ (ξ i ω, fun k : ℕ ↦ ξ (N + k) ω)) (fun ω ↦ (ξ j ω, fun k : ℕ ↦ ξ (M + k) ω)) P P := by
  let K : ℕ → ℕ → ℕ → ℕ := fun a A k ↦ Nat.casesOn k a fun k ↦ A + k
  have hK : ∀ a A, a < A → StrictMono (K a A) := fun a A h ↦ by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    cases k with
    | zero => exact h
    | succ k => exact Nat.lt_succ_self (A + k)
  have h1 := isContractable_iff_forall_strictMono.1 hc
  have hg : Measurable fun x : ℕ → S ↦ (x 0, fun k : ℕ ↦ x (k + 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun k ↦ measurable_pi_apply (k + 1))
  exact ((h1 _ (hK i N hi)).trans (h1 _ (hK j M hj)).symm).comp hg

/-- For a contractable sequence, the conditional probabilities of `{ξ n ∈ B}` given `σ(θ_{n+1} ξ)`
and given `σ(θ_N ξ)`, `N > n`, agree. -/
private lemma condExp_futureField_succ_eq (hξ : ∀ k, Measurable[m] (ξ k)) (hc : IsContractable ξ P) {n N : ℕ} (h : n < N) {B : Set S}
    (hB : MeasurableSet B) : P⟦ξ n ⁻¹' B | futureField ξ (n + 1)⟧ =ᵐ[P] P⟦ξ n ⁻¹' B | futureField ξ N⟧ := by
  have hle : futureField ξ N ≤ futureField ξ (n + 1) := futureField_antitone ξ h
  have h1 := Kallenberg.condIndepField_of_identDistrib_of_comap_le (hξ n) (measurable_pi_iff.2 fun k ↦ hξ (N + k))
    (measurable_pi_iff.2 fun k ↦ hξ (n + 1 + k)) (identDistrib_prodMk_future_of_isContractable hc h (Nat.lt_succ_self n)) hle
  have h2 := (Kallenberg.Internal.Conditioning.condIndepField_iff_condExp_sup_ae_eq (futureField_le hξ (n + 1)) (futureField_le hξ N)
    (hξ n).comap_le).1 (Kallenberg.Internal.Conditioning.condIndepField_comm.1 h1) (ξ n ⁻¹' B) ⟨B, hB, rfl⟩
  rwa [sup_eq_left.2 hle] at h2

/-- For a contractable sequence, the conditional probabilities of `{ξ n ∈ B}` given `σ(θ_{n+1} ξ)`
and given the tail σ-field agree. -/
private lemma condExp_futureField_succ_eq_tailField (hξ : ∀ k, Measurable[m] (ξ k)) (hc : IsContractable ξ P) (n : ℕ) {B : Set S}
    (hB : MeasurableSet B) : P⟦ξ n ⁻¹' B | futureField ξ (n + 1)⟧ =ᵐ[P] P⟦ξ n ⁻¹' B | tailField ξ⟧ := by
  let 𝓕 : Filtration ℕᵒᵈ m := ⟨fun i ↦ futureField ξ (OrderDual.ofDual i), fun _ _ h ↦ futureField_antitone ξ h,
    fun i ↦ futureField_le hξ _⟩
  have hint : Integrable ((ξ n ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) P := (integrable_const 1).indicator (hξ n hB)
  have h1 := (Kallenberg.tendsto_condExp_atBot 𝓕 hint).1
  have h2 : ∀ᵐ ω ∂P, ∀ N, n < N → (P⟦ξ n ⁻¹' B | futureField ξ (n + 1)⟧) ω = (P⟦ξ n ⁻¹' B | futureField ξ N⟧) ω :=
    ae_all_iff.2 fun N ↦ by
      by_cases h : n < N
      · filter_upwards [condExp_futureField_succ_eq hξ hc h hB] with ω hω _
        exact hω
      · exact .of_forall fun ω h' ↦ absurd h' h
  filter_upwards [h1, h2] with ω hω1 hω2
  have h3 : Tendsto (fun N : ℕ ↦ (P⟦ξ n ⁻¹' B | futureField ξ N⟧) ω) atTop (𝓝 ((P⟦ξ n ⁻¹' B | tailField ξ⟧) ω)) := hω1
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h3
  filter_upwards [eventually_gt_atTop n] with N hN
  exact hω2 N hN

/-- For a contractable sequence, the conditional probabilities of `{ξ n ∈ B}` and of `{ξ 0 ∈ B}`
given the tail σ-field agree. -/
private lemma condExp_tailField_eq_zero (hξ : ∀ k, Measurable[m] (ξ k)) (hc : IsContractable ξ P) (n : ℕ) {B : Set S}
    (hB : MeasurableSet B) : P⟦ξ n ⁻¹' B | tailField ξ⟧ =ᵐ[P] P⟦ξ 0 ⁻¹' B | tailField ξ⟧ := by
  have hint : ∀ k, Integrable ((ξ k ⁻¹' B).indicator fun _ ↦ (1 : ℝ)) P := fun k ↦ (integrable_const 1).indicator (hξ k hB)
  refine ae_eq_condExp_of_forall_setIntegral_eq (tailField_le hξ) (hint 0) (fun _ _ _ ↦ integrable_condExp.integrableOn)
    (fun G hG _ ↦ ?_) stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp (tailField_le hξ) (hint n) hG]
  obtain ⟨D, hD, rfl⟩ := tailField_le_futureField ξ (n + 1) G hG
  have h1 := (identDistrib_prodMk_future_of_isContractable hc (Nat.lt_succ_self n) (Nat.succ_pos n)).measure_mem_eq (hB.prod hD)
  rw [setIntegral_indicator (hξ n hB), setIntegral_indicator (hξ 0 hB), setIntegral_const, setIntegral_const, measureReal_def,
    measureReal_def, Set.inter_comm, Set.inter_comm _ (ξ 0 ⁻¹' B)]
  exact congrArg (fun x : ℝ≥0∞ ↦ x.toReal • (1 : ℝ)) h1

/-- Product formula: if the conditional probabilities of `{ξ k ∈ B}` given `σ(θ_{k+1} ξ)` are `η B`,
for a random measure `η` that is measurable for the tail σ-field, then the conditional probabilities
of the boxes given the tail σ-field are the products. -/
private lemma condExp_tailField_box (hξ : ∀ k, Measurable[m] (ξ k)) {η : Ω → Measure S} (hη : Measurable[tailField ξ] η)
    (hη1 : ∀ ω, IsProbabilityMeasure (η ω))
    (h : ∀ k B, MeasurableSet B → P⟦ξ k ⁻¹' B | futureField ξ (k + 1)⟧ =ᵐ[P] fun ω ↦ (η ω).real B) {t : ℕ → Set S}
    (ht : ∀ i, MeasurableSet (t i)) (s : Finset ℕ) :
    P⟦⋂ i ∈ s, ξ i ⁻¹' t i | tailField ξ⟧ =ᵐ[P] fun ω ↦ ∏ i ∈ s, (η ω).real (t i) := by
  induction s using Finset.induction_on_min with
  | empty =>
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Set.indicator_univ, Finset.prod_empty]
    rw [condExp_const (tailField_le hξ)]
  | insert a s ha ih =>
    set A : Set Ω := ⋂ i ∈ s, ξ i ⁻¹' t i with hA
    have hAF : MeasurableSet[futureField ξ (a + 1)] A :=
      Finset.measurableSet_biInter s fun i hi ↦ measurable_futureField (ha i hi) (ht i)
    have hAm : MeasurableSet[m] A := futureField_le hξ _ _ hAF
    have hE : (⋂ i ∈ insert a s, ξ i ⁻¹' t i).indicator (fun _ ↦ (1 : ℝ)) =
        A.indicator (fun _ ↦ (1 : ℝ)) * (ξ a ⁻¹' t a).indicator fun _ ↦ (1 : ℝ) := by
      rw [Finset.set_biInter_insert, ← hA]
      funext ω
      by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ ξ a ⁻¹' t a <;> simp [Set.indicator, h1, h2]
    have hIA : Integrable (A.indicator fun _ ↦ (1 : ℝ)) P := (integrable_const 1).indicator hAm
    have hIa : Integrable ((ξ a ⁻¹' t a).indicator fun _ ↦ (1 : ℝ)) P := (integrable_const 1).indicator (hξ a (ht a))
    have hAb : ∀ᵐ ω ∂P, ‖A.indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1 := .of_forall fun ω ↦ by
      by_cases h1 : ω ∈ A <;> simp [h1]
    have hηs : StronglyMeasurable[tailField ξ] fun ω ↦ (η ω).real (t a) :=
      ((Measure.measurable_coe (ht a)).comp hη).ennreal_toReal.stronglyMeasurable
    have hηb : ∀ᵐ ω ∂P, ‖(η ω).real (t a)‖ ≤ 1 := .of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    -- condition on the future of `a` first
    have h1 : P[A.indicator (fun _ ↦ (1 : ℝ)) * (ξ a ⁻¹' t a).indicator (fun _ ↦ (1 : ℝ)) | futureField ξ (a + 1)] =ᵐ[P]
        (fun ω ↦ (η ω).real (t a)) * A.indicator fun _ ↦ (1 : ℝ) := by
      refine (condExp_stronglyMeasurable_mul_of_bound (futureField_le hξ _) (stronglyMeasurable_const.indicator hAF) hIa 1 hAb).trans ?_
      filter_upwards [h a (t a) (ht a)] with ω hω
      rw [Pi.mul_apply, Pi.mul_apply, hω, mul_comm]
    have h2 := condExp_condExp_of_le (μ := P)
      (f := A.indicator (fun _ ↦ (1 : ℝ)) * (ξ a ⁻¹' t a).indicator (fun _ ↦ (1 : ℝ))) (tailField_le_futureField ξ (a + 1))
      (futureField_le hξ (a + 1))
    have h3 := condExp_stronglyMeasurable_mul_of_bound (tailField_le hξ) hηs hIA 1 hηb
    rw [hE]
    filter_upwards [h2, condExp_congr_ae (m := tailField ξ) h1, h3, ih] with ω w1 w2 w3 w4
    rw [← w1, w2, w3, Pi.mul_apply, w4, Finset.prod_insert fun h ↦ (ha a h).false]

/-- Step for [kallenberg2021], Theorem 27.2: a contractable sequence in a Borel space is
conditionally i.i.d. given its tail σ-field. -/
theorem exists_isConditionallyIID_tailField_of_isContractable [StandardBorelSpace S] (hξ : ∀ k, Measurable[m] (ξ k))
    (hc : IsContractable ξ P) : ∃ η : Ω → Measure S, IsConditionallyIID (tailField ξ) ξ η P := by
  obtain ⟨η, hη, hη1, hlaw⟩ := exists_measurable_hasConditionalLaw (P := P) (tailField_le hξ) (hξ 0)
  refine ⟨η, tailField_le hξ, hη, .of_forall hη1, ?_⟩
  refine hasConditionalLaw_infinitePi_of_condExp_box (tailField_le hξ) (measurable_pi_iff.2 hξ).aemeasurable hη (.of_forall hη1)
    fun s t ht ↦ condExp_tailField_box hξ hη hη1 (fun k B hB ↦ ?_) ht s
  exact (condExp_futureField_succ_eq_tailField hξ hc k hB).trans
    ((condExp_tailField_eq_zero hξ hc k hB).trans (hlaw.condExp_eq B hB))

/-- Step for [kallenberg2021], Theorem 27.2, (ii) implies (iv): a contractable sequence in a Borel
space has a directing random measure. -/
theorem exists_isIIDDirectedBy_of_isContractable [StandardBorelSpace S] (hξ : ∀ k, Measurable[m] (ξ k)) (hc : IsContractable ξ P) :
    ∃ η : Ω → Measure S, IsIIDDirectedBy ξ η P := by
  obtain ⟨η, hη⟩ := exists_isConditionallyIID_tailField_of_isContractable hξ hc
  exact ⟨η, isIIDDirectedBy_of_isConditionallyIID hη⟩

end Tail

section Invariant

variable {Ω S : Type*} [MeasurableSpace S]

/-- A shift invariant event of the space of sequences is invariant under the finite permutations. -/
theorem invariants_shiftPath_le_permInvariants :
    MeasurableSpace.invariants (shiftPath 1 : (ℕ → S) → ℕ → S) ≤ MeasurableSpace.permInvariants S := by
  rintro C ⟨hC, hinv⟩
  refine ⟨hC, fun π hπ ↦ ?_⟩
  have hiter : ∀ (n : ℕ) (x : ℕ → S), x ∈ C ↔ (fun k ↦ x (k + n)) ∈ C := by
    intro n
    induction n with
    | zero => exact fun x ↦ Iff.rfl
    | succ n ih =>
      intro x
      rw [ih x]
      have h1 : (fun k ↦ x (k + n)) ∈ shiftPath 1 ⁻¹' C ↔ (fun k ↦ x (k + n)) ∈ C := by rw [hinv]
      rw [← h1, Set.mem_preimage]
      have h2 : shiftPath 1 (fun k ↦ x (k + n)) = fun k ↦ x (k + (n + 1)) := by
        funext k
        simp only [shiftPath]
        congr 1
        omega
      rw [h2]
  obtain ⟨N, hN⟩ := hπ.bddAbove
  ext x
  rw [Set.mem_preimage, hiter (N + 1) (x ∘ π), hiter (N + 1) x]
  have h3 : (fun k ↦ (x ∘ π) (k + (N + 1))) = fun k ↦ x (k + (N + 1)) := by
    funext k
    have h4 : π (k + (N + 1)) = k + (N + 1) := by
      by_contra h
      have := hN h
      omega
    rw [Function.comp_apply, h4]
  rw [h3]

/-- The invariant σ-field of a sequence is contained in the σ-field of the events that are invariant
under the finite permutations. -/
theorem shiftInvariantField_le_comap_permInvariants (ξ : ℕ → Ω → S) :
    shiftInvariantField ξ ≤ (MeasurableSpace.permInvariants S).comap fun ω k ↦ ξ k ω :=
  MeasurableSpace.comap_mono invariants_shiftPath_le_permInvariants

variable {𝓖 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- If `ξ` is conditionally i.i.d. with the law `η` given some σ-field, and `η' = η` almost surely,
where `η'` is measurable for the σ-field of the events that are invariant under the finite
permutations, then `ξ` is conditionally i.i.d. with the law `η'` given this σ-field. -/
theorem isConditionallyIID_comap_permInvariants {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable[m] (ξ k)) {η η' : Ω → Measure S}
    (h : IsConditionallyIID 𝓖 ξ η P) (hη' : Measurable[(MeasurableSpace.permInvariants S).comap fun ω k ↦ ξ k ω] η')
    (heq : η =ᵐ[P] η') : IsConditionallyIID ((MeasurableSpace.permInvariants S).comap fun ω k ↦ ξ k ω) ξ η' P := by
  have hξm : Measurable[m] fun ω k ↦ ξ k ω := measurable_pi_iff.2 hξ
  have hle : ((MeasurableSpace.permInvariants S).comap fun ω k ↦ ξ k ω) ≤ m := by
    rintro _ ⟨C, hC, rfl⟩
    exact hξm hC.1
  have hη1' : ∀ᵐ ω ∂P, IsProbabilityMeasure (η' ω) := by
    filter_upwards [h.ae_isProbabilityMeasure, heq] with ω h1 h2
    rwa [← h2]
  have hν1 : ∀ᵐ ω ∂P, IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ η' ω) := by
    filter_upwards [hη1'] with ω hω
    infer_instance
  refine ⟨hle, hη', hη1', ?_⟩
  refine (hasConditionalLaw_iff_measure_inter_eq hle hξm.aemeasurable (measurable_infinitePi_const.comp hη') hν1).2 ?_
  rintro B hB _ ⟨C, hC, rfl⟩
  have hD : MeasurableSet {p : Measure S × (ℕ → S) | p.2 ∈ C ∩ B} := measurable_snd (hC.1.inter hB)
  have hF : Measurable ((Set.univ ×ˢ C).indicator fun p : Measure S × (ℕ → S) ↦ Measure.infinitePi (fun _ : ℕ ↦ p.1) B) :=
    ((Measure.measurable_coe hB).comp (measurable_infinitePi_const.comp measurable_fst)).indicator (MeasurableSet.univ.prod hC.1)
  have h1 := measure_prodMk_mem_of_isConditionallyIID h hD
  have h2 := lintegral_prodMk_of_isConditionallyIID h hF
  have h3 : ∫⁻ ω in (fun ω k ↦ ξ k ω) ⁻¹' C, Measure.infinitePi (fun _ : ℕ ↦ η' ω) B ∂P =
      ∫⁻ ω, (Set.univ ×ˢ C).indicator (fun p : Measure S × (ℕ → S) ↦ Measure.infinitePi (fun _ : ℕ ↦ p.1) B)
        (η ω, fun k ↦ ξ k ω) ∂P := by
    rw [← lintegral_indicator (hξm hC.1)]
    refine lintegral_congr_ae ?_
    filter_upwards [heq] with ω hω
    by_cases h : (fun k ↦ ξ k ω) ∈ C <;> simp [Set.indicator, h, hω]
  refine Eq.trans (h1.trans (lintegral_congr_ae ?_)) (h3.trans h2).symm
  filter_upwards [h.ae_isProbabilityMeasure] with ω hω
  have h4 : ∀ x : ℕ → S, (Set.univ ×ˢ C).indicator (fun p : Measure S × (ℕ → S) ↦ Measure.infinitePi (fun _ : ℕ ↦ p.1) B) (η ω, x) =
      C.indicator (fun _ ↦ Measure.infinitePi (fun _ : ℕ ↦ η ω) B) x := fun x ↦ by
    by_cases h : x ∈ C <;> simp [Set.indicator, h]
  simp only [h4]
  rw [lintegral_indicator_const hC.1]
  change Measure.infinitePi (fun _ : ℕ ↦ η ω) (C ∩ B) = _
  rcases Kallenberg.Internal.Process.infinitePi_zero_or_one_of_perm_invariant (η ω) hC.1 hC.2 with h0 | h0
  · rw [h0, mul_zero]
    exact measure_mono_null Set.inter_subset_left h0
  · rw [h0, mul_one, Set.inter_comm]
    exact measure_inter_conull ((prob_compl_eq_zero_iff hC.1).2 h0)

end Invariant

section DeFinetti

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]

/-- [kallenberg2021], Theorem 27.2 (de Finetti, Ryll-Nardzewski): an infinite sequence `ξ` in a
Borel space is exchangeable (i) iff it is contractable (ii), iff it is mixed i.i.d. (iii), iff there
is a random probability measure `η` on the given probability space with `L(ξ | η) = η^∞` almost
surely (iv). -/
theorem isExchangeable_isContractable_isMixedIID_exists_isIIDDirectedBy_tfae [StandardBorelSpace S] {ξ : ℕ → Ω → S}
    (hξ : ∀ k, Measurable (ξ k)) :
    [IsExchangeable ξ P, IsContractable ξ P, IsMixedIID ξ P, ∃ η : Ω → Measure S, IsIIDDirectedBy ξ η P].TFAE := by
  tfae_have 1 → 2 := isContractable_of_isExchangeable
  tfae_have 2 → 4 := exists_isIIDDirectedBy_of_isContractable hξ
  tfae_have 4 → 3 := fun ⟨_, hη⟩ ↦ isMixedIID_of_isConditionallyIID hη
  tfae_have 3 → 1 := isExchangeable_of_isMixedIID
  tfae_finish

/-- [kallenberg2021], before and in Theorem 27.2, in a stronger form: for an exchangeable sequence,
the directing random measure can be chosen measurable for the invariant σ-field, and `ξ` is
conditionally i.i.d. given this σ-field, and also given the larger σ-field of the events that are
invariant under finite permutations. -/
theorem exists_isConditionallyIID_shiftInvariantField_of_isExchangeable [StandardBorelSpace S] {ξ : ℕ → Ω → S}
    (hξ : ∀ k, Measurable (ξ k)) (hex : IsExchangeable ξ P) :
    ∃ η : Ω → Measure S, IsIIDDirectedBy ξ η P ∧ IsConditionallyIID (shiftInvariantField ξ) ξ η P ∧
      IsConditionallyIID ((MeasurableSpace.permInvariants S).comap fun ω k ↦ ξ k ω) ξ η P := by
  obtain ⟨η₀, hη₀⟩ := exists_isIIDDirectedBy_of_isContractable hξ (isContractable_of_isExchangeable hex)
  have hle := shiftInvariantField_le_comap_permInvariants ξ
  have hlem : shiftInvariantField ξ ≤ m := by
    rintro _ ⟨C, hC, rfl⟩
    exact measurable_pi_iff.2 hξ hC.1
  obtain ⟨η, hη, hη1, hlaw⟩ := exists_measurable_hasConditionalLaw (P := P) hlem (hξ 0)
  have heq : η₀ =ᵐ[P] η := ae_eq_of_hasConditionalLaw hη₀.ae_isProbabilityMeasure (.of_forall hη1)
    (hasConditionalLaw_shiftInvariantField_of_isIIDDirectedBy hξ hη₀) hlaw
  have h1 := isConditionallyIID_comap_permInvariants hξ hη₀ (hη.mono hle le_rfl) heq
  exact ⟨η, isIIDDirectedBy_of_isConditionallyIID h1, isConditionallyIID_of_le_of_measurable h1 hle hη, h1⟩

end DeFinetti

end Kallenberg.Internal.Exchangeability
