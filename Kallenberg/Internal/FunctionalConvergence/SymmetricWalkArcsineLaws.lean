/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.RandomWalkArcsineLaws
public import Kallenberg.LimitTheorems.Series
public import Kallenberg.Internal.Brownian.Suprema
public import Kallenberg.Internal.RandomWalk.FirstMaximum
public import Kallenberg.Internal.RandomWalk.Walks
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.IdentDistribIndep

/-! # Auxiliary results: two arcsine laws for symmetric random walks without moments

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.FunctionalLimitTheorems`.

* The equivalence of Sparre Andersen: for a random walk with any step law, the number of positive
  partial sums up to the time `n` and the first time of the maximum have the same law. The proof is
  an induction on `n`, with a weight that depends only on the multiset of the steps.
* The two arcsine laws for symmetric steps: a small Gaussian perturbation makes the step law
  diffuse, and then the law of the first time of the maximum does not depend on the step law. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### The number of positive sums and the first maximum, for a list of steps -/

section Lists

/-- The number of positive partial sums of a list. -/
private noncomputable def cardPos (l : List ℝ) : ℕ := ((Finset.Icc 1 l.length).filter fun k ↦ 0 < (l.take k).sum).card

/-- The first time of the maximum of the partial sums of a list. -/
private noncomputable def argMax (l : List ℝ) : ℕ := firstMaxTime (fun k ↦ (l.take k).sum) l.length

private lemma firstMaxTime_congr {x y : ℕ → ℝ} {n : ℕ} (h : ∀ k ≤ n, x k = y k) : firstMaxTime x n = firstMaxTime y n := by
  obtain ⟨h1, h2, h3⟩ := (Kallenberg.Internal.RandomWalk.firstMaxTime_eq_iff y n _).1 rfl
  refine (Kallenberg.Internal.RandomWalk.firstMaxTime_eq_iff x n _).2 ⟨h1, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · rw [h _ h1, h _ (hj.le.trans h1)]
    exact h2 j hj
  · rw [h _ h1, h _ (by omega)]
    exact h3 i hi

private lemma cardPos_append (l : List ℝ) (a : ℝ) :
    cardPos (l ++ [a]) = cardPos l + if 0 < (l ++ [a]).sum then 1 else 0 := by
  have h1 : (l ++ [a]).length = l.length + 1 := by simp
  have h2 : (l ++ [a]).take (l.length + 1) = l ++ [a] := List.take_of_length_le h1.le
  rw [cardPos, cardPos, h1, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.filter_insert, h2]
  have h3 : (Finset.Icc 1 l.length).filter (fun k ↦ 0 < ((l ++ [a]).take k).sum) =
      (Finset.Icc 1 l.length).filter fun k ↦ 0 < (l.take k).sum :=
    Finset.filter_congr fun k hk ↦ by rw [List.take_append_of_le_length (Finset.mem_Icc.1 hk).2]
  rw [h3]
  split_ifs
  · exact Finset.card_insert_of_notMem (by simp)
  · rfl

private lemma argMax_append (l : List ℝ) (a : ℝ) (h : (l ++ [a]).sum ≤ 0) : argMax (l ++ [a]) = argMax l := by
  have h1 : (l ++ [a]).length = l.length + 1 := by simp
  have h2 : (l ++ [a]).take (l.length + 1) = l ++ [a] := List.take_of_length_le h1.le
  have h3 (k : ℕ) (hk : k ≤ l.length) : ((l ++ [a]).take k).sum = (l.take k).sum := by
    rw [List.take_append_of_le_length hk]
  obtain ⟨e1, e2, e3⟩ := Kallenberg.Internal.RandomWalk.firstMaxTime_spec (fun k ↦ (l.take k).sum) l.length
  change argMax l ≤ _ at e1
  change ∀ j ≤ _, _ ≤ (l.take (argMax l)).sum at e2
  change ∀ j < argMax l, _ < (l.take (argMax l)).sum at e3
  refine (Kallenberg.Internal.RandomWalk.firstMaxTime_eq_iff _ _ _).2 ⟨by omega, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · rw [h3 _ e1, h3 _ (hj.le.trans e1)]
    exact e3 j hj
  · rw [h3 _ e1, sub_nonpos]
    rcases Nat.lt_or_ge l.length (argMax l + i) with hlt | hle
    · have h4 : argMax l + i = l.length + 1 := by omega
      rw [h4, h2]
      exact h.trans (by simpa using e2 0 (Nat.zero_le _))
    · rw [h3 _ hle]
      exact e2 _ hle

private lemma argMax_cons (l : List ℝ) (a : ℝ) (h : 0 < (a :: l).sum) : argMax (a :: l) = argMax l + 1 := by
  have h1 : (a :: l).length = l.length + 1 := rfl
  have h3 (k : ℕ) : ((a :: l).take (k + 1)).sum = a + (l.take k).sum := by simp
  obtain ⟨e1, e2, e3⟩ := Kallenberg.Internal.RandomWalk.firstMaxTime_spec (fun k ↦ (l.take k).sum) l.length
  change argMax l ≤ _ at e1
  change ∀ j ≤ _, _ ≤ (l.take (argMax l)).sum at e2
  change ∀ j < argMax l, _ < (l.take (argMax l)).sum at e3
  refine (Kallenberg.Internal.RandomWalk.firstMaxTime_eq_iff _ _ _).2 ⟨by omega, fun j hj ↦ ?_, fun i hi ↦ ?_⟩
  · rw [h3]
    rcases j with _ | j
    · have h4 := e2 l.length le_rfl
      simp only [List.take_length] at h4
      rw [List.sum_cons] at h
      simp only [List.take_zero, List.sum_nil]
      linarith
    · rw [h3]
      have := e3 j (by omega)
      linarith
  · rw [show argMax l + 1 + i = (argMax l + i) + 1 by omega, h3, h3]
    have := e2 (argMax l + i) (by omega)
    linarith

private lemma measurable_sum_take (n k : ℕ) : Measurable fun x : Fin n → ℝ ↦ ((List.ofFn x).take k).sum := by
  simp only [List.sum_take_ofFn, Finset.sum_filter]
  refine Finset.measurable_fun_sum _ fun i _ ↦ ?_
  split_ifs
  · exact measurable_pi_apply i
  · exact measurable_const

/-- The number of positive terms among `x 1, …, x n` is a measurable function of the sequence. -/
private lemma measurable_card_pos (n : ℕ) : Measurable fun x : ℕ → ℝ ↦ ((Finset.Icc 1 n).filter fun k ↦ 0 < x k).card := by
  simp only [Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun k _ ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply _)) measurable_const measurable_const

private lemma measurable_cardPos (n : ℕ) : Measurable fun x : Fin n → ℝ ↦ cardPos (List.ofFn x) := by
  simp only [cardPos, List.length_ofFn]
  exact (measurable_card_pos n).comp (measurable_pi_iff.2 fun k ↦ measurable_sum_take n k)

private lemma measurable_argMax (n : ℕ) : Measurable fun x : Fin n → ℝ ↦ argMax (List.ofFn x) := by
  simp only [argMax, List.length_ofFn]
  exact (Kallenberg.Internal.RandomWalk.measurable_firstMaxTime n).comp (measurable_pi_iff.2 fun k ↦ measurable_sum_take n k)

private lemma ofFn_snoc_eq {n : ℕ} (a : ℝ) (y : Fin n → ℝ) :
    List.ofFn (Fin.snoc (α := fun _ ↦ ℝ) y a) = List.ofFn y ++ [a] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp

private lemma ofFn_cons_eq {n : ℕ} (a : ℝ) (y : Fin n → ℝ) :
    List.ofFn (Fin.cons (α := fun _ ↦ ℝ) a y) = a :: List.ofFn y := by
  simp

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

private lemma lintegral_pi_snoc {n : ℕ} {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂Measure.pi (fun _ ↦ μ) = ∫⁻ a, ∫⁻ y, F (Fin.snoc (α := fun _ ↦ ℝ) y a) ∂Measure.pi (fun _ : Fin n ↦ μ) ∂μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)).symm
  rw [← h.lintegral_comp hF]
  refine (lintegral_prod _ (hF.comp h.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun a ↦ lintegral_congr fun y ↦ congrArg F ?_
  exact Fin.insertNth_last' a y

private lemma lintegral_pi_cons {n : ℕ} {F : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂Measure.pi (fun _ ↦ μ) = ∫⁻ a, ∫⁻ y, F (Fin.cons (α := fun _ ↦ ℝ) a y) ∂Measure.pi (fun _ : Fin n ↦ μ) ∂μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) 0).symm
  rw [← h.lintegral_comp hF]
  refine (lintegral_prod _ (hF.comp h.measurable).aemeasurable).trans ?_
  refine lintegral_congr fun a ↦ lintegral_congr fun y ↦ congrArg F ?_
  exact Fin.insertNth_zero' a y

private lemma measurable_snoc {n : ℕ} (a : ℝ) : Measurable fun y : Fin n → ℝ ↦ (Fin.snoc (α := fun _ ↦ ℝ) y a : Fin (n + 1) → ℝ) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp
  · simpa using measurable_pi_apply j

/-- The equivalence of Sparre Andersen, with a weight `g` that is a function of the multiset of the
steps. -/
private theorem lintegral_mul_cardPos_eq (n : ℕ) : ∀ (g : Multiset ℝ → ℝ≥0∞) (φ : ℕ → ℝ≥0∞),
    (Measurable fun x : Fin n → ℝ ↦ g (List.ofFn x)) →
    ∫⁻ x : Fin n → ℝ, g (List.ofFn x) * φ (cardPos (List.ofFn x)) ∂Measure.pi (fun _ ↦ μ) =
      ∫⁻ x : Fin n → ℝ, g (List.ofFn x) * φ (argMax (List.ofFn x)) ∂Measure.pi (fun _ ↦ μ) := by
  induction n with
  | zero =>
    intro g φ _
    have h : argMax [] = 0 := Nat.le_zero.1 (Kallenberg.Internal.RandomWalk.firstMaxTime_spec _ _).1
    simp [cardPos, h]
  | succ n ih =>
    intro g φ hg
    have hsum : Measurable fun x : Fin (n + 1) → ℝ ↦ (List.ofFn x).sum := by
      simp only [List.sum_ofFn]
      fun_prop
    -- the weights on the events where the total sum is positive, or not
    let gp : Multiset ℝ → ℝ≥0∞ := fun s ↦ if 0 < s.sum then g s else 0
    let gn : Multiset ℝ → ℝ≥0∞ := fun s ↦ if 0 < s.sum then 0 else g s
    have hgp : Measurable fun x : Fin (n + 1) → ℝ ↦ gp (List.ofFn x) := by
      simp only [gp, Multiset.sum_coe]
      exact Measurable.ite (measurableSet_lt measurable_const hsum) hg measurable_const
    have hgn : Measurable fun x : Fin (n + 1) → ℝ ↦ gn (List.ofFn x) := by
      simp only [gn, Multiset.sum_coe]
      exact Measurable.ite (measurableSet_lt measurable_const hsum) measurable_const hg
    have hmul {w : (Fin (n + 1) → ℝ) → ℝ≥0∞} (hw : Measurable w) {u : (Fin (n + 1) → ℝ) → ℕ} (hu : Measurable u) :
        Measurable fun x ↦ w x * φ (u x) := hw.mul ((measurable_from_top (f := φ)).comp hu)
    have hsplit (u : List ℝ → ℕ) (hu : Measurable fun x : Fin (n + 1) → ℝ ↦ u (List.ofFn x)) :
        ∫⁻ x : Fin (n + 1) → ℝ, g (List.ofFn x) * φ (u (List.ofFn x)) ∂Measure.pi (fun _ ↦ μ) =
          ∫⁻ x : Fin (n + 1) → ℝ, gp (List.ofFn x) * φ (u (List.ofFn x)) ∂Measure.pi (fun _ ↦ μ) +
            ∫⁻ x : Fin (n + 1) → ℝ, gn (List.ofFn x) * φ (u (List.ofFn x)) ∂Measure.pi (fun _ ↦ μ) := by
      rw [← lintegral_add_left (hmul hgp hu)]
      refine lintegral_congr fun x ↦ ?_
      simp only [gp, gn]
      split_ifs <;> simp
    have hcoe (a : ℝ) (y : Fin n → ℝ) : ((List.ofFn y ++ [a] : List ℝ) : Multiset ℝ) = a ::ₘ (List.ofFn y : Multiset ℝ) := by
      rw [Multiset.cons_coe, Multiset.coe_eq_coe]
      exact List.perm_append_singleton a _
    have hslice {w : Multiset ℝ → ℝ≥0∞} (hw : Measurable fun x : Fin (n + 1) → ℝ ↦ w (List.ofFn x)) (a : ℝ) :
        Measurable fun y : Fin n → ℝ ↦ w (a ::ₘ (List.ofFn y : Multiset ℝ)) := by
      have h : Measurable fun y : Fin n → ℝ ↦ w (List.ofFn (Fin.snoc (α := fun _ ↦ ℝ) y a)) := hw.comp (measurable_snoc a)
      simpa only [ofFn_snoc_eq, hcoe] using h
    rw [hsplit _ (measurable_cardPos _), hsplit _ (measurable_argMax _)]
    congr 1
    · -- positive total sum: add the last step for the number, the first step for the maximum
      rw [lintegral_pi_snoc μ (hmul hgp (measurable_cardPos _)), lintegral_pi_cons μ (hmul hgp (measurable_argMax _))]
      refine lintegral_congr fun a ↦ ?_
      have h := ih (fun s ↦ gp (a ::ₘ s)) (fun k ↦ φ (k + 1)) (hslice hgp a)
      refine Eq.trans (lintegral_congr fun y ↦ ?_) (h.trans (lintegral_congr fun y ↦ ?_))
      · rw [ofFn_snoc_eq, hcoe]
        by_cases hs : 0 < (a ::ₘ (List.ofFn y : Multiset ℝ)).sum
        · rw [cardPos_append, ite_eq_left]
          rwa [← hcoe, Multiset.sum_coe] at hs
        · simp only [gp, ite_eq_right hs, zero_mul]
      · rw [ofFn_cons_eq, ← Multiset.cons_coe]
        by_cases hs : 0 < (a ::ₘ (List.ofFn y : Multiset ℝ)).sum
        · rw [argMax_cons]
          rwa [Multiset.cons_coe, Multiset.sum_coe] at hs
        · simp only [gp, ite_eq_right hs, zero_mul]
    · -- nonpositive total sum: the last step changes nothing
      rw [lintegral_pi_snoc μ (hmul hgn (measurable_cardPos _)), lintegral_pi_snoc μ (hmul hgn (measurable_argMax _))]
      refine lintegral_congr fun a ↦ ?_
      have h := ih (fun s ↦ gn (a ::ₘ s)) φ (hslice hgn a)
      refine Eq.trans (lintegral_congr fun y ↦ ?_) (h.trans (lintegral_congr fun y ↦ ?_))
      · rw [ofFn_snoc_eq, hcoe]
        by_cases hs : 0 < (a ::ₘ (List.ofFn y : Multiset ℝ)).sum
        · simp only [gn, ite_eq_left hs, zero_mul]
        · rw [cardPos_append, ite_eq_right, add_zero]
          rwa [← hcoe, Multiset.sum_coe] at hs
      · rw [ofFn_snoc_eq, hcoe]
        by_cases hs : 0 < (a ::ₘ (List.ofFn y : Multiset ℝ)).sum
        · simp only [gn, ite_eq_left hs, zero_mul]
        · rw [argMax_append]
          rw [← hcoe, Multiset.sum_coe] at hs
          exact not_lt.1 hs

private theorem map_cardPos_eq (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ μ).map (fun x ↦ cardPos (List.ofFn x)) =
      (Measure.pi fun _ : Fin n ↦ μ).map fun x ↦ argMax (List.ofFn x) := by
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  rw [lintegral_map hφ (measurable_cardPos n), lintegral_map hφ (measurable_argMax n)]
  simpa using lintegral_mul_cardPos_eq μ n (fun _ ↦ 1) φ measurable_const

end Lists

/-! ### The equivalence of Sparre Andersen for random walks -/

section RandomWalk

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
  {P' : Measure Ω'} [IsProbabilityMeasure P']

omit [IsProbabilityMeasure P] in
private lemma aemeasurable_sum_seq {ξ S : ℕ → Ω → ℝ} (hξ : ∀ k, AEMeasurable (ξ k) P)
    (hS : ∀ n ω, S n ω = ∑ k ∈ Finset.range n, ξ k ω) : AEMeasurable (fun ω k ↦ S k ω) P := by
  refine aemeasurable_pi_iff.2 fun n ↦ ?_
  simp only [hS]
  exact Finset.aemeasurable_fun_sum _ fun k _ ↦ hξ k

/-- Step for [kallenberg2021], Theorem 22.11 (ii) (Sparre Andersen): for a random walk `S`, whatever
the law of its steps, the number of the times `1 ≤ k ≤ n` with `S k > 0` and the first time `k ≤ n`
at which the maximum of `S 0, …, S n` is attained have the same law. -/
theorem identDistrib_card_pos_firstMaxTime {ξ S : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) (hS : ∀ n ω, S n ω = ∑ k ∈ Finset.range n, ξ k ω) (n : ℕ) :
    IdentDistrib (fun ω ↦ ((Finset.Icc 1 n).filter fun k ↦ 0 < S k ω).card) (fun ω ↦ firstMaxTime (fun k ↦ S k ω) n) P P := by
  have hξ (k : ℕ) : AEMeasurable (ξ k) P := (hident k).aemeasurable_fst
  have hSm := aemeasurable_sum_seq hξ hS
  have : IsProbabilityMeasure (P.map (ξ 0)) := inferInstance
  have hx : AEMeasurable (fun ω (i : Fin n) ↦ ξ i ω) P := aemeasurable_pi_iff.2 fun i ↦ hξ i
  have hpi : P.map (fun ω (i : Fin n) ↦ ξ i ω) = Measure.pi fun _ ↦ P.map (ξ 0) := by
    rw [iIndepFun.map_fun_eq_pi_map (f := fun (i : Fin n) ↦ ξ i) (fun i ↦ hξ i) (hindep.precomp Fin.val_injective)]
    exact congrArg Measure.pi (funext fun i ↦ (hident i).map_eq)
  have hsum (ω : Ω) (k : ℕ) (hk : k ≤ n) : ((List.ofFn fun i : Fin n ↦ ξ i ω).take k).sum = S k ω := by
    rw [List.sum_take_ofFn, Finset.sum_filter, hS, Fin.sum_univ_eq_sum_range (fun i ↦ if i < k then ξ i ω else 0) n, ← Finset.sum_filter]
    refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have e1 : (fun ω ↦ ((Finset.Icc 1 n).filter fun k ↦ 0 < S k ω).card) =
      (fun x : Fin n → ℝ ↦ cardPos (List.ofFn x)) ∘ fun ω (i : Fin n) ↦ ξ i ω := by
    funext ω
    simp only [Function.comp_apply, cardPos, List.length_ofFn]
    exact congrArg Finset.card (Finset.filter_congr fun k hk ↦ by rw [hsum ω k (Finset.mem_Icc.1 hk).2])
  have e2 : (fun ω ↦ firstMaxTime (fun k ↦ S k ω) n) =
      (fun x : Fin n → ℝ ↦ argMax (List.ofFn x)) ∘ fun ω (i : Fin n) ↦ ξ i ω := by
    funext ω
    simp only [Function.comp_apply, argMax, List.length_ofFn]
    exact firstMaxTime_congr fun k hk ↦ (hsum ω k hk).symm
  refine ⟨(measurable_card_pos n).comp_aemeasurable hSm,
    (Kallenberg.Internal.RandomWalk.measurable_firstMaxTime n).comp_aemeasurable hSm, ?_⟩
  rw [e1, e2, ← AEMeasurable.map_map_of_aemeasurable (measurable_cardPos n).aemeasurable hx,
    ← AEMeasurable.map_map_of_aemeasurable (measurable_argMax n).aemeasurable hx, hpi]
  exact map_cardPos_eq _ n

/-! ### Walks with symmetric diffuse steps -/

private lemma tendstoInDistribution_of_identDistrib {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Z : ℕ → Ω → ℝ} {Z₁ : ℕ → Ω₁ → ℝ} {L : Ω' → ℝ} (h : ∀ n, IdentDistrib (Z n) (Z₁ n) P P₁)
    (hZ : TendstoInDistribution Z₁ atTop L (fun _ ↦ P₁) P') : TendstoInDistribution Z atTop L (fun _ ↦ P) P' :=
  ⟨fun n ↦ (h n).aemeasurable_fst, hZ.aemeasurable_limit, hZ.tendsto.congr fun n ↦ Subtype.ext (h n).map_eq.symm⟩

/-- The law of the first time of the maximum is the same for all random walks with symmetric diffuse
steps. -/
private lemma identDistrib_firstMaxTime_of_diffuse {S : ℕ → Ω → ℝ} {T : ℕ → Ω' → ℝ} (hS : IsRandomWalk S P)
    (hSs : IdentDistrib (S 1) (fun ω ↦ -S 1 ω) P P) (hSd : NullSingletonClass (P.map (S 1))) (hT : IsRandomWalk T P')
    (hTs : IdentDistrib (T 1) (fun ω ↦ -T 1 ω) P' P') (hTd : NullSingletonClass (P'.map (T 1))) (n : ℕ) :
    IdentDistrib (fun ω ↦ firstMaxTime (fun k ↦ S k ω) n) (fun ω ↦ firstMaxTime (fun k ↦ T k ω) n) P P' := by
  have h1 := (Kallenberg.Internal.RandomWalk.measurable_firstMaxTime n).comp_aemeasurable
    (Kallenberg.Internal.RandomWalk.aemeasurable_seq_of_isRandomWalk hS)
  have h2 := (Kallenberg.Internal.RandomWalk.measurable_firstMaxTime n).comp_aemeasurable
    (Kallenberg.Internal.RandomWalk.aemeasurable_seq_of_isRandomWalk hT)
  refine ⟨h1, h2, Measure.ext_of_singleton fun k ↦ ?_⟩
  refine (Measure.map_apply_of_aemeasurable h1 (measurableSet_singleton k)).trans
    (Eq.trans ?_ (Measure.map_apply_of_aemeasurable h2 (measurableSet_singleton k)).symm)
  change P {ω | firstMaxTime (fun j ↦ S j ω) n = k} = P' {ω | firstMaxTime (fun j ↦ T j ω) n = k}
  rcases le_or_gt k n with hk | hk
  · have h := (Kallenberg.Internal.RandomWalk.measureReal_firstMaxTime_eq hS hSs hSd hk).trans
      (Kallenberg.Internal.RandomWalk.measureReal_firstMaxTime_eq hT hTs hTd hk).symm
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h
  · have e1 : {ω | firstMaxTime (fun j ↦ S j ω) n = k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦
        absurd (Kallenberg.Internal.RandomWalk.firstMaxTime_spec (fun j ↦ S j ω) n).1 (by rw [show _ = k from hω]; omega)
    have e2 : {ω | firstMaxTime (fun j ↦ T j ω) n = k} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦
        absurd (Kallenberg.Internal.RandomWalk.firstMaxTime_spec (fun j ↦ T j ω) n).1 (by rw [show _ = k from hω]; omega)
    rw [e1, e2, measure_empty, measure_empty]

/-- The sum of a symmetric variable and of an independent symmetric diffuse variable is symmetric
and diffuse. -/
private lemma symmetric_and_diffuse_add_mul {X G : Ω → ℝ} (hXG : IndepFun X G P) (hX : IdentDistrib X (fun ω ↦ -X ω) P P)
    (hG : IdentDistrib G (fun ω ↦ -G ω) P P) (hGd : NullSingletonClass (P.map G)) {e : ℝ} (he : 0 < e) :
    IdentDistrib (fun ω ↦ X ω + e * G ω) (fun ω ↦ -(X ω + e * G ω)) P P ∧ NullSingletonClass (P.map fun ω ↦ X ω + e * G ω) := by
  have hψ : Measurable fun p : ℝ × ℝ ↦ p.1 + e * p.2 := by fun_prop
  have hm : AEMeasurable (fun ω ↦ X ω + e * G ω) P := hX.aemeasurable_fst.add (hG.aemeasurable_fst.const_mul e)
  constructor
  · have h := (IdentDistrib.prodMk hX hG hXG (hXG.comp measurable_neg measurable_neg)).comp hψ
    have e1 : (fun ω ↦ -(X ω + e * G ω)) = (fun p : ℝ × ℝ ↦ p.1 + e * p.2) ∘ fun ω ↦ (-X ω, -G ω) := by
      funext ω
      simp only [Function.comp_apply]
      ring
    rw [e1]
    exact h
  · refine ⟨fun c ↦ ?_⟩
    rw [Measure.map_apply_of_aemeasurable hm (measurableSet_singleton c)]
    have hφ : Measurable fun x : ℝ ↦ (c - x) / e := by fun_prop
    have h := Kallenberg.Internal.Brownian.ae_ne_of_indepFun_of_noAtoms hG.aemeasurable_fst (hφ.comp_aemeasurable hX.aemeasurable_fst)
      (hXG.symm.comp measurable_id hφ) hGd
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 h)
    have hω' : X ω + e * G ω = c := hω
    simp only [Function.comp_apply, ne_eq, not_not, Set.mem_ofPred_eq]
    rw [eq_div_iff he.ne']
    linarith

private lemma isRandomWalk_sum {ξ S : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P) (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    (hS : ∀ n ω, S n ω = ∑ k ∈ Finset.range n, ξ k ω) : IsRandomWalk S P :=
  Kallenberg.Internal.RandomWalk.isRandomWalk_iff_exists_iid_sum.2 ⟨ξ, hindep, hident, ae_of_all _ fun ω n ↦ hS n ω⟩

/-! ### The walk is rarely near zero -/

/-- For a random walk with symmetric steps that are not almost surely constant,
`P (|S (n + 1)| ≤ 1) → 0`. -/
private lemma tendsto_measureReal_abs_sum_le_one {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hc : ¬ ∃ c, X 0 =ᵐ[P] fun _ ↦ c)
    (hsymm : IdentDistrib (X 0) (fun ω ↦ -X 0 ω) P P) :
    Tendsto (fun n ↦ P.real {ω | |∑ k ∈ Finset.range (n + 1), X k ω| ≤ 1}) atTop (𝓝 0) := by
  have hs (k : ℕ) : IdentDistrib (X k) (fun ω ↦ -X k ω) P P :=
    (hident k).trans (hsymm.trans ((hident k).symm.comp measurable_neg))
  have hφ : Measurable fun x : ℝ ↦ min (x ^ 2) 1 := by fun_prop
  have hfail : ¬ ∀ᵐ ω ∂P, (∑' n, ENNReal.ofReal (X n ω ^ 2)) < ∞ := by
    intro hh
    have h := (ae_square_sum_finite_iff_summable_truncated_second_moments hX hindep hs).1 hh
    have e (n : ℕ) : ∫ ω, min (X n ω ^ 2) 1 ∂P = ∫ ω, min (X 0 ω ^ 2) 1 ∂P := ((hident n).comp hφ).integral_eq
    simp only [e] at h
    have h0 : ∫ ω, min (X 0 ω ^ 2) 1 ∂P = 0 := summable_const_iff _ |>.1 h
    have hnn (ω : Ω) : 0 ≤ min (X 0 ω ^ 2) 1 := le_min (sq_nonneg _) zero_le_one
    have hi : Integrable (fun ω ↦ min (X 0 ω ^ 2) 1) P := by
      refine Integrable.of_bound (hφ.comp (hX 0)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hnn ω)]
      exact min_le_right _ _
    refine hc ⟨0, ?_⟩
    filter_upwards [(integral_eq_zero_iff_of_nonneg hnn hi).1 h0] with ω hω
    have hω' : min (X 0 ω ^ 2) 1 = 0 := hω
    rcases min_choice (X 0 ω ^ 2) 1 with h1 | h1
    · exact pow_eq_zero_iff two_ne_zero |>.1 (h1.symm.trans hω')
    · exact absurd (h1.symm.trans hω') one_ne_zero
  have h := symmetric_partial_sums_diverge_in_probability hX hindep hs hfail 1 one_pos
  have h' : Tendsto (fun n ↦ 1 - P.real {ω | 1 < |∑ k ∈ Finset.range (n + 1), X k ω|}) atTop (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h)
  rw [sub_self] at h'
  refine h'.congr fun n ↦ ?_
  have hm : Measurable fun ω ↦ |∑ k ∈ Finset.range (n + 1), X k ω| :=
    continuous_abs.measurable.comp (Finset.measurable_fun_sum _ fun k _ ↦ hX k)
  rw [← probReal_compl_eq_one_sub (measurableSet_lt measurable_const hm)]
  refine congrArg P.real (Set.ext fun ω ↦ ?_)
  simp

/-- A perturbation `t` of a sequence `s` changes the number of positive terms by at most the number
of small terms, plus the sum of `|t|`. -/
private lemma abs_card_sub_card_le (s t : ℕ → ℝ) (n : ℕ) :
    |(((Finset.Icc 1 n).filter fun k ↦ 0 < s k).card : ℝ) - ((Finset.Icc 1 n).filter fun k ↦ 0 < s k + t k).card| ≤
      ∑ k ∈ Finset.range n, ((if |s (k + 1)| ≤ 1 then 1 else 0) + |t (k + 1)|) := by
  have e (u : ℕ → ℝ) : (((Finset.Icc 1 n).filter fun k ↦ 0 < u k).card : ℝ) = ∑ k ∈ Finset.Icc 1 n, if 0 < u k then (1 : ℝ) else 0 := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [e s, e fun k ↦ s k + t k]
  clear e
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ]
    have h : |(if 0 < s (n + 1) then (1 : ℝ) else 0) - if 0 < s (n + 1) + t (n + 1) then 1 else 0| ≤
        (if |s (n + 1)| ≤ 1 then 1 else 0) + |t (n + 1)| := by
      have h0 := abs_nonneg (t (n + 1))
      have h1 := neg_abs_le (t (n + 1))
      have h2 := le_abs_self (t (n + 1))
      split_ifs with a b c c b c c
      all_goals first
        | (norm_num; done)
        | (norm_num; linarith)
        | (rw [abs_le, not_and_or, not_le, not_le] at c
           norm_num
           rcases c with c | c <;> linarith)
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add ih h)

/-- The perturbation of size `(n + 1)⁻²` of a walk that is rarely near `0` changes the proportion of
positive terms by a quantity that tends to `0` in probability. -/
private lemma tendstoInMeasure_card_sub {X g : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (hg : ∀ k, Measurable (g k))
    (hgi : ∀ k, Integrable (g k) P) {c : ℝ} (hgc : ∀ k, ∫ ω, |g k ω| ∂P = c)
    (hdiv : Tendsto (fun n ↦ P.real {ω | |∑ k ∈ Finset.range (n + 1), X k ω| ≤ 1}) atTop (𝓝 0)) :
    TendstoInMeasure P ((fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ((Finset.Icc 1 n).filter fun k ↦ 0 < ∑ j ∈ Finset.range k, X j ω).card) -
      fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ *
        ((Finset.Icc 1 n).filter fun k ↦ 0 < ∑ j ∈ Finset.range k, (X j ω + (((n : ℝ) + 1) ^ 2)⁻¹ * g j ω)).card) atTop 0 := by
  set p : ℕ → ℝ := fun n ↦ P.real {ω | |∑ k ∈ Finset.range (n + 1), X k ω| ≤ 1}
  have hc0 : 0 ≤ c := by
    rw [← hgc 0]
    exact integral_nonneg fun ω ↦ abs_nonneg _
  have hb : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, p k + c * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have h := (Filter.Tendsto.cesaro hdiv).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul c)
    rwa [mul_zero, add_zero] at h
  have hb' := ENNReal.tendsto_ofReal hb
  rw [ENNReal.ofReal_zero] at hb'
  refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb' (fun _ ↦ zero_le) fun n ↦ ?_
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set e : ℝ := (((n : ℝ) + 1) ^ 2)⁻¹
  have he : 0 ≤ e := by positivity
  -- the bound of the difference, and its integral
  let B : ℕ → Ω → ℝ := fun k ω ↦ (if |∑ j ∈ Finset.range (k + 1), X j ω| ≤ 1 then 1 else 0) + |e * ∑ j ∈ Finset.range (k + 1), g j ω|
  have hSm (k : ℕ) : MeasurableSet {ω | |∑ j ∈ Finset.range (k + 1), X j ω| ≤ 1} :=
    measurableSet_le (continuous_abs.measurable.comp (Finset.measurable_fun_sum _ fun j _ ↦ hX j)) measurable_const
  have hind (k : ℕ) : (fun ω ↦ if |∑ j ∈ Finset.range (k + 1), X j ω| ≤ 1 then (1 : ℝ) else 0) =
      {ω | |∑ j ∈ Finset.range (k + 1), X j ω| ≤ 1}.indicator fun _ ↦ 1 := by
    funext ω
    simp [Set.indicator_apply]
  have hi1 (k : ℕ) : Integrable (fun ω ↦ if |∑ j ∈ Finset.range (k + 1), X j ω| ≤ 1 then (1 : ℝ) else 0) P := by
    rw [hind]
    exact (integrable_const 1).indicator (hSm k)
  have hi2 (k : ℕ) : Integrable (fun ω ↦ |e * ∑ j ∈ Finset.range (k + 1), g j ω|) P :=
    ((integrable_finsetSum _ fun j _ ↦ hgi j).const_mul e).abs
  have hBi (k : ℕ) : Integrable (B k) P := (hi1 k).add (hi2 k)
  have hB (k : ℕ) (hk : k < n) : ∫ ω, B k ω ∂P ≤ p k + c * (1 / ((n : ℝ) + 1)) := by
    change ∫ ω, ((if |∑ j ∈ Finset.range (k + 1), X j ω| ≤ 1 then (1 : ℝ) else 0) + |e * ∑ j ∈ Finset.range (k + 1), g j ω|) ∂P ≤ _
    rw [integral_add (hi1 k) (hi2 k), hind, integral_indicator_const _ (hSm k), smul_eq_mul, mul_one]
    refine add_le_add le_rfl ?_
    calc ∫ ω, |e * ∑ j ∈ Finset.range (k + 1), g j ω| ∂P
        ≤ ∫ ω, e * ∑ j ∈ Finset.range (k + 1), |g j ω| ∂P := by
          refine integral_mono (hi2 k) ((integrable_finsetSum _ fun j _ ↦ (hgi j).abs).const_mul e) fun ω ↦ ?_
          simp only [abs_mul, abs_of_nonneg he]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) he
      _ = e * (((k + 1 : ℕ) : ℝ) * c) := by
          rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hgi j).abs]
          simp [hgc]
      _ ≤ e * (((n : ℝ) + 1) * c) := by
          have : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk.le
          gcongr
      _ = c * (1 / ((n : ℝ) + 1)) := by
          simp only [e]
          field_simp
  have hsumi : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B k ω) P := (integrable_finsetSum _ fun k _ ↦ hBi k).const_mul _
  have hB0 (ω : Ω) : 0 ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B k ω := by
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ add_nonneg ?_ (abs_nonneg _))
    split_ifs <;> norm_num
  have hint : ∫ ω, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, B k ω ∂P ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, p k + c * (1 / ((n : ℝ) + 1)) := by
    rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hBi k]
    have h1 := Finset.sum_le_sum fun k hk ↦ hB k (Finset.mem_range.1 hk)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h2 : (n : ℝ)⁻¹ * n ≤ 1 := inv_mul_le_one
    have h3 : 0 ≤ c * (1 / ((n : ℝ) + 1)) := by positivity
    calc _ ≤ (n : ℝ)⁻¹ * (∑ k ∈ Finset.range n, p k + n * (c * (1 / ((n : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, p k + (n : ℝ)⁻¹ * n * (c * (1 / ((n : ℝ) + 1))) := by ring
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          exact mul_le_of_le_one_left h3 h2
  have hcard {V : ℕ → Ω → ℝ} (hV : ∀ k, Measurable (V k)) :
      Measurable fun ω ↦ (n : ℝ)⁻¹ * (((Finset.Icc 1 n).filter fun k ↦ 0 < ∑ j ∈ Finset.range k, V j ω).card : ℝ) :=
    (measurable_from_top (f := fun k : ℕ ↦ (n : ℝ)⁻¹ * (k : ℝ))).comp ((measurable_card_pos n).comp
      (measurable_pi_iff.2 fun k ↦ Finset.measurable_fun_sum (Finset.range k) fun j _ ↦ hV j))
  rw [sub_zero]
  refine (eLpNorm_one_eq_lintegral_enorm ?_).trans_le ?_
  · exact ((hcard hX).sub (hcard fun k ↦ (hX k).add ((hg k).const_mul e))).aestronglyMeasurable
  refine le_trans (lintegral_mono fun ω ↦ ?_) ((ofReal_integral_eq_lintegral_ofReal hsumi (ae_of_all _ hB0)).symm.le.trans
    (ENNReal.ofReal_le_ofReal hint))
  rw [Real.enorm_eq_ofReal_abs]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := abs_card_sub_card_le (fun k ↦ ∑ j ∈ Finset.range k, X j ω) (fun k ↦ e * ∑ j ∈ Finset.range k, g j ω) n
  simp only [Pi.sub_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-! ### The arcsine laws for symmetric steps -/

/-- [kallenberg2021], Theorem 22.11 (ii) (Sparre-Andersen): let `ξ 0, ξ 1, …` be independent random
variables with the same symmetric law, not concentrated at one point, let
`S n = ξ 0 + ⋯ + ξ (n - 1)`, and let `Y` have the arcsine law. Then the proportion of the times
`1 ≤ k ≤ n` with `S k > 0`, and the first time `k ≤ n` at which the maximum of `S 0, …, S n` is
attained, divided by `n`, converge to `Y` in distribution. There is no condition on the moments. -/
theorem tendstoInDistribution_arcsineLaw_of_identDistrib_neg {ξ S : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) (hξ : ¬ ∃ c, ξ 0 =ᵐ[P] fun _ ↦ c)
    (hS : ∀ n ω, S n ω = ∑ k ∈ Finset.range n, ξ k ω) (hsymm : IdentDistrib (ξ 0) (fun ω ↦ -ξ 0 ω) P P) {Y : Ω' → ℝ}
    (hY : HasLaw Y arcsineLaw P') :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ((Finset.Icc 1 n).filter fun k ↦ 0 < S k ω).card) atTop Y (fun _ ↦ P) P' ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * firstMaxTime (fun k ↦ S k ω) n) atTop Y (fun _ ↦ P) P' := by
  have hscale (n : ℕ) : Measurable fun k : ℕ ↦ (n : ℝ)⁻¹ * (k : ℝ) := measurable_from_top
  have hγ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  -- independent pairs of a step and of a standard Gaussian variable
  obtain ⟨Ω₀, m₀, P₀, Z, hZm, hZ, hZi, hP₀⟩ := exists_iid ℕ ((P.map (ξ 0)).prod (gaussianReal 0 1))
  let X : ℕ → Ω₀ → ℝ := fun k ω ↦ (Z k ω).1
  let g : ℕ → Ω₀ → ℝ := fun k ω ↦ (Z k ω).2
  have hXm (k : ℕ) : Measurable (X k) := measurable_fst.comp (hZm k)
  have hgm (k : ℕ) : Measurable (g k) := measurable_snd.comp (hZm k)
  have hXlaw (k : ℕ) : P₀.map (X k) = P.map (ξ 0) := by
    have h := (Measure.map_map (μ := P₀) measurable_fst (hZm k)).symm
    rw [(hZ k).map_eq, Measure.map_fst_prod, measure_univ, one_smul] at h
    exact h
  have hglaw (k : ℕ) : HasLaw (g k) (gaussianReal 0 1) P₀ := by
    refine ⟨(hgm k).aemeasurable, ?_⟩
    have h := (Measure.map_map (μ := P₀) measurable_snd (hZm k)).symm
    rw [(hZ k).map_eq, Measure.map_snd_prod, measure_univ, one_smul] at h
    exact h
  have hXξ (k : ℕ) : IdentDistrib (ξ k) (X k) P P₀ :=
    ⟨(hident k).aemeasurable_fst, (hXm k).aemeasurable, (hident k).map_eq.trans (hXlaw k).symm⟩
  have hXi : iIndepFun X P₀ := hZi.comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst
  have hgi : iIndepFun g P₀ := hZi.comp (fun _ ↦ Prod.snd) fun _ ↦ measurable_snd
  have hZid (k : ℕ) : IdentDistrib (Z k) (Z 0) P₀ P₀ :=
    ⟨(hZm k).aemeasurable, (hZm 0).aemeasurable, (hZ k).map_eq.trans (hZ 0).map_eq.symm⟩
  have hXid (k : ℕ) : IdentDistrib (X k) (X 0) P₀ P₀ := (hZid k).comp measurable_fst
  have hgid (k : ℕ) : IdentDistrib (g k) (g 0) P₀ P₀ := (hZid k).comp measurable_snd
  have hXs : IdentDistrib (X 0) (fun ω ↦ -X 0 ω) P₀ P₀ := (hXξ 0).symm.trans (hsymm.trans ((hXξ 0).comp measurable_neg))
  have hgs : IdentDistrib (g 0) (fun ω ↦ -g 0 ω) P₀ P₀ := by
    refine ⟨(hgm 0).aemeasurable, (hgm 0).neg.aemeasurable, ?_⟩
    have h := Measure.map_map (μ := P₀) measurable_neg (hgm 0)
    rw [(hglaw 0).map_eq] at h
    rw [(hglaw 0).map_eq]
    refine Eq.trans ?_ h
    have h' := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at h'
    exact h'.symm
  have hgd : NullSingletonClass (P₀.map (g 0)) := by
    rw [(hglaw 0).map_eq]
    exact hγ
  have hXg : IndepFun (X 0) (g 0) P₀ := by
    refine (indepFun_iff_map_prod_eq_prod_map_map (hXm 0).aemeasurable (hgm 0).aemeasurable).2 ?_
    rw [hXlaw, (hglaw 0).map_eq]
    exact (hZ 0).map_eq
  have hXc : ¬ ∃ c, X 0 =ᵐ[P₀] fun _ ↦ c := by
    rintro ⟨c, hc⟩
    refine hξ ⟨c, ?_⟩
    exact (hXξ 0).symm.ae_snd (p := fun x ↦ x = c) (measurableSet_singleton c) hc
  -- the Gaussian walk, and the perturbed walks
  have hGlim := (tendstoInDistribution_arcsineLaw_of_hasLaw_gaussianReal hgi hglaw
    (S := fun n ω ↦ ∑ k ∈ Finset.range n, g k ω) (fun _ _ ↦ rfl) hY).2.1
  have hG := isRandomWalk_sum hgi hgid (S := fun n ω ↦ ∑ k ∈ Finset.range n, g k ω) fun _ _ ↦ rfl
  have hpert (n : ℕ) : IdentDistrib
      (fun ω ↦ ((Finset.Icc 1 n).filter fun k ↦ 0 < ∑ j ∈ Finset.range k, (X j ω + (((n : ℝ) + 1) ^ 2)⁻¹ * g j ω)).card)
      (fun ω ↦ firstMaxTime (fun k ↦ ∑ j ∈ Finset.range k, g j ω) n) P₀ P₀ := by
    have he : 0 < (((n : ℝ) + 1) ^ 2)⁻¹ := by positivity
    set e : ℝ := (((n : ℝ) + 1) ^ 2)⁻¹
    have hψ : Measurable fun p : ℝ × ℝ ↦ p.1 + e * p.2 := by fun_prop
    have hVi : iIndepFun (fun k ω ↦ X k ω + e * g k ω) P₀ := hZi.comp (fun _ p ↦ p.1 + e * p.2) fun _ ↦ hψ
    have hVid (k : ℕ) : IdentDistrib (fun ω ↦ X k ω + e * g k ω) (fun ω ↦ X 0 ω + e * g 0 ω) P₀ P₀ := (hZid k).comp hψ
    obtain ⟨hVs, hVd⟩ := symmetric_and_diffuse_add_mul hXg hXs hgs hgd he
    have hV := isRandomWalk_sum hVi hVid (S := fun n ω ↦ ∑ k ∈ Finset.range n, (X k ω + e * g k ω)) fun _ _ ↦ rfl
    refine (identDistrib_card_pos_firstMaxTime hVi hVid (fun _ _ ↦ rfl) n).trans
      (identDistrib_firstMaxTime_of_diffuse hV ?_ ?_ hG ?_ ?_ n)
    · simpa only [Finset.sum_range_one] using hVs
    · simpa only [Finset.sum_range_one] using hVd
    · simpa only [Finset.sum_range_one] using hgs
    · simpa only [Finset.sum_range_one] using hgd
  -- the walk with the steps `X`
  have hgint (k : ℕ) : Integrable (g k) P₀ := by
    have h : Integrable id (P₀.map (g k)) := by
      rw [(hglaw k).map_eq]
      exact (memLp_id_gaussianReal 1).integrable le_rfl
    exact h.comp_aemeasurable (hgm k).aemeasurable
  have hXlim : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ((Finset.Icc 1 n).filter fun k ↦ 0 < ∑ j ∈ Finset.range k, X j ω).card) atTop Y (fun _ ↦ P₀) P' := by
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ Y
      (tendstoInDistribution_of_identDistrib (fun n ↦ (hpert n).comp (hscale n)) hGlim)
      (tendstoInMeasure_card_sub hXm hgm hgint (c := ∫ ω, |g 0 ω| ∂P₀) (fun k ↦ ((hgid k).comp continuous_abs.measurable).integral_eq)
        (tendsto_measureReal_abs_sum_le_one hXm hXi hXid hXc hXs)) fun n ↦ ?_
    exact ((hscale n).comp (measurable_card_pos n)).comp_aemeasurable
      (aemeasurable_sum_seq (fun k ↦ (hXm k).aemeasurable) fun _ _ ↦ rfl)
  -- transfer to the given walk
  have hsum : Measurable fun (x : ℕ → ℝ) (n : ℕ) ↦ ∑ k ∈ Finset.range n, x k :=
    measurable_pi_iff.2 fun _ ↦ Finset.measurable_fun_sum _ fun k _ ↦ measurable_pi_apply k
  have hlim : TendstoInDistribution (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ((Finset.Icc 1 n).filter fun k ↦ 0 < S k ω).card) atTop Y
      (fun _ ↦ P) P' := by
    simp only [hS]
    exact tendstoInDistribution_of_identDistrib
      (fun n ↦ (((IdentDistrib.pi hXξ hindep hXi).comp hsum).comp (measurable_card_pos n)).comp (hscale n)) hXlim
  exact ⟨hlim, tendstoInDistribution_of_identDistrib
    (fun n ↦ (identDistrib_card_pos_firstMaxTime hindep hident hS n).symm.comp (hscale n)) hlim⟩

end RandomWalk

end Kallenberg.Internal.FunctionalConvergence
