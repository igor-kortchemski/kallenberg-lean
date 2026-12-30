/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Representation
public import Kallenberg.Markov.Definitions
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Internal.Markov.PathKernel
public import Kallenberg.Internal.Markov.StrongMarkov
public import Kallenberg.Internal.Markov.Visits

/-! # Auxiliary results ([kallenberg2021], 11.19)

Lemmas for the proofs of the statements of `Kallenberg.Markov.Irreducibility`.

The excursions of the given process are kept, and those which start at time `∞` are replaced by
independent paths with the excursion law, built from one uniform variable on `Ω × [0, 1]`. The
Markov property at the fixed times `t`, on the events where the `n`-th visit occurs at time `t`,
gives the joint law. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.Conditioning
open scoped ENNReal Topology unitInterval

universe u

namespace Kallenberg.Internal.Markov

/-! ### The excursions of a path depend on its past -/

section Paths

variable {S : Type*}

/-- The `n`-th excursion of the path `w` from `x`, meant for a finite time `τ_x^n`. -/
private noncomputable def excAt (x : S) (n : ℕ) (w : ℕ → S) : ℕ → S :=
  firstExcursion x (shiftPath (hitTimeIter x n w).toNat w)

open scoped Classical in
/-- The `n`-th excursion of the path `w` from `x`, replaced by `z n` if it starts at time `∞`. -/
private noncomputable def excSeq (x : S) (w : ℕ → S) (z : ℕ → ℕ → S) (n : ℕ) : ℕ → S :=
  if hitTimeIter x n w = ⊤ then z n else excAt x n w

private theorem monotone_hitTimeIter (x : S) (w : ℕ → S) : Monotone fun n ↦ hitTimeIter x n w := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rcases eq_or_ne (hitTimeIter x n w) ⊤ with h | h
  · rw [hitTimeIter_succ_of_eq_top h]; exact le_top
  · obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 h
    rw [hitTimeIter_succ_of_eq_coe ht.symm, ← ht]
    exact le_self_add

private theorem visitCount_congr {x : S} {w w' : ℕ → S} {n : ℕ} (h : ∀ j ≤ n, w' j = w j) :
    visitCount x w' n = visitCount x w n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [visitCount, visitCount, ih fun j hj ↦ h j (by omega), h (n + 1) le_rfl]

private theorem hitTimeIter_congr {x : S} {w w' : ℕ → S} {k s : ℕ} (h : ∀ j ≤ s, w' j = w j)
    (hs : hitTimeIter x k w = s) : hitTimeIter x k w' = s := by
  rw [hitTimeIter_eq_coe_iff] at hs ⊢
  rwa [visitCount_congr h, h s le_rfl]

/-- The excursions which end by time `t` depend only on the path up to time `t`. -/
private theorem excAt_congr {x : S} {w w' : ℕ → S} {n t k : ℕ} (h : ∀ j ≤ t, w' j = w j)
    (ht : hitTimeIter x n w = t) (hk : k < n) : excAt x k w' = excAt x k w := by
  have hle : hitTimeIter x (k + 1) w ≤ t := ht ▸ monotone_hitTimeIter x w hk
  have hne : hitTimeIter x k w ≠ ⊤ := fun h' ↦ by
    rw [hitTimeIter_succ_of_eq_top h'] at hle
    exact absurd hle (by simp)
  obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.1 hne
  rw [hitTimeIter_succ_of_eq_coe hs.symm] at hle
  have hne' : hitTime x (shiftPath s w) ≠ ⊤ := fun h' ↦ by
    rw [h', add_top] at hle
    exact absurd hle (by simp)
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 hne'
  rw [← hr] at hle
  have hsr : s + r ≤ t := by exact_mod_cast hle
  have hs' : hitTimeIter x k w' = s := hitTimeIter_congr (fun j hj ↦ h j (by omega)) hs.symm
  have hv (j : ℕ) (hj : j ≤ r) : shiftPath s w' j = shiftPath s w j := h (j + s) (by omega)
  have hr' : hitTime x (shiftPath s w') = r := by
    have h1 := (hitTime_eq_coe_iff x _ r).1 hr.symm
    refine (hitTime_eq_coe_iff x _ r).2 ⟨h1.1, (hv r le_rfl).trans h1.2.1, fun j h2 h3 ↦ ?_⟩
    rw [hv j h3.le]
    exact h1.2.2 j h2 h3
  rw [excAt, excAt, hs', ← hs, ENat.toNat_natCast]
  funext j
  rcases le_or_gt j r with hj | hj
  · rw [(firstExcursion_apply x _).1 j (hr' ▸ by exact_mod_cast hj),
      (firstExcursion_apply x _).1 j (hr ▸ by exact_mod_cast hj), hv j hj]
  · rw [(firstExcursion_apply x _).2.1 j (hr' ▸ by exact_mod_cast hj),
      (firstExcursion_apply x _).2.1 j (hr ▸ by exact_mod_cast hj)]

/-- The sequence `excSeq` satisfies (16) and (17), for every path. -/
private theorem eq_excSeq (x : S) (w : ℕ → S) (z : ℕ → ℕ → S) (n s t : ℕ)
    (hs : excursionStart x (excSeq x w z) n = s) (hst : s ≤ t)
    (ht : (t : ℕ∞) < excursionStart x (excSeq x w z) (n + 1)) : w t = excSeq x w z n (t - s) := by
  refine (hitTimeIter_eq_excursionStart x w (excSeq x w z) fun n s h ↦ ?_).2 n s t hs hst ht
  rw [excSeq, ite_eq_right (by rw [h]; exact ENat.natCast_ne_top s), excAt, h, ENat.toNat_natCast]

private theorem excSeq_zero (x : S) (w : ℕ → S) (z : ℕ → ℕ → S) :
    excSeq x w z 0 = firstExcursion x w := by
  have h : hitTimeIter x 0 w = (0 : ℕ) := by simp [hitTimeIter]
  rw [excSeq, ite_eq_right (by rw [h]; exact ENat.natCast_ne_top 0), excAt, h, ENat.toNat_natCast]
  rfl

/-- A path is its first excursion iff it stays at `x` after its first visit. -/
private theorem firstExcursion_eq_self_iff (x : S) (w : ℕ → S) :
    firstExcursion x w = w ↔ ∀ n : ℕ, hitTime x w < n → w n = x := by
  refine ⟨fun h n hn ↦ ?_, fun h ↦ funext fun n ↦ ?_⟩
  · rw [← h]
    exact (firstExcursion_apply x w).2.1 n hn
  · rcases le_or_gt (n : ℕ∞) (hitTime x w) with hn | hn
    · exact (firstExcursion_apply x w).1 n hn
    · rw [(firstExcursion_apply x w).2.1 n hn, h n hn]

end Paths

/-! ### Measurability -/

section Measurability

variable {S : Type*} [MeasurableSpace S] {x : S}

private theorem measurable_hitTimeIter (hx : MeasurableSet {x}) (n : ℕ) :
    Measurable (hitTimeIter x n) := by
  have h (t : ℕ) : MeasurableSet {w : ℕ → S | hitTimeIter x n w = t} :=
    Filtration.piLE.le t _ (((isStoppingTime_hitTimeIter hx).2 n).measurableSet_eq t)
  refine measurable_to_countable' fun c ↦ ?_
  induction c using ENat.recTopCoe with
  | coe t => exact h t
  | top =>
    have he : hitTimeIter x n ⁻¹' {⊤} = (⋃ t : ℕ, {w : ℕ → S | hitTimeIter x n w = t})ᶜ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq]
      rw [← not_iff_not, not_not, ← ne_eq, ENat.ne_top_iff_exists]
      exact exists_congr fun _ ↦ eq_comm
    rw [he]
    exact (MeasurableSet.iUnion h).compl

private theorem measurable_hitTime (hx : MeasurableSet {x}) : Measurable (hitTime x) := by
  have h : hitTimeIter x 1 = hitTime x := funext fun w ↦ (hitTimeIter_succ x 0 w).2.2
  exact h ▸ measurable_hitTimeIter hx 1

/-- The map from a path to its first excursion is measurable. -/
theorem measurable_firstExcursion (hx : MeasurableSet {x}) : Measurable (firstExcursion x) := by
  classical
  refine Measurable.of_eval fun n ↦ ?_
  have h : (fun w : ℕ → S ↦ firstExcursion x w n) =
      fun w ↦ if (n : ℕ∞) ≤ hitTime x w then w n else x := by
    funext w
    split_ifs with hn
    · exact (firstExcursion_apply x w).1 n hn
    · exact (firstExcursion_apply x w).2.1 n (not_le.1 hn)
  rw [h]
  exact Measurable.ite (measurable_hitTime hx (MeasurableSet.of_discrete (s := Set.Ici (n : ℕ∞))))
    (measurable_pi_apply n) measurable_const

private theorem measurable_shiftPath (t : ℕ) : Measurable (shiftPath t : (ℕ → S) → ℕ → S) :=
  Measurable.of_eval fun s ↦ measurable_pi_apply (s + t)

private theorem measurable_excAt (hx : MeasurableSet {x}) (n : ℕ) : Measurable (excAt x n) := by
  have h1 : Measurable fun p : ℕ × (ℕ → S) ↦ firstExcursion x (shiftPath p.1 p.2) :=
    measurable_from_prod_countable_right fun t ↦
      (measurable_firstExcursion hx).comp (measurable_shiftPath t)
  have h2 : Measurable fun w : ℕ → S ↦ (hitTimeIter x n w).toNat :=
    (Measurable.of_discrete (f := ENat.toNat)).comp (measurable_hitTimeIter hx n)
  exact h1.comp (h2.prodMk measurable_id)

/-- The past of the path, on the event where the `n`-th visit occurs at time `t`. -/
private theorem measurableSet_past (hx : MeasurableSet {x}) (n t : ℕ) {A : ℕ → Set (ℕ → S)}
    (hA : ∀ k, MeasurableSet (A k)) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) t]
      {w | hitTimeIter x n w = t ∧ ∀ k < n, excAt x k w ∈ A k} := by
  let E : Set (ℕ → S) := {w | hitTimeIter x n w = t ∧ ∀ k < n, excAt x k w ∈ A k}
  have hE : MeasurableSet E := by
    refine MeasurableSet.inter (measurable_hitTimeIter hx n (measurableSet_singleton (t : ℕ∞))) ?_
    have h : {w | ∀ k < n, excAt x k w ∈ A k} = ⋂ k ∈ Set.Iio n, excAt x k ⁻¹' A k := by
      ext w; simp
    change MeasurableSet {w | ∀ k < n, excAt x k w ∈ A k}
    rw [h]
    exact MeasurableSet.biInter (Set.to_countable _) fun k _ ↦ measurable_excAt hx k (hA k)
  let g : (Set.Iic t → S) → ℕ → S := fun v j ↦ v ⟨min j t, Set.mem_Iic.2 (min_le_right j t)⟩
  have hg : Measurable g := Measurable.of_eval fun j ↦ measurable_pi_apply _
  refine ⟨g ⁻¹' E, hg hE, ?_⟩
  have key {w w' : ℕ → S} (h : ∀ j ≤ t, w' j = w j) (hw : w ∈ E) : w' ∈ E :=
    ⟨hitTimeIter_congr h hw.1, fun k hk ↦ by rw [excAt_congr h hw.1 hk]; exact hw.2 k hk⟩
  ext w
  have h (j : ℕ) (hj : j ≤ t) : g (Preorder.restrictLe (π := fun _ : ℕ ↦ S) t w) j = w j := by
    change w (min j t) = w j
    rw [min_eq_left hj]
  exact ⟨key fun j hj ↦ (h j hj).symm, key h⟩

end Measurability

/-! ### The excursion law -/

section Law

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- The excursion law is a probability measure. Its paths start from `x`, and they stay at `x` after
their return. -/
theorem isProbabilityMeasure_excursionLaw {x : S} (hx : MeasurableSet {x}) :
    IsProbabilityMeasure (κ.excursionLaw x) ∧
      ∀ᵐ w ∂κ.excursionLaw x, w 0 = x ∧ firstExcursion x w = w := by
  have hm := measurable_firstExcursion hx
  refine ⟨?_, ?_⟩
  · rw [Kernel.excursionLaw]
    infer_instance
  have h0 : MeasurableSet {w : ℕ → S | w 0 = x} :=
    (measurable_pi_apply (X := fun _ : ℕ ↦ S) 0) hx
  have h1 : MeasurableSet {w : ℕ → S | firstExcursion x w = w} := by
    simp only [firstExcursion_eq_self_iff, Set.ofPred_forall]
    refine MeasurableSet.iInter fun n ↦ ?_
    have he : {w : ℕ → S | hitTime x w < n → w n = x} =
        (hitTime x ⁻¹' Set.Iio (n : ℕ∞))ᶜ ∪ (fun w ↦ w n) ⁻¹' {x} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iio,
        Set.mem_singleton_iff]
      tauto
    exact he ▸ (measurable_hitTime hx MeasurableSet.of_discrete).compl.union
      (measurable_pi_apply n hx)
  rw [Kernel.excursionLaw]
  refine (ae_map_iff hm.aemeasurable (h0.inter h1)).2 ?_
  have h2 : ∀ᵐ w ∂κ.pathKernel x, w 0 = x := by
    have h3 : (κ.pathKernel x).map (fun w ↦ w 0) = Measure.dirac x :=
      (isPathLaw_pathKernel κ x).map_bot
    have h4 : ∀ᵐ y ∂(κ.pathKernel x).map (fun w ↦ w 0), y = x := by
      rw [h3]
      exact (ae_dirac_iff hx).2 rfl
    exact ae_of_ae_map (measurable_pi_apply 0).aemeasurable h4
  filter_upwards [h2] with w hw
  refine ⟨((firstExcursion_apply x w).1 0 (by simp)).trans hw,
    (firstExcursion_eq_self_iff x _).2 fun n hn ↦ ?_⟩
  rw [(firstExcursion_apply x w).2.2] at hn
  exact (firstExcursion_apply x w).2.1 n hn

/-- The Markov property at a fixed time `t`, on an event of the past where the path is at `x` at
time `t`. -/
private theorem measure_inter_shiftPath {Q : Measure (ℕ → S)} [IsProbabilityMeasure Q]
    (hQ : HasTransitionKernels (fun t (w : ℕ → S) ↦ w t) Filtration.piLE (fun s t ↦ κ ^ (t - s)) Q)
    {x : S} {t : ℕ} {E : Set (ℕ → S)}
    (hE : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) t] E) (hEx : ∀ w ∈ E, w t = x)
    {B : Set (ℕ → S)} (hB : MeasurableSet B) :
    Q (E ∩ shiftPath t ⁻¹' B) = Q E * κ.pathKernel x B := by
  have hτ := isStoppingTime_const (Filtration.piLE (X := fun _ : ℕ ↦ S)) t
  have hcount : (Set.range fun _ : ℕ → S ↦ (t : WithTop ℕ)).Countable :=
    (Set.countable_singleton _).mono Set.range_const_subset
  have h := (hasStrongMarkovAt_const_iff t).1 (hasStrongMarkovAt_of_countable_range
    (μ := fun n ↦ κ ^ n) hQ (isPathLaw_pathKernel κ) hτ hcount) B hB
  have hle : hτ.ambientSpace ≤ MeasurableSpace.pi := fun _ hA ↦ hA.1
  have hEm : MeasurableSet E := Filtration.piLE.le t _ hE
  have hE' : MeasurableSet[hτ.ambientSpace] E := by
    refine ⟨hEm, fun i ↦ ?_⟩
    by_cases hti : t ≤ i
    · have he : E ∩ {_w : ℕ → S | (t : WithTop ℕ) ≤ i} = E :=
        Set.inter_eq_left.2 fun _ _ ↦ WithTop.coe_le_coe.2 hti
      exact (congrArg (MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) i]) he).mpr
        (Filtration.piLE.mono hti _ hE)
    · have he : E ∩ {_w : ℕ → S | (t : WithTop ℕ) ≤ i} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hw ↦ hti (WithTop.coe_le_coe.1 hw.2)
      exact (congrArg (MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) i]) he).mpr
        (@MeasurableSet.empty _ (Filtration.piLE (X := fun _ : ℕ ↦ S) i))
  have hS : MeasurableSet (shiftPath t ⁻¹' B) := measurable_shiftPath t hB
  have h1 := setIntegral_condExp hle (μ := Q) (integrable_indicator_one (P := Q) hS) hE'
  have h2 : ∫ w in E, (Q⟦shiftPath t ⁻¹' B | hτ.ambientSpace⟧) w ∂Q =
      ∫ _ in E, (κ.pathKernel x).real B ∂Q :=
    setIntegral_congr_ae hEm (h.mono fun w hw hwE ↦ hw.trans
      (congrArg (fun y ↦ (κ.pathKernel y).real B) (hEx w hwE)))
  have h3 := h2.symm.trans h1
  rw [setIntegral_const, setIntegral_indicator hS] at h3
  simp only [setIntegral_const, smul_eq_mul, mul_one] at h3
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
  exact h3.symm

end Law

/-! ### The joint law of the excursions -/

section Joint

variable {S : Type*} [MeasurableSpace S]

open scoped Classical in
/-- The conditional probability, given the path `w`, that the `k`-th excursion is in `A k`, when the
excursions which start at time `∞` are drawn from `ν`. -/
private noncomputable def excFactor (ν : Measure (ℕ → S)) (x : S) (A : ℕ → Set (ℕ → S)) (k : ℕ)
    (w : ℕ → S) : ℝ≥0∞ :=
  if hitTimeIter x k w = ⊤ then ν (A k) else (A k).indicator 1 (excAt x k w)

/-- Two integrals are equal if they are equal on each event `{τ = c}`. -/
private theorem lintegral_eq_of_fibers {α : Type*} [MeasurableSpace α] {μ : Measure α} {τ : α → ℕ∞}
    (hτ : Measurable τ) {f g : α → ℝ≥0∞}
    (h : ∀ c, ∫⁻ a in τ ⁻¹' {c}, f a ∂μ = ∫⁻ a in τ ⁻¹' {c}, g a ∂μ) :
    ∫⁻ a, f a ∂μ = ∫⁻ a, g a ∂μ := by
  have huniv : (⋃ c, τ ⁻¹' {c}) = Set.univ := by ext; simp
  have hm (c : ℕ∞) : MeasurableSet (τ ⁻¹' {c}) := hτ (measurableSet_singleton c)
  have hd : Pairwise (Function.onFun Disjoint fun c ↦ τ ⁻¹' {c}) := fun c d hcd ↦
    Disjoint.preimage τ (Set.disjoint_singleton.2 hcd)
  rw [← setLIntegral_univ f, ← setLIntegral_univ g, ← huniv, lintegral_iUnion hm hd,
    lintegral_iUnion hm hd]
  exact tsum_congr h

/-- Given the first `n ≥ 1` excursions, the next one has the excursion law. -/
private theorem lintegral_prod_excFactor_succ (κ : Kernel S S) [IsMarkovKernel κ]
    {Q : Measure (ℕ → S)} [IsProbabilityMeasure Q]
    (hQ : HasTransitionKernels (fun t (w : ℕ → S) ↦ w t) Filtration.piLE (fun s t ↦ κ ^ (t - s)) Q)
    {x : S} (hx : MeasurableSet {x}) {A : ℕ → Set (ℕ → S)} (hA : ∀ k, MeasurableSet (A k)) {n : ℕ}
    (hn : 1 ≤ n) :
    ∫⁻ w, ∏ k ∈ Finset.range (n + 1), excFactor (κ.excursionLaw x) x A k w ∂Q =
      κ.excursionLaw x (A n) *
        ∫⁻ w, ∏ k ∈ Finset.range n, excFactor (κ.excursionLaw x) x A k w ∂Q := by
  have := (isProbabilityMeasure_excursionLaw κ hx).1
  have hτ := measurable_hitTimeIter hx n
  rw [← lintegral_const_mul' _ _ (measure_ne_top _ _)]
  refine lintegral_eq_of_fibers hτ fun c ↦ ?_
  have hF : MeasurableSet (hitTimeIter x n ⁻¹' {c}) := hτ (measurableSet_singleton c)
  induction c using ENat.recTopCoe with
  | top =>
    refine setLIntegral_congr_fun hF fun w hw ↦ ?_
    have hw' : hitTimeIter x n w = ⊤ := hw
    simp only [Finset.prod_range_succ]
    rw [mul_comm]
    congr 1
    rw [excFactor, ite_eq_left hw']
  | coe t =>
    let E : Set (ℕ → S) := {w | hitTimeIter x n w = t ∧ ∀ k < n, excAt x k w ∈ A k}
    let B : Set (ℕ → S) := firstExcursion x ⁻¹' A n
    have hE : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) t] E := measurableSet_past hx n t hA
    have hEm : MeasurableSet E := Filtration.piLE.le t _ hE
    have hB : MeasurableSet B := measurable_firstExcursion hx (hA n)
    have hEF : E ⊆ hitTimeIter x n ⁻¹' {(t : ℕ∞)} := fun w hw ↦ hw.1
    have hEx (w : ℕ → S) (hw : w ∈ E) : w t = x := by
      have h := (hitTimeIter_eq_coe_iff x n w t).1 hw.1
      refine h.1.resolve_left fun h0 ↦ ?_
      have h1 := h.2
      rw [h0, visitCount] at h1
      omega
    have hprod (w : ℕ → S) (hw : hitTimeIter x n w = t) :
        ∏ k ∈ Finset.range n, excFactor (κ.excursionLaw x) x A k w = E.indicator 1 w := by
      have hfac (k : ℕ) (hk : k < n) :
          excFactor (κ.excursionLaw x) x A k w = (A k).indicator 1 (excAt x k w) := by
        rw [excFactor, ite_eq_right]
        intro h
        have h1 : hitTimeIter x k w ≤ hitTimeIter x n w := monotone_hitTimeIter x w hk.le
        rw [h, hw] at h1
        exact absurd h1 (by simp)
      by_cases hwE : w ∈ E
      · rw [Set.indicator_of_mem hwE]
        refine Finset.prod_eq_one fun k hk ↦ ?_
        rw [hfac k (Finset.mem_range.1 hk), Set.indicator_of_mem (hwE.2 k (Finset.mem_range.1 hk))]
        rfl
      · rw [Set.indicator_of_notMem hwE]
        have h : ∃ k < n, excAt x k w ∉ A k := by
          by_contra! h
          exact hwE ⟨hw, h⟩
        obtain ⟨k, hk, hkA⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_range.2 hk)
          (by rw [hfac k hk, Set.indicator_of_notMem hkA])
    have hL : Set.EqOn (fun w ↦ ∏ k ∈ Finset.range (n + 1), excFactor (κ.excursionLaw x) x A k w)
        ((E ∩ shiftPath t ⁻¹' B).indicator 1) (hitTimeIter x n ⁻¹' {(t : ℕ∞)}) := by
      intro w hw
      have hw' : hitTimeIter x n w = t := hw
      have hlast : excFactor (κ.excursionLaw x) x A n w =
          (shiftPath t ⁻¹' B).indicator 1 w := by
        rw [excFactor, ite_eq_right (by rw [hw']; exact ENat.natCast_ne_top t), excAt, hw',
          ENat.toNat_natCast]
        rfl
      simp only [Finset.prod_range_succ]
      rw [hprod w hw', hlast, Set.inter_indicator_one]
      rfl
    have hR : Set.EqOn (fun w ↦ κ.excursionLaw x (A n) *
          ∏ k ∈ Finset.range n, excFactor (κ.excursionLaw x) x A k w)
        (fun w ↦ κ.excursionLaw x (A n) * E.indicator 1 w) (hitTimeIter x n ⁻¹' {(t : ℕ∞)}) := by
      intro w hw
      simp only [hprod w hw]
    rw [setLIntegral_congr_fun hF hL, setLIntegral_congr_fun hF hR,
      lintegral_const_mul' _ _ (measure_ne_top _ _), lintegral_indicator_one hEm,
      lintegral_indicator_one (hEm.inter (measurable_shiftPath t hB)), Measure.restrict_apply hEm,
      Measure.restrict_apply (hEm.inter (measurable_shiftPath t hB)), Set.inter_eq_left.2 hEF,
      Set.inter_eq_left.2 (Set.inter_subset_left.trans hEF), measure_inter_shiftPath κ hQ hE hEx hB,
      Kernel.excursionLaw, Measure.map_apply (measurable_firstExcursion hx) (hA n), mul_comm]

/-- For a fixed path, the replaced excursions are independent with the law `ν`. -/
private theorem infinitePi_excSeq (ν : Measure (ℕ → S)) [IsProbabilityMeasure ν] (x : S)
    {A : ℕ → Set (ℕ → S)} (hA : ∀ k, MeasurableSet (A k)) (w : ℕ → S) (n : ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ ν) {z | ∀ k < n, excSeq x w z k ∈ A k} =
      ∏ k ∈ Finset.range n, excFactor ν x A k w := by
  classical
  let A' : ℕ → Set (ℕ → S) := fun k ↦
    if hitTimeIter x k w = ⊤ then A k else if excAt x k w ∈ A k then Set.univ else ∅
  have hA' (k : ℕ) : MeasurableSet (A' k) := by
    simp only [A']
    split_ifs
    exacts [hA k, MeasurableSet.univ, MeasurableSet.empty]
  have hset : {z | ∀ k < n, excSeq x w z k ∈ A k} = Set.pi (Finset.range n) A' := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    refine forall₂_congr fun k _ ↦ ?_
    simp only [A', excSeq]
    split_ifs with h1 h2 <;> simp [*]
  rw [hset, Measure.infinitePi_pi _ fun k _ ↦ hA' k]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp only [A', excFactor]
  split_ifs with h1 h2 <;> simp [*]

private theorem measurable_excSeq {Ω : Type*} [MeasurableSpace Ω] {x : S} (hx : MeasurableSet {x})
    {W : Ω → ℕ → S} (hW : Measurable W) {Z : Ω → ℕ → ℕ → S} (hZ : Measurable Z) (n : ℕ) :
    Measurable fun ω ↦ excSeq x (W ω) (Z ω) n := by
  classical
  unfold excSeq
  exact Measurable.ite ((measurable_hitTimeIter hx n).comp hW (measurableSet_singleton ⊤))
    ((measurable_pi_apply n).comp hZ) ((measurable_excAt hx n).comp hW)

private theorem measurableSet_forall_lt {β : Type*} [MeasurableSpace β] {A : ℕ → Set (ℕ → S)}
    (hA : ∀ k, MeasurableSet (A k)) (n : ℕ) {V : ℕ → β → ℕ → S} (hV : ∀ k, Measurable (V k)) :
    MeasurableSet {b | ∀ k < n, V k b ∈ A k} := by
  have h : {b | ∀ k < n, V k b ∈ A k} = ⋂ k ∈ Set.Iio n, V k ⁻¹' A k := by ext b; simp
  rw [h]
  exact MeasurableSet.biInter (Set.to_countable _) fun k _ ↦ hV k (hA k)

end Joint

/-! ### 11.19 -/

/-- [kallenberg2021], Lemma 11.19: let `X` be a time-homogeneous Markov process on `ℕ` in a Borel
space, with one-step kernel `κ`, and fix a state `x`. On an extension of the probability space there
are independent random paths `Y 0, Y 1, …` in `S`, with the excursion law `ν_x` for all but `Y 0`,
such that almost surely `X` is given by (16) and (17): with
`τ_n = ∑_{k < n} inf {t > 0 ; Y k t = x}`, one has `X t = Y n (t - τ_n)` for `τ_n ≤ t < τ_{n+1}`.
Moreover `Y 0` can be taken to be `X` stopped at its first visit to `x` after time `0`. -/
theorem exists_indep_excursions {Ω : Type u} {S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S] {κ : Kernel S S}
    [IsMarkovKernel κ] {X : ℕ → Ω → S} {𝓕 : Filtration ℕ m}
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ κ ^ (t - s)) P) (x : S) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → ℕ → S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (∀ n, Measurable (Y n)) ∧ iIndepFun Y P' ∧ (∀ n, 1 ≤ n → P'.map (Y n) = κ.excursionLaw x) ∧
        (∀ᵐ ω ∂P', ∀ n s t : ℕ, excursionStart x (fun k ↦ Y k ω) n = s → s ≤ t →
          (t : ℕ∞) < excursionStart x (fun k ↦ Y k ω) (n + 1) → X t (π ω) = Y n ω (t - s)) ∧
        ∀ᵐ ω ∂P', Y 0 ω = firstExcursion x fun t ↦ X t (π ω) := by
  have hx : MeasurableSet {x} := measurableSet_singleton x
  have : Nonempty S := ⟨x⟩
  have hν := (isProbabilityMeasure_excursionLaw κ hx).1
  have hXm (t : ℕ) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  have hW : Measurable fun ω t ↦ X t ω := Measurable.of_eval hXm
  have hQ := isPathLaw_map hX
  have hQp := hQ.isProbabilityMeasure
  obtain ⟨f, hf, hfν⟩ :=
    (Measure.infinitePi fun _ : ℕ ↦ κ.excursionLaw x).exists_measurable_map_eq
  let P' : Measure (Ω × I) := P.prod volume
  let Y : ℕ → Ω × I → ℕ → S := fun n ω ↦ excSeq x (fun t ↦ X t ω.1) (f ω.2) n
  have hY (n : ℕ) : Measurable (Y n) :=
    measurable_excSeq hx (hW.comp measurable_fst) (hf.comp measurable_snd) n
  -- the joint law of the first `n` paths
  have hjoint (A : ℕ → Set (ℕ → S)) (hA : ∀ k, MeasurableSet (A k)) (n : ℕ) :
      P' {ω | ∀ k < n, Y k ω ∈ A k} = ∫⁻ w, ∏ k ∈ Finset.range n,
        excFactor (κ.excursionLaw x) x A k w ∂P.map fun ω t ↦ X t ω := by
    have hfac (w : ℕ → S) : ∏ k ∈ Finset.range n, excFactor (κ.excursionLaw x) x A k w =
        volume {u : I | ∀ k < n, excSeq x w (f u) k ∈ A k} := by
      rw [← infinitePi_excSeq _ x hA w n, ← hfν]
      exact Measure.map_apply hf (measurableSet_forall_lt hA n
        fun k ↦ measurable_excSeq hx measurable_const measurable_id k)
    have hmeas : Measurable fun w : ℕ → S ↦
        volume {u : I | ∀ k < n, excSeq x w (f u) k ∈ A k} :=
      measurable_measure_prodMk_left (ν := (volume : Measure I))
        (s := {p : (ℕ → S) × I | ∀ k < n, excSeq x p.1 (f p.2) k ∈ A k})
        (measurableSet_forall_lt hA n
          fun k ↦ measurable_excSeq hx measurable_fst (hf.comp measurable_snd) k)
    simp only [hfac]
    rw [lintegral_map hmeas hW, Measure.prod_apply (measurableSet_forall_lt hA n hY)]
    rfl
  have hstep (A : ℕ → Set (ℕ → S)) (hA : ∀ k, MeasurableSet (A k)) (n : ℕ) (hn : 1 ≤ n) :
      P' {ω | ∀ k < n + 1, Y k ω ∈ A k} =
        κ.excursionLaw x (A n) * P' {ω | ∀ k < n, Y k ω ∈ A k} := by
    rw [hjoint A hA, hjoint A hA, lintegral_prod_excFactor_succ κ hQ.hasTransitionKernels hx hA hn]
  have hlaw (n : ℕ) (hn : 1 ≤ n) {B : Set (ℕ → S)} (hB : MeasurableSet B) :
      P' (Y n ⁻¹' B) = κ.excursionLaw x B := by
    classical
    have h := hstep (fun k ↦ if k = n then B else Set.univ)
      (fun k ↦ by split_ifs; exacts [hB, MeasurableSet.univ]) n hn
    have h1 : {ω | ∀ k < n + 1, Y k ω ∈ if k = n then B else Set.univ} = Y n ⁻¹' B := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      refine ⟨fun h ↦ by simpa using h n (by omega), fun h k _ ↦ ?_⟩
      split_ifs with hk
      exacts [hk ▸ h, Set.mem_univ _]
    have h2 : {ω | ∀ k < n, Y k ω ∈ if k = n then B else Set.univ} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω k hk ↦ ?_
      rw [ite_eq_right hk.ne]
      exact Set.mem_univ _
    rwa [h1, h2, measure_univ, mul_one, ite_eq_left rfl] at h
  have hprod (A : ℕ → Set (ℕ → S)) (hA : ∀ k, MeasurableSet (A k)) (n : ℕ) :
      P' {ω | ∀ k < n, Y k ω ∈ A k} = ∏ k ∈ Finset.range n, P' (Y k ⁻¹' A k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [zero_add, Nat.lt_one_iff, forall_eq, Finset.prod_range_one]
        rfl
      · rw [hstep A hA n hn, ih, Finset.prod_range_succ, hlaw n hn (hA n), mul_comm]
  have hae (ω : Ω × I) := eq_excSeq x (fun t ↦ X t ω.1) (f ω.2)
  refine ⟨Ω × I, inferInstance, P', Prod.fst, Y, inferInstance, measurePreserving_fst,
    Prod.fst_surjective, hY, ?_, fun n hn ↦ ?_, ae_of_all _ hae,
    ae_of_all _ fun ω ↦ excSeq_zero x _ _⟩
  · classical
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun s A hA ↦ ?_
    obtain ⟨n, hn⟩ : ∃ n, s ⊆ Finset.range n := s.exists_nat_subset_range
    have h := hprod (fun k ↦ if k ∈ s then A k else Set.univ)
      (fun k ↦ by split_ifs with hk; exacts [hA k hk, MeasurableSet.univ]) n
    have h1 : {ω | ∀ k < n, Y k ω ∈ if k ∈ s then A k else Set.univ} = ⋂ k ∈ s, Y k ⁻¹' A k := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
      refine ⟨fun h k hk ↦ ?_, fun h k _ ↦ ?_⟩
      · have h2 := h k (Finset.mem_range.1 (hn hk))
        rwa [ite_eq_left hk] at h2
      · split_ifs with hk
        exacts [h k hk, Set.mem_univ _]
    rw [← h1, h, ← Finset.prod_subset hn fun k _ hk ↦ by
      rw [ite_eq_right hk, Set.preimage_univ, measure_univ]]
    exact Finset.prod_congr rfl fun k hk ↦ by rw [ite_eq_left hk]
  · exact Measure.ext fun B hB ↦ by rw [Measure.map_apply (hY n) hB, hlaw n hn hB]

end Kallenberg.Internal.Markov
