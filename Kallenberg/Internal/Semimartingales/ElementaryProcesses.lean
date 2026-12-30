/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.StepProcessChecks

/-! # The class of elementary processes

A process of the class `𝓔` is a finite sum of processes `1_{(c, ∞)} ξ` with deterministic times `c`
and `ξ` measurable for `𝓕 c`. So the class is closed under sums and multiples; it contains the zero
process and the constants on `(0, ∞)`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

private lemma ambientSpace_congr {σ τ : Ω → WithTop ℝ≥0} (h : σ = τ)
    (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    hσ.ambientSpace = hτ.ambientSpace := by
  subst h
  rfl

private theorem constStoppingTime (a : WithTop ℝ≥0) :
    IsStoppingTime 𝓕 (fun _ : Ω => a) := by
  cases a with
  | top =>
      intro t
      have hset : {ω : Ω | (⊤ : WithTop ℝ≥0) ≤ ((t : ℝ≥0) : WithTop ℝ≥0)} = ∅ := by
        ext ω
        exact iff_false_intro (not_le.mpr (WithTop.coe_lt_top t))
      rw [hset]
      exact @MeasurableSet.empty Ω (𝓕 t)
  | coe c =>
      exact isStoppingTime_const 𝓕 c

private lemma sum_fin_sub_eq_sum_fin (n : ℕ) (η : Fin n → ℝ) (f : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, η k * (f k.castSucc - f k.succ) =
      ∑ j : Fin (n + 1), f j * ((if h : j.val < n then η ⟨j.val, h⟩ else 0) -
        (if h : 0 < j.val then η ⟨j.val - 1, by omega⟩ else 0)) := by
  have hsplit : (∑ j : Fin (n + 1), f j * ((if h : j.val < n then η ⟨j.val, h⟩ else 0) -
        (if h : 0 < j.val then η ⟨j.val - 1, by omega⟩ else 0))) =
      (∑ j : Fin (n + 1), f j * (if h : j.val < n then η ⟨j.val, h⟩ else 0)) -
      (∑ j : Fin (n + 1), f j * (if h : 0 < j.val then η ⟨j.val - 1, by omega⟩ else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsplit]
  have h1 : (∑ j : Fin (n + 1), f j * (if h : j.val < n then η ⟨j.val, h⟩ else 0)) =
      ∑ k : Fin n, f k.castSucc * η k := by
    rw [Fin.sum_univ_castSucc]
    simp
  have h2 : (∑ j : Fin (n + 1), f j * (if h : 0 < j.val then η ⟨j.val - 1, by omega⟩ else 0)) =
      ∑ k : Fin n, f k.succ * η k := by
    rw [Fin.sum_univ_succ]
    simp
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma exists_sum_indicator_of_isElementary (W : StepProcess 𝓕)
    (hW : W.IsElementary) :
    ∃ (a : Fin (W.length + 1) → WithTop ℝ≥0) (ζ : Fin (W.length + 1) → Ω → ℝ),
      (∀ j, Measurable[(constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) (a j)).ambientSpace] (ζ j)) ∧
      ∀ (t : ℝ≥0) (ω : Ω),
        W.toProcess t ω = ∑ j : Fin (W.length + 1),
          if a j < (t : WithTop ℝ≥0) then ζ j ω else 0 := by
  classical
  let n := W.length
  let a : Fin (n + 1) → WithTop ℝ≥0 := fun j => (hW.exists_time_eq j).choose
  have ha : ∀ j ω, W.time j ω = a j := fun j ω => (hW.exists_time_eq j).choose_spec ω
  let ζ : Fin (n + 1) → Ω → ℝ := fun j ω =>
    (if h : j.val < n then W.coeff ⟨j.val, h⟩ ω else 0) -
      (if h : 0 < j.val then W.coeff ⟨j.val - 1, by omega⟩ ω else 0)
  have hζ_meas_W : ∀ j : Fin (n + 1),
      Measurable[(W.isStoppingTime j).ambientSpace] (ζ j) := by
    intro j
    have hcoeff_le : ∀ (k : Fin n), k.castSucc ≤ j →
        Measurable[(W.isStoppingTime j).ambientSpace] (W.coeff k) := by
      intro k hk
      have hle : ∀ ω, W.time k.castSucc ω ≤ W.time j ω := fun ω => W.mono ω hk
      exact (W.measurable_coeff k).mono
        (Kallenberg.Internal.Martingale.ambientSpace_mono (W.isStoppingTime k.castSucc) (W.isStoppingTime j) hle) le_rfl
    have h1 : Measurable[(W.isStoppingTime j).ambientSpace]
        (fun ω => if h : j.val < n then W.coeff ⟨j.val, h⟩ ω else 0) := by
      by_cases h : j.val < n
      · have hm := hcoeff_le ⟨j.val, h⟩ (by simp)
        simpa only [h, dite_true] using hm
      · have hm : Measurable[(W.isStoppingTime j).ambientSpace] (fun _ : Ω => (0 : ℝ)) := measurable_const
        simpa only [h, dite_false] using hm
    have h2 : Measurable[(W.isStoppingTime j).ambientSpace]
        (fun ω => if h : 0 < j.val then W.coeff ⟨j.val - 1, by omega⟩ ω else 0) := by
      by_cases h : 0 < j.val
      · have hk : (⟨j.val - 1, by omega⟩ : Fin n).castSucc ≤ j := by
          simp [Fin.le_def]
        have hm := hcoeff_le ⟨j.val - 1, by omega⟩ hk
        simpa only [h, dite_true] using hm
      · have hm : Measurable[(W.isStoppingTime j).ambientSpace] (fun _ : Ω => (0 : ℝ)) := measurable_const
        simpa only [h, dite_false] using hm
    exact h1.sub h2
  have hζ_meas : ∀ j, Measurable[(constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) (a j)).ambientSpace] (ζ j) := by
    intro j
    have htxt : W.time j = fun _ : Ω => a j := funext (ha j)
    have hamb := ambientSpace_congr htxt (W.isStoppingTime j)
      (constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) (a j))
    exact (hζ_meas_W j).mono hamb.le le_rfl
  refine ⟨a, ζ, hζ_meas, fun t ω => ?_⟩
  rw [Kallenberg.Internal.StochasticCalculus.toProcess_eq_sum_sub W t ω]
  let f : Fin (n + 1) → ℝ := fun j =>
    {ω | a j < (t : WithTop ℝ≥0)}.indicator (fun _ => (1 : ℝ)) ω
  have hf_eq : ∀ j, f j = if a j < (t : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
    intro j
    by_cases h : a j < (t : WithTop ℝ≥0)
    · change {ω | a j < (t : WithTop ℝ≥0)}.indicator (fun _ : Ω => (1 : ℝ)) ω =
        if a j < (t : WithTop ℝ≥0) then (1 : ℝ) else 0
      rw [Set.indicator_of_mem (show ω ∈ {ω | a j < (t : WithTop ℝ≥0)} from h), ite_eq_left h]
    · change {ω | a j < (t : WithTop ℝ≥0)}.indicator (fun _ : Ω => (1 : ℝ)) ω =
        if a j < (t : WithTop ℝ≥0) then (1 : ℝ) else 0
      rw [Set.indicator_of_notMem (show ω ∉ {ω | a j < (t : WithTop ℝ≥0)} from h), ite_eq_right h]
  have hsub : ∀ k : Fin n,
      W.coeff k ω * ((if W.time k.castSucc ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) -
        (if W.time k.succ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0)) =
      W.coeff k ω * (f k.castSucc - f k.succ) := by
    intro k
    have hc : W.time k.castSucc ω = a k.castSucc := ha k.castSucc ω
    have hs : W.time k.succ ω = a k.succ := ha k.succ ω
    simp only [hc, hs, hf_eq]
  simp only [hsub]
  have h := sum_fin_sub_eq_sum_fin n (fun k => W.coeff k ω) f
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : a j < (t : WithTop ℝ≥0)
  · rw [hf_eq j, ite_eq_left hlt, ite_eq_left hlt, one_mul]
  · rw [hf_eq j, ite_eq_right hlt, ite_eq_right hlt, zero_mul]

private lemma sum_Iic_mul_sub_castSucc {n : ℕ} (c : Fin n → ℝ) (a : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (∑ j ≤ k, c j) * (a k.castSucc - a k.succ) =
      ∑ j : Fin n, c j * (a j.castSucc - a (Fin.last n)) := by
  revert c a
  induction n with
  | zero =>
      intro c a
      simp
  | succ m ih =>
      intro c a
      rw [Fin.sum_univ_castSucc (f := fun k : Fin (m + 1) =>
        (∑ j ≤ k, c j) * (a k.castSucc - a k.succ))]
      set c' : Fin m → ℝ := fun j => c j.castSucc
      set a' : Fin (m + 1) → ℝ := fun i => a i.castSucc
      have h1 : (∑ k : Fin m,
          (∑ j ≤ k.castSucc, c j) * (a k.castSucc.castSucc - a k.castSucc.succ)) =
          ∑ k : Fin m, (∑ j ≤ k, c' j) * (a' k.castSucc - a' k.succ) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hIic : (∑ j ≤ k.castSucc, c j) = ∑ j ≤ k, c' j := by
          simpa [c'] using Fin.sum_Iic_castSucc c k
        have hdiff : a k.castSucc.castSucc - a k.castSucc.succ = a' k.castSucc - a' k.succ := by
          simp only [a']
          rw [Fin.succ_castSucc]
        rw [hIic, hdiff]
      rw [h1, ih c' a']
      rw [Fin.sum_univ_castSucc (f := fun j : Fin (m + 1) =>
        c j * (a j.castSucc - a (Fin.last (m + 1))))]
      have hIic_last : Finset.Iic (Fin.last m) = Finset.univ := by
        ext i
        simp [Fin.le_last]
      have hsplit : (∑ j ≤ Fin.last m, c j) = (∑ k : Fin m, c' k) + c (Fin.last m) := by
        rw [hIic_last]
        simpa [c'] using Fin.sum_univ_castSucc c
      rw [hsplit]
      have hlast : (Fin.last m).succ = Fin.last (m + 1) := Fin.succ_last m
      simp only [a', c', hlast]
      have hsum : (∑ k : Fin m, c k.castSucc * (a k.castSucc.castSucc - a (Fin.last m).castSucc)) +
          (∑ k : Fin m, c k.castSucc) * (a (Fin.last m).castSucc - a (Fin.last (m + 1))) =
          ∑ k : Fin m, c k.castSucc * (a k.castSucc.castSucc - a (Fin.last (m + 1))) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      calc
        ∑ k : Fin m, c k.castSucc * (a k.castSucc.castSucc - a (Fin.last m).castSucc) +
            (∑ k : Fin m, c k.castSucc + c (Fin.last m)) *
              (a (Fin.last m).castSucc - a (Fin.last (m + 1))) =
            (∑ k : Fin m, c k.castSucc * (a k.castSucc.castSucc - a (Fin.last m).castSucc) +
              (∑ k : Fin m, c k.castSucc) *
                (a (Fin.last m).castSucc - a (Fin.last (m + 1)))) +
              c (Fin.last m) * (a (Fin.last m).castSucc - a (Fin.last (m + 1))) := by ring
        _ = ∑ k : Fin m, c k.castSucc * (a k.castSucc.castSucc - a (Fin.last (m + 1))) +
              c (Fin.last m) * (a (Fin.last m).castSucc - a (Fin.last (m + 1))) := by rw [hsum]

private lemma exists_stepProcess_of_finset_sum
    (s : Finset (WithTop ℝ≥0)) (ξ : WithTop ℝ≥0 → Ω → ℝ)
    (hξ : ∀ c ∈ s,
      Measurable[(constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) c).ambientSpace] (ξ c)) :
    ∃ V : StepProcess 𝓕,
      (∀ i, ∃ a : WithTop ℝ≥0, ∀ ω, V.time i ω = a) ∧
      ∀ (t : ℝ≥0) (ω : Ω),
        V.toProcess t ω = ∑ c ∈ s, if c < (t : WithTop ℝ≥0) then ξ c ω else 0 := by
  classical
  let e : Fin s.card ↪o WithTop ℝ≥0 := s.orderEmbOfFin rfl
  let τ : Fin s.card → Ω → WithTop ℝ≥0 := fun k _ => e k
  let time : Fin (s.card + 1) → Ω → WithTop ℝ≥0 := Fin.snoc τ (fun _ => ⊤)
  have htime_cast : ∀ k : Fin s.card, time k.castSucc = τ k := fun k => Fin.snoc_castSucc _ _ _
  have htime_last : time (Fin.last s.card) = fun _ : Ω => ⊤ := Fin.snoc_last _ _
  have htime_stop : ∀ i : Fin (s.card + 1), IsStoppingTime 𝓕 (time i) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
        rw [htime_last]
        exact constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) (⊤ : WithTop ℝ≥0)
    | cast k =>
        rw [htime_cast k]
        exact constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) (e k)
  have htime_mono : ∀ ω, Monotone fun i : Fin (s.card + 1) => time i ω := by
    intro ω i j hij
    induction i using Fin.lastCases with
    | last =>
        have hj : j = Fin.last s.card := le_antisymm (Fin.le_last j) hij
        subst hj
        simp [time]
    | cast a =>
        induction j using Fin.lastCases with
        | last =>
            simp [time]
        | cast b =>
            have hab : a ≤ b := Fin.castSucc_le_castSucc_iff.mp hij
            simp [time, τ, e.monotone hab]
  let coeff : Fin s.card → Ω → ℝ := fun k ω => ∑ j ≤ k, ξ (e j) ω
  have hcoeff_meas : ∀ k : Fin s.card, Measurable[(htime_stop k.castSucc).ambientSpace] (coeff k) := by
    intro k
    have hterm : ∀ j ∈ Finset.Iic k,
        Measurable[(htime_stop k.castSucc).ambientSpace] (ξ (e j)) := by
      intro j hj
      have hjk : j ≤ k := Finset.mem_Iic.mp hj
      have hmem : e j ∈ s := Finset.orderEmbOfFin_mem s rfl j
      have hξj := hξ (e j) hmem
      have htime_cast_k : time k.castSucc = fun _ : Ω => e k := by
        simp [time, τ]
      have hamb : (htime_stop k.castSucc).ambientSpace =
          (constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) (e k)).ambientSpace :=
        ambientSpace_congr htime_cast_k (htime_stop k.castSucc)
          (constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) (e k))
      rw [hamb]
      have hle : (constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) (e j)).ambientSpace ≤
          (constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) (e k)).ambientSpace := by
        refine Kallenberg.Internal.Martingale.ambientSpace_mono _ _ fun _ => ?_
        exact e.monotone hjk
      exact hξj.mono hle le_rfl
    exact Finset.measurable_sum _ fun j hj => hterm j hj
  let V : StepProcess 𝓕 :=
    { length := s.card
      time := time
      coeff := coeff
      isStoppingTime := htime_stop
      mono := htime_mono
      measurable_coeff := hcoeff_meas }
  refine ⟨V, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last =>
        refine ⟨⊤, fun ω => ?_⟩
        simp [V, time, Fin.snoc_last]
    | cast k =>
        refine ⟨e k, fun ω => ?_⟩
        simp [V, time, τ, Fin.snoc_castSucc]
  · intro t ω
    rw [Kallenberg.Internal.StochasticCalculus.toProcess_eq_sum_sub V t ω]
    let aF : Fin (s.card + 1) → ℝ := fun i => if time i ω < (t : WithTop ℝ≥0) then 1 else 0
    have hVlen : V.length = s.card := rfl
    have hterm : (∑ k : Fin V.length, V.coeff k ω *
        ((if V.time k.castSucc ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0) -
          (if V.time k.succ ω < (t : WithTop ℝ≥0) then (1 : ℝ) else 0))) =
        ∑ k : Fin s.card, (∑ j ≤ k, ξ (e j) ω) * (aF k.castSucc - aF k.succ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [V, coeff, aF]
    rw [hterm]
    have htele := sum_Iic_mul_sub_castSucc (fun j : Fin s.card => ξ (e j) ω) aF
    rw [htele]
    have hlast_eq : aF (Fin.last s.card) = 0 := by
      simp only [aF, time, Fin.snoc_last]
      have hnot : ¬ (⊤ : WithTop ℝ≥0) < ((t : ℝ≥0) : WithTop ℝ≥0) := not_lt_of_ge le_top
      rw [ite_eq_right hnot]
    have hfin : (∑ j : Fin s.card, ξ (e j) ω * (aF j.castSucc - aF (Fin.last s.card))) =
        ∑ j : Fin s.card, if e j < (t : WithTop ℝ≥0) then ξ (e j) ω else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hlast_eq, sub_zero]
      have hcast : aF j.castSucc = if e j < (t : WithTop ℝ≥0) then (1 : ℝ) else 0 := by
        simp only [aF, htime_cast j, τ]
      rw [hcast]
      by_cases hlt : e j < (t : WithTop ℝ≥0)
      · rw [ite_eq_left hlt, ite_eq_left hlt, mul_one]
      · rw [ite_eq_right hlt, ite_eq_right hlt, mul_zero]
    rw [hfin]
    conv_rhs => rw [← Finset.image_orderEmbOfFin_univ s rfl]
    rw [Finset.sum_image]
    exact e.injective.injOn

private lemma exists_finset_sum_of_isElementary [Nonempty Ω] (W : StepProcess 𝓕)
    (hW : W.IsElementary) :
    ∃ (s : Finset (WithTop ℝ≥0)) (ξ : WithTop ℝ≥0 → Ω → ℝ),
      (∀ c ∈ s, Measurable[(constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) c).ambientSpace] (ξ c)) ∧
      ∀ (t : ℝ≥0) (ω : Ω),
        W.toProcess t ω = ∑ c ∈ s, if c < (t : WithTop ℝ≥0) then ξ c ω else 0 := by
  classical
  obtain ⟨a, ζ, hζ, hproc⟩ := exists_sum_indicator_of_isElementary W hW
  let s : Finset (WithTop ℝ≥0) := Finset.univ.image a
  let ξ : WithTop ℝ≥0 → Ω → ℝ := fun c ω =>
    ∑ j : Fin (W.length + 1), if a j = c then ζ j ω else 0
  have hξ : ∀ c ∈ s,
      Measurable[(constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) c).ambientSpace] (ξ c) := by
    intro c _
    have hterm : ∀ j : Fin (W.length + 1),
        Measurable[(constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) c).ambientSpace]
          (fun ω => if a j = c then ζ j ω else 0) := by
      intro j
      by_cases hjc : a j = c
      · have hfun : (fun ω => if a j = c then ζ j ω else 0) = ζ j := by
          funext ω
          rw [ite_eq_left hjc]
        rw [hfun]
        have hglob := ambientSpace_congr (σ := fun _ : Ω => a j) (τ := fun _ : Ω => c)
          (by funext ω; exact hjc)
          (constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) (a j))
          (constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) c)
        exact (hζ j).mono hglob.le le_rfl
      · have hfun : (fun ω => if a j = c then ζ j ω else 0) = fun _ : Ω => (0 : ℝ) := by
          funext ω
          rw [ite_eq_right hjc]
        rw [hfun]
        exact measurable_const
    exact Finset.measurable_sum _ fun j _ => hterm j
  refine ⟨s, ξ, hξ, fun t ω => ?_⟩
  rw [hproc t ω]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s)
    (g := a) (fun j _ => Finset.mem_image_of_mem a (Finset.mem_univ j))
    (f := fun j => if a j < (t : WithTop ℝ≥0) then ζ j ω else 0)
  rw [← hfib]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hct : c < (t : WithTop ℝ≥0)
  · rw [ite_eq_left hct]
    have hinner : (∑ j ∈ Finset.univ.filter (fun j => a j = c),
        (if a j < (t : WithTop ℝ≥0) then ζ j ω else 0)) =
        ∑ j : Fin (W.length + 1), if a j = c then ζ j ω else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjc : a j = c
      · have hajlt : a j < (t : WithTop ℝ≥0) := by rw [hjc]; exact hct
        rw [ite_eq_left hjc]
        rw [ite_eq_left hajlt]
        rw [ite_eq_left hjc]
      · rw [ite_eq_right hjc, ite_eq_right hjc]
    rw [hinner]
  · rw [ite_eq_right hct]
    have hzero : (∑ j ∈ Finset.univ.filter (fun j => a j = c),
        (if a j < (t : WithTop ℝ≥0) then ζ j ω else 0)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hajc : a j = c := (Finset.mem_filter.mp hj).2
      rw [hajc, ite_eq_right hct]
    rw [hzero]

/-- The zero process is a process of the class `𝓔`. -/
theorem exists_isElementary_eq_zero :
    ∃ W : StepProcess 𝓕, W.IsElementary ∧ ∀ (t : ℝ≥0) (ω : Ω), W.toProcess t ω = 0 := by
  let V : StepProcess 𝓕 :=
    { length := 0
      time := fun _ _ => ⊤
      coeff := fun k => Fin.elim0 k
      isStoppingTime := fun _ =>
        constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) (⊤ : WithTop ℝ≥0)
      mono := fun _ _ _ _ => le_rfl
      measurable_coeff := fun k => Fin.elim0 k }
  have hzero : ∀ (t : ℝ≥0) (ω : Ω), V.toProcess t ω = 0 := by
    intro t ω
    simp [V, StepProcess.toProcess]
  refine ⟨V, ⟨?_, ?_⟩, hzero⟩
  · intro k
    fin_cases k
    exact ⟨⊤, fun _ => rfl⟩
  · refine ⟨0, fun t ω => ?_⟩
    rw [hzero t ω]
    simp

/-- A constant multiple of a process of the class `𝓔` is in the class `𝓔`. -/
theorem exists_isElementary_eq_const_mul [Nonempty Ω] (W : StepProcess 𝓕) (hW : W.IsElementary) (r : ℝ) :
    ∃ V : StepProcess 𝓕, V.IsElementary ∧ ∀ (t : ℝ≥0) (ω : Ω), V.toProcess t ω = r * W.toProcess t ω := by
  obtain ⟨s, ξ, hξ, hproc⟩ := exists_finset_sum_of_isElementary W hW
  have hξ' : ∀ c ∈ s,
      Measurable[(constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) c).ambientSpace] (fun ω => r * ξ c ω) :=
    fun c hc => (hξ c hc).const_mul r
  obtain ⟨V, htime, hVproc⟩ := exists_stepProcess_of_finset_sum s (fun c ω => r * ξ c ω) hξ'
  have hVeq : ∀ (t : ℝ≥0) (ω : Ω), V.toProcess t ω = r * W.toProcess t ω := by
    intro t ω
    rw [hVproc t ω, hproc t ω, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hct : c < (t : WithTop ℝ≥0)
    · rw [ite_eq_left hct, ite_eq_left hct]
    · rw [ite_eq_right hct, ite_eq_right hct, mul_zero]
  obtain ⟨C, hC⟩ := hW.bounded
  refine ⟨V, ⟨htime, ?_⟩, hVeq⟩
  refine ⟨|r| * |C|, fun t ω => ?_⟩
  rw [hVeq t ω, abs_mul]
  exact mul_le_mul_of_nonneg_left ((hC t ω).trans (le_abs_self C)) (abs_nonneg r)

/-- The sum of two processes of the class `𝓔` is in the class `𝓔`. -/
theorem exists_isElementary_eq_add [Nonempty Ω] (W₁ W₂ : StepProcess 𝓕)
    (hW₁ : W₁.IsElementary) (hW₂ : W₂.IsElementary) :
    ∃ W : StepProcess 𝓕, W.IsElementary ∧
      ∀ (t : ℝ≥0) (ω : Ω), W.toProcess t ω = W₁.toProcess t ω + W₂.toProcess t ω := by
  obtain ⟨s₁, ξ₁, hξ₁, hproc₁⟩ := exists_finset_sum_of_isElementary W₁ hW₁
  obtain ⟨s₂, ξ₂, hξ₂, hproc₂⟩ := exists_finset_sum_of_isElementary W₂ hW₂
  let s : Finset (WithTop ℝ≥0) := s₁ ∪ s₂
  let ξ : WithTop ℝ≥0 → Ω → ℝ := fun c ω =>
    (if c ∈ s₁ then ξ₁ c ω else 0) + (if c ∈ s₂ then ξ₂ c ω else 0)
  have hξ : ∀ c ∈ s,
      Measurable[(constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) c).ambientSpace] (ξ c) := by
    intro c _
    have h1 : Measurable[(constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) c).ambientSpace]
        (fun ω => if c ∈ s₁ then ξ₁ c ω else 0) := by
      by_cases hc1 : c ∈ s₁
      · have hEq : (fun ω => if c ∈ s₁ then ξ₁ c ω else 0) = ξ₁ c := by
          funext ω
          rw [ite_eq_left hc1]
        rw [hEq]
        exact hξ₁ c hc1
      · have hEq : (fun ω => if c ∈ s₁ then ξ₁ c ω else 0) = fun _ : Ω => (0 : ℝ) := by
          funext ω
          rw [ite_eq_right hc1]
        rw [hEq]
        exact measurable_const
    have h2 : Measurable[(constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) c).ambientSpace]
        (fun ω => if c ∈ s₂ then ξ₂ c ω else 0) := by
      by_cases hc2 : c ∈ s₂
      · have hEq : (fun ω => if c ∈ s₂ then ξ₂ c ω else 0) = ξ₂ c := by
          funext ω
          rw [ite_eq_left hc2]
        rw [hEq]
        exact hξ₂ c hc2
      · have hEq : (fun ω => if c ∈ s₂ then ξ₂ c ω else 0) = fun _ : Ω => (0 : ℝ) := by
          funext ω
          rw [ite_eq_right hc2]
        rw [hEq]
        exact measurable_const
    exact h1.add h2
  obtain ⟨W, htime, hWproc⟩ := exists_stepProcess_of_finset_sum s ξ hξ
  have hsum1 : ∀ (t : ℝ≥0) (ω : Ω),
      (∑ c ∈ s, if c < (t : WithTop ℝ≥0) then (if c ∈ s₁ then ξ₁ c ω else 0) else 0) =
        ∑ c ∈ s₁, if c < (t : WithTop ℝ≥0) then ξ₁ c ω else 0 := by
    intro t ω
    have hsub : s₁ ⊆ s := Finset.subset_union_left
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun c hc => ?_
      by_cases hct : c < (t : WithTop ℝ≥0)
      · have hL : (if c < (t : WithTop ℝ≥0) then (if c ∈ s₁ then ξ₁ c ω else 0) else 0) =
            (if c ∈ s₁ then ξ₁ c ω else 0) := ite_eq_left hct
        have hM : (if c ∈ s₁ then ξ₁ c ω else 0) = ξ₁ c ω := ite_eq_left hc
        have hR : (if c < (t : WithTop ℝ≥0) then ξ₁ c ω else 0) = ξ₁ c ω := ite_eq_left hct
        rw [hL, hM, hR]
      · have hL : (if c < (t : WithTop ℝ≥0) then (if c ∈ s₁ then ξ₁ c ω else 0) else 0) = 0 :=
            ite_eq_right hct
        have hR : (if c < (t : WithTop ℝ≥0) then ξ₁ c ω else 0) = 0 := ite_eq_right hct
        rw [hL, hR]
    · intro c hc hc1
      by_cases hct : c < (t : WithTop ℝ≥0)
      · have hL : (if c < (t : WithTop ℝ≥0) then (if c ∈ s₁ then ξ₁ c ω else 0) else 0) =
            (if c ∈ s₁ then ξ₁ c ω else 0) := ite_eq_left hct
        have hM : (if c ∈ s₁ then ξ₁ c ω else 0) = 0 := ite_eq_right hc1
        rw [hL, hM]
      · have hL : (if c < (t : WithTop ℝ≥0) then (if c ∈ s₁ then ξ₁ c ω else 0) else 0) = 0 :=
            ite_eq_right hct
        rw [hL]
  have hsum2 : ∀ (t : ℝ≥0) (ω : Ω),
      (∑ c ∈ s, if c < (t : WithTop ℝ≥0) then (if c ∈ s₂ then ξ₂ c ω else 0) else 0) =
        ∑ c ∈ s₂, if c < (t : WithTop ℝ≥0) then ξ₂ c ω else 0 := by
    intro t ω
    have hsub : s₂ ⊆ s := Finset.subset_union_right
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun c hc => ?_
      by_cases hct : c < (t : WithTop ℝ≥0)
      · have hL : (if c < (t : WithTop ℝ≥0) then (if c ∈ s₂ then ξ₂ c ω else 0) else 0) =
            (if c ∈ s₂ then ξ₂ c ω else 0) := ite_eq_left hct
        have hM : (if c ∈ s₂ then ξ₂ c ω else 0) = ξ₂ c ω := ite_eq_left hc
        have hR : (if c < (t : WithTop ℝ≥0) then ξ₂ c ω else 0) = ξ₂ c ω := ite_eq_left hct
        rw [hL, hM, hR]
      · have hL : (if c < (t : WithTop ℝ≥0) then (if c ∈ s₂ then ξ₂ c ω else 0) else 0) = 0 :=
            ite_eq_right hct
        have hR : (if c < (t : WithTop ℝ≥0) then ξ₂ c ω else 0) = 0 := ite_eq_right hct
        rw [hL, hR]
    · intro c hc hc2
      by_cases hct : c < (t : WithTop ℝ≥0)
      · have hL : (if c < (t : WithTop ℝ≥0) then (if c ∈ s₂ then ξ₂ c ω else 0) else 0) =
            (if c ∈ s₂ then ξ₂ c ω else 0) := ite_eq_left hct
        have hM : (if c ∈ s₂ then ξ₂ c ω else 0) = 0 := ite_eq_right hc2
        rw [hL, hM]
      · have hL : (if c < (t : WithTop ℝ≥0) then (if c ∈ s₂ then ξ₂ c ω else 0) else 0) = 0 :=
            ite_eq_right hct
        rw [hL]
  have hWeq : ∀ (t : ℝ≥0) (ω : Ω),
      W.toProcess t ω = W₁.toProcess t ω + W₂.toProcess t ω := by
    intro t ω
    rw [hWproc t ω, hproc₁ t ω, hproc₂ t ω, ← hsum1 t ω, ← hsum2 t ω,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hct : c < (t : WithTop ℝ≥0)
    · have hL : (if c < (t : WithTop ℝ≥0) then ξ c ω else 0) = ξ c ω := ite_eq_left hct
      have h1 : (if c < (t : WithTop ℝ≥0) then (if c ∈ s₁ then ξ₁ c ω else 0) else 0) =
          (if c ∈ s₁ then ξ₁ c ω else 0) := ite_eq_left hct
      have h2 : (if c < (t : WithTop ℝ≥0) then (if c ∈ s₂ then ξ₂ c ω else 0) else 0) =
          (if c ∈ s₂ then ξ₂ c ω else 0) := ite_eq_left hct
      rw [hL, h1, h2]
    · have hL : (if c < (t : WithTop ℝ≥0) then ξ c ω else 0) = 0 := ite_eq_right hct
      have h1 : (if c < (t : WithTop ℝ≥0) then (if c ∈ s₁ then ξ₁ c ω else 0) else 0) = 0 :=
        ite_eq_right hct
      have h2 : (if c < (t : WithTop ℝ≥0) then (if c ∈ s₂ then ξ₂ c ω else 0) else 0) = 0 :=
        ite_eq_right hct
      rw [hL, h1, h2, add_zero]
  obtain ⟨C₁, hC₁⟩ := hW₁.bounded
  obtain ⟨C₂, hC₂⟩ := hW₂.bounded
  refine ⟨W, ⟨htime, ?_⟩, hWeq⟩
  refine ⟨|C₁| + |C₂|, fun t ω => ?_⟩
  rw [hWeq t ω]
  calc
    |W₁.toProcess t ω + W₂.toProcess t ω|
        ≤ |W₁.toProcess t ω| + |W₂.toProcess t ω| := abs_add_le _ _
    _ ≤ |C₁| + |C₂| := add_le_add ((hC₁ t ω).trans (le_abs_self C₁))
        ((hC₂ t ω).trans (le_abs_self C₂))

/-- The process equal to `0` at time `0` and to the constant `c` afterwards is in the class `𝓔`. -/
theorem exists_isElementary_eq_const_of_pos (c : ℝ) :
    ∃ W : StepProcess 𝓕, W.IsElementary ∧
      ∀ (t : ℝ≥0) (ω : Ω),
        W.toProcess t ω = if (0 : ℝ≥0) < t then c else 0 := by
  classical
  have hξ : ∀ c' ∈ ({0} : Finset (WithTop ℝ≥0)),
      Measurable[(constStoppingTime (Ω := Ω) (m := m) (𝓕 := 𝓕) c').ambientSpace]
        (fun _ : Ω => c) := fun _ _ => measurable_const
  obtain ⟨W, htime, hWproc⟩ := exists_stepProcess_of_finset_sum ({0} : Finset (WithTop ℝ≥0))
    (fun _ _ => c) hξ
  have hproc : ∀ (t : ℝ≥0) (ω : Ω),
      W.toProcess t ω = if (0 : ℝ≥0) < t then c else 0 := by
    intro t ω
    rw [hWproc t ω, Finset.sum_singleton]
    change (if ((0 : ℝ≥0) : WithTop ℝ≥0) < (t : WithTop ℝ≥0) then c else 0) =
      if (0 : ℝ≥0) < t then c else 0
    by_cases h : ((0 : ℝ≥0) : WithTop ℝ≥0) < (t : WithTop ℝ≥0)
    · have h' : (0 : ℝ≥0) < t := WithTop.coe_lt_coe.mp h
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬ (0 : ℝ≥0) < t := fun hc => h (WithTop.coe_lt_coe.mpr hc)
      rw [ite_eq_right h, ite_eq_right h']
  refine ⟨W, ⟨htime, ?_⟩, hproc⟩
  refine ⟨|c|, fun t ω => ?_⟩
  rw [hproc t ω]
  by_cases h : (0 : ℝ≥0) < t
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, abs_zero]
    exact abs_nonneg c

end Kallenberg.Internal.Semimartingales
