/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess

/-! # Auxiliary results: checks of the path space, of the terminal time and of the shift

Lemmas for the proofs of the statements of `Kallenberg.Feller.Paths`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

section PathChecks

variable {S : Type*} [TopologicalSpace S]

/-- A two-step path on `ℝ≥0`, constant before `r` and constant from `r` on, is càdlàg. -/
lemma isCadlag_ite_lt {Y : Type*} [TopologicalSpace Y] (y₀ y₁ : Y) (r : ℝ≥0) :
    IsCadlag (fun t : ℝ≥0 ↦ if t < r then y₀ else y₁) where
  isRightContinuous t := by
    by_cases ht : t < r
    · have hmem : Set.Iio r ∈ 𝓝 t := Iio_mem_nhds ht
      have hev : ∀ᶠ u in 𝓝[>] t, (if t < r then y₀ else y₁) = (if u < r then y₀ else y₁) :=
        (eventually_nhdsWithin_of_eventually_nhds (Filter.eventually_of_mem hmem fun u hu => hu)).mono
          (fun u hu => by rw [ite_eq_left ht, ite_eq_left (show u < r from hu)])
      exact (tendsto_const_nhds (x := (if t < r then y₀ else y₁))).congr' hev
    · have hev : ∀ᶠ u in 𝓝[>] t, (if t < r then y₀ else y₁) = (if u < r then y₀ else y₁) := by
        refine eventually_nhdsWithin_of_forall (fun u hu => ?_)
        have htu : t < u := hu
        have hnot : ¬ u < r := not_lt.2 (le_of_not_gt ht |>.trans htu.le)
        exact (ite_eq_right ht).trans (ite_eq_right hnot).symm
      exact (tendsto_const_nhds (x := (if t < r then y₀ else y₁))).congr' hev
  tendsto_nhdsLT t := by
    rcases eq_or_ne t 0 with rfl | ht0
    · refine ⟨if (0 : ℝ≥0) < r then y₀ else y₁, ?_⟩
      have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
        simp
      rw [hbot]
      exact tendsto_bot
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
      by_cases htr : t ≤ r
      · refine ⟨y₀, ?_⟩
        have hev : ∀ᶠ u in 𝓝[<] t, y₀ = (if u < r then y₀ else y₁) := by
          refine eventually_nhdsWithin_of_forall (fun u hu => ?_)
          have hut : u < t := hu
          exact (ite_eq_left (hut.trans_le htr)).symm
        exact (tendsto_const_nhds (x := y₀)).congr' hev
      · have hrt : r < t := lt_of_not_ge htr
        refine ⟨y₁, ?_⟩
        have hev : ∀ᶠ u in 𝓝[<] t, y₁ = (if u < r then y₀ else y₁) := by
          have hmem : Set.Ioi r ∈ 𝓝 t := Ioi_mem_nhds hrt
          refine (eventually_nhdsWithin_of_eventually_nhds
            (Filter.eventually_of_mem hmem fun u hu => hu)).mono (fun u hu => ?_)
          exact (ite_eq_right (not_lt.mpr (show r < u from hu).le)).symm
        exact (tendsto_const_nhds (x := y₁)).congr' hev

/-- The left limit of a two-step path with a positive cut-off time. -/
lemma leftLim_ite_lt {Y : Type*} [TopologicalSpace Y] [T2Space Y] (y₀ y₁ : Y)
    {r : ℝ≥0} (hr : 0 < r) (t : ℝ≥0) :
    Function.leftLim (fun u : ℝ≥0 ↦ if u < r then y₀ else y₁) t =
      if t ≤ r then y₀ else y₁ := by
  by_cases ht : t ≤ r
  · rcases eq_or_ne t 0 with rfl | ht0
    · rw [leftLim_eq_of_isBot (f := fun u : ℝ≥0 ↦ if u < r then y₀ else y₁)
        (fun b => zero_le), ite_eq_left hr, ite_eq_left ht]
    · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
      have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
      have hev : ∀ᶠ u in 𝓝[<] t, y₀ = (if u < r then y₀ else y₁) := by
        refine eventually_nhdsWithin_of_forall (fun u hu => ?_)
        exact (ite_eq_left ((show u < t from hu).trans_le ht)).symm
      have htend : Tendsto (fun u : ℝ≥0 ↦ if u < r then y₀ else y₁) (𝓝[<] t) (𝓝 y₀) :=
        (tendsto_const_nhds (x := y₀)).congr' hev
      rw [leftLim_eq_of_tendsto (h := hne) htend, ite_eq_left ht]
  · have hrt : r < t := lt_of_not_ge ht
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨r, hrt⟩
    have hev : ∀ᶠ u in 𝓝[<] t, y₁ = (if u < r then y₀ else y₁) := by
      have hmem : Set.Ioi r ∈ 𝓝 t := Ioi_mem_nhds hrt
      refine (eventually_nhdsWithin_of_eventually_nhds
        (Filter.eventually_of_mem hmem fun u hu => hu)).mono (fun u hu => ?_)
      exact (ite_eq_right (not_lt.mpr (show r < u from hu).le)).symm
    have htend : Tendsto (fun u : ℝ≥0 ↦ if u < r then y₀ else y₁) (𝓝[<] t) (𝓝 y₁) :=
      (tendsto_const_nhds (x := y₁)).congr' hev
    rw [leftLim_eq_of_tendsto (h := hne) htend, ite_eq_right ht]

/-- The left limit of a constant path. -/
private lemma leftLim_const {Y : Type*} [TopologicalSpace Y] [T2Space Y] (y : Y) (t : ℝ≥0) :
    Function.leftLim (fun _ : ℝ≥0 ↦ y) t = y := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact leftLim_eq_of_isBot (f := fun _ : ℝ≥0 ↦ y) (fun b => zero_le)
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht0
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    exact leftLim_eq_of_tendsto (h := hne) tendsto_const_nhds

/-- Check of `IsFellerPath`: constant paths are allowed, at `∞` too. A path which stays at `a ∈ S`
and is killed at time `r > 0` is allowed, and its terminal time is `r`. A path which comes back from
`∞` to `a` is not allowed. -/
theorem isFellerPath_examples [LocallyCompactSpace S] [T2Space S] (a : S) {r : ℝ≥0} (hr : 0 < r) :
    (∀ z : OnePoint S, IsFellerPath fun _ ↦ z) ∧
      IsFellerPath (fun t ↦ if t < r then (a : OnePoint S) else OnePoint.infty) ∧
      terminalTime (fun t ↦ if t < r then (a : OnePoint S) else OnePoint.infty) = r ∧
      ¬ IsFellerPath (fun t ↦ if t < r then OnePoint.infty else (a : OnePoint S)) := by
  let f : ℝ≥0 → OnePoint S := fun t ↦ if t < r then (a : OnePoint S) else OnePoint.infty
  let g : ℝ≥0 → OnePoint S := fun t ↦ if t < r then OnePoint.infty else (a : OnePoint S)
  have hlf : ∀ t, Function.leftLim f t = if t ≤ r then (a : OnePoint S) else OnePoint.infty :=
    fun t => leftLim_ite_lt (a : OnePoint S) OnePoint.infty hr t
  have hf_abs : ∀ t, (f t = OnePoint.infty ∨ Function.leftLim f t = OnePoint.infty) → ∀ u, t ≤ u → f u = OnePoint.infty := by
    intro t ht u htu
    have hrt : r ≤ t := by
      rcases ht with ht | ht
      · by_contra hnot
        have htr : t < r := lt_of_not_ge hnot
        have : f t = (a : OnePoint S) := by simp [f, htr]
        rw [this] at ht
        exact OnePoint.coe_ne_infty a ht
      · rw [hlf t] at ht
        by_contra hnot
        have htr : t < r := lt_of_not_ge hnot
        rw [ite_eq_left htr.le] at ht
        exact OnePoint.coe_ne_infty a ht
    have hru : r ≤ u := hrt.trans htu
    simp [f, not_lt.mpr hru]
  have hf : IsFellerPath f := by
    refine ⟨isCadlag_ite_lt (a : OnePoint S) OnePoint.infty r, hf_abs⟩
  have hZ : {t : ℝ≥0 | f t = OnePoint.infty ∨ Function.leftLim f t = OnePoint.infty} = Set.Ici r := by
    ext t
    constructor
    · intro ht
      have hft : f t = OnePoint.infty := hf_abs t ht t le_rfl
      by_contra hnot
      have htr : t < r := lt_of_not_ge hnot
      have : f t = (a : OnePoint S) := by simp [f, htr]
      rw [this] at hft
      exact OnePoint.coe_ne_infty a hft
    · intro ht
      have hru : r ≤ t := ht
      left
      simp [f, not_lt.mpr hru]
  have hterm : terminalTime f = r := by
    rw [terminalTime, hZ]
    apply le_antisymm
    · exact sInf_le (Set.mem_image_of_mem (fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) (Set.mem_Ici.mpr le_rfl))
    · refine le_sInf ?_
      rintro y ⟨t, ht, rfl⟩
      exact WithTop.coe_le_coe.mpr ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨IsCadlag.const, ?_⟩
    intro t ht u htu
    rcases ht with ht | ht
    · exact ht
    · rw [leftLim_const z t] at ht
      exact ht
  · exact hf
  · exact hterm
  · intro hg
    have h0 : g 0 = OnePoint.infty := by simp [g, hr]
    have hr_eq : g r = OnePoint.infty := hg.absorbing 0 (Or.inl h0) r hr.le
    have gra : g r = (a : OnePoint S) := by simp [g]
    rw [gra] at hr_eq
    exact OnePoint.coe_ne_infty a hr_eq

/-- [kallenberg2021], before Theorem 17.17: `X ≡ ∞` on `[ζ, ∞)`, and before `ζ` neither `X_t` nor
`X_{t-}` is `∞`. -/
theorem eq_infty_iff_terminalTime_le [LocallyCompactSpace S] [T2Space S] (x : FellerPath S) (t : ℝ≥0) :
    (x.1 t = OnePoint.infty ↔ terminalTime x.1 ≤ t) ∧
      ((t : WithTop ℝ≥0) < terminalTime x.1 → Function.leftLim x.1 t ≠ OnePoint.infty) := by
  let Z : Set ℝ≥0 := {u | x.1 u = OnePoint.infty ∨ Function.leftLim x.1 u = OnePoint.infty}
  have hZ : terminalTime x.1 = sInf ((fun u : ℝ≥0 ↦ (u : WithTop ℝ≥0)) '' Z) := rfl
  constructor
  · constructor
    · intro ht
      have hmem : (t : WithTop ℝ≥0) ∈ (fun u : ℝ≥0 ↦ (u : WithTop ℝ≥0)) '' Z :=
        Set.mem_image_of_mem _ (Or.inl ht)
      exact sInf_le hmem
    · intro hle
      have hxright : Tendsto x.1 (𝓝[>] t) (𝓝 (x.1 t)) := x.2.isCadlag.isRightContinuous t
      have hev : ∀ᶠ u in 𝓝[>] t, OnePoint.infty = x.1 u := by
        refine eventually_nhdsWithin_of_forall (fun u hu => ?_)
        have htu : t < u := hu
        have hlt : terminalTime x.1 < (u : WithTop ℝ≥0) := by
          exact lt_of_le_of_lt hle (WithTop.coe_lt_coe.mpr htu)
        rw [hZ] at hlt
        obtain ⟨y, hy, hyu⟩ := sInf_lt_iff.mp hlt
        obtain ⟨z, hz, rfl⟩ := hy
        have hzu : z < u := WithTop.coe_lt_coe.mp hyu
        exact (x.2.absorbing z hz u hzu.le).symm
      have hlim : Tendsto x.1 (𝓝[>] t) (𝓝 OnePoint.infty) :=
        (tendsto_const_nhds (x := OnePoint.infty)).congr' hev
      have hne : (𝓝[>] t).NeBot := nhdsGT_neBot_of_exists_gt ⟨t + 1, by simp⟩
      exact tendsto_nhds_unique hxright hlim
  · intro hlt hlim
    have hmem : (t : WithTop ℝ≥0) ∈ (fun u : ℝ≥0 ↦ (u : WithTop ℝ≥0)) '' Z :=
      Set.mem_image_of_mem _ (Or.inr hlim)
    rw [hZ] at hlt
    exact (not_le_of_gt hlt) (sInf_le hmem)

/-- The shift of the canonical space is the shift of paths. -/
theorem fellerShift_apply [T2Space (OnePoint S)] (x : FellerPath S) (s t : ℝ≥0) : (x.shift s).1 t = x.1 (t + s) :=
  rfl

end PathChecks

end Kallenberg.Internal.Feller
