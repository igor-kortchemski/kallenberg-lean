/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral

/-! # Total variation of paths

The variation of a path over the half-line and of a path with values in `ι → ℝ`, and the regularity
of right-continuous paths of locally finite variation. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The total variation on `[0, ∞)` is the supremum of the variations on the intervals `[0, t]`. -/
theorem eVariationOn_univ_eq_iSup_Icc (f : ℝ≥0 → ℝ) :
    eVariationOn f Set.univ = ⨆ t : ℝ≥0, eVariationOn f (Set.Icc 0 t) := by
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨n, u, hu, -⟩
    have hsum := eVariationOn.sum_le_of_monotoneOn_Iic (f := f) (s := Set.Icc 0 (u n))
      (n := n) (u := u) (hu.monotoneOn _) (fun i hi => ⟨zero_le, hu hi⟩)
    exact hsum.trans (le_iSup (fun t : ℝ≥0 => eVariationOn f (Set.Icc 0 t)) (u n))
  · refine iSup_le fun t => eVariationOn.mono f (Set.subset_univ _)

/-- The total variation on `[0, ∞)` is the supremum of the variations on finite initial intervals.
-/
theorem eVariationOn_univ_eq_iSup_Icc_natCast (x : ℝ≥0 → ℝ) :
    eVariationOn x Set.univ = ⨆ n : ℕ, eVariationOn x (Set.Icc 0 (n : ℝ≥0)) := by
  apply le_antisymm
  · apply iSup_le
    rintro ⟨k, ⟨u, hu, _⟩⟩
    let n : ℕ := Nat.ceil (u k)
    let v : ℕ → ℝ≥0 := fun i => if i ≤ k then u i else u k
    have hv_mono : Monotone v := by
      intro i j hij
      dsimp [v]
      by_cases hj : j ≤ k
      · have hi : i ≤ k := le_trans hij hj
        rw [ite_eq_left hi, ite_eq_left hj]
        exact hu hij
      · by_cases hi : i ≤ k
        · rw [ite_eq_left hi, ite_eq_right hj]
          exact hu hi
        · rw [ite_eq_right hi, ite_eq_right hj]
    have hv_mem : ∀ i, v i ∈ Set.Icc (0 : ℝ≥0) (n : ℝ≥0) := by
      intro i
      refine ⟨zero_le, ?_⟩
      have hle : v i ≤ u k := by
        dsimp [v]
        split_ifs with h
        · exact hu h
        · exact le_rfl
      exact le_trans hle (Nat.le_ceil (u k))
    have hsum : (∑ i ∈ Finset.range k, edist (x (u (i + 1))) (x (u i))) =
        ∑ i ∈ Finset.range k, edist (x (v (i + 1))) (x (v i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
      have hik0 : i ≤ k := le_of_lt (Finset.mem_range.mp hi)
      simp [v, hik, hik0]
    rw [hsum]
    exact le_trans (eVariationOn.sum_le (f := x) (s := Set.Icc 0 (n : ℝ≥0))
      (n := k) (u := v) hv_mono hv_mem)
      (le_iSup (fun n : ℕ => eVariationOn x (Set.Icc 0 (n : ℝ≥0))) n)
  · apply iSup_le
    intro n
    exact eVariationOn.mono x (by intro y _; exact Set.mem_univ y)

/-- A right-continuous path of locally finite variation has left limits. -/
theorem isCadlag_of_isRightContinuous_of_locallyBoundedVariationOn {x : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    IsCadlag x := by
  refine ⟨hrc, fun t ↦ ?_⟩
  obtain ⟨p, q, hp, hq, rfl⟩ := hx.exists_monotoneOn_sub_monotoneOn
  exact ⟨_, ((monotoneOn_univ.1 hp).tendsto_leftLim t).sub ((monotoneOn_univ.1 hq).tendsto_leftLim t)⟩

/-! ### Paths in a finite product -/

/-- A path in a product of copies of `ℝ` is càdlàg if each coordinate is càdlàg. -/
theorem isCadlag_pi {ι : Type*} {x : ℝ≥0 → ι → ℝ}
    (hx : ∀ i, IsCadlag fun t ↦ x t i) : IsCadlag x where
  isRightContinuous t := tendsto_pi_nhds.2 fun i ↦ (hx i).isRightContinuous t
  tendsto_nhdsLT t := by
    choose l hl using fun i ↦ (hx i).tendsto_nhdsLT t
    exact ⟨l, tendsto_pi_nhds.2 hl⟩

/-- A point in a finite product of `ℝ` has edistance at most the sum of the edistances of its
coordinates. -/
theorem edist_pi_le_sum {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    edist x y ≤ ∑ i, edist (x i) (y i) := by
  rw [edist_dist]
  have h1 : dist x y ≤ ∑ i, dist (x i) (y i) := by
    rw [dist_pi_le_iff (Finset.sum_nonneg fun i _ ↦ dist_nonneg)]
    intro i
    exact Finset.single_le_sum (f := fun j ↦ dist (x j) (y j)) (fun j _ ↦ dist_nonneg)
      (Finset.mem_univ i)
  have h2 : (∑ i, edist (x i) (y i)) = ENNReal.ofReal (∑ i, dist (x i) (y i)) := by
    simp_rw [edist_dist]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ dist_nonneg)]
  rw [h2]
  exact ENNReal.ofReal_le_ofReal h1

/-- A coordinate of a finite product of `ℝ` has edistance at most that of the product. -/
theorem edist_apply_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) (i : ι) :
    edist (x i) (y i) ≤ edist x y := by
  rw [edist_dist, edist_dist]
  exact ENNReal.ofReal_le_ofReal (dist_le_pi_dist x y i)

/-- The variation of a finite product of real paths is at most the sum of the variations of its
coordinates. -/
theorem eVariationOn_pi_le_sum {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α]
    (f : α → ι → ℝ) (s : Set α) :
    eVariationOn f s ≤ ∑ i, eVariationOn (fun t ↦ f t i) s := by
  refine iSup_le ?_
  rintro ⟨n, u, hu, hs⟩
  calc
    ∑ k ∈ Finset.range n, edist (f (u (k + 1))) (f (u k))
        ≤ ∑ k ∈ Finset.range n, ∑ i, edist (f (u (k + 1)) i) (f (u k) i) :=
          Finset.sum_le_sum fun k _ ↦ edist_pi_le_sum _ _
    _ = ∑ i, ∑ k ∈ Finset.range n, edist (f (u (k + 1)) i) (f (u k) i) := Finset.sum_comm
    _ ≤ ∑ i, eVariationOn (fun t ↦ f t i) s :=
          Finset.sum_le_sum fun i _ ↦ eVariationOn.sum_le (f := fun t ↦ f t i) hu hs

/-- The variation of a coordinate of a path is at most the variation of the path. -/
theorem eVariationOn_apply_le {ι : Type*} [Fintype ι] {α : Type*} [LinearOrder α]
    (f : α → ι → ℝ) (i : ι) (s : Set α) :
    eVariationOn (fun t ↦ f t i) s ≤ eVariationOn f s := by
  refine iSup_le ?_
  rintro ⟨n, u, hu, hs⟩
  calc
    ∑ k ∈ Finset.range n, edist (f (u (k + 1)) i) (f (u k) i)
        ≤ ∑ k ∈ Finset.range n, edist (f (u (k + 1))) (f (u k)) :=
          Finset.sum_le_sum fun k _ ↦ edist_apply_le _ _ i
    _ ≤ eVariationOn f s := eVariationOn.sum_le hu hs

/-- A path in a finite product of copies of `ℝ` has locally bounded variation iff each coordinate
does. -/
theorem locallyBoundedVariationOn_pi_iff {ι : Type*} [Fintype ι] {f : ℝ≥0 → ι → ℝ} :
    LocallyBoundedVariationOn f Set.univ ↔ ∀ i, LocallyBoundedVariationOn (fun t ↦ f t i) Set.univ := by
  constructor
  · intro hf i a b _ _
    refine ne_top_of_le_ne_top (hf a b (Set.mem_univ _) (Set.mem_univ _)) ?_
    exact eVariationOn_apply_le f i _
  · intro hf a b _ _
    have hsum : eVariationOn f (Set.univ ∩ Set.Icc a b) ≤
        ∑ i, eVariationOn (fun t ↦ f t i) (Set.univ ∩ Set.Icc a b) := eVariationOn_pi_le_sum f _
    refine ne_top_of_le_ne_top ?_ hsum
    exact ENNReal.sum_ne_top.mpr fun i _ ↦ hf i a b (Set.mem_univ _) (Set.mem_univ _)

/-- The variation of a constant path is `0`. -/
theorem eVariationOn_const (c : ℝ) (s : Set ℝ≥0) : eVariationOn (fun _ : ℝ≥0 ↦ c) s = 0 := by
  simp [eVariationOn]

/-- The total variation on `[0, ∞)` of a nondecreasing path started at `0` is the supremum of its
values. -/
theorem eVariationOn_univ_eq_iSup_of_monotone {x : ℝ≥0 → ℝ} (hx : Monotone x)
    (hx0 : x 0 = 0) : eVariationOn x Set.univ = ⨆ t : ℝ≥0, ENNReal.ofReal (x t) := by
  have hnonneg : ∀ t : ℝ≥0, 0 ≤ x t := fun t => by
    have h := hx (zero_le : (0 : ℝ≥0) ≤ t)
    rwa [hx0] at h
  apply le_antisymm
  · rw [eVariationOn.eq_biSup_inter_Icc]
    refine iSup_le fun p => iSup_le fun hp => ?_
    have hp' : p.1 ≤ p.2 := by
      simpa only [Set.mem_ofPred_eq, Set.mem_univ, true_and] using hp
    have hvar : eVariationOn x (Set.Icc p.1 p.2) = ENNReal.ofReal (x p.2 - x p.1) := by
      have h := (hx.monotoneOn Set.univ).eVariationOn_eq (Set.mem_univ p.1) (Set.mem_univ p.2)
      simpa only [Set.univ_inter] using h
    rw [show (Set.univ : Set ℝ≥0) ∩ Set.Icc p.1 p.2 = Set.Icc p.1 p.2 from Set.univ_inter _,
      hvar]
    calc
      ENNReal.ofReal (x p.2 - x p.1) ≤ ENNReal.ofReal (x p.2) :=
        ENNReal.ofReal_le_ofReal (sub_le_self _ (hnonneg p.1))
      _ ≤ ⨆ t : ℝ≥0, ENNReal.ofReal (x t) := le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (x t)) p.2
  · refine iSup_le fun t => ?_
    have hed : edist (x t) (x 0) = ENNReal.ofReal (x t) := by
      rw [edist_dist, Real.dist_eq, hx0, sub_zero, abs_of_nonneg (hnonneg t)]
    calc
      ENNReal.ofReal (x t) = edist (x t) (x 0) := hed.symm
      _ ≤ eVariationOn x Set.univ :=
        eVariationOn.edist_le x (Set.mem_univ t) (Set.mem_univ 0)

end Kallenberg.Internal.Semimartingales
