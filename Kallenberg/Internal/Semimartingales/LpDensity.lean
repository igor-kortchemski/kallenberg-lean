/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-! # Density in `L^p` from a generating `π`-system

A linear class of functions which approximates in `L^p` the constants and the indicators of a
generating `π`-system is dense in `L^p`. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Kallenberg.Internal.Semimartingales

private lemma exists_measure_tail_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (S : ℕ → Set α) (hmeas : ∀ n, NullMeasurableSet (S n) μ)
    (hanti : Antitone S) (hinter : ⋂ n, S n = ∅) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ N, μ (S N) < η := by
  obtain ⟨N, hN⟩ := exists_measure_iInter_lt (μ := μ) (s := S) hmeas hη
    (by exact ⟨0, measure_ne_top μ _⟩) hinter
  refine ⟨N, ?_⟩
  have hEq : (⋂ n ≤ N, S n) = S N := by
    ext x
    simp only [Set.mem_iInter]
    constructor
    · intro h
      exact h N le_rfl
    · intro hx n hn
      exact hanti hn hx
  rwa [hEq] at hN

/-- The `L^p` seminorm of a function bounded by `C` and vanishing outside `S` is at most
`C μ(S)^(1/p)`. -/
theorem eLpNorm_le_of_forall_notMem_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 ≤ p) {f : α → ℝ} (hf : AEStronglyMeasurable f μ)
    {S : Set α} (hS : NullMeasurableSet S μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, x ∉ S → f x = 0) (habs : ∀ x, |f x| ≤ C) :
    eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C * μ S ^ (1 / p) := by
  let pE := ENNReal.ofReal p
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpE_ne_zero : pE ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have hpE_ne_top : pE ≠ ∞ := ENNReal.ofReal_ne_top
  have htoReal : pE.toReal = p := ENNReal.toReal_ofReal (le_of_lt hp_pos)
  have hmono : eLpNorm f pE μ ≤ eLpNorm (S.indicator (fun _ : α => C)) pE μ := by
    refine eLpNorm_mono_enorm hf fun x => ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal hC]
      exact ENNReal.ofReal_le_ofReal (habs x)
    · rw [hbound x hx, Set.indicator_of_notMem hx]
  calc
    eLpNorm f pE μ ≤ eLpNorm (S.indicator (fun _ : α => C)) pE μ := hmono
    _ = ‖C‖ₑ * μ S ^ (1 / pE.toReal) :=
      eLpNorm_indicator_const (c := C) hS hpE_ne_zero hpE_ne_top
    _ = ENNReal.ofReal C * μ S ^ (1 / p) := by
      rw [htoReal, Real.enorm_eq_ofReal hC]

/-- For a decreasing sequence of sets with empty intersection, `C μ(T n)^(1/p)` is arbitrarily
small. -/
theorem exists_ofReal_mul_measure_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {T : ℕ → Set α} (hmeas : ∀ n, NullMeasurableSet (T n) μ)
    (hanti : Antitone T) (hinter : ⋂ n, T n = ∅) {p : ℝ} (hp : 1 ≤ p)
    {C : ℝ} (hC : 0 ≤ C) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ N, ENNReal.ofReal C * μ (T N) ^ (1 / p) ≤ δ := by
  by_cases hC0 : C = 0
  · refine ⟨0, ?_⟩
    simp [hC0]
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    by_cases hδtop : δ = ∞
    · refine ⟨0, ?_⟩
      simp [hδtop]
    · have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
      let η : ℝ≥0∞ := (δ / ENNReal.ofReal C) ^ p
      have hηpos : 0 < η := by
        have hdiv_pos : 0 < δ / ENNReal.ofReal C :=
          ENNReal.div_pos hδ.ne' ENNReal.ofReal_ne_top
        exact ENNReal.rpow_pos_of_nonneg hdiv_pos (le_of_lt hp_pos)
      obtain ⟨N, hN⟩ := exists_measure_tail_lt T hmeas hanti hinter hηpos
      refine ⟨N, ?_⟩
      calc
        ENNReal.ofReal C * μ (T N) ^ (1 / p)
            ≤ ENNReal.ofReal C * η ^ (1 / p) := by gcongr
        _ = ENNReal.ofReal C * (δ / ENNReal.ofReal C) := by
          congr 1
          change ((δ / ENNReal.ofReal C) ^ p) ^ (1 / p) = δ / ENNReal.ofReal C
          rw [← ENNReal.rpow_mul, mul_one_div_cancel (ne_of_gt hp_pos), ENNReal.rpow_one]
        _ = δ := ENNReal.mul_div_cancel (ENNReal.ofReal_ne_zero_iff.mpr hCpos) ENNReal.ofReal_ne_top

/-- Density in `L^p(μ)`, for a finite measure `μ` and `p ≥ 1`: a class `P` of functions which is
closed under linear combinations, and which approximates the constants and the multiples of the
indicators of the sets of a generating `π`-system, approximates each function of `L^p`. -/
theorem exists_eLpNorm_sub_le_of_isPiSystem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {p : ℝ} (hp : 1 ≤ p) {π : Set (Set α)}
    (hgen : (inferInstance : MeasurableSpace α) = MeasurableSpace.generateFrom π)
    (hpi : IsPiSystem π)
    {P : (α → ℝ) → Prop}
    (hP0 : P 0)
    (hPadd : ∀ f g : α → ℝ, P f → P g → P (f + g))
    (hPsmul : ∀ (r : ℝ) (f : α → ℝ), P f → P ((r : ℝ) • f))
    (hbasic : ∀ B ∈ π, ∀ (c : ℝ) {δ : ℝ≥0∞}, 0 < δ →
      ∃ g : α → ℝ, P g ∧ eLpNorm (g - B.indicator (fun _ => c)) (ENNReal.ofReal p) μ ≤ δ)
    (hconst : ∀ (c : ℝ) {δ : ℝ≥0∞}, 0 < δ →
      ∃ g : α → ℝ, P g ∧ eLpNorm (g - (fun _ : α => c)) (ENNReal.ofReal p) μ ≤ δ)
    {V : α → ℝ} (hVmem : MemLp V (ENNReal.ofReal p) μ)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ g : α → ℝ, P g ∧ eLpNorm (V - g) (ENNReal.ofReal p) μ ≤ ε := by
  classical
  let pE : ℝ≥0∞ := ENNReal.ofReal p
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hpE_ge_one : 1 ≤ pE := by
    change 1 ≤ ENNReal.ofReal p
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp
  let Approx : Set α → Prop := fun B => ∀ (c : ℝ) {δ : ℝ≥0∞}, 0 < δ →
    ∃ g : α → ℝ, P g ∧ eLpNorm (g - B.indicator (fun _ => c)) pE μ ≤ δ
  have hAll : ∀ B : Set α, MeasurableSet B → Approx B := by
    refine MeasurableSpace.induction_on_inter (C := fun B _ => Approx B)
      hgen hpi ?_ ?_ ?_ ?_
    · intro c δ hδ
      refine ⟨0, hP0, ?_⟩
      have hzero : (0 : α → ℝ) - (∅ : Set α).indicator (fun _ => c) = 0 := by
        funext x
        simp
      rw [hzero, eLpNorm_zero]
      exact hδ.le
    · intro B hB c δ hδ
      exact hbasic B hB c hδ
    · intro B hB hAB c δ hδ
      let δ2 : ℝ≥0∞ := δ / 2
      have hδ2 : 0 < δ2 := ENNReal.half_pos hδ.ne'
      obtain ⟨g0, hPg0, hg0⟩ := hconst c hδ2
      obtain ⟨g1, hPg1, hg1⟩ := hAB c hδ2
      let g : α → ℝ := g0 - g1
      have hPg : P g := by
        have hmul : P ((-1 : ℝ) • g1) := hPsmul (-1) g1 hPg1
        have hadd : P (g0 + ((-1 : ℝ) • g1)) := hPadd g0 ((-1 : ℝ) • g1) hPg0 hmul
        have hgfun : g0 + ((-1 : ℝ) • g1) = g := by
          funext x
          change g0 x + (-1 : ℝ) * g1 x = g0 x - g1 x
          ring
        rwa [hgfun] at hadd
      have hcomp : (fun x => Bᶜ.indicator (fun _ => c) x) = fun x => c - B.indicator (fun _ => c) x := by
        funext x
        by_cases hx : x ∈ B
        · have hx' : x ∉ Bᶜ := by simpa using hx
          rw [Set.indicator_of_notMem hx', Set.indicator_of_mem hx]
          ring
        · have hx' : x ∈ Bᶜ := hx
          rw [Set.indicator_of_mem hx', Set.indicator_of_notMem hx]
          ring
      have hdecomp : (g - Bᶜ.indicator (fun _ => c)) =
          fun x => (g0 x - c) - (g1 x - B.indicator (fun _ => c) x) := by
        funext x
        have hval := congrFun hcomp x
        rw [Pi.sub_apply, hval]
        change (g0 x - g1 x) - (c - B.indicator (fun _ => c) x) =
          (g0 x - c) - (g1 x - B.indicator (fun _ => c) x)
        ring
      refine ⟨g, hPg, ?_⟩
      rw [hdecomp]
      calc
        eLpNorm (fun x => (g0 x - c) - (g1 x - B.indicator (fun _ => c) x)) pE μ
            ≤ eLpNorm (fun x => g0 x - c) pE μ +
              eLpNorm (fun x => g1 x - B.indicator (fun _ => c) x) pE μ :=
          eLpNorm_sub_le hpE_ge_one
        _ ≤ δ2 + δ2 := add_le_add hg0 hg1
        _ = δ := ENNReal.add_halves δ
    · intro f hdisj hfm hAf c δ hδ
      by_cases hδtop : δ = ∞
      · refine ⟨0, hP0, ?_⟩
        simp [hδtop]
      let δ2 : ℝ≥0∞ := δ / 2
      have hδ2 : 0 < δ2 := ENNReal.half_pos hδ.ne'
      let T : ℕ → Set α := fun N => ⋃ n : ℕ, f (n + N)
      have hTmeas : ∀ N, NullMeasurableSet (T N) μ := fun N =>
        (MeasurableSet.iUnion fun n => hfm (n + N)).nullMeasurableSet
      have hTanti : Antitone T := by
        intro N M hNM x hx
        rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
        refine Set.mem_iUnion.mpr ⟨n + (M - N), ?_⟩
        have hEq : n + (M - N) + N = n + M := by omega
        simpa [hEq] using hn
      have hTinter : ⋂ N, T N = ∅ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
        intro hall
        obtain ⟨n0, hn0⟩ := Set.mem_iUnion.mp (hall 0)
        obtain ⟨n1, hn1⟩ := Set.mem_iUnion.mp (hall (n0 + 1))
        have hne : n0 ≠ n1 + (n0 + 1) := by omega
        exact (Set.disjoint_left.mp (hdisj hne)) hn0 hn1
      obtain ⟨N, hNtail⟩ := exists_ofReal_mul_measure_rpow_le hTmeas hTanti hTinter hp
        (C := 2 * |c|) (by positivity) hδ2
      let δN : ℝ≥0∞ := δ2 / ((N + 1 : ℕ) : ℝ≥0∞)
      have hδN : 0 < δN := by
        refine ENNReal.div_pos hδ2.ne' ?_
        exact ENNReal.coe_ne_top
      have hEx : ∀ n : Fin N, ∃ g : α → ℝ, P g ∧
          eLpNorm (g - (f (n : ℕ)).indicator (fun _ => c)) pE μ ≤ δN :=
        fun n => hAf (n : ℕ) c hδN
      choose gn hPgn hgn using hEx
      let F : Set α := ⋃ n : Fin N, f (n : ℕ)
      have hFmeas : MeasurableSet F := MeasurableSet.iUnion fun n => hfm (n : ℕ)
      let G : α → ℝ := ∑ n : Fin N, gn n
      have hPG : P G := by
        have hsum : ∀ t : Finset (Fin N), P (∑ n ∈ t, gn n) := by
          intro t
          induction t using Finset.induction_on with
          | empty => simpa using hP0
          | insert a t ha ih =>
              rw [Finset.sum_insert ha]
              exact hPadd (gn a) (∑ n ∈ t, gn n) (hPgn a) ih
        simpa [G] using hsum Finset.univ
      have hFsubU : F ⊆ ⋃ n : ℕ, f n := by
        intro x hx
        rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
        exact Set.mem_iUnion.mpr ⟨n, hn⟩
      have hInd : F.indicator (fun _ => c) =
          ∑ n : Fin N, (f (n : ℕ)).indicator (fun _ => c) := by
        funext x
        by_cases hx : x ∈ F
        · rcases Set.mem_iUnion.mp hx with ⟨n0, hn0⟩
          have huniq : ∀ n : Fin N, x ∈ f (n : ℕ) → n = n0 := by
            intro n hxn
            by_contra hne
            have hne' : (n : ℕ) ≠ (n0 : ℕ) := fun h => hne (Fin.ext h)
            exact (Set.disjoint_left.mp (hdisj hne')) hxn hn0
          rw [Set.indicator_of_mem hx, Finset.sum_apply]
          rw [Finset.sum_eq_single n0]
          · rw [Set.indicator_of_mem hn0]
          · intro n _ hn
            rw [Set.indicator_of_notMem (fun h => hn (huniq n h))]
          · intro hnot
            exact absurd (Finset.mem_univ n0) hnot
        · have hnotF : ∀ n : Fin N, x ∉ f (n : ℕ) := fun n hn => hx (Set.mem_iUnion.mpr ⟨n, hn⟩)
          rw [Set.indicator_of_notMem hx, Finset.sum_apply]
          refine (Finset.sum_eq_zero fun n _ => ?_).symm
          rw [Set.indicator_of_notMem (hnotF n)]
      have hsum_err : ∑ n : Fin N, eLpNorm (gn n - (f (n : ℕ)).indicator (fun _ => c)) pE μ ≤ δ2 := by
        calc
          ∑ n : Fin N, eLpNorm (gn n - (f (n : ℕ)).indicator (fun _ => c)) pE μ
              ≤ ∑ n : Fin N, δN := Finset.sum_le_sum fun n _ => hgn n
          _ = (N : ℝ≥0∞) * δN := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ δ2 := by
            have hNle : (N : ℝ≥0∞) ≤ ((N + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.le_succ N
            calc
              (N : ℝ≥0∞) * δN ≤ ((N + 1 : ℕ) : ℝ≥0∞) * δN := by gcongr
              _ = ((N + 1 : ℕ) : ℝ≥0∞) * (δ2 / ((N + 1 : ℕ) : ℝ≥0∞)) := rfl
              _ ≤ δ2 := ENNReal.mul_div_le
      have hdecomp : G - F.indicator (fun _ => c) =
          ∑ n : Fin N, (gn n - (f (n : ℕ)).indicator (fun _ => c)) := by
        funext x
        simp only [G, Pi.sub_apply, Finset.sum_apply, hInd, Finset.sum_sub_distrib]
      have hpartial : eLpNorm (G - F.indicator (fun _ => c)) pE μ ≤ δ2 := by
        rw [hdecomp]
        exact (eLpNorm_sum_le hpE_ge_one).trans hsum_err
      let U : Set α := ⋃ n : ℕ, f n
      have hUmeas : MeasurableSet U := MeasurableSet.iUnion hfm
      have hTailSup : ∀ x, x ∉ T N →
          F.indicator (fun _ => c) x - U.indicator (fun _ => c) x = 0 := by
        intro x hx
        have hxT : ∀ n : ℕ, x ∉ f (n + N) := fun n hn => hx (Set.mem_iUnion.mpr ⟨n, hn⟩)
        by_cases hxF : x ∈ F
        · have hxU : x ∈ U := hFsubU hxF
          rw [Set.indicator_of_mem hxF, Set.indicator_of_mem hxU]
          ring
        · have hxU : x ∉ U := by
            intro hxU'
            rcases Set.mem_iUnion.mp hxU' with ⟨k, hk⟩
            by_cases hkN : k < N
            · exact hxF (Set.mem_iUnion.mpr ⟨⟨k, hkN⟩, hk⟩)
            · have hkEq : k = (k - N) + N := by omega
              exact hxT (k - N) (by rwa [hkEq] at hk)
          rw [Set.indicator_of_notMem hxF, Set.indicator_of_notMem hxU]
          ring
      have hTailBound : ∀ x, |F.indicator (fun _ => c) x - U.indicator (fun _ => c) x| ≤ 2 * |c| := by
        intro x
        have h1 : |F.indicator (fun _ => c) x| ≤ |c| := by
          by_cases hx : x ∈ F
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, abs_zero]
            exact abs_nonneg c
        have h2 : |U.indicator (fun _ => c) x| ≤ |c| := by
          by_cases hx : x ∈ U
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx, abs_zero]
            exact abs_nonneg c
        calc
          |F.indicator (fun _ => c) x - U.indicator (fun _ => c) x|
              ≤ |F.indicator (fun _ => c) x| + |U.indicator (fun _ => c) x| := by
                simpa [sub_eq_add_neg] using abs_add_le (F.indicator (fun _ => c) x)
                  (-U.indicator (fun _ => c) x)
          _ ≤ |c| + |c| := add_le_add h1 h2
          _ = 2 * |c| := by ring
      have hTail : eLpNorm (F.indicator (fun _ => c) - U.indicator (fun _ => c)) pE μ ≤ δ2 := by
        have hmeasFun : AEStronglyMeasurable
            (F.indicator (fun _ => c) - U.indicator (fun _ => c)) μ :=
          ((measurable_const.indicator hFmeas).sub (measurable_const.indicator hUmeas)).aestronglyMeasurable
        have hle := eLpNorm_le_of_forall_notMem_eq_zero hp hmeasFun (hTmeas N)
          (C := 2 * |c|) (by positivity) hTailSup hTailBound
        exact hle.trans hNtail
      have hsplit : G - U.indicator (fun _ => c) =
          (G - F.indicator (fun _ => c)) +
            (F.indicator (fun _ => c) - U.indicator (fun _ => c)) := by
        funext x
        change G x - U.indicator (fun _ => c) x =
          (G x - F.indicator (fun _ => c) x) +
            (F.indicator (fun _ => c) x - U.indicator (fun _ => c) x)
        ring
      refine ⟨G, hPG, ?_⟩
      rw [hsplit]
      calc
        eLpNorm ((G - F.indicator (fun _ => c)) +
            (F.indicator (fun _ => c) - U.indicator (fun _ => c))) pE μ
            ≤ eLpNorm (G - F.indicator (fun _ => c)) pE μ +
              eLpNorm (F.indicator (fun _ => c) - U.indicator (fun _ => c)) pE μ :=
          eLpNorm_add_le hpE_ge_one
        _ ≤ δ2 + δ2 := add_le_add hpartial hTail
        _ = δ := ENNReal.add_halves δ
  have hV_Lp : MemLp V pE μ := by
    simpa [pE] using hVmem
  have h0 : ∀ (c : ℝ) ⦃B : Set α⦄, MeasurableSet B → μ B < ∞ →
      ∀ {ε' : ℝ≥0∞}, ε' ≠ 0 →
        ∃ g : α → ℝ, eLpNorm (g - B.indicator (fun _ => c)) pE μ ≤ ε' ∧ P g := by
    intro c B hB hμB ε' hε'
    obtain ⟨h, hPh, hh⟩ := hAll B hB c (δ := ε') (pos_iff_ne_zero.mpr hε')
    exact ⟨h, hh, hPh⟩
  have h1 : ∀ f g : α → ℝ, P f → P g → P (f + g) := fun f g hPf hPg => hPadd f g hPf hPg
  have hε_ne : ε ≠ 0 := hε.ne'
  obtain ⟨g, hgerr, hPg⟩ := MemLp.induction_dense (μ := μ) (p := pE) ENNReal.ofReal_ne_top P
    h0 h1 hV_Lp hε_ne
  exact ⟨g, hPg, hgerr⟩

end Kallenberg.Internal.Semimartingales
