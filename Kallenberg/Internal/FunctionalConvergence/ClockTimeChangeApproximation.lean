/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.FunctionalConvergence.EmbeddingBrownianPaths
public import Kallenberg.Internal.FunctionalConvergence.EmbeddingClocks
public import Kallenberg.Internal.FunctionalConvergence.ClockTimeChange
public import Kallenberg.Internal.FunctionalConvergence.ModulusContinuityChecks
public import Kallenberg.Internal.Brownian.Reflection
public import Kallenberg.Internal.Supplements.BrownianBridge

/-! # Auxiliary results: From close time scales to close paths

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SmallJumps`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### Deterministic comparison of a clock time change with the path -/

/-- Step for [kallenberg2021], Theorem 22.17: let the sequence `x`, with small increments, be the
values of a continuous path `w` at the times `u k`, up to the constant `x 0`. If, until the
quadratic variation of `x` exceeds `2`, it is within `r` of the times `u k` and of a clock `C`, then
up to the time `1` and the limit of `C`, the time change of `x` by `C` is within the modulus of
continuity of `w` on `[0, 2]` at scale `3 r` of the path `w`. -/
theorem enorm_clockTimeChange_sub_le_modulusOfContinuityOn
    {x : ℕ → ℝ} {w : ℝ≥0 → ℝ} {u : ℕ → ℝ≥0} {r : ℝ≥0} {C : ℕ → ℝ≥0∞}
    (hC_mono : Monotone C) (hC0 : C 0 = 0) (hu : Monotone u) (hw : Continuous w)
    (hx : ∀ k, x k - x 0 = w (u k)) (hr4 : r < 1 / 4)
    (hstep : ∀ k, ‖x (k + 1) - x k‖ₑ ^ 2 ≤ (r : ℝ≥0∞))
    (huQ : ∀ k, (∀ j < k, pathQuadraticVariation x j ≤ 2) →
      edist (u k : ℝ≥0∞) (pathQuadraticVariation x k) ≤ (r : ℝ≥0∞))
    (hQC : ∀ k, (∀ j < k, pathQuadraticVariation x j ≤ 2) →
      edist (pathQuadraticVariation x k) (C k) ≤ (r : ℝ≥0∞)) :
    ∀ s : ℝ≥0, (s : ℝ≥0∞) ≤ min (⨆ k, C k) 1 →
      ‖clockTimeChange (fun k (_ : Unit) ↦ C k) (fun k (_ : Unit) ↦ x k) s () - w s‖ₑ ≤
        modulusOfContinuityOn (Set.Icc 0 2) w (3 * (r : ℝ)) := by
  intro s hs
  have hs_top : (s : ℝ≥0∞) ≤ ⨆ k, C k := le_trans hs (min_le_left _ _)
  have hs1_top : (s : ℝ≥0∞) ≤ 1 := le_trans hs (min_le_right _ _)
  have hs1 : s ≤ 1 := by simpa using hs1_top
  have hsr_lt : s + r < 2 := by
    have : (s : ℝ) + (r : ℝ) < 2 := by
      have hs1r : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
      have hr4r : (r : ℝ) < 1 / 4 := by exact_mod_cast hr4
      linarith
    exact_mod_cast this
  have hsr_lt_top : (s : ℝ≥0∞) + (r : ℝ≥0∞) < 2 := by
    rw [← ENNReal.coe_add, ← ENNReal.coe_ofNat]
    exact ENNReal.coe_lt_coe.mpr hsr_lt
  have hs_mem : s ∈ Set.Icc (0 : ℝ≥0) 2 := ⟨zero_le, hs1.trans (by norm_num)⟩
  rcases exists_le_lt_or_forall_le (C := fun k (_ : Unit) ↦ C k) (ω := ())
      (by simpa using hC0) s with ⟨k, hk1, hk2⟩ | hkall
  · -- the time lies between two consecutive values of the clock
    have hQ_all : ∀ j < k + 1, pathQuadraticVariation x j ≤ 2 := by
      by_contra hcon
      rw [not_forall] at hcon
      obtain ⟨j, hj⟩ := hcon
      rw [not_forall] at hj
      obtain ⟨hjlt, hj2nle⟩ := hj
      have hj2 : 2 < pathQuadraticVariation x j := not_le.mp hj2nle
      have hex : ∃ m, 2 < pathQuadraticVariation x m := ⟨j, hj2⟩
      let m := Nat.find hex
      have hm_spec : 2 < pathQuadraticVariation x m := Nat.find_spec hex
      have hm_le_j : m ≤ j := Nat.find_min' hex hj2
      have hm_le_k : m ≤ k := le_trans hm_le_j (Nat.lt_succ_iff.mp hjlt)
      have hm_lt : ∀ i < m, pathQuadraticVariation x i ≤ 2 := fun i hi ↦
        not_lt.mp (Nat.find_min hex hi)
      have hQm_le : pathQuadraticVariation x m ≤ (r : ℝ≥0∞) + C m :=
        (ENNReal.edist_le_iff_le_add_left _ _ _).1 (hQC m hm_lt) |>.1
      have hCm_le_s : C m ≤ (s : ℝ≥0∞) := le_trans (hC_mono hm_le_k) hk1
      have hQm_le_sr : pathQuadraticVariation x m ≤ (s : ℝ≥0∞) + (r : ℝ≥0∞) := by
        calc
          pathQuadraticVariation x m ≤ (r : ℝ≥0∞) + C m := hQm_le
          _ ≤ (r : ℝ≥0∞) + (s : ℝ≥0∞) := add_le_add_right hCm_le_s _
          _ = (s : ℝ≥0∞) + (r : ℝ≥0∞) := add_comm _ _
      exact (not_lt_of_ge hm_spec.le) (lt_of_le_of_lt hQm_le_sr hsr_lt_top)
    have hQk : ∀ j < k, pathQuadraticVariation x j ≤ 2 := fun j hj ↦ hQ_all j (by omega)
    have huQ_k : edist (u k : ℝ≥0∞) (pathQuadraticVariation x k) ≤ (r : ℝ≥0∞) := huQ k hQk
    have hQC_k : edist (pathQuadraticVariation x k) (C k) ≤ (r : ℝ≥0∞) := hQC k hQk
    have hQC_k1 : edist (pathQuadraticVariation x (k + 1)) (C (k + 1)) ≤ (r : ℝ≥0∞) := hQC (k + 1) hQ_all
    have huk_le_Qk : (u k : ℝ≥0∞) ≤ pathQuadraticVariation x k + (r : ℝ≥0∞) :=
      (ENNReal.edist_le_iff_le_add_right _ _ _).1 huQ_k |>.1
    have hQk_le_uk : pathQuadraticVariation x k ≤ (u k : ℝ≥0∞) + (r : ℝ≥0∞) :=
      (ENNReal.edist_le_iff_le_add_right _ _ _).1 huQ_k |>.2
    have hQk_le_Ck : pathQuadraticVariation x k ≤ C k + (r : ℝ≥0∞) :=
      (ENNReal.edist_le_iff_le_add_right _ _ _).1 hQC_k |>.1
    have hCk1_le_Qk1 : C (k + 1) ≤ pathQuadraticVariation x (k + 1) + (r : ℝ≥0∞) :=
      (ENNReal.edist_le_iff_le_add_right _ _ _).1 hQC_k1 |>.2
    have hQk_le_sr : pathQuadraticVariation x k ≤ (s : ℝ≥0∞) + (r : ℝ≥0∞) := by
      calc
        pathQuadraticVariation x k ≤ C k + (r : ℝ≥0∞) := hQk_le_Ck
        _ ≤ (s : ℝ≥0∞) + (r : ℝ≥0∞) := add_le_add_left hk1 _
    have huk_le : u k ≤ s + (r + r) := by
      have htop : (u k : ℝ≥0∞) ≤ (s : ℝ≥0∞) + ((r + r : ℝ≥0) : ℝ≥0∞) := by
        calc
          (u k : ℝ≥0∞) ≤ pathQuadraticVariation x k + (r : ℝ≥0∞) := huk_le_Qk
          _ ≤ ((s : ℝ≥0∞) + (r : ℝ≥0∞)) + (r : ℝ≥0∞) := add_le_add_left hQk_le_sr _
          _ = (s : ℝ≥0∞) + ((r + r : ℝ≥0) : ℝ≥0∞) := by
            rw [add_assoc, ENNReal.coe_add]
      rw [← ENNReal.coe_add] at htop
      exact ENNReal.coe_le_coe.mp htop
    have hrr_le : r + r ≤ 3 * r := by
      have hr0r : (0 : ℝ) ≤ (r : ℝ) := r.coe_nonneg
      have : (r : ℝ) + (r : ℝ) ≤ 3 * (r : ℝ) := by linarith
      exact_mod_cast this
    have huk_le3 : u k ≤ s + 3 * r := huk_le.trans (add_le_add_right hrr_le s)
    have hQk1_le : pathQuadraticVariation x (k + 1) ≤ pathQuadraticVariation x k + (r : ℝ≥0∞) := by
      rw [pathQuadraticVariation_succ]
      exact add_le_add_right (hstep k) (pathQuadraticVariation x k)
    have hs_le_top : (s : ℝ≥0∞) ≤ (u k : ℝ≥0∞) + ((3 * r : ℝ≥0) : ℝ≥0∞) := by
      calc
        (s : ℝ≥0∞) ≤ C (k + 1) := le_of_lt hk2
        _ ≤ pathQuadraticVariation x (k + 1) + (r : ℝ≥0∞) := hCk1_le_Qk1
        _ ≤ (pathQuadraticVariation x k + (r : ℝ≥0∞)) + (r : ℝ≥0∞) := add_le_add_left hQk1_le _
        _ ≤ (((u k : ℝ≥0∞) + (r : ℝ≥0∞)) + (r : ℝ≥0∞)) + (r : ℝ≥0∞) :=
          add_le_add_left (add_le_add_left hQk_le_uk _) _
        _ = (u k : ℝ≥0∞) + ((3 * r : ℝ≥0) : ℝ≥0∞) := by
          rw [show (3 * r : ℝ≥0) = r + r + r by ring, ENNReal.coe_add, ENNReal.coe_add]
          abel
    have hs_le3 : s ≤ u k + 3 * r := by
      rw [← ENNReal.coe_add] at hs_le_top
      exact ENNReal.coe_le_coe.mp hs_le_top
    have hu_le2 : u k ≤ 2 := by
      have h1 : s + (r + r) ≤ (1 : ℝ≥0) + (r + r) := add_le_add_left hs1 (r + r)
      have h2 : (1 : ℝ≥0) + (r + r) < 2 := by
        have : (1 : ℝ) + ((r : ℝ) + (r : ℝ)) < 2 := by
          have hr4r : (r : ℝ) < 1 / 4 := by exact_mod_cast hr4
          linarith
        exact_mod_cast this
      exact (huk_le.trans h1).trans h2.le
    have hu_mem : u k ∈ Set.Icc (0 : ℝ≥0) 2 := ⟨zero_le, hu_le2⟩
    have hdist : dist (u k) s ≤ 3 * (r : ℝ) := by
      rw [NNReal.dist_eq, abs_le]
      constructor
      · have h : (s : ℝ) ≤ (u k : ℝ) + 3 * (r : ℝ) := by exact_mod_cast hs_le3
        linarith
      · have h : (u k : ℝ) ≤ (s : ℝ) + 3 * (r : ℝ) := by exact_mod_cast huk_le3
        linarith
    have hmod := edist_le_modulusOfContinuityOn (x := w) (K := Set.Icc (0 : ℝ≥0) 2)
      hu_mem hs_mem hdist
    have hct : clockTimeChange (fun k (_ : Unit) ↦ C k) (fun k (_ : Unit) ↦ x k) s () =
        x k - x 0 :=
      clockTimeChange_eq_sub_of_le_of_lt (M := fun k (_ : Unit) ↦ x k)
        (C := fun k (_ : Unit) ↦ C k) (ω := ()) (by simpa using hC_mono) hk1 hk2
    rw [hct, hx k]
    simpa [edist_eq_enorm_sub] using hmod
  · -- the time is at or beyond the limit of the clock
    have hQall : ∀ j, pathQuadraticVariation x j ≤ 2 := by
      intro j
      by_contra hj
      have hj2 : 2 < pathQuadraticVariation x j := not_le.mp hj
      have hex : ∃ m, 2 < pathQuadraticVariation x m := ⟨j, hj2⟩
      let m := Nat.find hex
      have hm_spec : 2 < pathQuadraticVariation x m := Nat.find_spec hex
      have hm_lt : ∀ i < m, pathQuadraticVariation x i ≤ 2 := fun i hi ↦
        not_lt.mp (Nat.find_min hex hi)
      have hQm_le : pathQuadraticVariation x m ≤ (r : ℝ≥0∞) + C m :=
        (ENNReal.edist_le_iff_le_add_left _ _ _).1 (hQC m hm_lt) |>.1
      have hCm_le_s : C m ≤ (s : ℝ≥0∞) := hkall m
      have hQm_le_sr : pathQuadraticVariation x m ≤ (s : ℝ≥0∞) + (r : ℝ≥0∞) := by
        calc
          pathQuadraticVariation x m ≤ (r : ℝ≥0∞) + C m := hQm_le
          _ ≤ (r : ℝ≥0∞) + (s : ℝ≥0∞) := add_le_add_right hCm_le_s _
          _ = (s : ℝ≥0∞) + (r : ℝ≥0∞) := add_comm _ _
      exact (not_lt_of_ge hm_spec.le) (lt_of_le_of_lt hQm_le_sr hsr_lt_top)
    have huQ_all : ∀ k, edist (u k : ℝ≥0∞) (pathQuadraticVariation x k) ≤ (r : ℝ≥0∞) :=
      fun k ↦ huQ k (fun j _ ↦ hQall j)
    have hQC_all : ∀ k, edist (pathQuadraticVariation x k) (C k) ≤ (r : ℝ≥0∞) :=
      fun k ↦ hQC k (fun j _ ↦ hQall j)
    have hQk_le_uk : ∀ k, pathQuadraticVariation x k ≤ (u k : ℝ≥0∞) + (r : ℝ≥0∞) := fun k ↦
      (ENNReal.edist_le_iff_le_add_right _ _ _).1 (huQ_all k) |>.2
    have hCk_le_Qk : ∀ k, C k ≤ pathQuadraticVariation x k + (r : ℝ≥0∞) := fun k ↦
      (ENNReal.edist_le_iff_le_add_right _ _ _).1 (hQC_all k) |>.2
    have hu_le_s2r : ∀ k, u k ≤ s + (r + r) := by
      intro k
      have hQk_le_Ck : pathQuadraticVariation x k ≤ C k + (r : ℝ≥0∞) := by
        exact (ENNReal.edist_le_iff_le_add_right _ _ _).1 (hQC_all k) |>.1
      have hQk_le_sr : pathQuadraticVariation x k ≤ (s : ℝ≥0∞) + (r : ℝ≥0∞) := by
        calc
          pathQuadraticVariation x k ≤ C k + (r : ℝ≥0∞) := hQk_le_Ck
          _ ≤ (s : ℝ≥0∞) + (r : ℝ≥0∞) := add_le_add_left (hkall k) _
      have htop : (u k : ℝ≥0∞) ≤ (s : ℝ≥0∞) + ((r + r : ℝ≥0) : ℝ≥0∞) := by
        calc
          (u k : ℝ≥0∞) ≤ pathQuadraticVariation x k + (r : ℝ≥0∞) :=
            (ENNReal.edist_le_iff_le_add_right _ _ _).1 (huQ_all k) |>.1
          _ ≤ ((s : ℝ≥0∞) + (r : ℝ≥0∞)) + (r : ℝ≥0∞) := add_le_add_left hQk_le_sr _
          _ = (s : ℝ≥0∞) + ((r + r : ℝ≥0) : ℝ≥0∞) := by
            rw [add_assoc, ENNReal.coe_add]
      rw [← ENNReal.coe_add] at htop
      exact ENNReal.coe_le_coe.mp htop
    let ur : ℕ → ℝ := fun k ↦ (u k : ℝ)
    have hur_mono : Monotone ur := fun m n hmn ↦ by
      exact_mod_cast hu hmn
    have hur_bdd : BddAbove (Set.range ur) := by
      refine ⟨(s : ℝ) + 2 * (r : ℝ), ?_⟩
      rintro _ ⟨k, rfl⟩
      have hk : u k ≤ s + (r + r) := hu_le_s2r k
      have hk' : (u k : ℝ) ≤ (s : ℝ) + ((r : ℝ) + (r : ℝ)) := by exact_mod_cast hk
      linarith
    let v : ℝ := ⨆ k, ur k
    have hv_nonneg : 0 ≤ v := by
      have h0 : ur 0 ≤ v := le_ciSup hur_bdd 0
      have hur0 : 0 ≤ ur 0 := by simp [ur]
      exact hur0.trans h0
    let vNN : ℝ≥0 := ⟨v, hv_nonneg⟩
    have hv_coe : (vNN : ℝ) = v := rfl
    have hu_tendsto_real : Tendsto ur atTop (𝓝 (vNN : ℝ)) := by
      have h := tendsto_atTop_ciSup hur_mono hur_bdd
      simpa [v, vNN, hv_coe] using h
    have hu_tendsto : Tendsto u atTop (𝓝 vNN) := NNReal.tendsto_coe.mp hu_tendsto_real
    have hx_tendsto : Tendsto (fun k ↦ x k) atTop (𝓝 (w vNN + x 0)) := by
      have hdiff : Tendsto (fun k ↦ x k - x 0) atTop (𝓝 (w vNN)) := by
        have h := (hw.tendsto vNN).comp hu_tendsto
        exact h.congr fun k ↦ (hx k).symm
      have hadd := hdiff.add_const (x 0)
      have hEq : (fun k ↦ x k) = fun k ↦ (x k - x 0) + x 0 := by
        funext k; ring
      rw [hEq]
      simpa [add_comm] using hadd
    have hct : clockTimeChange (fun k (_ : Unit) ↦ C k) (fun k (_ : Unit) ↦ x k) s () =
        w vNN := by
      have h := clockTimeChange_eq_sub_of_tendsto (M := fun k (_ : Unit) ↦ x k)
        (C := fun k (_ : Unit) ↦ C k) (ω := ()) (t := s) hkall hx_tendsto
      rw [h]
      ring
    have hv_le_s : vNN ≤ s + (r + r) := by
      have hle : v ≤ (s : ℝ) + ((r : ℝ) + (r : ℝ)) := by
        refine ciSup_le fun k ↦ ?_
        have hk : u k ≤ s + (r + r) := hu_le_s2r k
        have hk' : (u k : ℝ) ≤ (s : ℝ) + ((r : ℝ) + (r : ℝ)) := by exact_mod_cast hk
        simpa [ur] using hk'
      have hle' : (vNN : ℝ) ≤ (s : ℝ) + ((r : ℝ) + (r : ℝ)) := hle
      have : (vNN : ℝ) ≤ (s : ℝ) + ((r + r : ℝ≥0) : ℝ) := by
        simpa using hle'
      exact_mod_cast this
    have hCsup : (⨆ k, C k) = (s : ℝ≥0∞) :=
      le_antisymm (iSup_le fun k ↦ hkall k) hs_top
    have hCk_le_v : ∀ k, C k ≤ ((vNN + (r + r) : ℝ≥0) : ℝ≥0∞) := by
      intro k
      have h1 : C k ≤ pathQuadraticVariation x k + (r : ℝ≥0∞) := hCk_le_Qk k
      have h2 : pathQuadraticVariation x k ≤ (u k : ℝ≥0∞) + (r : ℝ≥0∞) := hQk_le_uk k
      have h3 : (u k : ℝ≥0∞) ≤ (vNN : ℝ≥0∞) := by
        have hkreal : (u k : ℝ) ≤ (vNN : ℝ) := le_ciSup hur_bdd k
        have hk : u k ≤ vNN := NNReal.coe_le_coe.mp hkreal
        exact_mod_cast hk
      have htop : C k ≤ (vNN : ℝ≥0∞) + ((r + r : ℝ≥0) : ℝ≥0∞) := by
        calc
          C k ≤ pathQuadraticVariation x k + (r : ℝ≥0∞) := h1
          _ ≤ ((u k : ℝ≥0∞) + (r : ℝ≥0∞)) + (r : ℝ≥0∞) := add_le_add_left h2 _
          _ ≤ ((vNN : ℝ≥0∞) + (r : ℝ≥0∞)) + (r : ℝ≥0∞) :=
            add_le_add_left (add_le_add_left h3 _) _
          _ = (vNN : ℝ≥0∞) + ((r + r : ℝ≥0) : ℝ≥0∞) := by
            rw [add_assoc, ENNReal.coe_add]
      rw [← ENNReal.coe_add] at htop
      simpa [add_comm] using htop
    have hs_le_v : s ≤ vNN + (r + r) := by
      have htop : (s : ℝ≥0∞) ≤ ((vNN + (r + r) : ℝ≥0) : ℝ≥0∞) := by
        rw [← hCsup]
        exact iSup_le hCk_le_v
      exact ENNReal.coe_le_coe.mp htop
    have hv_le2 : vNN ≤ 2 := by
      have h1 : s + (r + r) ≤ (1 : ℝ≥0) + (r + r) := add_le_add_left hs1 (r + r)
      have h2 : (1 : ℝ≥0) + (r + r) < 2 := by
        have : (1 : ℝ) + ((r : ℝ) + (r : ℝ)) < 2 := by
          have hr4r : (r : ℝ) < 1 / 4 := by exact_mod_cast hr4
          linarith
        exact_mod_cast this
      exact (hv_le_s.trans h1).trans h2.le
    have hv_mem : vNN ∈ Set.Icc (0 : ℝ≥0) 2 := ⟨zero_le, hv_le2⟩
    have hdist_vs : dist vNN s ≤ 3 * (r : ℝ) := by
      have hr0r : (0 : ℝ) ≤ (r : ℝ) := r.coe_nonneg
      rw [NNReal.dist_eq, abs_le]
      constructor
      · have h : (s : ℝ) ≤ (vNN : ℝ) + ((r : ℝ) + (r : ℝ)) := by
          have := hs_le_v
          exact_mod_cast this
        linarith
      · have h : (vNN : ℝ) ≤ (s : ℝ) + ((r : ℝ) + (r : ℝ)) := by
          have := hv_le_s
          exact_mod_cast this
        linarith
    have hmod := edist_le_modulusOfContinuityOn (x := w) (K := Set.Icc (0 : ℝ≥0) 2)
      hv_mem hs_mem hdist_vs
    rw [hct]
    simpa [edist_eq_enorm_sub] using hmod

/-! ### Probability comparison with a Brownian motion -/

/-- For a process with continuous paths, the modulus of continuity on `[0, 2]` is measurable. -/
private lemma measurable_modulusOfContinuityOn_comp {Ω : Type*} {m : MeasurableSpace Ω}
    {Y : ℝ≥0 → Ω → ℝ} (hYm : ∀ t, Measurable (Y t))
    (hYc : ∀ ω, Continuous fun t ↦ Y t ω) (h : ℝ) :
    Measurable fun ω ↦ modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2) (fun t ↦ Y t ω) h := by
  have h' : Measurable fun ω ↦ modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2) (⟨fun t ↦ Y t ω, hYc ω⟩ : C(ℝ≥0, ℝ)) h :=
    (continuous_modulusOfContinuityOn (K := Set.Icc (0 : ℝ≥0) 2) isCompact_Icc h).measurable.comp
      (measurable_continuousMap_of_eval (𝓖 := m) hYm)
  simpa using h'

/-- For a process with continuous paths, the probability that the modulus of continuity on
`[0, 2]` at scale `3r` exceeds `ε` tends to `0` as `r → 0`. -/
private lemma tendsto_measure_modulus_zero {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ}
    (hYm : ∀ t, Measurable (Y t)) (hYc : ∀ ω, Continuous fun t ↦ Y t ω) :
    ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun r : ℝ≥0 ↦ P {ω | ε ≤
        modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2) (fun t ↦ Y t ω) (3 * (r : ℝ))})
        (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
  intro ε hε
  have hcomp : Tendsto (fun r : ℝ≥0 ↦ (3 : ℝ) * (r : ℝ))
      (𝓝[>] (0 : ℝ≥0)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      (fun r : ℝ≥0 ↦ (3 : ℝ) * (r : ℝ)) ?_ ?_
    · have hc : Continuous fun r : ℝ≥0 ↦ (3 : ℝ) * (r : ℝ) :=
        continuous_const.mul continuous_subtype_val
      have hc0 : Tendsto (fun r : ℝ≥0 ↦ (3 : ℝ) * (r : ℝ)) (𝓝 (0 : ℝ≥0)) (𝓝 (0 : ℝ)) := by
        simpa using hc.tendsto (0 : ℝ≥0)
      exact hc0.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ≥0) ≤ 𝓝 (0 : ℝ≥0))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : (0 : ℝ) < (r : ℝ) := hr
      change (0 : ℝ) < (3 : ℝ) * (r : ℝ)
      exact mul_pos (by norm_num) hr'
  have hω : ∀ ω, Tendsto (fun r : ℝ≥0 ↦
      modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2) (fun t ↦ Y t ω) (3 * (r : ℝ)))
      (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := fun ω ↦
    (tendsto_modulusOfContinuityOn (K := Set.Icc (0 : ℝ≥0) 2) isCompact_Icc
      (hYc ω).continuousOn).comp hcomp
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  let rk : ℕ → ℝ≥0 := fun k ↦ ((k : ℝ≥0) + 1)⁻¹
  have hrk_pos : ∀ k, 0 < rk k := by
    intro k
    simp only [rk]
    positivity
  have hrk_tendsto : Tendsto rk atTop (𝓝 0) := by
    have hrk_real : Tendsto (fun k : ℕ ↦ ((rk k : ℝ))) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have h2 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (1 : ℝ) h1
      have h : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp h2
      refine h.congr fun k ↦ ?_
      simp only [rk, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
    exact NNReal.tendsto_coe.mp hrk_real
  have hrk_tendsto' : Tendsto rk atTop (𝓝[>] (0 : ℝ≥0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within rk hrk_tendsto
      (Eventually.of_forall hrk_pos)
  let s : ℕ → Set Ω := fun k ↦ {ω | ε ≤
      modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2) (fun t ↦ Y t ω) (3 * (rk k : ℝ))}
  have hs_meas : ∀ k, NullMeasurableSet (s k) P := by
    intro k
    have hmod : Measurable fun ω ↦
        modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2) (fun t ↦ Y t ω) (3 * (rk k : ℝ)) :=
      measurable_modulusOfContinuityOn_comp hYm hYc _
    exact (measurableSet_le measurable_const hmod).nullMeasurableSet
  have hrk_anti : Antitone rk := by
    intro i j hij
    have h : (i : ℝ≥0) + 1 ≤ (j : ℝ≥0) + 1 := by
      exact_mod_cast Nat.succ_le_succ hij
    exact inv_anti₀ (by positivity) h
  have hs_anti : Antitone s := by
    intro i j hij ω hω
    simp only [s, Set.mem_ofPred_eq] at hω ⊢
    refine hω.trans ?_
    refine modulusOfContinuityOn_mono Set.Subset.rfl ?_
    have hri : (rk j : ℝ) ≤ (rk i : ℝ) := by exact_mod_cast hrk_anti hij
    nlinarith
  have hs_inter : (⋂ k, s k) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro h
    have hlim := (hω ω).comp hrk_tendsto'
    have hε2_pos : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
    let δ0 : ℝ≥0∞ := min (1 / 2) (ε / 2)
    have hδ0_pos : 0 < δ0 := lt_min (by norm_num) hε2_pos
    have hδ0_lt : δ0 < ε := by
      by_cases hεtop : ε = ⊤
      · simp [δ0, hεtop]
      · have h2 : ε / 2 < ε := by
          rw [ENNReal.div_lt_iff (Or.inr hε.ne')
            (Or.inl (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))]
          rw [mul_comm, two_mul]
          exact ENNReal.lt_add_right hεtop hε.ne'
        exact lt_of_le_of_lt (min_le_right _ _) h2
    have hev := ENNReal.tendsto_nhds_zero.mp hlim δ0 hδ0_pos
    obtain ⟨k, hk⟩ := hev.exists
    exact (not_lt_of_ge (h k)) (lt_of_le_of_lt hk hδ0_lt)
  have hs_fin : ∃ k, P (s k) ≠ ∞ := by
    refine ⟨0, ?_⟩
    exact ((measure_mono (Set.subset_univ _)).trans_lt (measure_lt_top P Set.univ)).ne
  have hlim_meas : Tendsto (fun k ↦ P (s k)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P) (s := s) hs_meas hs_anti hs_fin
    rw [hs_inter, measure_empty] at h
    simpa only [Function.comp_def] using h
  have hev := ENNReal.tendsto_nhds_zero.mp hlim_meas δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hIio : {r : ℝ≥0 | r < rk N} ∈ 𝓝 (0 : ℝ≥0) := Iio_mem_nhds (hrk_pos N)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hIio] with r hr_lt
  refine (measure_mono ?_).trans (hN N le_rfl)
  intro ω hω
  simp only [s, Set.mem_ofPred_eq] at hω ⊢
  refine hω.trans ?_
  refine modulusOfContinuityOn_mono Set.Subset.rfl ?_
  have hr_le : (r : ℝ) ≤ (rk N : ℝ) := by exact_mod_cast le_of_lt hr_lt
  nlinarith

/-- The modulus of continuity of a Brownian motion on `[0, 2]` has the same law for any two
Brownian motions, once written through their continuous modifications. -/
private lemma measure_modulus_eq_of_identDistrib
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {B : ℝ≥0 → Ω → ℝ} {B' : ℝ≥0 → Ω' → ℝ}
    {Y : ℝ≥0 → Ω → ℝ} {Y' : ℝ≥0 → Ω' → ℝ}
    (hYB : ∀ᵐ ω ∂P, ∀ t, Y t ω = B t ω)
    (hY'B' : ∀ᵐ ω ∂P', ∀ t, Y' t ω = B' t ω)
    (hYm : ∀ t, Measurable (Y t)) (hYc : ∀ ω, Continuous fun t ↦ Y t ω)
    (hY'm : ∀ t, Measurable (Y' t)) (hY'c : ∀ ω, Continuous fun t ↦ Y' t ω)
    (hId : IdentDistrib (fun ω (t : ℝ≥0) ↦ Y t ω) (fun ω (t : ℝ≥0) ↦ Y' t ω) P P')
    (r : ℝ≥0) (ε : ℝ≥0∞) :
    P {ω | ε ≤ modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2)
        (fun t ↦ B t ω) (3 * (r : ℝ))} =
      P' {ω | ε ≤ modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2)
        (fun t ↦ B' t ω) (3 * (r : ℝ))} := by
  let Z : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ Y t ω, hYc ω⟩
  let Z' : Ω' → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ Y' t ω, hY'c ω⟩
  have hZ : Measurable Z := measurable_continuousMap_of_eval (𝓖 := m) hYm
  have hZ' : Measurable Z' := measurable_continuousMap_of_eval (𝓖 := m') hY'm
  have hν : P.map Z = P'.map Z' := by
    refine measure_ext_of_comap_eq comap_continuousMap_eval ?_
    have hcomp : (fun (f : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ f t) ∘ Z =
        fun ω (t : ℝ≥0) ↦ Y t ω := by
      funext ω t; rfl
    have hcomp' : (fun (f : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ f t) ∘ Z' =
        fun ω (t : ℝ≥0) ↦ Y' t ω := by
      funext ω t; rfl
    calc
      (P.map Z).map (fun (f : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ f t)
          = P.map ((fun (f : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ f t) ∘ Z) := by
              rw [Measure.map_map measurable_continuousMap_eval hZ]
      _ = P.map (fun ω (t : ℝ≥0) ↦ Y t ω) := by rw [hcomp]
      _ = P'.map (fun ω (t : ℝ≥0) ↦ Y' t ω) := hId.map_eq
      _ = P'.map ((fun (f : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ f t) ∘ Z') := by rw [hcomp']
      _ = (P'.map Z').map (fun (f : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ f t) := by
              rw [Measure.map_map measurable_continuousMap_eval hZ']
  let T : Set C(ℝ≥0, ℝ) :=
    {f | ε ≤ modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2) f (3 * (r : ℝ))}
  have hT_meas : MeasurableSet T := by
    have hcont : Continuous fun f : C(ℝ≥0, ℝ) ↦
        modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2) f (3 * (r : ℝ)) :=
      continuous_modulusOfContinuityOn isCompact_Icc _
    exact measurableSet_le measurable_const hcont.measurable
  have hBY : P {ω | ε ≤ modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2)
        (fun t ↦ B t ω) (3 * (r : ℝ))} =
      P {ω | ε ≤ modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2)
        (fun t ↦ Y t ω) (3 * (r : ℝ))} := by
    refine measure_congr ?_
    filter_upwards [hYB] with ω hω
    have hfun : (fun t ↦ B t ω) = fun t ↦ Y t ω := funext fun t ↦ (hω t).symm
    simp only [hfun]
  have hBY' : P' {ω | ε ≤ modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2)
        (fun t ↦ B' t ω) (3 * (r : ℝ))} =
      P' {ω | ε ≤ modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2)
        (fun t ↦ Y' t ω) (3 * (r : ℝ))} := by
    refine measure_congr ?_
    filter_upwards [hY'B'] with ω hω
    have hfun : (fun t ↦ B' t ω) = fun t ↦ Y' t ω := funext fun t ↦ (hω t).symm
    simp only [hfun]
  have hZY : P {ω | ε ≤ modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2)
        (fun t ↦ Y t ω) (3 * (r : ℝ))} = (P.map Z) T := by
    rw [Measure.map_apply hZ hT_meas]
    rfl
  have hZY' : P' {ω | ε ≤ modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2)
        (fun t ↦ Y' t ω) (3 * (r : ℝ))} = (P'.map Z') T := by
    rw [Measure.map_apply hZ' hT_meas]
    rfl
  rw [hBY, hZY, hν, ← hZY', ← hBY']

/-- Deterministic comparison of a clock time change with the path, under the pointwise
conditions of the embedding theorem. -/
private lemma runningSup_clock_le_modulus_of_good
    {Ω : Type*} {M : ℕ → Ω → ℝ} {C : ℕ → Ω → ℝ≥0∞} {B : ℝ≥0 → Ω → ℝ}
    {τ : ℕ → Ω → ℝ≥0} {ω : Ω} {r : ℝ≥0}
    (hC_mono : Monotone fun k ↦ C k ω) (hC0 : C 0 ω = 0)
    (hτ : Monotone fun k ↦ τ k ω) (hBcont : Continuous fun t ↦ B t ω)
    (hemb : ∀ k, M k ω - M 0 ω = B (τ k ω) ω)
    (hr4 : r < 1 / 4)
    (hJ : (⨆ k, ‖M (k + 1) ω - M k ω‖ₑ) < ((NNReal.sqrt r : ℝ≥0) : ℝ≥0∞))
    (hD : (⨆ (k : ℕ) (_ : ∀ j < k, discreteQuadraticVariation M j ω ≤ 2),
        max (edist (τ k ω : ℝ≥0∞) (discreteQuadraticVariation M k ω))
            (edist (discreteQuadraticVariation M k ω) (C k ω))) < (r : ℝ≥0∞)) :
    runningSup (fun t ω' ↦ clockTimeChange C M t ω' - B t ω')
        (min (⨆ k, C k ω) 1).toNNReal ω ≤
      modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2) (fun t ↦ B t ω) (3 * (r : ℝ)) := by
  let x : ℕ → ℝ := fun k ↦ M k ω
  let w : ℝ≥0 → ℝ := fun t ↦ B t ω
  let u : ℕ → ℝ≥0 := fun k ↦ τ k ω
  have hstep : ∀ k, ‖x (k + 1) - x k‖ₑ ^ 2 ≤ (r : ℝ≥0∞) := by
    intro k
    have hle : ‖M (k + 1) ω - M k ω‖ₑ ≤ ⨆ k, ‖M (k + 1) ω - M k ω‖ₑ :=
      le_iSup (fun k ↦ ‖M (k + 1) ω - M k ω‖ₑ) k
    have hlt : ‖x (k + 1) - x k‖ₑ < ((NNReal.sqrt r : ℝ≥0) : ℝ≥0∞) := lt_of_le_of_lt hle hJ
    have hsq : ((NNReal.sqrt r : ℝ≥0) : ℝ≥0∞) ^ 2 = (r : ℝ≥0∞) := by
      rw [← ENNReal.coe_pow, NNReal.sq_sqrt]
    rw [← hsq]
    exact le_of_lt (ENNReal.pow_lt_pow_left (by norm_num : 2 ≠ 0) hlt)
  have huQ : ∀ k, (∀ j < k, pathQuadraticVariation x j ≤ 2) →
      edist (u k : ℝ≥0∞) (pathQuadraticVariation x k) ≤ (r : ℝ≥0∞) := by
    intro k hk
    have hk' : ∀ j < k, discreteQuadraticVariation M j ω ≤ 2 := hk
    have hle : max (edist (τ k ω : ℝ≥0∞) (discreteQuadraticVariation M k ω))
        (edist (discreteQuadraticVariation M k ω) (C k ω)) ≤
        (⨆ (i : ℕ) (_ : ∀ j < i, discreteQuadraticVariation M j ω ≤ 2),
          max (edist (τ i ω : ℝ≥0∞) (discreteQuadraticVariation M i ω))
              (edist (discreteQuadraticVariation M i ω) (C i ω))) :=
      le_iSup₂ (f := fun (i : ℕ) (_ : ∀ j < i, discreteQuadraticVariation M j ω ≤ 2) ↦
        max (edist (τ i ω : ℝ≥0∞) (discreteQuadraticVariation M i ω))
            (edist (discreteQuadraticVariation M i ω) (C i ω))) k hk'
    have hlt := lt_of_le_of_lt hle hD
    exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hlt)
  have hQC : ∀ k, (∀ j < k, pathQuadraticVariation x j ≤ 2) →
      edist (pathQuadraticVariation x k) (C k ω) ≤ (r : ℝ≥0∞) := by
    intro k hk
    have hk' : ∀ j < k, discreteQuadraticVariation M j ω ≤ 2 := hk
    have hle : max (edist (τ k ω : ℝ≥0∞) (discreteQuadraticVariation M k ω))
        (edist (discreteQuadraticVariation M k ω) (C k ω)) ≤
        (⨆ (i : ℕ) (_ : ∀ j < i, discreteQuadraticVariation M j ω ≤ 2),
          max (edist (τ i ω : ℝ≥0∞) (discreteQuadraticVariation M i ω))
              (edist (discreteQuadraticVariation M i ω) (C i ω))) :=
      le_iSup₂ (f := fun (i : ℕ) (_ : ∀ j < i, discreteQuadraticVariation M j ω ≤ 2) ↦
        max (edist (τ i ω : ℝ≥0∞) (discreteQuadraticVariation M i ω))
            (edist (discreteQuadraticVariation M i ω) (C i ω))) k hk'
    have hlt := lt_of_le_of_lt hle hD
    exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) hlt)
  refine iSup₂_le fun s hs ↦ ?_
  have hmin_ne_top : min (⨆ k, C k ω) 1 ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hs_le_min : (s : ℝ≥0∞) ≤ min (⨆ k, C k ω) 1 := by
    rw [← ENNReal.coe_toNNReal hmin_ne_top]
    exact ENNReal.coe_le_coe.mpr hs
  exact enorm_clockTimeChange_sub_le_modulusOfContinuityOn (x := x) (w := w) (C := fun k ↦ C k ω) (u := u)
    hC_mono hC0 hτ hBcont hemb hr4 hstep huQ hQC s hs_le_min

/-- Step for [kallenberg2021], Theorem 22.17: the time change by a clock `C n` close to the
quadratic variation is uniformly close to the Brownian motion `B n` in probability. -/
private lemma tendsto_runningSup_clockTimeChange_sub_of_embedding
    {Ω : ℕ → Type u} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {M : ∀ n, ℕ → Ω n → ℝ} {C : ∀ n, ℕ → Ω n → ℝ≥0∞}
    {B : ∀ n, ℝ≥0 → Ω n → ℝ} {τ : ∀ n, ℕ → Ω n → ℝ≥0}
    (hC_mono : ∀ n ω, Monotone fun k ↦ C n k ω)
    (hC0 : ∀ n ω, C n 0 ω = 0)
    (hB : ∀ n, IsBrownianReal (B n) (P n))
    (hτ : ∀ n, ∀ᵐ ω ∂P n, Monotone fun k ↦ τ n k ω)
    (hemb : ∀ n, ∀ᵐ ω ∂P n, ∀ k, M n k ω - M n 0 ω = B n (τ n k ω) ω)
    (hJ : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun n ↦ P n {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ}) atTop (𝓝 0))
    (hD : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun n ↦ P n {ω | ε ≤ ⨆ (k : ℕ) (_ : ∀ j < k,
        discreteQuadraticVariation (M n) j ω ≤ 2),
          max (edist (τ n k ω : ℝ≥0∞) (discreteQuadraticVariation (M n) k ω))
              (edist (discreteQuadraticVariation (M n) k ω) (C n k ω))}) atTop (𝓝 0)) :
    ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤
      runningSup (fun t ω ↦ clockTimeChange (C n) (M n) t ω - B n t ω)
        (min (⨆ k, C n k ω) 1).toNNReal ω}) atTop (𝓝 0) := by
  have hY : ∀ n, ∃ Y : ℝ≥0 → Ω n → ℝ, (∀ t, Measurable (Y t)) ∧
      (∀ ω, Continuous fun t ↦ Y t ω) ∧ ∀ᵐ ω ∂P n, ∀ t, Y t ω = B n t ω := by
    intro n
    obtain ⟨Y, hYm, hYc, _, hYB⟩ :=
      Kallenberg.Internal.Brownian.exists_continuous_modification (hB n)
    exact ⟨Y, hYm, hYc, hYB⟩
  choose Y hYm hYc hYB using hY
  have hYpre : ∀ n, IsPreBrownianReal (fun t ω ↦ Y n t ω) (P n) := fun n ↦
    (hB n).toIsPreBrownianReal.congr fun t ↦ by
      filter_upwards [hYB n] with ω hω
      exact (hω t).symm
  have hYme : ∀ n, AEMeasurable (fun ω (t : ℝ≥0) ↦ Y n t ω) (P n) := by
    intro n
    have hZ : Measurable fun ω : Ω n ↦ (⟨fun t ↦ Y n t ω, hYc n ω⟩ : C(ℝ≥0, ℝ)) :=
      measurable_continuousMap_of_eval (𝓖 := m n) (hYm n)
    exact (measurable_continuousMap_eval.comp hZ).aemeasurable
  have hYid : ∀ n, IdentDistrib (fun ω (t : ℝ≥0) ↦ Y n t ω)
      (fun ω (t : ℝ≥0) ↦ Y 0 t ω) (P n) (P 0) := by
    intro n
    exact Kallenberg.Internal.Supplements.identDistrib_path_of_forall_finset (hYme n) (hYme 0)
      fun J ↦ ((hYpre n).hasLaw J).identDistrib ((hYpre 0).hasLaw J)
  intro ε hε
  let q : ℝ≥0 → ℝ≥0∞ := fun r ↦ P 0 {ω | ε ≤
      modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2) (fun t ↦ B 0 t ω) (3 * (r : ℝ))}
  have hq_tendsto : Tendsto q (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
    have h := tendsto_measure_modulus_zero (Ω := Ω 0) (m := m 0) (P := P 0) (Y := Y 0)
      (hYm 0) (hYc 0) ε hε
    refine h.congr fun r ↦ ?_
    symm
    refine measure_congr ?_
    filter_upwards [hYB 0] with ω hω
    have hfun : (fun t ↦ B 0 t ω) = fun t ↦ Y 0 t ω := funext fun t ↦ (hω t).symm
    simp only [hfun]
  have hmod_eq : ∀ (n : ℕ) (r : ℝ≥0),
      P n {ω | ε ≤ modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2)
          (fun t ↦ B n t ω) (3 * (r : ℝ))} = q r := by
    intro n r
    exact measure_modulus_eq_of_identDistrib (hYB n) (hYB 0) (hYm n) (hYc n)
      (hYm 0) (hYc 0) (hYid n) r ε
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases hδtop : δ = ⊤
  · filter_upwards with n
    simp [hδtop]
  · have hδ3_pos : 0 < δ / 3 := ENNReal.div_pos hδ.ne' (by norm_num)
    have hq_small : ∀ᶠ r : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), q r ≤ δ / 3 :=
      (ENNReal.tendsto_nhds_zero.mp hq_tendsto) (δ / 3) hδ3_pos
    have hr4 : ∀ᶠ r : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), r < 1 / 4 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 4))
    obtain ⟨r, hr_pos, hr_lt4, hqr⟩ : ∃ r : ℝ≥0, 0 < r ∧ r < 1 / 4 ∧ q r ≤ δ / 3 := by
      have hev : ∀ᶠ r : ℝ≥0 in 𝓝[>] (0 : ℝ≥0), 0 < r ∧ r < 1 / 4 ∧ q r ≤ δ / 3 := by
        filter_upwards [self_mem_nhdsWithin, hr4, hq_small] with r h1 h2 h3
        exact ⟨h1, h2, h3⟩
      exact hev.exists
    have ha_pos : 0 < ((NNReal.sqrt r : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_pos]
      exact NNReal.sqrt_pos_of_pos hr_pos
    have hevJ : ∀ᶠ n in atTop, P n {ω | ((NNReal.sqrt r : ℝ≥0) : ℝ≥0∞) ≤
        ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ} ≤ δ / 3 :=
      (ENNReal.tendsto_nhds_zero.mp (hJ ((NNReal.sqrt r : ℝ≥0) : ℝ≥0∞) ha_pos)) (δ / 3) hδ3_pos
    let Dset : ∀ n, Set (Ω n) := fun n ↦ {ω | (r : ℝ≥0∞) ≤
        ⨆ (k : ℕ) (_ : ∀ j < k, discreteQuadraticVariation (M n) j ω ≤ 2),
          max (edist (τ n k ω : ℝ≥0∞) (discreteQuadraticVariation (M n) k ω))
              (edist (discreteQuadraticVariation (M n) k ω) (C n k ω))}
    have hevD : ∀ᶠ n in atTop, P n (Dset n) ≤ δ / 3 :=
      (ENNReal.tendsto_nhds_zero.mp (hD (r : ℝ≥0∞) (by exact_mod_cast hr_pos))) (δ / 3) hδ3_pos
    filter_upwards [hevJ, hevD] with n hnJ hnD
    let S2 : Set (Ω n) := {ω | ((NNReal.sqrt r : ℝ≥0) : ℝ≥0∞) ≤
        ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ}
    let S3 : Set (Ω n) := Dset n
    let S4 : Set (Ω n) := {ω | ε ≤ modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2)
        (fun t ↦ B n t ω) (3 * (r : ℝ))}
    let bad : Set (Ω n) :=
      {ω | ¬ Monotone fun k ↦ τ n k ω} ∪
      {ω | ¬ ∀ k, M n k ω - M n 0 ω = B n (τ n k ω) ω} ∪
      {ω | ¬ Continuous fun t ↦ B n t ω}
    have hPbad : P n bad = 0 := by
      have h1 : P n {ω | ¬ Monotone fun k ↦ τ n k ω} = 0 := ae_iff.mp (hτ n)
      have h2 : P n {ω | ¬ ∀ k, M n k ω - M n 0 ω = B n (τ n k ω) ω} = 0 :=
        ae_iff.mp (hemb n)
      have h3 : P n {ω | ¬ Continuous fun t ↦ B n t ω} = 0 := ae_iff.mp (hB n).cont
      change P n (({ω | ¬ Monotone fun k ↦ τ n k ω} ∪
        {ω | ¬ ∀ k, M n k ω - M n 0 ω = B n (τ n k ω) ω}) ∪
        {ω | ¬ Continuous fun t ↦ B n t ω}) = 0
      exact measure_union_null (measure_union_null h1 h2) h3
    have hsub : {ω | ε ≤ runningSup (fun t ω ↦ clockTimeChange (C n) (M n) t ω - B n t ω)
        (min (⨆ k, C n k ω) 1).toNNReal ω} ⊆ ((bad ∪ S2) ∪ S3) ∪ S4 := by
      intro ω hω
      by_contra hnot
      have hnot1 : ω ∉ (bad ∪ S2) ∪ S3 ∧ ω ∉ S4 := by
        simpa [Set.mem_union] using hnot
      rcases hnot1 with ⟨hnot1, hnotS4⟩
      have hnot2 : ω ∉ bad ∪ S2 ∧ ω ∉ S3 := by
        simpa [Set.mem_union] using hnot1
      rcases hnot2 with ⟨hnot2, hnotS3⟩
      have hnot3 : ω ∉ bad ∧ ω ∉ S2 := by
        simpa [Set.mem_union] using hnot2
      rcases hnot3 with ⟨hnotbad, hnotS2⟩
      simp only [bad, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnotbad
      rcases hnotbad with ⟨⟨hτm, hembω⟩, hBc⟩
      have hJω : (⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ) < ((NNReal.sqrt r : ℝ≥0) : ℝ≥0∞) := by
        simpa [S2, Set.mem_ofPred_eq, not_le] using hnotS2
      have hDω : (⨆ (k : ℕ) (_ : ∀ j < k, discreteQuadraticVariation (M n) j ω ≤ 2),
          max (edist (τ n k ω : ℝ≥0∞) (discreteQuadraticVariation (M n) k ω))
              (edist (discreteQuadraticVariation (M n) k ω) (C n k ω))) < (r : ℝ≥0∞) := by
        simpa [S3, Dset, Set.mem_ofPred_eq, not_le] using hnotS3
      have hmodω : modulusOfContinuityOn (Set.Icc (0 : ℝ≥0) 2)
          (fun t ↦ B n t ω) (3 * (r : ℝ)) < ε := by
        simpa [S4, Set.mem_ofPred_eq, not_le] using hnotS4
      have hle := runningSup_clock_le_modulus_of_good (M := M n) (C := C n) (B := B n)
        (τ := τ n) (ω := ω) (r := r) (hC_mono n ω) (hC0 n ω) hτm hBc hembω
        hr_lt4 hJω hDω
      exact (not_lt_of_ge (hω.trans hle)) hmodω
    calc
      P n {ω | ε ≤ runningSup (fun t ω ↦ clockTimeChange (C n) (M n) t ω - B n t ω)
          (min (⨆ k, C n k ω) 1).toNNReal ω}
          ≤ P n (((bad ∪ S2) ∪ S3) ∪ S4) := measure_mono hsub
      _ ≤ P n ((bad ∪ S2) ∪ S3) + P n S4 := measure_union_le _ _
      _ ≤ (P n (bad ∪ S2) + P n S3) + P n S4 :=
          add_le_add_left (measure_union_le _ _) _
      _ ≤ ((P n bad + P n S2) + P n S3) + P n S4 :=
          add_le_add_left (add_le_add_left (measure_union_le _ _) _) _
      _ = (P n S2 + P n S3) + P n S4 := by rw [hPbad, zero_add]
      _ = (P n S2 + P n S3) + q r := by rw [hmod_eq n r]
      _ ≤ (δ / 3 + δ / 3) + δ / 3 := by gcongr
      _ = 3 * (δ / 3) := by ring
      _ = δ := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-- Step for [kallenberg2021], Theorem 22.17: let the processes `M n`, minus their initial values,
be the values of Brownian motions `B n` at nondecreasing times `τ n k`. If the largest jumps tend to
`0` in probability, and also the distances of these times to the quadratic variation of `M n` and of
this variation to a clock `A n`, until this variation exceeds `2`, then the time changes of `M n` by
the quadratic variation and by `A n` are uniformly close to `B n` in probability, up to the time `1`
and the limit of the clock. -/
theorem tendsto_runningSup_clock_of_embedding
    {Ω : ℕ → Type u} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {M : ∀ n, ℕ → Ω n → ℝ} {A : ∀ n, ℕ → Ω n → ℝ≥0∞}
    {B : ∀ n, ℝ≥0 → Ω n → ℝ} {τ : ∀ n, ℕ → Ω n → ℝ≥0}
    (hA_mono : ∀ n ω, Monotone fun k ↦ A n k ω)
    (hA0 : ∀ n ω, A n 0 ω = 0)
    (hB : ∀ n, IsBrownianReal (B n) (P n))
    (hτ : ∀ n, ∀ᵐ ω ∂P n, Monotone fun k ↦ τ n k ω)
    (hemb : ∀ n, ∀ᵐ ω ∂P n, ∀ k, M n k ω - M n 0 ω = B n (τ n k ω) ω)
    (hJ : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun n ↦ P n {ω | ε ≤ ⨆ k, ‖M n (k + 1) ω - M n k ω‖ₑ}) atTop (𝓝 0))
    (hD : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun n ↦ P n {ω | ε ≤ ⨆ (k : ℕ) (_ : ∀ j < k,
        discreteQuadraticVariation (M n) j ω ≤ 2),
          max (edist (τ n k ω : ℝ≥0∞) (discreteQuadraticVariation (M n) k ω))
              (edist (discreteQuadraticVariation (M n) k ω) (A n k ω))}) atTop (𝓝 0)) :
    (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤
      runningSup (fun t ω ↦ clockTimeChange (discreteQuadraticVariation (M n)) (M n) t ω - B n t ω)
        (min (⨆ k, discreteQuadraticVariation (M n) k ω) 1).toNNReal ω}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P n {ω | ε ≤
      runningSup (fun t ω ↦ clockTimeChange (A n) (M n) t ω - B n t ω)
        (min (⨆ k, A n k ω) 1).toNNReal ω}) atTop (𝓝 0)) := by
  refine ⟨?_, ?_⟩
  · have hQ_mono (n : ℕ) (ω : Ω n) : Monotone fun k ↦ discreteQuadraticVariation (M n) k ω :=
      monotone_pathQuadraticVariation fun j ↦ M n j ω
    have hQ0 (n : ℕ) (ω : Ω n) : discreteQuadraticVariation (M n) 0 ω = 0 := rfl
    have hD_Q : ∀ ε : ℝ≥0∞, 0 < ε →
        Tendsto (fun n ↦ P n {ω | ε ≤ ⨆ (k : ℕ) (_ : ∀ j < k,
          discreteQuadraticVariation (M n) j ω ≤ 2),
            max (edist (τ n k ω : ℝ≥0∞) (discreteQuadraticVariation (M n) k ω))
                (edist (discreteQuadraticVariation (M n) k ω)
                  (discreteQuadraticVariation (M n) k ω))}) atTop (𝓝 0) := by
      intro ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hD ε hε)
        (fun n ↦ zero_le) (fun n ↦ ?_)
      refine measure_mono ?_
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      refine le_trans hω ?_
      refine iSup_le fun k ↦ ?_
      refine iSup_le fun hk ↦ ?_
      calc
        max (edist (τ n k ω : ℝ≥0∞) (discreteQuadraticVariation (M n) k ω))
            (edist (discreteQuadraticVariation (M n) k ω) (discreteQuadraticVariation (M n) k ω))
            = edist (τ n k ω : ℝ≥0∞) (discreteQuadraticVariation (M n) k ω) := by simp
        _ ≤ max (edist (τ n k ω : ℝ≥0∞) (discreteQuadraticVariation (M n) k ω))
            (edist (discreteQuadraticVariation (M n) k ω) (A n k ω)) := le_max_left _ _
        _ ≤ ⨆ (k : ℕ) (_ : ∀ j < k, discreteQuadraticVariation (M n) j ω ≤ 2),
              max (edist (τ n k ω : ℝ≥0∞) (discreteQuadraticVariation (M n) k ω))
                  (edist (discreteQuadraticVariation (M n) k ω) (A n k ω)) :=
            le_iSup₂ (f := fun (k : ℕ) (_ : ∀ j < k, discreteQuadraticVariation (M n) j ω ≤ 2) ↦
              max (edist (τ n k ω : ℝ≥0∞) (discreteQuadraticVariation (M n) k ω))
                  (edist (discreteQuadraticVariation (M n) k ω) (A n k ω))) k hk
    exact tendsto_runningSup_clockTimeChange_sub_of_embedding hQ_mono hQ0 hB hτ hemb hJ hD_Q
  · exact tendsto_runningSup_clockTimeChange_sub_of_embedding hA_mono hA0 hB hτ hemb hJ hD

end Kallenberg.Internal.FunctionalConvergence
