/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Kallenberg.VagueConvergence.VagueCadlagPaths

/-! # Auxiliary results: A common partition from three-time oscillations

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.MeasureProcessTightness`.

If among any three close times `r ≤ s ≤ t` the path moves little on one of the two sides of `s`, and
if it moves little near `0`, then `TriplePartition.modulus_le` bounds its modified modulus. The cuts
are chosen one after the other: each one is the first time, at distance at least `h` from the
previous cut, around which the path makes a large move. -/

@[expose] public section

open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence.TriplePartition

variable {E : Type*} [MetricSpace E]

/-- The next cut. If the path stays within `2 * ε` of `x a` on `[a, a + d)` and `a + d < T`, there
is a time `b ∈ [a + d, T)` with the same property, such that the path oscillates by at most `6 * ε`
on `[a, b)`. -/
private theorem exists_next_cut (x : CadlagMap ℝ≥0 E) {T d : ℝ≥0} {ε : ℝ} (he : 0 < ε)
    (h3 : ∀ r s t : ℝ≥0, r ≤ s → s ≤ t → t < T → t < r + d + d →
      dist (x r) (x s) ≤ ε ∨ dist (x s) (x t) ≤ ε)
    {a : ℝ≥0} (ha : ∀ r, a ≤ r → r < a + d → r < T → dist (x a) (x r) ≤ 2 * ε) (haT : a + d < T) :
    ∃ b, a + d ≤ b ∧ b < T ∧ (∀ r, b ≤ r → r < b + d → r < T → dist (x b) (x r) ≤ 2 * ε) ∧
      ∀ r ∈ Set.Ico a b, ∀ s ∈ Set.Ico a b, dist (x r) (x s) ≤ 6 * ε := by
  set m := a + d with hm
  set D : Set ℝ≥0 := {v | m ≤ v ∧ v < m + d ∧ v < T ∧ 2 * ε < dist (x m) (x v)} with hD
  rcases D.eq_empty_or_nonempty with hemp | ⟨v, hv⟩
  · refine ⟨m, le_rfl, haT, fun r h1 h2 h3 ↦ not_lt.1 fun h4 ↦ ?_, fun r hr s hs ↦ ?_⟩
    · exact (Set.eq_empty_iff_forall_notMem.1 hemp r) ⟨h1, h2, h3, h4⟩
    · have h1 := ha r hr.1 hr.2 (hr.2.trans haT)
      have h2 := ha s hs.1 hs.2 (hs.2.trans haT)
      linarith [dist_triangle_left (x r) (x s) (x a)]
  have hlow : m ∈ lowerBounds D := fun w hw ↦ hw.1
  have hbdd : BddBelow D := ⟨m, hlow⟩
  set b := sInf D with hb
  have hmb : m ≤ b := le_csInf ⟨v, hv⟩ hlow
  have hbv : b ≤ v := csInf_le hbdd hv
  have hbm : b < m + d := hbv.trans_lt hv.2.1
  have hbT : b < T := hbv.trans_lt hv.2.2.1
  -- the jump at the infimum is seen by right-continuity, even if the infimum is not attained
  have hjump : 2 * ε ≤ dist (x m) (x b) := by
    have hcont : ContinuousWithinAt x D b :=
      (continuousWithinAt_Ioi_iff_Ici.1 (x.isCadlag.isRightContinuous b)).mono fun w hw ↦ csInf_le hbdd hw
    exact ContinuousWithinAt.closure_le (csInf_mem_closure ⟨v, hv⟩ hbdd) continuousWithinAt_const
      (continuousWithinAt_const.dist hcont) fun w hw ↦ hw.2.2.2.le
  have ham : a ≤ m := le_self_add
  have hdm : dist (x a) (x m) ≤ ε :=
    (h3 a m b ham hmb hbT hbm).resolve_right fun h ↦ by linarith
  -- every point of the new cell is within `3 * ε` of `x m`
  have hcell (r : ℝ≥0) (hr : r ∈ Set.Ico a b) : dist (x m) (x r) ≤ 3 * ε := by
    rcases lt_or_ge r m with hrm | hrm
    · linarith [ha r hr.1 hrm (hrm.trans haT), dist_triangle_left (x m) (x r) (x a)]
    · have : dist (x m) (x r) ≤ 2 * ε := not_lt.1 fun h ↦
        (csInf_le hbdd (show r ∈ D from ⟨hrm, hr.2.trans hbm, hr.2.trans hbT, h⟩)).not_gt hr.2
      linarith
  refine ⟨b, hmb, hbT, fun r h1 h2 hrT ↦ ?_, fun r hr s hs ↦ ?_⟩
  · have hlt : r < m + d + d := h2.trans (by gcongr)
    have := (h3 m b r hmb h1 hrT hlt).resolve_left fun h ↦ by linarith
    linarith
  · linarith [hcell r hr, hcell s hs, dist_triangle_left (x r) (x s) (x m)]

/-- The partition of `[a, T)`, by induction on a bound `N` for the number of steps. -/
private theorem exists_partition (x : CadlagMap ℝ≥0 E) {T d : ℝ≥0} {ε : ℝ} (hd : 0 < d) (he : 0 < ε)
    (h3 : ∀ r s t : ℝ≥0, r ≤ s → s ≤ t → t < T → t < r + d + d →
      dist (x r) (x s) ≤ ε ∨ dist (x s) (x t) ≤ ε) (N : ℕ) :
    ∀ a < T, T ≤ a + N * d → (∀ r, a ≤ r → r < a + d → r < T → dist (x a) (x r) ≤ 2 * ε) →
      ∃ (n : ℕ) (u : Fin (n + 1) → ℝ≥0), StrictMono u ∧ u 0 = a ∧ u (Fin.last n) = T ∧
        (∀ k : Fin n, u k.succ < T → u k.castSucc + d ≤ u k.succ) ∧
        ∀ k : Fin n, ∀ r ∈ Set.Ico (u k.castSucc) (u k.succ), ∀ s ∈ Set.Ico (u k.castSucc) (u k.succ),
          dist (x r) (x s) ≤ 6 * ε := by
  induction N with
  | zero => exact fun a haT hN ↦ absurd haT (by simpa using hN)
  | succ N ih =>
    intro a haT hN ha
    rcases le_or_gt T (a + d) with hT | hT
    · refine ⟨1, Fin.cons a fun _ ↦ T, ?_, rfl, rfl, fun k hk ↦ ?_, fun k r hr s hs ↦ ?_⟩
      · refine Fin.strictMono_iff_lt_succ.2 fun k ↦ ?_
        obtain rfl := Subsingleton.elim k 0
        exact haT
      · obtain rfl := Subsingleton.elim k 0
        exact absurd hk (lt_irrefl T)
      · obtain rfl := Subsingleton.elim k 0
        have hr' : a ≤ r ∧ r < T := hr
        have hs' : a ≤ s ∧ s < T := hs
        linarith [ha r hr'.1 (hr'.2.trans_le hT) hr'.2, ha s hs'.1 (hs'.2.trans_le hT) hs'.2,
          dist_triangle_left (x r) (x s) (x a)]
    · obtain ⟨b, hab, hbT, hinv, hosc⟩ := exists_next_cut x he h3 ha hT
      have hNb : T ≤ b + N * d := by
        refine hN.trans ?_
        calc a + ((N + 1 : ℕ) : ℝ≥0) * d = a + d + N * d := by push_cast; ring
          _ ≤ b + N * d := by gcongr
      obtain ⟨n, u, hu, hu0, hulast, hgap, hdist⟩ := ih b hbT hNb hinv
      refine ⟨n + 1, Fin.cons a u, ?_, rfl, ?_, fun k ↦ ?_, fun k ↦ ?_⟩
      · refine Fin.strictMono_iff_lt_succ.2 fun k ↦ ?_
        cases k using Fin.cases with
        | zero => simpa [hu0] using (lt_add_of_pos_right a hd).trans_le hab
        | succ k => simpa [← Fin.succ_castSucc] using hu k.castSucc_lt_succ
      · simpa [← Fin.succ_last] using hulast
      · cases k using Fin.cases with
        | zero => simpa [hu0] using fun _ ↦ hab
        | succ k => simpa [← Fin.succ_castSucc] using hgap k
      · cases k using Fin.cases with
        | zero => simpa [hu0] using hosc
        | succ k => simpa [← Fin.succ_castSucc] using hdist k

/-- If the path `x` stays within `ε` of `x 0` on `[0, h)`, and if for all times `r ≤ s ≤ t` before
`T` with `t - r < 3 * h` it moves by at most `ε` from `r` to `s` or from `s` to `t`, then its
modified modulus on `[0, T)` for the mesh `h` is at most `6 * ε`. -/
theorem modulus_le {E : Type*} [MetricSpace E] (x : CadlagMap ℝ≥0 E) {T : ℝ≥0} (hT : 0 < T)
    {h ε : ℝ} (hh : 0 < h) (he : 0 < ε)
    (h0 : ∀ r : ℝ≥0, r < T → (r : ℝ) < h → dist (x 0) (x r) ≤ ε)
    (h3 : ∀ r s t : ℝ≥0, r ≤ s → s ≤ t → t < T → (t : ℝ) - r < 3*h →
      dist (x r) (x s) ≤ ε ∨ dist (x s) (x t) ≤ ε) :
    modifiedModulus x T h ≤ ENNReal.ofReal (6*ε) := by
  lift h to ℝ≥0 using hh.le
  have hd : 0 < h := by exact_mod_cast hh
  obtain ⟨N, hN⟩ := exists_nat_ge (T / h)
  have hN' : T ≤ 0 + N * h := by rw [zero_add]; exact (div_le_iff₀ hd).1 hN
  obtain ⟨n, u, hu, hu0, hulast, hgap, hdist⟩ := exists_partition x hd he (T := T)
    (fun r s t hrs hst htT ht ↦ h3 r s t hrs hst htT (by
      have : (t : ℝ) < r + h + h := by exact_mod_cast ht
      linarith)) N 0 hT hN' fun r _ hr hrT ↦ by
        linarith [h0 r hrT (by simpa using hr)]
  refine iInf_le_of_le n <| iInf_le_of_le u <| iInf_le_of_le ⟨hu, hu0, hulast, fun k hk ↦ ?_⟩ ?_
  · have : (u k.castSucc : ℝ) + h ≤ u k.succ := by exact_mod_cast hgap k hk
    linarith
  · refine iSup_le fun k ↦ iSup₂_le fun r hr ↦ iSup₂_le fun s hs ↦ ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (hdist k r hr s hs)

end Kallenberg.Internal.VagueConvergence.TriplePartition
