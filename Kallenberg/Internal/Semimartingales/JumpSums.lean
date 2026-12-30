/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Mathlib.Analysis.Normed.Group.Tannery

/-! # Sums over the times up to `t`

The path `t ↦ ∑ s ≤ t, a s` of a family `a : ℝ≥0 → ℝ` that is summable over bounded intervals:
increments, limits, variation and jumps; and bounds for the sums of the jumps of a path. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-! ### Sums over subsets of the half-line -/

/-- The difference of the sums of `f` over `T` and over a subset `S` is the sum over `T \ S`. -/
theorem tsum_sub_tsum_of_subset {f : ℝ≥0 → ℝ}
    {S T : Set ℝ≥0} (hST : S ⊆ T)
    (hS : Summable fun s : S => f s) (hT : Summable fun s : T => f s) :
    (∑' s : T, f s) - (∑' s : S, f s) = ∑' s : ↥(T \ S), f s := by
  have hTind : Summable (T.indicator f) := summable_subtype_iff_indicator.mp hT
  have hSind : Summable (S.indicator f) := summable_subtype_iff_indicator.mp hS
  have hDiffInd : Summable ((T \ S).indicator f) := by
    refine (hTind.indicator (T \ S)).congr ?_
    intro x
    by_cases hx : x ∈ T \ S
    · have hxT : x ∈ T := hx.1
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem hxT]
    · simp [Set.indicator_of_notMem hx]
  have hDiff : Summable fun s : ↥(T \ S) => f s := summable_subtype_iff_indicator.mpr hDiffInd
  have hdisj : Disjoint S (T \ S) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hx'.2 hx
  have hsplit : ∀ x : ℝ≥0, T.indicator f x = S.indicator f x + (T \ S).indicator f x := by
    intro x
    have h := congrFun (Set.indicator_union_of_disjoint hdisj f) x
    rw [Set.union_comm, Set.sdiff_union_of_subset hST] at h
    exact h
  have h1 : (∑' x : ℝ≥0, T.indicator f x) =
      (∑' x : ℝ≥0, S.indicator f x) + ∑' x : ℝ≥0, (T \ S).indicator f x := by
    calc
      ∑' x : ℝ≥0, T.indicator f x
          = ∑' x : ℝ≥0, (S.indicator f x + (T \ S).indicator f x) := tsum_congr hsplit
      _ = _ := Summable.tsum_add hSind hDiffInd
  rw [← tsum_subtype T f, ← tsum_subtype S f, ← tsum_subtype (T \ S) f] at h1
  linarith

/-- The difference of the sums of `f` over `[0, v]` and over `[0, u]` is the sum over `(u, v]`. -/
theorem tsum_Iic_sub_Iic {f : ℝ≥0 → ℝ}
    {u v : ℝ≥0} (huv : u ≤ v) (hf : Summable fun s : Set.Iic v => f s) :
    (∑' s : Set.Iic v, f s) - (∑' s : Set.Iic u, f s) = ∑' s : Set.Ioc u v, f s := by
  have hss : Set.Iic u ⊆ Set.Iic v := Set.Iic_subset_Iic.mpr huv
  have hfu : Summable fun s : Set.Iic u => f s := by
    have hfv : Summable ((Set.Iic v).indicator f) := summable_subtype_iff_indicator.mp hf
    have hfu_ind : Summable ((Set.Iic u).indicator f) := by
      refine (hfv.indicator (Set.Iic u)).congr ?_
      intro x
      by_cases hx : x ∈ Set.Iic u
      · have hxv : x ∈ Set.Iic v := hss hx
        simp [Set.indicator_of_mem hx, Set.indicator_of_mem hxv]
      · simp [Set.indicator_of_notMem hx]
    exact summable_subtype_iff_indicator.mpr hfu_ind
  have hdiff : Set.Iic v \ Set.Iic u = Set.Ioc u v := by
    ext r
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, not_le]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  rw [← hdiff]
  exact tsum_sub_tsum_of_subset hss hfu hf

/-- For `u ≤ T`, the sum over `[0, T]` of `a` cut off after `u` is the sum of `a` over `[0, u]`. -/
theorem tsum_Iic_indicator_of_le {a : ℝ≥0 → ℝ} {T u : ℝ≥0} (hu : u ≤ T) :
    (∑' s : Set.Iic T, (Set.Iic u).indicator a (s : ℝ≥0)) = ∑' s : Set.Iic u, a (s : ℝ≥0) := by
  rw [tsum_subtype (Set.Iic u) a]
  apply tsum_subtype_eq_of_support_subset
  intro r hr
  simp only [Function.mem_support] at hr
  have hru : r ≤ u := by
    by_contra h
    exact hr (Set.indicator_of_notMem (s := Set.Iic u) (a := r) (by simpa using h) a)
  exact hru.trans hu

/-- A sum over `[0, m]` with an indicator is a sum over `[0, min m τ]`. -/
theorem tsum_Iic_ite_le (m : ℝ≥0) (τ : WithTop ℝ≥0) (F : ℝ≥0 → ℝ) :
    (∑' s : Set.Iic m, if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ then F (s : ℝ≥0) else 0) =
      ∑' s : Set.Iic ((min (m : WithTop ℝ≥0) τ).untopA), F (s : ℝ≥0) := by
  let T : ℝ≥0 := (min (m : WithTop ℝ≥0) τ).untopA
  have hT_le_m : T ≤ m := by
    have hco : ((T : WithTop ℝ≥0)) = min (m : WithTop ℝ≥0) τ := coe_untopA_min m τ
    have hle : (T : WithTop ℝ≥0) ≤ (m : WithTop ℝ≥0) := hco.le.trans (min_le_left _ _)
    exact WithTop.coe_le_coe.1 hle
  have hT_le_τ : (T : WithTop ℝ≥0) ≤ τ := by
    have hco : ((T : WithTop ℝ≥0)) = min (m : WithTop ℝ≥0) τ := coe_untopA_min m τ
    rw [hco]
    exact min_le_right _ _
  have hiff : ∀ s : Set.Iic m, ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ ↔ (s : ℝ≥0) ≤ T := by
    intro s
    have hco : ((T : WithTop ℝ≥0)) = min (m : WithTop ℝ≥0) τ := coe_untopA_min m τ
    constructor
    · intro hs
      have hmin : ((s : ℝ≥0) : WithTop ℝ≥0) ≤ min (m : WithTop ℝ≥0) τ :=
        le_min (by exact_mod_cast s.2) hs
      rw [← hco] at hmin
      exact WithTop.coe_le_coe.1 hmin
    · intro hs
      exact (WithTop.coe_le_coe.2 hs).trans hT_le_τ
  calc ∑' s : Set.Iic m, (if ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ then F (s : ℝ≥0) else 0)
      = ∑' s : ℝ≥0, (Set.Iic m).indicator (fun s : ℝ≥0 =>
          if (s : WithTop ℝ≥0) ≤ τ then F s else 0) s :=
          tsum_subtype (Set.Iic m) (fun s : ℝ≥0 => if (s : WithTop ℝ≥0) ≤ τ then F s else 0)
    _ = ∑' s : ℝ≥0, (Set.Iic T).indicator F s := by
          refine tsum_congr fun s => ?_
          by_cases hsT : s ≤ T
          · have hsm : s ≤ m := hsT.trans hT_le_m
            have hτ : (s : WithTop ℝ≥0) ≤ τ := (hiff ⟨s, hsm⟩).2 hsT
            rw [show (Set.Iic m).indicator (fun s : ℝ≥0 => if (s : WithTop ℝ≥0) ≤ τ then F s else 0) s =
                if (s : WithTop ℝ≥0) ≤ τ then F s else 0 from
                  Set.indicator_of_mem (f := fun s : ℝ≥0 => if (s : WithTop ℝ≥0) ≤ τ then F s else 0)
                    (show s ∈ Set.Iic m from hsm),
              show (Set.Iic T).indicator F s = F s from
                Set.indicator_of_mem (f := F) (show s ∈ Set.Iic T from hsT),
              ite_eq_left hτ]
          · by_cases hsm : s ≤ m
            · have hτ : ¬ (s : WithTop ℝ≥0) ≤ τ := fun h => hsT ((hiff ⟨s, hsm⟩).1 h)
              rw [show (Set.Iic m).indicator (fun s : ℝ≥0 => if (s : WithTop ℝ≥0) ≤ τ then F s else 0) s =
                  if (s : WithTop ℝ≥0) ≤ τ then F s else 0 from
                    Set.indicator_of_mem (f := fun s : ℝ≥0 => if (s : WithTop ℝ≥0) ≤ τ then F s else 0)
                      (show s ∈ Set.Iic m from hsm),
                ite_eq_right hτ,
                show (Set.Iic T).indicator F s = 0 from
                  Set.indicator_of_notMem (f := F) (show s ∉ Set.Iic T from hsT)]
            · rw [show (Set.Iic m).indicator (fun s : ℝ≥0 => if (s : WithTop ℝ≥0) ≤ τ then F s else 0) s = 0 from
                  Set.indicator_of_notMem (f := fun s : ℝ≥0 => if (s : WithTop ℝ≥0) ≤ τ then F s else 0)
                    (show s ∉ Set.Iic m from hsm),
                show (Set.Iic T).indicator F s = 0 from
                  Set.indicator_of_notMem (f := F) (show s ∉ Set.Iic T from hsT)]
    _ = ∑' s : Set.Iic T, F (s : ℝ≥0) := (tsum_subtype (Set.Iic T) F).symm

/-- A sum over `[0, ∞)` with values in `[0, ∞]` is the supremum of the sums over `[0, m]`, `m ∈ ℕ`.
-/
theorem tsum_eq_iSup_tsum_Iic_natCast (f : ℝ≥0 → ℝ≥0∞) :
    (∑' s : ℝ≥0, f s) = ⨆ m : ℕ, ∑' s : Set.Iic (m : ℝ≥0), f s := by
  apply le_antisymm
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    let m : ℕ := Nat.ceil (F.sup id) + 1
    have hF_sub : ∀ s ∈ F, s ≤ (m : ℝ≥0) := by
      intro s hs
      have hle : s ≤ F.sup id := Finset.le_sup (f := id) hs
      have hceil : F.sup id ≤ (Nat.ceil (F.sup id) : ℝ≥0) := Nat.le_ceil _
      have hlt : (Nat.ceil (F.sup id) : ℝ≥0) ≤ (m : ℝ≥0) := by
        simp [m]
      exact hle.trans (hceil.trans hlt)
    have hmem : ∀ s ∈ F, s ∈ Set.Iic (m : ℝ≥0) := fun s hs => hF_sub s hs
    calc ∑ s ∈ F, f s ≤ ∑' s : Set.Iic (m : ℝ≥0), f s := by
          have h1 : ∑ s ∈ F, f s ≤ ∑ s ∈ F, (Set.Iic (m : ℝ≥0)).indicator f s := by
            refine Finset.sum_le_sum fun s hs => ?_
            rw [Set.indicator_of_mem (hmem s hs)]
          refine h1.trans ?_
          rw [tsum_subtype (Set.Iic (m : ℝ≥0)) f]
          exact ENNReal.sum_le_tsum _
      _ ≤ ⨆ m : ℕ, ∑' s : Set.Iic (m : ℝ≥0), f s :=
          le_iSup (fun m : ℕ ↦ ∑' s : Set.Iic (m : ℝ≥0), f s) m
  · refine iSup_le fun m => ?_
    calc ∑' s : Set.Iic (m : ℝ≥0), f s
        = ∑' s : ℝ≥0, (Set.Iic (m : ℝ≥0)).indicator f s := tsum_subtype _ _
      _ ≤ ∑' s : ℝ≥0, f s := ENNReal.tsum_le_tsum fun s => by
          by_cases hs : s ∈ Set.Iic (m : ℝ≥0) <;> simp [Set.indicator, hs]

/-- An increasing union of indicators of stopping-time horizons fills all times. -/
theorem ae_iSup_tsum_ite_le_eq_tsum {τ : ℕ → Ω → WithTop ℝ≥0}
    (hmono : ∀ᵐ ω ∂P, Monotone fun n ↦ τ n ω)
    (htop : ∀ᵐ ω ∂P, Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤))
    (f : ℝ≥0 → Ω → ℝ≥0∞) :
    ∀ᵐ ω ∂P, (⨆ n, ∑' s : ℝ≥0, if (s : WithTop ℝ≥0) ≤ τ n ω then f s ω else 0) =
      ∑' s : ℝ≥0, f s ω := by
  filter_upwards [hmono, htop] with ω hm ht
  apply le_antisymm
  · refine iSup_le fun n => ENNReal.tsum_le_tsum fun s => ?_
    split_ifs <;> simp
  · rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    have hF : ∃ n : ℕ, ∀ s ∈ F, (s : WithTop ℝ≥0) ≤ τ n ω := by
      have h : ∀ s : ℝ≥0, ∃ n, (s : WithTop ℝ≥0) ≤ τ n ω := by
        intro s
        obtain ⟨n, hn⟩ := (ht.eventually (Ioi_mem_nhds (WithTop.coe_lt_top s))).exists
        exact ⟨n, le_of_lt hn⟩
      choose N hN using h
      refine ⟨F.sup N, fun s hs => ?_⟩
      have hle : N s ≤ F.sup N := Finset.le_sup (f := N) hs
      exact (hN s).trans (hm hle)
    obtain ⟨n0, hn0⟩ := hF
    calc ∑ s ∈ F, f s ω = ∑ s ∈ F, (if (s : WithTop ℝ≥0) ≤ τ n0 ω then f s ω else 0) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          rw [ite_eq_left (hn0 s hs)]
      _ ≤ ∑' s : ℝ≥0, (if (s : WithTop ℝ≥0) ≤ τ n0 ω then f s ω else 0) :=
          ENNReal.sum_le_tsum _
      _ ≤ ⨆ n, ∑' s : ℝ≥0, (if (s : WithTop ℝ≥0) ≤ τ n ω then f s ω else 0) :=
          le_iSup (fun n => ∑' s : ℝ≥0, (if (s : WithTop ℝ≥0) ≤ τ n ω then f s ω else 0)) n0

/-! ### The path of the partial sums -/

/-- The sum over `{s ≤ 0}` of a function that vanishes at `0` is `0`. -/
theorem tsum_Iic_zero {f : ℝ≥0 → ℝ} (h0 : f 0 = 0) : (∑' s : Set.Iic (0 : ℝ≥0), f (s : ℝ≥0)) = 0 := by
  have h (s : Set.Iic (0 : ℝ≥0)) : f (s : ℝ≥0) = 0 := by
    exact (congrArg f (le_antisymm s.2 zero_le)).trans h0
  simp only [h, tsum_zero]

/-- A function with finitely many nonzero values on `[0, t]` is absolutely summable there. -/
theorem summable_abs_of_finite_setOf_ne_zero {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : {s : ℝ≥0 | s ≤ t ∧ f s ≠ 0}.Finite) : Summable fun s : Set.Iic t => |f (s : ℝ≥0)| :=
  summable_of_hasFiniteSupport ((hf.preimage Subtype.val_injective.injOn).subset
    fun s hs ↦ ⟨s.2, fun h ↦ hs (by simp [h])⟩)

/-- The sums `∑_{s ≤ u} a s` of a locally summable family are right-continuous in `u`. -/
theorem tendsto_tsum_Iic_nhdsGT {a : ℝ≥0 → ℝ}
    (ha : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => |a (s : ℝ≥0)|) (t : ℝ≥0) :
    Tendsto (fun u : ℝ≥0 => ∑' s : Set.Iic u, a (s : ℝ≥0)) (𝓝[>] t)
      (𝓝 (∑' s : Set.Iic t, a (s : ℝ≥0))) := by
  have hpoint (s : Set.Iic (t + 1)) : Tendsto
      (fun u : ℝ≥0 => (Set.Iic u).indicator a (s : ℝ≥0)) (𝓝[>] t)
      (𝓝 ((Set.Iic t).indicator a (s : ℝ≥0))) := by
    apply tendsto_const_nhds.congr'
    by_cases hst : (s : ℝ≥0) ≤ t
    · filter_upwards [self_mem_nhdsWithin] with u hu
      rw [Set.indicator_of_mem (Set.mem_Iic.mpr hst), Set.indicator_of_mem (Set.mem_Iic.mpr (hst.trans (le_of_lt hu)))]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 hst))] with u hu
      rw [Set.indicator_of_notMem (by simpa using hst), Set.indicator_of_notMem (by simpa using hu)]
  have hraw := tendsto_tsum_of_dominated_convergence (bound := fun s : Set.Iic (t + 1) ↦ |a (s : ℝ≥0)|) (ha (t + 1)) hpoint
    (Eventually.of_forall fun u s => norm_indicator_le_norm_self _ _)
  rw [tsum_Iic_indicator_of_le (le_add_of_nonneg_right zero_le)] at hraw
  apply hraw.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_add_one t))] with u hu
  exact tsum_Iic_indicator_of_le (le_of_lt hu)

/-- The left limit at `t` of the sums `∑_{s ≤ u} a s` of a locally summable family is
`∑_{s ≤ t} a s - a t`. -/
theorem tendsto_tsum_Iic_nhdsLT {a : ℝ≥0 → ℝ}
    (ha : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => |a (s : ℝ≥0)|) (t : ℝ≥0) :
    Tendsto (fun u : ℝ≥0 => ∑' s : Set.Iic u, a (s : ℝ≥0)) (𝓝[<] t)
      (𝓝 ((∑' s : Set.Iic t, a (s : ℝ≥0)) - a t)) := by
  classical
  have hpoint (s : Set.Iic t) : Tendsto
      (fun u : ℝ≥0 => (Set.Iic u).indicator a (s : ℝ≥0)) (𝓝[<] t)
      (𝓝 (if s = ⟨t, Set.mem_Iic.2 le_rfl⟩ then 0 else a (s : ℝ≥0))) := by
    apply tendsto_const_nhds.congr'
    by_cases hst : (s : ℝ≥0) < t
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hst)] with u hu
      have hs : s ≠ ⟨t, Set.mem_Iic.2 le_rfl⟩ := by
        rintro rfl
        exact lt_irrefl _ hst
      rw [ite_eq_right hs]
      exact (Set.indicator_of_mem (show (s : ℝ≥0) ∈ Set.Iic u from le_of_lt hu) a).symm
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hs : s = ⟨t, Set.mem_Iic.2 le_rfl⟩ := Subtype.ext (le_antisymm s.2 (not_lt.1 hst))
      rw [ite_eq_left hs]
      refine (Set.indicator_of_notMem ?_ a).symm
      rw [hs]
      simpa using hu
  have hraw := tendsto_tsum_of_dominated_convergence (bound := fun s : Set.Iic t ↦ |a (s : ℝ≥0)|) (ha t) hpoint
    (Eventually.of_forall fun u s => norm_indicator_le_norm_self _ _)
  have hdecomp := (Summable.of_abs (ha t)).tsum_eq_add_tsum_ite (⟨t, Set.mem_Iic.2 le_rfl⟩ : Set.Iic t)
  rw [show (∑' s : Set.Iic t, a (s : ℝ≥0)) - a t =
    ∑' s : Set.Iic t, if s = ⟨t, Set.mem_Iic.2 le_rfl⟩ then 0 else a (s : ℝ≥0) by rw [hdecomp]; ring]
  apply hraw.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact tsum_Iic_indicator_of_le (le_of_lt hu)

/-- The path `t ↦ ∑_{s ≤ t} a_s` is regular if the sums converge absolutely. -/
theorem isCadlag_tsum_Iic {a : ℝ≥0 → ℝ} (ha : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => |a (s : ℝ≥0)|) :
    IsCadlag (fun t : ℝ≥0 => ∑' s : Set.Iic t, a (s : ℝ≥0)) where
  isRightContinuous t := tendsto_tsum_Iic_nhdsGT ha t
  tendsto_nhdsLT t := ⟨_, tendsto_tsum_Iic_nhdsLT ha t⟩

/-- The jumps of the path `t ↦ ∑_{s ≤ t} a_s`. -/
theorem pathJump_tsum_Iic {a : ℝ≥0 → ℝ} (ha0 : a 0 = 0)
    (ha : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => |a (s : ℝ≥0)|) (t : ℝ≥0) :
    pathJump (fun t : ℝ≥0 => ∑' s : Set.Iic t, a (s : ℝ≥0)) t = a t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [Kallenberg.Internal.Compensator.pathJump_zero, ha0]
  · have hnb : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
    rw [pathJump, leftLim_eq_of_tendsto (tendsto_tsum_Iic_nhdsLT ha t)]
    ring

/-- Sums over `[0, t]` of nonnegative terms are nondecreasing in `t`. -/
theorem monotone_tsum_Iic_of_nonneg {b : ℝ≥0 → ℝ} (hb : ∀ s, 0 ≤ b s)
    (hs : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => b (s : ℝ≥0)) :
    Monotone fun t : ℝ≥0 => ∑' s : Set.Iic t, b (s : ℝ≥0) := fun s t hst ↦
  Summable.tsum_le_tsum_of_inj (Set.inclusion (Set.Iic_subset_Iic.2 hst)) (Set.inclusion_injective _)
    (fun c _ ↦ hb c) (fun _ ↦ le_rfl) (hs s) (hs t)

/-- The path `t ↦ ∑_{s ≤ t} a_s` has locally finite variation: it is a difference of two
nondecreasing paths. -/
theorem locallyBoundedVariationOn_tsum_Iic {a : ℝ≥0 → ℝ}
    (ha : ∀ t : ℝ≥0, Summable fun s : Set.Iic t => |a (s : ℝ≥0)|) :
    LocallyBoundedVariationOn (fun t : ℝ≥0 => ∑' s : Set.Iic t, a (s : ℝ≥0)) Set.univ := by
  have hs1 (t : ℝ≥0) : Summable fun s : Set.Iic t => |a (s : ℝ≥0)| + a (s : ℝ≥0) := (ha t).add (Summable.of_abs (ha t))
  have h1 := monotone_tsum_Iic_of_nonneg (b := fun s ↦ |a s| + a s) (fun s ↦ by linarith [neg_abs_le (a s)]) hs1
  have h2 := monotone_tsum_Iic_of_nonneg (b := fun s ↦ |a s|) (fun s ↦ abs_nonneg _) ha
  have h3 := locallyBoundedVariationOn_sub (locallyBoundedVariationOn_of_monotone h1) (locallyBoundedVariationOn_of_monotone h2)
  convert h3 using 2 with t
  rw [Summable.tsum_add (ha t) (Summable.of_abs (ha t))]
  ring

/-- Sums over `[0, t]` of nonpositive terms are nonincreasing in `t`. -/
theorem antitone_tsum_Iic_of_nonpos {d : ℝ≥0 → ℝ} (hd : ∀ s, d s ≤ 0)
    (hs : ∀ (t : ℝ≥0), Summable fun s : Set.Iic t ↦ d (s : ℝ≥0)) :
    Antitone fun (t : ℝ≥0) ↦ ∑' s : Set.Iic t, d (s : ℝ≥0) := by
  intro s t hst
  have hdiff := tsum_Iic_sub_Iic hst (hs t)
  have hnonpos : (∑' r : Set.Ioc s t, d (r : ℝ≥0)) ≤ 0 := tsum_nonpos fun r ↦ hd (r : ℝ≥0)
  linarith

/-! ### Squares and products -/

/-- The squares of an absolutely summable real family are summable. -/
theorem summable_sq_of_summable_abs {ι : Type*} {f : ι → ℝ}
    (hf : Summable fun i => |f i|) : Summable fun i => f i ^ 2 := by
  let M := ∑' i, |f i|
  refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => ?_) (hf.mul_left M)
  have hle : |f i| ≤ M := hf.le_tsum i (fun j _ => abs_nonneg _)
  have hquad : |f i| ^ 2 ≤ M * |f i| := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  simpa [sq_abs] using hquad

/-- The square of a difference, expanded under a sum. -/
theorem tsum_sub_sq {ι : Type*} {f g : ι → ℝ}
    (hf : Summable fun i => f i ^ 2) (hg : Summable fun i => g i ^ 2)
    (hfg : Summable fun i => f i * g i) :
    (∑' i, (f i - g i) ^ 2) =
      (∑' i, f i ^ 2) - 2 * (∑' i, f i * g i) + (∑' i, g i ^ 2) := by
  have h2fg : Summable fun i => 2 * (f i * g i) := hfg.mul_left 2
  have hsum1 : Summable fun i => f i ^ 2 - 2 * (f i * g i) := hf.sub h2fg
  calc (∑' i, (f i - g i) ^ 2)
      = ∑' i, (f i ^ 2 - 2 * (f i * g i) + g i ^ 2) := by
          refine tsum_congr fun i => ?_; ring
    _ = (∑' i, (f i ^ 2 - 2 * (f i * g i))) + ∑' i, g i ^ 2 :=
          hsum1.tsum_add hg
    _ = ((∑' i, f i ^ 2) - ∑' i, 2 * (f i * g i)) + ∑' i, g i ^ 2 := by
          rw [hf.tsum_sub h2fg]
    _ = (∑' i, f i ^ 2) - 2 * (∑' i, f i * g i) + ∑' i, g i ^ 2 := by
          rw [tsum_mul_left]

/-! ### Sums of jumps -/

/-- The measure of a nondecreasing right-continuous path is finite on `[0, t]`. -/
theorem pathMeasure_Iic_ne_top_of_monotone {a : ℝ≥0 → ℝ} (ha : Monotone a)
    (hrc : IsRightContinuous a) (t : ℝ≥0) : pathMeasure a (Set.Iic t) ≠ ∞ := by
  have h0 : pathMeasure a {0} = 0 := by
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec ha hrc).2.1 0,
      Kallenberg.Internal.Compensator.pathJump_zero, ENNReal.ofReal_zero]
  have hunion : Set.Iic t = ({0} : Set ℝ≥0) ∪ Set.Ioc 0 t := by
    ext r
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · intro hr
      rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ r from zero_le) with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, hr⟩
    · rintro (h | ⟨-, h⟩)
      · rw [h]
        exact zero_le
      · exact h
  rw [hunion, measure_union (by simp) measurableSet_Ioc, h0, zero_add,
    (Kallenberg.Internal.Compensator.pathMeasure_spec ha hrc).1 0 t]
  exact ENNReal.ofReal_lt_top.ne

/-- For a nondecreasing right-continuous path, the jumps on `[0, t]` form a summable family. -/
theorem summable_pathJump_of_monotone {a : ℝ≥0 → ℝ} (ha : Monotone a)
    (hrc : IsRightContinuous a) (t : ℝ≥0) :
    Summable fun s : Set.Iic t ↦ pathJump a (s : ℝ≥0) := by
  have hspec := Kallenberg.Internal.Compensator.pathMeasure_spec ha hrc
  refine summable_of_sum_le (f := fun s : Set.Iic t ↦ pathJump a (s : ℝ≥0))
    (fun s ↦ pathJump_nonneg_of_monotone ha (s : ℝ≥0))
    (c := (pathMeasure a (Set.Iic t)).toReal) ?_
  intro u
  let T : Finset ℝ≥0 := u.image Subtype.val
  have hT_sub : (T : Set ℝ≥0) ⊆ Set.Iic t := by
    intro x hx
    simp only [T, Finset.mem_coe, Finset.mem_image] at hx
    rcases hx with ⟨s, -, rfl⟩
    exact s.2
  have hsum_eq : ∑ s ∈ u, pathJump a (s : ℝ≥0) = ∑ x ∈ T, pathJump a x := by
    dsimp [T]
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact Subtype.ext hxy
  have hdisj : Set.PairwiseDisjoint (T : Set ℝ≥0) (fun x => ({x} : Set ℝ≥0)) := by
    intro x _ y _ hxy
    exact Set.disjoint_singleton.mpr hxy
  have hmeas : ∀ x ∈ T, MeasurableSet ({x} : Set ℝ≥0) := fun x _ => MeasurableSet.singleton x
  have hunion : (⋃ x ∈ T, ({x} : Set ℝ≥0)) = (T : Set ℝ≥0) := by
    ext x; simp
  have hmeasure_eq : ∑ x ∈ T, pathMeasure a {x} = pathMeasure a (T : Set ℝ≥0) := by
    rw [← measure_biUnion_finset hdisj hmeas, hunion]
  have hmeasure_le : ∑ x ∈ T, pathMeasure a {x} ≤ pathMeasure a (Set.Iic t) := by
    rw [hmeasure_eq]
    exact measure_mono hT_sub
  have htoReal_eq : ∑ x ∈ T, pathJump a x = (∑ x ∈ T, pathMeasure a {x}).toReal := by
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl ?_
      intro x _
      rw [hspec.2.1 x, ENNReal.toReal_ofReal (pathJump_nonneg_of_monotone ha x)]
    · intro x _
      rw [hspec.2.1 x]
      exact ENNReal.ofReal_lt_top.ne
  have hfin : pathMeasure a (Set.Iic t) ≠ ∞ := pathMeasure_Iic_ne_top_of_monotone ha hrc t
  rw [hsum_eq, htoReal_eq]
  exact ENNReal.toReal_mono hfin hmeasure_le

/-- The jumps of a nondecreasing right-continuous path at the times of a bounded set `S` add up to
at most the measure of `S`. -/
theorem tsum_pathJump_le_pathMeasure {a : ℝ≥0 → ℝ} (ha : Monotone a)
    (hrc : IsRightContinuous a) {t : ℝ≥0} {S : Set ℝ≥0} (hS : S ⊆ Set.Iic t) :
    (∑' s : S, pathJump a (s : ℝ≥0)) ≤ (pathMeasure a S).toReal := by
  have hsum_iic : Summable fun s : Set.Iic t => pathJump a (s : ℝ≥0) :=
    summable_pathJump_of_monotone ha hrc t
  have hsum_S : Summable fun s : S => pathJump a (s : ℝ≥0) := by
    let f : S → Set.Iic t := fun s => ⟨s.1, hS s.2⟩
    have hf_inj : Function.Injective f := fun a b h => by
      apply Subtype.ext
      exact congrArg (fun y : Set.Iic t => (y : ℝ≥0)) h
    have hcomp : (fun s : Set.Iic t => pathJump a (s : ℝ≥0)) ∘ f =
        fun s : S => pathJump a (s : ℝ≥0) := rfl
    rw [← hcomp]
    exact hsum_iic.comp_injective hf_inj
  have hnonneg (s : ℝ≥0) : 0 ≤ pathJump a s := pathJump_nonneg_of_monotone ha s
  have hof : ENNReal.ofReal (∑' s : S, pathJump a (s : ℝ≥0)) =
      ∑' s : S, pathMeasure a {(s : ℝ≥0)} := by
    rw [ENNReal.ofReal_tsum_of_nonneg (f := fun s : S => pathJump a (s : ℝ≥0))
      (fun s => hnonneg (s : ℝ≥0)) hsum_S]
    simp only [(Kallenberg.Internal.Compensator.pathMeasure_spec ha hrc).2.1]
  have hle : ∑' s : S, pathMeasure a {(s : ℝ≥0)} ≤ pathMeasure a S := by
    have h := tsum_meas_le_meas_iUnion_of_disjoint (pathMeasure a)
      (As := fun s : S => ({(s : ℝ≥0)} : Set ℝ≥0))
      (fun s => MeasurableSet.singleton _) (by
        intro s s' hss'
        exact Set.disjoint_singleton.mpr (fun h => hss' (Subtype.ext h)))
    have hunion : (⋃ s : S, ({(s : ℝ≥0)} : Set ℝ≥0)) = S := by
      ext r
      simp
    rwa [hunion] at h
  have hfin : pathMeasure a (Set.Iic t) ≠ ∞ := pathMeasure_Iic_ne_top_of_monotone ha hrc t
  have hSfin : pathMeasure a S ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono hS)
  have h1 : ENNReal.ofReal (∑' s : S, pathJump a (s : ℝ≥0)) ≤ ENNReal.ofReal (pathMeasure a S).toReal := by
    rw [ENNReal.ofReal_toReal hSfin]
    exact hof.le.trans hle
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h1

/-- For a càdlàg path, the sum of the sizes of its jumps in `(-∞, t)` is bounded by the variation on
`(-∞, t)`. -/
theorem sum_ofReal_abs_pathJump_le_eVariationOn_Iio {x : ℝ≥0 → ℝ} (hcad : IsCadlag x) :
    ∀ (F : Finset ℝ≥0) (t : ℝ≥0), (∀ s ∈ F, s < t) →
      (∑ s ∈ F, ENNReal.ofReal |pathJump x s|) ≤ eVariationOn x (Set.Iio t) := by
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro t ht
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simp
    · let a := F.max' hne
      have haF : a ∈ F := F.max'_mem hne
      have hle : ∀ s ∈ F, s ≤ a := fun s hs => F.le_max' s hs
      have hlt : a < t := ht a haF
      have hF_eq : F = insert a (F.erase a) := (Finset.insert_erase haF).symm
      rw [hF_eq, Finset.sum_insert (Finset.notMem_erase a F)]
      have hsub_lt : ∀ s ∈ F.erase a, s < a := by
        intro s hs
        have hsF : s ∈ F := Finset.mem_of_mem_erase hs
        have hsne : s ≠ a := Finset.ne_of_mem_erase hs
        exact lt_of_le_of_ne (hle s hsF) hsne
      have hih := ih (F.erase a) (Finset.erase_ssubset haF) a hsub_lt
      refine (add_le_add_right hih (ENNReal.ofReal |pathJump x a|)).trans ?_
      by_cases ha0 : a = 0
      · rw [ha0]
        simp [Kallenberg.Internal.Compensator.pathJump_zero]
      · have hapos : 0 < a := lt_of_le_of_ne zero_le (Ne.symm ha0)
        have hneBot : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hapos⟩
        have hleft := hcad.tendsto_nhdsLT_leftLim a
        have hsplit := eVariationOn.eVariationOn_on_inter_Iic_eq_Iio_add_edist
          (f := x) (s := Set.univ) (a := a) (l := Function.leftLim x a)
          (by simpa using hneBot) (Set.mem_univ a) (by simpa using hleft)
        simp only [Set.univ_inter] at hsplit
        have hed : edist (x a) (Function.leftLim x a) = ENNReal.ofReal |pathJump x a| := by
          rw [edist_dist, Real.dist_eq, pathJump]
        have hIic_le : eVariationOn x (Set.Iic a) ≤ eVariationOn x (Set.Iio t) := by
          refine eVariationOn.mono x ?_
          intro s hs
          exact lt_of_le_of_lt hs hlt
        rw [add_comm, ← hed, ← hsplit]
        exact hIic_le

/-- Finitely many jumps of a càdlàg path add up, in absolute value, to at most its total variation.
-/
theorem sum_ofReal_abs_pathJump_le_eVariationOn {x : ℝ≥0 → ℝ} (hcad : IsCadlag x)
    (F : Finset ℝ≥0) :
    (∑ s ∈ F, ENNReal.ofReal |pathJump x s|) ≤ eVariationOn x Set.univ := by
  let m : ℕ := Nat.ceil (F.sup id) + 1
  have hT : ∀ s ∈ F, s < (m : ℝ≥0) := by
    intro s hs
    have hle : s ≤ F.sup id := Finset.le_sup (f := id) hs
    have hceil : F.sup id ≤ (Nat.ceil (F.sup id) : ℝ≥0) := Nat.le_ceil _
    have hlt : (Nat.ceil (F.sup id) : ℝ≥0) < (m : ℝ≥0) := by
      simp [m]
    exact lt_of_le_of_lt hle (lt_of_le_of_lt hceil hlt)
  exact (sum_ofReal_abs_pathJump_le_eVariationOn_Iio hcad F (m : ℝ≥0) hT).trans
    (eVariationOn.mono x (Set.subset_univ _))

/-- For a càdlàg path, the total size of its jumps is at most its total variation. -/
theorem tsum_enorm_pathJump_le_eVariationOn {x : ℝ≥0 → ℝ} (hcad : IsCadlag x) :
    (∑' s : ℝ≥0, ‖pathJump x s‖ₑ) ≤ eVariationOn x Set.univ := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have hsum : (∑ s ∈ F, ‖pathJump x s‖ₑ) = ∑ s ∈ F, ENNReal.ofReal |pathJump x s| := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Real.enorm_eq_ofReal_abs]
  rw [hsum]
  exact sum_ofReal_abs_pathJump_le_eVariationOn hcad F

end Kallenberg.Internal.Semimartingales
