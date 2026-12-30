/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Internal.Compensator.NullSets
public import Kallenberg.Internal.Compensator.PredictableSigmaField
public import Kallenberg.Internal.Compensator.TimeProcesses
public import Kallenberg.Martingale.OptionalTimes
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Martingale.Convergence
public import Kallenberg.Martingale.ContinuousTime

/-! # Auxiliary results ([kallenberg2021], 10.11)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.NaturalProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 3300

namespace Kallenberg.Internal.Compensator

section Var

variable {x : ℝ≥0 → ℝ}

private noncomputable def nodeVar (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (eVariationOn x (Set.Icc 0 t)).toReal

private lemma nodeVar_zero : nodeVar x 0 = 0 := by
  simp [nodeVar]

private lemma nodeVar_mono (hfin : BoundedVariationOn x Set.univ) : Monotone (nodeVar x) := by
  intro s t hst
  apply ENNReal.toReal_mono
  · exact ne_top_of_le_ne_top hfin (eVariationOn.mono x (by intro y _; exact Set.mem_univ y))
  · exact eVariationOn.mono x (Set.Icc_subset_Icc le_rfl hst)

private lemma nodeVar_nonneg (t : ℝ≥0) : 0 ≤ nodeVar x t := ENNReal.toReal_nonneg

private lemma nodeVar_Icc_ne_top (hfin : BoundedVariationOn x Set.univ) (t : ℝ≥0) :
    eVariationOn x (Set.Icc 0 t) ≠ ∞ :=
  ne_top_of_le_ne_top hfin (eVariationOn.mono x (by intro y _; exact Set.mem_univ y))

private lemma nodeVar_abs_sub_initial (hfin : BoundedVariationOn x Set.univ) (t : ℝ≥0) :
    |x t - x 0| ≤ nodeVar x t := by
  have hb : BoundedVariationOn x (Set.Icc 0 t) := nodeVar_Icc_ne_top hfin t
  have hdist := hb.dist_le (x := t) (y := 0) (by simp) (by simp)
  simpa [nodeVar, Real.dist_eq] using hdist

private lemma nodeVar_add_variation (hfin : BoundedVariationOn x Set.univ) {s t : ℝ≥0} (hst : s ≤ t) :
    nodeVar x t = nodeVar x s + (eVariationOn x (Set.Icc s t)).toReal := by
  have h := eVariationOn.Icc_add_Icc (f := x) (s := Set.univ) (a := 0) (b := s) (c := t) (zero_le : (0 : ℝ≥0) ≤ s) hst (Set.mem_univ s)
  simp only [Set.univ_inter] at h
  have hne1 := nodeVar_Icc_ne_top hfin s
  have hne2 := nodeVar_Icc_ne_top hfin t
  have hsum_fin : eVariationOn x (Set.Icc 0 s) + eVariationOn x (Set.Icc s t) ≠ ∞ := by
    rw [h]; exact hne2
  have hne3 : eVariationOn x (Set.Icc s t) ≠ ∞ := by
    intro hh; rw [hh, add_top] at hsum_fin; exact hsum_fin rfl
  have hto := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add hne1 hne3] at hto
  simpa [nodeVar] using hto.symm

private lemma nodeVar_sub_abs_le (hfin : BoundedVariationOn x Set.univ) {s t : ℝ≥0} (hst : s ≤ t) :
    |x t - x s| ≤ nodeVar x t - nodeVar x s := by
  rw [nodeVar_add_variation hfin hst]
  have hle : ({s,t}:Set ℝ≥0) ⊆ Set.Icc s t := by
    intro y hy
    rcases hy with rfl | rfl <;> simp [hst]
  have hpair : eVariationOn x {s,t} ≤ eVariationOn x (Set.Icc s t) := eVariationOn.mono x hle
  have hfinST : BoundedVariationOn x (Set.Icc s t) := by
    have h1 : eVariationOn x (Set.Icc s t) ≤ eVariationOn x Set.univ :=
      eVariationOn.mono x (by intro y _; exact Set.mem_univ _)
    exact ne_top_of_le_ne_top hfin h1
  have hdist := hfinST.dist_le (x := t) (y := s) (by simp [hst]) (by simp [hst])
  have hconv : dist (x t) (x s) = |x t - x s| := Real.dist_eq _ _
  rw [hconv] at hdist
  have hpairR : |x t - x s| = (eVariationOn x {s,t}).toReal := by
    rw [eVariationOn.pair, edist_dist]
    simp [Real.dist_eq, abs_sub_comm]
  rw [hpairR]
  have := ENNReal.toReal_mono hfinST hpair
  linarith

end Var

end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section VarRrc

variable {x : ℝ≥0 → ℝ}

private lemma nodeVar_isRightContinuous (hfin : BoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) : IsRightContinuous (nodeVar x) := by
  intro t
  have hcont : ContinuousWithinAt x (Set.univ ∩ Set.Ici t) t := by
    simpa [Set.univ_inter] using (continuousWithinAt_Ioi_iff_Ici.1 (hrc t))
  have hlimENN := hfin.tendsto_eVariationOn_Icc_zero_right (s := Set.univ) hcont
  have hlimENN' : Tendsto (fun y => eVariationOn x (Set.Icc t y)) (𝓝 t) (𝓝 0) := by
    simpa [Set.univ_inter] using hlimENN
  have hlimENN'' : Tendsto (fun y => eVariationOn x (Set.Icc t y)) (𝓝[Set.Ioi t] t) (𝓝 0) :=
    hlimENN'.mono_left (nhdsWithin_le_nhds)
  have hlimToReal : Tendsto (fun y => (eVariationOn x (Set.Icc t y)).toReal)
      (𝓝[Set.Ioi t] t) (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal (a := (0 : ℝ≥0∞)) (by simp)).comp hlimENN''
  have hlimSum : Tendsto (fun y => nodeVar x t + (eVariationOn x (Set.Icc t y)).toReal)
      (𝓝[Set.Ioi t] t) (𝓝 (nodeVar x t)) := by
    simpa using tendsto_const_nhds.add hlimToReal
  refine hlimSum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (nodeVar_add_variation hfin (le_of_lt (Set.mem_Ioi.mp hy))).symm

private noncomputable def nodeVarPlus (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (nodeVar x t + (x t - x 0)) / 2

private noncomputable def nodeVarMinus (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  (nodeVar x t - (x t - x 0)) / 2

private lemma nodeVarPlus_nonneg (hfin : BoundedVariationOn x Set.univ) (t : ℝ≥0) :
    0 ≤ nodeVarPlus x t := by
  have h := nodeVar_abs_sub_initial (x := x) hfin t
  have h1 : -(x t - x 0) ≤ nodeVar x t := by
    have := neg_abs_le (x t - x 0)
    linarith [abs_le.mp h]
  dsimp [nodeVarPlus]
  linarith

private lemma nodeVarMinus_nonneg (hfin : BoundedVariationOn x Set.univ) (t : ℝ≥0) :
    0 ≤ nodeVarMinus x t := by
  have h := nodeVar_abs_sub_initial (x := x) hfin t
  have h1 : x t - x 0 ≤ nodeVar x t := (abs_le.mp h).2
  dsimp [nodeVarMinus]
  linarith

private lemma nodeVarPlus_mono (hfin : BoundedVariationOn x Set.univ) : Monotone (nodeVarPlus x) := by
  intro s t hst
  have hv := nodeVar_mono (x := x) hfin hst
  have hsub := nodeVar_sub_abs_le (x := x) hfin hst
  have h1 : x s - x t ≤ |x t - x s| := by
    simpa [abs_sub_comm] using le_abs_self (x s - x t)
  have h2 : x t - x s ≤ |x t - x s| := le_abs_self _
  dsimp [nodeVarPlus]
  linarith

private lemma nodeVarMinus_mono (hfin : BoundedVariationOn x Set.univ) : Monotone (nodeVarMinus x) := by
  intro s t hst
  have hv := nodeVar_mono (x := x) hfin hst
  have hsub := nodeVar_sub_abs_le (x := x) hfin hst
  have h1 : x s - x t ≤ |x t - x s| := by
    simpa [abs_sub_comm] using le_abs_self (x s - x t)
  have h2 : x t - x s ≤ |x t - x s| := le_abs_self _
  dsimp [nodeVarMinus]
  linarith

private lemma nodeVarPlus_zero : nodeVarPlus x 0 = 0 := by
  simp [nodeVarPlus, nodeVar_zero]

private lemma nodeVarMinus_zero : nodeVarMinus x 0 = 0 := by
  simp [nodeVarMinus, nodeVar_zero]

private lemma nodeVar_sub_eq (t : ℝ≥0) : nodeVarPlus x t - nodeVarMinus x t = x t - x 0 := by
  dsimp [nodeVarPlus, nodeVarMinus]
  ring

private lemma nodeVar_add_eq (t : ℝ≥0) :
    nodeVarPlus x t + nodeVarMinus x t = nodeVar x t := by
  dsimp [nodeVarPlus, nodeVarMinus]
  ring

private lemma nodeVarPlus_le_var (hfin : BoundedVariationOn x Set.univ) (t : ℝ≥0) :
    nodeVarPlus x t ≤ nodeVar x t := by
  have h := nodeVarMinus_nonneg (x := x) hfin t
  have hsum := nodeVar_add_eq (x := x) t
  linarith

private lemma nodeVarMinus_le_var (hfin : BoundedVariationOn x Set.univ) (t : ℝ≥0) :
    nodeVarMinus x t ≤ nodeVar x t := by
  have h := nodeVarPlus_nonneg (x := x) hfin t
  have hsum := nodeVar_add_eq (x := x) t
  linarith

end VarRrc
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section VarAdapt

variable {x : ℝ≥0 → ℝ}

private noncomputable def nodeGridPoint (t : ℝ≥0) (d k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) * t / ((d : ℝ≥0) + 1)

private abbrev NodeGridIdx :=
  Σ (n d : ℕ), {k : Fin (n + 1) → ℕ // Monotone k ∧ ∀ i, k i ≤ d + 1}

private instance nodeNodeGridIdxNonempty : Nonempty NodeGridIdx :=
  ⟨⟨0, 0, ⟨fun _ => 0, monotone_const, fun _ => by simp⟩⟩⟩

private noncomputable def nodeGridK (p : NodeGridIdx) (i : ℕ) : ℕ :=
  if h : i ≤ p.1 then p.2.2.1 ⟨i, Nat.lt_succ_of_le h⟩
  else p.2.2.1 ⟨p.1, Nat.lt_succ_self p.1⟩

private noncomputable def nodeGridSeq (t : ℝ≥0) (p : NodeGridIdx) : ℕ → ℝ≥0 :=
  fun i => nodeGridPoint t p.2.1 (nodeGridK p i)

private lemma nodeGridK_mono (p : NodeGridIdx) : Monotone (nodeGridK p) := by
  intro i j hij
  unfold nodeGridK
  by_cases hj : j ≤ p.1
  · have hi : i ≤ p.1 := le_trans hij hj
    rw [dite_eq_left hi, dite_eq_left hj]
    exact p.2.2.2.1 (show (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (p.1 + 1)) ≤ ⟨j, Nat.lt_succ_of_le hj⟩ from hij)
  · by_cases hi : i ≤ p.1
    · rw [dite_eq_left hi, dite_eq_right hj]
      exact p.2.2.2.1 (show (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (p.1 + 1)) ≤ ⟨p.1, Nat.lt_succ_self p.1⟩ from hi)
    · rw [dite_eq_right hi, dite_eq_right hj]

private lemma nodeGridK_le (p : NodeGridIdx) (i : ℕ) : nodeGridK p i ≤ p.2.1 + 1 := by
  unfold nodeGridK
  split_ifs with h
  · exact p.2.2.2.2 _
  · exact p.2.2.2.2 _

private lemma nodeGridPoint_mono (t : ℝ≥0) (d : ℕ) : Monotone (nodeGridPoint t d) := by
  intro a b hab
  unfold nodeGridPoint
  gcongr

private lemma nodeGridPoint_nonneg (t : ℝ≥0) (d k : ℕ) : 0 ≤ nodeGridPoint t d k := by
  unfold nodeGridPoint
  positivity

private lemma nodeGridPoint_le (t : ℝ≥0) (d k : ℕ) (hk : k ≤ d + 1) :
    nodeGridPoint t d k ≤ t := by
  unfold nodeGridPoint
  rw [div_le_iff₀ (by positivity : (0 : ℝ≥0) < (d : ℝ≥0) + 1)]
  have hk' : (k : ℝ≥0) ≤ (d : ℝ≥0) + 1 := by exact_mod_cast hk
  calc
    (k : ℝ≥0) * t ≤ ((d : ℝ≥0) + 1) * t := by gcongr
    _ = t * ((d : ℝ≥0) + 1) := by ring

private lemma nodeGridSeq_mono (t : ℝ≥0) (p : NodeGridIdx) : Monotone (nodeGridSeq t p) :=
  (nodeGridPoint_mono t p.2.1).comp (nodeGridK_mono p)

private lemma nodeGridSeq_mem (t : ℝ≥0) (p : NodeGridIdx) (i : ℕ) :
    nodeGridSeq t p i ∈ Set.Icc (0 : ℝ≥0) t :=
  ⟨nodeGridPoint_nonneg t p.2.1 (nodeGridK p i),
    nodeGridPoint_le t p.2.1 (nodeGridK p i) (nodeGridK_le p i)⟩

end VarAdapt

section VarAdapt2

variable {x : ℝ≥0 → ℝ}

private noncomputable def nodeGridSum (x : ℝ≥0 → ℝ) (t : ℝ≥0) (p : NodeGridIdx) : ℝ :=
  ∑ i ∈ Finset.range p.1, |x (nodeGridSeq t p (i + 1)) - x (nodeGridSeq t p i)|

private lemma nodeGridSum_nonneg (t : ℝ≥0) (p : NodeGridIdx) : 0 ≤ nodeGridSum x t p := by
  unfold nodeGridSum
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

private noncomputable def nodeGridSup (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  sSup (Set.range fun p : NodeGridIdx => nodeGridSum x t p)

private lemma edist_eq_abs_sub (a b : ℝ) : edist a b = ENNReal.ofReal |a - b| := by
  rw [edist_dist, Real.dist_eq]

private lemma nodeGridSum_le_nodeVar (hfin : BoundedVariationOn x Set.univ) (t : ℝ≥0) (p : NodeGridIdx) :
    nodeGridSum x t p ≤ nodeVar x t := by
  have hsum := eVariationOn.sum_le (f := x) (s := Set.Icc 0 t) (n := p.1)
    (u := nodeGridSeq t p) (nodeGridSeq_mono t p) (nodeGridSeq_mem t p)
  have hconv : ENNReal.ofReal (nodeGridSum x t p) =
      ∑ i ∈ Finset.range p.1, edist (x (nodeGridSeq t p (i + 1))) (x (nodeGridSeq t p i)) := by
    unfold nodeGridSum
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    apply Finset.sum_congr rfl
    intro i _
    exact (edist_eq_abs_sub _ _).symm
  change nodeGridSum x t p ≤ (eVariationOn x (Set.Icc 0 t)).toReal
  rw [← ENNReal.ofReal_le_iff_le_toReal (nodeVar_Icc_ne_top hfin t)]
  rw [hconv]
  exact hsum

private lemma nodeGridSum_bddAbove (hfin : BoundedVariationOn x Set.univ) (t : ℝ≥0) :
    BddAbove (Set.range fun p : NodeGridIdx => nodeGridSum x t p) :=
  ⟨nodeVar x t, by rintro _ ⟨p, rfl⟩; exact nodeGridSum_le_nodeVar hfin t p⟩

private lemma nodeGridSum_le_gridSup (hfin : BoundedVariationOn x Set.univ) (t : ℝ≥0)
    (p : NodeGridIdx) : nodeGridSum x t p ≤ nodeGridSup x t :=
  le_csSup (nodeGridSum_bddAbove hfin t) ⟨p, rfl⟩

end VarAdapt2
section VarApprox

variable {x : ℝ≥0 → ℝ}

private noncomputable def nodeApproxK (t : ℝ≥0) (u : ℕ → ℝ≥0) (d i : ℕ) : ℕ :=
  if t = 0 then 0 else Nat.ceil (((d : ℝ≥0) + 1) * (u i / t))

private lemma nodeApproxK_mono {t : ℝ≥0} {u : ℕ → ℝ≥0} (hu : Monotone u) (d : ℕ) :
    Monotone (nodeApproxK t u d) := by
  intro i j hij
  unfold nodeApproxK
  by_cases ht : t = 0
  · simp [ht]
  · simp only [ht, ↓reduceIte]
    have hpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    have hdiv : u i / t ≤ u j / t := div_le_div_of_nonneg_right (hu hij) (zero_le : (0 : ℝ≥0) ≤ t)
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_left hdiv (zero_le : (0 : ℝ≥0) ≤ ((d : ℝ≥0) + 1)))

private lemma nodeApproxK_le {t : ℝ≥0} {u : ℕ → ℝ≥0} (hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ≥0) t)
    (d i : ℕ) : nodeApproxK t u d i ≤ d + 1 := by
  unfold nodeApproxK
  by_cases ht : t = 0
  · simp [ht]
  · simp only [ht, ↓reduceIte]
    have hpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    have hle : u i / t ≤ 1 := by
      rw [div_le_one hpos]
      exact (hu_mem i).2
    have hmul : ((d : ℝ≥0) + 1) * (u i / t) ≤ ((d : ℝ≥0) + 1) := by
      simpa using mul_le_mul_of_nonneg_left hle (zero_le : (0 : ℝ≥0) ≤ ((d : ℝ≥0) + 1))
    exact (Nat.ceil_le).mpr (by exact_mod_cast hmul)

private noncomputable def nodeApproxIdx (t : ℝ≥0) (u : ℕ → ℝ≥0) (hu : Monotone u)
    (hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ≥0) t) (n d : ℕ) : NodeGridIdx :=
  ⟨n, d, ⟨fun i => nodeApproxK t u d i,
    fun _ _ h => nodeApproxK_mono hu d h,
    fun i => nodeApproxK_le hu_mem d i⟩⟩

private lemma nodeGridSeq_approx_apply {t : ℝ≥0} {u : ℕ → ℝ≥0} (hu : Monotone u)
    (hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ≥0) t) (n d i : ℕ) (hi : i ≤ n) :
    nodeGridSeq t (nodeApproxIdx t u hu hu_mem n d) i = nodeGridPoint t d (nodeApproxK t u d i) := by
  unfold nodeGridSeq nodeGridK
  rw [dite_eq_left (show i ≤ (nodeApproxIdx t u hu hu_mem n d).1 from hi)]
  rfl

private lemma nodeApprox_lower {t : ℝ≥0} {u : ℕ → ℝ≥0} (hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ≥0) t)
    (d i : ℕ) : u i ≤ nodeGridPoint t d (nodeApproxK t u d i) := by
  unfold nodeApproxK nodeGridPoint
  by_cases ht : t = 0
  · simp only [ht, ↓reduceIte, zero_mul, zero_div, Nat.cast_zero]
    have hui : u i = 0 := by
      have h := hu_mem i
      have h0 : t = 0 := ht
      exact le_antisymm (by simpa [ht] using h.2) h.1
    rw [hui]
  · simp only [ht, ↓reduceIte]
    have hpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    have hD : (0 : ℝ≥0) < (d : ℝ≥0) + 1 := by positivity
    have hceil : ((d : ℝ≥0) + 1) * (u i / t) ≤ ((Nat.ceil (((d : ℝ≥0) + 1) * (u i / t)) : ℕ) : ℝ≥0) :=
      Nat.le_ceil _
    have hmul : u i ≤ ((Nat.ceil (((d : ℝ≥0) + 1) * (u i / t)) : ℕ) : ℝ≥0) * (t / ((d : ℝ≥0) + 1)) := by
      calc
        u i = (((d : ℝ≥0) + 1) * (u i / t)) * (t / ((d : ℝ≥0) + 1)) := by
          field_simp [ht]
        _ ≤ ((Nat.ceil (((d : ℝ≥0) + 1) * (u i / t)) : ℕ) : ℝ≥0) * (t / ((d : ℝ≥0) + 1)) := by
          gcongr
    calc
      u i ≤ ((Nat.ceil (((d : ℝ≥0) + 1) * (u i / t)) : ℕ) : ℝ≥0) * (t / ((d : ℝ≥0) + 1)) := hmul
      _ = ((Nat.ceil (((d : ℝ≥0) + 1) * (u i / t)) : ℕ) : ℝ≥0) * t / ((d : ℝ≥0) + 1) := by
        rw [mul_div_assoc]

end VarApprox

section VarApprox2

variable {x : ℝ≥0 → ℝ}

private lemma tendsto_div_nat_add_one (c : ℝ≥0) :
    Tendsto (fun d : ℕ => c / ((d : ℝ≥0) + 1)) atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  have h2 : Tendsto (fun d : ℕ => (1 / ((d : ℝ≥0) + 1)) * c) atTop (𝓝 ((0 : ℝ≥0) * c)) :=
    h.mul tendsto_const_nhds
  have h3 : (fun d : ℕ => (1 / ((d : ℝ≥0) + 1)) * c) = fun d : ℕ => c / ((d : ℝ≥0) + 1) := by
    funext d
    rw [one_div, inv_mul_eq_div]
  rw [h3] at h2
  simpa using h2

private lemma nodeApprox_upper {t : ℝ≥0} {u : ℕ → ℝ≥0} (_hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ≥0) t)
    (d i : ℕ) :
    nodeGridPoint t d (nodeApproxK t u d i) ≤ u i + t / ((d : ℝ≥0) + 1) := by
  unfold nodeApproxK nodeGridPoint
  by_cases ht : t = 0
  · simp [ht]
  · simp only [ht, ↓reduceIte]
    have hD : (0 : ℝ≥0) < (d : ℝ≥0) + 1 := by positivity
    have harg : 0 ≤ ((d : ℝ≥0) + 1) * (u i / t) := by positivity
    have hceil : ((Nat.ceil (((d : ℝ≥0) + 1) * (u i / t)) : ℕ) : ℝ≥0) <
        ((d : ℝ≥0) + 1) * (u i / t) + 1 := Nat.ceil_lt_add_one harg
    calc
      ((Nat.ceil (((d : ℝ≥0) + 1) * (u i / t)) : ℕ) : ℝ≥0) * t / ((d : ℝ≥0) + 1)
          = ((Nat.ceil (((d : ℝ≥0) + 1) * (u i / t)) : ℕ) : ℝ≥0) * (t / ((d : ℝ≥0) + 1)) := by
            rw [mul_div_assoc]
      _ ≤ (((d : ℝ≥0) + 1) * (u i / t) + 1) * (t / ((d : ℝ≥0) + 1)) := by gcongr
      _ = u i + t / ((d : ℝ≥0) + 1) := by
        field_simp [ht]

private lemma nodeApproxSeq_tendsto {t : ℝ≥0} {u : ℕ → ℝ≥0} (hu : Monotone u)
    (hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ≥0) t) (n i : ℕ) (hi : i ≤ n) :
    Tendsto (fun d : ℕ => nodeGridSeq t (nodeApproxIdx t u hu hu_mem n d) i) atTop (𝓝 (u i)) := by
  have hdiv := tendsto_div_nat_add_one t
  have hupper : Tendsto (fun d : ℕ => u i + t / ((d : ℝ≥0) + 1)) atTop (𝓝 (u i)) := by
    have := (tendsto_const_nhds (x := u i)).add hdiv
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
  · intro d
    dsimp only
    rw [nodeGridSeq_approx_apply hu hu_mem n d i hi]
    exact nodeApprox_lower hu_mem d i
  · intro d
    dsimp only
    rw [nodeGridSeq_approx_apply hu hu_mem n d i hi]
    exact nodeApprox_upper hu_mem d i

private lemma nodeApprox_x_tendsto (hrc : IsRightContinuous x) {t : ℝ≥0} {u : ℕ → ℝ≥0}
    (hu : Monotone u) (hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ≥0) t) (n i : ℕ) (hi : i ≤ n) :
    Tendsto (fun d : ℕ => x (nodeGridSeq t (nodeApproxIdx t u hu hu_mem n d) i)) atTop (𝓝 (x (u i))) := by
  have hlim := nodeApproxSeq_tendsto hu hu_mem n i hi
  have hmem : Tendsto (fun d : ℕ => nodeGridSeq t (nodeApproxIdx t u hu hu_mem n d) i)
      atTop (𝓝[Set.Ici (u i)] (u i)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hlim, ?_⟩
    filter_upwards with d
    rw [nodeGridSeq_approx_apply hu hu_mem n d i hi]
    exact Set.mem_Ici.mpr (nodeApprox_lower hu_mem d i)
  have hcont : Tendsto x (𝓝[Set.Ici (u i)] (u i)) (𝓝 (x (u i))) :=
    (continuousWithinAt_Ioi_iff_Ici.1 (hrc (u i))).tendsto
  exact hcont.comp hmem

private lemma nodeGridSeq_bounded_sum_le_gridSup (hfin : BoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) {t : ℝ≥0} {u : ℕ → ℝ≥0} (hu : Monotone u)
    (hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ≥0) t) (n : ℕ) :
    (∑ i ∈ Finset.range n, |x (u (i + 1)) - x (u i)|) ≤ nodeGridSup x t := by
  let S : ℝ := ∑ i ∈ Finset.range n, |x (u (i + 1)) - x (u i)|
  let Sd : ℕ → ℝ := fun d => nodeGridSum x t (nodeApproxIdx t u hu hu_mem n d)
  have hconv : Tendsto Sd atTop (𝓝 S) := by
    have hterm : ∀ i ∈ Finset.range n,
        Tendsto (fun d => |x (nodeGridSeq t (nodeApproxIdx t u hu hu_mem n d) (i + 1)) -
            x (nodeGridSeq t (nodeApproxIdx t u hu hu_mem n d) i)|) atTop
          (𝓝 |x (u (i + 1)) - x (u i)|) := by
      intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      have h1 := nodeApprox_x_tendsto hrc hu hu_mem n (i + 1) (Nat.succ_le_of_lt hi')
      have h2 := nodeApprox_x_tendsto hrc hu hu_mem n i (Nat.le_of_lt hi')
      exact continuous_abs.continuousAt.tendsto.comp (h1.sub h2)
    have hsum := tendsto_finsetSum (s := Finset.range n) hterm
    -- compare Sd with the finite sum
    refine hsum.congr' ?_
    filter_upwards with d
    dsimp [Sd, nodeGridSum]
    rfl
  have hle : ∀ d, Sd d ≤ nodeGridSup x t := fun d =>
    nodeGridSum_le_gridSup hfin t (nodeApproxIdx t u hu hu_mem n d)
  exact le_of_tendsto hconv (Filter.Eventually.of_forall hle)

private lemma nodeVar_le_gridSup (hfin : BoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (t : ℝ≥0) :
    nodeVar x t ≤ nodeGridSup x t := by
  let G : ℝ := nodeGridSup x t
  have hG_nonneg : 0 ≤ G := by
    let p0 : NodeGridIdx := ⟨0, 0, ⟨fun _ => 0, monotone_const, fun _ => by simp⟩⟩
    exact (nodeGridSum_nonneg (x := x) t p0).trans (nodeGridSum_le_gridSup hfin t p0)
  have hle_enn : eVariationOn x (Set.Icc 0 t) ≤ ENNReal.ofReal G := by
    apply iSup_le
    rintro ⟨n, ⟨u, hu, hu_mem⟩⟩
    have hS := nodeGridSeq_bounded_sum_le_gridSup (x := x) hfin hrc hu hu_mem n
    have hconv : ENNReal.ofReal (∑ i ∈ Finset.range n, |x (u (i + 1)) - x (u i)|) =
        ∑ i ∈ Finset.range n, edist (x (u (i + 1))) (x (u i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
      apply Finset.sum_congr rfl
      intro i _
      exact (edist_eq_abs_sub _ _).symm
    rw [← hconv]
    exact ENNReal.ofReal_le_ofReal hS
  have hfin_enn := nodeVar_Icc_ne_top hfin t
  have hto := ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := G)) hle_enn
  rw [ENNReal.toReal_ofReal hG_nonneg] at hto
  simpa [nodeVar] using hto

end VarApprox2
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section VarAdapt3

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}

private lemma nodeVar_eq_gridSup {x : ℝ≥0 → ℝ} (hfin : BoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) (t : ℝ≥0) :
    nodeVar x t = nodeGridSup x t := by
  apply le_antisymm
  · exact nodeVar_le_gridSup hfin hrc t
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨p, rfl⟩
    exact nodeGridSum_le_nodeVar hfin t p

private lemma nodeGridSup_adapted (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ) :
    ∀ t : ℝ≥0, Measurable[𝓕 t] fun ω => nodeVar (fun s => M s ω) t := by
  intro t
  have heq : (fun ω => nodeVar (fun s => M s ω) t) =
      fun ω => nodeGridSup (fun s => M s ω) t := by
    funext ω
    exact nodeVar_eq_gridSup (hfin ω) (hrc ω) t
  rw [heq]
  unfold nodeGridSup
  have : Countable NodeGridIdx := by
    unfold NodeGridIdx
    infer_instance
  have hmeas : Measurable[𝓕 t]
      (fun ω => sSup ((fun p : NodeGridIdx => nodeGridSum (fun s => M s ω) t p) '' Set.univ)) := by
    apply Measurable.sSup Set.countable_univ
    intro p _
    unfold nodeGridSum
    apply Finset.measurable_sum
    intro i _
    have hsub : Measurable[𝓕 t] (fun ω => M (nodeGridSeq t p (i + 1)) ω - M (nodeGridSeq t p i) ω) := by
      apply Measurable.sub
      · have hmem := nodeGridSeq_mem t p (i + 1)
        exact ((hM.stronglyAdapted (nodeGridSeq t p (i + 1))).mono (𝓕.mono hmem.2)).measurable
      · have hmem := nodeGridSeq_mem t p i
        exact ((hM.stronglyAdapted (nodeGridSeq t p i)).mono (𝓕.mono hmem.2)).measurable
    exact continuous_abs.measurable.comp hsub
  simpa [Set.image_univ] using hmeas

end VarAdapt3
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section VarProc

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}

private noncomputable def nodeVarProc (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  nodeVar (fun s => M s ω) t

private noncomputable def nodeVarPlusProc (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  nodeVarPlus (fun s => M s ω) t

private noncomputable def nodeVarMinusProc (M : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  nodeVarMinus (fun s => M s ω) t

private lemma nodeVarPlus_rrc {x : ℝ≥0 → ℝ} (hfin : BoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) : IsRightContinuous (nodeVarPlus x) := by
  have hW := nodeVar_isRightContinuous hfin hrc
  have hsub : IsRightContinuous (fun t : ℝ≥0 => x t - x 0) :=
    hrc.continuous_comp₂ (IsRightContinuous.const) continuous_sub
  have hsum : IsRightContinuous (fun t : ℝ≥0 => nodeVar x t + (x t - x 0)) := hW.add hsub
  have hcomp := hsum.continuous_comp (g := fun y : ℝ => y / 2) (continuous_id.div_const 2)
  convert hcomp using 1
  funext t
  simp [nodeVarPlus]

private lemma nodeVarMinus_rrc {x : ℝ≥0 → ℝ} (hfin : BoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) : IsRightContinuous (nodeVarMinus x) := by
  have hW := nodeVar_isRightContinuous hfin hrc
  have hsub : IsRightContinuous (fun t : ℝ≥0 => x t - x 0) :=
    hrc.continuous_comp₂ (IsRightContinuous.const) continuous_sub
  have hsum : IsRightContinuous (fun t : ℝ≥0 => nodeVar x t - (x t - x 0)) := hW.sub hsub
  have hcomp := hsum.continuous_comp (g := fun y : ℝ => y / 2) (continuous_id.div_const 2)
  convert hcomp using 1
  funext t
  simp [nodeVarMinus]

private lemma nodeVarProc_isIncreasingProcess (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ) :
    IsIncreasingProcess 𝓕 (nodeVarProc M) := by
  refine ⟨nodeGridSup_adapted hM hrc hfin, fun ω => nodeVar_zero, fun ω => nodeVar_mono (hfin ω),
    fun ω => nodeVar_isRightContinuous (hfin ω) (hrc ω)⟩

private lemma nodeVarPlusProc_isIncreasingProcess (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ) :
    IsIncreasingProcess 𝓕 (nodeVarPlusProc M) := by
  refine ⟨?_, fun ω => nodeVarPlus_zero, fun ω => nodeVarPlus_mono (hfin ω),
    fun ω => nodeVarPlus_rrc (hfin ω) (hrc ω)⟩
  intro t
  have hW : Measurable[𝓕 t] (fun ω => nodeVar (fun s => M s ω) t) :=
    nodeGridSup_adapted hM hrc hfin t
  have hMt : Measurable[𝓕 t] (fun ω => M t ω) := (hM.stronglyAdapted t).measurable
  have hM0 : Measurable[𝓕 t] (fun ω => M 0 ω) :=
    ((hM.stronglyAdapted 0).mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t))).measurable
  change Measurable[𝓕 t] (fun ω => (nodeVar (fun s => M s ω) t + (M t ω - M 0 ω)) / 2)
  exact (hW.add (hMt.sub hM0)).div_const 2

private lemma nodeVarMinusProc_isIncreasingProcess (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ) :
    IsIncreasingProcess 𝓕 (nodeVarMinusProc M) := by
  refine ⟨?_, fun ω => nodeVarMinus_zero, fun ω => nodeVarMinus_mono (hfin ω),
    fun ω => nodeVarMinus_rrc (hfin ω) (hrc ω)⟩
  intro t
  have hW : Measurable[𝓕 t] (fun ω => nodeVar (fun s => M s ω) t) :=
    nodeGridSup_adapted hM hrc hfin t
  have hMt : Measurable[𝓕 t] (fun ω => M t ω) := (hM.stronglyAdapted t).measurable
  have hM0 : Measurable[𝓕 t] (fun ω => M 0 ω) :=
    ((hM.stronglyAdapted 0).mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t))).measurable
  change Measurable[𝓕 t] (fun ω => (nodeVar (fun s => M s ω) t - (M t ω - M 0 ω)) / 2)
  exact (hW.sub (hMt.sub hM0)).div_const 2

end VarProc
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section PathMeasureBasic

private lemma node_stieltjesFunction_eq_of_rrc {x : ℝ≥0 → ℝ} (hmono : Monotone x)
    (hrc : IsRightContinuous x) : ⇑hmono.stieltjesFunction = x := by
  funext t
  rw [Monotone.stieltjesFunction_eq hmono t]
  exact rightLim_eq_of_tendsto (hrc t)

private lemma node_pathMeasure_Ioc {x : ℝ≥0 → ℝ} (hmono : Monotone x)
    (hrc : IsRightContinuous x) (a b : ℝ≥0) :
    pathMeasure x (Set.Ioc a b) = ENNReal.ofReal (x b - x a) := by
  rw [pathMeasure, dite_eq_left hmono, StieltjesFunction.measure_Ioc,
    node_stieltjesFunction_eq_of_rrc hmono hrc]

private lemma node_pathMeasure_zero {x : ℝ≥0 → ℝ} (hmono : Monotone x)
    (hrc : IsRightContinuous x) : pathMeasure x {0} = 0 := by
  rw [pathMeasure, dite_eq_left hmono, StieltjesFunction.measure_singleton,
    node_stieltjesFunction_eq_of_rrc hmono hrc]
  have hleft : Function.leftLim x 0 = x 0 := by
    apply leftLim_eq_of_isBot
    intro b
    exact (zero_le : (0 : ℝ≥0) ≤ b)
  rw [hleft, sub_self, ENNReal.ofReal_zero]

private lemma node_pathMeasure_univ_eq_Ioi0 {x : ℝ≥0 → ℝ} (hmono : Monotone x)
    (hrc : IsRightContinuous x) : pathMeasure x Set.univ = pathMeasure x (Set.Ioi 0) := by
  have hset : (Set.univ : Set ℝ≥0) = ({0} : Set ℝ≥0) ∪ Set.Ioi 0 := by
    ext y
    simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi, true_iff]
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ y) with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  have hdisj : Disjoint ({0} : Set ℝ≥0) (Set.Ioi 0) := by
    rw [Set.disjoint_singleton_left]
    intro h
    exact (lt_irrefl (0 : ℝ≥0)) (by simpa only [Set.mem_Ioi] using h)
  rw [hset, measure_union hdisj measurableSet_Ioi, node_pathMeasure_zero hmono hrc, zero_add]

private lemma node_pathMeasure_Ioi_eq_iSup {x : ℝ≥0 → ℝ} (hmono : Monotone x)
    (hrc : IsRightContinuous x) (s : ℝ≥0) :
    pathMeasure x (Set.Ioi s) =
      ⨆ n : ℕ, ENNReal.ofReal (x (s + ((n : ℝ≥0) + 1)) - x s) := by
  let f : ℕ → Set ℝ≥0 := fun n => Set.Ioc s (s + ((n : ℝ≥0) + 1))
  have hmonof : Monotone f := by
    intro m n hmn y hy
    refine ⟨hy.1, ?_⟩
    calc
      y ≤ s + ((m : ℝ≥0) + 1) := hy.2
      _ ≤ s + ((n : ℝ≥0) + 1) := by
        have hmn' : (m : ℝ≥0) ≤ (n : ℝ≥0) := Nat.cast_le.mpr hmn
        exact add_le_add_right (add_le_add_left hmn' (1 : ℝ≥0)) s
  have hunion : Set.Ioi s = ⋃ n, f n := by
    ext y
    simp only [Set.mem_Ioi, Set.mem_iUnion, f, Set.mem_Ioc]
    constructor
    · intro hys
      obtain ⟨n, hn⟩ := exists_nat_ge y
      refine ⟨n, hys, ?_⟩
      calc
        y ≤ (n : ℝ≥0) := hn
        _ ≤ ((n : ℝ≥0) + 1) := le_add_right le_rfl
        _ ≤ s + ((n : ℝ≥0) + 1) := le_add_left le_rfl
    · rintro ⟨n, hys, hyb⟩
      exact hys
  rw [hunion, hmonof.measure_iUnion]
  apply iSup_congr
  intro n
  exact node_pathMeasure_Ioc hmono hrc s (s + ((n : ℝ≥0) + 1))

end PathMeasureBasic
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section EvalMeas

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

private noncomputable def nodeEval (μ : Ω → Measure ℝ≥0) (B : Set (ℝ≥0 × Ω)) (ω : Ω) : ℝ≥0∞ :=
  μ ω {t : ℝ≥0 | (t, ω) ∈ B}

private def nodePredPi (𝓕 : Filtration ℝ≥0 m) : Set (Set (ℝ≥0 × Ω)) :=
  {B | ∃ A : Set Ω, MeasurableSet[𝓕 0] A ∧ B = Set.univ ×ˢ A} ∪
    {B | ∃ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A ∧ B = Set.Ioi t ×ˢ A}

private lemma nodePredPi_isPiSystem (𝓕 : Filtration ℝ≥0 m) : IsPiSystem (nodePredPi 𝓕) := by
  intro B₁ hB₁ B₂ hB₂ hne
  simp only [nodePredPi, Set.mem_union, Set.mem_ofPred_eq] at hB₁ hB₂ ⊢
  rcases hB₁ with ⟨A₁, hA₁, rfl⟩ | ⟨s₁, A₁, hA₁, rfl⟩
  · rcases hB₂ with ⟨A₂, hA₂, rfl⟩ | ⟨s₂, A₂, hA₂, rfl⟩
    · left
      refine ⟨A₁ ∩ A₂, hA₁.inter hA₂, ?_⟩
      ext p
      simp [Set.mem_prod]
    · right
      refine ⟨s₂, A₁ ∩ A₂, ?_, ?_⟩
      · exact (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ s₂) _ hA₁).inter hA₂
      · ext p
        simp [Set.mem_prod, Set.mem_Ioi]
        tauto
  · rcases hB₂ with ⟨A₂, hA₂, rfl⟩ | ⟨s₂, A₂, hA₂, rfl⟩
    · right
      refine ⟨s₁, A₁ ∩ A₂, ?_, ?_⟩
      · exact hA₁.inter (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ s₁) _ hA₂)
      · ext p
        simp [Set.mem_prod, Set.mem_Ioi, and_assoc]
    · right
      refine ⟨max s₁ s₂, A₁ ∩ A₂, ?_, ?_⟩
      · exact ((𝓕.mono (le_max_left s₁ s₂) _ hA₁).inter (𝓕.mono (le_max_right s₁ s₂) _ hA₂))
      · ext p
        simp [Set.mem_prod, Set.mem_Ioi, max_lt_iff, and_assoc]
        tauto

private lemma nodePred_le_prod (𝓕 : Filtration ℝ≥0 m) :
    𝓕.predictable ≤ (inferInstance : MeasurableSpace ℝ≥0).prod m := by
  rw [predictable_eq_generateFrom_prod]
  refine MeasurableSpace.generateFrom_le ?_
  rintro B (⟨A, hA, rfl⟩ | ⟨t, A, hA, rfl⟩)
  · exact MeasurableSet.prod MeasurableSet.univ (𝓕.le 0 A hA)
  · exact MeasurableSet.prod measurableSet_Ioi (𝓕.le t A hA)

private lemma nodeEval_measurable {μ : Ω → Measure ℝ≥0} (hμ : Measurable μ)
    (hfinite : ∀ ω, μ ω Set.univ ≠ ∞) :
    ∀ B : Set (ℝ≥0 × Ω), MeasurableSet[𝓕.predictable] B →
      Measurable fun ω => nodeEval μ B ω := by
  classical
  intro B hB
  have hle := nodePred_le_prod (𝓕 := 𝓕)
  refine MeasurableSpace.induction_on_inter
    (C := fun B _ => Measurable fun ω => nodeEval μ B ω)
    (predictable_eq_generateFrom_prod 𝓕) (nodePredPi_isPiSystem 𝓕) ?_ ?_ ?_ ?_ B hB
  · simp [nodeEval]
  · rintro t (⟨A, hA, rfl⟩ | ⟨s, A, hA, rfl⟩)
    · have hA' : MeasurableSet[m] A := 𝓕.le 0 A hA
      have hslice : ∀ ω, {t : ℝ≥0 | (t, ω) ∈ Set.univ ×ˢ A} =
          if ω ∈ A then Set.univ else ∅ := by
        intro ω
        ext t
        by_cases hω : ω ∈ A <;> simp [hω]
      have hfun : (fun ω => nodeEval μ (Set.univ ×ˢ A) ω) =
          fun ω => if ω ∈ A then μ ω Set.univ else 0 := by
        funext ω
        by_cases hω : ω ∈ A
        · simp only [nodeEval, hslice ω, ite_eq_left hω]
        · simp only [nodeEval, hslice ω, ite_eq_right hω, measure_empty]
      rw [hfun]
      have hμuniv : Measurable fun ω => μ ω Set.univ :=
        (Measure.measurable_coe MeasurableSet.univ).comp hμ
      exact hμuniv.ite hA' (measurable_const : Measurable fun _ : Ω => (0 : ℝ≥0∞))
    · have hA' : MeasurableSet[m] A := 𝓕.le s A hA
      have hslice : ∀ ω, {t : ℝ≥0 | (t, ω) ∈ Set.Ioi s ×ˢ A} =
          if ω ∈ A then Set.Ioi s else ∅ := by
        intro ω
        ext t
        by_cases hω : ω ∈ A <;> simp [hω]
      have hfun : (fun ω => nodeEval μ (Set.Ioi s ×ˢ A) ω) =
          fun ω => if ω ∈ A then μ ω (Set.Ioi s) else 0 := by
        funext ω
        by_cases hω : ω ∈ A
        · simp only [nodeEval, hslice ω, ite_eq_left hω]
        · simp only [nodeEval, hslice ω, ite_eq_right hω, measure_empty]
      rw [hfun]
      have hμIoi : Measurable fun ω => μ ω (Set.Ioi s) :=
        (Measure.measurable_coe measurableSet_Ioi).comp hμ
      exact hμIoi.ite hA' (measurable_const : Measurable fun _ : Ω => (0 : ℝ≥0∞))
  · intro t htm ih
    have hEq : (fun ω => nodeEval μ tᶜ ω) = fun ω => μ ω Set.univ - nodeEval μ t ω := by
      funext ω
      unfold nodeEval
      have hslice : {x : ℝ≥0 | (x, ω) ∈ tᶜ} = ({x : ℝ≥0 | (x, ω) ∈ t})ᶜ := by
        ext x
        simp
      rw [hslice]
      have hsmeas : MeasurableSet {x : ℝ≥0 | (x, ω) ∈ t} :=
        (hle t htm).preimage (measurable_prodMk_right (y := ω))
      have hfin : μ ω {x : ℝ≥0 | (x, ω) ∈ t} ≠ ∞ :=
        ne_top_of_le_ne_top (hfinite ω) (measure_mono (Set.subset_univ _))
      exact measure_compl hsmeas hfin
    rw [hEq]
    have h1 : Measurable fun ω => μ ω Set.univ :=
      (Measure.measurable_coe MeasurableSet.univ).comp hμ
    have h2 : Measurable fun ω => nodeEval μ t ω := ih
    measurability
  · intro f hdisj hfm ih
    have hEq : (fun ω => nodeEval μ (⋃ i, f i) ω) =
        fun ω => ∑' i, nodeEval μ (f i) ω := by
      funext ω
      unfold nodeEval
      have hslice : {x : ℝ≥0 | (x, ω) ∈ ⋃ i, f i} = ⋃ i, {x : ℝ≥0 | (x, ω) ∈ f i} := by
        ext x
        simp
      rw [hslice]
      apply measure_iUnion
      · intro i j hij
        exact Set.disjoint_left.mpr fun x hxi hxj => Set.disjoint_left.mp (hdisj hij) hxi hxj
      · intro i
        exact (hle (f i) (hfm i)).preimage (measurable_prodMk_right (y := ω))
    rw [hEq]
    exact Measurable.tsum ih

end EvalMeas
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section TotalVar

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}

private lemma eVariationOn_univ_eq_iSup_Icc (x : ℝ≥0 → ℝ) :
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

private lemma eVariationOn_path_measurable (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ) :
    Measurable fun ω => eVariationOn (fun t ↦ M t ω) Set.univ := by
  have heq : (fun ω => eVariationOn (fun t ↦ M t ω) Set.univ) =
      fun ω => ⨆ n : ℕ, ENNReal.ofReal (nodeVarProc M n ω) := by
    funext ω
    rw [eVariationOn_univ_eq_iSup_Icc]
    apply iSup_congr
    intro n
    have hne := nodeVar_Icc_ne_top (hfin ω) (n : ℝ≥0)
    have hEq : ENNReal.ofReal (nodeVarProc M n ω) =
        eVariationOn (fun t => M t ω) (Set.Icc 0 (n : ℝ≥0)) := by
      rw [nodeVarProc, nodeVar, ENNReal.ofReal_toReal hne]
    exact hEq.symm
  rw [heq]
  apply Measurable.iSup
  intro n
  have hmeas : Measurable fun ω => nodeVarProc M (n : ℝ≥0) ω := by
    have h := (nodeGridSup_adapted hM hrc hfin (n : ℝ≥0)).mono (𝓕.le (n : ℝ≥0)) le_rfl
    simpa [nodeVarProc] using h
  exact ENNReal.measurable_ofReal.comp hmeas

private noncomputable def nodeTotalVar (M : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ :=
  (eVariationOn (fun t ↦ M t ω) Set.univ).toReal

private lemma nodeTotalVar_integrable (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hvar : ∫⁻ ω, eVariationOn (fun t ↦ M t ω) Set.univ ∂P < ∞) :
    Integrable (nodeTotalVar M) P :=
  integrable_toReal_of_lintegral_ne_top (eVariationOn_path_measurable hM hrc hfin).aemeasurable hvar.ne

private lemma nodeVarProc_le_total (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (t : ℝ≥0) (ω : Ω) : nodeVarProc M t ω ≤ nodeTotalVar M ω := by
  unfold nodeVarProc nodeTotalVar nodeVar
  apply ENNReal.toReal_mono (hfin ω)
  exact eVariationOn.mono (f := fun t => M t ω) (by intro y _; exact Set.mem_univ y)

end TotalVar
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section RectEq

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}

private lemma nodeVarPlusProc_le_total (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (t : ℝ≥0) (ω : Ω) : nodeVarPlusProc M t ω ≤ nodeTotalVar M ω :=
  (nodeVarPlus_le_var (hfin ω) t).trans (nodeVarProc_le_total hfin t ω)

private lemma nodeVarMinusProc_le_total (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (t : ℝ≥0) (ω : Ω) : nodeVarMinusProc M t ω ≤ nodeTotalVar M ω :=
  (nodeVarMinus_le_var (hfin ω) t).trans (nodeVarProc_le_total hfin t ω)

private lemma pathMeasure_le_of_bound {x : ℝ≥0 → ℝ} (hmono : Monotone x)
    (hrc : IsRightContinuous x) (h0 : x 0 = 0) {B : ℝ≥0∞}
    (hle : ∀ t, ENNReal.ofReal (x t) ≤ B) : pathMeasure x Set.univ ≤ B := by
  rw [node_pathMeasure_univ_eq_Ioi0 hmono hrc,
    node_pathMeasure_Ioi_eq_iSup hmono hrc 0]
  apply iSup_le
  intro n
  rw [zero_add, h0, sub_zero]
  exact hle ((n : ℝ≥0) + 1)

private lemma nodeTotalVar_ennreal_eq (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (ω : Ω) : ENNReal.ofReal (nodeTotalVar M ω) = eVariationOn (fun t ↦ M t ω) Set.univ := by
  unfold nodeTotalVar
  exact ENNReal.ofReal_toReal (hfin ω)

private lemma nodeTotalVar_nonneg (ω : Ω) : 0 ≤ nodeTotalVar M ω := ENNReal.toReal_nonneg

omit [IsProbabilityMeasure P] in
private lemma nodeVarPlusProc_measurable (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ) (t : ℝ≥0) :
    Measurable fun ω => nodeVarPlusProc M t ω := by
  have hA := nodeVarPlusProc_isIncreasingProcess hM hrc hfin
  exact (hA.adapted t).mono (𝓕.le t) le_rfl

omit [IsProbabilityMeasure P] in
private lemma nodeVarMinusProc_measurable (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ) (t : ℝ≥0) :
    Measurable fun ω => nodeVarMinusProc M t ω := by
  have hA := nodeVarMinusProc_isIncreasingProcess hM hrc hfin
  exact (hA.adapted t).mono (𝓕.le t) le_rfl

omit [IsProbabilityMeasure P] in
private lemma nodeVarPlusProc_integrable (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hvar : ∫⁻ ω, eVariationOn (fun t ↦ M t ω) Set.univ ∂P < ∞) (t : ℝ≥0) :
    Integrable (fun ω => nodeVarPlusProc M t ω) P := by
  have hV := nodeTotalVar_integrable hM hrc hfin hvar
  refine hV.mono' (nodeVarPlusProc_measurable hM hrc hfin t).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ nodeVarPlusProc M t ω from nodeVarPlus_nonneg (hfin ω) t)]
  exact nodeVarPlusProc_le_total hfin t ω

omit [IsProbabilityMeasure P] in
private lemma nodeVarMinusProc_integrable (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hvar : ∫⁻ ω, eVariationOn (fun t ↦ M t ω) Set.univ ∂P < ∞) (t : ℝ≥0) :
    Integrable (fun ω => nodeVarMinusProc M t ω) P := by
  have hV := nodeTotalVar_integrable hM hrc hfin hvar
  refine hV.mono' (nodeVarMinusProc_measurable hM hrc hfin t).aestronglyMeasurable ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ nodeVarMinusProc M t ω from nodeVarMinus_nonneg (hfin ω) t)]
  exact nodeVarMinusProc_le_total hfin t ω

private lemma node_eval_Ioc_eq_ofReal (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω) {s T : ℝ≥0} (_hsT : s ≤ T) (A : Set Ω)
    (ω : Ω) :
    nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) (Set.Ioc s T ×ˢ A) ω =
      ENNReal.ofReal (A.indicator (fun ω => nodeVarPlusProc M T ω - nodeVarPlusProc M s ω) ω) := by
  classical
  unfold nodeEval
  by_cases hω : ω ∈ A
  · have hslice : {t : ℝ≥0 | (t, ω) ∈ Set.Ioc s T ×ˢ A} = Set.Ioc s T := by
      ext t
      simp [hω]
    rw [hslice]
    simp only [nodeVarPlusProc]
    rw [node_pathMeasure_Ioc (nodeVarPlus_mono (hfin ω)) (nodeVarPlus_rrc (hfin ω) (hrc ω)),
      Set.indicator_of_mem hω]
  · have hslice : {t : ℝ≥0 | (t, ω) ∈ Set.Ioc s T ×ˢ A} = ∅ := by
      ext t
      simp [hω]
    rw [hslice, measure_empty, Set.indicator_of_notMem hω, ENNReal.ofReal_zero]

private lemma node_eval_Ioc_eq_ofReal_minus
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω) {s T : ℝ≥0} (_hsT : s ≤ T) (A : Set Ω)
    (ω : Ω) :
    nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) (Set.Ioc s T ×ˢ A) ω =
      ENNReal.ofReal (A.indicator (fun ω => nodeVarMinusProc M T ω - nodeVarMinusProc M s ω) ω) := by
  classical
  unfold nodeEval
  by_cases hω : ω ∈ A
  · have hslice : {t : ℝ≥0 | (t, ω) ∈ Set.Ioc s T ×ˢ A} = Set.Ioc s T := by
      ext t
      simp [hω]
    rw [hslice]
    simp only [nodeVarMinusProc]
    rw [node_pathMeasure_Ioc (nodeVarMinus_mono (hfin ω)) (nodeVarMinus_rrc (hfin ω) (hrc ω)),
      Set.indicator_of_mem hω]
  · have hslice : {t : ℝ≥0 | (t, ω) ∈ Set.Ioc s T ×ˢ A} = ∅ := by
      ext t
      simp [hω]
    rw [hslice, measure_empty, Set.indicator_of_notMem hω, ENNReal.ofReal_zero]

end RectEq
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section RectEq2

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}

private lemma node_rect_Ioc_integral_eq (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hvar : ∫⁻ ω, eVariationOn (fun t ↦ M t ω) Set.univ ∂P < ∞)
    {s T : ℝ≥0} (hsT : s ≤ T) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω)
        (Set.Ioc s T ×ˢ A) ω ∂P =
      ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω)
        (Set.Ioc s T ×ˢ A) ω ∂P := by
  classical
  let fp : Ω → ℝ := fun ω => nodeVarPlusProc M T ω - nodeVarPlusProc M s ω
  let fm : Ω → ℝ := fun ω => nodeVarMinusProc M T ω - nodeVarMinusProc M s ω
  have hAm : MeasurableSet[m] A := 𝓕.le s A hA
  have hfp_nn : ∀ ω, 0 ≤ fp ω := fun ω => sub_nonneg.mpr (nodeVarPlus_mono (hfin ω) hsT)
  have hfm_nn : ∀ ω, 0 ≤ fm ω := fun ω => sub_nonneg.mpr (nodeVarMinus_mono (hfin ω) hsT)
  have hWp_intT := nodeVarPlusProc_integrable hM hrc hfin hvar T
  have hWp_intS := nodeVarPlusProc_integrable hM hrc hfin hvar s
  have hWm_intT := nodeVarMinusProc_integrable hM hrc hfin hvar T
  have hWm_intS := nodeVarMinusProc_integrable hM hrc hfin hvar s
  have hfp_int : Integrable (A.indicator fp) P := by
    have hV := (nodeTotalVar_integrable hM hrc hfin hvar).indicator hAm
    have hpmeas : AEStronglyMeasurable (A.indicator fp) P :=
      ((nodeVarPlusProc_measurable hM hrc hfin T).sub
        (nodeVarPlusProc_measurable hM hrc hfin s)).indicator hAm |>.aestronglyMeasurable
    refine hV.mono' hpmeas ?_
    filter_upwards with ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (hfp_nn ω)]
      calc
        fp ω ≤ nodeVarPlusProc M T ω :=
          sub_le_self _ (show 0 ≤ nodeVarPlusProc M s ω from nodeVarPlus_nonneg (hfin ω) s)
        _ ≤ nodeTotalVar M ω := nodeVarPlusProc_le_total hfin T ω
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, norm_zero]
  have hfm_int : Integrable (A.indicator fm) P := by
    have hV := (nodeTotalVar_integrable hM hrc hfin hvar).indicator hAm
    have hmmeas : AEStronglyMeasurable (A.indicator fm) P :=
      ((nodeVarMinusProc_measurable hM hrc hfin T).sub
        (nodeVarMinusProc_measurable hM hrc hfin s)).indicator hAm |>.aestronglyMeasurable
    refine hV.mono' hmmeas ?_
    filter_upwards with ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Real.norm_eq_abs, abs_of_nonneg (hfm_nn ω)]
      calc
        fm ω ≤ nodeVarMinusProc M T ω :=
          sub_le_self _ (show 0 ≤ nodeVarMinusProc M s ω from nodeVarMinus_nonneg (hfin ω) s)
        _ ≤ nodeTotalVar M ω := nodeVarMinusProc_le_total hfin T ω
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, norm_zero]
  have hdiff : ∀ ω, fp ω - fm ω = M T ω - M s ω := by
    intro ω
    have h1 : nodeVarPlus (fun t => M t ω) T - nodeVarMinus (fun t => M t ω) T =
        M T ω - M 0 ω := nodeVar_sub_eq T
    have h2 : nodeVarPlus (fun t => M t ω) s - nodeVarMinus (fun t => M t ω) s =
        M s ω - M 0 ω := nodeVar_sub_eq s
    dsimp [fp, fm, nodeVarPlusProc, nodeVarMinusProc]
    linarith
  have hMdiff_int : Integrable (A.indicator (fun ω => M T ω - M s ω)) P :=
    ((hM.integrable T).sub (hM.integrable s)).indicator hAm
  have hind_split : A.indicator fp = A.indicator fm + A.indicator (fun ω => M T ω - M s ω) := by
    funext ω
    by_cases hω : ω ∈ A
    · simp only [Pi.add_apply, Set.indicator_of_mem hω]
      linarith [hdiff ω]
    · simp [hω]
  have hMart : ∫ ω, (A.indicator (fun ω => M T ω - M s ω)) ω ∂P = 0 := by
    rw [integral_indicator hAm]
    rw [integral_sub (hM.integrable T).integrableOn (hM.integrable s).integrableOn]
    have hEq := hM.setIntegral_eq hsT hA
    rw [← hEq, sub_self]
  have hreal_eq : ∫ ω, (A.indicator fp) ω ∂P = ∫ ω, (A.indicator fm) ω ∂P := by
    rw [hind_split]
    simp only [Pi.add_apply]
    rw [integral_add hfm_int hMdiff_int, hMart, add_zero]
  have hlin_p : (∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω)
        (Set.Ioc s T ×ˢ A) ω ∂P) =
      ENNReal.ofReal (∫ ω, (A.indicator fp) ω ∂P) := by
    have heval : (fun ω => nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω)
        (Set.Ioc s T ×ˢ A) ω) = fun ω => ENNReal.ofReal ((A.indicator fp) ω) := by
      funext ω
      exact node_eval_Ioc_eq_ofReal hfin hrc hsT A ω
    rw [heval, ← ofReal_integral_eq_lintegral_ofReal hfp_int (Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]; exact hfp_nn ω
      · rw [Set.indicator_of_notMem hω]; exact le_rfl)]
  have hlin_m : (∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω)
        (Set.Ioc s T ×ˢ A) ω ∂P) =
      ENNReal.ofReal (∫ ω, (A.indicator fm) ω ∂P) := by
    have heval : (fun ω => nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω)
        (Set.Ioc s T ×ˢ A) ω) = fun ω => ENNReal.ofReal ((A.indicator fm) ω) := by
      funext ω
      exact node_eval_Ioc_eq_ofReal_minus hfin hrc hsT A ω
    rw [heval, ← ofReal_integral_eq_lintegral_ofReal hfm_int (Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]; exact hfm_nn ω
      · rw [Set.indicator_of_notMem hω]; exact le_rfl)]
  rw [hlin_p, hlin_m, hreal_eq]

end RectEq2
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section RectEq3

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}

private lemma node_eval_Ioi_eq_iSup_Ioc_plus
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω) (s : ℝ≥0) (A : Set Ω) (ω : Ω) :
    nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) (Set.Ioi s ×ˢ A) ω =
      ⨆ n : ℕ, nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω)
        (Set.Ioc s (s + ((n : ℝ≥0) + 1)) ×ˢ A) ω := by
  classical
  unfold nodeEval
  by_cases hω : ω ∈ A
  · have hslice1 : {t : ℝ≥0 | (t, ω) ∈ Set.Ioi s ×ˢ A} = Set.Ioi s := by
      ext t; simp [hω]
    have hslice2 : ∀ n : ℕ, {t : ℝ≥0 | (t, ω) ∈ Set.Ioc s (s + ((n : ℝ≥0) + 1)) ×ˢ A} =
        Set.Ioc s (s + ((n : ℝ≥0) + 1)) := by
      intro n; ext t; simp [hω]
    rw [hslice1]
    simp_rw [hslice2, nodeVarPlusProc]
    change pathMeasure (fun t => nodeVarPlus (fun r => M r ω) t) (Set.Ioi s) =
      ⨆ n : ℕ, pathMeasure (fun t => nodeVarPlus (fun r => M r ω) t)
        (Set.Ioc s (s + ((n : ℝ≥0) + 1)))
    simp_rw [node_pathMeasure_Ioc (nodeVarPlus_mono (hfin ω)) (nodeVarPlus_rrc (hfin ω) (hrc ω))]
    exact node_pathMeasure_Ioi_eq_iSup (nodeVarPlus_mono (hfin ω)) (nodeVarPlus_rrc (hfin ω) (hrc ω)) s
  · have hslice1 : {t : ℝ≥0 | (t, ω) ∈ Set.Ioi s ×ˢ A} = ∅ := by
      ext t; simp [hω]
    have hslice2 : ∀ n : ℕ, {t : ℝ≥0 | (t, ω) ∈ Set.Ioc s (s + ((n : ℝ≥0) + 1)) ×ˢ A} = ∅ := by
      intro n; ext t; simp [hω]
    rw [hslice1]
    simp_rw [hslice2]
    simp

private lemma node_eval_Ioi_eq_iSup_Ioc_minus
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω) (s : ℝ≥0) (A : Set Ω) (ω : Ω) :
    nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) (Set.Ioi s ×ˢ A) ω =
      ⨆ n : ℕ, nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω)
        (Set.Ioc s (s + ((n : ℝ≥0) + 1)) ×ˢ A) ω := by
  classical
  unfold nodeEval
  by_cases hω : ω ∈ A
  · have hslice1 : {t : ℝ≥0 | (t, ω) ∈ Set.Ioi s ×ˢ A} = Set.Ioi s := by
      ext t; simp [hω]
    have hslice2 : ∀ n : ℕ, {t : ℝ≥0 | (t, ω) ∈ Set.Ioc s (s + ((n : ℝ≥0) + 1)) ×ˢ A} =
        Set.Ioc s (s + ((n : ℝ≥0) + 1)) := by
      intro n; ext t; simp [hω]
    rw [hslice1]
    simp_rw [hslice2, nodeVarMinusProc]
    change pathMeasure (fun t => nodeVarMinus (fun r => M r ω) t) (Set.Ioi s) =
      ⨆ n : ℕ, pathMeasure (fun t => nodeVarMinus (fun r => M r ω) t)
        (Set.Ioc s (s + ((n : ℝ≥0) + 1)))
    simp_rw [node_pathMeasure_Ioc (nodeVarMinus_mono (hfin ω)) (nodeVarMinus_rrc (hfin ω) (hrc ω))]
    exact node_pathMeasure_Ioi_eq_iSup (nodeVarMinus_mono (hfin ω)) (nodeVarMinus_rrc (hfin ω) (hrc ω)) s
  · have hslice1 : {t : ℝ≥0 | (t, ω) ∈ Set.Ioi s ×ˢ A} = ∅ := by
      ext t; simp [hω]
    have hslice2 : ∀ n : ℕ, {t : ℝ≥0 | (t, ω) ∈ Set.Ioc s (s + ((n : ℝ≥0) + 1)) ×ˢ A} = ∅ := by
      intro n; ext t; simp [hω]
    rw [hslice1]
    simp_rw [hslice2]
    simp

private lemma node_pathMeasure_finite_of_var (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (side : Bool) (ω : Ω) :
    (if side then pathMeasure (fun t => nodeVarPlusProc M t ω)
      else pathMeasure (fun t => nodeVarMinusProc M t ω)) Set.univ ≠ ∞ := by
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : pathMeasure (fun t => nodeVarMinusProc M t ω) Set.univ ≤
        eVariationOn (fun t => M t ω) Set.univ := by
      apply pathMeasure_le_of_bound (x := fun t => nodeVarMinusProc M t ω)
        (nodeVarMinus_mono (hfin ω)) (nodeVarMinus_rrc (hfin ω) (hrc ω))
        (nodeVarMinus_zero (x := fun t => M t ω))
      intro t
      calc
        ENNReal.ofReal (nodeVarMinusProc M t ω) ≤ ENNReal.ofReal (nodeTotalVar M ω) :=
          ENNReal.ofReal_le_ofReal (nodeVarMinusProc_le_total hfin t ω)
        _ = eVariationOn (fun t => M t ω) Set.univ := nodeTotalVar_ennreal_eq hfin ω
    exact ne_top_of_le_ne_top (hfin ω) hle
  · simp only [↓reduceIte]
    have hle : pathMeasure (fun t => nodeVarPlusProc M t ω) Set.univ ≤
        eVariationOn (fun t => M t ω) Set.univ := by
      apply pathMeasure_le_of_bound (x := fun t => nodeVarPlusProc M t ω)
        (nodeVarPlus_mono (hfin ω)) (nodeVarPlus_rrc (hfin ω) (hrc ω))
        (nodeVarPlus_zero (x := fun t => M t ω))
      intro t
      calc
        ENNReal.ofReal (nodeVarPlusProc M t ω) ≤ ENNReal.ofReal (nodeTotalVar M ω) :=
          ENNReal.ofReal_le_ofReal (nodeVarPlusProc_le_total hfin t ω)
        _ = eVariationOn (fun t => M t ω) Set.univ := nodeTotalVar_ennreal_eq hfin ω
    exact ne_top_of_le_ne_top (hfin ω) hle

private lemma node_rect_Ioi_integral_eq (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hvar : ∫⁻ ω, eVariationOn (fun t ↦ M t ω) Set.univ ∂P < ∞)
    (s : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω)
        (Set.Ioi s ×ˢ A) ω ∂P =
      ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω)
        (Set.Ioi s ×ˢ A) ω ∂P := by
  have hμp : Measurable (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) :=
    (((isTimeRandomMeasure_pathMeasure_and_massProcess (𝓕 := 𝓕)).1 (nodeVarPlusProc M)
      (nodeVarPlusProc_isIncreasingProcess hM hrc hfin)).1).measurable
  have hμm : Measurable (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) :=
    (((isTimeRandomMeasure_pathMeasure_and_massProcess (𝓕 := 𝓕)).1 (nodeVarMinusProc M)
      (nodeVarMinusProc_isIncreasingProcess hM hrc hfin)).1).measurable
  have hfinp : ∀ ω, (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) ω Set.univ ≠ ∞ :=
    fun ω => by
      simpa using node_pathMeasure_finite_of_var hfin hrc true ω
  have hfinm : ∀ ω, (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) ω Set.univ ≠ ∞ :=
    fun ω => by
      simpa using node_pathMeasure_finite_of_var hfin hrc false ω
  -- measurability of the terms
  have hmeasp : ∀ n : ℕ, Measurable fun ω =>
      nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω)
        (Set.Ioc s (s + ((n : ℝ≥0) + 1)) ×ˢ A) ω := fun n =>
    nodeEval_measurable hμp hfinp _ (measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) s
      (s + ((n : ℝ≥0) + 1)) hA)
  have hmeasm : ∀ n : ℕ, Measurable fun ω =>
      nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω)
        (Set.Ioc s (s + ((n : ℝ≥0) + 1)) ×ˢ A) ω := fun n =>
    nodeEval_measurable hμm hfinm _ (measurableSet_predictable_Ioc_prod (𝓕 := 𝓕) s
      (s + ((n : ℝ≥0) + 1)) hA)
  have hmonop : Monotone fun n : ℕ => fun ω =>
      nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω)
        (Set.Ioc s (s + ((n : ℝ≥0) + 1)) ×ˢ A) ω := by
    intro m n hmn ω
    classical
    unfold nodeEval
    apply measure_mono
    intro t ht
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioc] at ht ⊢
    have hmn' : (m : ℝ≥0) ≤ (n : ℝ≥0) := Nat.cast_le.mpr hmn
    exact ⟨⟨ht.1.1, ht.1.2.trans (add_le_add_right (add_le_add_left hmn' 1) s)⟩, ht.2⟩
  have hmonom : Monotone fun n : ℕ => fun ω =>
      nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω)
        (Set.Ioc s (s + ((n : ℝ≥0) + 1)) ×ˢ A) ω := by
    intro m n hmn ω
    classical
    unfold nodeEval
    apply measure_mono
    intro t ht
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioc] at ht ⊢
    have hmn' : (m : ℝ≥0) ≤ (n : ℝ≥0) := Nat.cast_le.mpr hmn
    exact ⟨⟨ht.1.1, ht.1.2.trans (add_le_add_right (add_le_add_left hmn' 1) s)⟩, ht.2⟩
  have hpointp : (fun ω => nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω)
      (Set.Ioi s ×ˢ A) ω) =
      fun ω => ⨆ n : ℕ, nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω)
        (Set.Ioc s (s + ((n : ℝ≥0) + 1)) ×ˢ A) ω := by
    funext ω; exact node_eval_Ioi_eq_iSup_Ioc_plus hfin hrc s A ω
  have hpointm : (fun ω => nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω)
      (Set.Ioi s ×ˢ A) ω) =
      fun ω => ⨆ n : ℕ, nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω)
        (Set.Ioc s (s + ((n : ℝ≥0) + 1)) ×ˢ A) ω := by
    funext ω; exact node_eval_Ioi_eq_iSup_Ioc_minus hfin hrc s A ω
  rw [hpointp, hpointm, lintegral_iSup hmeasp hmonop, lintegral_iSup hmeasm hmonom]
  apply iSup_congr
  intro n
  exact node_rect_Ioc_integral_eq hM hrc hfin hvar (le_add_right le_rfl) hA

private lemma node_eval_univ_eq_Ioi0_plus
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω) (A : Set Ω) (ω : Ω) :
    nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) (Set.univ ×ˢ A) ω =
      nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) (Set.Ioi 0 ×ˢ A) ω := by
  classical
  unfold nodeEval
  by_cases hω : ω ∈ A
  · have h1 : {t : ℝ≥0 | (t, ω) ∈ Set.univ ×ˢ A} = Set.univ := by ext t; simp [hω]
    have h2 : {t : ℝ≥0 | (t, ω) ∈ Set.Ioi 0 ×ˢ A} = Set.Ioi 0 := by ext t; simp [hω]
    rw [h1, h2]
    exact node_pathMeasure_univ_eq_Ioi0 (nodeVarPlus_mono (hfin ω))
      (nodeVarPlus_rrc (hfin ω) (hrc ω))
  · have h1 : {t : ℝ≥0 | (t, ω) ∈ Set.univ ×ˢ A} = ∅ := by ext t; simp [hω]
    have h2 : {t : ℝ≥0 | (t, ω) ∈ Set.Ioi 0 ×ˢ A} = ∅ := by ext t; simp [hω]
    rw [h1, h2]

private lemma node_eval_univ_eq_Ioi0_minus
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω) (A : Set Ω) (ω : Ω) :
    nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) (Set.univ ×ˢ A) ω =
      nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) (Set.Ioi 0 ×ˢ A) ω := by
  classical
  unfold nodeEval
  by_cases hω : ω ∈ A
  · have h1 : {t : ℝ≥0 | (t, ω) ∈ Set.univ ×ˢ A} = Set.univ := by ext t; simp [hω]
    have h2 : {t : ℝ≥0 | (t, ω) ∈ Set.Ioi 0 ×ˢ A} = Set.Ioi 0 := by ext t; simp [hω]
    rw [h1, h2]
    exact node_pathMeasure_univ_eq_Ioi0 (nodeVarMinus_mono (hfin ω))
      (nodeVarMinus_rrc (hfin ω) (hrc ω))
  · have h1 : {t : ℝ≥0 | (t, ω) ∈ Set.univ ×ˢ A} = ∅ := by ext t; simp [hω]
    have h2 : {t : ℝ≥0 | (t, ω) ∈ Set.Ioi 0 ×ˢ A} = ∅ := by ext t; simp [hω]
    rw [h1, h2]

private lemma node_rect_univ_integral_eq (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hvar : ∫⁻ ω, eVariationOn (fun t ↦ M t ω) Set.univ ∂P < ∞)
    {A : Set Ω} (hA : MeasurableSet[𝓕 0] A) :
    ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω)
        (Set.univ ×ˢ A) ω ∂P =
      ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω)
        (Set.univ ×ˢ A) ω ∂P := by
  have hpointp : (fun ω => nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω)
      (Set.univ ×ˢ A) ω) =
      fun ω => nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω)
        (Set.Ioi 0 ×ˢ A) ω := by funext ω; exact node_eval_univ_eq_Ioi0_plus hfin hrc A ω
  have hpointm : (fun ω => nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω)
      (Set.univ ×ˢ A) ω) =
      fun ω => nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω)
        (Set.Ioi 0 ×ˢ A) ω := by funext ω; exact node_eval_univ_eq_Ioi0_minus hfin hrc A ω
  rw [hpointp, hpointm]
  exact node_rect_Ioi_integral_eq hM hrc hfin hvar 0 hA

end RectEq3
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section Induct

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}

private lemma node_pathMeasure_univ_le_total_plus
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω) (ω : Ω) :
    pathMeasure (fun t => nodeVarPlusProc M t ω) Set.univ ≤
      eVariationOn (fun t => M t ω) Set.univ := by
  apply pathMeasure_le_of_bound (x := fun t => nodeVarPlusProc M t ω)
    (nodeVarPlus_mono (hfin ω)) (nodeVarPlus_rrc (hfin ω) (hrc ω))
    (nodeVarPlus_zero (x := fun t => M t ω))
  intro t
  calc
    ENNReal.ofReal (nodeVarPlusProc M t ω) ≤ ENNReal.ofReal (nodeTotalVar M ω) :=
      ENNReal.ofReal_le_ofReal (nodeVarPlusProc_le_total hfin t ω)
    _ = eVariationOn (fun t => M t ω) Set.univ := nodeTotalVar_ennreal_eq hfin ω

private lemma node_pathMeasure_univ_le_total_minus
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω) (ω : Ω) :
    pathMeasure (fun t => nodeVarMinusProc M t ω) Set.univ ≤
      eVariationOn (fun t => M t ω) Set.univ := by
  apply pathMeasure_le_of_bound (x := fun t => nodeVarMinusProc M t ω)
    (nodeVarMinus_mono (hfin ω)) (nodeVarMinus_rrc (hfin ω) (hrc ω))
    (nodeVarMinus_zero (x := fun t => M t ω))
  intro t
  calc
    ENNReal.ofReal (nodeVarMinusProc M t ω) ≤ ENNReal.ofReal (nodeTotalVar M ω) :=
      ENNReal.ofReal_le_ofReal (nodeVarMinusProc_le_total hfin t ω)
    _ = eVariationOn (fun t => M t ω) Set.univ := nodeTotalVar_ennreal_eq hfin ω

private lemma node_eval_integral_eq (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hvar : ∫⁻ ω, eVariationOn (fun t ↦ M t ω) Set.univ ∂P < ∞) :
    ∀ B : Set (ℝ≥0 × Ω), MeasurableSet[𝓕.predictable] B →
      ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) B ω ∂P =
        ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) B ω ∂P := by
  classical
  have hμp : Measurable (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) :=
    (((isTimeRandomMeasure_pathMeasure_and_massProcess (𝓕 := 𝓕)).1 (nodeVarPlusProc M)
      (nodeVarPlusProc_isIncreasingProcess hM hrc hfin)).1).measurable
  have hμm : Measurable (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) :=
    (((isTimeRandomMeasure_pathMeasure_and_massProcess (𝓕 := 𝓕)).1 (nodeVarMinusProc M)
      (nodeVarMinusProc_isIncreasingProcess hM hrc hfin)).1).measurable
  have hfinp : ∀ ω, (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) ω Set.univ ≠ ∞ :=
    fun ω => ne_top_of_le_ne_top (hfin ω) (node_pathMeasure_univ_le_total_plus hfin hrc ω)
  have hfinm : ∀ ω, (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) ω Set.univ ≠ ∞ :=
    fun ω => ne_top_of_le_ne_top (hfin ω) (node_pathMeasure_univ_le_total_minus hfin hrc ω)
  have hUnivP : (∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) Set.univ ω ∂P) < ∞ := by
    calc
      ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) Set.univ ω ∂P
          ≤ ∫⁻ ω, eVariationOn (fun t => M t ω) Set.univ ∂P := by
            apply lintegral_mono
            intro ω
            simpa [nodeEval] using node_pathMeasure_univ_le_total_plus hfin hrc ω
      _ < ∞ := hvar
  have hUnivM : (∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) Set.univ ω ∂P) < ∞ := by
    calc
      ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) Set.univ ω ∂P
          ≤ ∫⁻ ω, eVariationOn (fun t => M t ω) Set.univ ∂P := by
            apply lintegral_mono
            intro ω
            simpa [nodeEval] using node_pathMeasure_univ_le_total_minus hfin hrc ω
      _ < ∞ := hvar
  have hUniv : (∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) Set.univ ω ∂P) =
      ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) Set.univ ω ∂P := by
    have h := node_rect_univ_integral_eq hM hrc hfin hvar (A := Set.univ) MeasurableSet.univ
    -- h is for univ × univ
    simpa [Set.univ_prod_univ] using h
  refine MeasurableSpace.induction_on_inter
    (C := fun B _ => ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) B ω ∂P =
      ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) B ω ∂P)
    (predictable_eq_generateFrom_prod 𝓕) (nodePredPi_isPiSystem 𝓕) ?_ ?_ ?_ ?_
  · simp [nodeEval]
  · rintro t (⟨A, hA, rfl⟩ | ⟨s, A, hA, rfl⟩)
    · exact node_rect_univ_integral_eq hM hrc hfin hvar hA
    · exact node_rect_Ioi_integral_eq hM hrc hfin hvar s hA
  · intro B hB ih
    have hmeasBp : Measurable fun ω =>
        nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) B ω :=
      nodeEval_measurable hμp hfinp B hB
    have hmeasBm : Measurable fun ω =>
        nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) B ω :=
      nodeEval_measurable hμm hfinm B hB
    have hEqp : (fun ω => nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) Bᶜ ω) =
        fun ω => (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) ω Set.univ -
          nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) B ω := by
      funext ω
      unfold nodeEval
      have hslice : {x : ℝ≥0 | (x, ω) ∈ Bᶜ} = ({x : ℝ≥0 | (x, ω) ∈ B})ᶜ := by
        ext x; simp
      rw [hslice]
      have hsmeas : MeasurableSet {x : ℝ≥0 | (x, ω) ∈ B} :=
        (nodePred_le_prod (𝓕 := 𝓕) B hB).preimage (measurable_prodMk_right (y := ω))
      exact measure_compl hsmeas (ne_top_of_le_ne_top (hfinp ω) (measure_mono (Set.subset_univ _)))
    have hfinBp : (∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) B ω ∂P) ≠ ∞ :=
      ne_top_of_le_ne_top hUnivP.ne (lintegral_mono fun ω => measure_mono (Set.subset_univ _))
    have hfinBm : (∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) B ω ∂P) ≠ ∞ :=
      ne_top_of_le_ne_top hUnivM.ne (lintegral_mono fun ω => measure_mono (Set.subset_univ _))
    have hEqm : (fun ω => nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) Bᶜ ω) =
        fun ω => (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) ω Set.univ -
          nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) B ω := by
      funext ω
      unfold nodeEval
      have hslice : {x : ℝ≥0 | (x, ω) ∈ Bᶜ} = ({x : ℝ≥0 | (x, ω) ∈ B})ᶜ := by
        ext x; simp
      rw [hslice]
      have hsmeas : MeasurableSet {x : ℝ≥0 | (x, ω) ∈ B} :=
        (nodePred_le_prod (𝓕 := 𝓕) B hB).preimage (measurable_prodMk_right (y := ω))
      exact measure_compl hsmeas (ne_top_of_le_ne_top (hfinm ω) (measure_mono (Set.subset_univ _)))
    calc
      ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) Bᶜ ω ∂P
          = ∫⁻ ω, ((fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) ω Set.univ -
              nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) B ω) ∂P := by
            rw [hEqp]
      _ = (∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) Set.univ ω ∂P) -
            ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) B ω ∂P := by
            apply lintegral_sub hmeasBp hfinBp
            filter_upwards with ω
            exact measure_mono (Set.subset_univ _)
      _ = (∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) Set.univ ω ∂P) -
            ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) B ω ∂P := by
            rw [hUniv, ih]
      _ = ∫⁻ ω, ((fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) ω Set.univ -
              nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) B ω) ∂P := by
            rw [lintegral_sub hmeasBm hfinBm (by
              filter_upwards with ω
              exact measure_mono (Set.subset_univ _))]
            congr 1
      _ = ∫⁻ ω, nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) Bᶜ ω ∂P := by
            rw [hEqm]
  · intro f hdisj hf ih
    have hmeasp : ∀ i : ℕ, Measurable fun ω =>
        nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) (f i) ω :=
      fun i => nodeEval_measurable hμp hfinp (f i) (hf i)
    have hmeasm : ∀ i : ℕ, Measurable fun ω =>
        nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) (f i) ω :=
      fun i => nodeEval_measurable hμm hfinm (f i) (hf i)
    have hpointp : (fun ω => nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) (⋃ i, f i) ω) =
        fun ω => ∑' i, nodeEval (fun ω => pathMeasure fun t => nodeVarPlusProc M t ω) (f i) ω := by
      funext ω
      unfold nodeEval
      have hslice : {x : ℝ≥0 | (x, ω) ∈ ⋃ i, f i} = ⋃ i, {x : ℝ≥0 | (x, ω) ∈ f i} := by
        ext x; simp
      rw [hslice]
      apply measure_iUnion
      · intro i j hij
        exact Set.disjoint_left.mpr fun x hxi hxj => Set.disjoint_left.mp (hdisj hij) hxi hxj
      · intro i
        exact (nodePred_le_prod (𝓕 := 𝓕) (f i) (hf i)).preimage (measurable_prodMk_right (y := ω))
    have hpointm : (fun ω => nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) (⋃ i, f i) ω) =
        fun ω => ∑' i, nodeEval (fun ω => pathMeasure fun t => nodeVarMinusProc M t ω) (f i) ω := by
      funext ω
      unfold nodeEval
      have hslice : {x : ℝ≥0 | (x, ω) ∈ ⋃ i, f i} = ⋃ i, {x : ℝ≥0 | (x, ω) ∈ f i} := by
        ext x; simp
      rw [hslice]
      apply measure_iUnion
      · intro i j hij
        exact Set.disjoint_left.mpr fun x hxi hxj => Set.disjoint_left.mp (hdisj hij) hxi hxj
      · intro i
        exact (nodePred_le_prod (𝓕 := 𝓕) (f i) (hf i)).preimage (measurable_prodMk_right (y := ω))
    rw [hpointp, hpointm, lintegral_tsum (fun i => (hmeasp i).aemeasurable),
      lintegral_tsum (fun i => (hmeasm i).aemeasurable)]
    exact tsum_congr ih

end Induct
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section LeftLimVar

variable {x : ℝ≥0 → ℝ}

private lemma eVariationOn_Icc_eq_Iic (x : ℝ≥0 → ℝ) (t : ℝ≥0) :
    eVariationOn x (Set.Icc 0 t) = eVariationOn x (Set.Iic t) := by
  congr 1
  ext y
  simp

private lemma nodeVar_leftLim_eq_iio (hfin : BoundedVariationOn x Set.univ)
    (_hrc : IsRightContinuous x) (t : ℝ≥0) :
    Function.leftLim (nodeVar x) t = (eVariationOn x (Set.Iio t)).toReal := by
  by_cases ht : t = 0
  · subst t
    have hbot : IsBot (0 : ℝ≥0) := fun b => zero_le
    rw [leftLim_eq_of_isBot hbot]
    have hempty : (Set.Iio (0 : ℝ≥0)).Subsingleton := by
      intro a ha
      exact absurd ha (not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ a))
    simp [nodeVar_zero, eVariationOn.subsingleton]
  · have hpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
    have hmono := nodeVar_mono (x := x) hfin
    rw [hmono.leftLim_eq_sSup]
    set E := eVariationOn x (Set.Iio t)
    have hE_ne : E ≠ ∞ :=
      ne_top_of_le_ne_top hfin (eVariationOn.mono x (by intro y _; exact Set.mem_univ y))
    have himg_ne : (nodeVar x '' Set.Iio t).Nonempty := (show (Set.Iio t).Nonempty from ⟨0, hpos⟩).image _
    have hbound : ∀ s ∈ Set.Iio t, nodeVar x s ≤ E.toReal := by
      intro s hs
      apply ENNReal.toReal_mono hE_ne
      rw [eVariationOn_Icc_eq_Iic x s]
      exact eVariationOn.mono x (by intro y hy; exact lt_of_le_of_lt hy (Set.mem_Iio.mp hs))
    have hbdd : BddAbove (nodeVar x '' Set.Iio t) :=
      ⟨E.toReal, by rintro _ ⟨s, hs, rfl⟩; exact hbound s hs⟩
    have hsup_le : sSup (nodeVar x '' Set.Iio t) ≤ E.toReal :=
      csSup_le himg_ne (by rintro _ ⟨s, hs, rfl⟩; exact hbound s hs)
    have hnonneg : 0 ≤ sSup (nodeVar x '' Set.Iio t) := by
      have hmem0 : nodeVar x 0 ∈ nodeVar x '' Set.Iio t := ⟨0, hpos, rfl⟩
      have hle : nodeVar x 0 ≤ sSup (nodeVar x '' Set.Iio t) := le_csSup hbdd hmem0
      simpa [nodeVar_zero] using hle
    apply le_antisymm hsup_le
    have hE_le : E ≤ ENNReal.ofReal (sSup (nodeVar x '' Set.Iio t)) := by
      change eVariationOn x (Set.Iio t) ≤ _
      apply iSup_le
      rintro ⟨n, ⟨u, hu, hu_mem⟩⟩
      have hsum_le : (∑ i ∈ Finset.range n,
          edist (x (u (i + 1))) (x (u i))) ≤
          ENNReal.ofReal (sSup (nodeVar x '' Set.Iio t)) := by
        have hsum := eVariationOn.sum_le_of_monotoneOn_Iic (f := x)
          (s := Set.Iic (u n)) (n := n) (u := u)
          (fun i _ j _ hij => hu hij) (fun i hi => hu (show i ≤ n from hi))
        refine le_trans hsum ?_
        have hval : eVariationOn x (Set.Iic (u n)) = ENNReal.ofReal (nodeVar x (u n)) := by
          rw [← eVariationOn_Icc_eq_Iic x (u n)]
          exact (ENNReal.ofReal_toReal (nodeVar_Icc_ne_top hfin (u n))).symm
        rw [hval]
        apply ENNReal.ofReal_le_ofReal
        exact le_csSup hbdd ⟨u n, hu_mem n, rfl⟩
      exact hsum_le
    have hto := ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r := sSup (nodeVar x '' Set.Iio t))) hE_le
    rwa [ENNReal.toReal_ofReal hnonneg] at hto

private lemma pathJump_nodeVar_eq_abs (hfin : BoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) (t : ℝ≥0) :
    pathJump (nodeVar x) t = |pathJump x t| := by
  have hIio := BoundedVariationOn.eVariationOn_Iic_eq_Iio_add_edist (f := x) hfin (a := t)
  rw [← eVariationOn_Icc_eq_Iic x t] at hIio
  have hIio_ne : eVariationOn x (Set.Iio t) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (eVariationOn.mono x (by intro y _; exact Set.mem_univ y))
  have hed_ne : edist (x t) (Function.leftLim x t) ≠ ∞ := by
    rw [edist_dist]
    exact ENNReal.ofReal_ne_top
  have hto := congrArg ENNReal.toReal hIio
  rw [ENNReal.toReal_add hIio_ne hed_ne] at hto
  have hL : (eVariationOn x (Set.Icc 0 t)).toReal = nodeVar x t := rfl
  have hR1 : (eVariationOn x (Set.Iio t)).toReal = Function.leftLim (nodeVar x) t :=
    (nodeVar_leftLim_eq_iio hfin hrc t).symm
  have hR2 : (edist (x t) (Function.leftLim x t)).toReal = |pathJump x t| := by
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq]
    rfl
  rw [hL, hR1, hR2] at hto
  have hpath : pathJump x t = x t - Function.leftLim x t := rfl
  rw [hpath] at hto
  change nodeVar x t - Function.leftLim (nodeVar x) t = |x t - Function.leftLim x t|
  linarith

end LeftLimVar
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section JumpsVarProc

variable {x : ℝ≥0 → ℝ}

private lemma leftLim_nodeVarPlus (hfin : BoundedVariationOn x Set.univ)
    (_hrc : IsRightContinuous x) {t : ℝ≥0} (ht : 0 < t) :
    Function.leftLim (nodeVarPlus x) t =
      (Function.leftLim (nodeVar x) t + (Function.leftLim x t - x 0)) / 2 := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  have hWlim : Tendsto (nodeVar x) (𝓝[<] t) (𝓝 (Function.leftLim (nodeVar x) t)) :=
    tendsto_leftLim_of_tendsto ⟨_, (nodeVar_mono hfin).tendsto_nhdsLT t⟩
  have hMlim : Tendsto x (𝓝[<] t) (𝓝 (Function.leftLim x t)) := hfin.tendsto_leftLim t
  have h : Tendsto (fun s : ℝ≥0 => (nodeVar x s + (x s - x 0)) / 2)
      (𝓝[<] t) (𝓝 ((Function.leftLim (nodeVar x) t + (Function.leftLim x t - x 0)) / 2)) := by
    have h1 := (hWlim.add (hMlim.sub (tendsto_const_nhds (x := x 0)))).div_const 2
    simpa [sub_eq_add_neg, add_assoc] using h1
  have h' : Tendsto (nodeVarPlus x) (𝓝[<] t)
      (𝓝 ((Function.leftLim (nodeVar x) t + (Function.leftLim x t - x 0)) / 2)) := by
    convert h using 1
    funext s
    simp [nodeVarPlus]
  exact leftLim_eq_of_tendsto h'

private lemma pathJump_nodeVarPlus_eq_max (hfin : BoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) (t : ℝ≥0) :
    pathJump (nodeVarPlus x) t = max (pathJump x t) 0 := by
  by_cases ht : t = 0
  · subst t
    unfold pathJump
    rw [leftLim_eq_of_isBot (f := nodeVarPlus x) (show IsBot (0 : ℝ≥0) from fun b => zero_le)]
    rw [leftLim_eq_of_isBot (f := x) (show IsBot (0 : ℝ≥0) from fun b => zero_le)]
    simp [nodeVarPlus, nodeVar_zero]
  · have hpos : 0 < t := lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ t) (Ne.symm ht)
    have hleft := leftLim_nodeVarPlus hfin hrc hpos
    have hWjump := pathJump_nodeVar_eq_abs hfin hrc t
    have hpath : pathJump x t = x t - Function.leftLim x t := rfl
    have hWpath : pathJump (nodeVar x) t = nodeVar x t - Function.leftLim (nodeVar x) t := rfl
    have hWabs : nodeVar x t - Function.leftLim (nodeVar x) t =
        |x t - Function.leftLim x t| := by
      rw [← hWpath, hWjump, hpath]
    unfold pathJump
    rw [hleft]
    have hWval : nodeVarPlus x t = (nodeVar x t + (x t - x 0)) / 2 := rfl
    rw [hWval]
    by_cases hsign : 0 ≤ x t - Function.leftLim x t
    · rw [abs_of_nonneg hsign] at hWabs
      rw [max_eq_left hsign]
      linarith
    · have hneg : x t - Function.leftLim x t < 0 := lt_of_not_ge hsign
      rw [abs_of_neg hneg] at hWabs
      rw [max_eq_right (le_of_lt hneg)]
      linarith

private lemma pathJump_nodeVarMinus_eq_max (hfin : BoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) (t : ℝ≥0) :
    pathJump (nodeVarMinus x) t = max (-pathJump x t) 0 := by
  by_cases ht : t = 0
  · subst t
    unfold pathJump
    rw [leftLim_eq_of_isBot (f := nodeVarMinus x) (show IsBot (0 : ℝ≥0) from fun b => zero_le)]
    rw [leftLim_eq_of_isBot (f := x) (show IsBot (0 : ℝ≥0) from fun b => zero_le)]
    simp [nodeVarMinus, nodeVar_zero]
  · have hpos : 0 < t := lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ t) (Ne.symm ht)
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
    have hWlim : Tendsto (nodeVar x) (𝓝[<] t) (𝓝 (Function.leftLim (nodeVar x) t)) :=
      tendsto_leftLim_of_tendsto ⟨_, (nodeVar_mono hfin).tendsto_nhdsLT t⟩
    have hMlim : Tendsto x (𝓝[<] t) (𝓝 (Function.leftLim x t)) := hfin.tendsto_leftLim t
    have hleft : Function.leftLim (nodeVarMinus x) t =
        (Function.leftLim (nodeVar x) t - (Function.leftLim x t - x 0)) / 2 := by
      have h : Tendsto (fun s : ℝ≥0 => (nodeVar x s - (x s - x 0)) / 2)
          (𝓝[<] t) (𝓝 ((Function.leftLim (nodeVar x) t - (Function.leftLim x t - x 0)) / 2)) := by
        have h1 := (hWlim.sub (hMlim.sub (tendsto_const_nhds (x := x 0)))).div_const 2
        simpa [sub_eq_add_neg, add_assoc] using h1
      have h' : Tendsto (nodeVarMinus x) (𝓝[<] t)
          (𝓝 ((Function.leftLim (nodeVar x) t - (Function.leftLim x t - x 0)) / 2)) := by
        convert h using 1
        funext s
        simp [nodeVarMinus]
      exact leftLim_eq_of_tendsto h'
    have hWjump := pathJump_nodeVar_eq_abs hfin hrc t
    have hpath : pathJump x t = x t - Function.leftLim x t := rfl
    have hWpath : pathJump (nodeVar x) t = nodeVar x t - Function.leftLim (nodeVar x) t := rfl
    have hWabs : nodeVar x t - Function.leftLim (nodeVar x) t =
        |x t - Function.leftLim x t| := by
      rw [← hWpath, hWjump, hpath]
    unfold pathJump
    rw [hleft]
    have hWval : nodeVarMinus x t = (nodeVar x t - (x t - x 0)) / 2 := rfl
    rw [hWval]
    by_cases hsign : 0 ≤ -(x t - Function.leftLim x t)
    · have hle : x t - Function.leftLim x t ≤ 0 := by linarith
      rw [abs_of_nonpos hle] at hWabs
      rw [max_eq_left hsign]
      linarith
    · have hpos' : 0 < x t - Function.leftLim x t := by linarith
      rw [abs_of_pos hpos'] at hWabs
      rw [max_eq_right (le_of_lt (by linarith : -(x t - Function.leftLim x t) < 0))]
      linarith

end JumpsVarProc
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section NoJumps

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}

private lemma node_pathMeasure_singleton {x : ℝ≥0 → ℝ} (hmono : Monotone x)
    (hrc : IsRightContinuous x) (t : ℝ≥0) :
    pathMeasure x {t} = ENNReal.ofReal (pathJump x t) := by
  rw [pathMeasure, dite_eq_left hmono, StieltjesFunction.measure_singleton,
    node_stieltjesFunction_eq_of_rrc hmono hrc]
  rfl

omit [IsProbabilityMeasure P] in
private lemma node_leftLim_predictable (hM : Martingale M 𝓕 P)
    (_hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ) :
    IsStronglyPredictable 𝓕 (fun t ω => Function.leftLim (fun s => M s ω) t) := by
  classical
  let L : ℝ≥0 → Ω → ℝ := fun t ω => Function.leftLim (fun s => M s ω) t
  have hstrong : StronglyAdapted 𝓕 L := by
    intro t
    rw [stronglyMeasurable_iff_measurable]
    by_cases ht : t = 0
    · subst t
      have hL0 : (fun ω => L 0 ω) = fun ω => M 0 ω := by
        funext ω
        exact leftLim_eq_of_isBot (f := fun s => M s ω)
          (show IsBot (0 : ℝ≥0) from fun b => zero_le)
      change Measurable[𝓕 0] (fun ω => L 0 ω)
      rw [hL0]
      exact (hM.stronglyAdapted 0).measurable
    · have hpos : 0 < t := lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ t) (Ne.symm ht)
      let u : ℕ → ℝ≥0 := fun n => t * (((n : ℝ≥0)) / ((n : ℝ≥0) + 1))
      have hu_lt : ∀ n, u n < t := by
        intro n
        have hfrac : ((n : ℝ≥0)) / ((n : ℝ≥0) + 1) < 1 := by
          rw [div_lt_one (by positivity : (0 : ℝ≥0) < (n : ℝ≥0) + 1)]
          exact lt_add_one _
        dsimp [u]
        calc
          t * (((n : ℝ≥0)) / ((n : ℝ≥0) + 1)) < t * 1 := mul_lt_mul_of_pos_left hfrac hpos
          _ = t := mul_one t
      have hu_tend : Tendsto u atTop (𝓝 t) := by
        have hfrac : Tendsto (fun n : ℕ => ((n : ℝ≥0)) / ((n : ℝ≥0) + 1)) atTop (𝓝 1) := by
          simpa using tendsto_natCast_div_add_atTop (𝕜 := ℝ≥0) 1
        have hmul : Tendsto (fun n : ℕ => (((n : ℝ≥0)) / ((n : ℝ≥0) + 1)) * t) atTop
            (𝓝 (1 * t)) := hfrac.mul tendsto_const_nhds
        simpa [u, mul_comm] using hmul
      have hmeas_n : ∀ n, Measurable[𝓕 t] (fun ω => M (u n) ω) := by
        intro n
        exact ((hM.stronglyAdapted (u n)).mono (𝓕.mono (le_of_lt (hu_lt n)))).measurable
      have hpt : ∀ ω, Tendsto (fun n => M (u n) ω) atTop (𝓝 (L t ω)) := by
        intro ω
        have hlim := (hfin ω).tendsto_leftLim t
        have hu : Tendsto u atTop (𝓝[Set.Iio t] t) :=
          tendsto_nhdsWithin_iff.2 ⟨hu_tend, Filter.Eventually.of_forall hu_lt⟩
        exact hlim.comp hu
      let nodeMeasurableSpaceT : MeasurableSpace Ω := 𝓕 t
      exact measurable_of_tendsto_metrizable hmeas_n (tendsto_pi_nhds.2 hpt)
  have hleftcont : ∀ ω, IsLeftContinuous fun t => L t ω := by
    intro ω t
    exact ((hfin ω).continuousWithinAt_leftLim (x := t)).mono_left
      (nhdsWithin_mono _ (Set.Iio_subset_Iic_self))
  exact isStronglyPredictable_of_isLeftContinuous hstrong hleftcont

private lemma node_jump_set_countable {ω : Ω}
    (hfin : BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hrc : IsRightContinuous fun t ↦ M t ω) :
    Set.Countable {t : ℝ≥0 | pathJump (fun s ↦ M s ω) t ≠ 0} := by
  have hcount := Monotone.countable_not_continuousAt (nodeVar_mono (x := fun s => M s ω) hfin)
  refine hcount.mono ?_
  intro t ht hcont
  have hleft := (hcont.continuousWithinAt (s := Set.Iic t)).leftLim_eq
  have hWjump := pathJump_nodeVar_eq_abs hfin hrc t
  have hWjump0 : pathJump (nodeVar (fun s => M s ω)) t = 0 := by
    unfold pathJump
    rw [hleft]
    exact sub_self _
  rw [hWjump0] at hWjump
  exact ht (abs_eq_zero.mp hWjump.symm)

end NoJumps
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section NoJumps2

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ}

private lemma node_jump_ae_zero_of_predictable (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hvar : ∫⁻ ω, eVariationOn (fun t ↦ M t ω) Set.univ ∂P < ∞)
    (hpred : IsStronglyPredictable 𝓕 M) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, pathJump (fun s ↦ M s ω) t = 0 := by
  classical
  let L : ℝ≥0 → Ω → ℝ := fun t ω => Function.leftLim (fun s => M s ω) t
  let μp : Ω → Measure ℝ≥0 := fun ω => pathMeasure fun t => nodeVarPlusProc M t ω
  let μm : Ω → Measure ℝ≥0 := fun ω => pathMeasure fun t => nodeVarMinusProc M t ω
  have hμp : Measurable μp :=
    (((isTimeRandomMeasure_pathMeasure_and_massProcess (𝓕 := 𝓕)).1 (nodeVarPlusProc M)
      (nodeVarPlusProc_isIncreasingProcess hM hrc hfin)).1).measurable
  have hμm : Measurable μm :=
    (((isTimeRandomMeasure_pathMeasure_and_massProcess (𝓕 := 𝓕)).1 (nodeVarMinusProc M)
      (nodeVarMinusProc_isIncreasingProcess hM hrc hfin)).1).measurable
  have hfinp : ∀ ω, μp ω Set.univ ≠ ∞ :=
    fun ω => ne_top_of_le_ne_top (hfin ω) (node_pathMeasure_univ_le_total_plus hfin hrc ω)
  have hfinm : ∀ ω, μm ω Set.univ ≠ ∞ :=
    fun ω => ne_top_of_le_ne_top (hfin ω) (node_pathMeasure_univ_le_total_minus hfin hrc ω)
  have hLpred : IsStronglyPredictable 𝓕 L := node_leftLim_predictable hM hrc hfin
  have hDpred : IsStronglyPredictable 𝓕 (fun t ω => M t ω - L t ω) := by
    change StronglyMeasurable[𝓕.predictable] (fun p : ℝ≥0 × Ω => M p.1 p.2 - L p.1 p.2)
    exact hpred.sub hLpred
  have hDmeas : Measurable[𝓕.predictable]
      (Function.uncurry (fun t ω => M t ω - L t ω)) := hDpred.measurable
  let Bplus : Set (ℝ≥0 × Ω) := {p | 0 < M p.1 p.2 - L p.1 p.2}
  let Bminus : Set (ℝ≥0 × Ω) := {p | M p.1 p.2 - L p.1 p.2 < 0}
  have hBplus : MeasurableSet[𝓕.predictable] Bplus := hDmeas measurableSet_Ioi
  have hBminus : MeasurableSet[𝓕.predictable] Bminus := hDmeas measurableSet_Iio
  have hJcount : ∀ ω, ({t : ℝ≥0 | pathJump (fun s ↦ M s ω) t ≠ 0}).Countable :=
    fun ω => node_jump_set_countable (hfin ω) (hrc ω)
  have hzero_m_plus : ∀ ω, nodeEval μm Bplus ω = 0 := by
    intro ω
    change pathMeasure (fun t => nodeVarMinusProc M t ω) {t : ℝ≥0 | (t, ω) ∈ Bplus} = 0
    have hsub : {t : ℝ≥0 | (t, ω) ∈ Bplus} ⊆ {t : ℝ≥0 | pathJump (fun s ↦ M s ω) t ≠ 0} := by
      intro t ht
      have htpos : 0 < M t ω - L t ω := ht
      have hpath : pathJump (fun s ↦ M s ω) t = M t ω - L t ω := rfl
      change pathJump (fun s ↦ M s ω) t ≠ 0
      rw [hpath]
      exact ne_of_gt htpos
    have hcount : ({t : ℝ≥0 | (t, ω) ∈ Bplus}).Countable := (hJcount ω).mono hsub
    rw [← Set.biUnion_of_singleton {t : ℝ≥0 | (t, ω) ∈ Bplus},
      measure_biUnion_null_iff hcount]
    intro t ht
    have htpos : 0 < M t ω - L t ω := ht
    have hWjump : pathJump (nodeVarMinus (fun r => M r ω)) t = 0 := by
      rw [pathJump_nodeVarMinus_eq_max (hfin ω) (hrc ω) t]
      have hpath : pathJump (fun s ↦ M s ω) t = M t ω - L t ω := rfl
      rw [hpath, max_eq_right (le_of_lt (by linarith : -(M t ω - L t ω) < 0))]
    change pathMeasure (fun s => nodeVarMinusProc M s ω) {t} = 0
    change pathMeasure (nodeVarMinus (fun r => M r ω)) {t} = 0
    rw [node_pathMeasure_singleton (nodeVarMinus_mono (hfin ω))
      (nodeVarMinus_rrc (hfin ω) (hrc ω)), hWjump, ENNReal.ofReal_zero]
  have hzero_p_minus : ∀ ω, nodeEval μp Bminus ω = 0 := by
    intro ω
    change pathMeasure (fun t => nodeVarPlusProc M t ω) {t : ℝ≥0 | (t, ω) ∈ Bminus} = 0
    have hsub : {t : ℝ≥0 | (t, ω) ∈ Bminus} ⊆ {t : ℝ≥0 | pathJump (fun s ↦ M s ω) t ≠ 0} := by
      intro t ht
      have htneg : M t ω - L t ω < 0 := ht
      have hpath : pathJump (fun s ↦ M s ω) t = M t ω - L t ω := rfl
      change pathJump (fun s ↦ M s ω) t ≠ 0
      rw [hpath]
      exact ne_of_lt htneg
    have hcount : ({t : ℝ≥0 | (t, ω) ∈ Bminus}).Countable := (hJcount ω).mono hsub
    rw [← Set.biUnion_of_singleton {t : ℝ≥0 | (t, ω) ∈ Bminus},
      measure_biUnion_null_iff hcount]
    intro t ht
    have htneg : M t ω - L t ω < 0 := ht
    have hWjump : pathJump (nodeVarPlus (fun r => M r ω)) t = 0 := by
      rw [pathJump_nodeVarPlus_eq_max (hfin ω) (hrc ω) t]
      have hpath : pathJump (fun s ↦ M s ω) t = M t ω - L t ω := rfl
      rw [hpath, max_eq_right (le_of_lt htneg)]
    change pathMeasure (fun s => nodeVarPlusProc M s ω) {t} = 0
    change pathMeasure (nodeVarPlus (fun r => M r ω)) {t} = 0
    rw [node_pathMeasure_singleton (nodeVarPlus_mono (hfin ω))
      (nodeVarPlus_rrc (hfin ω) (hrc ω)), hWjump, ENNReal.ofReal_zero]
  have hEq := node_eval_integral_eq hM hrc hfin hvar
  have hmeasPplus : Measurable fun ω => nodeEval μp Bplus ω :=
    nodeEval_measurable hμp hfinp Bplus hBplus
  have hmeasMminus : Measurable fun ω => nodeEval μm Bminus ω :=
    nodeEval_measurable hμm hfinm Bminus hBminus
  have hAePlus : ∀ᵐ ω ∂P, nodeEval μp Bplus ω = 0 := by
    have hzero : ∫⁻ ω, nodeEval μp Bplus ω ∂P = 0 := by
      rw [hEq Bplus hBplus]
      rw [lintegral_congr hzero_m_plus]
      simp
    exact (lintegral_eq_zero_iff hmeasPplus).mp hzero
  have hAeMinus : ∀ᵐ ω ∂P, nodeEval μm Bminus ω = 0 := by
    have hzero : ∫⁻ ω, nodeEval μm Bminus ω ∂P = 0 := by
      rw [← hEq Bminus hBminus]
      rw [lintegral_congr hzero_p_minus]
      simp
    exact (lintegral_eq_zero_iff hmeasMminus).mp hzero
  have hNoPlus : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ¬ (0 < M t ω - L t ω) := by
    filter_upwards [hAePlus] with ω hzero t htpos
    have hpos_measure : 0 < pathMeasure (fun s => nodeVarPlusProc M s ω) {t} := by
      change 0 < pathMeasure (nodeVarPlus (fun r => M r ω)) {t}
      rw [node_pathMeasure_singleton (nodeVarPlus_mono (hfin ω))
        (nodeVarPlus_rrc (hfin ω) (hrc ω)), pathJump_nodeVarPlus_eq_max (hfin ω) (hrc ω) t]
      have hpath : pathJump (fun s ↦ M s ω) t = M t ω - L t ω := rfl
      rw [hpath, max_eq_left (le_of_lt htpos)]
      exact ENNReal.ofReal_pos.mpr htpos
    have hsub : ({t} : Set ℝ≥0) ⊆ {s : ℝ≥0 | (s, ω) ∈ Bplus} := by
      intro s hs
      rw [Set.mem_singleton_iff.mp hs]
      exact htpos
    have hne : nodeEval μp Bplus ω ≠ 0 := by
      unfold nodeEval
      exact ne_of_gt (lt_of_lt_of_le hpos_measure (measure_mono hsub))
    exact hne hzero
  have hNoMinus : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ¬ (M t ω - L t ω < 0) := by
    filter_upwards [hAeMinus] with ω hzero t htneg
    have hpos_measure : 0 < pathMeasure (fun s => nodeVarMinusProc M s ω) {t} := by
      change 0 < pathMeasure (nodeVarMinus (fun r => M r ω)) {t}
      rw [node_pathMeasure_singleton (nodeVarMinus_mono (hfin ω))
        (nodeVarMinus_rrc (hfin ω) (hrc ω)), pathJump_nodeVarMinus_eq_max (hfin ω) (hrc ω) t]
      have hpath : pathJump (fun s ↦ M s ω) t = M t ω - L t ω := rfl
      rw [hpath, max_eq_left (le_of_lt (by linarith : -(M t ω - L t ω) > 0))]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hsub : ({t} : Set ℝ≥0) ⊆ {s : ℝ≥0 | (s, ω) ∈ Bminus} := by
      intro s hs
      rw [Set.mem_singleton_iff.mp hs]
      exact htneg
    have hne : nodeEval μm Bminus ω ≠ 0 := by
      unfold nodeEval
      exact ne_of_gt (lt_of_lt_of_le hpos_measure (measure_mono hsub))
    exact hne hzero
  filter_upwards [hNoPlus, hNoMinus] with ω hp hm t
  have hpath : pathJump (fun s ↦ M s ω) t = M t ω - L t ω := rfl
  rw [hpath]
  have h1 := hp t
  have h2 := hm t
  linarith

end NoJumps2
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section StoppedMart

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → ℝ}

private lemma node_martingale_stoppedProcess_of_bounded (hM : Martingale M 𝓕 P)
    (hcont : ∀ ω, Continuous fun t ↦ M t ω)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (_hbdd : IsAEBoundedTime P σ) :
    Martingale (stoppedProcess M σ) 𝓕 P := by
  refine ⟨hM.stronglyAdapted.stoppedProcess hcont hσ, ?_⟩
  intro s t hst
  let σ0 : Ω → WithTop ℝ≥0 := fun _ => (s : WithTop ℝ≥0)
  have hσ0 : IsStoppingTime 𝓕 σ0 := isStoppingTime_const 𝓕 s
  let τ : Ω → WithTop ℝ≥0 := fun ω => min (t : WithTop ℝ≥0) (σ ω)
  have hσ0_amb : hσ0.ambientSpace = 𝓕 s := by
    obtain ⟨h, hh⟩ := Kallenberg.Internal.Martingale.ambientSpace_const 𝓕 s
    have hEq : h = hσ0 := Subsingleton.elim _ _
    rwa [hEq] at hh
  have hτ : IsStoppingTime 𝓕 τ :=
    (Kallenberg.Internal.Martingale.isStoppingTime_max_and_min (isStoppingTime_const 𝓕 t) hσ).2
  have hbddτ : IsAEBoundedTime P τ := ⟨t, Filter.Eventually.of_forall fun ω => min_le_left _ _⟩
  have hmin_eq : ∀ ω, min (σ0 ω) (τ ω) = min (s : WithTop ℝ≥0) (σ ω) := by
    intro ω
    simp only [σ0, τ]
    rw [← min_assoc]
    have hst' : (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hst
    rw [min_eq_left hst']
  have hleft : stoppedProcess M σ s ≤ᵐ[P] P[stoppedProcess M σ t | 𝓕 s] := by
    have h := (Kallenberg.submartingale_stoppedValue_min_le_condExp hM.submartingale hrc
      hσ0 hτ hbddτ).2
    rw [hσ0_amb] at h
    have hval : stoppedValue M (fun ω => min (σ0 ω) (τ ω)) = stoppedProcess M σ s := by
      rw [show (fun ω => min (σ0 ω) (τ ω)) = fun ω => min (s : WithTop ℝ≥0) (σ ω) from funext hmin_eq]
      rfl
    have hval2 : stoppedValue M τ = stoppedProcess M σ t := rfl
    simpa [hval, hval2] using h
  have hright : P[stoppedProcess M σ t | 𝓕 s] ≤ᵐ[P] stoppedProcess M σ s := by
    have h := (Kallenberg.submartingale_stoppedValue_min_le_condExp hM.neg.submartingale
      (by
        filter_upwards [hrc] with ω hω
        simpa [Function.comp_def] using hω.continuous_comp continuous_neg)
      hσ0 hτ hbddτ).2
    rw [hσ0_amb] at h
    have hval : stoppedValue (-M) (fun ω => min (σ0 ω) (τ ω)) = -stoppedProcess M σ s := by
      rw [show (fun ω => min (σ0 ω) (τ ω)) = fun ω => min (s : WithTop ℝ≥0) (σ ω) from funext hmin_eq]
      rfl
    have hval2 : stoppedValue (-M) τ = -stoppedProcess M σ t := rfl
    rw [hval, hval2] at h
    have hneg : P[-stoppedProcess M σ t | 𝓕 s] =ᵐ[P] -P[stoppedProcess M σ t | 𝓕 s] := by
      have hint : Integrable (stoppedProcess M σ t) P := by
        have h := (Kallenberg.submartingale_stoppedValue_min_le_condExp hM.submartingale hrc
          hσ0 hτ hbddτ).1
        convert h using 1
        funext ω
        rfl
      exact condExp_neg (μ := P) _ (𝓕 s)
    filter_upwards [h, hneg] with ω h1 h2
    rw [Pi.neg_apply, h2, Pi.neg_apply] at h1
    linarith
  filter_upwards [hleft, hright] with ω h1 h2
  exact le_antisymm h2 h1

end StoppedMart
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section PartitionSq

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {N : ℝ≥0 → Ω → ℝ}

private lemma node_partition_sq_identity (hN : Martingale N 𝓕 P)
    {C : ℝ} (hC : 0 ≤ C) (hbd : ∀ ω s, |N s ω - N 0 ω| ≤ C)
    {u : ℕ → ℝ≥0} (hu : Monotone u) (hu0 : u 0 = 0) (n : ℕ) :
    ∫ ω, (N (u n) ω - N 0 ω) ^ 2 ∂P =
      ∑ i ∈ Finset.range n, ∫ ω, (N (u (i + 1)) ω - N (u i) ω) ^ 2 ∂P := by
  classical
  induction n with
  | zero =>
    simp [hu0]
  | succ n ih =>
    let S : Ω → ℝ := fun ω => N (u n) ω - N 0 ω
    let D : Ω → ℝ := fun ω => N (u (n + 1)) ω - N (u n) ω
    have hS_bound : ∀ ω, |S ω| ≤ C := fun ω => hbd ω (u n)
    have hD_bound : ∀ ω, |D ω| ≤ 2 * C := by
      intro ω
      calc
        |D ω| = |(N (u (n + 1)) ω - N 0 ω) - (N (u n) ω - N 0 ω)| := by
          dsimp [D]; ring_nf
        _ ≤ |N (u (n + 1)) ω - N 0 ω| + |N (u n) ω - N 0 ω| := abs_sub _ _
        _ ≤ C + C := add_le_add (hbd ω _) (hbd ω _)
        _ = 2 * C := by ring
    have hS_meas_m : Measurable S := by
      have h1 : StronglyMeasurable (fun ω => N (u n) ω) :=
        (hN.stronglyAdapted (u n)).mono (𝓕.le (u n))
      have h0 : StronglyMeasurable (fun ω => N 0 ω) :=
        (hN.stronglyAdapted 0).mono (𝓕.le 0)
      exact (h1.sub h0).measurable
    have hD_meas_m : Measurable D := by
      have h1 : StronglyMeasurable (fun ω => N (u (n + 1)) ω) :=
        (hN.stronglyAdapted (u (n + 1))).mono (𝓕.le (u (n + 1)))
      have h0 : StronglyMeasurable (fun ω => N (u n) ω) :=
        (hN.stronglyAdapted (u n)).mono (𝓕.le (u n))
      exact (h1.sub h0).measurable
    have hS_sq_int : Integrable (fun ω => S ω ^ 2) P := by
      have hmeas_sq : AEStronglyMeasurable (fun ω => S ω ^ 2) P :=
        (hS_meas_m.stronglyMeasurable.pow 2).aestronglyMeasurable
      refine Integrable.of_bound hmeas_sq (C ^ 2) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hS_bound ω) 2
    have hD_sq_int : Integrable (fun ω => D ω ^ 2) P := by
      have hmeas_sq : AEStronglyMeasurable (fun ω => D ω ^ 2) P :=
        (hD_meas_m.stronglyMeasurable.pow 2).aestronglyMeasurable
      refine Integrable.of_bound hmeas_sq ((2 * C) ^ 2) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hD_bound ω) 2
    have hD_int : Integrable D P := (hN.integrable (u (n + 1))).sub (hN.integrable (u n))
    have hprod_meas : AEStronglyMeasurable (fun ω => S ω * D ω) P :=
      (hS_meas_m.mul hD_meas_m).aestronglyMeasurable
    have hprod_int : Integrable (fun ω => S ω * D ω) P := by
      refine Integrable.of_bound hprod_meas (2 * C ^ 2) ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |S ω| * |D ω| ≤ C * (2 * C) := mul_le_mul (hS_bound ω) (hD_bound ω) (abs_nonneg _) hC
        _ = 2 * C ^ 2 := by ring
    have hS_sm : StronglyMeasurable[𝓕 (u n)] S := by
      have h1 := hN.stronglyAdapted (u n)
      have h0 : StronglyMeasurable[𝓕 (u n)] (fun ω => N 0 ω) :=
        (hN.stronglyAdapted 0).mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ u n))
      exact h1.sub h0
    have hD_cond : P[D | 𝓕 (u n)] =ᵐ[P] 0 := by
      have hsub : P[(fun ω => N (u (n + 1)) ω - N (u n) ω) | 𝓕 (u n)] =ᵐ[P]
          P[N (u (n + 1)) | 𝓕 (u n)] - P[N (u n) | 𝓕 (u n)] :=
        condExp_sub (hN.integrable (u (n + 1))) (hN.integrable (u n)) (𝓕 (u n))
      have hsub' : P[D | 𝓕 (u n)] =ᵐ[P]
          P[N (u (n + 1)) | 𝓕 (u n)] - P[N (u n) | 𝓕 (u n)] := by
        simpa [D] using hsub
      have h1 := hN.2 (u n) (u (n + 1)) (hu (Nat.le_succ n))
      have h2 : P[N (u n) | 𝓕 (u n)] =ᵐ[P] N (u n) :=
        Filter.Eventually.of_forall fun ω => congrFun
          (condExp_of_stronglyMeasurable (𝓕.le (u n)) (hN.stronglyAdapted (u n))
            (hN.integrable (u n))) ω
      filter_upwards [hsub', h1, h2] with ω hs h1' h2'
      rw [hs]
      simp only [Pi.sub_apply, h1', h2', sub_self, Pi.zero_apply]
    have hcross : ∫ ω, S ω * D ω ∂P = 0 := by
      have hmulcond := condExp_mul_of_stronglyMeasurable_left (μ := P) (m := 𝓕 (u n))
        hS_sm hprod_int hD_int
      calc
        ∫ ω, S ω * D ω ∂P = ∫ ω, P[fun ω => S ω * D ω | 𝓕 (u n)] ω ∂P :=
          (integral_condExp (𝓕.le (u n))).symm
        _ = ∫ ω, S ω * P[D | 𝓕 (u n)] ω ∂P := integral_congr_ae hmulcond
        _ = 0 := by
          apply integral_eq_zero_of_ae
          filter_upwards [hD_cond] with ω hω
          simp only [Pi.zero_apply] at hω ⊢
          rw [hω, mul_zero]
    have hsquare : (fun ω => (N (u (n + 1)) ω - N 0 ω) ^ 2) =
        fun ω => S ω ^ 2 + 2 * (S ω * D ω) + D ω ^ 2 := by
      funext ω
      dsimp [S, D]
      ring
    have htwo_int : Integrable (fun ω => 2 * (S ω * D ω)) P := hprod_int.const_mul 2
    have hsum_int : Integrable (fun ω => S ω ^ 2 + 2 * (S ω * D ω)) P := hS_sq_int.add htwo_int
    have hexp : ∫ ω, (N (u (n + 1)) ω - N 0 ω) ^ 2 ∂P =
        ∫ ω, S ω ^ 2 ∂P + ∫ ω, D ω ^ 2 ∂P := by
      rw [hsquare]
      calc
        ∫ ω, (S ω ^ 2 + 2 * (S ω * D ω) + D ω ^ 2) ∂P
            = ∫ ω, ((S ω ^ 2 + 2 * (S ω * D ω)) + D ω ^ 2) ∂P := rfl
        _ = ∫ ω, (S ω ^ 2 + 2 * (S ω * D ω)) ∂P + ∫ ω, D ω ^ 2 ∂P :=
            integral_add hsum_int hD_sq_int
        _ = (∫ ω, S ω ^ 2 ∂P + ∫ ω, 2 * (S ω * D ω) ∂P) + ∫ ω, D ω ^ 2 ∂P := by
            rw [integral_add hS_sq_int htwo_int]
        _ = ∫ ω, S ω ^ 2 ∂P + ∫ ω, D ω ^ 2 ∂P := by
            rw [integral_const_mul, hcross]
            ring
    rw [hexp, ih, Finset.sum_range_succ]

end PartitionSq
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section Osc

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

private noncomputable def nodePart (t : ℝ≥0) (m i : ℕ) : ℝ≥0 :=
  min (((i : ℝ≥0) * t) / ((2 ^ m : ℕ) : ℝ≥0)) t

private lemma nodePart_nonneg (t : ℝ≥0) (m i : ℕ) : 0 ≤ nodePart t m i := zero_le

private lemma nodePart_le (t : ℝ≥0) (m i : ℕ) : nodePart t m i ≤ t := min_le_right _ _

private lemma nodePart_zero (t : ℝ≥0) (m : ℕ) : nodePart t m 0 = 0 := by
  simp [nodePart]

private lemma two_pow_cast_pos (m : ℕ) : (0 : ℝ≥0) < ((2 ^ m : ℕ) : ℝ≥0) := by
  positivity

private lemma nodePart_mono (t : ℝ≥0) (m : ℕ) : Monotone (nodePart t m) := by
  intro i j hij
  dsimp [nodePart]
  apply min_le_min _ le_rfl
  have hij' : (i : ℝ≥0) ≤ (j : ℝ≥0) := by exact_mod_cast hij
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hij' (zero_le : (0 : ℝ≥0) ≤ t)) (zero_le : (0 : ℝ≥0) ≤ ((2 ^ m : ℕ) : ℝ≥0))

private lemma nodePart_eq_mul_div (t : ℝ≥0) (m i : ℕ) (hi : i ≤ 2 ^ m) :
    nodePart t m i = ((i : ℝ≥0) * t) / ((2 ^ m : ℕ) : ℝ≥0) := by
  dsimp [nodePart]
  rw [min_eq_left]
  have hd : (0 : ℝ≥0) < ((2 ^ m : ℕ) : ℝ≥0) := two_pow_cast_pos m
  have hi' : (i : ℝ≥0) ≤ ((2 ^ m : ℕ) : ℝ≥0) := by exact_mod_cast hi
  rw [div_le_iff₀ hd]
  calc
    (i : ℝ≥0) * t ≤ ((2 ^ m : ℕ) : ℝ≥0) * t := by gcongr
    _ = t * ((2 ^ m : ℕ) : ℝ≥0) := by ring

private lemma nodePart_at_pow (t : ℝ≥0) (m : ℕ) : nodePart t m (2 ^ m) = t := by
  rw [nodePart_eq_mul_div t m (2 ^ m) le_rfl]
  have hd : (0 : ℝ≥0) < ((2 ^ m : ℕ) : ℝ≥0) := two_pow_cast_pos m
  field_simp [hd.ne']

private lemma nodeMesh_tendsto (t : ℝ≥0) :
    Tendsto (fun m : ℕ => t / ((2 ^ m : ℕ) : ℝ≥0)) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => (t : ℝ) / ((2 : ℝ) ^ m)) atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)) (t : ℝ)
  have h' : Tendsto (fun m : ℕ => ((t / ((2 ^ m : ℕ) : ℝ≥0) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa [NNReal.coe_div, NNReal.coe_natCast, Nat.cast_pow] using h
  exact NNReal.tendsto_coe.mp h'

private noncomputable def nodeOsc (N : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (m : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (2 ^ m)).sup'
    ⟨0, Finset.mem_range.mpr (pow_pos (by norm_num : (0 : ℕ) < 2) m)⟩
    (fun i => |N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω|)

private lemma nodeOsc_nonneg (N : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (m : ℕ) (ω : Ω) :
    0 ≤ nodeOsc N t m ω := by
  have hmem : 0 ∈ Finset.range (2 ^ m) :=
    Finset.mem_range.mpr (pow_pos (by norm_num : (0 : ℕ) < 2) m)
  have hle := Finset.le_sup' (fun i => |N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω|) hmem
  exact (abs_nonneg _).trans hle

private lemma nodeOsc_le (N : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (m : ℕ) (ω : Ω) {C : ℝ}
    (hC : ∀ i : ℕ, |N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω| ≤ C) :
    nodeOsc N t m ω ≤ C := by
  let H : (Finset.range (2 ^ m)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (pow_pos (by norm_num : (0 : ℕ) < 2) m)⟩
  exact Finset.sup'_le H _ (fun i _ => hC i)

private lemma node_part_dist_step (t : ℝ≥0) (m i : ℕ) (hi : i < 2 ^ m) :
    dist (nodePart t m (i + 1)) (nodePart t m i) = ((t / ((2 ^ m : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) := by
  have hd : (0 : ℝ≥0) < ((2 ^ m : ℕ) : ℝ≥0) := two_pow_cast_pos m
  have hdR : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hd
  rw [NNReal.dist_eq, nodePart_eq_mul_div t m (i + 1) (Nat.succ_le_of_lt hi),
    nodePart_eq_mul_div t m i (Nat.le_of_lt hi)]
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_div]
  have hle : (i : ℝ) * (t : ℝ) / ((2 ^ m : ℕ) : ℝ) ≤
      ((i + 1 : ℕ) : ℝ) * (t : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
    gcongr
    exact_mod_cast Nat.le_succ i
  rw [abs_of_nonneg (sub_nonneg.mpr hle)]
  push_cast
  field_simp [hdR.ne']
  ring

private lemma nodeOsc_tendsto_zero {N : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t ↦ N t ω)
    (t : ℝ≥0) (ω : Ω) :
    Tendsto (fun m : ℕ => nodeOsc N t m ω) atTop (𝓝 0) := by
  have huc : UniformContinuousOn (fun s : ℝ≥0 => N s ω) (Set.Icc (0 : ℝ≥0) t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hcont ω).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [tendsto_order]
  constructor
  · intro b hb
    exact Filter.Eventually.of_forall fun m =>
      lt_of_lt_of_le hb (nodeOsc_nonneg N t m ω)
  · intro b hb
    obtain ⟨δ, hδ, hδprop⟩ := huc b hb
    have hmeshR : Tendsto (fun m : ℕ => ((t / ((2 ^ m : ℕ) : ℝ≥0) : ℝ≥0) : ℝ)) atTop (𝓝 0) :=
      tendsto_subtype_rng.mp (nodeMesh_tendsto t)
    have hev : ∀ᶠ m in atTop, ((t / ((2 ^ m : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) < δ :=
      (tendsto_order.1 hmeshR).2 δ hδ
    filter_upwards [hev] with m hm
    let H : (Finset.range (2 ^ m)).Nonempty :=
      ⟨0, Finset.mem_range.mpr (pow_pos (by norm_num : (0 : ℕ) < 2) m)⟩
    change (Finset.range (2 ^ m)).sup' H
      (fun i => |N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω|) < b
    rw [Finset.sup'_lt_iff H]
    intro i hi
    have hi' : i < 2 ^ m := Finset.mem_range.mp hi
    have hm1 : nodePart t m (i + 1) ∈ Set.Icc (0 : ℝ≥0) t :=
      ⟨nodePart_nonneg t m (i + 1), nodePart_le t m (i + 1)⟩
    have hm0 : nodePart t m i ∈ Set.Icc (0 : ℝ≥0) t :=
      ⟨nodePart_nonneg t m i, nodePart_le t m i⟩
    have hdist : dist (nodePart t m (i + 1)) (nodePart t m i) < δ := by
      rw [node_part_dist_step t m i hi']
      exact hm
    have hlt := hδprop _ hm1 _ hm0 hdist
    simpa [Real.dist_eq] using hlt

end Osc
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section PartBHelpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → ℝ}

private noncomputable def nodeTau (M : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
  debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ nodeVarProc M p.1 p.2} ω

private noncomputable def nodeStopTau (M : ℝ≥0 → Ω → ℝ) (n : ℕ) (t : ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  min (t : WithTop ℝ≥0) (nodeTau M n ω)

private lemma nodeVar_continuous_of_continuous {x : ℝ≥0 → ℝ}
    (hfin : BoundedVariationOn x Set.univ) (hcont : Continuous x) : Continuous (nodeVar x) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · have hleft_x : Function.leftLim x t = x t :=
      hcont.continuousAt.continuousWithinAt.leftLim_eq
    have hpathx : pathJump x t = 0 := by
      unfold pathJump
      rw [hleft_x, sub_self]
    have hWjump := pathJump_nodeVar_eq_abs hfin hcont.isRightContinuous t
    rw [hpathx, abs_zero] at hWjump
    have hleftW : Function.leftLim (nodeVar x) t = nodeVar x t := by
      unfold pathJump at hWjump
      linarith
    exact ((nodeVar_mono hfin).continuousWithinAt_Iio_iff_leftLim_eq).2 hleftW
  · exact (nodeVar_isRightContinuous hfin hcont.isRightContinuous) t

private lemma node_debut_var_isStoppingTime (h𝓕 : 𝓕.IsCompleteFor P)
    (hM : Martingale M 𝓕 P) (hcont : ∀ ω, Continuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ) (n : ℕ) :
    IsStoppingTime 𝓕 (nodeTau M n) := by
  have hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω := fun ω => (hcont ω).isRightContinuous
  have hWstrong : StronglyAdapted 𝓕 (nodeVarProc M) := fun t => by
    have h := (nodeGridSup_adapted hM hrc hfin t).stronglyMeasurable
    change StronglyMeasurable[𝓕 t] (fun ω => nodeVar (fun s => M s ω) t)
    exact h
  have hWcont : ∀ ω, Continuous fun t ↦ nodeVarProc M t ω := fun ω => by
    simpa [nodeVarProc] using nodeVar_continuous_of_continuous (hfin ω) (hcont ω)
  have hWprog : IsProgressive 𝓕 (nodeVarProc M) :=
    (hWstrong.isStronglyProgressive_of_continuous hWcont).isProgressive
  have hAprog : IsProgressive 𝓕
      (fun t ω => {p : ℝ≥0 × Ω | (n : ℝ) ≤ nodeVarProc M p.1 p.2}.indicator
        (fun _ => (1 : ℝ)) (t, ω)) := by
    intro t
    have hmeasW : Measurable[Subtype.instMeasurableSpace.prod (𝓕 t)]
        fun p : Set.Iic t × Ω => nodeVarProc M p.1 p.2 := hWprog t
    have hset : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t)]
        {p : Set.Iic t × Ω | (n : ℝ) ≤ nodeVarProc M p.1 p.2} :=
      hmeasW (measurableSet_Ici (a := (n : ℝ)))
    have heq : (fun p : Set.Iic t × Ω =>
        ({p : ℝ≥0 × Ω | (n : ℝ) ≤ nodeVarProc M p.1 p.2}.indicator
          (fun _ => (1 : ℝ)) (p.1, p.2))) =
        {p : Set.Iic t × Ω | (n : ℝ) ≤ nodeVarProc M p.1 p.2}.indicator
          (fun _ => (1 : ℝ)) := by
      funext p
      by_cases hp : (n : ℝ) ≤ nodeVarProc M p.1 p.2 <;> simp [hp]
    rw [heq]
    exact (measurable_const : Measurable[Subtype.instMeasurableSpace.prod (𝓕 t)]
      (fun _ : Set.Iic t × Ω => (1 : ℝ))).indicator hset
  exact Kallenberg.Internal.Martingale.isStoppingTime_debut h𝓕 hAprog

private lemma nodeVarProc_min_tau_le (hcont : ∀ ω, Continuous fun t ↦ nodeVarProc M t ω)
    (hzero : ∀ ω, nodeVarProc M 0 ω = 0) (n : ℕ) (s : ℝ≥0) (ω : Ω) :
    nodeVarProc M ((min (s : WithTop ℝ≥0) (nodeTau M n ω)).untopA) ω ≤ n := by
  let A : Set (ℝ≥0 × Ω) := {p | (n : ℝ) ≤ nodeVarProc M p.1 p.2}
  have hm_ne : min (s : WithTop ℝ≥0) (nodeTau M n ω) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hm_ne
  have ha_le : (a : WithTop ℝ≥0) ≤ nodeTau M n ω := by
    rw [ha]
    exact min_le_right _ _
  have hbound : ∀ {b : ℝ≥0}, (b : WithTop ℝ≥0) ≤ nodeTau M n ω → nodeVarProc M b ω ≤ n := by
    intro b hb
    by_cases hEq : (b : WithTop ℝ≥0) = nodeTau M n ω
    · by_cases hb0 : b = 0
      · subst b
        rw [hzero ω]
        positivity
      · have hpos : 0 < b := lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ b) (Ne.symm hb0)
        let u : ℕ → ℝ≥0 := fun k => b * (((k : ℝ≥0)) / ((k : ℝ≥0) + 1))
        have hu_lt : ∀ k, u k < b := by
          intro k
          have hfrac : ((k : ℝ≥0)) / ((k : ℝ≥0) + 1) < 1 := by
            rw [div_lt_one (by positivity : (0 : ℝ≥0) < (k : ℝ≥0) + 1)]
            exact lt_add_one _
          calc
            b * (((k : ℝ≥0)) / ((k : ℝ≥0) + 1)) < b * 1 := mul_lt_mul_of_pos_left hfrac hpos
            _ = b := mul_one b
        have hu_tend : Tendsto u atTop (𝓝 b) := by
          have hfrac : Tendsto (fun k : ℕ => ((k : ℝ≥0)) / ((k : ℝ≥0) + 1)) atTop (𝓝 1) := by
            simpa using tendsto_natCast_div_add_atTop (𝕜 := ℝ≥0) 1
          have hmul : Tendsto (fun k : ℕ => (((k : ℝ≥0)) / ((k : ℝ≥0) + 1)) * b) atTop (𝓝 (1 * b)) :=
            hfrac.mul tendsto_const_nhds
          simpa [u, mul_comm] using hmul
        have hW_le : ∀ k, nodeVarProc M (u k) ω ≤ n := by
          intro k
          have hlt : (u k : WithTop ℝ≥0) < nodeTau M n ω := by
            rw [← hEq]
            exact WithTop.coe_lt_coe.mpr (hu_lt k)
          by_contra hnot
          have hge : (n : ℝ) ≤ nodeVarProc M (u k) ω := by
            have hltR : (n : ℝ) < nodeVarProc M (u k) ω := lt_of_not_ge hnot
            exact le_of_lt hltR
          have hmem : (u k, ω) ∈ A := hge
          have hle : nodeTau M n ω ≤ (u k : WithTop ℝ≥0) := sInf_le ⟨u k, hmem, rfl⟩
          exact not_lt_of_ge hle hlt
        have hlim : Tendsto (fun k => nodeVarProc M (u k) ω) atTop (𝓝 (nodeVarProc M b ω)) :=
          ((hcont ω).tendsto b).comp hu_tend
        exact le_of_tendsto hlim (Filter.Eventually.of_forall hW_le)
    · have hlt : (b : WithTop ℝ≥0) < nodeTau M n ω := lt_of_le_of_ne hb hEq
      by_contra hnot
      have hge : (n : ℝ) ≤ nodeVarProc M b ω := le_of_lt (lt_of_not_ge hnot)
      have hmem : (b, ω) ∈ A := hge
      have hle : nodeTau M n ω ≤ (b : WithTop ℝ≥0) := sInf_le ⟨b, hmem, rfl⟩
      exact not_lt_of_ge hle hlt
  have hmin_a : (min (s : WithTop ℝ≥0) (nodeTau M n ω)).untopA = a := by
    rw [← ha]
    rfl
  rw [hmin_a]
  exact hbound ha_le

end PartBHelpers
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section StoppedCont

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → ℝ}

private lemma coe_untopA_of_ne_top {a : WithTop ℝ≥0} (ha : a ≠ ⊤) : (a.untopA : WithTop ℝ≥0) = a := by
  obtain ⟨b, rfl⟩ := WithTop.ne_top_iff_exists.mp ha
  rfl

private lemma untopA_mono {a b : WithTop ℝ≥0} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : a ≤ b) :
    a.untopA ≤ b.untopA := by
  rw [← WithTop.coe_le_coe, coe_untopA_of_ne_top ha, coe_untopA_of_ne_top hb]
  exact h

private lemma node_stoppedProcess_continuous (hcont : ∀ ω, Continuous fun t ↦ M t ω)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) :
    Continuous fun s ↦ stoppedProcess M (nodeStopTau M n t) s ω := by
  let σ := nodeStopTau M n t
  have hle : σ ω ≤ (t : WithTop ℝ≥0) := min_le_left _ _
  have hne : σ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hne
  have hfun : (fun s : ℝ≥0 => stoppedProcess M σ s ω) = fun s => M (min s c) ω := by
    funext s
    have hmin : min (s : WithTop ℝ≥0) (σ ω) = ((min s c : ℝ≥0) : WithTop ℝ≥0) := by
      rw [← hc]
      simp
    change M ((min (s : WithTop ℝ≥0) (σ ω)).untopA) ω = M (min s c) ω
    rw [hmin]
    rfl
  rw [hfun]
  exact (hcont ω).comp (continuous_id.min continuous_const)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma node_stoppedProcess_bound (_hM : Martingale M 𝓕 P)
    (hcont : ∀ ω, Continuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ) (n : ℕ) (t : ℝ≥0) :
    ∀ ω s, |stoppedProcess M (nodeStopTau M n t) s ω - M 0 ω| ≤ (n : ℝ) := by
  intro ω s
  have hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω := fun ω => (hcont ω).isRightContinuous
  have hWcont : ∀ ω, Continuous fun t ↦ nodeVarProc M t ω := fun ω => by
    simpa [nodeVarProc] using nodeVar_continuous_of_continuous (hfin ω) (hcont ω)
  have hWzero : ∀ ω, nodeVarProc M 0 ω = 0 := fun ω => by
    simp [nodeVarProc, nodeVar_zero]
  let σ := nodeStopTau M n t
  have hmin_eq : min (s : WithTop ℝ≥0) (σ ω) = min (min s t : WithTop ℝ≥0) (nodeTau M n ω) := by
    simp only [σ, nodeStopTau]
    exact (min_assoc (s : WithTop ℝ≥0) (t : WithTop ℝ≥0) (nodeTau M n ω)).symm
  have hleW_untop : nodeVarProc M ((min (min s t : WithTop ℝ≥0) (nodeTau M n ω)).untopA) ω ≤ n :=
    nodeVarProc_min_tau_le hWcont hWzero n (min s t) ω
  have hleW : nodeVarProc M ((min (s : WithTop ℝ≥0) (σ ω)).untopA) ω ≤ n := by
    rwa [hmin_eq]
  have hsp : stoppedProcess M σ s ω = M ((min (s : WithTop ℝ≥0) (σ ω)).untopA) ω := rfl
  rw [hsp]
  have habs := nodeVar_abs_sub_initial (x := fun r => M r ω) (hfin ω)
    ((min (s : WithTop ℝ≥0) (σ ω)).untopA)
  calc
    |M ((min (s : WithTop ℝ≥0) (σ ω)).untopA) ω - M 0 ω|
        ≤ nodeVarProc M ((min (s : WithTop ℝ≥0) (σ ω)).untopA) ω := by
          simpa [nodeVarProc] using habs
    _ ≤ (n : ℝ) := by exact_mod_cast hleW

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma node_stopped_partition_sum_le_var (_hM : Martingale M 𝓕 P)
    (_hcont : ∀ ω, Continuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) (m : ℕ) :
    (∑ i ∈ Finset.range (2 ^ m),
      |stoppedProcess M (nodeStopTau M n t) (nodePart t m (i + 1)) ω -
        stoppedProcess M (nodeStopTau M n t) (nodePart t m i) ω|) ≤ nodeTotalVar M ω := by
  let σ := nodeStopTau M n t
  let v : ℕ → ℝ≥0 := fun i => (min (nodePart t m i : WithTop ℝ≥0) (σ ω)).untopA
  have hv_ne (i : ℕ) : min (nodePart t m i : WithTop ℝ≥0) (σ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  have hv_mem (i : ℕ) : v i ∈ Set.Icc (0 : ℝ≥0) t := by
    constructor
    · exact zero_le
    · have hle_top : (v i : WithTop ℝ≥0) ≤ (nodePart t m i : WithTop ℝ≥0) := by
        rw [show (v i : WithTop ℝ≥0) = min (nodePart t m i : WithTop ℝ≥0) (σ ω) from
          coe_untopA_of_ne_top (hv_ne i)]
        exact min_le_left _ _
      exact le_trans (WithTop.coe_le_coe.mp hle_top) (nodePart_le t m i)
  have hv_mono : Monotone v := by
    intro i j hij
    apply untopA_mono (hv_ne i) (hv_ne j)
    apply min_le_min _ le_rfl
    exact WithTop.coe_le_coe.mpr (nodePart_mono t m hij)
  have hsum_e := eVariationOn.sum_le (f := fun s => M s ω) (s := Set.Icc (0 : ℝ≥0) t)
    (n := 2 ^ m) (u := v) hv_mono hv_mem
  have hconv : ENNReal.ofReal (∑ i ∈ Finset.range (2 ^ m),
      |M (v (i + 1)) ω - M (v i) ω|) =
      ∑ i ∈ Finset.range (2 ^ m), edist (M (v (i + 1)) ω) (M (v i) ω) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    apply Finset.sum_congr rfl
    intro i _
    exact (edist_eq_abs_sub _ _).symm
  have hsum_eq : (∑ i ∈ Finset.range (2 ^ m),
      |stoppedProcess M σ (nodePart t m (i + 1)) ω -
        stoppedProcess M σ (nodePart t m i) ω|) =
      ∑ i ∈ Finset.range (2 ^ m), |M (v (i + 1)) ω - M (v i) ω| := by
    apply Finset.sum_congr rfl
    intro i _
    rfl
  rw [hsum_eq]
  have h1 : ENNReal.ofReal (∑ i ∈ Finset.range (2 ^ m), |M (v (i + 1)) ω - M (v i) ω|) ≤
      eVariationOn (fun s => M s ω) Set.univ := by
    rw [hconv]
    exact le_trans hsum_e (eVariationOn.mono (f := fun s => M s ω)
      (by intro y _; exact Set.mem_univ y))
  have h2 := (ENNReal.ofReal_le_iff_le_toReal (hfin ω)).mp h1
  simpa [nodeTotalVar] using h2

end StoppedCont
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section MainPartB

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → ℝ}

private lemma node_stoppedProcess_t_ae_eq (h𝓕 : 𝓕.IsCompleteFor P)
    (hM : Martingale M 𝓕 P) (hcont : ∀ ω, Continuous fun t ↦ M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hvar : ∫⁻ ω, eVariationOn (fun t ↦ M t ω) Set.univ ∂P < ∞)
    (n : ℕ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, stoppedProcess M (nodeStopTau M n t) t ω = M 0 ω := by
  classical
  let σ : Ω → WithTop ℝ≥0 := nodeStopTau M n t
  let N : ℝ≥0 → Ω → ℝ := stoppedProcess M σ
  have hτn : IsStoppingTime 𝓕 (nodeTau M n) :=
    node_debut_var_isStoppingTime h𝓕 hM hcont hfin n
  have hσ : IsStoppingTime 𝓕 σ :=
    (Kallenberg.Internal.Martingale.isStoppingTime_max_and_min (isStoppingTime_const 𝓕 t) hτn).2
  have hbdd : IsAEBoundedTime P σ :=
    ⟨t, Filter.Eventually.of_forall fun ω => min_le_left _ _⟩
  have hN : Martingale N 𝓕 P :=
    node_martingale_stoppedProcess_of_bounded hM hcont
      (Filter.Eventually.of_forall fun ω => (hcont ω).isRightContinuous) hσ hbdd
  have hNcont : ∀ ω, Continuous fun s ↦ N s ω :=
    fun ω => node_stoppedProcess_continuous hcont n t ω
  have hN0fun : N 0 = fun ω => M 0 ω := by
    funext ω
    simp [N, σ, stoppedProcess]
  have hNbd : ∀ ω s, |N s ω - N 0 ω| ≤ (n : ℝ) := by
    intro ω s
    have h0 : N 0 ω = M 0 ω := by
      have := congrFun hN0fun ω
      simpa using this
    rw [h0]
    exact node_stoppedProcess_bound hM hcont hfin n t ω s
  have hVint := nodeTotalVar_integrable hM
    (fun ω => (hcont ω).isRightContinuous) hfin hvar
  have hVnonneg : ∀ ω, 0 ≤ nodeTotalVar M ω := nodeTotalVar_nonneg
  have hC : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hNmeas (s : ℝ≥0) : Measurable fun ω => N s ω :=
    ((hN.stronglyAdapted s).mono (𝓕.le s)).measurable
  have hterm_int (m i : ℕ) :
      Integrable (fun ω => (N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω) ^ 2) P := by
    have hmeas : Measurable (fun ω =>
        (N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω) ^ 2) :=
      ((hNmeas _).sub (hNmeas _)).pow_const 2
    have hbd : ∀ ω, |N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω| ≤ 2 * (n : ℝ) := by
      intro ω
      calc
        |N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω|
            = |(N (nodePart t m (i + 1)) ω - N 0 ω) - (N (nodePart t m i) ω - N 0 ω)| := by
              congr 1; ring
        _ ≤ |N (nodePart t m (i + 1)) ω - N 0 ω| + |N (nodePart t m i) ω - N 0 ω| := abs_sub _ _
        _ ≤ (n : ℝ) + (n : ℝ) := add_le_add (hNbd ω _) (hNbd ω _)
        _ = 2 * (n : ℝ) := by ring
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((2 * (n : ℝ)) ^ 2) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd ω) 2
  have hbound_pw (m : ℕ) (ω : Ω) :
      (∑ i ∈ Finset.range (2 ^ m),
        (N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω) ^ 2) ≤
        nodeOsc N t m ω * nodeTotalVar M ω := by
    have hosc_nn := nodeOsc_nonneg N t m ω
    calc
      (∑ i ∈ Finset.range (2 ^ m),
          (N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω) ^ 2)
          = ∑ i ∈ Finset.range (2 ^ m),
              |N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω| *
                |N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω| := by
            apply Finset.sum_congr rfl
            intro i _
            rw [← sq_abs, sq]
      _ ≤ ∑ i ∈ Finset.range (2 ^ m),
            nodeOsc N t m ω *
              |N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω| := by
            apply Finset.sum_le_sum
            intro i hi
            have hle := Finset.le_sup'
              (fun j => |N (nodePart t m (j + 1)) ω - N (nodePart t m j) ω|) hi
            exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ = nodeOsc N t m ω * (∑ i ∈ Finset.range (2 ^ m),
              |N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω|) := by
            rw [Finset.mul_sum]
      _ ≤ nodeOsc N t m ω * nodeTotalVar M ω := by
            apply mul_le_mul_of_nonneg_left _ hosc_nn
            exact node_stopped_partition_sum_le_var hM hcont hfin n t ω m
  have hosc_le (m : ℕ) (ω : Ω) : nodeOsc N t m ω ≤ 2 * (n : ℝ) := by
    dsimp [nodeOsc]
    apply Finset.sup'_le
    intro i hi
    have hb := hNbd ω (nodePart t m (i + 1))
    have ha := hNbd ω (nodePart t m i)
    calc
      |N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω|
          = |(N (nodePart t m (i + 1)) ω - N 0 ω) - (N (nodePart t m i) ω - N 0 ω)| := by
            congr 1; ring
      _ ≤ (n : ℝ) + (n : ℝ) := abs_sub _ _ |>.trans (add_le_add hb ha)
      _ = 2 * (n : ℝ) := by ring
  have hosc_meas (m : ℕ) : Measurable fun ω => nodeOsc N t m ω := by
    dsimp [nodeOsc]
    have h := Finset.measurable_sup'
      (s := Finset.range (2 ^ m))
      (f := fun i ω => |N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω|)
      ⟨0, Finset.mem_range.mpr (pow_pos (by norm_num : (0 : ℕ) < 2) m)⟩
      (fun i _ => continuous_abs.measurable.comp ((hNmeas _).sub (hNmeas _)))
    convert h using 1
    funext ω
    exact (Finset.sup'_apply (C := fun _ : Ω => ℝ) (Finset.nonempty_range_iff.mpr (by positivity))
      (fun i ω => |N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω|) ω).symm
  have hFV_meas (m : ℕ) : AEStronglyMeasurable
      (fun ω => nodeOsc N t m ω * nodeTotalVar M ω) P :=
    (hosc_meas m).aestronglyMeasurable.mul hVint.aestronglyMeasurable
  have hFV_int (m : ℕ) : Integrable
      (fun ω => nodeOsc N t m ω * nodeTotalVar M ω) P := by
    have hb := hVint.const_mul (2 * (n : ℝ))
    refine hb.mono' (hFV_meas m) ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nodeOsc_nonneg N t m ω) (hVnonneg ω))]
    exact mul_le_mul_of_nonneg_right (hosc_le m ω) (hVnonneg ω)
  have hLHS_eq (m : ℕ) :
      (∫ ω, (N t ω - M 0 ω) ^ 2 ∂P) =
        ∫ ω, (∑ i ∈ Finset.range (2 ^ m),
          (N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω) ^ 2) ∂P := by
    have hP := node_partition_sq_identity hN hC hNbd (nodePart_mono t m) (nodePart_zero t m) (2 ^ m)
    rw [nodePart_at_pow t m] at hP
    have hP' : (∫ ω, (N t ω - M 0 ω) ^ 2 ∂P) =
        ∑ i ∈ Finset.range (2 ^ m),
          ∫ ω, (N (nodePart t m (i + 1)) ω - N (nodePart t m i) ω) ^ 2 ∂P := by
      rw [← hP]
      congr 1
      funext ω
      rw [show N 0 ω = M 0 ω from congrFun hN0fun ω]
    rw [hP', ← integral_finsetSum]
    intro i _
    exact hterm_int m i
  have hInt_le (m : ℕ) :
      (∫ ω, (N t ω - M 0 ω) ^ 2 ∂P) ≤
        ∫ ω, nodeOsc N t m ω * nodeTotalVar M ω ∂P := by
    rw [hLHS_eq m]
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun ω =>
        Finset.sum_nonneg fun i _ => sq_nonneg _
    · exact hFV_int m
    · exact Filter.Eventually.of_forall fun ω => hbound_pw m ω
  have hlim_zero : Tendsto (fun m => ∫ ω, nodeOsc N t m ω * nodeTotalVar M ω ∂P)
      atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun m ω => nodeOsc N t m ω * nodeTotalVar M ω)
      (f := fun _ : Ω => (0 : ℝ))
      (fun ω => 2 * (n : ℝ) * nodeTotalVar M ω)
      hFV_meas (hVint.const_mul (2 * (n : ℝ))) ?_ ?_
    · simpa using h
    · intro m0
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (nodeOsc_nonneg N t m0 ω) (hVnonneg ω))]
      exact mul_le_mul_of_nonneg_right (hosc_le m0 ω) (hVnonneg ω)
    · exact Filter.Eventually.of_forall fun ω => by
        have h0 := nodeOsc_tendsto_zero hNcont t ω
        have hm := h0.mul_const (nodeTotalVar M ω)
        simpa using hm
  have hle0 : (∫ ω, (N t ω - M 0 ω) ^ 2 ∂P) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim_zero (Filter.Eventually.of_forall hInt_le)
  have heq0 : (∫ ω, (N t ω - M 0 ω) ^ 2 ∂P) = 0 :=
    le_antisymm hle0 (integral_nonneg fun ω => sq_nonneg _)
  have hsq_int : Integrable (fun ω => (N t ω - M 0 ω) ^ 2) P := by
    have hmeas : Measurable (fun ω => (N t ω - M 0 ω) ^ 2) :=
      ((hNmeas t).sub ((hM.stronglyAdapted 0).mono (𝓕.le 0)).measurable).pow_const 2
    refine Integrable.of_bound hmeas.aestronglyMeasurable ((n : ℝ) ^ 2) ?_
    filter_upwards with ω
    have hb := hNbd ω t
    rw [show N 0 ω = M 0 ω from congrFun hN0fun ω] at hb
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (N t ω - M 0 ω)) hsq_int).mp heq0
  filter_upwards [hae] with ω hω
  have hsq0 : (N t ω - M 0 ω) ^ 2 = 0 := by simpa using hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

end MainPartB
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section ConstMod

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {M : ℝ≥0 → Ω → ℝ}

open Classical in
private noncomputable def nodeZeroOn (E : Set Ω) (M : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => if ω ∈ E then 0 else M t ω

omit [IsProbabilityMeasure P] in
private lemma node_ae_notMem_of_null {E : Set Ω} (hE : P E = 0) :
    ∀ᵐ ω ∂P, ω ∉ E := by
  rw [ae_iff]
  simpa using hE

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma node_zeroOn_martingale (h𝓕 : 𝓕.IsCompleteFor P)
    (hM : Martingale M 𝓕 P) {E : Set Ω} (hE : P E = 0) :
    Martingale (nodeZeroOn E M) 𝓕 P := by
  have hE0 : MeasurableSet[𝓕 0] E := h𝓕.measurableSet_of_null 0 E hE
  have hAd : StronglyAdapted 𝓕 (nodeZeroOn E M) := by
    intro t
    have hEt : MeasurableSet[𝓕 t] E := 𝓕.mono zero_le E hE0
    have hfun : nodeZeroOn E M t = Eᶜ.indicator (M t) := by
      funext ω
      by_cases hω : ω ∈ E <;> simp [nodeZeroOn, hω]
    rw [hfun]
    exact (hM.stronglyAdapted t).indicator hEt.compl
  refine hM.congr hAd ?_
  intro t
  filter_upwards [node_ae_notMem_of_null hE] with ω hω
  simp [nodeZeroOn, hω]

omit [IsProbabilityMeasure P] in
private lemma node_zeroOn_indistinguishable {E : Set Ω} (hE : P E = 0) :
    Indistinguishable P M (nodeZeroOn E M) := by
  filter_upwards [node_ae_notMem_of_null hE] with ω hω t
  simp [nodeZeroOn, hω]

private lemma node_zeroOn_rightContinuous {E : Set Ω}
    (hrc : ∀ ω ∉ E, IsRightContinuous fun t => M t ω) :
    ∀ ω, IsRightContinuous fun t => nodeZeroOn E M t ω := by
  intro ω
  by_cases hω : ω ∈ E
  · have hfun : (fun t => nodeZeroOn E M t ω) = fun _ => (0 : ℝ) := by
      funext t
      simp [nodeZeroOn, hω]
    rw [hfun]
    exact IsRightContinuous.const
  · have hfun : (fun t => nodeZeroOn E M t ω) = fun t => M t ω := by
      funext t
      simp [nodeZeroOn, hω]
    rw [hfun]
    exact hrc ω hω

private lemma node_zeroOn_continuous {E : Set Ω}
    (hcont : ∀ ω ∉ E, Continuous fun t => M t ω) :
    ∀ ω, Continuous fun t => nodeZeroOn E M t ω := by
  intro ω
  by_cases hω : ω ∈ E
  · have hfun : (fun t => nodeZeroOn E M t ω) = fun _ => (0 : ℝ) := by
      funext t
      simp [nodeZeroOn, hω]
    rw [hfun]
    exact continuous_const
  · have hfun : (fun t => nodeZeroOn E M t ω) = fun t => M t ω := by
      funext t
      simp [nodeZeroOn, hω]
    rw [hfun]
    exact hcont ω hω

private lemma node_boundedVariation_zero :
    BoundedVariationOn (fun _ : ℝ≥0 => (0 : ℝ)) Set.univ := by
  have hzero : eVariationOn (fun _ : ℝ≥0 => (0 : ℝ)) Set.univ = 0 :=
    (eVariationOn.eq_zero_iff _).mpr (by intro x _ y _; simp)
  simp [BoundedVariationOn, hzero]

private lemma node_zeroOn_boundedVariation {E : Set Ω}
    (hfin : ∀ ω ∉ E, BoundedVariationOn (fun t => M t ω) Set.univ) :
    ∀ ω, BoundedVariationOn (fun t => nodeZeroOn E M t ω) Set.univ := by
  intro ω
  by_cases hω : ω ∈ E
  · have hfun : (fun t => nodeZeroOn E M t ω) = fun _ => (0 : ℝ) := by
      funext t
      simp [nodeZeroOn, hω]
    rw [hfun]
    exact node_boundedVariation_zero
  · have hEqOn : Set.EqOn (fun t => nodeZeroOn E M t ω) (fun t => M t ω) Set.univ := by
      intro t _
      simp [nodeZeroOn, hω]
    have h := hfin ω hω
    rw [BoundedVariationOn] at h ⊢
    rwa [eVariationOn.congr hEqOn]

omit [IsProbabilityMeasure P] in
private lemma node_zeroOn_lintegral_eq {E : Set Ω} (hE : P E = 0) :
    (∫⁻ ω, eVariationOn (fun t => nodeZeroOn E M t ω) Set.univ ∂P) =
      ∫⁻ ω, eVariationOn (fun t => M t ω) Set.univ ∂P := by
  apply lintegral_congr_ae
  filter_upwards [node_ae_notMem_of_null hE] with ω hω
  apply eVariationOn.congr
  intro t _
  simp [nodeZeroOn, hω]

private lemma node_ae_const_of_continuous_of_boundedVariation
    (h𝓕 : 𝓕.IsCompleteFor P) (hM : Martingale M 𝓕 P)
    (hcont : ∀ ω, Continuous fun t => M t ω)
    (hfin : ∀ ω, BoundedVariationOn (fun t => M t ω) Set.univ)
    (hvar : ∫⁻ ω, eVariationOn (fun t => M t ω) Set.univ ∂P < ∞) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω := by
  have hpt (t : ℝ≥0) : ∀ᵐ ω ∂P, M t ω = M 0 ω := by
    have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, stoppedProcess M (nodeStopTau M n t) t ω = M 0 ω :=
      ae_all_iff.2 fun n => node_stoppedProcess_t_ae_eq h𝓕 hM hcont hfin hvar n t
    filter_upwards [hall] with ω hω
    have hWmono : Monotone (fun s => nodeVarProc M s ω) := by
      intro s r hsr
      simpa [nodeVarProc] using nodeVar_mono (hfin ω) hsr
    obtain ⟨n, hn⟩ := exists_nat_gt (nodeVarProc M t ω)
    have hτ : (t : WithTop ℝ≥0) ≤ nodeTau M n ω := by
      apply le_sInf
      rintro b ⟨s, hs, rfl⟩
      change (t : WithTop ℝ≥0) ≤ ((s : ℝ≥0) : WithTop ℝ≥0)
      rw [WithTop.coe_le_coe]
      by_contra hlt
      have hst : s ≤ t := le_of_not_ge hlt
      have hle : nodeVarProc M s ω ≤ nodeVarProc M t ω := hWmono hst
      have hns : (n : ℝ) ≤ nodeVarProc M s ω := by simpa [nodeVarProc] using hs
      have hnt : nodeVarProc M t ω < (n : ℝ) := hn
      linarith
    have hσ : nodeStopTau M n t ω = (t : WithTop ℝ≥0) := by
      unfold nodeStopTau
      exact min_eq_left hτ
    have hstop : stoppedProcess M (nodeStopTau M n t) t ω = M t ω := by
      unfold stoppedProcess
      rw [hσ, min_self, WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    exact hstop.symm.trans (hω n)
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  have huall : ∀ᵐ ω ∂P, ∀ k : ℕ, M (u k) ω = M 0 ω :=
    ae_all_iff.2 fun k => hpt (u k)
  filter_upwards [huall] with ω hω
  intro t
  have hdense : Dense (Set.range u) := by
    simpa [DenseRange] using hu
  have hfuneq : (fun s => M s ω) = fun _ => M 0 ω :=
    Continuous.ext_on hdense (hcont ω) continuous_const (by
      rintro _ ⟨k, rfl⟩
      exact hω k)
  exact congrFun hfuneq t

end ConstMod
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section VarMeasRC

variable {x : ℝ≥0 → ℝ}

private noncomputable def nodeGridSupE (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ⨆ p : NodeGridIdx, ENNReal.ofReal (nodeGridSum x t p)

private lemma nodeGridSupE_le_eVariationOn (x : ℝ≥0 → ℝ) (t : ℝ≥0) :
    nodeGridSupE x t ≤ eVariationOn x (Set.Icc 0 t) := by
  apply iSup_le
  intro p
  have hsum := eVariationOn.sum_le (f := x) (s := Set.Icc 0 t) (n := p.1)
    (u := nodeGridSeq t p) (nodeGridSeq_mono t p) (nodeGridSeq_mem t p)
  have hconv : ENNReal.ofReal (nodeGridSum x t p) =
      ∑ i ∈ Finset.range p.1,
        edist (x (nodeGridSeq t p (i + 1))) (x (nodeGridSeq t p i)) := by
    unfold nodeGridSum
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    apply Finset.sum_congr rfl
    intro i _
    exact (edist_eq_abs_sub _ _).symm
  rwa [hconv]

private lemma nodeGridSum_tendsto_of_monotone {t : ℝ≥0} {u : ℕ → ℝ≥0}
    (hrc : IsRightContinuous x) (hu : Monotone u)
    (hu_mem : ∀ i, u i ∈ Set.Icc (0 : ℝ≥0) t) (n : ℕ) :
    Tendsto (fun d : ℕ => nodeGridSum x t (nodeApproxIdx t u hu hu_mem n d)) atTop
      (𝓝 (∑ i ∈ Finset.range n, |x (u (i + 1)) - x (u i)|)) := by
  let S : ℝ := ∑ i ∈ Finset.range n, |x (u (i + 1)) - x (u i)|
  have hterm : ∀ i ∈ Finset.range n,
      Tendsto (fun d => |x (nodeGridSeq t (nodeApproxIdx t u hu hu_mem n d) (i + 1)) -
          x (nodeGridSeq t (nodeApproxIdx t u hu hu_mem n d) i)|) atTop
        (𝓝 |x (u (i + 1)) - x (u i)|) := by
    intro i hi
    have hi' : i < n := Finset.mem_range.mp hi
    have h1 := nodeApprox_x_tendsto hrc hu hu_mem n (i + 1) (Nat.succ_le_of_lt hi')
    have h2 := nodeApprox_x_tendsto hrc hu hu_mem n i (Nat.le_of_lt hi')
    exact continuous_abs.continuousAt.tendsto.comp (h1.sub h2)
  have hsum := tendsto_finsetSum (s := Finset.range n) hterm
  refine hsum.congr' ?_
  filter_upwards with d
  dsimp [S, nodeGridSum]
  rfl

private lemma eVariationOn_Icc_le_nodeGridSupE (hrc : IsRightContinuous x) (t : ℝ≥0) :
    eVariationOn x (Set.Icc 0 t) ≤ nodeGridSupE x t := by
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hu_mem⟩⟩
  have hconv := nodeGridSum_tendsto_of_monotone hrc hu hu_mem n
  have hlim : Tendsto (fun d : ℕ =>
      ENNReal.ofReal (nodeGridSum x t (nodeApproxIdx t u hu hu_mem n d))) atTop
      (𝓝 (ENNReal.ofReal (∑ i ∈ Finset.range n, |x (u (i + 1)) - x (u i)|))) :=
    ENNReal.continuous_ofReal.tendsto _ |>.comp hconv
  have hle : ∀ᶠ d in atTop, ENNReal.ofReal
      (nodeGridSum x t (nodeApproxIdx t u hu hu_mem n d)) ≤ nodeGridSupE x t :=
    Filter.Eventually.of_forall fun d =>
      le_iSup (fun p : NodeGridIdx => ENNReal.ofReal (nodeGridSum x t p))
        (nodeApproxIdx t u hu hu_mem n d)
  have hS := le_of_tendsto hlim hle
  have hconvE : ENNReal.ofReal (∑ i ∈ Finset.range n, |x (u (i + 1)) - x (u i)|) =
      ∑ i ∈ Finset.range n, edist (x (u (i + 1))) (x (u i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    apply Finset.sum_congr rfl
    intro i _
    exact (edist_eq_abs_sub _ _).symm
  rwa [hconvE] at hS

private lemma eVariationOn_Icc_eq_nodeGridSupE (hrc : IsRightContinuous x) (t : ℝ≥0) :
    eVariationOn x (Set.Icc 0 t) = nodeGridSupE x t :=
  le_antisymm (eVariationOn_Icc_le_nodeGridSupE hrc t) (nodeGridSupE_le_eVariationOn x t)

private lemma nodeGridSupE_measurable_of_stronglyAdapted
    {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X) (t : ℝ≥0) :
    Measurable fun ω => nodeGridSupE (fun s => X s ω) t := by
  unfold nodeGridSupE
  have : Countable NodeGridIdx := by
    unfold NodeGridIdx
    infer_instance
  apply Measurable.iSup
  intro p
  apply ENNReal.measurable_ofReal.comp
  unfold nodeGridSum
  apply Finset.measurable_sum
  intro i _
  have hsub : Measurable fun ω =>
      X (nodeGridSeq t p (i + 1)) ω - X (nodeGridSeq t p i) ω := by
    apply Measurable.sub
    · exact ((hX (nodeGridSeq t p (i + 1))).mono (𝓕.le _)).measurable
    · exact ((hX (nodeGridSeq t p i)).mono (𝓕.le _)).measurable
  exact continuous_abs.measurable.comp hsub

private lemma eVariationOn_path_measurable_of_rightContinuous
    {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hrc : ∀ ω, IsRightContinuous fun t => X t ω) :
    Measurable fun ω => eVariationOn (fun t => X t ω) Set.univ := by
  have heq : (fun ω => eVariationOn (fun t => X t ω) Set.univ) =
      fun ω => ⨆ n : ℕ, nodeGridSupE (fun s => X s ω) (n : ℝ≥0) := by
    funext ω
    rw [eVariationOn_univ_eq_iSup_Icc]
    apply iSup_congr
    intro n
    exact eVariationOn_Icc_eq_nodeGridSupE (hrc ω) (n : ℝ≥0)
  rw [heq]
  exact Measurable.iSup fun n => nodeGridSupE_measurable_of_stronglyAdapted hX (n : ℝ≥0)

end VarMeasRC
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section ConstFinal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

private lemma node_continuous_of_rightContinuous_of_boundedVariation_of_noJump
    {x : ℝ≥0 → ℝ} (hfin : BoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) (hjump : ∀ t : ℝ≥0, pathJump x t = 0) :
    Continuous x := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · have hlim := hfin.tendsto_leftLim t
    have hleft : Function.leftLim x t = x t := by
      have h := hjump t
      unfold pathJump at h
      exact (sub_eq_zero.mp h).symm
    rw [hleft] at hlim
    exact hlim
  · exact hrc t

/-- [kallenberg2021], Proposition 18.2 (the case needed for Lemma 10.11): a real martingale whose
paths are almost surely continuous and have integrable total variation is almost surely constant in
time. -/
theorem ae_const_of_ae_continuous_of_integrableVariation {M : ℝ≥0 → Ω → ℝ}
    (h𝓕 : 𝓕.IsCompleteFor P) (hM : Martingale M 𝓕 P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t => M t ω)
    (hvar : ∫⁻ ω, eVariationOn (fun t => M t ω) Set.univ ∂P < ∞) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω := by
  classical
  let E0 : Set Ω := {ω | ¬ Continuous fun t => M t ω}
  have hE0 : P E0 = 0 := by
    have h := ae_iff.mp hcont
    simpa [E0] using h
  let M1 := nodeZeroOn E0 M
  have hM1 : Martingale M1 𝓕 P := node_zeroOn_martingale h𝓕 hM hE0
  have hcont1 : ∀ ω, Continuous fun t => M1 t ω :=
    node_zeroOn_continuous (M := M) (E := E0)
      (fun ω hω => by simpa [E0] using hω)
  have hrc1 : ∀ ω, IsRightContinuous fun t => M1 t ω :=
    node_zeroOn_rightContinuous (M := M) (E := E0)
      (fun ω hω => (by simpa [E0] using hω : Continuous fun t => M t ω).isRightContinuous)
  have hvar1 : ∫⁻ ω, eVariationOn (fun t => M1 t ω) Set.univ ∂P < ∞ := by
    dsimp only [M1]
    rw [node_zeroOn_lintegral_eq (M := M) hE0]
    exact hvar
  have hmeasVar1 : Measurable fun ω => eVariationOn (fun t => M1 t ω) Set.univ :=
    eVariationOn_path_measurable_of_rightContinuous hM1.stronglyAdapted hrc1
  have haeFin1 : ∀ᵐ ω ∂P, eVariationOn (fun t => M1 t ω) Set.univ < ∞ :=
    ae_lt_top hmeasVar1 (ne_of_lt hvar1)
  let E1 : Set Ω := {ω | ¬ BoundedVariationOn (fun t => M1 t ω) Set.univ}
  have hE1 : P E1 = 0 := by
    have h := ae_iff.mp haeFin1
    refine measure_mono_null ?_ h
    intro ω hω
    simp only [E1, Set.mem_ofPred_eq] at hω
    simp only [Set.mem_ofPred_eq]
    exact fun hlt => hω (ne_of_lt hlt)
  let M2 := nodeZeroOn E1 M1
  have hM2 : Martingale M2 𝓕 P := node_zeroOn_martingale h𝓕 hM1 hE1
  have hcont2 : ∀ ω, Continuous fun t => M2 t ω :=
    node_zeroOn_continuous (M := M1) (E := E1) (fun ω _ => hcont1 ω)
  have hfin2 : ∀ ω, BoundedVariationOn (fun t => M2 t ω) Set.univ := by
    apply node_zeroOn_boundedVariation (M := M1) (E := E1)
    intro ω hω
    by_contra hbad
    exact hω hbad
  have hvar2 : ∫⁻ ω, eVariationOn (fun t => M2 t ω) Set.univ ∂P < ∞ := by
    dsimp only [M2]
    rw [node_zeroOn_lintegral_eq (M := M1) hE1]
    exact hvar1
  have hconst2 : ∀ᵐ ω ∂P, ∀ t, M2 t ω = M2 0 ω :=
    node_ae_const_of_continuous_of_boundedVariation h𝓕 hM2 hcont2 hfin2 hvar2
  have hM_M2 : Indistinguishable P M M2 := by
    have h1 : Indistinguishable P M M1 := node_zeroOn_indistinguishable (M := M) hE0
    have h2 : Indistinguishable P M1 M2 := by
      simpa [M2] using node_zeroOn_indistinguishable (M := M1) hE1
    exact h1.trans h2
  filter_upwards [hconst2, hM_M2] with ω hc hind
  intro t
  calc
    M t ω = M2 t ω := hind t
    _ = M2 0 ω := hc t
    _ = M 0 ω := (hind 0).symm

end ConstFinal
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section PredConst

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 10.11, the direct implication, for a martingale whose paths are only
almost surely right-continuous. -/
theorem ae_const_of_isStronglyPredictable (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω)
    (hvar : ∫⁻ ω, eVariationOn (fun t ↦ M t ω) Set.univ ∂P < ∞)
    (hpred : IsStronglyPredictable 𝓕 M) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω := by
  classical
  let E0 : Set Ω := {ω | ¬ IsRightContinuous fun t => M t ω}
  have hE0 : P E0 = 0 := by
    have h := ae_iff.mp hrc
    simpa [E0] using h
  let M1 := nodeZeroOn E0 M
  have hM1 : Martingale M1 𝓕 P := node_zeroOn_martingale h𝓕 hM hE0
  have hrc1 : ∀ ω, IsRightContinuous fun t => M1 t ω :=
    node_zeroOn_rightContinuous (M := M) (E := E0)
      (fun ω hω => by simpa [E0] using hω)
  have hvar1 : ∫⁻ ω, eVariationOn (fun t => M1 t ω) Set.univ ∂P < ∞ := by
    dsimp only [M1]
    rw [node_zeroOn_lintegral_eq (M := M) hE0]
    exact hvar
  have hind1 : Indistinguishable P M M1 := node_zeroOn_indistinguishable (M := M) hE0
  have hpred1 : IsStronglyPredictable 𝓕 M1 :=
    isStronglyPredictable_of_indistinguishable h𝓕 hpred hind1.symm hrc1
  have hmeasVar1 : Measurable fun ω => eVariationOn (fun t => M1 t ω) Set.univ :=
    eVariationOn_path_measurable_of_rightContinuous hM1.stronglyAdapted hrc1
  have haeFin1 : ∀ᵐ ω ∂P, eVariationOn (fun t => M1 t ω) Set.univ < ∞ :=
    ae_lt_top hmeasVar1 (ne_of_lt hvar1)
  let E1 : Set Ω := {ω | ¬ BoundedVariationOn (fun t => M1 t ω) Set.univ}
  have hE1 : P E1 = 0 := by
    have h := ae_iff.mp haeFin1
    refine measure_mono_null ?_ h
    intro ω hω
    simp only [E1, Set.mem_ofPred_eq] at hω
    simp only [Set.mem_ofPred_eq]
    exact fun hlt => hω (ne_of_lt hlt)
  let M2 := nodeZeroOn E1 M1
  have hM2 : Martingale M2 𝓕 P := node_zeroOn_martingale h𝓕 hM1 hE1
  have hrc2 : ∀ ω, IsRightContinuous fun t => M2 t ω :=
    node_zeroOn_rightContinuous (M := M1) (E := E1) (fun ω _ => hrc1 ω)
  have hfin2 : ∀ ω, BoundedVariationOn (fun t => M2 t ω) Set.univ := by
    apply node_zeroOn_boundedVariation (M := M1) (E := E1)
    intro ω hω
    by_contra hbad
    exact hω hbad
  have hvar2 : ∫⁻ ω, eVariationOn (fun t => M2 t ω) Set.univ ∂P < ∞ := by
    dsimp only [M2]
    rw [node_zeroOn_lintegral_eq (M := M1) hE1]
    exact hvar1
  have hind2 : Indistinguishable P M1 M2 := by
    simpa [M2] using node_zeroOn_indistinguishable (M := M1) hE1
  have hpred2 : IsStronglyPredictable 𝓕 M2 :=
    isStronglyPredictable_of_indistinguishable h𝓕 hpred1 hind2.symm hrc2
  have hnoJump : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, pathJump (fun s => M2 s ω) t = 0 :=
    node_jump_ae_zero_of_predictable hM2 hrc2 hfin2 hvar2 hpred2
  have hcont2 : ∀ᵐ ω ∂P, Continuous fun t => M2 t ω := by
    filter_upwards [hnoJump] with ω hω
    exact node_continuous_of_rightContinuous_of_boundedVariation_of_noJump
      (hfin2 ω) (hrc2 ω) hω
  have hconst2 : ∀ᵐ ω ∂P, ∀ t, M2 t ω = M2 0 ω :=
    ae_const_of_ae_continuous_of_integrableVariation h𝓕 hM2 hcont2 hvar2
  have hM_M2 : Indistinguishable P M M2 := hind1.trans hind2
  filter_upwards [hconst2, hM_M2] with ω hc hind
  intro t
  calc
    M t ω = M2 t ω := hind t
    _ = M2 0 ω := hc t
    _ = M 0 ω := (hind 0).symm

end PredConst
end Kallenberg.Internal.Compensator

namespace Kallenberg.Internal.Compensator

section PredConstIff

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 10.11: a right-continuous martingale of integrable variation is
predictable iff it is almost surely constant in time. The variation is taken over `[0, ∞)`. -/
theorem isStronglyPredictable_iff_ae_const (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M 𝓕 P)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ M t ω)
    (hvar : ∫⁻ ω, eVariationOn (fun t ↦ M t ω) Set.univ ∂P < ∞) :
    IsStronglyPredictable 𝓕 M ↔ ∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω := by
  constructor
  · intro hpred
    exact ae_const_of_isStronglyPredictable h𝓕 hM
      (Filter.Eventually.of_forall hrc) hvar hpred
  · intro hconst
    let C : ℝ≥0 → Ω → ℝ := fun _ ω => M 0 ω
    have hC_ad : StronglyAdapted 𝓕 C := by
      intro t
      exact (hM.stronglyAdapted 0).mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t))
    have hC_lc : ∀ ω, IsLeftContinuous fun t => C t ω := fun _ => IsLeftContinuous.const
    have hC : IsStronglyPredictable 𝓕 C :=
      isStronglyPredictable_of_isLeftContinuous hC_ad hC_lc
    have hMC : Indistinguishable P M C := by
      simpa [Indistinguishable, C] using hconst
    exact isStronglyPredictable_of_indistinguishable h𝓕 hC hMC hrc

end PredConstIff
end Kallenberg.Internal.Compensator
