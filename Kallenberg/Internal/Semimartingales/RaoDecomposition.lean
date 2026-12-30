/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.QuasimartingaleChecks
public import Kallenberg.Martingale.ContinuousTime
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Mathlib.Data.Finset.Sort
public import Kallenberg.Internal.Semimartingales.RationalTimes

/-! # The decomposition of Rao

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.Quasimartingales`.

For a finite increasing list of times, `partitionPosSum` is the conditional expectation at the first
time of the sum of the positive parts of the conditional decrements. It increases under refinement.
Its essential supremum over the partitions is a nonnegative super-martingale, which is then
regularized along the rational times. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-! ### Conditional sums along a partition -/

/-- The conditional expectation at the time `t` of the sum of the positive parts of
`X_{t_k} - E (X_{t_{k+1}} | 𝓕_{t_k})` along the times `t :: l`, where the value of `X` after the
last time is `0`. -/
private noncomputable def partitionPosSum (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) :
    List ℝ≥0 → ℝ≥0 → Ω → ℝ
  | [], t => fun ω ↦ max (X t ω) 0
  | u :: l, t => fun ω ↦ max (X t ω - (P[X u | 𝓕 t]) ω) 0 + (P[partitionPosSum 𝓕 P X l u | 𝓕 t]) ω

private lemma stronglyMeasurable_partitionPosSum {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X) (l : List ℝ≥0) (t : ℝ≥0) :
    StronglyMeasurable[𝓕 t] (partitionPosSum 𝓕 P X l t) := by
  have hmax : Continuous fun x : ℝ ↦ max x 0 := continuous_id.max continuous_const
  cases l with
  | nil => exact hmax.comp_stronglyMeasurable (hX t)
  | cons u l =>
    exact (hmax.comp_stronglyMeasurable ((hX t).sub stronglyMeasurable_condExp)).add stronglyMeasurable_condExp

private lemma integrable_partitionPosSum {X : ℝ≥0 → Ω → ℝ} (hXi : ∀ t, Integrable (X t) P)
    (l : List ℝ≥0) (t : ℝ≥0) : Integrable (partitionPosSum 𝓕 P X l t) P := by
  cases l with
  | nil => exact (hXi t).pos_part
  | cons u l => exact ((hXi t).sub integrable_condExp).pos_part.add integrable_condExp

private lemma partitionPosSum_nonneg (X : ℝ≥0 → Ω → ℝ) (l : List ℝ≥0) (t : ℝ≥0) :
    0 ≤ᵐ[P] partitionPosSum 𝓕 P X l t := by
  induction l generalizing t with
  | nil => exact ae_of_all _ fun ω ↦ le_max_right _ _
  | cons u l ih =>
    filter_upwards [condExp_nonneg (m := 𝓕 t) (ih u)] with ω hω
    exact add_nonneg (le_max_right _ _) hω

/-- Adding a time just after the first one does not decrease the conditional sum. -/
private lemma partitionPosSum_le_cons [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXi : ∀ t, Integrable (X t) P)
    (l : List ℝ≥0) {t a : ℝ≥0} (hta : t ≤ a) :
    partitionPosSum 𝓕 P X l t ≤ᵐ[P] partitionPosSum 𝓕 P X (a :: l) t := by
  cases l with
  | nil =>
    have h1 : P[X a | 𝓕 t] ≤ᵐ[P] P[partitionPosSum 𝓕 P X [] a | 𝓕 t] :=
      condExp_mono (hXi a) (integrable_partitionPosSum hXi _ _) (ae_of_all _ fun ω ↦ le_max_left _ _)
    filter_upwards [h1, condExp_nonneg (m := 𝓕 t) (partitionPosSum_nonneg (P := P) (𝓕 := 𝓕) X [] a)] with ω h1 h2
    have h2' : 0 ≤ (P[partitionPosSum 𝓕 P X [] a | 𝓕 t]) ω := h2
    change max (X t ω) 0 ≤ max (X t ω - (P[X a | 𝓕 t]) ω) 0 + (P[partitionPosSum 𝓕 P X [] a | 𝓕 t]) ω
    refine max_le ?_ (add_nonneg (le_max_right _ _) h2')
    linarith [le_max_left (X t ω - (P[X a | 𝓕 t]) ω) 0]
  | cons b l =>
    set D : Ω → ℝ := fun ω ↦ max (X a ω - (P[X b | 𝓕 a]) ω) 0
    set R := partitionPosSum 𝓕 P X l b
    have hDi : Integrable D P := ((hXi a).sub integrable_condExp).pos_part
    have h1 : P[X a - P[X b | 𝓕 a] | 𝓕 t] ≤ᵐ[P] P[D | 𝓕 t] :=
      condExp_mono ((hXi a).sub integrable_condExp) hDi (ae_of_all _ fun ω ↦ le_max_left _ _)
    have h2 : 0 ≤ᵐ[P] P[D | 𝓕 t] := condExp_nonneg (ae_of_all _ fun ω ↦ le_max_right _ _)
    have h3 : P[partitionPosSum 𝓕 P X (b :: l) a | 𝓕 t] =ᵐ[P] P[D | 𝓕 t] + P[P[R | 𝓕 a] | 𝓕 t] :=
      condExp_add hDi integrable_condExp _
    filter_upwards [h1, h2, h3, condExp_sub (hXi a) (integrable_condExp (f := X b) (m := 𝓕 a)) (𝓕 t),
      condExp_condExp_of_le (μ := P) (f := X b) (𝓕.mono hta) (𝓕.le a),
      condExp_condExp_of_le (μ := P) (f := R) (𝓕.mono hta) (𝓕.le a)] with ω h1 h2 h3 h4 h5 h6
    have h2' : 0 ≤ (P[D | 𝓕 t]) ω := h2
    simp only [Pi.sub_apply, Pi.add_apply] at h3 h4
    change max (X t ω - (P[X b | 𝓕 t]) ω) 0 + (P[R | 𝓕 t]) ω ≤
      max (X t ω - (P[X a | 𝓕 t]) ω) 0 + (P[partitionPosSum 𝓕 P X (b :: l) a | 𝓕 t]) ω
    rw [h3, h6, ← add_assoc]
    refine add_le_add (max_le ?_ (add_nonneg (le_max_right _ _) h2')) le_rfl
    linarith [le_max_left (X t ω - (P[X a | 𝓕 t]) ω) 0]

/-- The conditional sum increases under refinement of the partition. -/
private lemma partitionPosSum_mono [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXi : ∀ t, Integrable (X t) P)
    {l₁ l₂ : List ℝ≥0} (h : l₁.Sublist l₂) (t : ℝ≥0) (ht : (t :: l₂).Pairwise (· < ·)) :
    partitionPosSum 𝓕 P X l₁ t ≤ᵐ[P] partitionPosSum 𝓕 P X l₂ t := by
  have key {l l' : List ℝ≥0} {a : ℝ≥0} (h : partitionPosSum 𝓕 P X l a ≤ᵐ[P] partitionPosSum 𝓕 P X l' a) (t : ℝ≥0) :
      partitionPosSum 𝓕 P X (a :: l) t ≤ᵐ[P] partitionPosSum 𝓕 P X (a :: l') t := by
    filter_upwards [condExp_mono (m := 𝓕 t) (integrable_partitionPosSum hXi _ _)
      (integrable_partitionPosSum hXi _ _) h] with ω hω
    exact add_le_add le_rfl hω
  induction h generalizing t with
  | slnil => exact EventuallyLE.rfl
  | cons a h ih =>
    rw [List.pairwise_cons] at ht
    exact (partitionPosSum_le_cons hXi _ (ht.1 a (by simp)).le).trans (key (ih a ht.2) t)
  | cons_cons a h ih =>
    rw [List.pairwise_cons] at ht
    exact key (ih a ht.2) t

/-- The conditional sums for `X` and for `-X` differ by `X`. -/
private lemma partitionPosSum_sub_neg [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hXi : ∀ t, Integrable (X t) P) (l : List ℝ≥0) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, partitionPosSum 𝓕 P X l t ω = X t ω + partitionPosSum 𝓕 P (-X) l t ω := by
  have hmax (a : ℝ) : max a 0 = a + max (-a) 0 := by
    rcases le_total a 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
  induction l generalizing t with
  | nil => exact ae_of_all _ fun ω ↦ hmax _
  | cons u l ih =>
    have hi : Integrable (partitionPosSum 𝓕 P (-X) l u) P := integrable_partitionPosSum (fun t ↦ (hXi t).neg) _ _
    have h1 : P[partitionPosSum 𝓕 P X l u | 𝓕 t] =ᵐ[P] P[X u + partitionPosSum 𝓕 P (-X) l u | 𝓕 t] :=
      condExp_congr_ae (ih u)
    filter_upwards [h1, condExp_add (hXi u) hi (𝓕 t), condExp_neg (μ := P) (X u) (𝓕 t)] with ω h1 h2 h3
    change max (X t ω - (P[X u | 𝓕 t]) ω) 0 + (P[partitionPosSum 𝓕 P X l u | 𝓕 t]) ω =
      X t ω + (max (-X t ω - (P[-X u | 𝓕 t]) ω) 0 + (P[partitionPosSum 𝓕 P (-X) l u | 𝓕 t]) ω)
    rw [h1, h2, h3, hmax]
    simp only [Pi.add_apply, Pi.neg_apply]
    rw [show -(X t ω - (P[X u | 𝓕 t]) ω) = -X t ω - -(P[X u | 𝓕 t]) ω by ring]
    ring

private lemma ofReal_integral_max_le {f : Ω → ℝ} (hf : Integrable f P) :
    ENNReal.ofReal (∫ ω, max (f ω) 0 ∂P) ≤ ∫⁻ ω, ‖f ω‖ₑ ∂P := by
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun ω ↦ le_max_right _ _)]
  refine lintegral_mono fun ω ↦ ?_
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (max_le (le_abs_self _) (abs_nonneg _))

/-- The mean of the conditional sum is bounded by a sum of the definition of the quasi-variation,
started at `t`. -/
private lemma exists_integral_partitionPosSum_le [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXi : ∀ t, Integrable (X t) P)
    (l : List ℝ≥0) (t : ℝ≥0) (ht : (t :: l).Pairwise (· < ·)) :
    ∃ T : ℕ → ℝ≥0, T 0 = t ∧ StrictMono T ∧ ENNReal.ofReal (∫ ω, partitionPosSum 𝓕 P X l t ω ∂P) ≤
      ∑ k ∈ Finset.range l.length, ∫⁻ ω, ‖X (T k) ω - (P[X (T (k + 1)) | 𝓕 (T k)]) ω‖ₑ ∂P +
        ∫⁻ ω, ‖X (T l.length) ω‖ₑ ∂P := by
  induction l generalizing t with
  | nil =>
    refine ⟨fun k ↦ t + k, by simp, strictMono_nat_of_lt_succ fun k ↦ by simp, ?_⟩
    simpa [partitionPosSum] using ofReal_integral_max_le (hXi t)
  | cons u l ih =>
    rw [List.pairwise_cons] at ht
    obtain ⟨T, hT0, hT, hle⟩ := ih u ht.2
    let T' : ℕ → ℝ≥0
      | 0 => t
      | k + 1 => T k
    refine ⟨T', rfl, strictMono_nat_of_lt_succ fun k ↦ ?_, ?_⟩
    · cases k with
      | zero => exact (ht.1 u (by simp)).trans_eq hT0.symm
      | succ k => exact hT (Nat.lt_succ_self k)
    · have hd : Integrable (fun ω ↦ X t ω - (P[X u | 𝓕 t]) ω) P := (hXi t).sub integrable_condExp
      have h1 : ∫ ω, partitionPosSum 𝓕 P X (u :: l) t ω ∂P =
          ∫ ω, max (X t ω - (P[X u | 𝓕 t]) ω) 0 ∂P + ∫ ω, partitionPosSum 𝓕 P X l u ω ∂P := by
        rw [← integral_condExp (𝓕.le t) (f := partitionPosSum 𝓕 P X l u)]
        exact integral_add hd.pos_part integrable_condExp
      have h2 : 0 ≤ ∫ ω, max (X t ω - (P[X u | 𝓕 t]) ω) 0 ∂P := integral_nonneg fun ω ↦ le_max_right _ _
      have h3 : 0 ≤ ∫ ω, partitionPosSum 𝓕 P X l u ω ∂P := integral_nonneg_of_ae (partitionPosSum_nonneg X l u)
      rw [h1, ENNReal.ofReal_add h2 h3, List.length_cons, Finset.sum_range_succ',
        add_comm (∑ k ∈ Finset.range l.length, _) _, add_assoc]
      refine add_le_add ((ofReal_integral_max_le hd).trans_eq ?_) hle
      change _ = ∫⁻ ω, ‖X t ω - (P[X (T 0) | 𝓕 t]) ω‖ₑ ∂P
      rw [hT0]

private lemma integral_partitionPosSum_le [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXi : ∀ t, Integrable (X t) P)
    (hv : quasiVariation 𝓕 P X < ∞) (l : List ℝ≥0) (t : ℝ≥0) (ht : (t :: l).Pairwise (· < ·)) :
    ∫ ω, partitionPosSum 𝓕 P X l t ω ∂P ≤ (quasiVariation 𝓕 P X).toReal := by
  have h0 (l : List ℝ≥0) (hl : ((0 : ℝ≥0) :: l).Pairwise (· < ·)) :
      ∫ ω, partitionPosSum 𝓕 P X l 0 ω ∂P ≤ (quasiVariation 𝓕 P X).toReal := by
    obtain ⟨T, hT0, hT, hle⟩ := exists_integral_partitionPosSum_le (𝓕 := 𝓕) hXi l 0 hl
    refine (ENNReal.ofReal_le_iff_le_toReal hv.ne).1 (hle.trans ?_)
    unfold quasiVariation
    exact le_iSup_of_le l.length <| le_iSup_of_le T <| le_iSup_of_le hT0 <| le_iSup_of_le hT le_rfl
  rcases eq_or_ne t 0 with rfl | ht0
  · exact h0 l ht
  · have hpos : 0 < t := pos_iff_ne_zero.2 ht0
    refine le_trans ?_ (h0 (t :: l) (List.pairwise_cons.2 ⟨fun a ha ↦ ?_, ht⟩))
    · rw [← integral_condExp (𝓕.le 0) (f := partitionPosSum 𝓕 P X l t)]
      exact integral_mono integrable_condExp (integrable_partitionPosSum hXi _ _)
        fun ω ↦ le_add_of_nonneg_left (le_max_right _ _)
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact hpos
      · exact hpos.trans ((List.pairwise_cons.1 ht).1 a ha)

/-! ### The essential supremum of a directed family -/

/-- A family of integrable variables, indexed by finite sets, almost surely increasing and with
bounded means, has an integrable essential supremum, which is the almost sure limit, and the limit
in mean, of a sequence of the family. -/
private lemma exists_essSup_of_finset {ι : Type*} {U : Finset ι → Ω → ℝ} (hU : ∀ S, Integrable (U S) P)
    (hmono : ∀ S T, S ⊆ T → U S ≤ᵐ[P] U T) {C : ℝ} (hC : ∀ S, ∫ ω, U S ω ∂P ≤ C) :
    ∃ (S : ℕ → Finset ι) (Y : Ω → ℝ), Integrable Y P ∧ (∀ᵐ ω ∂P, Tendsto (fun n ↦ U (S n) ω) atTop (𝓝 (Y ω))) ∧
      Tendsto (fun n ↦ ∫ ω, U (S n) ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P)) ∧ ∀ T, U T ≤ᵐ[P] Y := by
  classical
  have hbdd : BddAbove (Set.range fun S ↦ ∫ ω, U S ω ∂P) := ⟨C, by rintro _ ⟨S, rfl⟩; exact hC S⟩
  set c : ℝ := ⨆ S, ∫ ω, U S ω ∂P with hc
  have hle (S : Finset ι) : ∫ ω, U S ω ∂P ≤ c := le_ciSup hbdd S
  have hex (n : ℕ) : ∃ S, c - 1 / ((n : ℝ) + 1) < ∫ ω, U S ω ∂P :=
    exists_lt_of_lt_ciSup (sub_lt_self _ (by positivity))
  choose T hT using hex
  let S : ℕ → Finset ι := fun n ↦ (Finset.range (n + 1)).biUnion T
  have hS : Monotone S := fun i j hij ↦
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono (Nat.succ_le_succ hij))
  have hTS (n : ℕ) : T n ⊆ S n := Finset.subset_biUnion_of_mem T (Finset.self_mem_range_succ n)
  have hfm : ∀ᵐ ω ∂P, Monotone fun n ↦ U (S n) ω := by
    filter_upwards [ae_all_iff.2 fun n ↦ hmono _ _ (hS (Nat.le_succ n))] with ω hω
    exact monotone_nat_of_le_succ hω
  have hmean : Tendsto (fun n ↦ ∫ ω, U (S n) ω ∂P) atTop (𝓝 c) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ ↦ c - 1 / ((n : ℝ) + 1)) (h := fun _ ↦ c) ?_
      tendsto_const_nhds (fun n ↦ (hT n).le.trans (integral_mono_ae (hU _) (hU _) (hmono _ _ (hTS n)))) fun n ↦ hle _
    simpa using (tendsto_const_nhds (x := c)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hgm (n : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal (U (S n) ω - U (S 0) ω)) P :=
    ((hU _).sub (hU _)).aemeasurable.ennreal_ofReal
  have hG : ∫⁻ ω, ⨆ n, ENNReal.ofReal (U (S n) ω - U (S 0) ω) ∂P ≠ ∞ := by
    rw [lintegral_iSup' hgm (hfm.mono fun ω hω i j hij ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_right (hω hij) _))]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := c - ∫ ω, U (S 0) ω ∂P)) (iSup_le fun n ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun ω ↦ U (S n) ω - U (S 0) ω) ((hU _).sub (hU _))
      (hfm.mono fun ω hω ↦ sub_nonneg.2 (hω (Nat.zero_le n))), integral_sub (hU _) (hU _)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_right (hle _) _)
  have hbd : ∀ᵐ ω ∂P, ∀ n, U (S n) ω - U (S 0) ω ≤ (⨆ n, ENNReal.ofReal (U (S n) ω - U (S 0) ω)).toReal := by
    filter_upwards [ae_lt_top' (AEMeasurable.iSup hgm) hG] with ω hω n
    exact (ENNReal.ofReal_le_iff_le_toReal hω.ne).1 (le_iSup (fun n ↦ ENNReal.ofReal (U (S n) ω - U (S 0) ω)) n)
  let Y : Ω → ℝ := fun ω ↦ ⨆ n, U (S n) ω
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ U (S n) ω) atTop (𝓝 (Y ω)) := by
    filter_upwards [hfm, hbd] with ω h1 h2
    refine tendsto_atTop_ciSup h1 ⟨(⨆ n, ENNReal.ofReal (U (S n) ω - U (S 0) ω)).toReal + U (S 0) ω, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact sub_le_iff_le_add.1 (h2 n)
  have hYm : AEStronglyMeasurable Y P := aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hU (S n)).1) hlim
  have hYi : Integrable Y P := by
    have h : Integrable (fun ω ↦ Y ω - U (S 0) ω) P := by
      refine (integrable_toReal_of_lintegral_ne_top (AEMeasurable.iSup hgm) hG).mono' (hYm.sub (hU _).1) ?_
      filter_upwards [hfm, hbd, hlim] with ω h1 h2 h3
      rw [Real.norm_of_nonneg (sub_nonneg.2 (h1.ge_of_tendsto h3 0))]
      exact le_of_tendsto' (h3.sub_const _) h2
    exact (h.add (hU (S 0))).congr (ae_of_all _ fun ω ↦ sub_add_cancel _ _)
  have hYmean := integral_tendsto_of_tendsto_of_monotone (fun n ↦ hU (S n)) hYi hfm hlim
  have hYc : ∫ ω, Y ω ∂P = c := tendsto_nhds_unique hYmean hmean
  refine ⟨S, Y, hYi, hlim, hYmean, fun T ↦ ?_⟩
  have hi : Integrable (fun ω ↦ max (U T ω - Y ω) 0) P := ((hU T).sub hYi).pos_part
  have h1 (n : ℕ) : ∫ ω, max (U T ω - Y ω) 0 ∂P ≤ c - ∫ ω, U (S n) ω ∂P := by
    calc
      ∫ ω, max (U T ω - Y ω) 0 ∂P ≤ ∫ ω, (U (T ∪ S n) ω - U (S n) ω) ∂P := by
        refine integral_mono_ae hi ((hU _).sub (hU _)) ?_
        filter_upwards [hmono T (T ∪ S n) Finset.subset_union_left, hmono (S n) (T ∪ S n) Finset.subset_union_right,
          hfm, hlim] with ω a b d e
        exact max_le (sub_le_sub a (d.ge_of_tendsto e n)) (sub_nonneg.2 b)
      _ = ∫ ω, U (T ∪ S n) ω ∂P - ∫ ω, U (S n) ω ∂P := integral_sub (hU _) (hU _)
      _ ≤ c - ∫ ω, U (S n) ω ∂P := sub_le_sub_right (hle _) _
  have h2 : ∫ ω, max (U T ω - Y ω) 0 ∂P ≤ 0 := by
    simpa using ge_of_tendsto' (tendsto_const_nhds.sub hmean) h1
  have h3 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun ω ↦ le_max_right _ _) hi).1
    (le_antisymm h2 (integral_nonneg fun ω ↦ le_max_right _ _))
  filter_upwards [h3] with ω hω
  exact sub_nonpos.1 ((le_max_left _ _).trans_eq hω)

/-! ### The super-martingale of the suprema -/

/-- The conditional sum at the time `t`, along the times of the finite set `S` after `t`. -/
private noncomputable def finsetPosSum (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (S : Finset ℝ≥0) : Ω → ℝ :=
  partitionPosSum 𝓕 P X (S.filter (t < ·)).sort t

private lemma pairwise_cons_sort_filter (t : ℝ≥0) (S : Finset ℝ≥0) :
    (t :: (S.filter (t < ·)).sort).Pairwise (· < ·) :=
  List.pairwise_cons.2 ⟨fun _ ha ↦ (Finset.mem_filter.1 ((Finset.mem_sort _).1 ha)).2,
    (Finset.sortedLT_sort _).pairwise⟩

private lemma finsetPosSum_mono [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} (hXi : ∀ t, Integrable (X t) P)
    (t : ℝ≥0) {S T : Finset ℝ≥0} (hST : S ⊆ T) : finsetPosSum 𝓕 P X t S ≤ᵐ[P] finsetPosSum 𝓕 P X t T := by
  refine partitionPosSum_mono hXi ?_ t (pairwise_cons_sort_filter t T)
  refine List.sublist_of_subperm_of_pairwise (r := (· ≤ ·)) ((Finset.sort_nodup _ _).subperm fun a ha ↦ ?_)
    (Finset.pairwise_sort _ _) (Finset.pairwise_sort _ _)
  exact (Finset.mem_sort _).2 (Finset.filter_subset_filter _ hST ((Finset.mem_sort _).1 ha))

/-- The conditional sums at a time `s < t` dominate the conditional expectations of those at the
time `t`. -/
private lemma exists_condExp_finsetPosSum_le (X : ℝ≥0 → Ω → ℝ) {s t : ℝ≥0} (hst : s < t) (S : Finset ℝ≥0) :
    ∃ T, ∀ ω, (P[finsetPosSum 𝓕 P X t S | 𝓕 s]) ω ≤ finsetPosSum 𝓕 P X s T ω := by
  classical
  refine ⟨insert t (S.filter (t < ·)), fun ω ↦ ?_⟩
  have h1 : (insert t (S.filter (t < ·))).filter (s < ·) = insert t (S.filter (t < ·)) := by
    refine Finset.filter_true_of_mem fun a ha ↦ ?_
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact hst
    · exact hst.trans (Finset.mem_filter.1 ha).2
  have h2 : (insert t (S.filter (t < ·))).sort = t :: (S.filter (t < ·)).sort :=
    Finset.sort_insert _ (fun b hb ↦ (Finset.mem_filter.1 hb).2.le) (by simp)
  unfold finsetPosSum
  rw [h1, h2]
  exact le_add_of_nonneg_left (le_max_right _ _)

/-- The essential suprema of the conditional sums form a nonnegative super-martingale. -/
private lemma exists_supermartingale_essSup [IsProbabilityMeasure P] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) (hXi : ∀ t, Integrable (X t) P) (hv : quasiVariation 𝓕 P X < ∞) :
    ∃ Y : ℝ≥0 → Ω → ℝ, Supermartingale Y 𝓕 P ∧ (∀ t, 0 ≤ᵐ[P] Y t) ∧ (∀ t S, finsetPosSum 𝓕 P X t S ≤ᵐ[P] Y t) ∧
      ∀ t (W : Ω → ℝ), (∀ S, finsetPosSum 𝓕 P X t S ≤ᵐ[P] W) → Y t ≤ᵐ[P] W := by
  have hUi (t : ℝ≥0) (S : Finset ℝ≥0) : Integrable (finsetPosSum 𝓕 P X t S) P := integrable_partitionPosSum hXi _ _
  choose S Y hYi hlim hmean hub using fun t ↦ exists_essSup_of_finset (hUi t) (fun S T ↦ finsetPosSum_mono hXi t)
    (fun S ↦ integral_partitionPosSum_le hXi hv _ t (pairwise_cons_sort_filter t S))
  refine ⟨Y, ?_, fun t ↦ (partitionPosSum_nonneg X _ t).trans (hub t ∅), hub, fun t W hW ↦ ?_⟩
  · have hneg : Submartingale (-Y) 𝓕 P := by
      refine submartingale_of_setIntegral_le (fun t ↦ ?_) (fun t ↦ (hYi t).neg) fun s t hst A hA ↦ ?_
      · exact (Kallenberg.Internal.StochasticCalculus.stronglyMeasurable_of_tendsto_ae h𝓕
          (fun n ↦ stronglyMeasurable_partitionPosSum hX _ t) (hlim t)).neg
      · rcases hst.eq_or_lt with rfl | hst
        · exact le_rfl
        simp only [Pi.neg_apply, integral_neg]
        refine neg_le_neg ?_
        have hAm : MeasurableSet A := 𝓕.le s A hA
        have h1 (n : ℕ) : ∫ ω in A, finsetPosSum 𝓕 P X t (S t n) ω ∂P ≤ ∫ ω in A, Y s ω ∂P := by
          rw [← setIntegral_condExp (𝓕.le s) (hUi t _) hA]
          obtain ⟨T, hT⟩ := exists_condExp_finsetPosSum_le (P := P) (𝓕 := 𝓕) X hst (S t n)
          exact setIntegral_mono_ae integrable_condExp.integrableOn (hYi s).integrableOn
            (EventuallyLE.trans (ae_of_all _ hT) (hub s T))
        have h2 (n : ℕ) : ∫ ω in A, Y t ω ∂P - ∫ ω in A, finsetPosSum 𝓕 P X t (S t n) ω ∂P ≤
            ∫ ω, Y t ω ∂P - ∫ ω, finsetPosSum 𝓕 P X t (S t n) ω ∂P := by
          rw [← integral_sub (hYi t).integrableOn (hUi t _).integrableOn, ← integral_sub (hYi t) (hUi t _)]
          exact setIntegral_le_integral ((hYi t).sub (hUi t _)) ((hub t _).mono fun ω hω ↦ sub_nonneg.2 hω)
        have h3 := (tendsto_const_nhds (x := ∫ ω, Y t ω ∂P)).sub (hmean t)
        have h4 : ∫ ω in A, Y t ω ∂P - ∫ ω in A, Y s ω ∂P ≤ ∫ ω, Y t ω ∂P - ∫ ω, Y t ω ∂P :=
          ge_of_tendsto' h3 fun n ↦ (sub_le_sub_left (h1 n) _).trans (h2 n)
        linarith
    simpa using hneg.neg
  · filter_upwards [hlim t, ae_all_iff.2 fun n ↦ hW (S t n)] with ω h1 h2
    exact le_of_tendsto' h1 h2

/-! ### Regularization -/

/-- For a right-continuous and complete filtration, the right limits along the rational times of a
super-martingale form a super-martingale for the same filtration, with right-continuous paths with
left limits. -/
theorem exists_isCadlag_supermartingale_rational_rightLimit [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {Y : ℝ≥0 → Ω → ℝ} (hY : Supermartingale Y 𝓕 P) :
    ∃ Z : ℝ≥0 → Ω → ℝ, Supermartingale Z 𝓕 P ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun q : ℚ≥0 ↦ Y (q : ℝ≥0) ω) (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t))
        (𝓝 (Z t ω)) := by
  obtain ⟨A, Z, hA, hZ, -, hc, -⟩ := Kallenberg.exists_isCadlag_rational_rightLimit hY.neg
  have hZ' := (measure_eq_zero_iff_ae_notMem.1 hA).mono hZ
  choose u hu htu hut using exists_antitone_nnrat_tendsto_nhdsGT
  have hu₂ (t : ℝ≥0) : Antitone fun n ↦ (u t n : ℝ≥0) := fun i j hij ↦ NNRat.cast_mono (hu t hij)
  have hut' (t : ℝ≥0) : Tendsto (fun n ↦ (u t n : ℝ≥0)) atTop (𝓝 t) := tendsto_nhds_of_tendsto_nhdsWithin (hut t)
  have hlim (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (-Y) (u t n) ω) atTop (𝓝 (Z t ω)) :=
    hZ'.mono fun ω hω ↦ (hω t).comp (tendsto_comap_iff.2 (hut t))
  have hL (t : ℝ≥0) := Kallenberg.Internal.Martingale.submartingale_tendsto_eLpNorm_of_antitone hY.neg (hu₂ t) (hlim t)
  have hset (t : ℝ≥0) (B : Set Ω) := tendsto_setIntegral_of_L1' (Z t)
    (Eventually.of_forall fun n ↦ hY.neg.integrable (u t n : ℝ≥0)) (hL t).2 B
  have hsub : Submartingale Z 𝓕 P := by
    refine submartingale_of_setIntegral_le (fun t ↦ ?_) (fun t ↦ (hL t).1) fun s t hst B hB ↦ ?_
    · refine Measurable.stronglyMeasurable fun B hB ↦ ?_
      rw [← Filtration.IsRightContinuous.eq (𝓕 := 𝓕), Filtration.rightCont_eq]
      simp only [MeasurableSpace.measurableSet_iInf]
      intro v hv
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((hut' t).eventually (gt_mem_nhds hv))
      exact (Kallenberg.Internal.StochasticCalculus.stronglyMeasurable_of_tendsto_ae h𝓕 (t := v)
        (f := fun n ↦ (-Y) (u t (n + N)))
        (fun n ↦ (hY.neg.1 _).mono (𝓕.mono (hN (n + N) (Nat.le_add_left N n)).le))
        ((hlim t).mono fun ω hω ↦ hω.comp (tendsto_add_atTop_nat N))).measurable hB
    · rcases hst.eq_or_lt with rfl | hst
      · exact le_rfl
      refine le_of_tendsto_of_tendsto (hset s B) (hset t B) ?_
      filter_upwards [(hut' s).eventually (gt_mem_nhds hst)] with n hn
      exact hY.neg.setIntegral_le (hn.trans (htu t n)).le (𝓕.mono (htu s n).le _ hB)
  refine ⟨-Z, hsub.neg, fun ω ↦ (hc ω).continuous_comp continuous_neg, hZ'.mono fun ω hω t ↦ ?_⟩
  simpa using (hω t).neg

/-! ### The decomposition of Rao -/

private lemma isQuasimartingale_of_supermartingale_sub [IsProbabilityMeasure P] (h𝓕 : 𝓕.IsCompleteFor P)
    {X Y Z : ℝ≥0 → Ω → ℝ} (hY : Supermartingale Y 𝓕 P) (hYc : ∀ᵐ ω ∂P, (IsCadlag fun t ↦ Y t ω) ∧ ∀ t, 0 ≤ Y t ω)
    (hZ : Supermartingale Z 𝓕 P) (hZc : ∀ᵐ ω ∂P, (IsCadlag fun t ↦ Z t ω) ∧ ∀ t, 0 ≤ Z t ω)
    (h : Indistinguishable P X fun t ω ↦ Y t ω - Z t ω) : IsQuasimartingale 𝓕 P X := by
  have hv (t : ℝ≥0) : X t =ᵐ[P] fun ω ↦ Y t ω + -Z t ω := h.mono fun ω hω ↦ (hω t).trans (sub_eq_add_neg _ _)
  have hZa : Adapted 𝓕 Z := fun t ↦ (hZ.1 t).measurable
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · exact (Kallenberg.Internal.StochasticCalculus.stronglyMeasurable_of_ae_eq h𝓕 ((hY.1 t).add (hZ.1 t).neg) (hv t).symm).measurable
  · exact ((hY.integrable t).add (hZ.integrable t).neg).congr (hv t).symm
  · filter_upwards [h, hYc, hZc] with ω h1 h2 h3
    rw [show (fun t ↦ X t ω) = fun t ↦ Y t ω - Z t ω from funext h1]
    exact h2.1.isRightContinuous.sub h3.1.isRightContinuous
  · rw [quasiVariation_congr_ae hv]
    refine (quasiVariation_add_le (Y := fun t ω ↦ -Z t ω) (fun t ↦ (hY.1 t).measurable) hY.integrable
      fun t ↦ (hZ.integrable t).neg).trans_lt ?_
    rw [quasiVariation_neg, quasiVariation_of_supermartingale hY fun t ↦ hYc.mono fun ω hω ↦ hω.2 t,
      quasiVariation_of_supermartingale hZ fun t ↦ hZc.mono fun ω hω ↦ hω.2 t]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

/-- [kallenberg2021], Theorem 20.20 (Rao), first assertion, with its converse: a process is a
quasi-martingale iff it is almost surely, at all times together, the difference of two nonnegative
super-martingales with regular paths. -/
theorem isQuasimartingale_iff_exists_supermartingale_sub [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} :
    IsQuasimartingale 𝓕 P X ↔ ∃ Y Z : ℝ≥0 → Ω → ℝ, (Supermartingale Y 𝓕 P ∧ ∀ᵐ ω ∂P, (IsCadlag fun t ↦ Y t ω) ∧ ∀ t, 0 ≤ Y t ω) ∧
      (Supermartingale Z 𝓕 P ∧ ∀ᵐ ω ∂P, (IsCadlag fun t ↦ Z t ω) ∧ ∀ t, 0 ≤ Z t ω) ∧
        Indistinguishable P X fun t ω ↦ Y t ω - Z t ω := by
  refine ⟨fun h ↦ ?_, fun ⟨Y, Z, hY, hZ, h⟩ ↦ isQuasimartingale_of_supermartingale_sub h𝓕 hY.1 hY.2 hZ.1 hZ.2 h⟩
  have hX : StronglyAdapted 𝓕 X := fun t ↦ (h.adapted t).stronglyMeasurable
  have hv : quasiVariation 𝓕 P (-X) < ∞ := (quasiVariation_neg X).trans_lt h.quasiVariation_lt_top
  obtain ⟨Y, hY, hY0, hYub, hYle⟩ := exists_supermartingale_essSup h𝓕 hX h.integrable h.quasiVariation_lt_top
  obtain ⟨Z, hZ, hZ0, hZub, hZle⟩ := exists_supermartingale_essSup h𝓕 (X := -X) (fun t ↦ (hX t).neg)
    (fun t ↦ (h.integrable t).neg) hv
  have hsum (t : ℝ≥0) (S : Finset ℝ≥0) :
      ∀ᵐ ω ∂P, finsetPosSum 𝓕 P X t S ω = X t ω + finsetPosSum 𝓕 P (-X) t S ω :=
    partitionPosSum_sub_neg h.integrable _ t
  have hYZ (t : ℝ≥0) : ∀ᵐ ω ∂P, X t ω = Y t ω - Z t ω := by
    have h1 : Y t ≤ᵐ[P] fun ω ↦ X t ω + Z t ω := hYle t _ fun S ↦ by
      filter_upwards [hsum t S, hZub t S] with ω a b
      rw [a]
      exact add_le_add le_rfl b
    have h2 : Z t ≤ᵐ[P] fun ω ↦ Y t ω - X t ω := hZle t _ fun S ↦ by
      filter_upwards [hsum t S, hYub t S] with ω a b
      linarith
    filter_upwards [h1, h2] with ω a b
    linarith
  obtain ⟨Y', hY', hYc, hYl⟩ := exists_isCadlag_supermartingale_rational_rightLimit h𝓕 hY
  obtain ⟨Z', hZ', hZc, hZl⟩ := exists_isCadlag_supermartingale_rational_rightLimit h𝓕 hZ
  choose u hu htu hut using exists_antitone_nnrat_tendsto_nhdsGT
  have hnonneg {V V' : ℝ≥0 → Ω → ℝ} (h0 : ∀ t, 0 ≤ᵐ[P] V t)
      (hl : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun q : ℚ≥0 ↦ V (q : ℝ≥0) ω)
        (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (𝓝 (V' t ω))) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ V' t ω := by
    filter_upwards [ae_all_iff.2 fun q : ℚ≥0 ↦ h0 q, hl] with ω a b t
    exact ge_of_tendsto' ((b t).comp (tendsto_comap_iff.2 (hut t))) fun n ↦ a _
  refine ⟨Y', Z', ⟨hY', (hnonneg hY0 hYl).mono fun ω hω ↦ ⟨hYc ω, hω⟩⟩,
    ⟨hZ', (hnonneg hZ0 hZl).mono fun ω hω ↦ ⟨hZc ω, hω⟩⟩, ?_⟩
  filter_upwards [hYl, hZl, h.isRightContinuous, ae_all_iff.2 fun q : ℚ≥0 ↦ hYZ q] with ω a b d e t
  have hq := tendsto_comap_iff.2 (hut t)
  refine tendsto_nhds_unique ((d t).tendsto.comp (hut t)) ?_
  refine (((a t).comp hq).sub ((b t).comp hq)).congr fun n ↦ (e (u t n)).symm

end Kallenberg.Internal.Semimartingales
