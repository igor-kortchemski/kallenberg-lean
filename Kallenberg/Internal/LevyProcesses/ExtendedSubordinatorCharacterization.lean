/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Process.FiniteDimensionalLaws
public import Kallenberg.Internal.LevyProcesses.KilledSubordinatorModel

/-! # The characterization of extended subordinators

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.StableProcesses`.

* `condExp_indicator_sub_eq_iff_exists_isExtendedSubordinator`: [kallenberg2021], Lemma 16.13. For
  the direct implication, the finite parts of the laws of `X_t`, normalized, form a convolution
  semigroup, which gives a subordinator; killed at an independent exponential time, it has the same
  law as `X` on the rational times, and the transfer theorem carries it to an extension of the
  probability space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.LevyProcesses

section GridLaws

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ≥0∞}

/-- The values of `X` at the times `0, h, 2 h, …, n h`, as a sequence constant from the index `n`
on. -/
private def gridPath (X : ℝ≥0 → Ω → ℝ≥0∞) (h : ℝ≥0) (n : ℕ) (ω : Ω) (k : ℕ) : ℝ≥0∞ :=
  X ((min k n : ℕ) * h) ω

private lemma measurable_gridPath (hXm : ∀ t, Measurable (X t)) (h : ℝ≥0) (n : ℕ) :
    Measurable (gridPath X h n) :=
  measurable_pi_iff.2 fun _ ↦ hXm _

/-- The law of the pair formed by a sequence `x` of law `μ` and the next increment: it has law `ν`,
independently of the past, if `x n < ∞`, and it is `0` if `x n = ∞`. -/
private noncomputable def gridPairLaw (n : ℕ) (μ : Measure (ℕ → ℝ≥0∞)) (ν : Measure ℝ≥0∞) :
    Measure ((ℕ → ℝ≥0∞) × ℝ≥0∞) :=
  (μ.restrict {x | x n < ∞}).prod ν + (μ.restrict {x | x n = ∞}).prod (Measure.dirac 0)

/-- The integrated form of the conditional increment law determines the law on a grid of `n + 1`
steps from the law on `n` steps and the law of one step. -/
private lemma map_gridPath_succ (hXm : ∀ t, Measurable (X t))
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hint : ∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B →
      ∀ A : Set Ω, MeasurableSet[Filtration.induced X hXm s] A →
        P (A ∩ {ω | X s ω < ∞} ∩ {ω | X (s + t) ω - X s ω ∈ B}) =
          P (A ∩ {ω | X s ω < ∞}) * P {ω | X t ω ∈ B})
    {h : ℝ≥0} (hh : 0 < h) (n : ℕ) :
    P.map (gridPath X h (n + 1)) =
      (gridPairLaw n (P.map (gridPath X h n)) (P.map (X h))).map
        fun p k ↦ if k ≤ n then p.1 k else p.1 n + p.2 := by
  have hGm := measurable_gridPath hXm h n
  let D : Ω → ℝ≥0∞ := fun ω ↦ X (n * h + h) ω - X (n * h) ω
  have hDm : Measurable D := (hXm _).sub (hXm _)
  have hlast (ω : Ω) : gridPath X h n ω n = X (n * h) ω := by simp [gridPath]
  have hFm : MeasurableSet {x : ℕ → ℝ≥0∞ | x n < ∞} :=
    measurableSet_lt (measurable_pi_apply n) measurable_const
  have hTm : MeasurableSet {x : ℕ → ℝ≥0∞ | x n = ∞} :=
    (measurable_pi_apply (X := fun _ : ℕ ↦ ℝ≥0∞) n) (measurableSet_singleton ∞)
  have hF'm : MeasurableSet {ω | X (n * h) ω < ∞} := measurableSet_lt (hXm _) measurable_const
  have hfin (C : Set (ℕ → ℝ≥0∞)) (hC : MeasurableSet C) (B : Set ℝ≥0∞) (hB : MeasurableSet B) :
      P (gridPath X h n ⁻¹' C ∩ {ω | X (n * h) ω < ∞} ∩ {ω | D ω ∈ B}) =
        P (gridPath X h n ⁻¹' C ∩ {ω | X (n * h) ω < ∞}) * P {ω | X h ω ∈ B} := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hae : ∀ᵐ ω ∂P, gridPath X h 0 ω = (fun _ ↦ 0) ∧ D ω = X h ω ∧ X 0 ω = 0 := by
        filter_upwards [hzero] with ω hω
        exact ⟨funext fun k ↦ by simp [gridPath, hω], by simp [D, hω], hω⟩
      by_cases h0 : (fun _ ↦ 0 : ℕ → ℝ≥0∞) ∈ C
      · have h1 : (gridPath X h 0 ⁻¹' C ∩ {ω | X ((0 : ℕ) * h) ω < ∞} ∩ {ω | D ω ∈ B} : Set Ω) =ᵐ[P]
            {ω | X h ω ∈ B} := by
          rw [Filter.eventuallyEqSet_iff]
          filter_upwards [hae] with ω hω
          simp [hω.1, hω.2.1, hω.2.2, h0]
        have h2 : (gridPath X h 0 ⁻¹' C ∩ {ω | X ((0 : ℕ) * h) ω < ∞} : Set Ω) =ᵐ[P] Set.univ := by
          rw [Filter.eventuallyEqSet_iff]
          filter_upwards [hae] with ω hω
          simp [hω.1, hω.2.2, h0]
        rw [measure_congr h1, measure_congr h2, measure_univ, one_mul]
      · have h2 : (gridPath X h 0 ⁻¹' C ∩ {ω | X ((0 : ℕ) * h) ω < ∞} : Set Ω) =ᵐ[P] (∅ : Set Ω) := by
          rw [Filter.eventuallyEqSet_iff]
          filter_upwards [hae] with ω hω
          simp [hω.1, h0]
        have h3 := measure_congr h2
        rw [measure_empty] at h3
        rw [h3, zero_mul]
        exact measure_mono_null Set.inter_subset_left h3
    · have hA : Measurable[Filtration.induced X hXm (n * h)] (gridPath X h n) := by
        refine @Measurable.of_eval _ _ _ (Filtration.induced X hXm (n * h)) _ _ fun k ↦
          (measurable_induced_self hXm _).mono ((Filtration.induced X hXm).mono ?_) le_rfl
        gcongr
        exact min_le_right k n
      exact hint _ _ (mul_pos (by exact_mod_cast hn) hh) hh B hB _ (hA hC)
  have hpair : P.map (fun ω ↦ (gridPath X h n ω, D ω)) =
      gridPairLaw n (P.map (gridPath X h n)) (P.map (X h)) := by
    refine Measure.ext_prod fun {C B} hC hB ↦ ?_
    rw [gridPairLaw, Measure.map_apply (hGm.prodMk hDm) (hC.prod hB), Measure.add_apply,
      Measure.prod_prod, Measure.prod_prod, Measure.restrict_apply hC, Measure.restrict_apply hC,
      Measure.map_apply hGm (hC.inter hFm), Measure.map_apply hGm (hC.inter hTm),
      Measure.map_apply (hXm h) hB, ← measure_inter_add_sdiff _ hF'm]
    congr 1
    · refine Eq.trans (congrArg P ?_) ((hfin C hC B hB).trans (congrArg (P · * _) ?_))
      · ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq]
        tauto
      · ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hlast]
    · have hD0 : ∀ᵐ ω ∂P, X (n * h) ω = ∞ → D ω = 0 := by
        filter_upwards [hmono] with ω hω htop
        have h1 : X (n * h) ω ≤ X (n * h + h) ω := hω le_self_add
        simp only [D]
        rw [tsub_eq_zero_iff_le, htop]
        exact le_top
      by_cases h0 : (0 : ℝ≥0∞) ∈ B
      · rw [Measure.dirac_apply' _ hB, Set.indicator_of_mem h0, Pi.one_apply, mul_one]
        apply measure_congr
        rw [Filter.eventuallyEqSet_iff]
        filter_upwards [hD0] with ω hω
        simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq,
          hlast, not_lt, top_le_iff]
        constructor
        · exact fun hx ↦ ⟨hx.1.1, hx.2⟩
        · exact fun hx ↦ ⟨⟨hx.1, by rw [hω hx.2]; exact h0⟩, hx.2⟩
      · rw [Measure.dirac_apply' _ hB, Set.indicator_of_notMem h0, mul_zero]
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hD0] with ω hω hx
        simp only [Set.mem_sdiff, Set.mem_preimage, Set.mem_prod, Set.mem_ofPred_eq, not_lt,
          top_le_iff] at hx
        exact h0 (hω hx.2 ▸ hx.1.2)
  have hΦ : Measurable fun (p : (ℕ → ℝ≥0∞) × ℝ≥0∞) (k : ℕ) ↦
      if k ≤ n then p.1 k else p.1 n + p.2 := by
    refine measurable_pi_iff.2 fun k ↦ ?_
    by_cases hk : k ≤ n
    · simp only [hk, ite_true]
      exact (measurable_pi_apply k).comp measurable_fst
    · simp only [hk, ite_false]
      exact ((measurable_pi_apply n).comp measurable_fst).add measurable_snd
  rw [← hpair, Measure.map_map hΦ (hGm.prodMk hDm)]
  refine Measure.map_congr ?_
  filter_upwards [hmono] with ω hω
  funext k
  simp only [Function.comp_apply]
  by_cases hk : k ≤ n
  · rw [ite_eq_left hk]
    simp only [gridPath, min_eq_left hk, min_eq_left (hk.trans (Nat.le_succ n))]
  · rw [ite_eq_right hk, hlast]
    have h1 : X (n * h) ω ≤ X (n * h + h) ω := hω le_self_add
    simp only [D, add_tsub_cancel_of_le h1, gridPath, min_eq_right (Nat.succ_le_of_lt (not_le.1 hk))]
    congr 1
    push_cast
    ring

/-- Finitely many nonnegative rationals are multiples of a common `N⁻¹`. -/
private lemma exists_common_denominator (I : Finset ℚ≥0) :
    ∃ N : ℕ, 0 < N ∧ ∀ i ∈ I, ∃ k : ℕ, (i : ℝ≥0) = k * (N : ℝ≥0)⁻¹ := by
  refine ⟨∏ i ∈ I, i.den, Finset.prod_pos fun i _ ↦ i.den_pos, fun i hi ↦ ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun i : ℚ≥0 ↦ i.den) hi
  have hN : 0 < ∏ i ∈ I, i.den := Finset.prod_pos fun i _ ↦ i.den_pos
  have hc0 : (c : ℝ≥0) ≠ 0 := by
    rintro h
    rw [Nat.cast_eq_zero.1 h, mul_zero] at hc
    exact hN.ne' hc
  have hd0 : (i.den : ℝ≥0) ≠ 0 := by exact_mod_cast i.den_ne_zero
  refine ⟨i.num * c, ?_⟩
  rw [hc, NNRat.cast_def]
  push_cast
  field_simp

/-- Two processes whose grid laws satisfy the same recursion and which have the same laws at the
times `N⁻¹` have the same law on the nonnegative rational times. -/
private lemma map_rat_eq_of_map_gridPath_succ {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] {Z : ℝ≥0 → Ω₁ → ℝ≥0∞}
    (hXm : ∀ t, Measurable (X t)) (hZm : ∀ t, Measurable (Z t))
    (hX : ∀ (h : ℝ≥0), 0 < h → ∀ n : ℕ, P.map (gridPath X h (n + 1)) =
      (gridPairLaw n (P.map (gridPath X h n)) (P.map (X h))).map
        fun p k ↦ if k ≤ n then p.1 k else p.1 n + p.2)
    (hZ : ∀ (h : ℝ≥0), 0 < h → ∀ n : ℕ, P₁.map (gridPath Z h (n + 1)) =
      (gridPairLaw n (P₁.map (gridPath Z h n)) (P₁.map (Z h))).map
        fun p k ↦ if k ≤ n then p.1 k else p.1 n + p.2)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hZ0 : ∀ᵐ ω ∂P₁, Z 0 ω = 0)
    (hlaw : ∀ N : ℕ, 0 < N → P₁.map (Z (N : ℝ≥0)⁻¹) = P.map (X (N : ℝ≥0)⁻¹)) :
    P.map (fun ω (r : ℚ≥0) ↦ X r ω) = P₁.map (fun ω (r : ℚ≥0) ↦ Z r ω) := by
  have hgrid (N : ℕ) (hN : 0 < N) (n : ℕ) :
      P.map (gridPath X (N : ℝ≥0)⁻¹ n) = P₁.map (gridPath Z (N : ℝ≥0)⁻¹ n) := by
    have hh : (0 : ℝ≥0) < (N : ℝ≥0)⁻¹ := inv_pos.2 (by exact_mod_cast hN)
    induction n with
    | zero =>
      have h1 : gridPath X (N : ℝ≥0)⁻¹ 0 =ᵐ[P] fun _ _ ↦ 0 := by
        filter_upwards [hX0] with ω hω
        exact funext fun k ↦ by simp [gridPath, hω]
      have h2 : gridPath Z (N : ℝ≥0)⁻¹ 0 =ᵐ[P₁] fun _ _ ↦ 0 := by
        filter_upwards [hZ0] with ω hω
        exact funext fun k ↦ by simp [gridPath, hω]
      rw [Measure.map_congr h1, Measure.map_congr h2]
      simp
    | succ n ih => rw [hX _ hh, hZ _ hh, ih, hlaw N hN]
  have hXr : Measurable fun ω (r : ℚ≥0) ↦ X r ω := measurable_pi_iff.2 fun r ↦ hXm r
  have hZr : Measurable fun ω (r : ℚ≥0) ↦ Z r ω := measurable_pi_iff.2 fun r ↦ hZm r
  have hfin (I : Finset ℚ≥0) : P.map (fun ω ↦ I.restrict fun r : ℚ≥0 ↦ X r ω) =
      P₁.map fun ω ↦ I.restrict fun r : ℚ≥0 ↦ Z r ω := by
    obtain ⟨N, hN, hk⟩ := exists_common_denominator I
    choose! k hk using hk
    let g : (ℕ → ℝ≥0∞) → I → ℝ≥0∞ := fun x i ↦ x (k i)
    have hg : Measurable g := measurable_pi_iff.2 fun i ↦ measurable_pi_apply _
    have hle (i : I) : k i ≤ I.sup k := Finset.le_sup i.2
    have h1 : (fun ω ↦ I.restrict fun r : ℚ≥0 ↦ X r ω) = g ∘ gridPath X (N : ℝ≥0)⁻¹ (I.sup k) := by
      funext ω i
      simp only [Finset.restrict, g, Function.comp_apply, gridPath, min_eq_left (hle i), hk i i.2]
    have h2 : (fun ω ↦ I.restrict fun r : ℚ≥0 ↦ Z r ω) = g ∘ gridPath Z (N : ℝ≥0)⁻¹ (I.sup k) := by
      funext ω i
      simp only [Finset.restrict, g, Function.comp_apply, gridPath, min_eq_left (hle i), hk i i.2]
    rw [h1, h2, ← Measure.map_map hg (measurable_gridPath hXm _ _),
      ← Measure.map_map hg (measurable_gridPath hZm _ _), hgrid N hN]
  have h1 := isProjectiveLimit_map (P := P) (X := fun (r : ℚ≥0) ω ↦ X r ω) hXr.aemeasurable
  have h2 := isProjectiveLimit_map (P := P₁) (X := fun (r : ℚ≥0) ω ↦ Z r ω) hZr.aemeasurable
  simp only [← hfin] at h2
  have (I : Finset ℚ≥0) : IsFiniteMeasure (P.map fun ω ↦ I.restrict fun r : ℚ≥0 ↦ X r ω) := inferInstance
  exact h1.unique h2

end GridLaws

section RationalRegularization

/-- The regularization `t ↦ inf {v r ; r > t}` of a function `v` on the nonnegative rationals. -/
private noncomputable def ratRightInf (v : ℚ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  ⨅ r : {r : ℚ≥0 // t < (r : ℝ≥0)}, v r

private lemma measurable_ratRightInf : Measurable ratRightInf :=
  measurable_pi_iff.2 fun _ ↦ Measurable.iInf fun r ↦ measurable_pi_apply r.1

variable {v : ℚ≥0 → ℝ}

private lemma ratRightInf_le (hv : Monotone v) {t : ℝ≥0} {r : ℚ≥0} (hr : t < r) :
    ratRightInf v t ≤ v r :=
  ciInf_le (f := fun r : {r : ℚ≥0 // t < (r : ℝ≥0)} ↦ v r)
    ⟨v 0, by rintro _ ⟨r, rfl⟩; exact hv zero_le⟩ ⟨r, hr⟩

private lemma exists_lt_of_ratRightInf_lt {t : ℝ≥0} {a : ℝ} (h : ratRightInf v t < a) :
    ∃ r : ℚ≥0, t < r ∧ v r < a := by
  obtain ⟨q, hq, -⟩ := exists_nnrat_btwn (lt_add_one t)
  have : Nonempty {r : ℚ≥0 // t < (r : ℝ≥0)} := ⟨⟨q, hq⟩⟩
  obtain ⟨r, hr⟩ := exists_lt_of_ciInf_lt h
  exact ⟨r.1, r.2, hr⟩

private lemma monotone_ratRightInf (hv : Monotone v) : Monotone (ratRightInf v) := by
  intro s t hst
  refine le_of_forall_gt fun a ha ↦ ?_
  obtain ⟨r, hr, hra⟩ := exists_lt_of_ratRightInf_lt ha
  exact (ratRightInf_le hv (hst.trans_lt hr)).trans_lt hra

private lemma isRightContinuous_ratRightInf (hv : Monotone v) : IsRightContinuous (ratRightInf v) := by
  intro t
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact ha.trans_le (monotone_ratRightInf hv (le_of_lt hs))
  · obtain ⟨r, hr, hra⟩ := exists_lt_of_ratRightInf_lt ha
    filter_upwards [Ioo_mem_nhdsGT hr] with s hs
    exact (ratRightInf_le hv hs.2).trans_lt hra

private lemma tendsto_ratRightInf (hv : Monotone v) (t : ℝ≥0) :
    Tendsto v (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (𝓝 (ratRightInf v t)) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [preimage_mem_comap self_mem_nhdsWithin] with s hs
    exact ha.trans_le (ratRightInf_le hv hs)
  · obtain ⟨r, hr, hra⟩ := exists_lt_of_ratRightInf_lt ha
    filter_upwards [preimage_mem_comap (Ioo_mem_nhdsGT hr)] with s hs
    have hsr : s ≤ r := NNRat.cast_le.1 (le_of_lt hs.2)
    exact (hv hsr).trans_lt hra

private lemma ratRightInf_restrict {x : ℝ≥0 → ℝ} (hx : Monotone x) (hr : IsRightContinuous x) :
    ratRightInf (fun q : ℚ≥0 ↦ x q) = x := by
  funext t
  have := neBot_comap_nnratCast_nhdsGT t
  exact tendsto_nhds_unique (tendsto_ratRightInf (fun a b h ↦ hx (by exact_mod_cast h)) t)
    ((hr t).tendsto.comp tendsto_comap)

/-- A right-continuous path that is, at the rational times, the function `v` killed at `z`, is at
all times the regularization of `v` killed at `z`. -/
private lemma eq_killed_ratRightInf (hv : Monotone v) {x : ℝ≥0 → ℝ≥0∞} (hx : IsRightContinuous x)
    {z : ℝ≥0∞}
    (h : ∀ r : ℚ≥0, x r = if ((r : ℝ≥0) : ℝ≥0∞) < z then ENNReal.ofReal (v r) else ∞) (t : ℝ≥0) :
    ((t : ℝ≥0∞) < z → x t = ENNReal.ofReal (ratRightInf v t)) ∧ (z ≤ t → x t = ∞) := by
  have := neBot_comap_nnratCast_nhdsGT t
  have hlim : Tendsto (fun r : ℚ≥0 ↦ x r) (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (𝓝 (x t)) :=
    (hx t).tendsto.comp tendsto_comap
  constructor
  · intro ht
    obtain ⟨b, htb, hbz⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht
    refine tendsto_nhds_unique hlim
      (((ENNReal.continuous_ofReal.tendsto _).comp (tendsto_ratRightInf hv t)).congr' ?_)
    filter_upwards [preimage_mem_comap (Ioo_mem_nhdsGT (ENNReal.coe_lt_coe.1 htb))] with r hr
    rw [h r, ite_eq_left ((ENNReal.coe_lt_coe.2 hr.2).trans hbz)]
    rfl
  · intro ht
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [preimage_mem_comap self_mem_nhdsWithin] with r hr
    rw [h r, ite_eq_right (not_lt.2 (ht.trans (ENNReal.coe_le_coe.2 (le_of_lt hr))))]

end RationalRegularization

section Characterization

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ≥0∞}

/-- A right-continuous process whose law on the rational times is that of a killed subordinator is
an extended subordinator on an extension of the probability space. -/
private lemma exists_extension_isExtendedSubordinator (hXm : ∀ t, Measurable (X t))
    (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    {Ω₁ : Type} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {Z : ℝ≥0 → Ω₁ → ℝ≥0∞} {W : ℝ≥0 → Ω₁ → ℝ} {ζ : Ω₁ → ℝ≥0∞} {q : ℝ≥0}
    (hWm : ∀ t, Measurable (W t)) (hζm : Measurable ζ) (hZ : IsKilledSubordinator Z W ζ q P₁)
    (hlaw : P.map (fun ω (r : ℚ≥0) ↦ X r ω) = P₁.map (fun ω (r : ℚ≥0) ↦ Z r ω)) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω), IsProbabilityMeasure P' ∧
      MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsExtendedSubordinator (fun t ω ↦ X t (π ω)) P' := by
  let f : (ℚ≥0 → ℝ) × ℝ≥0∞ → ℚ≥0 → ℝ≥0∞ := fun p r ↦
    if ((r : ℝ≥0) : ℝ≥0∞) < p.2 then ENNReal.ofReal (p.1 r) else ∞
  have hf : Measurable f := measurable_pi_iff.2 fun r ↦
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      (ENNReal.measurable_ofReal.comp ((measurable_pi_apply r).comp measurable_fst)) measurable_const
  let η : Ω₁ → (ℚ≥0 → ℝ) × ℝ≥0∞ := fun ω ↦ (fun r ↦ W r ω, ζ ω)
  have hWr : Measurable fun ω (r : ℚ≥0) ↦ W r ω := measurable_pi_iff.2 fun r ↦ hWm r
  have hη : Measurable η := hWr.prodMk hζm
  have hXr : Measurable fun ω (r : ℚ≥0) ↦ X r ω := measurable_pi_iff.2 fun r ↦ hXm r
  have hident : IdentDistrib (fun ω (r : ℚ≥0) ↦ X r ω) (f ∘ η) P P₁ := by
    refine ⟨hXr.aemeasurable, (hf.comp hη).aemeasurable, hlaw.trans (Measure.map_congr ?_)⟩
    filter_upwards [hZ.ae_eq] with ω hω
    funext r
    by_cases hr : ((r : ℝ≥0) : ℝ≥0∞) < ζ ω
    · simp only [(hω r).1 hr, Function.comp_apply, f, η, ite_eq_left hr]
    · simp only [(hω r).2 (not_lt.1 hr), Function.comp_apply, f, η, ite_eq_right hr]
  obtain ⟨Ω', m', P', π, η', hP', hπ, hsurj, hη', hηid, hXη⟩ :=
    Kallenberg.Internal.Conditioning.exists_extension_eq_comp hXr hη hf hident
  let Y : ℝ≥0 → Ω' → ℝ := fun t ω ↦ ratRightInf (η' ω).1 t
  have hR : Measurable fun p : (ℚ≥0 → ℝ) × ℝ≥0∞ ↦ (p.2, ratRightInf p.1) :=
    measurable_snd.prodMk (measurable_ratRightInf.comp measurable_fst)
  have hYpath : Measurable fun ω t ↦ Y t ω :=
    measurable_ratRightInf.comp (measurable_fst.comp hη')
  have hYm (t : ℝ≥0) : Measurable (Y t) := (measurable_pi_apply t).comp hYpath
  have hζ' : Measurable fun ω ↦ (η' ω).2 := measurable_snd.comp hη'
  have hWpath : Measurable fun ω t ↦ W t ω := measurable_pi_iff.2 hWm
  have hjoint : IdentDistrib (fun ω ↦ ((η' ω).2, fun t ↦ Y t ω)) (fun ω ↦ (ζ ω, fun t ↦ W t ω)) P' P₁ := by
    refine (hηid.comp hR).trans (IdentDistrib.of_ae_eq (hR.comp hη).aemeasurable ?_)
    filter_upwards [hZ.ae_monotone, hZ.ae_isRightContinuous] with ω h1 h2
    simp only [Function.comp_apply, η, ratRightInf_restrict h1 h2]
  have hζid : IdentDistrib (fun ω ↦ (η' ω).2) ζ P' P₁ := hjoint.comp measurable_fst
  have hYid : IdentDistrib (fun ω t ↦ Y t ω) (fun ω t ↦ W t ω) P' P₁ := hjoint.comp measurable_snd
  have hmono : ∀ᵐ ω ∂P', Monotone (η' ω).1 := by
    have hset : MeasurableSet {p : (ℚ≥0 → ℝ) × ℝ≥0∞ | Monotone p.1} := by
      simp only [Monotone, Set.ofPred_forall]
      refine .iInter fun a ↦ .iInter fun b ↦ .iInter fun _ ↦ measurableSet_le ?_ ?_
      · exact (measurable_pi_apply a).comp measurable_fst
      · exact (measurable_pi_apply b).comp measurable_fst
    refine hηid.symm.ae_snd (p := fun p ↦ Monotone p.1) hset ?_
    filter_upwards [hZ.ae_monotone] with ω hω a b hab
    exact hω (by exact_mod_cast hab)
  refine ⟨Ω', m', P', π, hP', hπ, hsurj, Y, fun ω ↦ (η' ω).2, q, ?_⟩
  refine ⟨isSubordinator_of_identDistrib hYm hWm hZ.isSubordinator hYid, ?_, ?_,
    hζ'.aemeasurable, fun t ↦ ?_, ?_, ?_⟩
  · filter_upwards [hmono] with ω hω using monotone_ratRightInf hω
  · filter_upwards [hmono] with ω hω using isRightContinuous_ratRightInf hω
  · rw [← hZ.measure_lt t]
    exact hζid.measure_mem_eq (measurableSet_Ioi (a := (t : ℝ≥0∞)))
  · rw [indepFun_iff_map_prod_eq_prod_map_map hζ'.aemeasurable hYpath.aemeasurable, hjoint.map_eq,
      hζid.map_eq, hYid.map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hζm.aemeasurable hWpath.aemeasurable).1 hZ.indepFun
  · filter_upwards [hmono, hXη, hπ.quasiMeasurePreserving.ae hright] with ω h1 h2 h3
    exact eq_killed_ratRightInf h1 h3 fun r ↦ congrFun h2 r

/-- [kallenberg2021], Lemma 16.13: let `X` be a process in `[0, ∞]`, almost surely non-decreasing
and right-continuous, with `X_0 = 0`, and let `𝓕` be its induced filtration, not completed. The
conditional law of `X_{s + t} - X_s` given `𝓕 s` is the law of `X_t`, almost surely on `{X_s < ∞}`,
for all `s, t > 0`, iff `X` is an extended subordinator. The subordinator and the killing time are
on an extension of the probability space, and the killing rate can be `0`. The difference `∞ - x` is
`∞` for finite `x`. -/
theorem condExp_indicator_sub_eq_iff_exists_isExtendedSubordinator (hXm : ∀ t, Measurable (X t))
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω) (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) :
    (∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B}) ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω), IsProbabilityMeasure P' ∧
        MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsExtendedSubordinator (fun t ω ↦ X t (π ω)) P' := by
  constructor
  · intro hC
    obtain ⟨Ω₁, m₁, P₁, W, ζ, Z, q, hP₁, hWm, hζm, hZm, hZ, hlaw⟩ :=
      exists_killed_subordinator_model hXm hmono hright hzero hC
    have hZmono : ∀ᵐ ω ∂P₁, Monotone fun t ↦ Z t ω := by
      filter_upwards [hZ.ae_monotone, hZ.ae_eq] with ω h1 h2 s t hst
      change Z s ω ≤ Z t ω
      rcases lt_or_ge (t : ℝ≥0∞) (ζ ω) with ht | ht
      · rw [(h2 t).1 ht, (h2 s).1 ((ENNReal.coe_le_coe.2 hst).trans_lt ht)]
        exact ENNReal.ofReal_le_ofReal (h1 hst)
      · rw [(h2 t).2 ht]
        exact le_top
    have hZzero : ∀ᵐ ω ∂P₁, Z 0 ω = 0 := by
      have hpos : ∀ᵐ ω ∂P₁, ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := by
        refine (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hζm)).2 ?_
        rw [hZ.measure_lt 0]
        simp
      filter_upwards [hZ.ae_eq, hpos, hZ.isSubordinator.zero] with ω h1 h2 h3
      rw [(h1 0).1 h2, h3, ENNReal.ofReal_zero]
    refine exists_extension_isExtendedSubordinator hXm hright hWm hζm hZ
      (map_rat_eq_of_map_gridPath_succ hXm hZm (fun h hh n ↦ ?_) (fun h hh n ↦ ?_) hzero hZzero hlaw)
    · exact map_gridPath_succ hXm hmono hzero (fun s t hs ht B hB A hA ↦
        measure_inter_sub_mem_eq_mul_of_condExp hXm hC hs ht hB hA) hh n
    · exact map_gridPath_succ hZm hZmono hZzero (fun s t _ _ B hB A hA ↦
        measure_inter_sub_mem_of_isExtendedSubordinator hZm ⟨W, ζ, q, hZ⟩ hB hA) hh n
  · rintro ⟨Ω', m', P', π, hP', hπ, -, hX'⟩ s t hs ht B hB
    exact condExp_of_isExtendedSubordinator_extension hXm hπ hX' hs ht hB

end Characterization

end Kallenberg.Internal.LevyProcesses
