/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Martingale.OptionalSampling
public import Kallenberg.Markov.StrongMarkov
public import Kallenberg.Internal.Feller.GoodPath
public import Kallenberg.Internal.LevyProcesses.TruncatedVariance

/-! # Convergence of sums of independent centered jumps at fixed times

Let `ξ_s`, `s ∈ D`, be independent random vectors, for a countable set `D` of times.

* `exists_isCadlag_tendsto_iSup_sum_step`: if the truncated variances and the probabilities
  `P(|ξ_s| > 1)` have a finite sum up to every time, the sums of the centered jumps over an
  increasing sequence of finite sets of sites converge locally uniformly to a càdlàg process. The
  proof uses Doob's maximal inequality.
* `tendstoInMeasure_sum_step`: the limit does not depend on the sequence of finite sets. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LevyProcesses

section Truncation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- A downward-closed subset of `Fin c` is the set of elements below its cardinal. -/
private lemma fin_downward_closed_eq_filter_lt {c : ℕ} {T : Finset (Fin c)}
    (hdown : ∀ i j : Fin c, i ≤ j → j ∈ T → i ∈ T) :
    T = Finset.univ.filter (fun j : Fin c => (j : ℕ) < T.card) := by
  classical
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hj
    have hsub : Finset.univ.filter (fun i : Fin c => i < j) ⊂ T := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun i hi => ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact hdown i j hi.le hj
      · intro heq
        have hjmem : j ∈ T := hj
        rw [← heq] at hjmem
        simp at hjmem
    have hcard := Finset.card_lt_card hsub
    have hI : (Finset.univ.filter (fun i : Fin c => i < j)).card = j.val := by
      rw [← Fin.card_Iio j]
      congr 1
      ext i
      simp [Finset.mem_Iio]
    omega
  · intro hj
    by_contra hnot
    have hsub : T ⊆ Finset.univ.filter (fun i : Fin c => i < j) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hle
      exact hnot (hdown j i (le_of_not_gt hle) hi)
    have hcard := Finset.card_le_card hsub
    have hI : (Finset.univ.filter (fun i : Fin c => i < j)).card = j.val := by
      rw [← Fin.card_Iio j]
      congr 1
      ext i
      simp [Finset.mem_Iio]
    omega

/-- Summing over the elements of `Fin c` below `k` equals a sum over `Finset.range k`. -/
private lemma sum_fin_filter_lt_eq_sum_range {c k : ℕ} (hk : k ≤ c) {M : Type*} [AddCommMonoid M]
    (g : Fin c → M) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin c => (j : ℕ) < k), g j =
      ∑ j ∈ Finset.range k, if h : j < c then g ⟨j, h⟩ else 0 := by
  classical
  have hleft : ∑ j ∈ Finset.univ.filter (fun j : Fin c => (j : ℕ) < k), g j =
      ∑ j : Fin k, g ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := by
    refine Finset.sum_bij (fun j hj => (⟨j.1, (Finset.mem_filter.1 hj).2⟩ : Fin k))
      ?_ ?_ ?_ ?_
    · intro j hj
      simp
    · intro a ha b hb h
      have hv : a.1 = b.1 := congrArg (fun x : Fin k => x.1) h
      exact Fin.ext hv
    · intro m hm
      refine ⟨⟨m.1, lt_of_lt_of_le m.2 hk⟩, ?_, ?_⟩
      · simp [m.2]
      · exact Fin.ext rfl
    · intro j hj
      congr 1
  rw [hleft]
  have hright := Fin.sum_univ_eq_sum_range
    (fun j : ℕ => if h : j < c then g ⟨j, h⟩ else 0) k
  rw [← hright]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hjc : (j : ℕ) < c := lt_of_lt_of_le j.2 hk
  simp [hjc]

/-- Extending a finite independent family by constant zeros preserves independence. -/
private lemma iIndepFun_padFin {c : ℕ} {f : Fin c → Ω → ℝ} (hf : iIndepFun f P) :
    iIndepFun (fun k : ℕ => fun ω : Ω => if h : k < c then f ⟨k, h⟩ ω else (0 : ℝ)) P := by
  classical
  let g : ℕ → Ω → ℝ := fun k ω => if h : k < c then f ⟨k, h⟩ ω else (0 : ℝ)
  change iIndepFun g P
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s hS
  by_cases hfail : ∃ k ∈ S, c ≤ k ∧ (0 : ℝ) ∉ s k
  · obtain ⟨k, hkS, hkc, hk0⟩ := hfail
    have hkfalse : ¬ k < c := not_lt_of_ge hkc
    have heqk : g k ⁻¹' s k = ∅ := by
      ext ω
      simp [g, hkfalse, hk0]
    have hempty : (⋂ i ∈ S, g i ⁻¹' s i) = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro ω hω
      have hmem := (Set.mem_iInter₂.1 hω) k hkS
      simp [heqk] at hmem
    have hprod0 : (∏ i ∈ S, P (g i ⁻¹' s i)) = 0 := by
      refine Finset.prod_eq_zero hkS ?_
      rw [heqk, measure_empty]
    rw [hempty, hprod0]
    simp
  · push Not at hfail
    let T : Finset (Fin c) := Finset.univ.filter (fun j : Fin c => (j : ℕ) ∈ S)
    have hTmeas : ∀ j ∈ T, MeasurableSet (s j.1) := by
      intro j hj
      exact hS j.1 (Finset.mem_filter.1 hj).2
    have hinter := hf.measure_inter_preimage_eq_mul T (sets := fun j : Fin c => s j.1) hTmeas
    have hset : (⋂ i ∈ S, g i ⁻¹' s i) = ⋂ j ∈ T, f j ⁻¹' s j.1 := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro hω j hj
        have hjS : (j : ℕ) ∈ S := (Finset.mem_filter.1 hj).2
        have := hω j.1 hjS
        simpa [g, j.2] using this
      · intro hω i hiS
        by_cases hic : i < c
        · have hjT : (⟨i, hic⟩ : Fin c) ∈ T := by simp [T, hiS]
          have := hω ⟨i, hic⟩ hjT
          simpa [g, hic] using this
        · have hz : (0 : ℝ) ∈ s i := hfail i hiS (le_of_not_gt hic)
          simp [g, hic, hz]
    have hprod : (∏ i ∈ S, P (g i ⁻¹' s i)) = ∏ j ∈ T, P (f j ⁻¹' s j.1) := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun i => i < c) (f := fun i => P (g i ⁻¹' s i))]
      have h1 : (∏ i ∈ S.filter (fun i => i < c), P (g i ⁻¹' s i)) =
          ∏ j ∈ T, P (f j ⁻¹' s j.1) := by
        refine Finset.prod_bij (fun i hi => (⟨i, (Finset.mem_filter.1 hi).2⟩ : Fin c))
          ?_ ?_ ?_ ?_
        · intro i hi
          have hiS : i ∈ S := (Finset.mem_filter.1 hi).1
          simp [T, hiS]
        · intro i₁ hi₁ i₂ hi₂ h
          exact congrArg Fin.val h
        · intro j hj
          have hjS : (j : ℕ) ∈ S := (Finset.mem_filter.1 hj).2
          refine ⟨j.1, Finset.mem_filter.2 ⟨hjS, j.2⟩, ?_⟩
          exact Fin.ext rfl
        · intro i hi
          simp [g, (Finset.mem_filter.1 hi).2]
      have h2 : (∏ i ∈ S.filter (fun i => ¬ i < c), P (g i ⁻¹' s i)) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hiS : i ∈ S := (Finset.mem_filter.1 hi).1
        have hnic : ¬ i < c := (Finset.mem_filter.1 hi).2
        have hz : (0 : ℝ) ∈ s i := hfail i hiS (le_of_not_gt hnic)
        have : g i ⁻¹' s i = Set.univ := by
          ext ω; simp [g, hnic, hz]
        rw [this, measure_univ]
      rw [h1, h2, mul_one]
    rw [hset, hinter, hprod]

end Truncation

section Tightness

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- Doob's inequality and orthogonality of centered independent variables bound the squared
expected supremum of the partial sums. -/
private lemma lintegral_sq_iSup_partialSums_le {b : ℕ → Ω → ℝ}
    (hb_meas : ∀ k, Measurable (b k)) (hb_ind : iIndepFun b P)
    (hb_L1 : ∀ k, Integrable (b k) P) (hb_L2 : ∀ k, MemLp (b k) 2 P)
    (hb_mean : ∀ k, ∫ ω, b k ω ∂P = 0) (N : ℕ) (hN : 0 < N) :
    ∫⁻ ω, (⨆ n : ℕ, ⨆ (_ : n ≤ N - 1),
      ‖∑ k ∈ Finset.range (n + 1), b k ω‖ₑ) ^ 2 ∂P
      ≤ 4 * ∑ k ∈ Finset.range N, ∫⁻ ω, ‖b k ω‖ₑ ^ 2 ∂P := by
  let M : ℕ → Ω → ℝ := fun n ω => ∑ k ∈ Finset.range (n + 1), b k ω
  have hM_meas : ∀ n, Measurable (M n) := fun n =>
    Finset.measurable_sum _ fun k _ => hb_meas k
  have hM_mart : Martingale M (Filtration.natural b (fun n => (hb_meas n).stronglyMeasurable)) P :=
    Kallenberg.Internal.LimitTheorems.martingale_partialSums hb_meas hb_ind hb_L1 hb_mean
  have hdoob := Kallenberg.Internal.Martingale.eLpNorm_iSup_enorm_le hM_mart
    (p := 2) (q := 2) (by norm_num) (by norm_num) (by norm_num) (N - 1)
  have hdoob' : eLpNorm (fun ω => ⨆ n : ℕ, ⨆ (_ : n ≤ N - 1), ‖M n ω‖ₑ) 2 P ≤
      2 * eLpNorm (M (N - 1)) 2 P := by
    simpa using hdoob
  have hmeas_sup : AEStronglyMeasurable
      (fun ω => ⨆ n : ℕ, ⨆ (_ : n ≤ N - 1), ‖M n ω‖ₑ) P := by
    refine Measurable.aestronglyMeasurable ?_
    exact Measurable.iSup fun n => Measurable.iSup_Prop _ ((hM_meas n).enorm)
  have hsq := ENNReal.rpow_le_rpow hdoob' (by norm_num : (0 : ℝ) ≤ 2)
  have hLHS : eLpNorm (fun ω => ⨆ n : ℕ, ⨆ (_ : n ≤ N - 1), ‖M n ω‖ₑ) 2 P ^ (2 : ℝ) =
      ∫⁻ ω, (⨆ n : ℕ, ⨆ (_ : n ≤ N - 1), ‖M n ω‖ₑ) ^ 2 ∂P := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := P)
      (f := fun ω => ⨆ n : ℕ, ⨆ (_ : n ≤ N - 1), ‖M n ω‖ₑ) (p := 2) (by norm_num) hmeas_sup
    simpa [enorm_eq_self] using h
  have hRHS : (2 * eLpNorm (M (N - 1)) 2 P) ^ (2 : ℝ) =
      4 * ∫⁻ ω, ‖M (N - 1) ω‖ₑ ^ 2 ∂P := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := M (N - 1)) (p := 2) (by norm_num)
      (hM_meas (N - 1)).aestronglyMeasurable
    have h' : eLpNorm (M (N - 1)) 2 P ^ (2 : ℝ) =
        ∫⁻ ω, ‖M (N - 1) ω‖ₑ ^ 2 ∂P := by
      simpa [ENNReal.rpow_natCast] using h
    rw [h']
    norm_num
  have hmeanM : ∫ ω, M (N - 1) ω ∂P = 0 := by
    dsimp [M]
    rw [integral_finsetSum _ (fun k _ => hb_L1 k)]
    exact Finset.sum_eq_zero fun k _ => hb_mean k
  have hvarM : evariance (M (N - 1)) P = ∫⁻ ω, ‖M (N - 1) ω‖ₑ ^ 2 ∂P := by
    rw [evariance, hmeanM]
    simp
  have hvar_sum : evariance (M (N - 1)) P =
      ∑ k ∈ Finset.range N, evariance (b k) P := by
    have hMNeq : M (N - 1) = fun ω => ∑ k ∈ Finset.range N, b k ω := by
      funext ω
      dsimp [M]
      rw [Nat.sub_add_cancel hN]
    rw [hMNeq]
    exact Kallenberg.Internal.LimitTheorems.evariance_finsetSum hb_ind hb_L2 (Finset.range N)
  have hvar_b (k : ℕ) : evariance (b k) P = ∫⁻ ω, ‖b k ω‖ₑ ^ 2 ∂P := by
    rw [evariance, hb_mean k]
    simp
  have hRHS_sum : ∫⁻ ω, ‖M (N - 1) ω‖ₑ ^ 2 ∂P =
      ∑ k ∈ Finset.range N, ∫⁻ ω, ‖b k ω‖ₑ ^ 2 ∂P := by
    rw [← hvarM, hvar_sum]
    exact Finset.sum_congr rfl fun k _ => hvar_b k
  calc ∫⁻ ω, (⨆ n : ℕ, ⨆ (_ : n ≤ N - 1),
        ‖∑ k ∈ Finset.range (n + 1), b k ω‖ₑ) ^ 2 ∂P
      = ∫⁻ ω, (⨆ n : ℕ, ⨆ (_ : n ≤ N - 1), ‖M n ω‖ₑ) ^ 2 ∂P := by
        simp [M]
    _ = eLpNorm (fun ω => ⨆ n : ℕ, ⨆ (_ : n ≤ N - 1), ‖M n ω‖ₑ) 2 P ^ (2 : ℝ) := hLHS.symm
    _ ≤ (2 * eLpNorm (M (N - 1)) 2 P) ^ (2 : ℝ) := hsq
    _ = 4 * ∫⁻ ω, ‖M (N - 1) ω‖ₑ ^ 2 ∂P := hRHS
    _ = 4 * ∑ k ∈ Finset.range N, ∫⁻ ω, ‖b k ω‖ₑ ^ 2 ∂P := by rw [hRHS_sum]

/-- Coordinatewise Doob bound for the supremum of a finite step sum of independent centered
variables. -/
private theorem lintegral_sq_iSup_step_coord_le {D : Set ℝ≥0}
    {a : D → Ω → EuclideanSpace ℝ (Fin d)}
    (ha_meas : ∀ s, Measurable (a s)) (ha_bound : ∀ s ω, ‖a s ω‖ ≤ 2)
    (ha_ind : iIndepFun a P) (ha_mean : ∀ s, ∫ ω, a s ω ∂P = 0)
    (F : Finset D) (t : ℝ≥0) (i : Fin d) :
    ∫⁻ ω, (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
      ‖(∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) i‖ₑ) ^ 2 ∂P
      ≤ 4 * ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ t),
          ∫⁻ ω, ‖(a s ω) i‖ₑ ^ 2 ∂P := by
  classical
  let Ft := F.filter (fun s : D => (s : ℝ≥0) ≤ t)
  have hcoord_meas (s : D) : Measurable fun ω : Ω => (a s ω) i :=
    (show Continuous fun x : EuclideanSpace ℝ (Fin d) => x i from by fun_prop).measurable.comp
      (ha_meas s)
  have hcoord_bound (s : D) (ω : Ω) : ‖(a s ω) i‖ ≤ 2 := by
    rw [Real.norm_eq_abs]
    exact (abs_coord_le_norm (a s ω) i).trans (ha_bound s ω)
  have hcoord_integral (s : D) : Integrable (fun ω : Ω => (a s ω) i) P :=
    Integrable.of_bound (hcoord_meas s).aestronglyMeasurable 2
      (Eventually.of_forall fun ω => hcoord_bound s ω)
  have hcoord_mean (s : D) : ∫ ω : Ω, (a s ω) i ∂P = 0 := by
    have hint : Integrable (a s) P :=
      Integrable.of_bound (ha_meas s).aestronglyMeasurable 2
        (Eventually.of_forall fun ω => ha_bound s ω)
    have h1 := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i) hint
    have h2 : (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ω, a s ω ∂P) = 0 := by
      rw [ha_mean s]
      simp
    simpa [EuclideanSpace.coe_proj] using h1.trans h2
  by_cases hc0 : Ft.card = 0
  · have hFt_empty : Ft = ∅ := Finset.card_eq_zero.mp hc0
    have hsumzero : ∀ u : ℝ≥0, u ≤ t →
        F.filter (fun s : D => (s : ℝ≥0) ≤ u) = ∅ := by
      intro u hu
      apply Finset.eq_empty_iff_forall_notMem.2
      intro s hs
      have h1 := Finset.mem_filter.1 hs
      have h2 : s ∈ Ft := Finset.mem_filter.2 ⟨h1.1, h1.2.trans hu⟩
      rw [hFt_empty] at h2
      exact Finset.notMem_empty s h2
    have hfun : (fun ω : Ω => (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
        ‖(∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) i‖ₑ)) = fun _ => 0 := by
      funext ω
      refine le_antisymm ?_ bot_le
      refine iSup_le fun u => iSup_le fun hu => ?_
      simp [hsumzero u hu]
    have hfun2 : (fun ω : Ω => (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
        ‖(∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) i‖ₑ) ^ 2) = fun _ => 0 := by
      funext ω
      have h0 : (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
          ‖(∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) i‖ₑ) = 0 := congrFun hfun ω
      rw [h0]
      simp
    rw [hfun2]
    simp
  · have hcpos : 0 < Ft.card := Nat.pos_of_ne_zero hc0
    let c := Ft.card
    let τ : Fin c ↪o D := Ft.orderEmbOfFin rfl
    have hτ_range : Set.range τ = (Ft : Set D) := by
      simp [τ, c]
    let b : ℕ → Ω → ℝ := fun k ω =>
      if h : k < c then (a (τ ⟨k, h⟩) ω) i else (0 : ℝ)
    have hb_meas : ∀ k, Measurable (b k) := by
      intro k
      by_cases hk : k < c
      · simp only [b, hk, ↓reduceDIte]
        exact hcoord_meas (τ ⟨k, hk⟩)
      · simp only [b, hk, ↓reduceDIte]
        exact measurable_const
    let f0 : Fin c → Ω → ℝ := fun j ω => (a (τ j) ω) i
    have hf0_ind : iIndepFun f0 P := by
      have h1 : iIndepFun (fun j : Fin c => fun ω : Ω => a (τ j) ω) P :=
        ha_ind.precomp τ.injective
      refine h1.comp (fun _ (x : EuclideanSpace ℝ (Fin d)) => x i) ?_
      intro j
      exact (show Continuous fun x : EuclideanSpace ℝ (Fin d) => x i from by fun_prop).measurable
    have hb_ind : iIndepFun b P := by
      simpa [b, f0] using iIndepFun_padFin hf0_ind
    have hb_L1 : ∀ k, Integrable (b k) P := by
      intro k
      by_cases hk : k < c
      · simp only [b, hk, ↓reduceDIte]
        exact Integrable.of_bound (hcoord_meas _).aestronglyMeasurable 2
          (Eventually.of_forall fun ω => hcoord_bound _ ω)
      · simp only [b, hk, ↓reduceDIte]
        exact integrable_const 0
    have hb_L2 : ∀ k, MemLp (b k) 2 P := by
      intro k
      by_cases hk : k < c
      · simp only [b, hk, ↓reduceDIte]
        exact MemLp.of_bound (hcoord_meas _).aestronglyMeasurable 2
          (Eventually.of_forall fun ω => hcoord_bound _ ω)
      · simp only [b, hk, ↓reduceDIte]
        exact memLp_const 0
    have hb_mean : ∀ k, ∫ ω : Ω, b k ω ∂P = 0 := by
      intro k
      by_cases hk : k < c
      · simp only [b, hk, ↓reduceDIte]
        exact hcoord_mean (τ ⟨k, hk⟩)
      · simp only [b, hk, ↓reduceDIte]
        simp
    have hdoob := lintegral_sq_iSup_partialSums_le (P := P) hb_meas hb_ind hb_L1 hb_L2 hb_mean c hcpos
    -- pointwise identification of the two suprema
    have hprefix (u : ℝ≥0) (hu : u ≤ t) (ω : Ω) :
        (∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) i =
          ∑ k ∈ Finset.range
            (Finset.univ.filter (fun j : Fin c => (τ j : ℝ≥0) ≤ u)).card, b k ω := by
      have hF_eq : F.filter (fun s : D => (s : ℝ≥0) ≤ u) =
          Ft.filter (fun s : D => (s : ℝ≥0) ≤ u) := by
        ext s
        simp only [Ft, Finset.mem_filter]
        constructor
        · rintro ⟨hsF, hsu⟩
          exact ⟨⟨hsF, hsu.trans hu⟩, hsu⟩
        · rintro ⟨⟨hsF, _⟩, hsu⟩
          exact ⟨hsF, hsu⟩
      let J := Finset.univ.filter (fun j : Fin c => (τ j : ℝ≥0) ≤ u)
      have hJimage : J.image τ = Ft.filter (fun s : D => (s : ℝ≥0) ≤ u) := by
        ext s
        constructor
        · intro hs
          obtain ⟨j, hjJ, rfl⟩ := Finset.mem_image.1 hs
          exact Finset.mem_filter.2 ⟨Finset.orderEmbOfFin_mem Ft rfl j,
            (Finset.mem_filter.1 hjJ).2⟩
        · intro hs
          obtain ⟨hsFt, hsu⟩ := Finset.mem_filter.1 hs
          have hsrange : s ∈ Set.range τ := by rw [hτ_range]; exact hsFt
          obtain ⟨j, rfl⟩ := hsrange
          exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsu⟩, rfl⟩
      have hsum1 : (∑ s ∈ Ft.filter (fun s : D => (s : ℝ≥0) ≤ u), (a s ω) i) =
          ∑ j ∈ J, (a (τ j) ω) i := by
        rw [← hJimage, Finset.sum_image (g := τ)
          (f := fun s : D => (a s ω) i) (τ.injective.injOn)]
      have hJdown : ∀ i j : Fin c, i ≤ j → j ∈ J → i ∈ J := by
        intro i j hij hj
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (show (τ i : ℝ≥0) ≤ (τ j : ℝ≥0) from τ.monotone hij).trans hj
      have hJeq : J = Finset.univ.filter (fun j : Fin c => (j : ℕ) < J.card) :=
        fin_downward_closed_eq_filter_lt hJdown
      have hJle : J.card ≤ c := by
        have := Finset.card_le_card (Finset.subset_univ J)
        simpa using this
      have hsum2 : (∑ j ∈ J, (a (τ j) ω) i) =
          ∑ k ∈ Finset.range J.card, b k ω := by
        have hstep1 : (∑ j ∈ J, (a (τ j) ω) i) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin c => (j : ℕ) < J.card), (a (τ j) ω) i := by
          conv_lhs => rw [hJeq]
        rw [hstep1, sum_fin_filter_lt_eq_sum_range hJle (fun j : Fin c => (a (τ j) ω) i)]
      have hcoord_sum : ((∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) i) =
          ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), (a s ω) i := by
        change EuclideanSpace.proj (𝕜 := ℝ) i
          (∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) = _
        rw [map_sum]
        simp
      rw [hcoord_sum, hF_eq]
      exact hsum1.trans hsum2
    have hsup_eq (ω : Ω) :
        (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
          ‖(∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) i‖ₑ) =
        (⨆ n : ℕ, ⨆ (_ : n ≤ c - 1), ‖∑ k ∈ Finset.range (n + 1), b k ω‖ₑ) := by
      apply le_antisymm
      · refine iSup₂_le fun u hu => ?_
        rw [hprefix u hu ω]
        let J := Finset.univ.filter (fun j : Fin c => (τ j : ℝ≥0) ≤ u)
        have hJle : J.card ≤ c := by
          have := Finset.card_le_card (Finset.subset_univ J)
          simpa using this
        by_cases hJ0 : J.card = 0
        · rw [hJ0]
          simp
        · have hJpos : 0 < J.card := Nat.pos_of_ne_zero hJ0
          have hsub : J.card - 1 ≤ c - 1 := Nat.sub_le_sub_right hJle 1
          have hrange : J.card = (J.card - 1) + 1 := (Nat.sub_add_cancel hJpos).symm
          rw [hrange]
          exact le_iSup₂ (f := fun n (_ : n ≤ c - 1) => ‖∑ k ∈ Finset.range (n + 1), b k ω‖ₑ)
            (J.card - 1) hsub
      · refine iSup₂_le fun n hn => ?_
        have hnc : n < c := by omega
        let j0 : Fin c := ⟨n, hnc⟩
        let u : ℝ≥0 := τ j0
        have hu : u ≤ t := by
          have hmem : τ j0 ∈ Ft := Finset.orderEmbOfFin_mem Ft rfl j0
          exact (Finset.mem_filter.1 hmem).2
        have hJcard : (Finset.univ.filter (fun j : Fin c => (τ j : ℝ≥0) ≤ u)).card = n + 1 := by
          have hJe : (Finset.univ.filter (fun j : Fin c => (τ j : ℝ≥0) ≤ u)) =
              Finset.univ.filter (fun j : Fin c => (j : ℕ) < n + 1) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change τ j ≤ τ j0 ↔ j.val < n + 1
            constructor
            · intro hle
              have hle' : j ≤ j0 := τ.le_iff_le.1 hle
              exact Nat.lt_succ_of_le hle'
            · intro hlt
              exact τ.monotone (Nat.lt_succ_iff.1 hlt)
          rw [hJe]
          have hle : n + 1 ≤ c := Nat.succ_le_of_lt hnc
          have hsum := sum_fin_filter_lt_eq_sum_range hle (fun _ : Fin c => (1 : ℕ))
          have hL : (∑ j ∈ Finset.univ.filter (fun j : Fin c => (j : ℕ) < n + 1), (1 : ℕ)) =
              (Finset.univ.filter (fun j : Fin c => (j : ℕ) < n + 1)).card := by
            simp [Finset.sum_const]
          have hR : (∑ j ∈ Finset.range (n + 1), if h : j < c then (1 : ℕ) else 0) = n + 1 := by
            calc ∑ j ∈ Finset.range (n + 1), (if h : j < c then (1 : ℕ) else 0)
                = ∑ _j ∈ Finset.range (n + 1), (1 : ℕ) := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  have hjc : j < c := lt_of_lt_of_le (Finset.mem_range.1 hj) hle
                  simp [hjc]
              _ = n + 1 := by simp
          rw [hL, hR] at hsum
          exact hsum
        have hsum := hprefix u hu ω
        rw [hJcard] at hsum
        rw [← hsum]
        exact le_iSup₂ (f := fun u (_ : u ≤ t) =>
          ‖(∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) i‖ₑ) u hu
    have hLHS_eq : ∫⁻ ω, (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
        ‖(∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) i‖ₑ) ^ 2 ∂P =
        ∫⁻ ω, (⨆ n : ℕ, ⨆ (_ : n ≤ c - 1),
          ‖∑ k ∈ Finset.range (n + 1), b k ω‖ₑ) ^ 2 ∂P := by
      refine lintegral_congr fun ω => ?_
      rw [hsup_eq ω]
    have hRHS_eq : (∑ k ∈ Finset.range c, ∫⁻ ω, ‖b k ω‖ₑ ^ 2 ∂P) =
        ∑ s ∈ Ft, ∫⁻ ω, ‖(a s ω) i‖ₑ ^ 2 ∂P := by
      refine Finset.sum_bij (fun k hk => τ ⟨k, (Finset.mem_range.1 hk)⟩) ?_ ?_ ?_ ?_
      · intro k hk
        exact Finset.orderEmbOfFin_mem Ft rfl ⟨k, (Finset.mem_range.1 hk)⟩
      · intro k₁ hk₁ k₂ hk₂ h
        exact congrArg Fin.val (τ.injective h)
      · intro s hs
        have hsrange : s ∈ Set.range τ := by rw [hτ_range]; exact hs
        obtain ⟨j, rfl⟩ := hsrange
        refine ⟨j.val, Finset.mem_range.2 j.2, ?_⟩
        congr 1
      · intro k hk
        have hkc : k < c := Finset.mem_range.1 hk
        simp [b, hkc]
    rw [hLHS_eq, ← hRHS_eq]
    simpa [Ft, c] using hdoob

/-- A supremum over time of a step function depending only on `F.filter (· ≤ u)` reduces to a
supremum over the finitely many jump times in `F`. -/
private lemma iSup_filter_step_eq_finset {D : Set ℝ≥0} (hD0 : (0 : ℝ≥0) ∉ D)
    (F : Finset D) (t : ℝ≥0) {β : Type*} [CompleteLattice β] (Φ : Finset D → β) :
    (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t), Φ (F.filter (fun s : D => (s : ℝ≥0) ≤ u))) =
      ⨆ c ∈ (insert (0 : ℝ≥0)
        ((F.filter (fun s : D => (s : ℝ≥0) ≤ t)).image (fun s : D => (s : ℝ≥0)))),
        Φ (F.filter (fun s : D => (s : ℝ≥0) ≤ c)) := by
  classical
  let Ft := F.filter (fun s : D => (s : ℝ≥0) ≤ t)
  let C : Finset ℝ≥0 := insert 0 (Ft.image (fun s : D => (s : ℝ≥0)))
  apply le_antisymm
  · refine iSup₂_le fun u hu => ?_
    let Su := F.filter (fun s : D => (s : ℝ≥0) ≤ u)
    by_cases hSu : Su.Nonempty
    · change Φ Su ≤ _
      let c : D := Su.max' hSu
      have hcSu : c ∈ Su := Finset.max'_mem Su hSu
      have hcF : c ∈ F := (Finset.mem_filter.1 hcSu).1
      have hcu : (c : ℝ≥0) ≤ u := (Finset.mem_filter.1 hcSu).2
      have hct : (c : ℝ≥0) ≤ t := hcu.trans hu
      have hcC : (c : ℝ≥0) ∈ C := by
        refine Finset.mem_insert_of_mem (Finset.mem_image.2 ?_)
        exact ⟨c, Finset.mem_filter.2 ⟨hcF, hct⟩, rfl⟩
      have hfilter : Su = F.filter (fun s : D => (s : ℝ≥0) ≤ (c : ℝ≥0)) := by
        ext s
        simp only [Su, Finset.mem_filter]
        constructor
        · rintro ⟨hsF, hsu⟩
          refine ⟨hsF, ?_⟩
          exact Finset.le_max' Su s (Finset.mem_filter.2 ⟨hsF, hsu⟩)
        · rintro ⟨hsF, hsc⟩
          exact ⟨hsF, hsc.trans hcu⟩
      rw [hfilter]
      exact le_iSup₂ (f := fun c (_ : c ∈ C) =>
        Φ (F.filter (fun s : D => (s : ℝ≥0) ≤ c))) (c : ℝ≥0) hcC
    · change Φ Su ≤ _
      have hSu_empty : Su = ∅ := Finset.not_nonempty_iff_eq_empty.1 hSu
      have hzero : F.filter (fun s : D => (s : ℝ≥0) ≤ 0) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.2
        intro s hs
        have h1 := Finset.mem_filter.1 hs
        have hs0 : (s : ℝ≥0) = 0 := le_antisymm h1.2 zero_le
        exact hD0 (hs0 ▸ s.2)
      rw [hSu_empty]
      rw [show (∅ : Finset D) = F.filter (fun s : D => (s : ℝ≥0) ≤ 0) from hzero.symm]
      exact le_iSup₂ (f := fun c (_ : c ∈ C) =>
        Φ (F.filter (fun s : D => (s : ℝ≥0) ≤ c))) 0 (Finset.mem_insert_self _ _)
  · refine iSup₂_le fun c hc => ?_
    rw [Finset.mem_insert] at hc
    rcases hc with rfl | hcimage
    · have hzero : F.filter (fun s : D => (s : ℝ≥0) ≤ 0) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.2
        intro s hs
        have h1 := Finset.mem_filter.1 hs
        have hs0 : (s : ℝ≥0) = 0 := le_antisymm h1.2 zero_le
        exact hD0 (hs0 ▸ s.2)
      have h0t : (0 : ℝ≥0) ≤ t := by simp
      have h := le_iSup₂ (f := fun u (_ : u ≤ t) =>
        Φ (F.filter (fun s : D => (s : ℝ≥0) ≤ u))) (0 : ℝ≥0) h0t
      simpa [hzero] using h
    · obtain ⟨s, hsFt, rfl⟩ := Finset.mem_image.1 hcimage
      have hst : (s : ℝ≥0) ≤ t := (Finset.mem_filter.1 hsFt).2
      exact le_iSup₂ (f := fun u (_ : u ≤ t) =>
        Φ (F.filter (fun s : D => (s : ℝ≥0) ≤ u))) (s : ℝ≥0) hst

omit [IsProbabilityMeasure P] in
/-- Integrating the squared norm of a vector is the sum of the coordinate integrals. -/
private lemma sum_lintegral_coord_sq_eq_lintegral_norm_sq {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Measurable X) :
    (∑ i : Fin d, ∫⁻ ω : Ω, ‖X ω i‖ₑ ^ 2 ∂P) = ∫⁻ ω : Ω, ‖X ω‖ₑ ^ 2 ∂P := by
  rw [← lintegral_finsetSum Finset.univ (f := fun i ω => ‖X ω i‖ₑ ^ 2)]
  · refine lintegral_congr fun ω => ?_
    exact (enorm_sq_eq_sum_coord (X ω)).symm
  · intro i _
    have hproj : Measurable fun x : EuclideanSpace ℝ (Fin d) => x i :=
      (show Continuous fun x : EuclideanSpace ℝ (Fin d) => x i from by fun_prop).measurable
    exact ((hproj.comp hX).enorm).pow_const 2

/-- Vector-valued Doob bound for the supremum of a finite step sum of independent centered bounded
vectors. -/
private theorem lintegral_sq_iSup_step_le {D : Set ℝ≥0} (hD0 : (0 : ℝ≥0) ∉ D)
    {a : D → Ω → EuclideanSpace ℝ (Fin d)}
    (ha_meas : ∀ s, Measurable (a s)) (ha_bound : ∀ s ω, ‖a s ω‖ ≤ 2)
    (ha_ind : iIndepFun a P) (ha_mean : ∀ s, ∫ ω, a s ω ∂P = 0)
    (F : Finset D) (t : ℝ≥0) :
    ∫⁻ ω, (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
      ‖∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω‖ₑ) ^ 2 ∂P
      ≤ 4 * ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ t),
          ∫⁻ ω, ‖a s ω‖ₑ ^ 2 ∂P := by
  classical
  let Ft := F.filter (fun s : D => (s : ℝ≥0) ≤ t)
  let C : Finset ℝ≥0 := insert 0 (Ft.image (fun s : D => (s : ℝ≥0)))
  let v : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun u ω =>
    ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω
  have hsup_cand (ω : Ω) :
      (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t), ‖v u ω‖ₑ) = ⨆ c ∈ C, ‖v c ω‖ₑ := by
    simpa [v, C, Ft] using (iSup_filter_step_eq_finset (β := ℝ≥0∞) hD0 F t
      (fun S : Finset D => ‖∑ s ∈ S, a s ω‖ₑ))
  have hcoord_eq (i : Fin d) (ω : Ω) :
      (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t), ‖(v u ω) i‖ₑ) = ⨆ c ∈ C, ‖(v c ω) i‖ₑ := by
    simpa [v, C, Ft] using (iSup_filter_step_eq_finset (β := ℝ≥0∞) hD0 F t
      (fun S : Finset D => ‖(∑ s ∈ S, a s ω) i‖ₑ))
  have hsub_nonempty : Nonempty {c : ℝ≥0 // c ∈ C} :=
    ⟨⟨0, Finset.mem_insert_self _ _⟩⟩
  have hpoint (ω : Ω) :
      (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t), ‖v u ω‖ₑ) ^ 2 ≤
        ∑ i : Fin d, (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t), ‖(v u ω) i‖ₑ) ^ 2 := by
    rw [hsup_cand ω]
    have hSsq : (⨆ c ∈ C, ‖v c ω‖ₑ) ^ 2 =
        ⨆ p : {c : ℝ≥0 // c ∈ C}, ‖v p.1 ω‖ₑ ^ 2 := by
      have hbase : (⨆ c ∈ C, ‖v c ω‖ₑ) = ⨆ p : {c : ℝ≥0 // c ∈ C}, ‖v p.1 ω‖ₑ :=
        iSup_subtype' (f := fun c (_ : c ∈ C) => ‖v c ω‖ₑ)
      rw [hbase]
      exact ENNReal.iSup_pow _ 2
    rw [hSsq]
    refine iSup_le fun p => ?_
    calc ‖v p.1 ω‖ₑ ^ 2 = ∑ i : Fin d, ‖(v p.1 ω) i‖ₑ ^ 2 :=
          enorm_sq_eq_sum_coord (v p.1 ω)
      _ ≤ ∑ i : Fin d, (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t), ‖(v u ω) i‖ₑ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hle : ‖(v p.1 ω) i‖ₑ ≤ ⨆ c ∈ C, ‖(v c ω) i‖ₑ :=
            le_iSup₂ (f := fun c (_ : c ∈ C) => ‖(v c ω) i‖ₑ) p.1 p.2
          have hpow := pow_le_pow_left₀ zero_le hle 2
          simpa [hcoord_eq i ω] using hpow
  have hcoord_meas (i : Fin d) :
      Measurable fun ω : Ω => (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
        ‖(∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) i‖ₑ) ^ 2 := by
    have hEq : (fun ω : Ω => (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
        ‖(∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) i‖ₑ) ^ 2) =
        fun ω : Ω => (⨆ c ∈ C, ‖(v c ω) i‖ₑ) ^ 2 := by
      funext ω
      rw [hcoord_eq i ω]
    rw [hEq]
    refine (Measurable.biSup (C : Set ℝ≥0) (by simpa using Finset.countable_toSet C) ?_).pow_const 2
    intro c hc
    have hproj : Measurable fun x : EuclideanSpace ℝ (Fin d) => x i :=
      (show Continuous fun x : EuclideanSpace ℝ (Fin d) => x i from by fun_prop).measurable
    have hsum : Measurable fun ω : Ω => (v c ω) i := by
      simp only [v]
      exact hproj.comp (Finset.measurable_sum
        (F.filter (fun s : D => (s : ℝ≥0) ≤ c)) fun s _ => ha_meas s)
    exact hsum.enorm
  calc ∫⁻ ω, (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t), ‖v u ω‖ₑ) ^ 2 ∂P
      ≤ ∫⁻ ω, ∑ i : Fin d, (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t), ‖(v u ω) i‖ₑ) ^ 2 ∂P :=
        lintegral_mono fun ω => hpoint ω
    _ = ∑ i : Fin d, ∫⁻ ω, (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
          ‖(∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) i‖ₑ) ^ 2 ∂P := by
        rw [lintegral_finsetSum Finset.univ (f := fun i ω =>
          (⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
            ‖(∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) i‖ₑ) ^ 2)]
        exact fun i _ => hcoord_meas i
    _ ≤ ∑ i : Fin d, 4 * ∑ s ∈ Ft, ∫⁻ ω, ‖(a s ω) i‖ₑ ^ 2 ∂P := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact lintegral_sq_iSup_step_coord_le (P := P) ha_meas ha_bound ha_ind ha_mean F t i
    _ = 4 * ∑ s ∈ Ft, ∫⁻ ω, ‖a s ω‖ₑ ^ 2 ∂P := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        exact sum_lintegral_coord_sq_eq_lintegral_norm_sq (P := P) (ha_meas s)

/-- A single jump at a fixed nonnegative time is a càdlàg function. -/
private lemma isCadlag_step (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    IsCadlag fun u : ℝ≥0 => if s ≤ u then x else 0 := by
  have h := Kallenberg.Internal.Feller.isCadlag_ite_of_lt s
    (continuous_const (y := (0 : EuclideanSpace ℝ (Fin d)))).isCadlag (continuous_const (y := x)).isCadlag
  convert h using 2 with u
  by_cases hu : s ≤ u
  · simp [hu, not_lt.2 hu]
  · simp [hu, not_le.1 hu]

/-- A finite sum of steps `v s 1 {s ≤ u}` at fixed times is a càdlàg function of `u`. -/
lemma isCadlag_finset_sum_step {D : Set ℝ≥0} (F : Finset D)
    (v : D → EuclideanSpace ℝ (Fin d)) :
    IsCadlag fun u : ℝ≥0 => ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), v s := by
  induction F using Finset.induction_on with
  | empty =>
    have hzero : (fun u : ℝ≥0 => ∑ s ∈ (∅ : Finset D).filter
        (fun s : D => (s : ℝ≥0) ≤ u), v s) = fun _ => 0 := by
      funext u
      simp
    rw [hzero]
    exact IsCadlag.const
  | @insert a s ha ih =>
    have hsum : (fun u : ℝ≥0 => ∑ x ∈ (insert a s).filter
          (fun x : D => (x : ℝ≥0) ≤ u), v x) =
        (fun u : ℝ≥0 => (if (a : ℝ≥0) ≤ u then v a else 0) +
          ∑ x ∈ s.filter (fun x : D => (x : ℝ≥0) ≤ u), v x) := by
      funext u
      rw [Finset.filter_insert]
      by_cases h : (a : ℝ≥0) ≤ u
      · rw [ite_eq_left h]
        rw [Finset.sum_insert]
        · simp [h]
        · exact fun hmem => ha (Finset.mem_filter.1 hmem).1
      · rw [ite_eq_right h]
        simp [h]
    rw [hsum]
    change IsCadlag ((fun u : ℝ≥0 => if (a : ℝ≥0) ≤ u then v a else 0) +
      fun u : ℝ≥0 => ∑ x ∈ s.filter (fun x : D => (x : ℝ≥0) ≤ u), v x)
    exact (isCadlag_step (a : ℝ≥0) (v a)).add ih

/-- The sum of the truncated variances and of the probabilities of large jumps, over the sites up to
`t` outside a finite set `F`. -/
private noncomputable def siteTail {D : Set ℝ≥0} (ξ : D → Ω → EuclideanSpace ℝ (Fin d))
    (P : Measure Ω) (t : ℝ≥0) (F : Finset D) : ℝ≥0∞ :=
  ∑' b : {s : D // s ∉ F}, {s : D | (s : ℝ≥0) ≤ t}.indicator
    (fun s : D => unitTruncVariance (ξ s) P + P {ω | 1 < ‖ξ s ω‖}) b

omit [IsProbabilityMeasure P] in
/-- The tail of the sum over the sites tends to zero. -/
private lemma tendsto_siteTail {D : Set ℝ≥0} {ξ : D → Ω → EuclideanSpace ℝ (Fin d)} {t : ℝ≥0}
    (hsum : ∑' s : {s : D // (s : ℝ≥0) ≤ t}, (unitTruncVariance (ξ s) P + P {ω | 1 < ‖ξ s ω‖}) < ∞) :
    Tendsto (siteTail ξ P t) atTop (𝓝 0) := by
  refine ENNReal.tendsto_tsum_compl_atTop_zero (f := {s : D | (s : ℝ≥0) ≤ t}.indicator
    (fun s : D => unitTruncVariance (ξ s) P + P {ω | 1 < ‖ξ s ω‖})) ?_
  rw [← tsum_subtype]
  exact hsum.ne

omit [IsProbabilityMeasure P] in
/-- The tail of the sum over the sites, times the constant of the maximal inequality, tends to
zero. -/
private lemma tendsto_const_mul_siteTail {D : Set ℝ≥0} {ξ : D → Ω → EuclideanSpace ℝ (Fin d)}
    {t : ℝ≥0}
    (hsum : ∑' s : {s : D // (s : ℝ≥0) ≤ t}, (unitTruncVariance (ξ s) P + P {ω | 1 < ‖ξ s ω‖}) < ∞)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun F => (4 * (ε ^ 2)⁻¹ + 1) * siteTail ξ P t F) atTop (𝓝 0) := by
  have hne : 4 * (ε ^ 2)⁻¹ + 1 ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (by norm_num) (ENNReal.inv_ne_top.2 (pow_ne_zero 2 hε.ne')), by norm_num⟩
  simpa using ENNReal.Tendsto.const_mul (tendsto_siteTail hsum) (Or.inr hne)

omit [IsProbabilityMeasure P] in
/-- A finite sum over sites outside `F` is at most the tail. -/
private lemma sum_le_siteTail {D : Set ℝ≥0} (ξ : D → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0)
    {T F : Finset D} (hTF : Disjoint T F) :
    ∑ s ∈ T.filter (fun s : D => (s : ℝ≥0) ≤ t),
      (unitTruncVariance (ξ s) P + P {ω | 1 < ‖ξ s ω‖}) ≤ siteTail ξ P t F := by
  let f : D → ℝ≥0∞ := {s : D | (s : ℝ≥0) ≤ t}.indicator
    (fun s : D => unitTruncVariance (ξ s) P + P {ω | 1 < ‖ξ s ω‖})
  have h : siteTail ξ P t F = ∑' s : D, {s : D | s ∉ F}.indicator f s :=
    tsum_subtype {s : D | s ∉ F} f
  rw [h, Finset.sum_filter]
  refine le_trans (le_of_eq ?_) (ENNReal.sum_le_tsum T)
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsF : s ∈ {s : D | s ∉ F} := Finset.disjoint_left.1 hTF hs
  rw [Set.indicator_of_mem hsF]
  simp [f, Set.indicator_apply]

/-- Difference of two filtered step sums is the step sum over the set difference. -/
private lemma step_sub_eq_sum_sdiff {D : Set ℝ≥0}
    {a : D → Ω → EuclideanSpace ℝ (Fin d)} {S T : Finset D} (hTS : T ⊆ S) (u : ℝ≥0) (ω : Ω) :
    (∑ s ∈ S.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) -
        (∑ s ∈ T.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) =
      ∑ s ∈ (S \ T).filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω := by
  let f : D → EuclideanSpace ℝ (Fin d) := fun s => if (s : ℝ≥0) ≤ u then a s ω else 0
  have h1 : (∑ s ∈ S.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) = ∑ s ∈ S, f s := by
    rw [Finset.sum_filter]
  have h2 : (∑ s ∈ T.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) = ∑ s ∈ T, f s := by
    rw [Finset.sum_filter]
  have h3 : (∑ s ∈ (S \ T).filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω) =
      ∑ s ∈ S \ T, f s := by
    rw [Finset.sum_filter]
  rw [h1, h2, h3]
  have h := Finset.sum_sdiff hTS (f := f)
  calc (∑ x ∈ S, f x) - (∑ x ∈ T, f x)
      = (∑ x ∈ S \ T, f x + ∑ x ∈ T, f x) - ∑ x ∈ T, f x := by rw [h]
    _ = ∑ x ∈ S \ T, f x := by abel

/-- Measurability of the supremum norm of a finite step sum. -/
private lemma measurable_iSup_step_norm {D : Set ℝ≥0} (hD0 : (0 : ℝ≥0) ∉ D)
    {a : D → Ω → EuclideanSpace ℝ (Fin d)} (ha_meas : ∀ s, Measurable (a s))
    (F : Finset D) (t : ℝ≥0) :
    Measurable fun ω : Ω => ⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
      ‖∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω‖ₑ := by
  classical
  let Ft := F.filter (fun s : D => (s : ℝ≥0) ≤ t)
  let C : Finset ℝ≥0 := insert 0 (Ft.image (fun s : D => (s : ℝ≥0)))
  have hEq : (fun ω : Ω => ⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
      ‖∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω‖ₑ) =
      fun ω : Ω => ⨆ c ∈ C, ‖∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ c), a s ω‖ₑ := by
    funext ω
    simpa [C, Ft] using (iSup_filter_step_eq_finset (β := ℝ≥0∞) hD0 F t
      (fun S : Finset D => ‖∑ s ∈ S, a s ω‖ₑ))
  rw [hEq]
  refine Measurable.biSup (C : Set ℝ≥0) (by simpa using Finset.countable_toSet C) ?_
  intro c hc
  exact (Finset.measurable_sum _ fun s _ => ha_meas s).enorm

/-- The probability that a finite sum of centered jumps exceeds a level at some time up to `t`: the
small jumps are controlled by the maximal inequality, the large ones by their probabilities. -/
private lemma measure_lt_iSup_step_le {D : Set ℝ≥0} (hD0 : (0 : ℝ≥0) ∉ D)
    {ξ : D → Ω → EuclideanSpace ℝ (Fin d)} (hξ : ∀ s, Measurable (ξ s)) (hindep : iIndepFun ξ P)
    (T : Finset D) (t : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    P {ω | ε < ⨆ u : ℝ≥0, ⨆ (_ : u ≤ t), ‖∑ s ∈ T.filter (fun s : D => (s : ℝ≥0) ≤ u),
      (ξ s ω - truncMeanOf (ξ s) P 1)‖ₑ} ≤
      (4 * (ε ^ 2)⁻¹ + 1) * ∑ s ∈ T.filter (fun s : D => (s : ℝ≥0) ≤ t),
        (unitTruncVariance (ξ s) P + P {ω | 1 < ‖ξ s ω‖}) := by
  classical
  rcases eq_or_ne ε ⊤ with rfl | hεtop
  · simp
  let a : D → Ω → EuclideanSpace ℝ (Fin d) := fun s => centeredTruncatedPart (ξ s) P
  have ha_meas : ∀ s, Measurable (a s) := fun s => measurable_centeredTruncatedPart (hξ s)
  have ha_ind : iIndepFun a P := by
    refine hindep.comp (fun s (x : EuclideanSpace ℝ (Fin d)) =>
      {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}.indicator id x - truncMeanOf (ξ s) P 1) ?_
    intro s
    exact (measurable_id.indicator
      (measurableSet_le continuous_norm.measurable measurable_const)).sub measurable_const
  let Tt := T.filter (fun s : D => (s : ℝ≥0) ≤ t)
  let S : Ω → ℝ≥0∞ := fun ω => ⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
    ‖∑ s ∈ T.filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω‖ₑ
  have hS : Measurable S := measurable_iSup_step_norm hD0 ha_meas T t
  have hsub : {ω | ε < ⨆ u : ℝ≥0, ⨆ (_ : u ≤ t), ‖∑ s ∈ T.filter (fun s : D => (s : ℝ≥0) ≤ u),
      (ξ s ω - truncMeanOf (ξ s) P 1)‖ₑ} ⊆ {ω | ε ^ 2 ≤ S ω ^ 2} ∪ ⋃ s ∈ Tt, {ω | 1 < ‖ξ s ω‖} := by
    intro ω hω
    by_cases h : ∃ s ∈ Tt, 1 < ‖ξ s ω‖
    · exact Or.inr (by simpa using h)
    · push Not at h
      left
      have hEq : S ω = ⨆ u : ℝ≥0, ⨆ (_ : u ≤ t), ‖∑ s ∈ T.filter (fun s : D => (s : ℝ≥0) ≤ u),
          (ξ s ω - truncMeanOf (ξ s) P 1)‖ₑ := by
        refine iSup_congr fun u => iSup_congr fun hu => ?_
        congr 1
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs' := Finset.mem_filter.1 hs
        have hle : ‖ξ s ω‖ ≤ 1 := h s (Finset.mem_filter.2 ⟨hs'.1, hs'.2.trans hu⟩)
        simp [a, centeredTruncatedPart, truncatedPart, hle]
      have hω' : ε < S ω := hEq ▸ hω
      exact pow_le_pow_left₀ zero_le hω'.le 2
  have hmarkov : P {ω | ε ^ 2 ≤ S ω ^ 2} ≤ 4 * (ε ^ 2)⁻¹ * ∑ s ∈ Tt, unitTruncVariance (ξ s) P := by
    refine (meas_ge_le_lintegral_div (hS.pow_const 2).aemeasurable (pow_ne_zero 2 hε.ne')
      (ENNReal.pow_ne_top hεtop)).trans ?_
    have hdoob := lintegral_sq_iSup_step_le (P := P) hD0 ha_meas
      (fun s ω => norm_centeredTruncatedPart_le_two (hξ s) ω) ha_ind
      (fun s => integral_centeredTruncatedPart_eq_zero (hξ s)) T t
    calc (∫⁻ ω, S ω ^ 2 ∂P) / ε ^ 2
        ≤ (4 * ∑ s ∈ Tt, unitTruncVariance (ξ s) P) / ε ^ 2 := ENNReal.div_le_div_right hdoob _
      _ = 4 * (ε ^ 2)⁻¹ * ∑ s ∈ Tt, unitTruncVariance (ξ s) P := by
        rw [div_eq_mul_inv]; ring
  calc P _ ≤ P ({ω | ε ^ 2 ≤ S ω ^ 2} ∪ ⋃ s ∈ Tt, {ω | 1 < ‖ξ s ω‖}) := measure_mono hsub
    _ ≤ 4 * (ε ^ 2)⁻¹ * ∑ s ∈ Tt, unitTruncVariance (ξ s) P + ∑ s ∈ Tt, P {ω | 1 < ‖ξ s ω‖} :=
      (measure_union_le _ _).trans (add_le_add hmarkov (measure_biUnion_finset_le _ _))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, add_mul, one_mul, mul_add]
      exact add_le_add le_self_add le_add_self

/-- The probability that the sums of centered jumps over two nested finite sets of sites differ by
more than a level at some time up to `t` is controlled by the tail over the sites. -/
private lemma measure_lt_iSup_sub_le {D : Set ℝ≥0} (hD0 : (0 : ℝ≥0) ∉ D)
    {ξ : D → Ω → EuclideanSpace ℝ (Fin d)} (hξ : ∀ s, Measurable (ξ s)) (hindep : iIndepFun ξ P)
    {F G : Finset D} (hFG : F ⊆ G) (t : ℝ≥0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    P {ω | ε < ⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
      ‖∑ s ∈ G.filter (fun s : D => (s : ℝ≥0) ≤ u), (ξ s ω - truncMeanOf (ξ s) P 1) -
        ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), (ξ s ω - truncMeanOf (ξ s) P 1)‖ₑ} ≤
      (4 * (ε ^ 2)⁻¹ + 1) * siteTail ξ P t F := by
  classical
  simp_rw [step_sub_eq_sum_sdiff (a := fun s ω => ξ s ω - truncMeanOf (ξ s) P 1) hFG]
  refine (measure_lt_iSup_step_le hD0 hξ hindep (G \ F) t hε).trans ?_
  gcongr
  exact sum_le_siteTail ξ t Finset.sdiff_disjoint

/-- Under the condition of [kallenberg2021], Proposition 16.5 (ii), the sums of the centered jumps
over an increasing sequence of finite sets of sites converge locally uniformly to a process with
right-continuous paths with left limits. -/
theorem exists_isCadlag_tendsto_iSup_sum_step {D : Set ℝ≥0} (hD0 : (0 : ℝ≥0) ∉ D)
    {ξ : D → Ω → EuclideanSpace ℝ (Fin d)} (hξ : ∀ s, Measurable (ξ s)) (hindep : iIndepFun ξ P)
    {Dn : ℕ → Finset D} (hmono : Monotone Dn) (hDn : ∀ s, ∃ n, s ∈ Dn n)
    (hsum : ∀ t : ℝ≥0, ∑' s : {s : D // (s : ℝ≥0) ≤ t},
      (unitTruncVariance (ξ s) P + P {ω | 1 < ‖ξ s ω‖}) < ∞) :
    ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      (∀ t, Measurable (Y t)) ∧ (∀ ω, IsCadlag fun t => Y t ω) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun n => ⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
        ‖∑ s ∈ (Dn n).filter (fun s : D => (s : ℝ≥0) ≤ u), (ξ s ω - truncMeanOf (ξ s) P 1) -
          Y u ω‖ₑ) atTop (𝓝 0) := by
  classical
  let a : D → Ω → EuclideanSpace ℝ (Fin d) := fun s ω => ξ s ω - truncMeanOf (ξ s) P 1
  let X : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun n u ω =>
    ∑ s ∈ (Dn n).filter (fun s : D => (s : ℝ≥0) ≤ u), a s ω
  have ha_meas : ∀ s, Measurable (a s) := fun s => (hξ s).sub measurable_const
  have ha_ind : iIndepFun a P :=
    hindep.comp (fun s (x : EuclideanSpace ℝ (Fin d)) => x - truncMeanOf (ξ s) P 1)
      fun s => measurable_id.sub measurable_const
  have hX_meas : ∀ n u, Measurable (X n u) := fun n u =>
    Finset.measurable_sum _ fun s _ => ha_meas s
  have hX_cadlag : ∀ n, ∀ᵐ ω ∂P, IsCadlag fun u => X n u ω := by
    intro n
    refine Eventually.of_forall fun ω => ?_
    simpa [X] using isCadlag_finset_sum_step (Dn n) (fun s => a s ω)
  have hX_ind : HasIndepIncrements (fun n ω u => X n u ω) P := by
    intro n tseq htseq
    let B : Fin n → Finset D := fun i => Dn (tseq i.succ) \ Dn (tseq i.castSucc)
    have hdisj : ∀ i j : Fin n, i ≠ j → Disjoint (B i : Set D) (B j : Set D) := by
      intro i j hij
      refine Set.disjoint_left.2 fun s hsBi hsBj => ?_
      have hsi : s ∈ Dn (tseq i.succ) := (Finset.mem_sdiff.1 hsBi).1
      have hsj : s ∉ Dn (tseq j.castSucc) := (Finset.mem_sdiff.1 hsBj).2
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : i.succ ≤ j.castSucc := Fin.le_def.2 (by
          have := Fin.lt_def.1 hlt
          simp [Fin.val_succ, Fin.val_castSucc]
          omega)
        exact hsj (hmono (htseq hle) hsi)
      · have hsi' : s ∈ Dn (tseq j.succ) := (Finset.mem_sdiff.1 hsBj).1
        have hsj' : s ∉ Dn (tseq i.castSucc) := (Finset.mem_sdiff.1 hsBi).2
        have hle : j.succ ≤ i.castSucc := Fin.le_def.2 (by
          have := Fin.lt_def.1 hgt
          simp [Fin.val_succ, Fin.val_castSucc]
          omega)
        exact hsj' (hmono (htseq hle) hsi')
    have hblock := iIndepFun_restrict_of_disjoint (P := P) ha_meas ha_ind (B := B) hdisj
    let Yblock : (i : Fin n) → Ω → ({s : D // s ∈ B i} → EuclideanSpace ℝ (Fin d)) :=
      fun i ω s => a s.1 ω
    let G : (i : Fin n) → ({s : D // s ∈ B i} → EuclideanSpace ℝ (Fin d)) → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
      fun i g u => ∑ s ∈ (B i).attach, if (s.1 : ℝ≥0) ≤ u then g s else 0
    have hGmeas : ∀ i, Measurable (G i) := by
      intro i
      refine measurable_pi_iff.2 fun u => ?_
      refine Finset.measurable_sum _ fun s _ => ?_
      by_cases h : (s.1 : ℝ≥0) ≤ u
      · simp only [h, ite_true]
        exact measurable_pi_apply s
      · simp only [h, ite_false]
        exact measurable_const
    have hinc_eq : ∀ i (ω : Ω),
        (fun u : ℝ≥0 => X (tseq i.succ) u ω) -
          (fun u : ℝ≥0 => X (tseq i.castSucc) u ω) = G i (Yblock i ω) := by
      intro i ω
      funext u
      have hle : tseq i.castSucc ≤ tseq i.succ := htseq (Fin.castSucc_le_succ i)
      have hsub : Dn (tseq i.castSucc) ⊆ Dn (tseq i.succ) := hmono hle
      have hdiff := step_sub_eq_sum_sdiff (a := a) hsub u ω
      dsimp [X, G, Yblock]
      rw [hdiff]
      rw [show (Dn (tseq i.succ) \ Dn (tseq i.castSucc)) = B i from rfl]
      rw [Finset.sum_filter, Finset.sum_attach (B i)
        (fun d : D => if (d : ℝ≥0) ≤ u then a d ω else 0)]
    have hcomp := hblock.comp G hGmeas
    refine iIndepFun.congr (fun i => ?_) hcomp
    filter_upwards with ω
    exact (hinc_eq i ω).symm
  -- Cauchy condition in probability via Doob and tail summability
  have hcauchy : ∀ t : ℝ≥0, 0 < t → ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun p : ℕ × ℕ => P {ω | ε < ⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
        ‖X p.1 u ω - X p.2 u ω‖ₑ}) (atTop ×ˢ atTop) (𝓝 0) := by
    intro t ht ε hε
    have hmin_tendsto : Tendsto (fun p : ℕ × ℕ => min p.1 p.2) (atTop ×ˢ atTop) atTop := by
      rw [prod_atTop_atTop_eq]
      exact tendsto_atTop.2 fun N => (eventually_ge_atTop (N, N)).mono fun p hp =>
        le_min hp.1 hp.2
    have hupper := tendsto_const_mul_siteTail (hsum t) hε
      |>.comp ((tendsto_atTop_finset_of_monotone hmono hDn).comp hmin_tendsto)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun p => bot_le) (fun p => ?_)
    have hle (i j : ℕ) (hij : i ≤ j) : P {ω | ε < ⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
        ‖X j u ω - X i u ω‖ₑ} ≤ (4 * (ε ^ 2)⁻¹ + 1) * siteTail ξ P t (Dn i) :=
      measure_lt_iSup_sub_le hD0 hξ hindep (hmono hij) t hε
    rcases le_total p.1 p.2 with h | h
    · have h1 := hle p.1 p.2 h
      simp_rw [enorm_sub_rev (X p.2 _ _)] at h1
      simpa [min_eq_left h] using h1
    · simpa [min_eq_right h] using hle p.2 p.1 h
  exact Kallenberg.Internal.Markov.exists_isCadlag_tendsto_iSup_of_indep_increments
    (P := P) hX_meas hX_cadlag hX_ind hcauchy

omit [IsProbabilityMeasure P] in
/-- If the paths `x n` converge to `y` uniformly on `[0, t]`, then `x n t` converges to `y t`. -/
lemma tendsto_of_tendsto_iSup_enorm_sub {E : Type*} [NormedAddCommGroup E] {x : ℕ → ℝ≥0 → E}
    {y : ℝ≥0 → E} {t : ℝ≥0}
    (h : Tendsto (fun n => ⨆ u : ℝ≥0, ⨆ (_ : u ≤ t), ‖x n u - y u‖ₑ) atTop (𝓝 0)) :
    Tendsto (fun n => x n t) atTop (𝓝 (y t)) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    fun n => ?_
  rw [edist_eq_enorm_sub]
  exact le_iSup₂ (f := fun u (_ : u ≤ t) => ‖x n u - y u‖ₑ) t le_rfl

/-- If the sums of the centered jumps up to time `t` over an increasing sequence of finite sets of
sites converge almost surely to `Z`, then `Z` is the limit in probability of the sums along all
finite sets of sites. -/
lemma tendstoInMeasure_sum_step {D : Set ℝ≥0} (hD0 : (0 : ℝ≥0) ∉ D)
    {ξ : D → Ω → EuclideanSpace ℝ (Fin d)} (hξ : ∀ s, Measurable (ξ s)) (hindep : iIndepFun ξ P)
    {Dn : ℕ → Finset D} (hmono : Monotone Dn) (hDn : ∀ s, ∃ n, s ∈ Dn n) {t : ℝ≥0}
    (hsum : ∑' s : {s : D // (s : ℝ≥0) ≤ t}, (unitTruncVariance (ξ s) P + P {ω | 1 < ‖ξ s ω‖}) < ∞)
    {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : ∀ᵐ ω ∂P, Tendsto (fun n => ∑ s ∈ (Dn n).filter (fun s : D => (s : ℝ≥0) ≤ t),
      (ξ s ω - truncMeanOf (ξ s) P 1)) atTop (𝓝 (Z ω))) :
    TendstoInMeasure P (fun (F : Finset D) ω => ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ t),
      (ξ s ω - truncMeanOf (ξ s) P 1)) atTop Z := by
  classical
  let S : Finset D → Ω → EuclideanSpace ℝ (Fin d) := fun F ω =>
    ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ t), (ξ s ω - truncMeanOf (ξ s) P 1)
  have hSm : ∀ F, Measurable (S F) := fun F =>
    Finset.measurable_sum _ fun s _ => (hξ s).sub measurable_const
  have hseq : TendstoInMeasure P (fun n => S (Dn n)) atTop Z :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hSm _).aestronglyMeasurable) hZ
  refine tendstoInMeasure_of_ne_top fun ε hε hεtop => ?_
  have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_const_mul_siteTail hsum hε4) (fun _ => bot_le) fun F => ?_
  have hlim : Tendsto (fun n => (4 * ((ε / 4) ^ 2)⁻¹ + 1) * siteTail ξ P t F +
      P {ω | ε / 4 ≤ edist (S (Dn n) ω) (Z ω)}) atTop
      (𝓝 ((4 * ((ε / 4) ^ 2)⁻¹ + 1) * siteTail ξ P t F + 0)) :=
    tendsto_const_nhds.add (hseq _ hε4)
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [(tendsto_atTop_finset_of_monotone hmono hDn).eventually (eventually_ge_atTop F)]
    with n hn
  refine le_trans ?_ ((measure_union_le _ _).trans
    (add_le_add_left (measure_lt_iSup_sub_le hD0 hξ hindep hn t hε4) _))
  refine measure_mono fun ω hω => ?_
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hnot
  have h1 : edist (S F ω) (S (Dn n) ω) ≤ ε / 4 := by
    rw [edist_comm, edist_eq_enorm_sub]
    exact (le_iSup₂ (f := fun u (_ : u ≤ t) =>
      ‖∑ s ∈ (Dn n).filter (fun s : D => (s : ℝ≥0) ≤ u), (ξ s ω - truncMeanOf (ξ s) P 1) -
        ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), (ξ s ω - truncMeanOf (ξ s) P 1)‖ₑ)
      t le_rfl).trans hnot.1
  have h2 : edist (S F ω) (Z ω) ≤ ε / 4 + ε / 4 :=
    (edist_triangle _ (S (Dn n) ω) _).trans (add_le_add h1 hnot.2.le)
  have h3 : ε / 4 + ε / 4 = ε / 2 := by
    rw [← ENNReal.add_div, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
    exact ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)
  have h4 : ε ≤ edist (S F ω) (Z ω) := hω
  exact absurd (h4.trans (h2.trans h3.le)) (not_le.2 (ENNReal.half_lt_self hε.ne' hεtop))

end Tightness

end Kallenberg.Internal.LevyProcesses
