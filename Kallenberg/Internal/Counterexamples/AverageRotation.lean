/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
public import Kallenberg.Internal.Exchangeability.RotationMatrixAction

/-! # Proofs of the counterexamples on ergodic averages and rotatable processes

The statements are in `Kallenberg.Counterexamples.AveragesAndRotations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Kallenberg
open scoped ENNReal NNReal Topology

universe u

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Counterexamples.AverageRotation

/-! ### 25.8: averages of varying functions -/

section Averages

/-- If the norms of `A (m, n)` are finite and tend to `∞` as `m → ∞`, for every `n ≥ 1`, then `A`
has no joint limit in `L^p`. -/
lemma not_tendsto_eLpNorm_sub_of_tendsto_top {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {A : ℕ × ℕ → α → ℝ} (hA : ∀ q, MemLp (A q) p μ) (hlim : ∀ n, n ≠ 0 → Tendsto (fun m ↦ eLpNorm (A (m, n)) p μ) atTop (𝓝 ∞))
    {g : α → ℝ} : ¬ Tendsto (fun q ↦ eLpNorm (fun x ↦ A q x - g x) p μ) (atTop ×ˢ atTop) (𝓝 0) := by
  intro h
  have h1 := h.eventually_lt_const (u := 1) one_pos
  rw [prod_atTop_atTop_eq, eventually_atTop] at h1
  obtain ⟨⟨M, N⟩, hMN⟩ := h1
  have hb (m : ℕ) (hm : M ≤ m) : eLpNorm (A (m, N + 1)) p μ ≤ eLpNorm (A (M, N + 1)) p μ + 1 + 1 := by
    have e1 : g = A (M, N + 1) - fun x ↦ A (M, N + 1) x - g x := by ext x; simp
    have e2 : A (m, N + 1) = g + fun x ↦ A (m, N + 1) x - g x := by ext x; simp
    have b1 : eLpNorm g p μ ≤ eLpNorm (A (M, N + 1)) p μ + 1 := by
      conv_lhs => rw [e1]
      exact (eLpNorm_sub_le hp).trans (add_le_add le_rfl (hMN (M, N + 1) ⟨le_rfl, N.le_succ⟩).le)
    conv_lhs => rw [e2]
    exact (eLpNorm_add_le hp).trans (add_le_add b1 (hMN (m, N + 1) ⟨hm, N.le_succ⟩).le)
  have hfin : eLpNorm (A (M, N + 1)) p μ + 1 + 1 < ∞ :=
    ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hA _, ENNReal.one_lt_top⟩, ENNReal.one_lt_top⟩
  obtain ⟨m, hm, hm'⟩ := (((hlim (N + 1) N.succ_ne_zero).eventually_const_lt hfin).and (eventually_ge_atTop M)).exists
  exact absurd (hb m hm') (not_le.2 hm)

/-- The case of the averages of functions `F m k` that vanish for `k ≠ 0`. -/
lemma not_tendsto_eLpNorm_average_sub_of_tendsto_top {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F : ℕ → ℕ → α → ℝ} (hF0 : ∀ m k, k ≠ 0 → F m k = 0) (hF : ∀ m k, MemLp (F m k) p μ)
    (hlim : Tendsto (fun m ↦ eLpNorm (F m 0) p μ) atTop (𝓝 ∞)) {g : α → ℝ} :
    ¬ Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (fun x ↦ (q.2 : ℝ)⁻¹ * ∑ k ∈ Finset.range q.2, F q.1 k (id^[k] x) - g x) p μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
  have e (m n : ℕ) (hn : n ≠ 0) : (fun x ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, F m k (id^[k] x)) = (n : ℝ)⁻¹ • F m 0 := by
    ext x
    rw [Finset.sum_eq_single 0 (fun k _ hk ↦ by simp [hF0 m k hk]) fun h ↦ absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero hn)) h]
    simp
  refine not_tendsto_eLpNorm_sub_of_tendsto_top (A := fun q x ↦ (q.2 : ℝ)⁻¹ * ∑ k ∈ Finset.range q.2, F q.1 k (id^[k] x)) hp
    (fun q ↦ ?_) (fun n hn ↦ ?_)
  · rcases eq_or_ne q.2 0 with h | h
    · simp [h]
    · rw [e _ _ h]
      exact (hF _ _).const_smul _
  · simp only [e _ n hn, eLpNorm_const_smul]
    have hn' : ‖(n : ℝ)⁻¹‖ₑ ≠ 0 := by simpa using hn
    simpa [ENNReal.mul_top hn'] using ENNReal.Tendsto.const_mul (a := ‖(n : ℝ)⁻¹‖ₑ) hlim (Or.inl ENNReal.top_ne_zero)

lemma eventually_snd_ne_zero : ∀ᶠ q : ℕ × ℕ in atTop ×ˢ atTop, q.2 ≠ 0 :=
  (eventually_ne_atTop 0).prod_inr _

lemma tendsto_apply_of_eq_zero {α : Type*} {F : ℕ → ℕ → α → ℝ} (hF0 : ∀ m k, k ≠ 0 → F m k = 0) (x : α) :
    Tendsto (fun q : ℕ × ℕ ↦ F q.1 q.2 x) (atTop ×ˢ atTop) (𝓝 0) :=
  tendsto_const_nhds.congr' (eventually_snd_ne_zero.mono fun q hq ↦ by simp [hF0 _ _ hq])

lemma tendsto_eLpNorm_of_eq_zero {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} {F : ℕ → ℕ → α → ℝ}
    (hF0 : ∀ m k, k ≠ 0 → F m k = 0) : Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (F q.1 q.2) p μ) (atTop ×ˢ atTop) (𝓝 0) :=
  tendsto_const_nhds.congr' (eventually_snd_ne_zero.mono fun q hq ↦ by simp [hF0 _ _ hq])

theorem exists_tendsto_eLpNorm_dirac_forall_not_tendsto_eLpNorm_average_sub :
    ∃ F : ℕ → ℕ → Unit → ℝ, (∀ m, F m 0 = fun _ ↦ (m : ℝ)) ∧ (∀ m k, k ≠ 0 → F m k = 0) ∧
      (∀ x, Tendsto (fun q : ℕ × ℕ ↦ F q.1 q.2 x) (atTop ×ˢ atTop) (𝓝 0)) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p → (∀ m k, MemLp (F m k) p (Measure.dirac ())) ∧
        Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (F q.1 q.2) p (Measure.dirac ())) (atTop ×ˢ atTop) (𝓝 0) ∧
        ∀ g : Unit → ℝ, ¬ Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (fun x ↦ (q.2 : ℝ)⁻¹ * ∑ k ∈ Finset.range q.2, F q.1 k (id^[k] x) - g x) p
          (Measure.dirac ())) (atTop ×ˢ atTop) (𝓝 0) := by
  let F : ℕ → ℕ → Unit → ℝ := fun m k _ ↦ if k = 0 then (m : ℝ) else 0
  have hF0 (m k : ℕ) (hk : k ≠ 0) : F m k = 0 := by ext; simp [F, hk]
  refine ⟨F, fun m ↦ by simp [F], hF0, tendsto_apply_of_eq_zero hF0, fun p hp ↦ ?_⟩
  have hF (m k : ℕ) : MemLp (F m k) p (Measure.dirac ()) := memLp_const _
  refine ⟨hF, tendsto_eLpNorm_of_eq_zero hF0, fun g ↦ not_tendsto_eLpNorm_average_sub_of_tendsto_top hp hF0 hF ?_⟩
  have e (m : ℕ) : eLpNorm (F m 0) p (Measure.dirac ()) = (m : ℝ≥0∞) := by
    simp only [F, ↓reduceIte]
    rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (NeZero.ne _)]
    simp
  simp only [e]
  exact ENNReal.tendsto_nat_nhds_top

/-- The peak `2^m (m + 1)⁻²` on `(0, 2⁻ᵐ)`. -/
noncomputable def peak (m : ℕ) : ℝ → ℝ := (Set.Ioo (0 : ℝ) (2⁻¹ ^ m)).indicator fun _ ↦ 2 ^ m / ((m : ℝ) + 1) ^ 2

lemma eLpNorm_peak {q : ℝ≥0∞} (hq : 1 ≤ q) (hq' : q ≠ ∞) (m : ℕ) :
    eLpNorm (peak m) q (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
      ENNReal.ofReal (2 ^ m / ((m : ℝ) + 1) ^ 2 * (2⁻¹ ^ m) ^ (1 / q.toReal)) := by
  have hs : Set.Ioo (0 : ℝ) (2⁻¹ ^ m) ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo_right (pow_le_one₀ (by norm_num) (by norm_num))
  rw [peak, eLpNorm_indicator_const measurableSet_Ioo.nullMeasurableSet (zero_lt_one.trans_le hq).ne' hq',
    Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2 hs, Real.volume_Ioo, sub_zero,
    Real.enorm_eq_ofReal (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]

lemma tendsto_eLpNorm_peak {p : ℝ≥0∞} (hp : 1 < p) :
    Tendsto (fun m ↦ eLpNorm (peak m) p (volume.restrict (Set.Ioo (0 : ℝ) 1))) atTop (𝓝 ∞) := by
  have hP : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  set q : ℝ≥0∞ := min p 2 with hq
  have hq1 : 1 < q := lt_min hp (by norm_num)
  have hq2 : q ≠ ∞ := ((min_le_right p 2).trans_lt (by norm_num)).ne
  have hqr : 1 < q.toReal := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq2).2 hq1
  refine tendsto_nhds_top_mono ?_ (.of_forall fun m ↦ eLpNorm_le_eLpNorm_of_exponent_le (min_le_left p 2))
  simp only [← hq, eLpNorm_peak hq1.le hq2]
  refine ENNReal.tendsto_ofReal_nhds_top.2 ?_
  set r : ℝ := 2 * 2⁻¹ ^ (1 / q.toReal) with hr
  have hr1 : 1 < r := by
    have h1 : (2⁻¹ : ℝ) ^ (1 : ℝ) < 2⁻¹ ^ (1 / q.toReal) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) ((div_lt_one (by linarith)).2 hqr)
    rw [Real.rpow_one] at h1
    linarith
  have e (m : ℕ) : (2 : ℝ) ^ m / ((m : ℝ) + 1) ^ 2 * (2⁻¹ ^ m) ^ (1 / q.toReal) = r⁻¹ * ((((m + 1 : ℕ) : ℝ) ^ 2 / r ^ (m + 1))⁻¹) := by
    have h1 : ((2⁻¹ : ℝ) ^ m) ^ (1 / q.toReal) = (2⁻¹ ^ (1 / q.toReal)) ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    have hr0 : r ≠ 0 := by positivity
    rw [h1, div_mul_eq_mul_div, ← mul_pow, ← hr, inv_div, pow_succ]
    push_cast
    field_simp
    ring
  simp only [e]
  refine Tendsto.const_mul_atTop (by positivity) (Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun m ↦ ?_⟩))
  · exact (tendsto_pow_const_div_const_pow_of_one_lt 2 hr1).comp (tendsto_add_atTop_nat 1)
  · exact Set.mem_Ioi.2 (by positivity)

theorem exists_lintegral_iSup_lt_top_forall_not_tendsto_eLpNorm_average_sub :
    ∃ F : ℕ → ℕ → ℝ → ℝ, (∀ m, F m 0 = (Set.Ioo (0 : ℝ) (2⁻¹ ^ m)).indicator fun _ ↦ 2 ^ m / ((m : ℝ) + 1) ^ 2) ∧
      (∀ m k, k ≠ 0 → F m k = 0) ∧ (∀ m k, Measurable (F m k)) ∧
      (∀ x, Tendsto (fun q : ℕ × ℕ ↦ F q.1 q.2 x) (atTop ×ˢ atTop) (𝓝 0)) ∧
      (∫⁻ x in Set.Ioo (0 : ℝ) 1, (⨆ (m : ℕ) (k : ℕ), ‖F m k x‖ₑ)) < ∞ ∧
      ∀ p : ℝ≥0∞, 1 < p → (∀ m k, MemLp (F m k) p (volume.restrict (Set.Ioo (0 : ℝ) 1))) ∧
        Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (F q.1 q.2) p (volume.restrict (Set.Ioo (0 : ℝ) 1))) (atTop ×ˢ atTop) (𝓝 0) ∧
        ∀ g : ℝ → ℝ, AEStronglyMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) 1)) →
          ¬ Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (fun x ↦ (q.2 : ℝ)⁻¹ * ∑ k ∈ Finset.range q.2, F q.1 k (id^[k] x) - g x) p
            (volume.restrict (Set.Ioo (0 : ℝ) 1))) (atTop ×ˢ atTop) (𝓝 0) := by
  have hP : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  let F : ℕ → ℕ → ℝ → ℝ := fun m k ↦ if k = 0 then peak m else 0
  have hF0 (m k : ℕ) (hk : k ≠ 0) : F m k = 0 := by simp [F, hk]
  have hF1 (m : ℕ) : F m 0 = peak m := by simp [F]
  have hpm (m : ℕ) : Measurable (peak m) := measurable_const.indicator measurableSet_Ioo
  have hFm (m k : ℕ) : Measurable (F m k) := by
    rcases eq_or_ne k 0 with rfl | hk
    · exact hF1 m ▸ hpm m
    · exact hF0 m k hk ▸ measurable_zero
  refine ⟨F, hF1, hF0, hFm, tendsto_apply_of_eq_zero hF0, ?_, fun p hp ↦ ?_⟩
  · have h1 (x : ℝ) : (⨆ (m : ℕ) (k : ℕ), ‖F m k x‖ₑ) ≤ ∑' m, ‖peak m x‖ₑ := by
      refine iSup₂_le fun m k ↦ ?_
      rcases eq_or_ne k 0 with rfl | hk
      · rw [hF1]
        exact ENNReal.le_tsum (f := fun m ↦ ‖peak m x‖ₑ) m
      · simp [hF0 m k hk]
    have h2 (m : ℕ) : ∫⁻ x in Set.Ioo (0 : ℝ) 1, ‖peak m x‖ₑ = ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by
      rw [← eLpNorm_one_eq_lintegral_enorm (hpm m).aestronglyMeasurable, eLpNorm_peak le_rfl ENNReal.one_ne_top]
      congr 1
      simp only [ENNReal.toReal_one, div_one, Real.rpow_one, inv_pow]
      push_cast
      field_simp
    have h3 : Summable fun m : ℕ ↦ 1 / ((m + 1 : ℕ) : ℝ) ^ 2 :=
      (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine (lintegral_mono h1).trans_lt ?_
    rw [lintegral_tsum fun m ↦ (hpm m).enorm.aemeasurable]
    simp only [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) h3]
    exact ENNReal.ofReal_lt_top
  · have hF (m k : ℕ) : MemLp (F m k) p (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      rcases eq_or_ne k 0 with rfl | hk
      · rw [hF1]
        exact (memLp_const _).indicator measurableSet_Ioo.nullMeasurableSet
      · rw [hF0 m k hk]
        exact MemLp.zero
    refine ⟨hF, tendsto_eLpNorm_of_eq_zero hF0, fun g _ ↦ not_tendsto_eLpNorm_average_sub_of_tendsto_top hp.le hF0 hF ?_⟩
    simpa only [hF1] using tendsto_eLpNorm_peak hp

end Averages

/-! ### 27.15: rotatable processes -/

section Rotatable

variable {d : ℕ} [NeZero d]

section Spike

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

omit [NeZero d] in
/-- A process that is almost surely `0` at each fixed time is rotatable. -/
lemma isRotatableProcess_of_forall_ae_eq_zero [IsProbabilityMeasure P] [PseudoMetricSpace T] [Preorder T] [Zero T]
    {X : T → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ t, ∀ᵐ ω ∂P, X t ω = 0) : IsRotatableProcess X P := by
  refine Internal.Exchangeability.isRotatableProcess_of_isVersion (X := fun _ _ ↦ 0) (fun t ↦ (hX t).mono fun ω hω ↦ hω.symm)
    ⟨ae_of_all _ fun _ ↦ rfl, fun t ε hε ↦ ?_, fun n s t h _ k f U ↦ ?_⟩
  · simp [hε.ne']
  · simpa using IdentDistrib.refl (μ := P) (f := fun (_ : Ω) (_ : Fin k) ↦ (0 : EuclideanSpace ℝ (Fin d))) aemeasurable_const

/-- A function that is `0` except at one point, which is not isolated, is not continuous. -/
lemma not_continuous_of_eq_zero [TopologicalSpace T] {E : Type*} [TopologicalSpace E] [T2Space E] [Zero E] {f : T → E} {u : T}
    [(𝓝[≠] u).NeBot] (hu : f u ≠ 0) (hf : ∀ t, t ≠ u → f t = 0) : ¬ Continuous f := fun h ↦
  hu (congrFun (h.ext_on (dense_compl_singleton u) continuous_const fun t ht ↦ hf t ht) u)

omit [NeZero d] in
lemma continuous_toEuclideanLin_apply [TopologicalSpace T] (A : Matrix (Fin d) (Fin d) ℝ) {b : T → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ i, Continuous fun t ↦ b t i) : Continuous fun t ↦ Matrix.toEuclideanLin A (b t) := by
  have h : Continuous b := (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi hb)
  exact (LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin A)).comp h

lemma ones_ne_zero : (WithLp.toLp 2 fun _ ↦ 1 : EuclideanSpace ℝ (Fin d)) ≠ 0 := fun h ↦
  one_ne_zero (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v 0) h)

end Spike

theorem exists_isRotatableProcess_forall_not_ae_forall_eq_toEuclideanLin_isBrownianVec :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → I) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ HasLaw U volume P ∧
      (∀ t ω, X t ω = if t ≠ 0 ∧ (t : ℝ) = U ω then WithLp.toLp 2 fun _ ↦ 1 else 0) ∧ (∀ t, Measurable (X t)) ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ t, ∀ᵐ ω ∂P, X t ω = 0) ∧ IsRotatableProcess X P ∧
      ∀ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → Matrix (Fin d) (Fin d) ℝ)
        (B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), MeasurePreserving π P' P → IsBrownianVec B P' →
          ¬ ∀ᵐ ω ∂P', ∀ t, X t (π ω) = Matrix.toEuclideanLin (σ ω) (B t ω) := by
  classical
  let X : ℝ≥0 → I → EuclideanSpace ℝ (Fin d) := fun t ω ↦ if t ≠ 0 ∧ (t : ℝ) = ω then WithLp.toLp 2 fun _ ↦ 1 else 0
  have hX0 (t : ℝ≥0) : ∀ᵐ ω : I, X t ω = 0 := by
    have h : {ω : I | (t : ℝ) = ω}.Subsingleton := fun a ha b hb ↦ Subtype.ext ((Eq.symm ha).trans hb)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h.measure_zero volume)] with ω hω
    exact ite_eq_right fun h' ↦ hω h'.2
  refine ⟨I, inferInstance, volume, id, X, inferInstance, HasLaw.id, fun _ _ ↦ rfl, fun t ↦ ?_, fun ω ↦ by simp [X], hX0,
    isRotatableProcess_of_forall_ae_eq_zero hX0, fun Ω' _ P' π σ B hπ hB h ↦ ?_⟩
  · refine Measurable.ite ?_ measurable_const measurable_const
    exact (MeasurableSet.const _).inter (measurableSet_eq_fun measurable_const measurable_subtype_coe)
  have hP' : IsProbabilityMeasure P' := hB.iIndepFun.isProbabilityMeasure
  have hne : ∀ᵐ ω ∂P', π ω ≠ 0 := hπ.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : I)))
  obtain ⟨ω, h1, h2, h3⟩ := (h.and (hne.and (ae_all_iff.2 fun i ↦ (hB.isBrownianReal i).cont))).exists
  have hu : unitInterval.toNNReal (π ω) ≠ 0 := fun h' ↦ h2 (Subtype.ext (congrArg NNReal.toReal h'))
  refine not_continuous_of_eq_zero (f := fun t ↦ X t (π ω)) (u := unitInterval.toNNReal (π ω)) ?_ (fun t ht ↦ ?_) ?_
  · simpa [X, hu] using ones_ne_zero (d := d)
  · exact ite_eq_right fun h' ↦ ht (NNReal.coe_injective h'.2)
  · simpa only [h1] using continuous_toEuclideanLin_apply (σ ω) h3

theorem exists_isRotatableProcess_forall_not_ae_forall_eq_toEuclideanLin_isBrownianVecOnUnitInterval :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U : Ω → I) (X : I → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ HasLaw U volume P ∧
      (∀ t ω, X t ω = if t ≠ 0 ∧ t = U ω then WithLp.toLp 2 fun _ ↦ 1 else 0) ∧ (∀ t, Measurable (X t)) ∧ (∀ ω, X 0 ω = 0) ∧
      (∀ t, ∀ᵐ ω ∂P, X t ω = 0) ∧ IsRotatableProcess X P ∧
      ∀ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (σ : Ω' → Matrix (Fin d) (Fin d) ℝ)
        (B : I → Ω' → EuclideanSpace ℝ (Fin d)), MeasurePreserving π P' P → IsBrownianVecOnUnitInterval B P' →
          ¬ ∀ᵐ ω ∂P', ∀ t, X t (π ω) = Matrix.toEuclideanLin (σ ω) (B t ω) := by
  classical
  let X : I → I → EuclideanSpace ℝ (Fin d) := fun t ω ↦ if t ≠ 0 ∧ t = ω then WithLp.toLp 2 fun _ ↦ 1 else 0
  have hX0 (t : I) : ∀ᵐ ω : I, X t ω = 0 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure I)) t)] with ω hω
    exact ite_eq_right fun h' ↦ hω h'.2.symm
  refine ⟨I, inferInstance, volume, id, X, inferInstance, HasLaw.id, fun _ _ ↦ rfl, fun t ↦ ?_, fun ω ↦ by simp [X], hX0,
    isRotatableProcess_of_forall_ae_eq_zero hX0, fun Ω' _ P' π σ B hπ hB h ↦ ?_⟩
  · refine Measurable.ite ?_ measurable_const measurable_const
    exact (MeasurableSet.const _).inter (measurableSet_eq_fun measurable_const measurable_id)
  have hP' : IsProbabilityMeasure P' := hB.iIndepFun.isProbabilityMeasure
  have hne : ∀ᵐ ω ∂P', π ω ≠ 0 := hπ.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : I)))
  obtain ⟨ω, h1, h2, h3⟩ := (h.and (hne.and (ae_all_iff.2 fun i ↦ (hB.isBrownianReal i).cont))).exists
  refine not_continuous_of_eq_zero (f := fun t ↦ X t (π ω)) (u := π ω) ?_ (fun t ht ↦ ?_) ?_
  · simpa [X, h2] using ones_ne_zero (d := d)
  · exact ite_eq_right fun h' ↦ ht h'.2
  · simpa only [h1] using continuous_toEuclideanLin_apply (σ ω) h3

section Sign

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {G : T → Ω → EuclideanSpace ℝ (Fin d)}

open scoped Matrix in
/-- For the sign `σ` of the nondegenerate centered Gaussian variable `G_r^0`, the families `σ G` and
`G` have different laws, but `σ σᵀ = 1`. -/
lemma sign_matrix_spec {v : ℝ≥0} (hv : v ≠ 0) (hGm : ∀ t, Measurable (G t)) {r : T} (hG : HasLaw (fun ω ↦ G r ω 0) (gaussianReal 0 v) P) :
    Measurable (fun ω ↦ if 0 ≤ G r ω 0 then (1 : Matrix (Fin d) (Fin d) ℝ) else -1) ∧
      (∀ ω, (if 0 ≤ G r ω 0 then (1 : Matrix (Fin d) (Fin d) ℝ) else -1) * (if 0 ≤ G r ω 0 then (1 : Matrix (Fin d) (Fin d) ℝ) else -1)ᵀ =
        (1 : Matrix (Fin d) (Fin d) ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ) ∧
        ¬ IdentDistrib (fun ω t ↦ Matrix.toEuclideanLin (if 0 ≤ G r ω 0 then (1 : Matrix (Fin d) (Fin d) ℝ) else -1) (G t ω))
          (fun ω t ↦ Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) (G t ω)) P P := by
  have hm : Measurable fun ω ↦ G r ω 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).continuous.measurable.comp (hGm r)
  refine ⟨Measurable.ite (measurableSet_le measurable_const hm) measurable_const measurable_const, fun ω ↦ by split_ifs <;> simp, fun h ↦ ?_⟩
  have hs : MeasurableSet {x : T → EuclideanSpace ℝ (Fin d) | x r 0 < 0} :=
    measurableSet_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin d)).continuous.measurable.comp (measurable_pi_apply r)) measurable_const
  have h1 := h.measure_mem_eq hs
  have e1 : (fun ω t ↦ Matrix.toEuclideanLin (if 0 ≤ G r ω 0 then (1 : Matrix (Fin d) (Fin d) ℝ) else -1) (G t ω)) ⁻¹'
      {x | x r 0 < 0} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω
    split_ifs at hω with h0
    · simp at hω
      linarith
    · simp at hω
      linarith
  have e2 : (fun ω t ↦ Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) (G t ω)) ⁻¹' {x | x r 0 < 0} =
      (fun ω ↦ G r ω 0) ⁻¹' Set.Iio 0 := by
    ext ω
    simp
  rw [e1, e2, measure_empty, ← Measure.map_apply_of_aemeasurable hG.aemeasurable measurableSet_Iio, hG.map_eq] at h1
  have h2 := gaussianReal_absolutelyContinuous' 0 hv h1.symm
  simp at h2

end Sign

open scoped Matrix in
theorem exists_mul_transpose_eq_not_identDistrib_toEuclideanLin_isStandardGaussianSequence :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (σ σ₁ : Ω → Matrix (Fin d) (Fin d) ℝ) (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ (∀ n, Measurable (ζ n)) ∧ IsStandardGaussianSequence ζ P ∧ Measurable σ ∧
      (∀ ω, σ ω = if 0 ≤ ζ 0 ω 0 then 1 else -1) ∧ (∀ ω, σ₁ ω = 1) ∧ (∀ ω, σ ω * (σ ω)ᵀ = σ₁ ω * (σ₁ ω)ᵀ) ∧
        ¬ IdentDistrib (fun ω n ↦ Matrix.toEuclideanLin (σ ω) (ζ n ω)) (fun ω n ↦ Matrix.toEuclideanLin (σ₁ ω) (ζ n ω)) P P := by
  let P : Measure (ℕ × Fin d → ℝ) := Measure.infinitePi fun _ ↦ gaussianReal 0 1
  let ζ : ℕ → (ℕ × Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := fun n ω ↦ WithLp.toLp 2 fun k ↦ ω (n, k)
  have hζm (n : ℕ) : Measurable (ζ n) :=
    (WithLp.measurable_toLp (p := 2) (X := Fin d → ℝ)).comp (measurable_pi_iff.2 fun k ↦ measurable_pi_apply (n, k))
  have hζ : IsStandardGaussianSequence ζ P :=
    ⟨fun n k ↦ ⟨(measurable_pi_apply (n, k)).aemeasurable, Measure.infinitePi_map_eval (μ := fun _ : ℕ × Fin d ↦ gaussianReal 0 1) (n, k)⟩,
      iIndepFun_infinitePi (P := fun _ : ℕ × Fin d ↦ gaussianReal 0 1) (X := fun _ ↦ id) fun _ ↦ measurable_id⟩
  obtain ⟨h1, h2, h3⟩ := sign_matrix_spec one_ne_zero hζm (hζ.hasLaw 0 0)
  exact ⟨_, inferInstance, P, _, fun _ ↦ 1, ζ, inferInstance, hζm, hζ, h1, fun _ ↦ rfl, fun _ ↦ rfl, h2, h3⟩

open scoped Matrix in
theorem exists_mul_transpose_eq_not_identDistrib_toEuclideanLin_isBrownianVec :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (σ σ₁ : Ω → Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (B t)) ∧ IsBrownianVec B P ∧ Measurable σ ∧
      (∀ ω, σ ω = if 0 ≤ B 1 ω 0 then 1 else -1) ∧ (∀ ω, σ₁ ω = 1) ∧ (∀ ω, σ ω * (σ ω)ᵀ = σ₁ ω * (σ₁ ω)ᵀ) ∧
        ¬ IdentDistrib (fun ω t ↦ Matrix.toEuclideanLin (σ ω) (B t ω)) (fun ω t ↦ Matrix.toEuclideanLin (σ₁ ω) (B t ω)) P P := by
  obtain ⟨Ω, mΩ, P, B, hP, hBm, -, -, hB⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous d
  obtain ⟨h1, h2, h3⟩ := sign_matrix_spec one_ne_zero hBm ((hB.isBrownianReal 0).toIsPreBrownianReal.hasLaw_eval 1)
  exact ⟨Ω, mΩ, P, _, fun _ ↦ 1, B, hP, hBm, hB, h1, fun _ ↦ rfl, fun _ ↦ rfl, h2, h3⟩

open scoped Matrix in
theorem exists_mul_transpose_eq_not_identDistrib_toEuclideanLin_isBrownianVecOnUnitInterval :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (σ σ₁ : Ω → Matrix (Fin d) (Fin d) ℝ) (B : I → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (B t)) ∧ IsBrownianVecOnUnitInterval B P ∧ Measurable σ ∧
      (∀ ω, σ ω = if 0 ≤ B 1 ω 0 then 1 else -1) ∧ (∀ ω, σ₁ ω = 1) ∧ (∀ ω, σ ω * (σ ω)ᵀ = σ₁ ω * (σ₁ ω)ᵀ) ∧
        ¬ IdentDistrib (fun ω t ↦ Matrix.toEuclideanLin (σ ω) (B t ω)) (fun ω t ↦ Matrix.toEuclideanLin (σ₁ ω) (B t ω)) P P := by
  obtain ⟨Ω, mΩ, P, B₀, hP, hB₀m, -, -, hB₀⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous d
  let B : I → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ B₀ (unitInterval.toNNReal t) ω
  have hBm (t : I) : Measurable (B t) := hB₀m _
  have hB : IsBrownianVecOnUnitInterval B P := by
    refine ⟨fun i ↦ ?_, hB₀.iIndepFun.comp (fun _ f t ↦ f (unitInterval.toNNReal t)) fun _ ↦
      measurable_pi_iff.2 fun t ↦ measurable_pi_apply (unitInterval.toNNReal t)⟩
    have hBi := (hB₀.isBrownianReal i).toIsPreBrownianReal
    refine ⟨hBi.isGaussianProcess.comp_right unitInterval.toNNReal, fun t ↦ hBi.integral_eval _, fun s t ↦ ?_, ?_⟩
    · simpa using hBi.covariance_eval (unitInterval.toNNReal s) (unitInterval.toNNReal t)
    · filter_upwards [(hB₀.isBrownianReal i).cont] with ω hω
      exact hω.comp unitInterval.toNNReal_continuous
  obtain ⟨h1, h2, h3⟩ := sign_matrix_spec (r := (1 : I)) (by simp) hBm
    ((hB₀.isBrownianReal 0).toIsPreBrownianReal.hasLaw_eval (unitInterval.toNNReal 1))
  exact ⟨Ω, mΩ, P, _, fun _ ↦ 1, B, hP, hBm, hB, h1, fun _ ↦ rfl, fun _ ↦ rfl, h2, h3⟩

end Rotatable

end Kallenberg.Internal.Counterexamples.AverageRotation
