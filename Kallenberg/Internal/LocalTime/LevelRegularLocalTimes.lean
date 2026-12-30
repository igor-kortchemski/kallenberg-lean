/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Kallenberg.LocalTime.Definitions
public import Kallenberg.Internal.LocalTime.LeftSignOccupationMeasure
public import Kallenberg.Process.LawsAndPaths
public import Kallenberg.StochasticCalculus.Inequalities
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.StochasticCalculus.LocalMartingales
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.StochasticCalculus.QuadraticVariation
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral

/-! # Auxiliary results: A version of the local times regular in the level

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.LevelRegularity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.LocalTime

open Kallenberg.Internal.StochasticCalculus

/-! ### A test function with a small derivative -/

section TestFunction

/-- For `h > 0` there is a function of class `C²` with derivative at most `h` in absolute value, and
with a second derivative which is nonnegative, and at least `1 / 3` on `(x, x + h]`. -/
private lemma exists_contDiff_deriv_le (x : ℝ) {h : ℝ} (hh : 0 < h) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ (∀ u, |deriv f u| ≤ h) ∧ (∀ u, 0 ≤ deriv (deriv f) u) ∧
      ∀ u, x < u → u ≤ x + h → 1 / 3 ≤ deriv (deriv f) u := by
  let r : ℝ → ℝ := fun u ↦ √(h ^ 2 + (u - x) ^ 2)
  have hpos (u : ℝ) : 0 < h ^ 2 + (u - x) ^ 2 := by positivity
  have hr (u : ℝ) : 0 < r u := Real.sqrt_pos.2 (hpos u)
  have hr2 (u : ℝ) : r u ^ 2 = h ^ 2 + (u - x) ^ 2 := Real.sq_sqrt (hpos u).le
  have hdr (u : ℝ) : HasDerivAt r ((u - x) / r u) u := by
    have h1 : HasDerivAt (fun u : ℝ ↦ h ^ 2 + (u - x) ^ 2) (2 * (u - x)) u := by
      have h2 := (((hasDerivAt_id u).sub_const x).pow 2).const_add (h ^ 2)
      simpa using h2
    have h3 := h1.sqrt (hpos u).ne'
    convert h3 using 1
    exact (mul_div_mul_left _ _ two_ne_zero).symm
  have hd1 : deriv (fun u ↦ h * r u) = fun u ↦ h * ((u - x) / r u) :=
    funext fun u ↦ ((hdr u).const_mul h).deriv
  have hd2 (u : ℝ) : deriv (deriv fun u ↦ h * r u) u = h ^ 3 / r u ^ 3 := by
    rw [hd1]
    have h1 := ((((hasDerivAt_id u).sub_const x).div (hdr u) (hr u).ne').const_mul h).deriv
    refine h1.trans ?_
    have h2 := (hr u).ne'
    have h3 : (u - x) ^ 2 = r u ^ 2 - h ^ 2 := by linarith [hr2 u]
    simp only [id]
    field_simp
    linear_combination (-1 : ℝ) * h3
  refine ⟨fun u ↦ h * r u, ?_, fun u ↦ ?_, fun u ↦ ?_, fun u h1 h2 ↦ ?_⟩
  · refine contDiff_const.mul (ContDiff.sqrt ?_ fun u ↦ (hpos u).ne')
    fun_prop
  · rw [hd1]
    dsimp only
    rw [abs_mul, abs_of_pos hh, abs_div, abs_of_pos (hr u)]
    refine mul_le_of_le_one_right hh.le ((div_le_one (hr u)).2 (Real.abs_le_sqrt ?_))
    nlinarith
  · rw [hd2]
    have := hr u
    positivity
  · rw [hd2, div_le_div_iff₀ (by norm_num) (pow_pos (hr u) 3)]
    have h3 : r u ^ 2 ≤ 2 * h ^ 2 := by
      rw [hr2]
      nlinarith
    have h4 : r u ≤ 3 / 2 * h := by
      refine abs_le_of_sq_le_sq' (by nlinarith) (by positivity) |>.2
    have h5 := mul_le_mul h4 h3 (sq_nonneg _) (by positivity)
    nlinarith

end TestFunction

/-! ### Limits in the level, for one path -/

section Path

/-- The left-continuous sign of `z - b` is right-continuous in the level `b`. -/
private lemma tendsto_leftSign_sub_right (z a : ℝ) :
    Tendsto (fun b ↦ Real.leftSign (z - b)) (𝓝[>] a) (𝓝 (Real.leftSign (z - a))) := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_ge a z with h | h
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h)] with b hb
    have hb' : b < z := hb
    simp [Real.leftSign, h, hb']
  · filter_upwards [self_mem_nhdsWithin] with b hb
    have hb' : a < b := hb
    simp [Real.leftSign, not_lt.2 h, not_lt.2 (h.trans hb'.le)]

/-- The left limit in the level `b` of the left-continuous sign of `z - b`. -/
private lemma tendsto_leftSign_sub_left (z a : ℝ) :
    Tendsto (fun b ↦ Real.leftSign (z - b)) (𝓝[<] a)
      (𝓝 (Real.leftSign (z - a) + 2 * ({a} : Set ℝ).indicator 1 z)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_trichotomy z a with h | h | h
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with b hb
    have hb' : z < b := hb
    simp [Real.leftSign, not_lt.2 h.le, not_lt.2 hb'.le, h.ne]
  · subst h
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hb' : b < z := hb
    simp only [Real.leftSign, sub_self, lt_irrefl, ite_false, Set.indicator_of_mem (Set.mem_singleton z), sub_pos, hb', ite_true,
      Pi.one_apply]
    norm_num
  · filter_upwards [self_mem_nhdsWithin] with b hb
    have hb' : b < z := (show b < a from hb).trans h
    simp [Real.leftSign, h, hb', h.ne']

/-- For a path `α` of locally finite variation, a limit in the level of the integrands
`leftSign (y - b)`, at each time, gives a limit of the integrals, uniformly on bounded time
intervals. -/
private lemma tendstoUniformlyOn_pathIntegral_leftSign {y α w : ℝ≥0 → ℝ} (hy : Measurable y)
    (hα : LocallyBoundedVariationOn α Set.univ) (hrc : IsRightContinuous α) {l : Filter ℝ} [l.IsCountablyGenerated]
    (hlim : ∀ s, Tendsto (fun b ↦ Real.leftSign (y s - b)) l (𝓝 (w s))) (T : ℝ≥0) :
    TendstoUniformlyOn (fun b t ↦ pathIntegral (fun s ↦ Real.leftSign (y s - b)) α t) (fun t ↦ pathIntegral w α t) l (Set.Iic T) := by
  refine tendstoUniformlyOn_of_seq_tendstoUniformlyOn fun b hb ↦ ?_
  have h1 := (tendsto_pathIntegral_of_dominated (t := T) hα hrc (v := fun n s ↦ Real.leftSign (y s - b n)) (w := w) (g := fun _ ↦ 1)
    (fun n ↦ (measurable_real_leftSign.comp (hy.sub_const _)).aestronglyMeasurable)
    (integrableOn_const (pathVariationMeasure_Ioc_lt_top hα hrc T).ne)
    (fun n ↦ .of_forall fun s ↦ (abs_real_leftSign _).le) (.of_forall fun s ↦ (hlim s).comp hb)).1
  rw [EMetric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 h1).2 ε hε] with n hn t ht
  refine lt_of_le_of_lt ?_ hn
  rw [edist_comm, edist_eq_enorm_sub]
  exact le_iSup₂ (f := fun s (_ : s ≤ T) ↦ ‖pathIntegral (fun s ↦ Real.leftSign (y s - b n)) α s - pathIntegral w α s‖ₑ) t ht

/-- A function continuous in the level and the time together is continuous in the level, uniformly
on bounded time intervals. -/
private lemma tendstoUniformlyOn_of_continuous {H : ℝ → ℝ≥0 → ℝ} (hH : Continuous fun p : ℝ × ℝ≥0 ↦ H p.1 p.2) (a : ℝ) (T : ℝ≥0)
    {l : Filter ℝ} (hl : l ≤ 𝓝 a) : TendstoUniformlyOn H (H a) l (Set.Iic T) := by
  have hc : CompactSpace (Set.Iic T) := by
    rw [← isCompact_iff_compactSpace, show Set.Iic T = Set.Icc 0 T from Set.ext fun s ↦ by simp]
    exact isCompact_Icc
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  have h := Continuous.tendstoUniformly (fun b (t : Set.Iic T) ↦ H b t)
    (hH.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) a
  exact fun v hv ↦ (h v hv).filter_mono hl

variable {y α : ℝ≥0 → ℝ} {J : ℝ → ℝ≥0 → ℝ}

/-- Step for Theorem 29.4 of [kallenberg2021], for one path: if `J` is continuous in the level and
the time together, and `α` has locally finite variation, then
`|y_t - b| - |y_0 - b| - J b t - ∫_0^t sgn (y - b) dα` is right-continuous in the level `b`,
uniformly on bounded time intervals. -/
theorem tendstoUniformlyOn_tanaka_right (hy : Continuous y) (hα : LocallyBoundedVariationOn α Set.univ) (hrc : IsRightContinuous α)
    (hJ : Continuous fun p : ℝ × ℝ≥0 ↦ J p.1 p.2) (a : ℝ) (T : ℝ≥0) :
    TendstoUniformlyOn (fun b t ↦ |y t - b| - |y 0 - b| - J b t - pathIntegral (fun s ↦ Real.leftSign (y s - b)) α t)
      (fun t ↦ |y t - a| - |y 0 - a| - J a t - pathIntegral (fun s ↦ Real.leftSign (y s - a)) α t) (𝓝[>] a) (Set.Iic T) := by
  have h1 := tendstoUniformlyOn_of_continuous (H := fun b t ↦ |y t - b| - |y 0 - b| - J b t) (by fun_prop) a T
    (nhdsWithin_le_nhds (s := Set.Ioi a))
  exact h1.sub (tendstoUniformlyOn_pathIntegral_leftSign hy.measurable hα hrc (fun s ↦ tendsto_leftSign_sub_right (y s) a) T)

/-- Step for Theorem 29.4 of [kallenberg2021], for one path: if `J` is continuous in the level and
the time together, and `α` has locally finite variation, then
`|y_t - b| - |y_0 - b| - J b t - ∫_0^t sgn (y - b) dα` has a left limit at the level `a`, uniformly
on bounded time intervals. The limit is the value at `a` minus `2 ∫_0^t 1 {y = a} dα`. -/
theorem tendstoUniformlyOn_tanaka_left (hy : Continuous y) (hα : LocallyBoundedVariationOn α Set.univ) (hrc : IsRightContinuous α)
    (hJ : Continuous fun p : ℝ × ℝ≥0 ↦ J p.1 p.2) (a : ℝ) (T : ℝ≥0) :
    TendstoUniformlyOn (fun b t ↦ |y t - b| - |y 0 - b| - J b t - pathIntegral (fun s ↦ Real.leftSign (y s - b)) α t)
      (fun t ↦ |y t - a| - |y 0 - a| - J a t - pathIntegral (fun s ↦ Real.leftSign (y s - a)) α t -
        2 * pathIntegral (fun s ↦ ({a} : Set ℝ).indicator 1 (y s)) α t) (𝓝[<] a) (Set.Iic T) := by
  have h1 := tendstoUniformlyOn_of_continuous (H := fun b t ↦ |y t - b| - |y 0 - b| - J b t) (by fun_prop) a T
    (nhdsWithin_le_nhds (s := Set.Iio a))
  refine (h1.sub (tendstoUniformlyOn_pathIntegral_leftSign hy.measurable hα hrc
    (fun s ↦ tendsto_leftSign_sub_left (y s) a) T)).congr_right fun t _ ↦ ?_
  have hfin := (pathVariationMeasure_Ioc_lt_top hα hrc t).ne
  have h2 : IntegrableOn (fun s ↦ Real.leftSign (y s - a)) (Set.Ioc 0 t) (pathVariationMeasure α) :=
    Measure.integrableOn_of_bounded (M := 1) hfin
      (measurable_real_leftSign.comp (hy.measurable.sub_const _)).aestronglyMeasurable
      (.of_forall fun s ↦ (abs_real_leftSign _).le)
  have h3 : IntegrableOn (fun s ↦ 2 * ({a} : Set ℝ).indicator (1 : ℝ → ℝ) (y s)) (Set.Ioc 0 t) (pathVariationMeasure α) :=
    Measure.integrableOn_of_bounded (M := 2) hfin
      (((measurable_one.indicator (measurableSet_singleton a)).comp hy.measurable).const_mul 2).aestronglyMeasurable
      (.of_forall fun s ↦ by by_cases h : y s = a <;> simp [h])
  simp only [Pi.sub_apply]
  rw [pathIntegral_add hα hrc h2 h3, pathIntegral_const_mul]
  ring

end Path

/-! ### Gluing continuous versions -/

section Glue

/-- Continuous versions on the intervals `[0, n]`, which agree with one function `j` at rational
levels up to times `σ n → ∞`, are pieces of one function continuous in the level and the time
together. -/
private lemma exists_glue {σ : ℕ → WithTop ℝ≥0} (hσ : Tendsto σ atTop (𝓝 ⊤)) {j : ℝ → ℝ≥0 → ℝ}
    {Y : ∀ n : ℕ, ℝ → C(Set.Icc (0 : ℝ≥0) n, ℝ)} (hY : ∀ n, Continuous (Y n))
    (hj : ∀ (n : ℕ) (q : ℚ) (t : Set.Icc (0 : ℝ≥0) n), (t.1 : WithTop ℝ≥0) ≤ σ n → Y n q t = j q t) :
    ∃ F : ℝ → ℝ≥0 → ℝ, (Continuous fun p : ℝ × ℝ≥0 ↦ F p.1 p.2) ∧
      ∀ (n : ℕ) (a : ℝ) (t : Set.Icc (0 : ℝ≥0) n), (t.1 : WithTop ℝ≥0) ≤ σ n → F a t = Y n a t := by
  have hex (t : ℝ≥0) : ∃ n : ℕ, t < n ∧ (t : WithTop ℝ≥0) < σ n := by
    obtain ⟨N, hN⟩ := exists_nat_gt t
    obtain ⟨n, hn, hNn⟩ := ((hσ.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).and (eventually_ge_atTop N)).exists
    exact ⟨n, hN.trans_le (Nat.cast_le.2 hNn), hn⟩
  choose ν hν1 hν2 using hex
  have hagree (n : ℕ) (a : ℝ) (t : Set.Icc (0 : ℝ≥0) n) (ht : (t.1 : WithTop ℝ≥0) ≤ σ n) :
      Y (ν t) a ⟨t, zero_le, (hν1 t).le⟩ = Y n a t := by
    have h1 : Continuous fun a ↦ Y (ν t) a ⟨t, zero_le, (hν1 t).le⟩ := (hY _).eval_const _
    have h2 : Continuous fun a ↦ Y n a t := (hY n).eval_const _
    refine congrFun (Rat.denseRange_cast.equalizer h1 h2 (funext fun q ↦ ?_)) a
    exact (hj _ q _ (hν2 t).le).trans (hj n q t ht).symm
  refine ⟨fun a t ↦ Y (ν t) a ⟨t, zero_le, (hν1 t).le⟩, ?_, hagree⟩
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, p.2 + 1 < n ∧ ((p.2 + 1 : ℝ≥0) : WithTop ℝ≥0) < σ n := ⟨_, hν1 _, hν2 _⟩
  have hc : Continuous fun q : ℝ × ℝ≥0 ↦ Y n q.1 (Set.projIcc 0 (n : ℝ≥0) zero_le q.2) :=
    ((hY n).comp continuous_fst).eval (continuous_projIcc.comp continuous_snd)
  refine hc.continuousAt.congr ?_
  have hnear : ∀ᶠ q : ℝ × ℝ≥0 in 𝓝 p, q.2 < p.2 + 1 :=
    continuous_snd.continuousAt.eventually (Iio_mem_nhds (lt_add_one p.2))
  filter_upwards [hnear] with q hq
  have hqn : q.2 ∈ Set.Icc (0 : ℝ≥0) n := ⟨zero_le, (hq.trans hn1).le⟩
  rw [Set.projIcc_of_mem _ hqn]
  exact (hagree n q.1 ⟨q.2, hqn⟩ ((WithTop.coe_lt_coe.2 hq).trans hn2).le).symm

end Glue

/-! ### The moment bound -/

section Moments

/-- A real path stopped at `τ`, bounded by `c` up to the time `τ`, has terminal value at most `c`.
-/
private lemma terminalValue_stoppedProcess_le {Ω : Type*} {V : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} {c : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → ENNReal.ofReal (V t ω) ≤ c) : terminalValue (stoppedProcess V τ) ω ≤ c :=
  iSup_le fun t ↦ h _ (by rw [coe_untopA_min]; exact min_le_right _ _)

/-- Up to the time `τ`, a path is at most the supremum of the path stopped at `τ`. -/
private lemma enorm_le_totalSup_stoppedProcess {Ω : Type*} {V : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} {t : ℝ≥0}
    (h : (t : WithTop ℝ≥0) ≤ τ ω) : ‖V t ω‖ₑ ≤ totalSup (stoppedProcess V τ) ω := by
  refine le_trans (le_of_eq ?_) (le_iSup (fun t ↦ ‖stoppedProcess V τ t ω‖ₑ) t)
  rw [stoppedProcess_eq_of_le h]

/-- The integral of a function bounded by `C` is at most `C` times the variation of the path. -/
private lemma abs_pathIntegral_le {x v : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hv : Measurable v) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ s, |v s| ≤ C) (t : ℝ≥0) : |pathIntegral v x t| ≤ C * pathVariation x t := by
  have hfin := (pathVariationMeasure_Ioc_lt_top hx hrc t).ne
  have h1 := (pathIntegral_spec hx hrc).2.2.1 v t
    (Measure.integrableOn_of_bounded (M := C) hfin hv.aestronglyMeasurable (.of_forall hC))
  have h2 : ∫⁻ s in Set.Ioc 0 t, ‖v s‖ₑ ∂pathVariationMeasure x ≤ ENNReal.ofReal (C * pathVariation x t) := by
    refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal C) fun s ↦ ?_).trans ?_
    · rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hC s)
    · rw [setLIntegral_const, (pathIntegral_spec hx hrc).1, ← ofReal_pathVariation hx, ENNReal.ofReal_mul hC0]
  rw [Real.enorm_eq_ofReal_abs] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 (pathVariation_nonneg x t))).1 (h1.trans h2)

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The composition of a bounded measurable function with an adapted process with continuous paths
is in `L(M)` and `L(A)` for every canonical decomposition `X = M + A`. -/
private lemma integrand_comp (h𝓕 : 𝓕.IsCompleteFor P) {X M A : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hXc : ∀ ω, Continuous fun t ↦ X t ω) {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ u, |g u| ≤ C) :
    IsMartingaleIntegrand 𝓕 P M (fun t ω ↦ g (X t ω)) ∧ IsVariationIntegrand 𝓕 P A fun t ω ↦ g (X t ω) := by
  have hp : IsStronglyProgressive 𝓕 fun t ω ↦ g (X t ω) := fun t ↦
    (hg.comp ((hX.adapted.stronglyAdapted.isStronglyProgressive_of_continuous hXc) t).measurable).stronglyMeasurable
  have hQ := (isCovariation_covariation h𝓕 hX.isContinuousLocalMartingale hX.isContinuousLocalMartingale).1
  exact (isSemimartingaleIntegrand_iff h𝓕 hX hQ hp).1.1
    (isSemimartingaleIntegrand_of_bounded h𝓕 ⟨M, A, hX⟩ hp (.of_forall fun ω _ ↦ ⟨C, fun s _ ↦ hC (X s ω)⟩))

/-- Step for Theorem 29.4 of [kallenberg2021]: if `X - X_0`, `[M]` and the variation of `A` are at
most `N` up to the time `τ`, the martingale integrals of `sgn (X - x)` and `sgn (X - y)`, stopped at
`τ`, differ in the supremum norm by a variable with fourth moment at most `C |x - y|²`. -/
private lemma exists_moment_bound (h𝓕 : 𝓕.IsCompleteFor P) {X M A Q : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hAc : ∀ ω, Continuous fun t ↦ A t ω) (hAv : ∀ ω, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ)
    (hQ : IsCovariation 𝓕 P M M Q) (hQi : IsIncreasingProcess 𝓕 Q)
    {J : ℝ → ℝ≥0 → Ω → ℝ} (hJ : ∀ a, IsStochasticIntegral 𝓕 P M (fun t ω ↦ Real.leftSign (X t ω - a)) (J a))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (N : ℝ≥0)
    (hτN : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ ω →
      |X t ω - X 0 ω| ≤ N ∧ Q t ω ≤ N ∧ pathVariation (fun s ↦ A s ω) t ≤ N) :
    ∃ C : ℝ≥0, ∀ x y : ℝ,
      ∫⁻ ω, totalSup (stoppedProcess (fun t ω ↦ J x t ω - J y t ω) τ) ω ^ (4 : ℝ) ∂P ≤ C * edist x y ^ (2 : ℝ) := by
  have hM := hX.isContinuousLocalMartingale
  obtain ⟨c₂, -, h₂⟩ := exists_lintegral_totalSup_rpow_le.{u} (p := 2) two_pos
  obtain ⟨c₄, -, h₄⟩ := exists_lintegral_totalSup_rpow_le.{u} (p := 4) four_pos
  have hQrc (ω : Ω) : IsRightContinuous fun t ↦ Q t ω := hQi.isRightContinuous ω
  have hQv (ω : Ω) : LocallyBoundedVariationOn (fun t ↦ Q t ω) Set.univ := locallyBoundedVariationOn_of_monotone (hQi.mono ω)
  have hQint (ω : Ω) (v : ℝ≥0 → ℝ) (t : ℝ≥0) :
      pathIntegral v (fun s ↦ Q s ω) t = ∫ s in Set.Ioc 0 t, v s ∂pathMeasure fun s ↦ Q s ω :=
    ((pathIntegral_spec (hQv ω) (hQrc ω)).2.2.2 (hQi.mono ω)).2 v t
  have hQvar (ω : Ω) (t : ℝ≥0) : pathVariation (fun s ↦ Q s ω) t ≤ Q t ω := by
    have h1 := (((hQi.mono ω).monotoneOn Set.univ).eVariationOn_eq (Set.mem_univ 0) (Set.mem_univ t)).le
    rw [Set.univ_inter, hQi.zero ω, sub_zero] at h1
    have h2 : 0 ≤ Q t ω := (hQi.zero ω).symm.le.trans (hQi.mono ω zero_le)
    exact ENNReal.toReal_le_of_le_ofReal h2 h1
  let C : ℝ≥0 := c₄ * (2 * (48 ^ 2 * N ^ 2 + 24 ^ 2 * (c₂ * N)))
  have key (x y : ℝ) (hxy : x < y) :
      ∫⁻ ω, totalSup (stoppedProcess (fun t ω ↦ J x t ω - J y t ω) τ) ω ^ (4 : ℝ) ∂P ≤ C * edist x y ^ (2 : ℝ) := by
    obtain ⟨h, hh⟩ : ∃ h, h = y - x := ⟨_, rfl⟩
    have hh0 : 0 < h := by rw [hh]; exact sub_pos.2 hxy
    obtain ⟨f, hf, hf1, hf2, hf3⟩ := exists_contDiff_deriv_le x hh0
    have hfc1 : Continuous (deriv f) := hf.continuous_deriv one_le_two
    have hfc2 : Continuous (deriv (deriv f)) := by
      have hd1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
      exact hd1.continuous_deriv_one
    have hflip (u v : ℝ) : |f u - f v| ≤ h * |u - v| := by
      have h1 := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := f) (C := h) (x := v) (y := u)
        (fun z _ ↦ (hf.differentiable (by norm_num)) z) (fun z _ ↦ hf1 z) (Set.mem_univ _) (Set.mem_univ _)
      simpa only [Real.norm_eq_abs] using h1
    -- the integral of `f' (X)`
    obtain ⟨hV1, hV2⟩ := integrand_comp h𝓕 hX hXc hfc1.measurable hf1
    obtain ⟨K, hK, -⟩ := exists_isStochasticIntegral h𝓕 hM hV1
    have hito := ito_formula_real h𝓕 hf (isSemimartingaleIntegral_iff h𝓕 hX hK hV2).1 ⟨M, A, M, A, hX, hX, hQ⟩
    have hKK := (isCovariation_stoppedProcess h𝓕 hK.isContinuousLocalMartingale hK.isContinuousLocalMartingale
      (isCovariation_isStochasticIntegral h𝓕 hK hK hQ) hτ).2
    have hKb : ∫⁻ ω, totalSup (stoppedProcess K τ) ω ^ (2 : ℝ) ∂P ≤ c₂ * ENNReal.ofReal (h ^ 2 * N) := by
      refine (h₂ Ω m P 𝓕 h𝓕 _ _ (isContinuousLocalMartingale_stoppedProcess h𝓕 hK.isContinuousLocalMartingale hτ) ?_ hKK).1.trans ?_
      · filter_upwards [hK.zero] with ω hω
        rw [stoppedProcess_zero_time, hω]
      · gcongr
        rw [show (2 / 2 : ℝ) = 1 by norm_num]
        simp only [ENNReal.rpow_one]
        refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (h ^ 2 * N)) fun ω ↦ ?_).trans (by simp)
        refine terminalValue_stoppedProcess_le fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
        have hm : Measurable fun s ↦ deriv f (X s ω) * deriv f (X s ω) := by
          have := (hfc1.comp (hXc ω)).measurable
          exact this.mul this
        refine (le_abs_self _).trans ((abs_pathIntegral_le (hQv ω) (hQrc ω) hm (sq_nonneg h) (fun s ↦ ?_) t).trans ?_)
        · rw [abs_mul, sq]
          exact mul_le_mul (hf1 _) (hf1 _) (abs_nonneg _) hh0.le
        · exact mul_le_mul_of_nonneg_left ((hQvar ω t).trans (hτN ω t ht).2.1) (sq_nonneg h)
    -- the difference of the integrals of the signs
    have hD := isStochasticIntegral_linear_integrand h𝓕 (hJ x) (hJ y) 1 (-1)
    have hDD := (isCovariation_stoppedProcess h𝓕 hD.isContinuousLocalMartingale hD.isContinuousLocalMartingale
      (isCovariation_isStochasticIntegral h𝓕 hD hD hQ) hτ).2
    have hDb := (h₄ Ω m P 𝓕 h𝓕 _ _ (isContinuousLocalMartingale_stoppedProcess h𝓕 hD.isContinuousLocalMartingale hτ) (by
      filter_upwards [hD.zero] with ω hω
      rw [stoppedProcess_zero_time, hω]) hDD).1
    have hsign (z : ℝ) : 0 ≤ (1 * Real.leftSign (z - x) + -1 * Real.leftSign (z - y)) * (1 * Real.leftSign (z - x) + -1 * Real.leftSign (z - y)) ∧
        (1 * Real.leftSign (z - x) + -1 * Real.leftSign (z - y)) * (1 * Real.leftSign (z - x) + -1 * Real.leftSign (z - y)) ≤
          12 * deriv (deriv f) z := by
      refine ⟨mul_self_nonneg _, ?_⟩
      have h0 := hf2 z
      by_cases h1 : x < z <;> by_cases h2 : y < z
      · simp [Real.leftSign, h1, h2, h0]
      · have h3 := hf3 z h1 (by rw [hh]; linarith)
        simp only [Real.leftSign, sub_pos, h1, h2, ite_true, ite_false]
        linarith
      · exact absurd (hxy.trans h2) h1
      · simp [Real.leftSign, h1, h2, h0]
    have hterm : ∀ᵐ ω ∂P, terminalValue (stoppedProcess (finiteVariationIntegral
        (fun t ω ↦ (1 * Real.leftSign (X t ω - x) + -1 * Real.leftSign (X t ω - y)) *
          (1 * Real.leftSign (X t ω - x) + -1 * Real.leftSign (X t ω - y))) Q) τ) ω ≤
        ENNReal.ofReal (48 * (h * N)) + 24 * totalSup (stoppedProcess K τ) ω := by
      filter_upwards [hito] with ω hω
      refine terminalValue_stoppedProcess_le fun t ht ↦ ?_
      obtain ⟨b1, -, b3⟩ := hτN ω t ht
      have e1 := hω t
      have e2 : |pathIntegral (fun s ↦ deriv f (X s ω)) (fun s ↦ A s ω) t| ≤ h * N :=
        (abs_pathIntegral_le (hAv ω) (hAc ω).isRightContinuous (hfc1.comp (hXc ω)).measurable hh0.le (fun s ↦ hf1 _) t).trans
          (mul_le_mul_of_nonneg_left b3 hh0.le)
      have e3 : |f (X t ω) - f (X 0 ω)| ≤ h * N := (hflip _ _).trans (mul_le_mul_of_nonneg_left b1 hh0.le)
      have hlf := isLocallyFiniteMeasure_pathMeasure fun s ↦ Q s ω
      have hi : IntegrableOn (fun s ↦ 12 * deriv (deriv f) (X s ω)) (Set.Ioc 0 t) (pathMeasure fun s ↦ Q s ω) :=
        ((continuous_const.mul (hfc2.comp (hXc ω))).integrableOn_Icc (a := 0) (b := t)).mono_set Set.Ioc_subset_Icc_self
      have e4 : finiteVariationIntegral (fun t ω ↦ (1 * Real.leftSign (X t ω - x) + -1 * Real.leftSign (X t ω - y)) *
          (1 * Real.leftSign (X t ω - x) + -1 * Real.leftSign (X t ω - y))) Q t ω ≤
          12 * finiteVariationIntegral (fun s ω ↦ deriv (deriv f) (X s ω)) Q t ω := by
        simp only [finiteVariationIntegral]
        rw [hQint, hQint, ← integral_const_mul]
        exact integral_mono_of_nonneg (.of_forall fun s ↦ (hsign (X s ω)).1) hi (.of_forall fun s ↦ (hsign (X s ω)).2)
      have e5 : finiteVariationIntegral (fun t ω ↦ (1 * Real.leftSign (X t ω - x) + -1 * Real.leftSign (X t ω - y)) *
          (1 * Real.leftSign (X t ω - x) + -1 * Real.leftSign (X t ω - y))) Q t ω ≤ 48 * (h * N) + 24 * |K t ω| := by
        have a1 := abs_le.1 e2
        have a2 := abs_le.1 e3
        have a3 := neg_abs_le (K t ω)
        simp only [finiteVariationIntegral] at e1 e4 ⊢
        linarith [a1.1, a2.2]
      calc ENNReal.ofReal _ ≤ ENNReal.ofReal (48 * (h * N) + 24 * |K t ω|) := ENNReal.ofReal_le_ofReal e5
        _ = ENNReal.ofReal (48 * (h * N)) + 24 * ‖K t ω‖ₑ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 24),
            Real.enorm_eq_ofReal_abs, ENNReal.ofReal_ofNat]
        _ ≤ _ := by
          gcongr
          exact enorm_le_totalSup_stoppedProcess ht
    have hsq : ∫⁻ ω, terminalValue (stoppedProcess (finiteVariationIntegral
        (fun t ω ↦ (1 * Real.leftSign (X t ω - x) + -1 * Real.leftSign (X t ω - y)) *
          (1 * Real.leftSign (X t ω - x) + -1 * Real.leftSign (X t ω - y))) Q) τ) ω ^ (4 / 2 : ℝ) ∂P ≤
        2 * (ENNReal.ofReal (48 * (h * N)) ^ (2 : ℝ) + 24 ^ (2 : ℝ) * (c₂ * ENNReal.ofReal (h ^ 2 * N))) := by
      rw [show (4 / 2 : ℝ) = 2 by norm_num]
      calc _ ≤ ∫⁻ ω, 2 * (ENNReal.ofReal (48 * (h * N)) ^ (2 : ℝ) +
            24 ^ (2 : ℝ) * totalSup (stoppedProcess K τ) ω ^ (2 : ℝ)) ∂P := by
            refine lintegral_mono_ae ?_
            filter_upwards [hterm] with ω hω
            refine (ENNReal.rpow_le_rpow hω zero_le_two).trans ((ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ one_le_two).trans ?_)
            rw [show (2 - 1 : ℝ) = 1 by norm_num, ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
        _ = 2 * (ENNReal.ofReal (48 * (h * N)) ^ (2 : ℝ) +
            24 ^ (2 : ℝ) * ∫⁻ ω, totalSup (stoppedProcess K τ) ω ^ (2 : ℝ) ∂P) := by
            rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg zero_le_two (by norm_num))]
        _ ≤ _ := by gcongr
    have hfun : (fun t ω ↦ 1 * J x t ω + -1 * J y t ω) = fun t ω ↦ J x t ω - J y t ω := by
      funext t ω
      ring
    rw [hfun] at hDb
    refine hDb.trans ((mul_le_mul_right hsq _).trans (le_of_eq ?_))
    have he : edist x y = ENNReal.ofReal h := by rw [edist_comm, edist_dist, Real.dist_eq, abs_of_pos (sub_pos.2 hxy), hh]
    have hN : ENNReal.ofReal (N : ℝ) = N := ENNReal.ofReal_coe_nnreal
    have e1 : ENNReal.ofReal (48 * (h * N)) = 48 * (ENNReal.ofReal h * N) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hh0.le, hN, ENNReal.ofReal_ofNat]
    have e2 : ENNReal.ofReal (h ^ 2 * N) = ENNReal.ofReal h ^ 2 * N := by
      rw [ENNReal.ofReal_mul (sq_nonneg h), hN, ENNReal.ofReal_pow hh0.le]
    rw [he, e1, e2]
    simp only [ENNReal.rpow_two, C]
    push_cast
    ring
  refine ⟨C, fun x y ↦ ?_⟩
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · exact key x y hxy
  · have h0 (ω : Ω) : totalSup (stoppedProcess (fun t ω ↦ J x t ω - J x t ω) τ) ω = 0 := by
      simp [totalSup, stoppedProcess]
    simp only [h0, ENNReal.zero_rpow_of_pos four_pos, lintegral_zero, zero_le]
  · have h0 (ω : Ω) : totalSup (stoppedProcess (fun t ω ↦ J x t ω - J y t ω) τ) ω =
        totalSup (stoppedProcess (fun t ω ↦ J y t ω - J x t ω) τ) ω := iSup_congr fun t ↦ enorm_sub_rev _ _
    have h1 := key y x hxy
    rw [edist_comm] at h1
    simpa only [h0] using h1

omit [𝓕.IsRightContinuous] in
/-- The criterion of Kolmogorov for a family of continuous processes, seen as variables with values
in the continuous functions on `[0, T]`. -/
private lemma exists_continuous_version {Z : ℝ → ℝ≥0 → Ω → ℝ} (hZm : ∀ a t, Measurable (Z a t))
    (hZc : ∀ a ω, Continuous fun t ↦ Z a t ω) (C : ℝ≥0)
    (hC : ∀ x y : ℝ, ∫⁻ ω, totalSup (fun t ω ↦ Z x t ω - Z y t ω) ω ^ (4 : ℝ) ∂P ≤ C * edist x y ^ (2 : ℝ)) (T : ℝ≥0) :
    ∃ Y : ℝ → Ω → C(Set.Icc (0 : ℝ≥0) T, ℝ), (∀ ω, Continuous fun a ↦ Y a ω) ∧
      ∀ a, ∀ᵐ ω ∂P, ∀ t : Set.Icc (0 : ℝ≥0) T, Y a ω t = Z a t ω := by
  let W : (Fin 1 → ℝ) → Ω → C(Set.Icc (0 : ℝ≥0) T, ℝ) := fun u ω ↦
    ⟨fun t ↦ Z (u 0) t ω, (hZc (u 0) ω).comp continuous_subtype_val⟩
  have hWm (u : Fin 1 → ℝ) : Measurable (W u) := ContinuousMap.measurable_iff_eval.2 fun t ↦ hZm (u 0) t
  have hmom (u v : Fin 1 → ℝ) : ∫⁻ ω, edist (W u ω) (W v ω) ^ (4 : ℝ) ∂P ≤ C * edist u v ^ (((1 : ℕ) : ℝ) + 1) := by
    have h1 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
    rw [h1]
    refine (lintegral_mono fun ω ↦ ENNReal.rpow_le_rpow ?_ (by norm_num)).trans ((hC (u 0) (v 0)).trans ?_)
    · rw [ContinuousMap.edist_eq_iSup]
      refine iSup_le fun t ↦ ?_
      rw [edist_eq_enorm_sub]
      exact le_iSup (fun t : ℝ≥0 ↦ ‖Z (u 0) t ω - Z (v 0) t ω‖ₑ) t
    · gcongr
      exact edist_le_pi_edist u v 0
  obtain ⟨Y, -, hY, hH⟩ := Kallenberg.exists_version_locally_holder (P := P) hWm (fun s t ↦ (hWm s).dist (hWm t))
    (a := 4) (b := 1) four_pos one_pos C hmom
  refine ⟨fun a ↦ Y fun _ ↦ a, fun ω ↦ ?_, fun a ↦ ?_⟩
  · have h1 : Continuous fun u ↦ Y u ω := by
      refine continuous_iff_continuousAt.2 fun u ↦ ?_
      obtain ⟨K, hK⟩ := hH ω (1 / 8) (by norm_num) (by norm_num) (Metric.ball u 1) Metric.isBounded_ball
      exact (hK.continuousOn (by norm_num)).continuousAt (Metric.ball_mem_nhds u one_pos)
    exact h1.comp (continuous_pi fun _ ↦ continuous_id)
  · filter_upwards [hY fun _ ↦ a] with ω hω t
    rw [hω]
    rfl

end Moments

/-! ### The regular version -/

section Field

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Step for Theorem 29.4 of [kallenberg2021]: for a continuous semi-martingale `X = M + A` with
continuous paths for every `ω`, the integrals `∫ sgn (X - a) dM`, with the left-continuous sign,
have versions which are continuous in the level `a` and the time together, for every `ω`. -/
theorem exists_continuous_isStochasticIntegral_leftSign (h𝓕 : 𝓕.IsCompleteFor P) {X M A : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) (hXc : ∀ ω, Continuous fun t ↦ X t ω) :
    ∃ J : ℝ → ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun p : ℝ × ℝ≥0 ↦ J p.1 p.2 ω) ∧
      ∀ a, IsStochasticIntegral 𝓕 P M (fun t ω ↦ Real.leftSign (X t ω - a)) (J a) := by
  classical
  have hM := hX.isContinuousLocalMartingale
  obtain ⟨A', hA'ad, hA', hAA'⟩ := exists_continuous_indistinguishable_of_ae h𝓕 hX.adapted_variation.stronglyAdapted
    hX.continuous_variation (p := fun x ↦ LocallyBoundedVariationOn x Set.univ) locallyBoundedVariationOn_zero
    hX.hasLocallyFiniteVariation
  have hX' := IsContinuousSemimartingaleDecomposition.congr h𝓕 hX (.refl P X) (.refl P M) hAA'
  obtain ⟨-, Q, hQ, hQi, hQc⟩ := isCovariation_self_monotone h𝓕 hM
  have hV (a : ℝ) := (integrand_comp h𝓕 hX hXc (g := fun u ↦ Real.leftSign (u - a))
    (measurable_real_leftSign.comp (measurable_id.sub_const a)) (C := 1) fun u ↦ (abs_real_leftSign _).le).1
  choose J₀ hJ₀ hJ₀c using fun a ↦ exists_isStochasticIntegral h𝓕 hM (hV a)
  -- localization
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ |X t ω - X 0 ω| + Q t ω + pathVariation (fun s ↦ A' s ω) t
  have hZad : StronglyAdapted 𝓕 Z := by
    have h1 := adapted_pathVariation hA'ad.adapted fun ω ↦ (hA' ω).1.isRightContinuous
    intro t
    have h2 : Measurable[𝓕 t] fun ω ↦ |X t ω - X 0 ω| :=
      measurable_norm.comp ((hX.adapted t).sub ((hX.adapted 0).mono (𝓕.mono zero_le) le_rfl))
    exact ((h2.add (hQi.adapted t)).add (h1 t)).stronglyMeasurable
  have hZc (ω : Ω) : Continuous fun t ↦ Z t ω :=
    ((((hXc ω).sub continuous_const).abs).add (hQc ω)).add (continuous_pathVariation (hA' ω).2 (hA' ω).1)
  have hσ := isLocalizingSequence_firstLevel (P := P) h𝓕 hZad hZc
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ Z p.1 p.2}
  have hbound (n : ℕ) (ω : Ω) (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) ≤ σ n ω) :
      |X t ω - X 0 ω| ≤ (n : ℝ≥0) ∧ Q t ω ≤ (n : ℝ≥0) ∧ pathVariation (fun s ↦ A' s ω) t ≤ (n : ℝ≥0) := by
    have h1 : Z t ω ≤ n := le_of_le_firstLevel (Y := Z) (hZc ω) (by simp [Z, hQi.zero ω, pathVariation_zero]) ht
    have h2 : 0 ≤ Q t ω := (hQi.zero ω).symm.le.trans (hQi.mono ω zero_le)
    have h3 := pathVariation_nonneg (fun s ↦ A' s ω) t
    have h4 := abs_nonneg (X t ω - X 0 ω)
    simp only [Z] at h1
    rw [NNReal.coe_natCast]
    exact ⟨by linarith, by linarith, by linarith⟩
  choose C hC using fun n : ℕ ↦ exists_moment_bound h𝓕 hX' hXc (fun ω ↦ (hA' ω).1) (fun ω ↦ (hA' ω).2) hQ hQi hJ₀
    (hσ.isStoppingTime n) n (hbound n)
  choose Y hYc hY using fun n : ℕ ↦ exists_continuous_version (P := P) (Z := fun a ↦ stoppedProcess (J₀ a) (σ n))
    (fun a t ↦ (((isContinuousLocalMartingale_stoppedProcess h𝓕 (hJ₀ a).isContinuousLocalMartingale
      (hσ.isStoppingTime n)).stronglyAdapted t).measurable).mono (𝓕.le t) le_rfl)
    (fun a ω ↦ continuous_stoppedProcess (hJ₀c a ω).1 _) (C n) (hC n) n
  -- gluing
  have hgood : ∀ᵐ ω ∂P, ∃ F : ℝ → ℝ≥0 → ℝ, (Continuous fun p : ℝ × ℝ≥0 ↦ F p.1 p.2) ∧
      ∀ (n : ℕ) (a : ℝ) (t : Set.Icc (0 : ℝ≥0) n), (t.1 : WithTop ℝ≥0) ≤ σ n ω → F a t = Y n a ω t := by
    filter_upwards [hσ.tendsto_top, ae_all_iff.2 fun n ↦ ae_all_iff.2 fun q : ℚ ↦ hY n q] with ω h1 h2
    exact exists_glue h1 (j := fun a t ↦ J₀ a t ω) (Y := fun n a ↦ Y n a ω) (fun n ↦ hYc n ω)
      fun n q t ht ↦ (h2 n q t).trans (stoppedProcess_eq_of_le ht)
  let J : ℝ → ℝ≥0 → Ω → ℝ := fun a t ω ↦
    if h : ∃ F : ℝ → ℝ≥0 → ℝ, (Continuous fun p : ℝ × ℝ≥0 ↦ F p.1 p.2) ∧
      ∀ (n : ℕ) (a : ℝ) (t : Set.Icc (0 : ℝ≥0) n), (t.1 : WithTop ℝ≥0) ≤ σ n ω → F a t = Y n a ω t then h.choose a t else 0
  refine ⟨J, fun ω ↦ ?_, fun a ↦ isStochasticIntegral_congr h𝓕 (hJ₀ a) (.refl P M) ?_⟩
  · by_cases h : ∃ F : ℝ → ℝ≥0 → ℝ, (Continuous fun p : ℝ × ℝ≥0 ↦ F p.1 p.2) ∧
        ∀ (n : ℕ) (a : ℝ) (t : Set.Icc (0 : ℝ≥0) n), (t.1 : WithTop ℝ≥0) ≤ σ n ω → F a t = Y n a ω t
    · simp only [J, dite_eq_left h]
      exact h.choose_spec.1
    · simp only [J, dite_eq_right h]
      exact continuous_const
  · filter_upwards [hgood, hσ.tendsto_top, ae_all_iff.2 fun n ↦ hY n a] with ω h h1 h2 t
    simp only [J, dite_eq_left h]
    obtain ⟨k, hk⟩ := exists_nat_gt t
    obtain ⟨n, hn, hkn⟩ := ((h1.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).and (eventually_ge_atTop k)).exists
    have ht : t ∈ Set.Icc (0 : ℝ≥0) n := ⟨zero_le, (hk.trans_le (Nat.cast_le.2 hkn)).le⟩
    have hn' : (t : WithTop ℝ≥0) ≤ σ n ω := le_of_lt hn
    exact ((h.choose_spec.2 n a ⟨t, ht⟩ hn').trans ((h2 n ⟨t, ht⟩).trans (stoppedProcess_eq_of_le hn'))).symm

/-- Step for Theorem 29.4 of [kallenberg2021], for a given canonical decomposition `X = M + A`:
there are versions `J a` of the integrals `∫ sgn (X - a) dM`, continuous in the level `a` and the
time together for every `ω`, and the processes
`|X_t - a| - |X_0 - a| - J a t - ∫_0^t sgn (X - a) dA` are a regular version of the local times of
`X`. -/
theorem exists_isSemimartingaleLocalTimeField_of_decomposition (h𝓕 : 𝓕.IsCompleteFor P) {X M A : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) :
    ∃ J : ℝ → ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun p : ℝ × ℝ≥0 ↦ J p.1 p.2 ω) ∧
      (∀ a, IsSemimartingaleIntegral 𝓕 P M (fun t ω ↦ Real.leftSign (X t ω - a)) (J a)) ∧
        IsSemimartingaleLocalTimeField 𝓕 P X fun a t ω ↦ |X t ω - a| - |X 0 ω - a| - J a t ω -
          finiteVariationIntegral (fun s ω ↦ Real.leftSign (X s ω - a)) A t ω := by
  have hM := hX.isContinuousLocalMartingale
  have hXac := IsContinuousSemimartingaleDecomposition.continuous hX
  obtain ⟨X', -, hX'c, hXX'⟩ := exists_continuous_indistinguishable h𝓕 hX.adapted.stronglyAdapted hXac
  have hX' := IsContinuousSemimartingaleDecomposition.congr h𝓕 hX hXX' (.refl P M) (.refl P A)
  obtain ⟨J, hJc, hJ⟩ := exists_continuous_isStochasticIntegral_leftSign h𝓕 hX' hX'c
  have hV (a : ℝ) := integrand_comp h𝓕 hX' hX'c (g := fun u ↦ Real.leftSign (u - a))
    (measurable_real_leftSign.comp (measurable_id.sub_const a)) (C := 1) fun u ↦ (abs_real_leftSign _).le
  refine ⟨J, hJc, fun a ↦ ?_, fun a ↦ ?_, ?_, ?_⟩
  · obtain ⟨M₁, A₁, V₁, I₁, h1, h2, h3, h4, h5⟩ :=
      ((isSemimartingaleIntegral_special_cases h𝓕).1 M hM (hV a).1).2 (hJ a)
    refine ⟨M₁, A₁, V₁, I₁, h1, h2, h3, ?_, h5⟩
    filter_upwards [h4, hXX'] with ω h6 h7
    filter_upwards [h6] with s hs
    rw [h7 s]
    exact hs
  · refine ⟨fun t ω ↦ J a t ω + finiteVariationIntegral (fun s ω ↦ Real.leftSign (X' s ω - a)) A t ω,
      ⟨M, A, _, J a, hX, hJ a, (hV a).2, ?_, .refl P _⟩, ?_⟩
    · filter_upwards [hXX'] with ω hω
      exact .of_forall fun s ↦ by rw [hω s]
    · filter_upwards [hXX'] with ω hω t
      simp only [finiteVariationIntegral, hω]
      ring
  · filter_upwards [hXac, hX.continuous_variation, hX.hasLocallyFiniteVariation] with ω h1 h2 h3 a T
    exact tendstoUniformlyOn_tanaka_right h1 h3 h2.isRightContinuous (hJc ω) a T
  · filter_upwards [hXac, hX.continuous_variation, hX.hasLocallyFiniteVariation] with ω h1 h2 h3 a
    exact ⟨_, fun T ↦ tendstoUniformlyOn_tanaka_left h1 h3 h2.isRightContinuous (hJc ω) a T⟩

/-- [kallenberg2021], Theorem 29.4 (Trotter, Yor), first part: the local times of a continuous
semi-martingale have a version that is right-continuous with left limits in the level, uniformly on
bounded time intervals. -/
theorem exists_isSemimartingaleLocalTimeField (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) :
    ∃ L : ℝ → ℝ≥0 → Ω → ℝ, IsSemimartingaleLocalTimeField 𝓕 P X L := by
  obtain ⟨M, A, hXdec⟩ := hX
  obtain ⟨J, -, -, hL⟩ := exists_isSemimartingaleLocalTimeField_of_decomposition h𝓕 hXdec
  exact ⟨_, hL⟩

end Field

end Kallenberg.Internal.LocalTime
