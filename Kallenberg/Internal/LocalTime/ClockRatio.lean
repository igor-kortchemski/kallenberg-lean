/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.BrownianCalculus.DefinitionChecks
public import Kallenberg.Internal.BrownianCalculus.Predictable
public import Kallenberg.Internal.Martingale.OptionalTimes
public import Kallenberg.Internal.Markov.Shift
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.LocalTime.RegenerativeSetFiveCases
import all Kallenberg.Internal.LocalTime.RegenerativeSetFiveCases

/-! # Auxiliary results: Linear drift for two restarting clocks

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.TanakaClocks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime.ClockRatio

/-! ### Two clocks as functions of time -/

/-- Two continuous nondecreasing functions with value `0` at time `0`. -/
private structure Good (a b : ℝ≥0 → ℝ) : Prop where
  a0 : a 0 = 0
  b0 : b 0 = 0
  ma : Monotone a
  mb : Monotone b
  ca : Continuous a
  cb : Continuous b

/-- The sum of the two coordinates exceeds the level `t` at some time of a dense sequence. -/
private def surv (t : ℝ≥0) : Set (ℝ≥0 → ℝ × ℝ) :=
  {f | ∃ n, (t : ℝ) < (f (denseSeq ℝ≥0 n)).1 + (f (denseSeq ℝ≥0 n)).2}

/-- The supremum of the first coordinate over the times of a dense sequence where the sum is below
`t`. -/
private noncomputable def val (t : ℝ≥0) (f : ℝ≥0 → ℝ × ℝ) : ℝ≥0∞ :=
  ⨆ n, if (f (denseSeq ℝ≥0 n)).1 + (f (denseSeq ℝ≥0 n)).2 < (t : ℝ) then ENNReal.ofReal (f (denseSeq ℝ≥0 n)).1 else 0

/-- The power `k` of the value of the first clock at the level `t`, on survival. -/
private noncomputable def test (k : ℕ) (t : ℝ≥0) : (ℝ≥0 → ℝ × ℝ) → ℝ≥0∞ := (surv t).indicator fun f ↦ val t f ^ k

private lemma measurableSet_surv (t : ℝ≥0) : MeasurableSet (surv t) := by
  have h : surv t = ⋃ n, {f | (t : ℝ) < (f (denseSeq ℝ≥0 n)).1 + (f (denseSeq ℝ≥0 n)).2} := by
    ext f
    simp [surv]
  rw [h]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_lt measurable_const (by fun_prop)

private lemma measurable_test (k : ℕ) (t : ℝ≥0) : Measurable (test k t) := by
  refine Measurable.indicator (Measurable.pow_const (Measurable.iSup fun n ↦ ?_) k) (measurableSet_surv t)
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) (by fun_prop) measurable_const

variable {a b : ℝ≥0 → ℝ}

private lemma Good.sum_mono (h : Good a b) : Monotone fun v ↦ a v + b v := h.ma.add h.mb

private lemma Good.nonneg (h : Good a b) (v : ℝ≥0) : 0 ≤ a v := h.a0 ▸ h.ma zero_le

private lemma Good.sub_le (h : Good a b) {u v : ℝ≥0} (huv : u ≤ v) : a v - a u ≤ (a v + b v) - (a u + b u) := by
  linarith [h.mb huv]

/-- The first clock is constant where the sum is constant. -/
private lemma Good.eq_of_sum_eq (h : Good a b) {u v : ℝ≥0} (huv : a u + b u = a v + b v) : a u = a v := by
  rcases le_total u v with h' | h' <;> linarith [h.ma h', h.mb h']

private lemma Good.surv_iff (h : Good a b) (t : ℝ≥0) : (fun v ↦ (a v, b v)) ∈ surv t ↔ ∃ v, (t : ℝ) < a v + b v := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨_, hn⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  exact (denseRange_denseSeq ℝ≥0).exists_mem_open (isOpen_lt continuous_const (h.ca.add h.cb)) ⟨v, hv⟩

private lemma Good.val_eq (h : Good a b) {t v : ℝ≥0} (hv : a v + b v = t) :
    val t (fun v ↦ (a v, b v)) = ENNReal.ofReal (a v) := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (le_of_forall_lt fun c hc ↦ ?_)
  · split_ifs with hn
    · refine ENNReal.ofReal_le_ofReal (h.ma (le_of_not_gt fun hlt ↦ ?_))
      have := h.sum_mono hlt.le
      simp only at this hn
      linarith
    · exact zero_le
  · have hcont : Continuous fun v ↦ a v + b v := h.ca.add h.cb
    have hc' : c.toReal < a v := (ENNReal.lt_ofReal_iff_toReal_lt hc.ne_top).1 hc
    have hbv : 0 ≤ b v := h.b0 ▸ h.mb zero_le
    have hc0 : 0 ≤ c.toReal := ENNReal.toReal_nonneg
    set y : ℝ := (t + (c.toReal + b v)) / 2 with hy
    have hy1 : y < t := by linarith
    have hy2 : c.toReal + b v < y := by linarith
    obtain ⟨w, -, hw⟩ : y ∈ (fun v ↦ a v + b v) '' Set.Icc 0 v := by
      refine intermediate_value_Icc zero_le hcont.continuousOn ⟨?_, ?_⟩
      · simp only [h.a0, h.b0]
        linarith
      · linarith
    have hw' : (fun v ↦ a v + b v) w ∈ Set.Ioo (c.toReal + b v) (t : ℝ) := by
      rw [hw]
      exact ⟨hy2, hy1⟩
    obtain ⟨n, hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open
      (isOpen_Ioo.preimage hcont : IsOpen ((fun v ↦ a v + b v) ⁻¹' Set.Ioo (c.toReal + b v) t)) ⟨w, hw'⟩
    have hn1 : c.toReal + b v < a (denseSeq ℝ≥0 n) + b (denseSeq ℝ≥0 n) := hn.1
    have hn2 : a (denseSeq ℝ≥0 n) + b (denseSeq ℝ≥0 n) < t := hn.2
    refine lt_of_lt_of_le ?_ (le_iSup _ n)
    simp only [hn2, ite_true]
    refine (ENNReal.lt_ofReal_iff_toReal_lt hc.ne_top).2 ?_
    have hle : denseSeq ℝ≥0 n ≤ v := le_of_not_gt fun hlt ↦ by
      have := h.sum_mono hlt.le
      simp only at this
      linarith
    linarith [h.mb hle]

private lemma Good.shift (h : Good a b) (u : ℝ≥0) : Good (fun v ↦ a (u + v) - a u) (fun v ↦ b (u + v) - b u) where
  a0 := by simp
  b0 := by simp
  ma := fun x y hxy ↦ sub_le_sub_right (h.ma (add_le_add_right hxy u)) _
  mb := fun x y hxy ↦ sub_le_sub_right (h.mb (add_le_add_right hxy u)) _
  ca := (h.ca.comp (continuous_const.add continuous_id)).sub continuous_const
  cb := (h.cb.comp (continuous_const.add continuous_id)).sub continuous_const

private lemma Good.shift_surv_iff (h : Good a b) {u s : ℝ≥0} (hu : a u + b u = s) (t : ℝ≥0) :
    (fun v ↦ (a (u + v) - a u, b (u + v) - b u)) ∈ surv t ↔ (fun v ↦ (a v, b v)) ∈ surv (s + t) := by
  rw [(h.shift u).surv_iff, h.surv_iff]
  push_cast
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨u + v, by linarith⟩
  · rintro ⟨w, hw⟩
    have huw : u ≤ w := le_of_not_gt fun hlt ↦ by
      have := h.sum_mono hlt.le
      simp only at this
      linarith [t.coe_nonneg]
    refine ⟨w - u, ?_⟩
    rw [add_tsub_cancel_of_le huw]
    linarith

/-- The values at the level `s + t` from those at the level `s` and those of the shifted pair at the
level `t`. -/
private lemma Good.test_add (h : Good a b) {u s t : ℝ≥0} (hu : a u + b u = s)
    (hw : (fun v ↦ (a v, b v)) ∈ surv (s + t) → ∃ w, a w + b w = ((s + t : ℝ≥0) : ℝ)) :
    (test 0 (s + t) (fun v ↦ (a v, b v)) = test 0 t (fun v ↦ (a (u + v) - a u, b (u + v) - b u))) ∧
    (test 1 (s + t) (fun v ↦ (a v, b v)) = ENNReal.ofReal (a u) * test 0 t (fun v ↦ (a (u + v) - a u, b (u + v) - b u)) +
        test 1 t (fun v ↦ (a (u + v) - a u, b (u + v) - b u))) ∧
    (test 2 (s + t) (fun v ↦ (a v, b v)) = ENNReal.ofReal (a u) ^ 2 * test 0 t (fun v ↦ (a (u + v) - a u, b (u + v) - b u)) +
        2 * (ENNReal.ofReal (a u) * test 1 t (fun v ↦ (a (u + v) - a u, b (u + v) - b u))) +
        test 2 t (fun v ↦ (a (u + v) - a u, b (u + v) - b u))) := by
  by_cases hs : (fun v ↦ (a v, b v)) ∈ surv (s + t)
  · have hs' := (h.shift_surv_iff hu t).2 hs
    simp only [test, Set.indicator_of_mem hs, Set.indicator_of_mem hs']
    obtain ⟨w, hw⟩ := hw hs
    have hw' := hw
    push_cast at hw'
    have key : val (s + t) (fun v ↦ (a v, b v)) =
        ENNReal.ofReal (a u) + val t (fun v ↦ (a (u + v) - a u, b (u + v) - b u)) := by
      rw [h.val_eq hw]
      rcases le_total u w with huw | hwu
      · rw [(h.shift u).val_eq (v := w - u) (by rw [add_tsub_cancel_of_le huw]; linarith), add_tsub_cancel_of_le huw,
          ← ENNReal.ofReal_add (h.nonneg u) (sub_nonneg.2 (h.ma huw))]
        congr 1
        ring
      · have h1 := h.sum_mono hwu
        simp only at h1
        have ht : (t : ℝ) = 0 := le_antisymm (by linarith) t.coe_nonneg
        rw [(h.shift u).val_eq (v := 0) (by simp [ht]), h.eq_of_sum_eq (u := w) (v := u) (by linarith)]
        simp
    rw [key]
    refine ⟨by simp, by simp, by ring⟩
  · have hs' : (fun v ↦ (a (u + v) - a u, b (u + v) - b u)) ∉ surv t := fun h' ↦ hs ((h.shift_surv_iff hu t).1 h')
    simp only [test, Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']
    simp

/-! ### Independence of the future, in integrated form -/

/-- If the integral of `Z` over every part `D` of `S` in the σ-field `m₀` is `P D * c`, then `Z` can
be replaced by `c` against every `m₀`-measurable factor on `S`. -/
private lemma setLIntegral_mul_eq {Ω : Type*} {m₀ m : MeasurableSpace Ω} (hle : m₀ ≤ m) {P : Measure Ω} {S : Set Ω}
    (hS : MeasurableSet[m₀] S) {Z : Ω → ℝ≥0∞} (hZ : AEMeasurable Z P) {c : ℝ≥0∞}
    (h : ∀ D, MeasurableSet[m₀] D → D ⊆ S → ∫⁻ ω in D, Z ω ∂P = P D * c) {G : Ω → ℝ≥0∞} (hG : Measurable[m₀] G) :
    ∫⁻ ω in S, G ω * Z ω ∂P = (∫⁻ ω in S, G ω ∂P) * c := by
  refine @Measurable.ennreal_induction Ω m₀ (fun G ↦ ∫⁻ ω in S, G ω * Z ω ∂P = (∫⁻ ω in S, G ω ∂P) * c) ?_ ?_ ?_ G hG
  · intro d D hD
    have e : (fun ω ↦ D.indicator (fun _ ↦ d) ω * Z ω) = D.indicator fun ω ↦ d * Z ω := by
      ext ω
      by_cases hω : ω ∈ D <;> simp [hω]
    rw [e, setLIntegral_indicator (hle _ hD), setLIntegral_indicator (hle _ hD), lintegral_const_mul'' _ hZ.restrict,
      h _ (hD.inter hS) Set.inter_subset_right, setLIntegral_const, mul_assoc]
  · intro f g _ hf hg ihf ihg
    have hm : AEMeasurable (fun ω ↦ f ω * Z ω) (P.restrict S) := (hf.mono hle le_rfl).aemeasurable.mul hZ.restrict
    simp only [Pi.add_apply, add_mul]
    rw [lintegral_add_left' hm, ihf, ihg,
      lintegral_add_left (hf.mono hle le_rfl), add_mul]
  · intro f hf hmono ih
    have hm (n : ℕ) : AEMeasurable (fun ω ↦ f n ω * Z ω) (P.restrict S) :=
      ((hf n).mono hle le_rfl).aemeasurable.mul hZ.restrict
    simp only [ENNReal.iSup_mul]
    rw [lintegral_iSup' hm (.of_forall fun ω i j hij ↦ by dsimp only; gcongr; exact hmono hij ω),
      lintegral_iSup (fun n ↦ (hf n).mono hle le_rfl) hmono, ENNReal.iSup_mul]
    simp only [ih]

/-! ### Moments that add up -/

/-- A nonnegative additive function on `ℝ≥0` is linear. -/
private lemma exists_eq_mul_of_add {μ : ℝ≥0 → ℝ} (hadd : ∀ s t, μ (s + t) = μ s + μ t) (h0 : ∀ s, 0 ≤ μ s) :
    ∃ k : ℝ≥0, ∀ s : ℝ≥0, μ s = k * s := by
  obtain ⟨k, hk⟩ := exists_eq_exp_of_antitone_of_mul (g := fun s ↦ Real.exp (-μ s))
    (fun s t ↦ by simp only [hadd, neg_add, Real.exp_add])
    (fun s t hst ↦ Real.exp_le_exp.2 (neg_le_neg (by
      obtain ⟨r, rfl⟩ := exists_add_of_le hst
      rw [hadd]
      linarith [h0 r])))
    (fun s ↦ Real.exp_le_one_iff.2 (neg_nonpos.2 (h0 s))) one_pos (Real.exp_pos _)
  exact ⟨k, fun s ↦ neg_injective (Real.exp_injective (hk s))⟩

/-- A function that doubles with its argument and is at most quadratic vanishes. -/
private lemma eq_zero_of_double {v : ℝ≥0 → ℝ} (hd : ∀ s, v (s + s) = 2 * v s) (hb : ∀ s : ℝ≥0, |v s| ≤ (s : ℝ) ^ 2) (s : ℝ≥0) :
    v s = 0 := by
  have h (n : ℕ) : v s = 2 ^ n * v (s / 2 ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, pow_succ, mul_assoc, ← hd]
      congr 2
      rw [← two_mul, pow_succ]
      field_simp
  have hle (n : ℕ) : |v s| ≤ (s : ℝ) ^ 2 * (1 / 2) ^ n := by
    rw [h n, abs_mul, abs_of_pos (by positivity)]
    calc (2 : ℝ) ^ n * |v (s / 2 ^ n)| ≤ 2 ^ n * ((s / 2 ^ n : ℝ≥0) : ℝ) ^ 2 := by gcongr; exact hb _
      _ = (s : ℝ) ^ 2 * (1 / 2) ^ n := by
        push_cast
        rw [one_div, inv_pow]
        field_simp
  have hlim : Tendsto (fun n : ℕ ↦ (s : ℝ) ^ 2 * (1 / 2) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul ((s : ℝ) ^ 2)
  exact abs_eq_zero.1 (le_antisymm (ge_of_tendsto' hlim hle) (abs_nonneg _))

/-- The variance of the normalized values vanishes, and their mean is linear. -/
private lemma exists_linear_of_moments {p a b : ℝ≥0 → ℝ} (hp : ∀ s t, p (s + t) = p s * p t)
    (ha : ∀ s t, a (s + t) = a s * p t + p s * a t) (hb : ∀ s t, b (s + t) = b s * p t + 2 * (a s * a t) + p s * b t)
    (hpos : ∀ s, 0 < p s) (ha0 : ∀ s, 0 ≤ a s) (has : ∀ s, a s ≤ s * p s) (hb0 : ∀ s, 0 ≤ b s)
    (hbs : ∀ s : ℝ≥0, b s ≤ (s : ℝ) ^ 2 * p s) :
    ∃ k : ℝ≥0, ∀ s : ℝ≥0, a s = k * s * p s ∧ b s = (k * s) ^ 2 * p s := by
  obtain ⟨k, hk⟩ := exists_eq_mul_of_add (μ := fun s ↦ a s / p s)
    (fun s t ↦ by
      have h1 := (hpos s).ne'
      have h2 := (hpos t).ne'
      simp only [hp, ha]
      field_simp)
    (fun s ↦ div_nonneg (ha0 s) (hpos s).le)
  have hv := eq_zero_of_double (v := fun s ↦ b s / p s - (a s / p s) ^ 2)
    (fun s ↦ by
      have h1 := (hpos s).ne'
      simp only [hp, ha, hb]
      field_simp
      ring)
    (fun s ↦ by
      have h1 : 0 ≤ a s / p s := div_nonneg (ha0 s) (hpos s).le
      have h2 : a s / p s ≤ s := (div_le_iff₀ (hpos s)).2 (has s)
      have h3 : 0 ≤ b s / p s := div_nonneg (hb0 s) (hpos s).le
      have h4 : b s / p s ≤ (s : ℝ) ^ 2 := (div_le_iff₀ (hpos s)).2 (hbs s)
      have h5 : (a s / p s) ^ 2 ≤ (s : ℝ) ^ 2 := by gcongr
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (a s / p s)])
  refine ⟨k, fun s ↦ ⟨(div_eq_iff (hpos s).ne').1 (hk s), (div_eq_iff (hpos s).ne').1 ?_⟩⟩
  have h1 := hv s
  have h2 := hk s
  rw [h2] at h1
  linarith

/-- If the first clock is `k s` when the sum has the level `s`, for a dense set of levels `s`, then
it is `k` times the sum. -/
private lemma Good.eq_mul (h : Good a b) {k : ℝ≥0}
    (hk : ∀ n, (∃ v, (denseSeq ℝ≥0 n : ℝ) < a v + b v) → ∃ u, a u + b u = denseSeq ℝ≥0 n ∧ a u = k * denseSeq ℝ≥0 n) (t : ℝ≥0) :
    a t = k * (a t + b t) := by
  have hb0 : 0 ≤ b t := h.b0 ▸ h.mb zero_le
  have ha0 := h.nonneg t
  rcases (add_nonneg ha0 hb0).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    linarith
  have key (δ : ℝ) (hδ : 0 < δ) : a t ≤ k * (a t + b t) + δ ∧ k * (a t + b t) ≤ a t + k * δ := by
    have hopen : IsOpen {s : ℝ≥0 | a t + b t - δ < s ∧ (s : ℝ) < a t + b t} :=
      (isOpen_lt continuous_const NNReal.continuous_coe).inter (isOpen_lt NNReal.continuous_coe continuous_const)
    obtain ⟨n, hn1, hn2⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open hopen
      ⟨⟨max (a t + b t - δ / 2) 0, le_max_right _ _⟩, lt_of_lt_of_le (by linarith) (le_max_left _ _),
        max_lt (by linarith) hpos⟩
    obtain ⟨u, hu1, hu2⟩ := hk n ⟨t, hn2⟩
    have hut : u ≤ t := le_of_not_gt fun hlt ↦ by
      have := h.sum_mono hlt.le
      simp only at this
      linarith
    have h1 := h.ma hut
    have h2 := h.sub_le hut
    have h3 : (k : ℝ) * denseSeq ℝ≥0 n ≤ k * (a t + b t) := by gcongr
    have h4 : (k : ℝ) * (a t + b t) ≤ k * (denseSeq ℝ≥0 n + δ) :=
      mul_le_mul_of_nonneg_left (by linarith) k.coe_nonneg
    constructor <;> linarith
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ (key ε hε).1) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have h1 : (0 : ℝ) < k + 1 := by positivity
  have h2 := (key (ε / (k + 1)) (by positivity)).2
  have h3 : (k : ℝ) * (ε / (k + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ h1]
    nlinarith
  linarith

/-- [kallenberg2021], Proposition 29.14, the drift in its proof: let `A` and `B` be two adapted
clocks, almost surely continuous, nondecreasing and `0` at the time `0`, where `B` is almost surely
not `0`. If the pair restarts, independently of the past, at every finite time of the inverse of
`A + B`, then `A = r B` for a constant `r`. -/
theorem proportional {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (hc : 𝓕.IsCompleteFor P)
    {A B : ℝ≥0 → Ω → ℝ} (ha : Adapted 𝓕 A) (hb : Adapted 𝓕 B)
    (hg : ∀ᵐ ω ∂P, ∀ F ∈ ({A, B} : Set (ℝ≥0 → Ω → ℝ)), F 0 ω = 0 ∧ Monotone (fun t ↦ F t ω) ∧ Continuous (fun t ↦ F t ω))
    (hp : ∀ᵐ ω ∂P, 0 < terminalValue B ω)
    (hr : ∀ (s : ℝ≥0) (τ : Ω → WithTop ℝ≥0), τ = inverseRate (A + B) (s : ℝ) →
      ∀ (hτ : IsStoppingTime 𝓕 τ) (H : Set Ω), MeasurableSet[hτ.ambientSpace] H → (∀ ω ∈ H, τ ω ≠ ⊤) →
        (P.restrict H).map (fun ω ↦ let u := (τ ω).untopD 0; fun t : ℝ≥0 ↦ (A (u + t) ω - A u ω, B (u + t) ω - B u ω)) =
          P H • P.map (fun ω t ↦ (A t ω, B t ω))) :
    ∃ r : ℝ≥0, ∀ᵐ ω ∂P, ∀ t, A t ω = r * B t ω := by
  have hgood : ∀ᵐ ω ∂P, Good (fun t ↦ A t ω) (fun t ↦ B t ω) := by
    filter_upwards [hg] with ω h
    obtain ⟨h1, h2, h3⟩ := h A (by simp)
    obtain ⟨h4, h5, h6⟩ := h B (by simp)
    exact ⟨h1, h4, h2, h5, h3, h6⟩
  obtain ⟨A', hA'ad, hA'c, hAA'⟩ := Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable hc
    (fun t ↦ (ha t).stronglyMeasurable) (hgood.mono fun ω h ↦ h.ca)
  obtain ⟨B', hB'ad, hB'c, hBB'⟩ := Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable hc
    (fun t ↦ (hb t).stronglyMeasurable) (hgood.mono fun ω h ↦ h.cb)
  have hA'm (t : ℝ≥0) : Measurable (A' t) := (hA'ad t).measurable.mono (𝓕.le t) le_rfl
  have hB'm (t : ℝ≥0) : Measurable (B' t) := (hB'ad t).measurable.mono (𝓕.le t) le_rfl
  obtain ⟨hst, hinv⟩ := isStoppingTime_inverseRate hc (C := A + B) (ha.add hb) (hgood.mono fun ω h ↦ h.ca.add h.cb)
    (hgood.mono fun ω h ↦ h.sum_mono) (hgood.mono fun ω h ↦ by
      have h1 := h.a0
      have h2 := h.b0
      simp only [Pi.add_apply]
      linarith)
  have hX : Measurable fun ω t ↦ (A t ω, B t ω) :=
    measurable_pi_iff.2 fun t ↦ ((ha t).mono (𝓕.le t) le_rfl).prodMk ((hb t).mono (𝓕.le t) le_rfl)
  -- the finite inverse times are the survival events
  have hsurv : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, inverseRate (A + B) (s : ℝ) ω < ⊤ ↔ (fun t ↦ (A t ω, B t ω)) ∈ surv s := by
    filter_upwards [hgood, hinv] with ω h hi s
    rw [(hi s).1, h.surv_iff, terminalValue, lt_iSup_iff]
    refine exists_congr fun v ↦ ?_
    rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal]
    rfl
  have hval : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, inverseRate (A + B) (s : ℝ) ω < ⊤ →
      A ((inverseRate (A + B) (s : ℝ) ω).untopD 0) ω + B ((inverseRate (A + B) (s : ℝ) ω).untopD 0) ω = s := by
    filter_upwards [hinv] with ω hi s hs
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 hs.ne
    rw [← hv, WithTop.untopD_coe]
    exact (hi s).2 v hv.symm
  let S (s : ℝ≥0) : Set Ω := {ω | inverseRate (A + B) (s : ℝ) ω < ⊤}
  have hSa (s : ℝ≥0) : MeasurableSet[(hst s).ambientSpace] (S s) :=
    Kallenberg.Internal.BrownianCalculus.measurableSet_lt_top_ambientSpace (hst s)
  have hle (s : ℝ≥0) : (hst s).ambientSpace ≤ m := fun _ h ↦ h.1
  have hSm (s : ℝ≥0) : MeasurableSet (S s) := hle s _ (hSa s)
  let Y (s : ℝ≥0) : Ω → ℝ := stoppedValue A' (inverseRate (A + B) (s : ℝ))
  have hYa (s : ℝ≥0) : Measurable[(hst s).ambientSpace] (Y s) :=
    (measurable_stoppedValue (Kallenberg.Internal.StochasticCalculus.isStronglyProgressive_of_isRightContinuous hA'ad
      fun ω ↦ (hA'c ω).isRightContinuous) (hst s)).mono (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace (hst s)) le_rfl
  have hYm (s : ℝ≥0) : Measurable (Y s) := (hYa s).mono (hle s) le_rfl
  have hYA : ∀ᵐ ω ∂P, ∀ s, ω ∈ S s → Y s ω = A ((inverseRate (A + B) (s : ℝ) ω).untopD 0) ω := by
    filter_upwards [hAA'] with ω h s hs
    have hs' : inverseRate (A + B) (s : ℝ) ω < ⊤ := hs
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 hs'.ne
    rw [h]
    simp only [Y, stoppedValue, ← hv, WithTop.untopA, WithTop.untopD_coe]
  let sh (s : ℝ≥0) (ω : Ω) : ℝ≥0 → ℝ × ℝ := fun t ↦
    (A ((inverseRate (A + B) (s : ℝ) ω).untopD 0 + t) ω - A ((inverseRate (A + B) (s : ℝ) ω).untopD 0) ω,
      B ((inverseRate (A + B) (s : ℝ) ω).untopD 0 + t) ω - B ((inverseRate (A + B) (s : ℝ) ω).untopD 0) ω)
  -- the future is independent of the past, with the original law
  have hfut (s : ℝ≥0) {F : (ℝ≥0 → ℝ × ℝ) → ℝ≥0∞} (hF : Measurable F) :
      AEMeasurable (fun ω ↦ F (sh s ω)) P ∧ ∀ G : Ω → ℝ≥0∞, Measurable[(hst s).ambientSpace] G →
        ∫⁻ ω in S s, G ω * F (sh s ω) ∂P = (∫⁻ ω in S s, G ω ∂P) * ∫⁻ ω, F (fun t ↦ (A t ω, B t ω)) ∂P := by
    have hu : Measurable fun ω ↦ (inverseRate (A + B) (s : ℝ) ω).untopD 0 := (hst s).measurable'.untopD 0
    have hsh : AEMeasurable (sh s) P := by
      refine ⟨fun ω ↦ fun t : ℝ≥0 ↦
        (A' ((inverseRate (A + B) (s : ℝ) ω).untopD 0 + t) ω - A' ((inverseRate (A + B) (s : ℝ) ω).untopD 0) ω,
          B' ((inverseRate (A + B) (s : ℝ) ω).untopD 0 + t) ω - B' ((inverseRate (A + B) (s : ℝ) ω).untopD 0) ω),
        measurable_pi_iff.2 fun t ↦ ?_, ?_⟩
      · have h1 {D : ℝ≥0 → Ω → ℝ} (hD : ∀ t, Measurable (D t)) (hDc : ∀ ω, Continuous fun t ↦ D t ω) :
            Measurable fun ω ↦ D ((inverseRate (A + B) (s : ℝ) ω).untopD 0 + t) ω - D ((inverseRate (A + B) (s : ℝ) ω).untopD 0) ω :=
          (Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous hD (fun ω ↦ (hDc ω).isRightContinuous) (hu.add_const t)).sub
            (Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous hD (fun ω ↦ (hDc ω).isRightContinuous) hu)
        exact (h1 hA'm hA'c).prodMk (h1 hB'm hB'c)
      · filter_upwards [hAA', hBB'] with ω h1 h2
        simp only [sh, h1, h2]
    have hZ : AEMeasurable (fun ω ↦ F (sh s ω)) P := hF.comp_aemeasurable hsh
    refine ⟨hZ, fun G hG ↦ setLIntegral_mul_eq (hle s) (hSa s) hZ (fun D hD hDS ↦ ?_) hG⟩
    have h : (P.restrict D).map (sh s) = P D • P.map (fun ω t ↦ (A t ω, B t ω)) :=
      hr s _ rfl (hst s) D hD fun ω hω ↦ LT.lt.ne (hDS hω : inverseRate (A + B) (s : ℝ) ω < ⊤)
    calc ∫⁻ ω in D, F (sh s ω) ∂P = ∫⁻ f, F f ∂((P.restrict D).map (sh s)) :=
          (lintegral_map' hF.aemeasurable hsh.restrict).symm
      _ = ∫⁻ f, F f ∂(P D • P.map (fun ω t ↦ (A t ω, B t ω))) := by rw [← h]
      _ = P D * ∫⁻ ω, F (fun t ↦ (A t ω, B t ω)) ∂P := by rw [lintegral_smul_measure, lintegral_map hF hX, smul_eq_mul]
  -- the moments on survival
  let M (k : ℕ) (t : ℝ≥0) : ℝ≥0∞ := ∫⁻ ω, test k t (fun v ↦ (A v ω, B v ω)) ∂P
  have hMS (k : ℕ) (s : ℝ≥0) : M k s = ∫⁻ ω in S s, ENNReal.ofReal (Y s ω) ^ k ∂P := by
    rw [← lintegral_indicator (hSm s)]
    refine lintegral_congr_ae ?_
    filter_upwards [hgood, hsurv, hval, hYA] with ω h h1 h2 h3
    by_cases hω : ω ∈ S s
    · rw [Set.indicator_of_mem hω, test, Set.indicator_of_mem ((h1 s).1 hω), h.val_eq (h2 s hω), h3 s hω]
    · rw [Set.indicator_of_notMem hω, test, Set.indicator_of_notMem fun h' ↦ hω ((h1 s).2 h')]
  have hMadd (k : ℕ) (s t : ℝ≥0) : M k (s + t) = ∫⁻ ω in S s, test k (s + t) (fun v ↦ (A v ω, B v ω)) ∂P := by
    rw [← lintegral_indicator (hSm s)]
    refine lintegral_congr_ae ?_
    filter_upwards [hsurv] with ω h1
    by_cases hω : ω ∈ S s
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω, test, Set.indicator_of_notMem]
      rintro ⟨n, hn⟩
      refine hω ((h1 s).2 ⟨n, lt_of_le_of_lt ?_ hn⟩)
      exact_mod_cast le_self_add
  have hstep (s t : ℝ≥0) : ∀ᵐ ω ∂P.restrict (S s),
      test 0 (s + t) (fun v ↦ (A v ω, B v ω)) = test 0 t (sh s ω) ∧
      test 1 (s + t) (fun v ↦ (A v ω, B v ω)) = ENNReal.ofReal (Y s ω) * test 0 t (sh s ω) + test 1 t (sh s ω) ∧
      test 2 (s + t) (fun v ↦ (A v ω, B v ω)) = ENNReal.ofReal (Y s ω) ^ 2 * test 0 t (sh s ω) +
        2 * (ENNReal.ofReal (Y s ω) * test 1 t (sh s ω)) + test 2 t (sh s ω) := by
    refine (ae_restrict_iff' (hSm s)).2 ?_
    filter_upwards [hgood, hsurv, hval, hYA] with ω h h1 h2 h3 hω
    rw [h3 s hω]
    exact h.test_add (t := t) (h2 s hω) fun h' ↦ ⟨_, h2 (s + t) ((h1 (s + t)).2 h')⟩
  have hYk (s : ℝ≥0) (k : ℕ) : Measurable[(hst s).ambientSpace] fun ω ↦ ENNReal.ofReal (Y s ω) ^ k :=
    (ENNReal.measurable_ofReal.comp (hYa s)).pow_const k
  have hMm (s : ℝ≥0) (j k : ℕ) (t : ℝ≥0) :
      ∫⁻ ω in S s, ENNReal.ofReal (Y s ω) ^ j * test k t (sh s ω) ∂P = M j s * M k t := by
    rw [hMS j]
    exact (hfut s (measurable_test k t)).2 _ (hYk s j)
  have hmm (s : ℝ≥0) (j k : ℕ) (t : ℝ≥0) :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (Y s ω) ^ j * test k t (sh s ω)) (P.restrict (S s)) :=
    (((hYk s j).mono (hle s) le_rfl).aemeasurable.mul (hfut s (measurable_test k t)).1).restrict
  have hM0 (s t : ℝ≥0) : M 0 (s + t) = M 0 s * M 0 t := by
    rw [hMadd, ← hMm]
    refine lintegral_congr_ae ?_
    filter_upwards [hstep s t] with ω hω
    rw [hω.1, pow_zero, one_mul]
  have hM1 (s t : ℝ≥0) : M 1 (s + t) = M 1 s * M 0 t + M 0 s * M 1 t := by
    rw [hMadd, ← hMm, ← hMm, ← lintegral_add_left' (hmm s 1 0 t)]
    refine lintegral_congr_ae ?_
    filter_upwards [hstep s t] with ω hω
    rw [hω.2.1, pow_zero, one_mul, pow_one]
  have hM2 (s t : ℝ≥0) : M 2 (s + t) = M 2 s * M 0 t + 2 * (M 1 s * M 1 t) + M 0 s * M 2 t := by
    have m12 : AEMeasurable (fun ω ↦ ENNReal.ofReal (Y s ω) ^ 2 * test 0 t (sh s ω) +
        2 * (ENNReal.ofReal (Y s ω) ^ 1 * test 1 t (sh s ω))) (P.restrict (S s)) :=
      (hmm s 2 0 t).add ((hmm s 1 1 t).const_mul 2)
    rw [hMadd, ← hMm, ← hMm, ← hMm, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_left' (hmm s 2 0 t),
      ← lintegral_add_left' m12]
    refine lintegral_congr_ae ?_
    filter_upwards [hstep s t] with ω hω
    rw [hω.2.2, pow_zero, one_mul, pow_one]
  have hY01 (s : ℝ≥0) : ∀ᵐ ω ∂P.restrict (S s), 0 ≤ Y s ω ∧ Y s ω ≤ s := by
    refine (ae_restrict_iff' (hSm s)).2 ?_
    filter_upwards [hgood, hval, hYA] with ω h h2 h3 hω
    have h4 := h2 s hω
    have h5 : 0 ≤ B ((inverseRate (A + B) (s : ℝ) ω).untopD 0) ω := h.b0 ▸ h.mb zero_le
    rw [h3 s hω]
    exact ⟨h.nonneg _, by linarith⟩
  have hM0S (s : ℝ≥0) : M 0 s = P (S s) := by simp [hMS]
  have hMle (k : ℕ) (s : ℝ≥0) : M k s ≤ ENNReal.ofReal ((s : ℝ) ^ k) * M 0 s := by
    rw [hMS k, hM0S, ← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [hY01 s] with ω hω
    rw [← ENNReal.ofReal_pow hω.1]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hω.1 hω.2 k)
  have hM0top (s : ℝ≥0) : M 0 s ≠ ⊤ := hM0S s ▸ measure_ne_top _ _
  have hMtop (k : ℕ) (s : ℝ≥0) : M k s ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hM0top s)) (hMle k s)
  -- survival has positive probability at every level
  have hpos (s : ℝ≥0) : M 0 s ≠ 0 := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, M 0 (1 / (n + 1)) ≠ 0 := by
      by_contra! hcon
      have h1 : ∀ᵐ ω ∂P, ∀ n : ℕ, ω ∉ S (1 / (n + 1)) :=
        ae_all_iff.2 fun n ↦ measure_eq_zero_iff_ae_notMem.1 (hM0S _ ▸ hcon n)
      obtain ⟨ω, h, h2, h3, h4⟩ := (hgood.and (hsurv.and (h1.and hp))).exists
      obtain ⟨v, hv⟩ := lt_iSup_iff.1 h4
      have hv' : 0 < B v ω := ENNReal.ofReal_pos.1 hv
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hv'
      refine h3 n ((h2 _).2 (h.surv_iff _ |>.2 ⟨v, ?_⟩))
      have h5 := h.nonneg v
      push_cast
      linarith
    have hmul (j : ℕ) : M 0 ((j + 1 : ℕ) * (1 / (n + 1))) ≠ 0 := by
      induction j with
      | zero => simpa using hn
      | succ j ih =>
        rw [Nat.cast_succ (j + 1), add_mul, one_mul, hM0]
        exact mul_ne_zero ih hn
    obtain ⟨j, hj⟩ := exists_nat_ge (s * (n + 1))
    have hsj : s ≤ (j + 1 : ℕ) * (1 / (n + 1)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      exact hj.trans (by exact_mod_cast Nat.le_succ j)
    obtain ⟨r, hr'⟩ := exists_add_of_le hsj
    have h := hmul j
    rw [hr', hM0] at h
    exact left_ne_zero_of_mul h
  obtain ⟨k, hk⟩ := exists_linear_of_moments (p := fun s ↦ (M 0 s).toReal) (a := fun s ↦ (M 1 s).toReal) (b := fun s ↦ (M 2 s).toReal)
    (fun s t ↦ by simp only [hM0, ENNReal.toReal_mul])
    (fun s t ↦ by
      simp only [hM1]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top (hMtop _ _) (hMtop _ _)) (ENNReal.mul_ne_top (hMtop _ _) (hMtop _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul])
    (fun s t ↦ by
      have e (i j : ℕ) : M i s * M j t ≠ ⊤ := ENNReal.mul_ne_top (hMtop _ _) (hMtop _ _)
      have e' : 2 * (M 1 s * M 1 t) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top (e _ _)
      simp only [hM2]
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨e _ _, e'⟩) (e _ _), ENNReal.toReal_add (e _ _) e']
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat])
    (fun s ↦ ENNReal.toReal_pos (hpos s) (hM0top s)) (fun s ↦ ENNReal.toReal_nonneg)
    (fun s ↦ by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hM0top s)) (hMle 1 s)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), pow_one] at h)
    (fun s ↦ ENNReal.toReal_nonneg)
    (fun s ↦ by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hM0top s)) (hMle 2 s)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h)
  -- the first clock has the value `k s` at the level `s`
  have hlin (s : ℝ≥0) : ∀ᵐ ω ∂P, ω ∈ S s → Y s ω = k * s := by
    refine (ae_restrict_iff' (hSm s)).1 ?_
    have hint (j : ℕ) : ∫ ω in S s, Y s ω ^ j ∂P = (M j s).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae ((hY01 s).mono fun ω h ↦ pow_nonneg h.1 j) ((hYm s).pow_const j).aestronglyMeasurable, hMS]
      congr 1
      refine lintegral_congr_ae ((hY01 s).mono fun ω h ↦ ?_)
      exact ENNReal.ofReal_pow h.1 j
    have hi (j : ℕ) : Integrable (fun ω ↦ Y s ω ^ j) (P.restrict (S s)) := by
      refine Integrable.of_bound ((hYm s).pow_const j).aestronglyMeasurable ((s : ℝ) ^ j) ((hY01 s).mono fun ω h ↦ ?_)
      rw [Real.norm_of_nonneg (pow_nonneg h.1 j)]
      exact pow_le_pow_left₀ h.1 h.2 j
    have hsq : ∀ ω, (Y s ω - k * s) ^ 2 = Y s ω ^ 2 - 2 * (k * s) * Y s ω ^ 1 + (k * s) ^ 2 * Y s ω ^ 0 := fun ω ↦ by ring
    have hi21 : Integrable (fun ω ↦ Y s ω ^ 2 - 2 * (k * s) * Y s ω ^ 1) (P.restrict (S s)) := (hi 2).sub ((hi 1).const_mul _)
    have hz : ∫ ω in S s, (Y s ω - k * s) ^ 2 ∂P = 0 := by
      simp only [hsq]
      rw [integral_add hi21 ((hi 0).const_mul _), integral_sub (hi 2) ((hi 1).const_mul _),
        integral_const_mul, integral_const_mul, hint, hint, hint, (hk s).1, (hk s).2]
      ring
    have hi' : Integrable (fun ω ↦ (Y s ω - k * s) ^ 2) (P.restrict (S s)) := by
      simp only [hsq]
      exact hi21.add ((hi 0).const_mul _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hi').1 hz] with ω hω
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hω)
  have hfin : ∀ᵐ ω ∂P, ∀ t, A t ω = k * (A t ω + B t ω) := by
    filter_upwards [hgood, hsurv, hval, hYA, ae_all_iff.2 fun n ↦ hlin (denseSeq ℝ≥0 n)] with ω h h1 h2 h3 h4
    refine h.eq_mul fun n hn ↦ ?_
    have hS := (h1 _).2 ((h.surv_iff _).2 hn)
    exact ⟨_, h2 _ hS, (h3 _ hS).symm.trans (h4 n hS)⟩
  have hk1 : k < 1 := by
    obtain ⟨ω, h, h1, h2⟩ := (hgood.and (hfin.and hp)).exists
    obtain ⟨v, hv⟩ := lt_iSup_iff.1 h2
    have hv' : 0 < B v ω := ENNReal.ofReal_pos.1 hv
    have h3 := h.nonneg v
    have h4 := h1 v
    by_contra! hcon
    have h5 : (1 : ℝ) ≤ k := by exact_mod_cast hcon
    nlinarith
  refine ⟨k / (1 - k), ?_⟩
  filter_upwards [hfin] with ω h t
  have h1 : (0 : ℝ) < 1 - k := sub_pos.2 (by exact_mod_cast hk1)
  have h2 := h t
  rw [NNReal.coe_div, NNReal.coe_sub hk1.le, NNReal.coe_one, div_mul_eq_mul_div, eq_div_iff h1.ne']
  linarith

end Kallenberg.Internal.LocalTime.ClockRatio
