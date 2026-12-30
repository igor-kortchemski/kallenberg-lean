/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.InverseLocalTime
public import Kallenberg.Internal.LocalTime.PathMeasureCalculus
public import Kallenberg.Internal.LocalTime.RegularAdditiveVersions
public import Kallenberg.Internal.LocalTime.PointHittingTimes

/-! # Auxiliary results ([kallenberg2021], 29.24 (iii): the potential of a local time)

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.AdditiveLocalTimes`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

/-! ### Shrinking neighbourhoods of a point -/

section ShrinkingBalls

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]

/-- The radius `1 / (n + 1)` used for shrinking balls. -/
private noncomputable def ballRadius (n : ℕ) : ℝ≥0 := 1 / ((n : ℝ≥0) + 1)

private lemma ballRadius_pos (n : ℕ) : 0 < ballRadius n := by
  dsimp [ballRadius]
  positivity

private lemma ballRadius_antitone : Antitone ballRadius := by
  intro n m hnm
  dsimp [ballRadius]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hnm)

/-- For the one-point compactification of `S`, there is a decreasing family of open balls around any
point whose closures shrink to the point in the strong sense that any sequence in the closures
converges to it. -/
private lemma exists_ball_family (a : OnePoint S) :
    ∃ B : ℕ → Set (OnePoint S),
      (∀ n, IsOpen (B n)) ∧ Antitone B ∧ (∀ n, a ∈ B n) ∧
      (∀ y : ℕ → OnePoint S, (∀ n, y n ∈ closure (B n)) → Tendsto y atTop (𝓝 a)) := by
  have hPol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  let _ : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  let B : ℕ → Set (OnePoint S) := fun n ↦ Metric.ball a (ballRadius n : ℝ)
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro n
    exact Metric.isOpen_ball
  · intro n m hnm
    apply Metric.ball_subset_ball
    exact NNReal.coe_le_coe.2 (ballRadius_antitone hnm)
  · intro n
    exact Metric.mem_ball_self (NNReal.coe_pos.2 (ballRadius_pos n))
  · intro y hy
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle : ballRadius n ≤ ballRadius N := ballRadius_antitone hn
    have hcl : y n ∈ Metric.closedBall a (ballRadius n : ℝ) :=
      Metric.closure_ball_subset_closedBall (hy n)
    have hdist : dist (y n) a ≤ (ballRadius n : ℝ) := Metric.mem_closedBall.1 hcl
    have hleR : (ballRadius n : ℝ) ≤ (ballRadius N : ℝ) := NNReal.coe_le_coe.2 hle
    have hNeq : (ballRadius N : ℝ) = 1 / ((N : ℝ) + 1) := by
      dsimp [ballRadius]
      push_cast
      rfl
    have hNlt : (1 : ℝ) / ((N : ℝ) + 1) < ε := by simpa using hN
    exact lt_of_le_of_lt (hdist.trans (hleR.trans_eq hNeq)) hNlt

end ShrinkingBalls

/-! ### The unit discount and the inverse times of a local time -/

/-- The unit discount `e^{-t}` in `[0, ∞]`. -/
private noncomputable def discountOne (t : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(1 * t)))

private lemma measurable_discountOne : Measurable discountOne := by
  unfold discountOne
  fun_prop

private lemma discountOne_add (s t : ℝ≥0) :
    discountOne (s + t) = discountOne s * discountOne t := by
  simp only [discountOne, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 2
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

/-- The discount `e^{-τ}` in `[0, ∞]`, with `e^{-∞} = 0`, for a time `τ` in `WithTop ℝ≥0`. -/
private noncomputable def expNegTime (τ : WithTop ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (ENNReal.expNeg (timeToENNReal τ))

private lemma expNegTime_coe (t : ℝ≥0) : expNegTime (t : WithTop ℝ≥0) = discountOne t := by
  unfold expNegTime discountOne
  change ENNReal.ofReal (ENNReal.expNeg (t : ℝ≥0∞)) = ENNReal.ofReal (Real.exp (-(1 * t)))
  rw [ENNReal.expNeg_coe]
  congr 1
  ring_nf

private lemma expNegTime_top : expNegTime ⊤ = 0 := by
  unfold expNegTime
  have h : timeToENNReal ⊤ = ∞ := rfl
  rw [h, ENNReal.expNeg_top, ENNReal.ofReal_zero]

private lemma expNegTime_le_one (τ : WithTop ℝ≥0) : expNegTime τ ≤ 1 := by
  unfold expNegTime
  rw [ENNReal.ofReal_le_one]
  exact Kallenberg.Internal.PointProcesses.expNeg_le_one (timeToENNReal τ)

/-- If a nonnegative function vanishes outside a measurable set, its integral over the set is its
total integral. -/
private lemma setLIntegral_eq_lintegral_of_eq_zero_compl {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {f : α → ℝ≥0∞} (hf : ∀ x, x ∉ s → f x = 0) :
    ∫⁻ x in s, f x ∂μ = ∫⁻ x, f x ∂μ := by
  rw [← lintegral_indicator hs f]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, hf x hx]

section Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)} {L : ℝ≥0 → FellerPath S → ℝ} {a : OnePoint S}

omit [SecondCountableTopology S] [BorelSpace (OnePoint S)] in
/-- The interval `(κ_n, κ_{n+1}]` cut out by the inverse times has mass at most one for the path
measure of a regular local time. -/
private lemma pathMeasure_inverseTime_interval_le_one (hLa : Adapted (fellerFiltration S) L) {ω : FellerPath S}
    (hω : IsLocalTimePath L a ω) (n : ℕ) :
    pathMeasure (fun t ↦ L t ω)
      {t : ℝ≥0 | inverseTime hLa n ω < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ inverseTime hLa (n + 1) ω} ≤ 1 := by
  set S_n : Set ℝ≥0 :=
    {t : ℝ≥0 | inverseTime hLa n ω < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ inverseTime hLa (n + 1) ω}
  set μ := pathMeasure (fun t ↦ L t ω)
  have hmono := hω.monotone
  have hcont := hω.continuous
  have hrc : IsRightContinuous (fun t ↦ L t ω) := hcont.isRightContinuous
  by_cases htop : inverseTime hLa (n + 1) ω = ⊤
  · by_cases hntop : inverseTime hLa n ω = ⊤
    · have hempty : S_n = ∅ := by
        ext t
        simp only [S_n, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        rw [hntop] at h
        exact not_top_lt h.1
      rw [hempty, measure_empty]
      exact zero_le_one
    · obtain ⟨t0, ht0⟩ := WithTop.ne_top_iff_exists.1 hntop
      have hS : S_n = Set.Ioi t0 := by
        ext t
        simp only [S_n, Set.mem_ofPred_eq, Set.mem_Ioi]
        rw [← ht0]
        constructor
        · intro h
          exact WithTop.coe_lt_coe.1 h.1
        · intro h
          exact ⟨WithTop.coe_lt_coe.2 h, by rw [htop]; exact le_top⟩
      rw [hS]
      have hLt0 : L t0 ω = n := by
        have := apply_inverseTime hLa hω.zero hω.monotone hω.continuous (n := n) (t := t0) ht0.symm
        exact this
      have hbound : ∀ m : ℕ, μ (Set.Ioc t0 (t0 + (m : ℝ≥0))) ≤ 1 := by
        intro m
        have hspec := (Kallenberg.Internal.Compensator.pathMeasure_spec hmono hrc).1 t0 (t0 + (m : ℝ≥0))
        change pathMeasure (fun t ↦ L t ω) (Set.Ioc t0 (t0 + (m : ℝ≥0))) ≤ 1
        rw [hspec]
        refine ENNReal.ofReal_le_one.2 ?_
        have hLtm : L (t0 + (m : ℝ≥0)) ω ≤ (n : ℝ) + 1 := by
          have hle : ((t0 + (m : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0) ≤ inverseTime hLa (n + 1) ω := by
            rw [htop]
            exact le_top
          have h := (coe_le_inverseTime_iff hLa hω.zero hω.monotone hω.continuous (n + 1)
            (t0 + (m : ℝ≥0))).1 hle
          push_cast at h
          exact h
        rw [hLt0]
        linarith
      have hunion : Set.Ioi t0 = ⋃ m : ℕ, Set.Ioc t0 (t0 + (m : ℝ≥0)) := by
        ext t
        simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
        constructor
        · intro ht
          obtain ⟨m, hm⟩ := exists_nat_ge (t - t0)
          refine ⟨m, ht, ?_⟩
          have h := add_le_add_left hm t0
          rw [tsub_add_cancel_of_le ht.le] at h
          simpa [add_comm] using h
        · rintro ⟨m, ht, -⟩
          exact ht
      have hmonoSet : Monotone (fun m : ℕ => Set.Ioc t0 (t0 + (m : ℝ≥0))) := by
        intro p q hpq
        apply Set.Ioc_subset_Ioc_right
        exact add_le_add_right (Nat.cast_le.2 hpq) t0
      change μ (Set.Ioi t0) ≤ 1
      rw [hunion, hmonoSet.measure_iUnion]
      exact iSup_le hbound
  · have hntop' : inverseTime hLa n ω ≠ ⊤ := by
      intro h
      have hle : inverseTime hLa n ω ≤ inverseTime hLa (n + 1) ω :=
        monotone_inverseTime hLa hω.zero hω.monotone hω.continuous n.le_succ
      rw [h] at hle
      exact htop (top_le_iff.mp hle)
    obtain ⟨ta, hta⟩ := WithTop.ne_top_iff_exists.1 hntop'
    obtain ⟨tb, htb⟩ := WithTop.ne_top_iff_exists.1 htop
    have hta' : inverseTime hLa n ω = (ta : WithTop ℝ≥0) := hta.symm
    have htb' : inverseTime hLa (n + 1) ω = (tb : WithTop ℝ≥0) := htb.symm
    have hS : S_n = Set.Ioc ta tb := by
      ext t
      simp only [S_n, Set.mem_ofPred_eq, Set.mem_Ioc]
      rw [hta', htb']
      exact ⟨fun h => ⟨WithTop.coe_lt_coe.1 h.1, WithTop.coe_le_coe.1 h.2⟩,
        fun h => ⟨WithTop.coe_lt_coe.2 h.1, WithTop.coe_le_coe.2 h.2⟩⟩
    have hLta : L ta ω = (n : ℝ) :=
      apply_inverseTime hLa hω.zero hω.monotone hω.continuous (n := n) (t := ta) hta.symm
    have hLtb : L tb ω = ((n + 1 : ℕ) : ℝ) :=
      apply_inverseTime hLa hω.zero hω.monotone hω.continuous (n := n + 1) (t := tb) htb.symm
    change μ S_n ≤ 1
    rw [hS, (Kallenberg.Internal.Compensator.pathMeasure_spec hmono hrc).1 ta tb, hLta, hLtb]
    have hcast : (((n + 1 : ℕ) : ℝ) - (n : ℝ)) = 1 := by push_cast; ring
    rw [hcast, ENNReal.ofReal_one]

private lemma discountOne_antitone : Antitone discountOne := by
  intro s t hst
  unfold discountOne
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have h : ((s : ℝ≥0) : ℝ) ≤ ((t : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 hst
  linarith

/-- The interval `(a, b]` in the image of `ℝ≥0` inside `WithTop ℝ≥0` is measurable. -/
private lemma measurableSet_preimage_Ioc (a b : WithTop ℝ≥0) :
    MeasurableSet {t : ℝ≥0 | a < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ b} := by
  by_cases ha : a = ⊤
  · have hempty : {t : ℝ≥0 | a < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ b} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      rw [ha] at h
      exact not_top_lt h.1
    rw [hempty]
    exact MeasurableSet.empty
  · obtain ⟨ta, hta⟩ := WithTop.ne_top_iff_exists.1 ha
    by_cases hb : b = ⊤
    · have hS : {t : ℝ≥0 | a < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ b} = Set.Ioi ta := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
        rw [← hta]
        constructor
        · intro h
          exact WithTop.coe_lt_coe.1 h.1
        · intro h
          exact ⟨WithTop.coe_lt_coe.2 h, by rw [hb]; exact le_top⟩
      rw [hS]
      exact measurableSet_Ioi
    · obtain ⟨tb, htb⟩ := WithTop.ne_top_iff_exists.1 hb
      have hta' : a = (ta : WithTop ℝ≥0) := hta.symm
      have htb' : b = (tb : WithTop ℝ≥0) := htb.symm
      have hS : {t : ℝ≥0 | a < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ b} = Set.Ioc ta tb := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_Ioc]
        rw [hta', htb']
        constructor
        · intro h
          exact ⟨WithTop.coe_lt_coe.1 h.1, WithTop.coe_le_coe.1 h.2⟩
        · intro h
          exact ⟨WithTop.coe_lt_coe.2 h.1, WithTop.coe_le_coe.2 h.2⟩
      rw [hS]
      exact measurableSet_Ioc

omit [SecondCountableTopology S] [BorelSpace (OnePoint S)] in
/-- On a regular path of a local time with `κ_0 = 0`, the discounted path measure is bounded by the
sum of the discounts at the inverse times. -/
private lemma lintegral_discountOne_le_tsum_expNeg_inverseTime (hLa : Adapted (fellerFiltration S) L) {ω : FellerPath S}
    (hω : IsLocalTimePath L a ω) (hκ0 : inverseTime hLa 0 ω = 0) :
    ∫⁻ t, discountOne t ∂pathMeasure (fun t ↦ L t ω) ≤
      ∑' n : ℕ, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hLa n ω))) := by
  set μ := pathMeasure (fun t ↦ L t ω)
  set κ : ℕ → WithTop ℝ≥0 := fun n ↦ inverseTime hLa n ω
  set S_n : ℕ → Set ℝ≥0 := fun n ↦
    {t : ℝ≥0 | κ n < (t : WithTop ℝ≥0) ∧ (t : WithTop ℝ≥0) ≤ κ (n + 1)}
  have hμ0 : μ {0} = 0 :=
    Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero hω.monotone hω.continuous.isRightContinuous
  have hae : ∀ᵐ t ∂μ, t ∈ Set.Ioi (0 : ℝ≥0) := by
    rw [ae_iff]
    have hcompl : {t : ℝ≥0 | ¬ t ∈ Set.Ioi (0 : ℝ≥0)} = {0} := by
      ext t
      simp [pos_iff_ne_zero]
    rw [hcompl, hμ0]
  have hIoi : ∫⁻ t, discountOne t ∂μ = ∫⁻ t in Set.Ioi (0 : ℝ≥0), discountOne t ∂μ := by
    conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem hae]
  have hcover : Set.Ioi (0 : ℝ≥0) = ⋃ n, S_n n := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_iUnion, S_n, Set.mem_ofPred_eq]
    constructor
    · intro ht
      have hNex : ∃ N : ℕ, (t : WithTop ℝ≥0) ≤ κ N :=
        exists_coe_le_inverseTime hLa hω.zero hω.monotone hω.continuous t
      let N := Nat.find hNex
      have hNspec : (t : WithTop ℝ≥0) ≤ κ N := Nat.find_spec hNex
      have hNpos : N ≠ 0 := by
        intro hN0
        rw [hN0] at hNspec
        have hle : t ≤ 0 := WithTop.coe_le_coe.1 (by simpa [κ, hκ0] using hNspec)
        exact not_lt.2 hle ht
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hNpos
      refine ⟨n, ?_, ?_⟩
      · have hmin : ¬ (t : WithTop ℝ≥0) ≤ κ n := by
          have hnlt : n < N := by omega
          exact Nat.find_min hNex hnlt
        exact lt_of_not_ge hmin
      · simpa [hn] using hNspec
    · rintro ⟨n, hlt, -⟩
      have hle : κ 0 ≤ κ n :=
        monotone_inverseTime hLa hω.zero hω.monotone hω.continuous (Nat.zero_le n)
      change inverseTime hLa 0 ω ≤ inverseTime hLa n ω at hle
      rw [hκ0] at hle
      have h0lt : ((0 : ℝ≥0) : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := lt_of_le_of_lt hle hlt
      exact WithTop.coe_lt_coe.1 (by simpa using h0lt)
  have hbound : ∀ n : ℕ, ∫⁻ t in S_n n, discountOne t ∂μ ≤
      ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (κ n))) := by
    intro n
    by_cases htop : κ n = ⊤
    · have hempty : S_n n = ∅ := by
        ext t
        simp only [S_n, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        rw [htop] at h
        exact not_top_lt h.1
      rw [hempty]
      simp only [Measure.restrict_empty, lintegral_zero_measure, zero_le]
    · obtain ⟨t0, ht0⟩ := WithTop.ne_top_iff_exists.1 htop
      have hSmeas : MeasurableSet (S_n n) := measurableSet_preimage_Ioc (κ n) (κ (n + 1))
      have hle : ∫⁻ t in S_n n, discountOne t ∂μ ≤ ∫⁻ t in S_n n, discountOne t0 ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hSmeas] with t ht
        have hlt : t0 < t := by
          have := ht.1
          rw [← ht0] at this
          exact WithTop.coe_lt_coe.1 this
        exact discountOne_antitone hlt.le
      calc ∫⁻ t in S_n n, discountOne t ∂μ
          ≤ ∫⁻ t in S_n n, discountOne t0 ∂μ := hle
        _ = discountOne t0 * μ (S_n n) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ ≤ discountOne t0 * 1 := by
            gcongr
            exact pathMeasure_inverseTime_interval_le_one hLa hω n
        _ = discountOne t0 := mul_one _
        _ = ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (κ n))) := by
            rw [← ht0]
            change discountOne t0 = ENNReal.ofReal (ENNReal.expNeg (t0 : ℝ≥0∞))
            rw [discountOne, ENNReal.expNeg_coe]
            congr 1
            ring_nf
  calc ∫⁻ t, discountOne t ∂μ
      = ∫⁻ t in Set.Ioi (0 : ℝ≥0), discountOne t ∂μ := hIoi
    _ = ∫⁻ t in ⋃ n, S_n n, discountOne t ∂μ := by rw [hcover]
    _ ≤ ∑' n, ∫⁻ t in S_n n, discountOne t ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' n, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (κ n))) := ENNReal.tsum_le_tsum hbound

/-- [kallenberg2021], Theorem 29.24 (iii): the unit potential of a local time at its own starting
point is finite. -/
private lemma additivePotential_one_lt_top (hQ : IsFellerFamily T Q)
    (hL : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (fun t ω ↦ ω.1 t) a L) :
    additivePotential Q L 1 a < ∞ := by
  have hLa := hL.isPerfectAdditiveFunctional.adapted
  set r : ℝ≥0∞ :=
    ∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hLa 1 ω))) ∂Q a
  have hr_lt : r < 1 := (measure_inverse_one hQ hL a).2
  have hκ0 : ∀ᵐ ω ∂Q a, inverseTime hLa 0 ω = 0 := ae_inverse_zero_eq_zero hQ hL
  have hpath : ∀ᵐ ω ∂Q a,
      ∫⁻ t, discountOne t ∂pathMeasure (fun t ↦ L t ω) ≤
        ∑' n : ℕ, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hLa n ω))) := by
    filter_upwards [ae_isLocalTimePath hQ hL a, hκ0] with ω hω hκ
    exact lintegral_discountOne_le_tsum_expNeg_inverseTime hLa hω hκ
  have hmeas_n (n : ℕ) : Measurable fun ω : FellerPath S =>
      ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hLa n ω))) := by
    have hG : (isStoppingTime_inverseTime_feller hLa n).ambientSpace ≤
        (inferInstance : MeasurableSpace (FellerPath S)) := fun _ h => h.1
    exact (measurable_expNeg_inverseTime hLa n).mono hG le_rfl
  have hmono : ∫⁻ ω, ∫⁻ t, discountOne t ∂pathMeasure (fun t ↦ L t ω) ∂Q a ≤ ∑' n : ℕ, r ^ n := by
    calc ∫⁻ ω, ∫⁻ t, discountOne t ∂pathMeasure (fun t ↦ L t ω) ∂Q a
        ≤ ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hLa n ω))) ∂Q a :=
          lintegral_mono_ae hpath
      _ = ∑' n : ℕ, ∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal (inverseTime hLa n ω))) ∂Q a :=
          lintegral_tsum fun n => (hmeas_n n).aemeasurable
      _ ≤ ∑' n : ℕ, r ^ n := ENNReal.tsum_le_tsum fun n =>
          lintegral_expNeg_inverseTime_le_pow hQ hL a n
  have hr_inv_lt_top : (1 - r)⁻¹ < ∞ :=
    ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr_lt)
  rw [additivePotential]
  refine lt_of_le_of_lt hmono ?_
  rw [ENNReal.tsum_geometric r]
  exact hr_inv_lt_top

/-- The hitting time of a set is bounded above by any positive time at which the process is in the
set. -/
private lemma hittingPos_le_of_mem {Ω S : Type*} {X : ℝ≥0 → Ω → S} {B : Set S} {ω : Ω} {r : ℝ≥0}
    (hr0 : 0 < r) (hrB : X r ω ∈ B) : hittingPos X B ω ≤ (r : WithTop ℝ≥0) :=
  sInf_le ⟨r, ⟨hr0, hrB⟩, rfl⟩

/-- [kallenberg2021], Theorem 29.24: the inverse at the level `0` of a local time at `a` is the
hitting time of `a`, almost surely under every initial law. -/
private lemma ae_inverseTime_zero_eq_hittingPos (hQ : IsFellerFamily T Q) {a : S} {L : ℝ≥0 → FellerPath S → ℝ}
    (hL : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1)
      (fun t ω ↦ ω.1 t) (a : OnePoint S) L) (x : OnePoint S) :
    ∀ᵐ ω ∂Q x, inverseTime hL.isPerfectAdditiveFunctional.adapted 0 ω =
      hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)} ω := by
  have hLa := hL.isPerfectAdditiveFunctional.adapted
  have hreg : IsRegularForItself Q (fun t (ω : FellerPath S) ↦ ω.1 t) (a : OnePoint S) :=
    isRegularForItself_of_isAdditiveLocalTime hQ hL
  obtain ⟨B, hBopen, hBanti, hBmem, hBconv⟩ := exists_ball_family (a : OnePoint S)
  let T : FellerPath S → WithTop ℝ≥0 := fellerHittingTimeSup B
  let τ : FellerPath S → WithTop ℝ≥0 := hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)}
  have hTstop : IsStoppingTime (fellerFiltration S) T :=
    isStoppingTime_fellerHittingTimeSup_of_isOpen hBopen
  have hTmeas : MeasurableSet {ω : FellerPath S | T ω ≠ ⊤} :=
    (Kallenberg.Internal.Martingale.measurable_ambientSpace hTstop (measurableSet_singleton ⊤).compl).1
  have hT_eq_tau : ∀ᵐ ω ∂Q x, T ω = τ ω := by
    have h := ae_eq_hittingPos_singleton_of_isRegularForItself hQ a hreg (Measure.dirac x)
      hBopen hBanti hBmem hBconv
    rw [Measure.dirac_bind Q.measurable] at h
    exact h
  have hXT : ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, T ω = (t : WithTop ℝ≥0) → ω.1 t = (a : OnePoint S) := by
    have h := ae_eval_fellerHittingTimeSup_eq hQ a (Measure.dirac x) hBopen hBanti hBmem hBconv
    rw [Measure.dirac_bind Q.measurable] at h
    exact h
  have hκmeas : Measurable (inverseTime hLa 0) := by
    have hG : (isStoppingTime_inverseTime_feller hLa 0).ambientSpace ≤
        (inferInstance : MeasurableSpace (FellerPath S)) := fun _ h => h.1
    exact (Kallenberg.Internal.Martingale.measurable_ambientSpace
      (isStoppingTime_inverseTime_feller hLa 0)).mono hG le_rfl
  let ξ : FellerPath S → ℝ≥0∞ := {y | inverseTime hLa 0 y ≠ 0}.indicator fun _ ↦ (1 : ℝ≥0∞)
  have hξmeas : Measurable ξ := Measurable.indicator measurable_const (hκmeas (measurableSet_singleton 0).compl)
  have hξ_zero_a : ∫⁻ y, ξ y ∂Q (a : OnePoint S) = 0 := by
    have hsetmeas : MeasurableSet {y : FellerPath S | inverseTime hLa 0 y ≠ 0} :=
      hκmeas (measurableSet_singleton 0).compl
    have hsetzero : Q (a : OnePoint S) {y : FellerPath S | inverseTime hLa 0 y ≠ 0} = 0 := by
      simpa using (ae_iff.mp (ae_inverse_zero_eq_zero hQ hL))
    change ∫⁻ y, ({y : FellerPath S | inverseTime hLa 0 y ≠ 0}.indicator fun _ ↦ (1 : ℝ≥0∞)) y
      ∂Q (a : OnePoint S) = 0
    rw [lintegral_indicator hsetmeas]
    simp only [lintegral_const, Measure.restrict_apply_univ, hsetzero, mul_zero]
  have hXT_a : ∀ᵐ ω ∂Q x, T ω ≠ ⊤ → ω.1 ((T ω).untopD 0) = (a : OnePoint S) := by
    filter_upwards [hXT] with ω hω hne
    exact hω ((T ω).untopD 0) (eq_coe_untopD hne)
  have hLHS_zero : ∫⁻ ω in {ω : FellerPath S | T ω ≠ ⊤},
      ∫⁻ y, ξ y ∂Q (ω.1 ((T ω).untopD 0)) ∂Q x = 0 := by
    have hae : ∀ᵐ ω ∂(Q x).restrict {ω : FellerPath S | T ω ≠ ⊤},
        ∫⁻ y, ξ y ∂Q (ω.1 ((T ω).untopD 0)) = 0 := by
      filter_upwards [ae_restrict_of_ae hXT_a, ae_restrict_mem hTmeas] with ω hω hmem
      rw [hω hmem, hξ_zero_a]
    rw [lintegral_congr_ae hae, lintegral_zero]
  have hSM := Kallenberg.Internal.Feller.setLIntegral_eval_eq_comp_fellerShift hQ (Measure.dirac x) hTstop hξmeas
    (A := Set.univ) MeasurableSet.univ
  rw [Measure.dirac_bind Q.measurable] at hSM
  have hRHS_zero : ∫⁻ ω in {ω : FellerPath S | T ω ≠ ⊤}, ξ (ω.shift ((T ω).untopD 0)) ∂Q x = 0 := by
    simp only [Set.univ_inter] at hSM
    rw [← hSM, hLHS_zero]
  have hshift_meas : Measurable fun ω : FellerPath S ↦ ξ (ω.shift ((T ω).untopD 0)) :=
    hξmeas.comp (Kallenberg.Internal.Feller.measurable_fellerPath_shift_comp
      (hTstop.measurable'.untopD 0))
  have hκ0_shift : ∀ᵐ ω ∂Q x, T ω ≠ ⊤ → inverseTime hLa 0 (ω.shift ((T ω).untopD 0)) = 0 := by
    have hzero := (lintegral_eq_zero_iff hshift_meas).1 hRHS_zero
    have heq0 : ∀ᵐ ω ∂(Q x).restrict {ω : FellerPath S | T ω ≠ ⊤},
        inverseTime hLa 0 (ω.shift ((T ω).untopD 0)) = 0 := by
      filter_upwards [hzero] with ω hω
      by_contra hne
      have hmem : ω.shift ((T ω).untopD 0) ∈ {y : FellerPath S | inverseTime hLa 0 y ≠ 0} := hne
      have h1 : ξ (ω.shift ((T ω).untopD 0)) = 1 := Set.indicator_of_mem hmem _
      rw [h1] at hω
      exact one_ne_zero hω
    exact (ae_restrict_iff' hTmeas).1 heq0
  filter_upwards [ae_isLocalTimePath hQ hL x, hT_eq_tau, hXT, hκ0_shift] with ω hω hTτ hXTω hshift
  have hτ_le_κ : τ ω ≤ inverseTime hLa 0 ω := by
    by_cases htop : inverseTime hLa 0 ω = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨t0, ht0⟩ := WithTop.ne_top_iff_exists.1 htop
      have hvis : ∀ u : ℝ≥0, t0 < u → τ ω ≤ (u : WithTop ℝ≥0) := by
        intro u hu
        obtain ⟨r, ⟨hr0, hr1⟩, hrX⟩ := hω.exists_visit_after_inverseTime hLa ht0.symm hu
        have hrpos : 0 < r := lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ t0) hr0
        exact (hittingPos_le_of_mem hrpos hrX).trans (WithTop.coe_le_coe.2 hr1.le)
      have hle : τ ω ≤ (t0 : WithTop ℝ≥0) :=
        (WithTop.le_of_forall_lt_iff_le).1 fun u hu => hvis u (WithTop.coe_lt_coe.1 hu)
      rwa [← ht0]
  have hκ_le_T : inverseTime hLa 0 ω ≤ T ω := by
    by_cases hTtop : T ω = ⊤
    · rw [hTtop]
      exact le_top
    · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hTtop
      have hshift0 : inverseTime hLa 0 (ω.shift t) = 0 := by
        have h := hshift hTtop
        rwa [show T ω = (t : WithTop ℝ≥0) from ht.symm, WithTop.untopD_coe] at h
      have hωs : IsLocalTimePath L (a : OnePoint S) (ω.shift t) := hω.shift t
      have hκ_lt : ∀ u : ℝ≥0, t < u → inverseTime hLa 0 ω < (u : WithTop ℝ≥0) := by
        intro u hu
        have hs : 0 < u - t := tsub_pos_of_lt hu
        have hpos : 0 < L (u - t) (ω.shift t) := by
          have hlt0 : inverseTime hLa 0 (ω.shift t) < ((u - t : ℝ≥0) : WithTop ℝ≥0) := by
            rw [hshift0]
            exact WithTop.coe_lt_coe.2 hs
          simpa using (inverseTime_lt_coe_iff hLa hωs.zero hωs.monotone hωs.continuous 0 (u - t)).1 hlt0
        have hadd : L u ω = L t ω + L (u - t) (ω.shift t) := by
          have h := hω.add t (u - t)
          rwa [add_tsub_cancel_of_le hu.le] at h
        have hLpos : 0 < L u ω := by
          rw [hadd]
          have hLt_nonneg : 0 ≤ L t ω := by
            simpa [hω.zero] using hω.monotone (zero_le : (0 : ℝ≥0) ≤ t)
          linarith
        exact (inverseTime_lt_coe_iff hLa hω.zero hω.monotone hω.continuous 0 u).2 (by simpa using hLpos)
      have hle : inverseTime hLa 0 ω ≤ (t : WithTop ℝ≥0) :=
        (WithTop.le_of_forall_lt_iff_le).1 fun u hu =>
          (hκ_lt u (WithTop.coe_lt_coe.1 hu)).le
      simpa [← ht] using hle
  exact le_antisymm (hκ_le_T.trans_eq hTτ) hτ_le_κ

omit [SecondCountableTopology S] [BorelSpace (OnePoint S)] in
/-- On a regular path of a local time, the discounted path measure equals the discount at `κ_0`
times the discounted path measure of the shifted path. -/
private lemma path_lintegral_regular_shift (hLa : Adapted (fellerFiltration S) L) {ω : FellerPath S}
    (hω : IsLocalTimePath L a ω) :
    ∫⁻ t, discountOne t ∂pathMeasure (fun t ↦ L t ω) =
      expNegTime (inverseTime hLa 0 ω) *
        ∫⁻ t, discountOne t ∂pathMeasure
          (fun t ↦ L t (ω.shift ((inverseTime hLa 0 ω).untopD 0))) := by
  set μ := pathMeasure (fun t ↦ L t ω)
  by_cases htop : inverseTime hLa 0 ω = ⊤
  · have hLzero : ∀ t : ℝ≥0, L t ω = 0 := by
      intro t
      apply le_antisymm
      · have hle : ((t : ℝ≥0) : WithTop ℝ≥0) ≤ inverseTime hLa 0 ω := by rw [htop]; exact le_top
        simpa using (coe_le_inverseTime_iff hLa hω.zero hω.monotone hω.continuous 0 t).1 hle
      · simpa [hω.zero] using hω.monotone (zero_le : (0 : ℝ≥0) ≤ t)
    have hpm0 : μ = 0 := by
      change pathMeasure (fun t ↦ L t ω) = 0
      rw [show (fun t ↦ L t ω) = fun _ : ℝ≥0 ↦ (0 : ℝ) from funext hLzero,
        Kallenberg.Internal.StochasticCalculus.pathMeasure_const]
    rw [hpm0, lintegral_zero_measure, htop, expNegTime_top, zero_mul]
  · obtain ⟨t0, ht0⟩ := WithTop.ne_top_iff_exists.1 htop
    have ht0' : inverseTime hLa 0 ω = (t0 : WithTop ℝ≥0) := ht0.symm
    have hLt0 : L t0 ω = 0 := by
      simpa using apply_inverseTime hLa hω.zero hω.monotone hω.continuous (n := 0) (t := t0) ht0.symm
    have hμ0 : μ {0} = 0 :=
      Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero hω.monotone hω.continuous.isRightContinuous
    have hμIoc : μ (Set.Ioc 0 t0) = 0 := by
      rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hω.monotone hω.continuous.isRightContinuous).1 0 t0,
        hLt0, hω.zero, sub_zero, ENNReal.ofReal_zero]
    have hμIic : μ (Set.Iic t0) = 0 := by
      have hset : Set.Iic t0 = {0} ∪ Set.Ioc 0 t0 := by
        ext s
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
        constructor
        · intro hs
          rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with h0 | hpos
          · exact Or.inl h0.symm
          · exact Or.inr ⟨hpos, hs⟩
        · rintro (h0 | ⟨h1, h2⟩)
          · rw [h0]
            exact zero_le
          · exact h2
      rw [hset]
      exact measure_union_null hμ0 hμIoc
    have hae : ∀ᵐ t ∂μ, t ∈ Set.Ioi t0 := by
      rw [ae_iff]
      have hcompl : {t : ℝ≥0 | ¬ t ∈ Set.Ioi t0} = Set.Iic t0 := by
        ext t
        simp
      rw [hcompl, hμIic]
    have hIoi : ∫⁻ t, discountOne t ∂μ = ∫⁻ t in Set.Ioi t0, discountOne t ∂μ := by
      have hres : μ.restrict (Set.Ioi t0) = μ := Measure.restrict_eq_self_of_ae_mem hae
      conv_lhs => rw [← hres]
    have hshift := lintegral_pathMeasure_shift hω.monotone hω.continuous t0
      (g := discountOne) measurable_discountOne
    have hfun : (fun t : ℝ≥0 ↦ L (t0 + t) ω - L t0 ω) = fun t ↦ L t (ω.shift t0) := by
      funext t
      rw [hω.add t0 t, hLt0]
      ring
    rw [hfun] at hshift
    rw [ht0', WithTop.untopD_coe, expNegTime_coe]
    calc ∫⁻ t, discountOne t ∂μ
        = ∫⁻ t in Set.Ioi t0, discountOne t ∂μ := hIoi
      _ = ∫⁻ t, discountOne (t0 + t) ∂pathMeasure (fun t ↦ L t (ω.shift t0)) := hshift.symm
      _ = ∫⁻ t, discountOne t0 * discountOne t ∂pathMeasure (fun t ↦ L t (ω.shift t0)) := by
          exact lintegral_congr fun t => discountOne_add t0 t
      _ = discountOne t0 *
            ∫⁻ t, discountOne t ∂pathMeasure (fun t ↦ L t (ω.shift t0)) := by
          rw [lintegral_const_mul _ measurable_discountOne]

end Feller

/-! ### The potential of a local time -/

section Potential

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

/-- [kallenberg2021], Theorem 29.24 (iii): for a local time `L` of a Feller process at `a ∈ S`, the
unit potential satisfies `U_L^1(x) = U_L^1(a) E_x e^{-τ_a} < ∞`, where `τ_a` is the first positive
hitting time of `a` and `e^{-∞} = 0`. The state `x = ∞` is included. -/
theorem additivePotential_one_eq_mul_of_isAdditiveLocalTime (hQ : IsFellerFamily T Q) {a : S} {L : ℝ≥0 → FellerPath S → ℝ}
    (hL : IsAdditiveLocalTime Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (fun t ω ↦ ω.1 t) (a : OnePoint S) L)
    (x : OnePoint S) :
    additivePotential Q L 1 x = additivePotential Q L 1 a * ∫⁻ ω, ENNReal.ofReal
        (ENNReal.expNeg (timeToENNReal (hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)} ω))) ∂Q x ∧
      additivePotential Q L 1 x < ∞ := by
  have hLa := hL.isPerfectAdditiveFunctional.adapted
  obtain ⟨R, hRmeas, hRreg, hRL⟩ := exists_measurable_regular_version
    (fun t ↦ (hLa t).mono ((fellerFiltration S).le t) le_rfl)
  let F : FellerPath S → ℝ≥0∞ := fun ω ↦
    ∫⁻ t, discountOne t ∂pathMeasure (fun t ↦ R t ω)
  have hFmeas : Measurable F :=
    measurable_lintegral_pathMeasure (fun ω ↦ (hRreg ω).2.1) hRmeas
      (g := fun p : ℝ≥0 × FellerPath S ↦ discountOne p.1)
      (measurable_discountOne.comp measurable_fst)
  have hreg : ∀ y : OnePoint S, ∀ᵐ ω ∂Q y,
      L 0 ω = 0 ∧ Monotone (fun t ↦ L t ω) ∧ Continuous (fun t ↦ L t ω) := by
    intro y
    filter_upwards [hL.isPerfectAdditiveFunctional.ae_zero y,
      hL.isPerfectAdditiveFunctional.ae_monotone y, hL.isPerfectAdditiveFunctional.ae_continuous y] with ω h0 hm hc
    exact ⟨h0, hm, hc⟩
  have hpot_eq : ∀ y : OnePoint S, additivePotential Q L 1 y = ∫⁻ ω, F ω ∂Q y := by
    intro y
    rw [additivePotential_eq_of_regular_version hRL hreg 1 y]
    rfl
  have hshift_ae : ∀ᵐ ω ∂Q x,
      F ω = expNegTime (inverseTime hLa 0 ω) * F (ω.shift ((inverseTime hLa 0 ω).untopD 0)) := by
    filter_upwards [ae_isLocalTimePath hQ hL x] with ω hω
    have hRω : ∀ t, R t ω = L t ω := hRL ω hω.zero hω.monotone hω.continuous
    have hωs : IsLocalTimePath L (a : OnePoint S) (ω.shift ((inverseTime hLa 0 ω).untopD 0)) := hω.shift _
    have hRωs : ∀ t, R t (ω.shift ((inverseTime hLa 0 ω).untopD 0)) =
        L t (ω.shift ((inverseTime hLa 0 ω).untopD 0)) :=
      hRL _ hωs.zero hωs.monotone hωs.continuous
    have h1 : F ω = ∫⁻ t, discountOne t ∂pathMeasure (fun t ↦ L t ω) := by
      unfold F
      rw [show (fun t ↦ R t ω) = fun t ↦ L t ω from funext hRω]
    have h2 : F (ω.shift ((inverseTime hLa 0 ω).untopD 0)) =
        ∫⁻ t, discountOne t ∂pathMeasure
          (fun t ↦ L t (ω.shift ((inverseTime hLa 0 ω).untopD 0))) := by
      unfold F
      rw [show (fun t ↦ R t (ω.shift ((inverseTime hLa 0 ω).untopD 0))) =
        fun t ↦ L t (ω.shift ((inverseTime hLa 0 ω).untopD 0)) from funext hRωs]
    rw [h1, h2]
    exact path_lintegral_regular_shift hLa hω
  have hη_meas : Measurable[(isStoppingTime_inverseTime_feller hLa 0).ambientSpace]
      fun ω ↦ expNegTime (inverseTime hLa 0 ω) := by
    simpa [expNegTime] using measurable_expNeg_inverseTime hLa 0
  set s : Set (FellerPath S) := {ω | inverseTime hLa 0 ω ≠ ⊤}
  have hs_meas : MeasurableSet s :=
    (Kallenberg.Internal.Martingale.measurable_ambientSpace
      (isStoppingTime_inverseTime_feller hLa 0) (measurableSet_singleton ⊤).compl).1
  have hzero_exp : ∀ ω : FellerPath S, ω ∉ s → expNegTime (inverseTime hLa 0 ω) = 0 := by
    intro ω hω
    have htop : inverseTime hLa 0 ω = ⊤ := by
      by_contra hne
      exact hω hne
    rw [htop, expNegTime_top]
  have hfactor : ∫⁻ ω in s, expNegTime (inverseTime hLa 0 ω) ∂Q x =
      ∫⁻ ω, expNegTime (inverseTime hLa 0 ω) ∂Q x :=
    setLIntegral_eq_lintegral_of_eq_zero_compl hs_meas hzero_exp
  have hcalc : ∫⁻ ω, F ω ∂Q x =
      (∫⁻ ω in s, expNegTime (inverseTime hLa 0 ω) ∂Q x) * ∫⁻ ω, F ω ∂Q (a : OnePoint S) := by
    have hzero_prod : ∀ ω : FellerPath S, ω ∉ s →
        expNegTime (inverseTime hLa 0 ω) * F (ω.shift ((inverseTime hLa 0 ω).untopD 0)) = 0 := by
      intro ω hω
      rw [hzero_exp ω hω, zero_mul]
    have hrestrict : ∫⁻ ω, expNegTime (inverseTime hLa 0 ω) *
          F (ω.shift ((inverseTime hLa 0 ω).untopD 0)) ∂Q x =
        ∫⁻ ω in s, expNegTime (inverseTime hLa 0 ω) *
          F (ω.shift ((inverseTime hLa 0 ω).untopD 0)) ∂Q x :=
      (setLIntegral_eq_lintegral_of_eq_zero_compl hs_meas hzero_prod).symm
    calc ∫⁻ ω, F ω ∂Q x
        = ∫⁻ ω, expNegTime (inverseTime hLa 0 ω) *
            F (ω.shift ((inverseTime hLa 0 ω).untopD 0)) ∂Q x :=
          lintegral_congr_ae hshift_ae
      _ = ∫⁻ ω in s, expNegTime (inverseTime hLa 0 ω) *
            F (ω.shift ((inverseTime hLa 0 ω).untopD 0)) ∂Q x := hrestrict
      _ = (∫⁻ ω in s, expNegTime (inverseTime hLa 0 ω) ∂Q x) * ∫⁻ ω, F ω ∂Q (a : OnePoint S) :=
          lintegral_mul_shift_inverseTime hQ hL x 0 hFmeas hη_meas
  have hfactor_eq_tau : ∫⁻ ω, expNegTime (inverseTime hLa 0 ω) ∂Q x =
      ∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal
        (hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)} ω))) ∂Q x := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_inverseTime_zero_eq_hittingPos hQ hL x] with ω hω
    rw [hω]
    rfl
  have hmain : additivePotential Q L 1 x =
      additivePotential Q L 1 a * ∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal
        (hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)} ω))) ∂Q x := by
    rw [hpot_eq x, hpot_eq (a : OnePoint S)]
    calc ∫⁻ ω, F ω ∂Q x
        = (∫⁻ ω in s, expNegTime (inverseTime hLa 0 ω) ∂Q x) * ∫⁻ ω, F ω ∂Q (a : OnePoint S) := hcalc
      _ = (∫⁻ ω, expNegTime (inverseTime hLa 0 ω) ∂Q x) * ∫⁻ ω, F ω ∂Q (a : OnePoint S) :=
          congrArg (fun z => z * ∫⁻ ω, F ω ∂Q (a : OnePoint S)) hfactor
      _ = (∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal
            (hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)} ω))) ∂Q x) *
            ∫⁻ ω, F ω ∂Q (a : OnePoint S) :=
          congrArg (fun z => z * ∫⁻ ω, F ω ∂Q (a : OnePoint S)) hfactor_eq_tau
      _ = (∫⁻ ω, F ω ∂Q (a : OnePoint S)) * ∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal
            (hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)} ω))) ∂Q x :=
          mul_comm _ _
  have hfactor_le_one : ∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal
        (hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)} ω))) ∂Q x ≤ 1 := by
    have hQm := (isMarkovKernel_of_isFellerFamily hQ).1
    have hle : (fun ω : FellerPath S ↦ ENNReal.ofReal (ENNReal.expNeg (timeToENNReal
        (hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)} ω)))) =
        fun ω ↦ expNegTime (hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)} ω) := rfl
    rw [hle]
    calc ∫⁻ ω, expNegTime (hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)} ω) ∂Q x
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂Q x := lintegral_mono fun ω => expNegTime_le_one _
      _ = 1 := by rw [lintegral_one, measure_univ]
  have hUa_lt_top : additivePotential Q L 1 a < ∞ :=
    additivePotential_one_lt_top (a := (a : OnePoint S)) hQ hL
  have hfin : additivePotential Q L 1 x < ∞ := by
    rw [hmain]
    calc additivePotential Q L 1 a * ∫⁻ ω, ENNReal.ofReal (ENNReal.expNeg (timeToENNReal
          (hittingPos (fun t (ω : FellerPath S) ↦ ω.1 t) {(a : OnePoint S)} ω))) ∂Q x
        ≤ additivePotential Q L 1 a * 1 := by
          gcongr
      _ = additivePotential Q L 1 a := mul_one _
      _ < ∞ := hUa_lt_top
  exact ⟨hmain, hfin⟩

end Potential

end Kallenberg.Internal.LocalTime
