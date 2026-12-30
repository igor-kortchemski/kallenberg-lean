/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonIntegral
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonProcess
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.IndependentMarkedIncrements
public import Kallenberg.Internal.PointProcesses.MarkedSymmetryChecks
public import Kallenberg.Internal.PointProcesses.MarkingFiltrationChecks
public import Kallenberg.Internal.LimitTheorems.ThreeSeries
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
public import Kallenberg.Internal.PointProcesses.PartitionCells

/-! Elementary constancy results for finite sums of independent small increments and their
consequences for diffuse random measures. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] localizedSpace_unit

/-! ### Elementary constancy of finite sums of independent small increments -/

open Classical in
private noncomputable def truncBelow (ε x : ℝ) : ℝ := if x ≤ ε then x else 0

private lemma measurable_truncBelow (ε : ℝ) : Measurable (truncBelow ε) := by
  classical
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_id measurable_const

private lemma truncBelow_le_self {ε x : ℝ} (hx : 0 ≤ x) : truncBelow ε x ≤ x := by
  classical
  by_cases h : x ≤ ε
  · simp [truncBelow, h]
  · simp [truncBelow, h, hx]

private lemma truncBelow_nonneg {ε x : ℝ} (hx : 0 ≤ x) : 0 ≤ truncBelow ε x := by
  classical
  by_cases h : x ≤ ε
  · simp [truncBelow, h, hx]
  · simp [truncBelow, h]

private lemma truncBelow_le {ε x : ℝ} (hε : 0 ≤ ε) : truncBelow ε x ≤ ε := by
  classical
  unfold truncBelow
  split_ifs with h
  · exact h
  · exact hε

private lemma truncBelow_eq_self {ε x : ℝ} (hx : x ≤ ε) : truncBelow ε x = x := by
  classical
  simp [truncBelow, hx]

private lemma variance_sum_le_mul_integral {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] {Y : ι → Ω → ℝ} {ε : ℝ}
    (hYmeas : ∀ j, Measurable (Y j))
    (hYnonneg : ∀ j ω, 0 ≤ Y j ω) (hYle : ∀ j ω, Y j ω ≤ ε)
    (hYind : iIndepFun Y P) :
    variance (fun ω => ∑ j, Y j ω) P ≤ ε * ∫ ω, (∑ j, Y j ω) ∂P := by
  classical
  let S : Ω → ℝ := fun ω => ∑ j, Y j ω
  have hYbound : ∀ j, ∀ᵐ ω ∂P, Y j ω ∈ Set.Icc (0 : ℝ) ε := fun j =>
    Filter.Eventually.of_forall fun ω => ⟨hYnonneg j ω, hYle j ω⟩
  have hYmem : ∀ j, MemLp (Y j) 2 P := fun j =>
    memLp_of_bounded (hYbound j) (hYmeas j).aestronglyMeasurable 2
  have hYint : ∀ j, Integrable (Y j) P := fun j => (hYmem j).integrable one_le_two
  have hpair : Set.Pairwise (↑(Finset.univ : Finset ι)) (fun i j => IndepFun (Y i) (Y j) P) := by
    intro i _ j _ hij
    exact hYind.indepFun hij
  have hvar_sum : variance S P = ∑ j, variance (Y j) P := by
    have hvs := IndepFun.variance_sum (μ := P) (X := Y) (s := Finset.univ)
      (fun j _ => hYmem j) hpair
    have hfun : (∑ j, Y j) = S := by
      funext ω
      simp [S]
    rw [← hfun]
    exact hvs
  have hvar_single : ∀ j, variance (Y j) P ≤ ε * ∫ ω, Y j ω ∂P := by
    intro j
    have hsub := variance_le_sub_mul_sub (μ := P) (X := Y j) (a := 0) (b := ε)
      (hYbound j) (hYmeas j).aemeasurable
    have hEnonneg : 0 ≤ ∫ ω, Y j ω ∂P := integral_nonneg_of_ae (by
      filter_upwards with ω using hYnonneg j ω)
    have hEle : ∫ ω, Y j ω ∂P ≤ ε := by
      calc ∫ ω, Y j ω ∂P ≤ ∫ _ω, ε ∂P :=
            integral_mono_ae (hYint j) (integrable_const ε)
              (Filter.Eventually.of_forall fun ω => hYle j ω)
        _ = ε := by simp
    simp only [sub_zero] at hsub
    calc variance (Y j) P ≤ (ε - ∫ ω, Y j ω ∂P) * ∫ ω, Y j ω ∂P := hsub
      _ ≤ ε * ∫ ω, Y j ω ∂P := by nlinarith [sq_nonneg (∫ ω, Y j ω ∂P)]
  have hS_int : ∫ ω, S ω ∂P = ∑ j, ∫ ω, Y j ω ∂P := by
    dsimp [S]
    rw [integral_finsetSum Finset.univ (fun j _ => hYint j)]
  calc variance S P = ∑ j, variance (Y j) P := hvar_sum
    _ ≤ ∑ j, ε * ∫ ω, Y j ω ∂P := Finset.sum_le_sum fun j _ => hvar_single j
    _ = ε * ∑ j, ∫ ω, Y j ω ∂P := by rw [Finset.mul_sum]
    _ = ε * ∫ ω, S ω ∂P := by rw [hS_int]

private lemma measure_abs_sub_integral_le_of_finite_sum {Ω ι : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι]
    {X : Ω → ℝ} {Z : ι → Ω → ℝ} {M ε η : ℝ}
    (hXsum : ∀ ω, X ω = ∑ j, Z j ω)
    (hZmeas : ∀ j, Measurable (Z j))
    (hZnonneg : ∀ j ω, 0 ≤ Z j ω)
    (hZind : iIndepFun Z P)
    (hM : (1 / 2 : ℝ) ≤ P.real {ω | X ω ≤ M})
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) :
    P.real {ω | η ≤ |X ω - ∫ ω, (∑ j, truncBelow ε (Z j ω)) ∂P|} ≤
      ε * max (2 * M) 16 / η ^ 2 + P.real {ω | ∃ j, ε < Z j ω} := by
  classical
  let Y : ι → Ω → ℝ := fun j ω => truncBelow ε (Z j ω)
  let S : Ω → ℝ := fun ω => ∑ j, Y j ω
  let m : ℝ := ∫ ω, S ω ∂P
  let bad : Set Ω := {ω | ∃ j, ε < Z j ω}
  have hYmeas : ∀ j, Measurable (Y j) := fun j => (measurable_truncBelow ε).comp (hZmeas j)
  have hYnonneg : ∀ j ω, 0 ≤ Y j ω := fun j ω => truncBelow_nonneg (hZnonneg j ω)
  have hYleZ : ∀ j ω, Y j ω ≤ Z j ω := fun j ω => truncBelow_le_self (hZnonneg j ω)
  have hYle : ∀ j ω, Y j ω ≤ ε := fun j ω => truncBelow_le hε0.le
  have hYind : iIndepFun Y P := by
    have hcomp := hZind.comp (fun _ (x : ℝ) => truncBelow ε x)
      (fun _ => measurable_truncBelow ε)
    simpa [Y, Function.comp_def] using hcomp
  have hYmem : ∀ j, MemLp (Y j) 2 P := fun j =>
    memLp_of_bounded (Filter.Eventually.of_forall fun ω => ⟨hYnonneg j ω, hYle j ω⟩)
      (hYmeas j).aestronglyMeasurable 2
  have hSmem : MemLp S 2 P := by
    have hSmeas : Measurable S := by
      exact Finset.measurable_sum Finset.univ fun j _ => hYmeas j
    have hSbdd : ∀ ω, S ω ∈ Set.Icc (0 : ℝ) ((Fintype.card ι : ℝ) * ε) := by
      intro ω
      constructor
      · exact Finset.sum_nonneg fun j _ => hYnonneg j ω
      · calc S ω = ∑ j, Y j ω := rfl
          _ ≤ ∑ _j : ι, ε := Finset.sum_le_sum fun j _ => hYle j ω
          _ = (Fintype.card ι : ℝ) * ε := by simp
    exact memLp_of_bounded (Filter.Eventually.of_forall hSbdd) hSmeas.aestronglyMeasurable 2
  have hSint : Integrable S P := hSmem.integrable one_le_two
  have hSnonneg : ∀ ω, 0 ≤ S ω := fun ω => Finset.sum_nonneg fun j _ => hYnonneg j ω
  have hm_nonneg : 0 ≤ m := integral_nonneg_of_ae (Filter.Eventually.of_forall hSnonneg)
  have hSleX : ∀ ω, S ω ≤ X ω := by
    intro ω
    rw [hXsum ω]
    exact Finset.sum_le_sum fun j _ => hYleZ j ω
  have hvar : variance S P ≤ ε * m :=
    variance_sum_le_mul_integral hYmeas hYnonneg hYle hYind
  have hm_le : m ≤ max (2 * M) (16 * ε) := by
    by_contra hnot
    have hgt : max (2 * M) (16 * ε) < m := lt_of_not_ge hnot
    have h2M : 2 * M < m := lt_of_le_of_lt (le_max_left _ _) hgt
    have h16ε : 16 * ε < m := lt_of_le_of_lt (le_max_right _ _) hgt
    have hposmax : 0 < max (2 * M) (16 * ε) :=
      lt_of_lt_of_le (mul_pos (by norm_num) hε0) (le_max_right _ _)
    have hmpos : 0 < m := lt_trans hposmax hgt
    have hMlt : M < m / 2 := by linarith
    have hsub : {ω | X ω ≤ M} ⊆ {ω | (m / 2) ≤ |S ω - m|} := by
      intro ω hω
      have hSω : S ω ≤ M := (hSleX ω).trans hω
      have habs : m / 2 ≤ |S ω - m| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      exact habs
    have hcheb := meas_ge_le_variance_div_sq (μ := P) (X := S) hSmem
      (by positivity : (0 : ℝ) < m / 2)
    have hcheb_real : P.real {ω | m / 2 ≤ |S ω - m|} ≤ variance S P / (m / 2) ^ 2 := by
      have hb : ENNReal.ofReal (variance S P / (m / 2) ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
      have h := (ENNReal.toReal_le_toReal (measure_ne_top P _) hb).2 hcheb
      have hxnonneg : 0 ≤ variance S P / (m / 2) ^ 2 :=
        div_nonneg (variance_nonneg S P) (sq_nonneg (m / 2))
      simpa [measureReal_def, ENNReal.toReal_ofReal hxnonneg] using h
    have hbound_cheb : variance S P / (m / 2) ^ 2 ≤ 4 * ε / m := by
      have hden : (m / 2) ^ 2 = m ^ 2 / 4 := by ring
      rw [hden]
      have hdiv : variance S P / (m ^ 2 / 4) = 4 * variance S P / m ^ 2 := by
        field_simp [hmpos.ne']
      rw [hdiv]
      have h4 : 4 * variance S P ≤ 4 * (ε * m) := by nlinarith
      calc 4 * variance S P / m ^ 2 ≤ 4 * (ε * m) / m ^ 2 := by
            exact div_le_div_of_nonneg_right h4 (sq_nonneg m)
        _ = 4 * ε / m := by field_simp [hmpos.ne']
    have hsmall : 4 * ε / m < 1 / 2 := by
      rw [div_lt_iff₀ hmpos]
      nlinarith
    have hhalf : (1 / 2 : ℝ) ≤ P.real {ω | m / 2 ≤ |S ω - m|} :=
      hM.trans (measureReal_mono hsub)
    linarith
  have hchebS := meas_ge_le_variance_div_sq (μ := P) (X := S) hSmem hη
  have hchebS_real : P.real {ω | η ≤ |S ω - m|} ≤ variance S P / η ^ 2 := by
    have hb : ENNReal.ofReal (variance S P / η ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
    have h := (ENNReal.toReal_le_toReal (measure_ne_top P _) hb).2 hchebS
    have hxnonneg : 0 ≤ variance S P / η ^ 2 :=
      div_nonneg (variance_nonneg S P) (sq_nonneg η)
    simpa [measureReal_def, m, ENNReal.toReal_ofReal hxnonneg] using h
  have hsub_main : {ω | η ≤ |X ω - m|} ⊆ {ω | η ≤ |S ω - m|} ∪ bad := by
    intro ω hω
    by_cases hb : ω ∈ bad
    · exact Or.inr hb
    · left
      have hYeq : ∀ j, Y j ω = Z j ω := by
        intro j
        have hle : Z j ω ≤ ε := by
          by_contra hgt
          exact hb ⟨j, lt_of_not_ge hgt⟩
        exact truncBelow_eq_self hle
      have hSeq : S ω = X ω := by
        rw [hXsum ω]
        dsimp [S]
        exact Finset.sum_congr rfl fun j _ => hYeq j
      simpa [hSeq, m] using hω
  have hreal_sub : P.real {ω | η ≤ |X ω - m|} ≤
      P.real {ω | η ≤ |S ω - m|} + P.real bad := by
    calc P.real {ω | η ≤ |X ω - m|}
        ≤ P.real ({ω | η ≤ |S ω - m|} ∪ bad) := measureReal_mono hsub_main
      _ ≤ P.real {ω | η ≤ |S ω - m|} + P.real bad := measureReal_union_le _ _
  have hvar_bound : variance S P / η ^ 2 ≤ ε * max (2 * M) 16 / η ^ 2 := by
    have hCm : m ≤ max (2 * M) 16 := by
      have h16le : 16 * ε ≤ 16 := by nlinarith
      exact hm_le.trans (max_le_max le_rfl h16le)
    have hεm : ε * m ≤ ε * max (2 * M) 16 :=
      mul_le_mul_of_nonneg_left hCm hε0.le
    have hvar_le : variance S P ≤ ε * max (2 * M) 16 := hvar.trans hεm
    exact div_le_div_of_nonneg_right hvar_le (sq_nonneg η)
  have hfinal : P.real {ω | η ≤ |X ω - m|} ≤
      ε * max (2 * M) 16 / η ^ 2 + P.real bad := by
    linarith [hreal_sub, hchebS_real.trans hvar_bound]
  simpa [m, bad, Y] using hfinal

private lemma ae_eq_const_of_forall_measureReal_abs_sub_ge_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (h : ∀ η > 0, ∃ c : ℝ, P.real {ω | η ≤ |X ω - c|} ≤ η) :
    ∃ c : ℝ, X =ᵐ[P] fun _ => c := by
  classical
  let η : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hηpos : ∀ n, 0 < η n := fun n => pow_pos (by norm_num) n
  have hηtend : Tendsto η atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let cseq : ℕ → ℝ := fun n => (h (η n) (hηpos n)).choose
  have hcseq : ∀ n, P.real {ω | η n ≤ |X ω - cseq n|} ≤ η n := fun n =>
    (h (η n) (hηpos n)).choose_spec
  have hηdec : Antitone η := by
    intro m n hmn
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  have hηquarter : ∀ n ≥ 2, η n ≤ 1 / 4 := by
    intro n hn
    calc η n ≤ η 2 := hηdec hn
      _ = 1 / 4 := by norm_num [η]
  have hclose : ∀ n m, 2 ≤ n → 2 ≤ m → |cseq n - cseq m| ≤ η n + η m := by
    intro n m hn hm
    let A : ℕ → Set Ω := fun k => {ω | η k ≤ |X ω - cseq k|}
    have hunion_measure : P.real (A n ∪ A m) ≤ 1 / 2 := by
      calc P.real (A n ∪ A m) ≤ P.real (A n) + P.real (A m) := measureReal_union_le _ _
        _ ≤ η n + η m := add_le_add (hcseq n) (hcseq m)
        _ ≤ 1 / 4 + 1 / 4 := add_le_add (hηquarter n hn) (hηquarter m hm)
        _ = 1 / 2 := by norm_num
    have hnotuniv : A n ∪ A m ≠ Set.univ := by
      intro huniv
      have : P.real (A n ∪ A m) = 1 := by
        rw [huniv]
        simp
      linarith
    obtain ⟨ω, hω⟩ := Set.nonempty_compl.mpr hnotuniv
    have hωn : ¬ η n ≤ |X ω - cseq n| := fun h' => hω (Or.inl h')
    have hωm : ¬ η m ≤ |X ω - cseq m| := fun h' => hω (Or.inr h')
    have hn' : |X ω - cseq n| < η n := lt_of_not_ge hωn
    have hm' : |X ω - cseq m| < η m := lt_of_not_ge hωm
    calc |cseq n - cseq m| = |(cseq n - X ω) + (X ω - cseq m)| := by ring_nf
      _ ≤ |cseq n - X ω| + |X ω - cseq m| := abs_add_le _ _
      _ = |X ω - cseq n| + |X ω - cseq m| := by rw [abs_sub_comm]
      _ ≤ η n + η m := add_le_add hn'.le hm'.le
  have hcauchy : CauchySeq cseq := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hevη : ∀ᶠ n in atTop, η n < δ / 2 :=
      hηtend.eventually (Iio_mem_nhds (half_pos hδ))
    obtain ⟨N₀, hN₀⟩ := hevη.exists_forall_of_atTop
    let N := max N₀ 2
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hmN₀ : N₀ ≤ m := le_trans (le_max_left _ _) hm
    have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hm2 : 2 ≤ m := le_trans (le_max_right _ _) hm
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hbound := hclose m n hm2 hn2
    have hηm : η m < δ / 2 := hN₀ m hmN₀
    have hηn : η n < δ / 2 := hN₀ n hnN₀
    have hdist : |cseq m - cseq n| < δ := by linarith
    simpa [Real.dist_eq] using hdist
  obtain ⟨c, hctend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzeroReal : ∀ δ > 0, P.real {ω | δ ≤ |X ω - c|} = 0 := by
    intro δ hδ
    let E : Set Ω := {ω | δ ≤ |X ω - c|}
    by_contra hne
    have hq : 0 < P.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
    have hscale : ∀ᶠ n in atTop, η n < min (δ / 2) (P.real E) :=
      hηtend.eventually (Iio_mem_nhds (lt_min (half_pos hδ) hq))
    have hnear : ∀ᶠ n in atTop, |cseq n - c| < δ / 2 := by
      have hball := hctend.eventually (Metric.ball_mem_nhds c (half_pos hδ))
      filter_upwards [hball] with n hn
      simpa [Metric.mem_ball, Real.dist_eq] using hn
    obtain ⟨n, hscale_n, hnear_n⟩ := (hscale.and hnear).exists
    let A : Set Ω := {ω | η n ≤ |X ω - cseq n|}
    have hsub : E ⊆ A := by
      intro ω hω
      by_contra hnotA
      have hlt : |X ω - cseq n| < η n := lt_of_not_ge hnotA
      have htri : |X ω - c| ≤ |X ω - cseq n| + |cseq n - c| :=
        abs_sub_le (X ω) (cseq n) c
      have hηsmall : η n ≤ δ / 2 := le_of_lt (lt_of_lt_of_le hscale_n (min_le_left _ _))
      have hcnear : |cseq n - c| < δ / 2 := hnear_n
      have : |X ω - c| < δ := by linarith
      exact not_lt_of_ge hω this
    have hleA : P.real E ≤ P.real A := measureReal_mono hsub
    have hA_le : P.real A ≤ η n := hcseq n
    have hηltq : η n < P.real E := lt_of_lt_of_le hscale_n (min_le_right _ _)
    linarith
  have hzeroMeasure : ∀ δ > 0, P {ω | δ ≤ |X ω - c|} = 0 := by
    intro δ hδ
    rw [← measureReal_eq_zero_iff]
    exact hzeroReal δ hδ
  have hnull : P {ω | X ω ≠ c} = 0 := by
    have hsub : {ω | X ω ≠ c} ⊆ ⋃ n : ℕ, {ω | (1 / ((n : ℝ) + 1)) ≤ |X ω - c|} := by
      intro ω hω
      have hneq : X ω - c ≠ 0 := sub_ne_zero.mpr hω
      have hr : 0 < |X ω - c| := abs_pos.mpr hneq
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / |X ω - c|)
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      change (1 / ((n : ℝ) + 1)) ≤ |X ω - c|
      rw [div_le_iff₀ (by positivity)]
      have hn' : 1 / |X ω - c| < (n : ℝ) := hn
      have := (div_lt_iff₀ hr).mp hn'
      have hnnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hUnull : P (⋃ n : ℕ, {ω | (1 / ((n : ℝ) + 1)) ≤ |X ω - c|}) = 0 :=
      measure_iUnion_null fun n => hzeroMeasure (1 / ((n : ℝ) + 1)) (by positivity)
    exact measure_mono_null hsub hUnull
  refine ⟨c, ?_⟩
  rw [Filter.EventuallyEq, ae_iff]
  exact hnull

private lemma exists_nonneg_half_le_measureReal_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X) :
    ∃ M : ℝ, 0 ≤ M ∧ (1 / 2 : ℝ) ≤ P.real {ω | X ω ≤ M} := by
  classical
  let A : ℕ → Set Ω := fun n => {ω | X ω ≤ (n : ℝ)}
  have hAmeas : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_le hX measurable_const
  have hmono : Monotone A := by
    intro m n hmn ω hω
    have hω' : X ω ≤ (m : ℝ) := hω
    exact show X ω ≤ (n : ℝ) from hω'.trans (Nat.cast_le.mpr hmn)
  have hunion : (⋃ n, A n) = Set.univ := by
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro ω _
    obtain ⟨n, hn⟩ := exists_nat_ge (X ω)
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have htend := tendsto_measure_iUnion_atTop (μ := P) (s := A) hmono
  have hlim : Tendsto (fun n => P (A n)) atTop (𝓝 (1 : ℝ≥0∞)) := by
    simpa [Function.comp_def, hunion] using htend
  have hev := hlim.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ≥0∞) < 1 by norm_num))
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨(n : ℝ), Nat.cast_nonneg n, ?_⟩
  have hnreal : (1 / 2 : ℝ) < P.real (A n) := by
    rw [measureReal_def]
    have hn' : ((1 / 2 : ℝ≥0∞)) < P (A n) := by
      simpa using hn
    have h : ((1 / 2 : ℝ≥0∞)).toReal < (P (A n)).toReal :=
      (ENNReal.toReal_lt_toReal (by norm_num) (measure_ne_top P _)).2 hn'
    have hconst : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
    simpa [measureReal_def, hconst] using h
  exact hnreal.le

private lemma sum_partCell_toReal {S : Type*} [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    {μ : Measure S} {B : Set S} (hB : MeasurableSet B) (hBfin : μ B ≠ ∞) (n : ℕ) :
    (μ B).toReal = ∑ ε : Fin n → Bool, (μ (partCell B n ε)).toReal := by
  classical
  have hmeas : ∀ ε : Fin n → Bool, MeasurableSet (partCell B n ε) := fun ε =>
    measurableSet_partCell hB n ε
  have hdisj : Pairwise (Function.onFun Disjoint (fun ε : Fin n → Bool => partCell B n ε)) := by
    intro ε ε' hne
    exact partCell_disjoint B n hne
  have hsum : μ B = ∑ ε : Fin n → Bool, μ (partCell B n ε) := by
    calc μ B = μ (⋃ ε : Fin n → Bool, partCell B n ε) := by rw [partCell_union B n]
      _ = ∑ ε : Fin n → Bool, μ (partCell B n ε) := by
        rw [measure_iUnion hdisj hmeas, tsum_fintype]
  have hcellfin : ∀ ε ∈ (Finset.univ : Finset (Fin n → Bool)), μ (partCell B n ε) ≠ ∞ := by
    intro ε _
    exact ne_top_of_le_ne_top hBfin (measure_mono (Set.inter_subset_left))
  rw [hsum, ENNReal.toReal_sum hcellfin]

private lemma iIndepFun_partCell_toReal {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
    {δ : Ω → Measure S} (H : HasIndepMasses δ P)
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (n : ℕ) :
    iIndepFun (fun (ε : Fin n → Bool) (ω : Ω) => (δ ω (partCell B n ε)).toReal) P := by
  classical
  let α := Fin n → Bool
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hcells_meas : ∀ i : Fin (Fintype.card α),
      MeasurableSet (partCell B n (e.symm i)) := fun i =>
    measurableSet_partCell hB n (e.symm i)
  have hcells_bdd : ∀ i : Fin (Fintype.card α),
      Bornology.IsBounded (partCell B n (e.symm i)) := fun i =>
    hBb.subset Set.inter_subset_left
  have hcells_disj : Pairwise (Function.onFun Disjoint
      (fun i : Fin (Fintype.card α) => partCell B n (e.symm i))) := by
    intro i j hij
    apply partCell_disjoint B n
    intro heq
    exact hij (e.symm.injective heq)
  have hfin_ind : iIndepFun (fun (i : Fin (Fintype.card α)) (ω : Ω) =>
      δ ω (partCell B n (e.symm i))) P :=
    H (Fintype.card α) (fun i => partCell B n (e.symm i)) hcells_meas hcells_bdd hcells_disj
  have hα_ind := hfin_ind.precomp e.injective
  have hcomp := hα_ind.comp (fun _ (x : ℝ≥0∞) => x.toReal) (fun _ => ENNReal.measurable_toReal)
  refine (iIndepFun_congr
    (f := fun (ε : α) (ω : Ω) => (δ ω (partCell B n (e.symm (e ε)))).toReal)
    (g := fun (ε : α) (ω : Ω) => (δ ω (partCell B n ε)).toReal) ?_).mp hcomp
  intro ε
  filter_upwards with ω
  simp [e.symm_apply_apply]

private lemma ae_exists_const_toReal_mass_of_diffuse {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] {δ : Ω → Measure S}
    (hδmeas : Measurable δ) (hδbf : ∀ ω, (δ ω).IsBoundedlyFinite)
    (hδdiff : ∀ ω s, δ ω {s} = 0) (H : HasIndepMasses δ P)
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    ∃ c : ℝ, ∀ᵐ ω ∂P, (δ ω B).toReal = c := by
  classical
  let X : Ω → ℝ := fun ω => (δ ω B).toReal
  have hXmeas : Measurable X :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe hB).comp hδmeas)
  obtain ⟨M, _, hM⟩ := exists_nonneg_half_le_measureReal_le (P := P) hXmeas
  have hMval : (1 / 2 : ℝ) ≤ P.real {ω | X ω ≤ M} := by
    simpa [X] using hM
  have hprob : ∀ η > 0, ∃ c : ℝ, P.real {ω | η ≤ |X ω - c|} ≤ η := by
    intro η hη
    let C : ℝ := max (2 * M) 16
    have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    let ε : ℝ := min 1 (η ^ 3 / (2 * C))
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hεC : ε * C ≤ η ^ 3 / 2 := by
      have hle : ε ≤ η ^ 3 / (2 * C) := min_le_right _ _
      calc ε * C ≤ (η ^ 3 / (2 * C)) * C :=
            mul_le_mul_of_nonneg_right hle hCpos.le
        _ = η ^ 3 / 2 := by field_simp [hCpos.ne']
    have hεbound : ε * C / η ^ 2 ≤ η / 2 := by
      calc ε * C / η ^ 2 ≤ (η ^ 3 / 2) / η ^ 2 :=
            div_le_div_of_nonneg_right hεC (sq_nonneg η)
        _ = η / 2 := by field_simp [hη.ne']
    let Mfun : ℕ → Ω → ℝ≥0∞ := fun n ω =>
      ⨆ j : Fin n → Bool, δ ω (partCell B n j)
    have hMfun_meas : ∀ n, Measurable (Mfun n) := by
      intro n
      refine Measurable.iSup fun j => ?_
      exact (Measure.measurable_coe (measurableSet_partCell hB n j)).comp hδmeas
    have hMfun_anti : ∀ ω, Antitone (fun n => Mfun n ω) := by
      intro ω m n hmn
      refine iSup_le fun j => ?_
      exact (measure_mono (partCell_refine_le B hmn j)).trans
        (le_iSup (fun j' : Fin m → Bool => δ ω (partCell B m j')) _)
    let badSup : ℕ → Set Ω := fun n => {ω | ENNReal.ofReal ε < Mfun n ω}
    have hbadmeas : ∀ n, MeasurableSet (badSup n) := fun n =>
      measurableSet_lt measurable_const (hMfun_meas n)
    have hbadanti : Antitone badSup := by
      intro m n hmn ω hω
      exact lt_of_lt_of_le hω (hMfun_anti ω hmn)
    have hinter_empty : (⋂ n, badSup n) = ∅ := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
      intro hmem
      have hεENN : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε0
      have hconv : Tendsto (fun n => Mfun n ω) atTop (𝓝 0) := by
        have : NullSingletonClass (δ ω) := ⟨fun s => hδdiff ω s⟩
        have hfin : δ ω B ≠ ∞ :=
          (hδbf ω).measure_lt_top_of_isBounded hBb |>.ne
        exact tendsto_iSup_partCell (μ := δ ω) hB hfin
      have hev : ∀ᶠ n in atTop, Mfun n ω < ENNReal.ofReal ε :=
        hconv.eventually (Iio_mem_nhds hεENN)
      obtain ⟨n, hn⟩ := hev.exists
      exact not_lt_of_ge (hmem n).le hn
    have hlim0 : Tendsto (fun n => P (badSup n)) atTop (𝓝 0) := by
      have ht := tendsto_measure_iInter_atTop (μ := P) (s := badSup)
        (fun n => (hbadmeas n).nullMeasurableSet) hbadanti ⟨0, measure_ne_top P _⟩
      simpa [Function.comp_def, hinter_empty] using ht
    have hevent : ∀ᶠ n in atTop, P (badSup n) < ENNReal.ofReal (η / 2) :=
      hlim0.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))
    obtain ⟨n, hn_bad⟩ := hevent.exists
    have hbadreal_le : P.real {ω | ∃ j : Fin n → Bool, ε < (δ ω (partCell B n j)).toReal} ≤ η / 2 := by
      let bad : Set Ω := {ω | ∃ j : Fin n → Bool, ε < (δ ω (partCell B n j)).toReal}
      have hsub : bad ⊆ badSup n := by
        intro ω hω
        obtain ⟨j, hj⟩ := hω
        have hcellbdd : Bornology.IsBounded (partCell B n j) := hBb.subset Set.inter_subset_left
        have hcellfin : δ ω (partCell B n j) ≠ ∞ :=
          (hδbf ω).measure_lt_top_of_isBounded hcellbdd |>.ne
        have hlt : ENNReal.ofReal ε < δ ω (partCell B n j) := by
          rw [← ENNReal.ofReal_toReal hcellfin]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε0.le).2 hj
        exact lt_of_lt_of_le hlt (le_iSup (fun j' : Fin n → Bool => δ ω (partCell B n j')) j)
      have hleENN : P bad ≤ P (badSup n) := measure_mono hsub
      have hleReal : P.real bad ≤ P.real (badSup n) := measureReal_mono hsub
      have hbadfin : P (badSup n) ≠ ∞ := measure_ne_top P _
      have hreal_lt : P.real (badSup n) < η / 2 := by
        rw [measureReal_def]
        rw [← ENNReal.toReal_ofReal (half_pos hη).le]
        exact (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.ofReal_ne_top).2 hn_bad
      linarith
    let Z : (Fin n → Bool) → Ω → ℝ := fun j ω => (δ ω (partCell B n j)).toReal
    have hXsum : ∀ ω, X ω = ∑ j : Fin n → Bool, Z j ω := by
      intro ω
      have hfin : δ ω B ≠ ∞ :=
        (hδbf ω).measure_lt_top_of_isBounded hBb |>.ne
      exact sum_partCell_toReal hB hfin n
    have hZmeas : ∀ j : Fin n → Bool, Measurable (Z j) := fun j =>
      ENNReal.measurable_toReal.comp
        ((Measure.measurable_coe (measurableSet_partCell hB n j)).comp hδmeas)
    have hZnonneg : ∀ j ω, 0 ≤ Z j ω := fun j ω => ENNReal.toReal_nonneg
    have hZind : iIndepFun Z P := iIndepFun_partCell_toReal H hB hBb n
    have hmain := measure_abs_sub_integral_le_of_finite_sum
      (P := P) (X := X) (Z := Z) (M := M) (ε := ε) (η := η)
      hXsum hZmeas hZnonneg hZind hMval hε0 hε1 hη
    refine ⟨∫ ω, (∑ j : Fin n → Bool, truncBelow ε (Z j ω)) ∂P, ?_⟩
    calc P.real {ω | η ≤ |X ω - ∫ ω, (∑ j : Fin n → Bool, truncBelow ε (Z j ω)) ∂P|}
        ≤ ε * max (2 * M) 16 / η ^ 2 +
            P.real {ω | ∃ j : Fin n → Bool, ε < Z j ω} := hmain
      _ ≤ η / 2 + η / 2 := add_le_add hεbound (by simpa [Z] using hbadreal_le)
      _ = η := by ring
  exact ae_eq_const_of_forall_measureReal_abs_sub_ge_le hprob

private lemma bind_apply_eq_of_ae_toReal_eq_const {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S] {δ : Ω → Measure S}
    (hδmeas : Measurable δ) {B : Set S} (hB : MeasurableSet B)
    (hδbf : ∀ ω, (δ ω).IsBoundedlyFinite) (hBb : Bornology.IsBounded B) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, (δ ω B).toReal = c) :
    (P.bind δ) B = ENNReal.ofReal c := by
  classical
  have hf : ∀ᵐ ω ∂P, δ ω B = ENNReal.ofReal c := by
    filter_upwards [hc] with ω hω
    have hfin : δ ω B ≠ ∞ := ((hδbf ω).measure_lt_top_of_isBounded hBb).ne
    rw [← ENNReal.ofReal_toReal hfin, hω]
  rw [Measure.bind_apply hB hδmeas.aemeasurable]
  rw [lintegral_congr_ae hf]
  simp

private lemma ae_mass_eq_bind_of_ae_toReal_eq_const {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S] {δ : Ω → Measure S}
    (hδmeas : Measurable δ) {B : Set S} (hB : MeasurableSet B)
    (hδbf : ∀ ω, (δ ω).IsBoundedlyFinite) (hBb : Bornology.IsBounded B) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, (δ ω B).toReal = c) :
    ∀ᵐ ω ∂P, δ ω B = (P.bind δ) B := by
  classical
  have hα : (P.bind δ) B = ENNReal.ofReal c :=
    bind_apply_eq_of_ae_toReal_eq_const hδmeas hB hδbf hBb hc
  have hf : ∀ᵐ ω ∂P, δ ω B = ENNReal.ofReal c := by
    filter_upwards [hc] with ω hω
    have hfin : δ ω B ≠ ∞ := ((hδbf ω).measure_lt_top_of_isBounded hBb).ne
    rw [← ENNReal.ofReal_toReal hfin, hω]
  filter_upwards [hf] with ω hω
  rw [hω, hα]

/-- A diffuse random measure with independent masses and a.s. boundedly finite values is a.s.
constant. -/
lemma exists_ae_eq_const_measure_of_hasIndepMasses_of_diffuse {Ω S : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {δ : Ω → Measure S}
    (hδmeas : Measurable δ) (hδbf : ∀ ω, (δ ω).IsBoundedlyFinite)
    (hδdiff : ∀ ω s, δ ω {s} = 0) (H : HasIndepMasses δ P) :
    ∃ α : Measure S, α.IsBoundedlyFinite ∧ ∀ᵐ ω ∂P, δ ω = α := by
  classical
  let α : Measure S := P.bind δ
  let G : ℕ → Set S := fun k => MeasurableSpace.natGeneratingSequence S k
  let D : Set (Set S) := Set.range (LocalizedSpace.seq S) ∪
    Set.range (fun p : ℕ × ℕ => G p.1 ∩ LocalizedSpace.seq S p.2)
  have hDcount : D.Countable :=
    (Set.countable_range _).union (Set.countable_range _)
  have hDgood : ∀ C ∈ D, MeasurableSet C ∧ Bornology.IsBounded C := by
    intro C hC
    rcases hC with ⟨n, rfl⟩ | ⟨⟨k, n⟩, rfl⟩
    · exact ⟨LocalizedSpace.measurableSet_seq n, LocalizedSpace.isBounded_seq n⟩
    · exact ⟨(MeasurableSpace.measurableSet_natGeneratingSequence k).inter
          (LocalizedSpace.measurableSet_seq n),
        (LocalizedSpace.isBounded_seq n).subset Set.inter_subset_right⟩
  let C0 : Set (Set S) :=
    {s | ∃ t : Set (Set S), t.Finite ∧ t.Nonempty ∧ t ⊆ D ∧ s = ⋂₀ t}
  have hC0count : C0.Countable := by
    have hfinCount : {t : Set (Set S) | t.Finite ∧ t ⊆ D}.Countable :=
      Set.countable_ofPred_finite_subset hDcount
    refine (hfinCount.image Set.sInter).mono ?_
    rintro s ⟨t, htfin, _, hts, rfl⟩
    exact ⟨t, ⟨htfin, hts⟩, rfl⟩
  have hC0good : ∀ C ∈ C0, MeasurableSet C ∧ Bornology.IsBounded C := by
    rintro C ⟨t, htfin, htne, hts, rfl⟩
    have hmeas : MeasurableSet (⋂₀ t) :=
      htfin.measurableSet_sInter fun A hA => (hDgood A (hts hA)).1
    obtain ⟨A, hA⟩ := htne
    have hbdd : Bornology.IsBounded (⋂₀ t) :=
      (hDgood A (hts hA)).2.subset (Set.sInter_subset_of_mem hA)
    exact ⟨hmeas, hbdd⟩
  have hC0pi : IsPiSystem C0 := by
    rintro s ⟨t, htfin, htne, hts, rfl⟩ u ⟨v, hvfin, hvne, hvs, rfl⟩ _
    refine ⟨t ∪ v, htfin.union hvfin, htne.mono Set.subset_union_left,
      Set.union_subset hts hvs, ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sInter, Set.mem_union]
    constructor
    · rintro ⟨ht, hv⟩ A (hA | hA)
      · exact ht A hA
      · exact hv A hA
    · intro h
      exact ⟨fun A hA => h A (Or.inl hA), fun A hA => h A (Or.inr hA)⟩
  have hDsubC0 : D ⊆ C0 := by
    intro A hA
    refine ⟨{A}, Set.finite_singleton A, Set.singleton_nonempty A,
      Set.singleton_subset_iff.mpr hA, ?_⟩
    simp
  have hC0subGenD : C0 ⊆ {s : Set S | MeasurableSet[MeasurableSpace.generateFrom D] s} := by
    rintro s ⟨t, htfin, _, hts, rfl⟩
    exact MeasurableSet.sInter htfin.countable (fun A hA =>
      MeasurableSpace.measurableSet_generateFrom (hts hA))
  have hgenC0D : MeasurableSpace.generateFrom C0 = MeasurableSpace.generateFrom D := by
    apply le_antisymm
    · exact MeasurableSpace.generateFrom_le hC0subGenD
    · exact MeasurableSpace.generateFrom_mono hDsubC0
  have hGmem : ∀ k, MeasurableSet[MeasurableSpace.generateFrom D] (G k) := by
    intro k
    have heq : G k = ⋃ n : ℕ, G k ∩ LocalizedSpace.seq S n := by
      rw [← Set.inter_iUnion, LocalizedSpace.iUnion_seq, Set.inter_univ]
    rw [heq]
    exact MeasurableSet.iUnion fun n =>
      MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨(k, n), rfl⟩)
  have hgenDm : MeasurableSpace.generateFrom D = (inferInstance : MeasurableSpace S) := by
    apply le_antisymm
    · exact MeasurableSpace.generateFrom_le fun A hA => (hDgood A hA).1
    · rw [← MeasurableSpace.generateFrom_natGeneratingSequence S]
      exact MeasurableSpace.generateFrom_le fun A hA => by
        rcases hA with ⟨k, rfl⟩
        exact hGmem k
  have hgen : (inferInstance : MeasurableSpace S) = MeasurableSpace.generateFrom C0 := by
    rw [hgenC0D, hgenDm]
  have hEqB : ∀ B : Set S, MeasurableSet B → Bornology.IsBounded B →
      ∀ᵐ ω ∂P, δ ω B = α B := by
    intro B hB hBb
    obtain ⟨c, hc⟩ := ae_exists_const_toReal_mass_of_diffuse hδmeas hδbf hδdiff H hB hBb
    exact ae_mass_eq_bind_of_ae_toReal_eq_const hδmeas hB hδbf hBb hc
  have hαseq : ∀ n, α (LocalizedSpace.seq S n) ≠ ∞ := by
    intro n
    obtain ⟨c, hc⟩ := ae_exists_const_toReal_mass_of_diffuse hδmeas hδbf hδdiff H
      (LocalizedSpace.measurableSet_seq n) (LocalizedSpace.isBounded_seq n)
    rw [bind_apply_eq_of_ae_toReal_eq_const hδmeas (LocalizedSpace.measurableSet_seq n)
      hδbf (LocalizedSpace.isBounded_seq n) hc]
    exact ENNReal.ofReal_ne_top
  have : Countable (↥C0) := hC0count.to_subtype
  have hAll_sub : ∀ᵐ ω ∂P, ∀ C : ↥C0, δ ω C.1 = α C.1 := by
    rw [ae_all_iff]
    intro C
    exact hEqB C.1 (hC0good C.1 C.2).1 (hC0good C.1 C.2).2
  have hAll : ∀ᵐ ω ∂P, ∀ C ∈ C0, δ ω C = α C :=
    hAll_sub.mono fun ω hω C hC => hω ⟨C, hC⟩
  have hseqmem : ∀ n, LocalizedSpace.seq S n ∈ C0 := fun n =>
    hDsubC0 (Or.inl ⟨n, rfl⟩)
  have hfinal : ∀ᵐ ω ∂P, δ ω = α := by
    filter_upwards [hAll] with ω hω
    have hδseq : ∀ n, δ ω (LocalizedSpace.seq S n) ≠ ∞ := fun n =>
      ((hδbf ω).measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq n)).ne
    exact Measure.ext_of_generateFrom_of_iUnion C0 (LocalizedSpace.seq S) hgen hC0pi
      LocalizedSpace.iUnion_seq hseqmem hδseq (fun C hC => hω C hC)
  refine ⟨α, ?_, hfinal⟩
  obtain ⟨ω0, hω0⟩ := hfinal.exists
  rw [← hω0]
  exact hδbf ω0

end Kallenberg.Internal.PointProcesses
