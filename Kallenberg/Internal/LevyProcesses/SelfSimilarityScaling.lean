/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Instances.RealVectorSpace
public import Kallenberg.Internal.LevyProcesses.ConvergenceInMeasure

/-! # The scaling constants are powers

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.StableProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

private lemma exists_measure_abs_gt_ne_zero {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) {ξ : Ω → ℝ}
    (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0) : ∃ x : ℝ, 0 < x ∧ P {ω | x < |ξ ω|} ≠ 0 := by
  have hpos : 0 < P {ω | ξ ω ≠ 0} := pos_iff_ne_zero.mpr (by simpa [ae_iff] using h0)
  have hunion : {ω | ξ ω ≠ 0} = ⋃ n : ℕ, {ω | (n + 1 : ℝ)⁻¹ < |ξ ω|} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro h
      have ha : 0 < |ξ ω| := abs_pos.mpr h
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt ha
      refine ⟨n, ?_⟩
      convert hn using 1
      ring
    · rintro ⟨n, hn⟩ h
      simp [h] at hn
      linarith
  rw [hunion] at hpos
  by_contra! h
  have hz : P (⋃ n : ℕ, {ω | (n + 1 : ℝ)⁻¹ < |ξ ω|}) = 0 := by
    apply measure_iUnion_null
    intro n
    exact h ((n + 1 : ℝ)⁻¹) (by positivity)
  exact (ne_of_gt hpos) hz

private lemma isBoundedUnder_of_tendstoInDistribution_const_mul {Ω : Type*}
    {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : Measurable ξ) (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (h : TendstoInDistribution (fun n ω ↦ s n * ξ ω) atTop ξ (fun _ ↦ P) P) :
    IsBoundedUnder (· ≤ ·) atTop s := by
  by_contra hb
  have hfreq (C : ℝ) : ∃ᶠ n in atTop, C < s n := by
    intro hn
    apply hb
    apply isBoundedUnder_of_eventually_le
    filter_upwards [hn] with n hn'
    exact le_of_not_gt hn'
  obtain ⟨x, hx, hx0⟩ := exists_measure_abs_gt_ne_zero P h0
  have hδ : 0 < P {ω | x < |ξ ω|} := pos_iff_ne_zero.mpr hx0
  have hsmall : ∀ᶠ y : ℝ in atTop, P {ω | y < |ξ ω|} < P {ω | x < |ξ ω|} :=
    (show Tendsto (fun r : ℝ ↦ P {ω | r < |ξ ω|}) atTop (𝓝 0) from
      tendsto_measure_norm_gt hξ.aemeasurable).eventually_lt_const hδ
  obtain ⟨y, hy, hyδ⟩ := (hsmall.and (eventually_gt_atTop 0)).exists
  let M := 2 * y
  have hF : MeasurableSet {z : ℝ | M ≤ |z|} := measurableSet_le measurable_const (by fun_prop)
  have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (μs := fun n ↦ (⟨P.map (fun ω ↦ s n * ξ ω), inferInstance⟩ : ProbabilityMeasure ℝ))
    (μ := ⟨P.map ξ, inferInstance⟩) h.tendsto
    (F := {z : ℝ | M ≤ |z|}) (isClosed_le continuous_const continuous_abs)
  change limsup (fun n ↦ P.map (fun ω ↦ s n * ξ ω) {z : ℝ | M ≤ |z|}) atTop ≤
    P.map ξ {z : ℝ | M ≤ |z|} at hp
  simp_rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable _) hF,
    Measure.map_apply_of_aemeasurable hξ.aemeasurable hF] at hp
  have hδlim : P {ω | x < |ξ ω|} ≤ limsup (fun n ↦ P {ω | M ≤ |s n * ξ ω|}) atTop := by
    apply le_limsup_of_frequently_le
    apply (hfreq (M / x)).mono
    intro n hn
    apply measure_mono
    intro ω hω
    change x < |ξ ω| at hω
    change M ≤ |s n * ξ ω|
    have hxs : M < s n * x := (div_lt_iff₀ hx).mp hn
    have habs : s n * x < s n * |ξ ω| := by
      exact mul_lt_mul_of_pos_left hω (hs n)
    rw [abs_mul, abs_of_pos (hs n)]
    exact (hxs.trans habs).le
    exact isBoundedUnder_of_eventually_le (a := 1)
      (Eventually.of_forall fun n ↦ prob_le_one)
  have hδM : P {ω | x < |ξ ω|} ≤ P {ω | M ≤ |ξ ω|} := hδlim.trans hp
  have hMy : P {ω | M ≤ |ξ ω|} ≤ P {ω | y < |ξ ω|} := by
    apply measure_mono
    intro ω hω
    change M ≤ |ξ ω| at hω
    change y < |ξ ω|
    have hyM : y < M := by dsimp [M]; linarith
    exact hyM.trans_le hω
  exact (not_lt_of_ge (hδM.trans hMy)) hy

private lemma eq_of_identDistrib_const_mul {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : IdentDistrib (fun ω ↦ s * ξ ω) (fun ω ↦ t * ξ ω) P P) : s = t := by
  have key : ∀ {a b : ℝ}, 0 < a → 0 < b → a < b →
      IdentDistrib (fun ω ↦ a * ξ ω) (fun ω ↦ b * ξ ω) P P → False := by
    intro a b ha hb hab habξ
    let c := a / b
    have hc0 : 0 < c := div_pos ha hb
    have hc1 : c < 1 := (div_lt_one hb).mpr hab
    have hscale : IdentDistrib ξ (fun ω ↦ c * ξ ω) P P := by
      have h' := habξ.symm.const_mul b⁻¹
      have h'' : IdentDistrib ξ (fun ω ↦ b⁻¹ * a * ξ ω) P P := by
        simpa only [Function.comp_def, ← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul] using h'
      convert h'' using 1
      ext ω
      simp [c, div_eq_mul_inv, mul_comm]
    have hnorm : IdentDistrib (fun ω ↦ |ξ ω|) (fun ω ↦ c * |ξ ω|) P P := by
      simpa [Real.norm_eq_abs, abs_mul, abs_of_pos hc0] using hscale.norm
    have hpow (n : ℕ) : IdentDistrib (fun ω ↦ |ξ ω|) (fun ω ↦ c ^ n * |ξ ω|) P P := by
      induction n with
      | zero => simpa using IdentDistrib.refl hξ.norm.aemeasurable
      | succ n ih =>
          have h' := hnorm.const_mul (c ^ n)
          rw [pow_succ]
          exact ih.trans (by simpa only [Function.comp_def, mul_assoc] using h')
    obtain ⟨x, hx, hx0⟩ := exists_measure_abs_gt_ne_zero P h0
    have hmeasure (n : ℕ) : P {ω | x < |ξ ω|} = P {ω | x / c ^ n < |ξ ω|} := by
      have h' := (hpow n).measure_mem_eq (measurableSet_Ioi (a := x))
      change P {ω | x < |ξ ω|} = P {ω | x < c ^ n * |ξ ω|} at h'
      rw [h']
      congr 1
      ext ω
      simp [div_lt_iff₀ (pow_pos hc0 n), mul_comm]
    have hcinv : 1 < c⁻¹ := (one_lt_inv₀ hc0).mpr hc1
    have htop : Tendsto (fun n : ℕ ↦ x / c ^ n) atTop atTop := by
      have h' := (tendsto_pow_atTop_atTop_of_one_lt hcinv).const_mul_atTop hx
      apply h'.congr'
      filter_upwards with n
      simp [div_eq_mul_inv, inv_pow]
    have htails := (show Tendsto (fun r : ℝ ↦ P {ω | r < |ξ ω|}) atTop (𝓝 0) from
      tendsto_measure_norm_gt hξ.aemeasurable).comp htop
    have hconst : Tendsto (fun _ : ℕ ↦ P {ω | x < |ξ ω|}) atTop (𝓝 0) := by
      apply htails.congr'
      filter_upwards with n
      exact (hmeasure n).symm
    exact hx0 (tendsto_nhds_unique hconst tendsto_const_nhds).symm
  rcases lt_trichotomy s t with hst | hst | hts
  · exact (key hs ht hst h).elim
  · exact hst
  · exact (key ht hs hts h.symm).elim

private lemma tendsto_of_tendstoInDistribution_const_mul {Ω : Type*}
    {m : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : Measurable ξ) (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n)
    (h : TendstoInDistribution (fun n ω ↦ s n * ξ ω) atTop ξ (fun _ ↦ P) P) :
    Tendsto s atTop (𝓝 1) := by
  have hb := isBoundedUnder_of_tendstoInDistribution_const_mul P hξ h0 hs h
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨C, hC⟩ := hb.eventually_le
  have hCns : ∀ᶠ n in atTop, s (ns n) ≤ C := hns.eventually hC
  have hfreq : ∃ᶠ n in atTop, s (ns n) ∈ Set.Icc 0 C :=
    (hCns.mono fun n hn ↦ ⟨(hs _).le, hn⟩).frequently
  obtain ⟨c, -, φ, hφ, hclim⟩ :=
    tendsto_subseq_of_frequently_bounded (Metric.isBounded_Icc 0 C) hfreq
  refine ⟨φ, ?_⟩
  have hdist : TendstoInDistribution (fun n ω ↦ s (ns (φ n)) * ξ ω) atTop ξ
      (fun _ ↦ P) P :=
    { forall_aemeasurable := fun n ↦ h.forall_aemeasurable _
      aemeasurable_limit := h.aemeasurable_limit
      tendsto := h.tendsto.comp (hns.comp hφ.tendsto_atTop) }
  have hscaled : TendstoInDistribution (fun n ω ↦ s (ns (φ n)) * ξ ω) atTop
      (fun ω ↦ c * ξ ω) (fun _ ↦ P) P := by
    apply tendstoInDistribution_of_ae_tendsto
      (fun n ↦ (hξ.const_mul _).aemeasurable) (hξ.const_mul c).aemeasurable
    filter_upwards with ω
    exact hclim.mul_const (ξ ω)
  have hid : IdentDistrib ξ (fun ω ↦ c * ξ ω) P P :=
    IdentDistrib.mk hξ.aemeasurable (hξ.const_mul c).aemeasurable
      (tendstoInDistribution_unique _ hdist hscaled)
  have hc0 : 0 ≤ c := le_of_tendsto_of_tendsto tendsto_const_nhds hclim
    (Eventually.of_forall fun n ↦ (hs _).le)
  have hc : c = 1 := by
    by_cases hz : c = 0
    · exfalso
      apply h0
      apply hid.symm.ae_snd measurableSet_eq
      simp [hz]
    · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hz)
      have h' : IdentDistrib (fun ω ↦ 1 * ξ ω) (fun ω ↦ c * ξ ω) P P := by simpa using hid
      exact (eq_of_identDistrib_const_mul P hξ h0 zero_lt_one hcpos h').symm
  simpa [Function.comp_def, hc] using hclim

private lemma exists_rpow_of_multiplicative_of_tendsto {s : ℝ≥0 → ℝ}
    (hs : ∀ r, 0 < r → 0 < s r)
    (hmul : ∀ r q, 0 < r → 0 < q → s (r * q) = s r * s q)
    (hcont : Tendsto s (𝓝[>] 1) (𝓝 1)) :
    ∃ α : ℝ, ∀ r : ℝ≥0, 0 < r → s r = (r : ℝ) ^ α := by
  have hs1 : s 1 = 1 := by
    have h := hmul 1 1 zero_lt_one zero_lt_one
    simp only [one_mul] at h
    apply mul_left_cancel₀ (ne_of_gt (hs 1 zero_lt_one))
    simpa using h.symm
  let e : ℝ → ℝ≥0 := fun x ↦ ⟨Real.exp x, (Real.exp_pos x).le⟩
  have hepos (x : ℝ) : 0 < e x := Real.exp_pos x
  have he0 : e 0 = 1 := by apply Subtype.ext; simp [e]
  have headd (x y : ℝ) : e (x + y) = e x * e y := by
    apply Subtype.ext
    change Real.exp (x + y) = Real.exp x * Real.exp y
    exact Real.exp_add x y
  let g : ℝ →+ ℝ :=
    { toFun := fun x ↦ Real.log (s (e x))
      map_zero' := by simp [he0, hs1]
      map_add' := by
        intro x y
        change Real.log (s (e (x + y))) = Real.log (s (e x)) + Real.log (s (e y))
        rw [headd, hmul _ _ (hepos x) (hepos y),
          Real.log_mul (ne_of_gt (hs _ (hepos x))) (ne_of_gt (hs _ (hepos y)))] }
  have he : Tendsto e (𝓝[>] 0) (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within e
    · have h : ContinuousAt e 0 := by fun_prop
      simpa [he0] using h.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change 1 < e x
      exact Real.one_lt_exp_iff.mpr hx
  have hright : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have h := (hcont.comp he).log one_ne_zero
    change Tendsto (fun x ↦ Real.log (s (e x))) (𝓝[>] 0) (𝓝 0)
    simpa only [Function.comp_def, Real.log_one] using h
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hn : Tendsto (fun x : ℝ ↦ -x) (𝓝 0) (𝓝 0) := by
        simpa using continuous_neg.tendsto (0 : ℝ)
      exact hn.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  have hleft : Tendsto g (𝓝[<] 0) (𝓝 0) := by
    have h := (hright.comp hneg).neg
    convert h using 1
    · ext x
      simp
    · simp
  have hg0 : ContinuousAt g 0 := by
    apply continuousAt_iff_continuous_left'_right'.mpr
    simpa only [ContinuousWithinAt, map_zero] using And.intro hleft hright
  have hg : Continuous g := continuous_of_continuousAt_zero g hg0
  refine ⟨g 1, fun r hr ↦ ?_⟩
  have hrpos : 0 < (r : ℝ) := hr
  have her : e (Real.log (r : ℝ)) = r := by
    apply Subtype.ext
    simp [e, Real.exp_log hrpos]
  have hglin (x : ℝ) : g x = x * g 1 := by
    have h := (g.toRealLinearMap hg).map_smul x 1
    simpa [smul_eq_mul] using h
  have hlog : Real.log (s r) = Real.log (r : ℝ) * g 1 := by
    rw [← hglin (Real.log (r : ℝ))]
    change Real.log (s r) = Real.log (s (e (Real.log (r : ℝ))))
    rw [her]
  calc
    s r = Real.exp (Real.log (s r)) := (Real.exp_log (hs r hr)).symm
    _ = Real.exp (Real.log (r : ℝ) * g 1) := by rw [hlog]
    _ = (r : ℝ) ^ g 1 := by rw [Real.exp_mul, Real.exp_log hrpos]

private lemma exists_rpow_of_isSelfSimilar_at {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hXm : ∀ t, Measurable (X t)) (h : IsSelfSimilar X P) {t₀ : ℝ≥0}
    (hX0 : ¬ ∀ᵐ ω ∂P, X t₀ ω = 0)
    (hcont : TendstoInDistribution (fun r ω ↦ X (r * t₀) ω) (𝓝[>] 1) (X t₀)
      (fun _ ↦ P) P) :
    ∃ α : ℝ, ∀ r : ℝ≥0, 0 < r →
      IdentDistrib (fun ω t ↦ X (r * t) ω) (fun ω t ↦ (r : ℝ) ^ α * X t ω) P P := by
  let s : ℝ≥0 → ℝ := fun r ↦ if hr : 0 < r then Classical.choose (h r hr) else 1
  have hs_spec (r : ℝ≥0) (hr : 0 < r) : 0 < s r ∧
      IdentDistrib (fun ω t ↦ X (r * t) ω) (fun ω t ↦ s r * X t ω) P P := by
    simp only [s, dite_eq_left, hr]
    exact Classical.choose_spec (h r hr)
  have hs (r : ℝ≥0) (hr : 0 < r) : 0 < s r := (hs_spec r hr).1
  have hpoint (r t : ℝ≥0) (hr : 0 < r) :
      IdentDistrib (fun ω ↦ X (r * t) ω) (fun ω ↦ s r * X t ω) P P := by
    simpa only [Function.comp_def] using (hs_spec r hr).2.comp (measurable_pi_apply t)
  have hmul (r q : ℝ≥0) (hr : 0 < r) (hq : 0 < q) : s (r * q) = s r * s q := by
    have h1 := hpoint (r * q) t₀ (mul_pos hr hq)
    have h2 := hpoint r (q * t₀) hr
    have h3 := (hpoint q t₀ hq).const_mul (s r)
    have h23 : IdentDistrib (fun ω ↦ X (r * (q * t₀)) ω)
        (fun ω ↦ s r * (s q * X t₀ ω)) P P :=
      h2.trans (by simpa only [Function.comp_def] using h3)
    have hid := h1.symm.trans (by simpa only [mul_assoc] using h23)
    exact eq_of_identDistrib_const_mul P (hXm t₀) hX0 (hs _ (mul_pos hr hq))
      (mul_pos (hs r hr) (hs q hq)) (by simpa only [mul_assoc] using hid)
  have hconts : Tendsto s (𝓝[>] 1) (𝓝 1) := by
    rw [Filter.tendsto_iff_seq_tendsto]
    intro u hu
    have hev : ∀ᶠ n in atTop, u n ∈ Set.Ioi (1 : ℝ≥0) := hu self_mem_nhdsWithin
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hupos (n : ℕ) : 0 < u (n + N) := (hN _ (Nat.le_add_left N n)).trans' zero_lt_one
    have hdistA : TendstoInDistribution (fun n ω ↦ X (u (n + N) * t₀) ω) atTop (X t₀)
        (fun _ ↦ P) P :=
      { forall_aemeasurable := fun n ↦ (hXm _).aemeasurable
        aemeasurable_limit := (hXm t₀).aemeasurable
        tendsto := hcont.tendsto.comp (hu.comp (tendsto_add_atTop_nat N)) }
    have hdistS : TendstoInDistribution (fun n ω ↦ s (u (n + N)) * X t₀ ω) atTop
        (X t₀) (fun _ ↦ P) P :=
      { forall_aemeasurable := fun n ↦ ((hXm t₀).const_mul _).aemeasurable
        aemeasurable_limit := (hXm t₀).aemeasurable
        tendsto := by
          apply hdistA.tendsto.congr'
          filter_upwards with n
          exact Subtype.ext (hpoint (u (n + N)) t₀ (hupos n)).map_eq }
    have hlim := tendsto_of_tendstoInDistribution_const_mul P (hXm t₀) hX0
      (fun n ↦ hs _ (hupos n)) hdistS
    exact (tendsto_add_atTop_iff_nat N).mp hlim
  obtain ⟨α, hα⟩ := exists_rpow_of_multiplicative_of_tendsto hs hmul hconts
  refine ⟨α, fun r hr ↦ ?_⟩
  simpa only [hα r hr] using (hs_spec r hr).2

private lemma rpow_pos_of_tendstoInDistribution_zero {Ω : Type*} {m : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0) {α : ℝ}
    (h : TendstoInDistribution (fun r : ℝ≥0 ↦ fun ω ↦ (r : ℝ) ^ α * ξ ω)
      (𝓝[>] 0) (fun _ ↦ 0) (fun _ ↦ P) P) : 0 < α := by
  by_contra! hα
  obtain ⟨x, hx, hx0⟩ := exists_measure_abs_gt_ne_zero P h0
  have hδ : 0 < P {ω | x < |ξ ω|} := pos_iff_ne_zero.mpr hx0
  have hF : MeasurableSet {z : ℝ | x ≤ |z|} := measurableSet_le measurable_const (by fun_prop)
  have hp := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    (μs := fun r : ℝ≥0 ↦
      (⟨P.map (fun ω ↦ (r : ℝ) ^ α * ξ ω), inferInstance⟩ : ProbabilityMeasure ℝ))
    (μ := ⟨P.map (fun _ : Ω ↦ (0 : ℝ)), inferInstance⟩) h.tendsto
    (F := {z : ℝ | x ≤ |z|}) (isClosed_le continuous_const continuous_abs)
  change limsup (fun r : ℝ≥0 ↦ P.map (fun ω ↦ (r : ℝ) ^ α * ξ ω) {z : ℝ | x ≤ |z|})
    (𝓝[>] 0) ≤ P.map (fun _ : Ω ↦ (0 : ℝ)) {z : ℝ | x ≤ |z|} at hp
  simp_rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable _) hF,
    Measure.map_apply_of_aemeasurable aemeasurable_const hF] at hp
  have hz : P ((fun _ : Ω ↦ (0 : ℝ)) ⁻¹' {z : ℝ | x ≤ |z|}) = 0 := by
    have heq : (fun _ : Ω ↦ (0 : ℝ)) ⁻¹' {z : ℝ | x ≤ |z|} = ∅ := by
      ext ω
      simp [not_le_of_gt hx]
    rw [heq, measure_empty]
  rw [hz] at hp
  have hδlim : P {ω | x < |ξ ω|} ≤
      limsup (fun r : ℝ≥0 ↦ P {ω | x ≤ |(r : ℝ) ^ α * ξ ω|}) (𝓝[>] 0) := by
    apply le_limsup_of_frequently_le
    · have hev1 : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, r ≤ 1 :=
        nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one)
      have hev0 : ∀ᶠ r : ℝ≥0 in 𝓝[>] 0, r ∈ Set.Ioi 0 := self_mem_nhdsWithin
      apply (hev0.and hev1).frequently.mono
      intro r ⟨hr, hr1⟩
      apply measure_mono
      intro ω hω
      change x < |ξ ω| at hω
      change x ≤ |(r : ℝ) ^ α * ξ ω|
      have hrpow : 1 ≤ (r : ℝ) ^ α :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 hα
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg r) α)]
      have hle : |ξ ω| ≤ (r : ℝ) ^ α * |ξ ω| := by
        simpa using mul_le_mul_of_nonneg_right hrpow (abs_nonneg (ξ ω))
      exact hω.le.trans hle
    · exact isBoundedUnder_of_eventually_le (a := 1)
        (Eventually.of_forall fun r ↦ prob_le_one)
  exact (not_lt_of_ge (hδlim.trans hp)) hδ

/-- [kallenberg2021], before Corollary 16.11: let `X` be a self-similar process with almost surely
right-continuous paths, and not almost surely `0` at every time. Then the scaling constant is a
power: for some `α ∈ ℝ`, the processes `X_{r t}` and `r^α X_t` have the same law, for every `r > 0`.
-/
theorem exists_rpow_of_isSelfSimilar {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (h : IsSelfSimilar X P) (hX0 : ¬ ∀ t, ∀ᵐ ω ∂P, X t ω = 0) :
    ∃ α : ℝ, ∀ r : ℝ≥0, 0 < r → IdentDistrib (fun ω t ↦ X (r * t) ω)
      (fun ω t ↦ (r : ℝ) ^ α * X t ω) P P := by
  obtain ⟨t, ht⟩ := not_forall.mp hX0
  have hex : ∃ t : ℝ≥0, 0 < t ∧ ¬ ∀ᵐ ω ∂P, X t ω = 0 := by
    by_contra! hn
    have ht0 : t = 0 := by
      by_contra ht0
      exact ht (hn t (pos_iff_ne_zero.mpr ht0))
    subst t
    apply ht
    let u : ℕ → ℝ≥0 := fun n ↦ (1 / (n + 1 : ℝ)).toNNReal
    have hupos (n : ℕ) : 0 < u n := Real.toNNReal_pos.mpr (by positivity)
    have hu0 : Tendsto u atTop (𝓝 0) := by
      apply NNReal.tendsto_coe.mp
      have heq : (fun n ↦ (u n : ℝ)) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
        funext n
        have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := add_nonneg (Nat.cast_nonneg n) zero_le_one
        simp [u]
        exact hn
      rw [heq]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hu0' : Tendsto u atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu0
        (Eventually.of_forall hupos)
    have hz : ∀ᵐ ω ∂P, ∀ n, X (u n) ω = 0 := ae_all_iff.mpr fun n ↦ hn _ (hupos n)
    filter_upwards [hright, hz] with ω hrc hzω
    have hl := (hrc 0).tendsto.comp hu0'
    have heq : (fun n ↦ X (u n) ω) = fun _ ↦ 0 := funext hzω
    change Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (X 0 ω)) at hl
    rw [heq] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds
  obtain ⟨t₀, ht₀, ht₀0⟩ := hex
  have hcont : TendstoInDistribution (fun r ω ↦ X (r * t₀) ω) (𝓝[>] 1) (X t₀)
      (fun _ ↦ P) P := by
    apply tendstoInDistribution_of_ae_tendsto (fun r ↦ (hXm _).aemeasurable)
      (hXm t₀).aemeasurable
    filter_upwards [hright] with ω hrc
    have hmap : Tendsto (fun r : ℝ≥0 ↦ r * t₀) (𝓝[>] 1) (𝓝[>] t₀) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have hm : Tendsto (fun r : ℝ≥0 ↦ r * t₀) (𝓝 1) (𝓝 (1 * t₀)) :=
          tendsto_id.mul_const t₀
        simpa using hm.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        change t₀ < r * t₀
        simpa only [one_mul] using
          (mul_lt_mul_of_pos_right hr ht₀ : (1 : ℝ≥0) * t₀ < r * t₀)
    exact (hrc t₀).tendsto.comp hmap
  exact exists_rpow_of_isSelfSimilar_at P hXm h ht₀0 hcont

/-- [kallenberg2021], before Corollary 16.11: a Lévy process, not almost surely `0`, is self-similar
iff it is strictly `p`-stable for some `p > 0`. -/
theorem isSelfSimilar_iff_exists_isStrictlyStable {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P)
    (hX0 : ¬ ∀ᵐ ω ∂P, X 1 ω = 0) :
    IsSelfSimilar X P ↔ ∃ p : ℝ, 0 < p ∧ IsStrictlyStable X p P := by
  constructor
  · intro hself
    have hc : TendstoInMeasure P X (𝓝[>] 1) (X 1) :=
      TendstoInMeasure.mono nhdsWithin_le_nhds (hX.tendstoInMeasure 1)
    have hd := hc.tendstoInDistribution (fun r ↦ (hXm r).aemeasurable)
    have hcont : TendstoInDistribution (fun r ω ↦ X (r * 1) ω) (𝓝[>] 1) (X 1)
        (fun _ ↦ P) P := by simpa using hd
    obtain ⟨α, hα⟩ := exists_rpow_of_isSelfSimilar_at P hXm hself hX0 hcont
    have hpointα (r : ℝ≥0) (hr : 0 < r) :
        IdentDistrib (fun ω ↦ X (r * 1) ω) (fun ω ↦ (r : ℝ) ^ α * X 1 ω) P P := by
      simpa only [Function.comp_def] using (hα r hr).comp (measurable_pi_apply 1)
    have hd0base := (hX.tendstoInMeasure 0).tendstoInDistribution
      (fun r ↦ (hXm r).aemeasurable)
    have hd0 : TendstoInDistribution X (𝓝 0) (fun _ ↦ 0) (fun _ ↦ P) P :=
      hd0base.congr (fun _ ↦ EventuallyEq.rfl) hX.zero
    have hd0r : TendstoInDistribution X (𝓝[>] 0) (fun _ ↦ 0) (fun _ ↦ P) P :=
      { forall_aemeasurable := hd0.forall_aemeasurable
        aemeasurable_limit := hd0.aemeasurable_limit
        tendsto := hd0.tendsto.mono_left nhdsWithin_le_nhds }
    have hscaled : TendstoInDistribution (fun r : ℝ≥0 ↦ fun ω ↦ (r : ℝ) ^ α * X 1 ω)
        (𝓝[>] 0) (fun _ ↦ 0) (fun _ ↦ P) P :=
      { forall_aemeasurable := fun r ↦ ((hXm 1).const_mul _).aemeasurable
        aemeasurable_limit := aemeasurable_const
        tendsto := by
          apply hd0r.tendsto.congr'
          filter_upwards [self_mem_nhdsWithin] with r hr
          exact Subtype.ext (by simpa using (hpointα r hr).map_eq) }
    have hαpos : 0 < α := rpow_pos_of_tendstoInDistribution_zero P hX0 hscaled
    refine ⟨α⁻¹, inv_pos.mpr hαpos, fun r hr ↦ ?_⟩
    simpa using hα r hr
  · rintro ⟨p, hp, hstable⟩ r hr
    exact ⟨(r : ℝ) ^ p⁻¹, Real.rpow_pos_of_pos hr _, hstable r hr⟩

/-- [kallenberg2021], before Corollary 16.11: let `X` be a Lévy process such that `X_1` is not
almost surely constant. If for every `r > 0` there are `s > 0` and `b` such that `X_{r t}` and
`s X_t + b t` have the same law, then `X` is weakly `p`-stable for some `p > 0`. -/
theorem exists_isWeaklyStable_of_isLevyProcess {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hX : IsLevyProcess X P)
    (hnd : ¬ ∃ c, ∀ᵐ ω ∂P, X 1 ω = c)
    (h : ∀ r : ℝ≥0, 0 < r → ∃ s b : ℝ, 0 < s ∧
      IdentDistrib (fun ω t ↦ X (r * t) ω) (fun ω t ↦ s * X t ω + b * t) P P) :
    ∃ p : ℝ, 0 < p ∧ IsWeaklyStable X p P := by
  let Q : Measure (Ω × Ω) := P.prod P
  let hQ : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  let Y : ℝ≥0 → Ω × Ω → ℝ := fun t z ↦ X t z.1 - X t z.2
  have hπfst : MeasurePreserving Prod.fst Q P := by
    dsimp [Q]
    exact measurePreserving_fst
  have hπsnd : MeasurePreserving Prod.snd Q P := by
    dsimp [Q]
    exact measurePreserving_snd
  have hYm (t : ℝ≥0) : Measurable (Y t) := by
    exact ((hXm t).comp measurable_fst).sub ((hXm t).comp measurable_snd)
  have hY0 : ¬ ∀ᵐ z ∂Q, Y 1 z = 0 := by
    intro hz
    apply hnd
    have hset : MeasurableSet {z : Ω × Ω | Y 1 z = 0} := hYm 1 (measurableSet_singleton 0)
    change ∀ᵐ z ∂P.prod P, Y 1 z = 0 at hz
    have hz' := (Measure.ae_prod_iff_ae_ae hset).mp hz
    obtain ⟨ω, hω⟩ := hz'.exists
    refine ⟨X 1 ω, ?_⟩
    filter_upwards [hω] with ω' hω'
    change X 1 ω - X 1 ω' = 0 at hω'
    exact (sub_eq_zero.mp hω').symm
  have hcontY (t : ℝ≥0) : TendstoInMeasure Q Y (𝓝 t) (Y t) := by
    have hf := tendstoInMeasure_comp_measurePreserving hπfst
      (fun r ↦ hXm r) (hXm t) (hX.tendstoInMeasure t)
    have hg := tendstoInMeasure_comp_measurePreserving hπsnd
      (fun r ↦ hXm r) (hXm t) (hX.tendstoInMeasure t)
    exact tendstoInMeasure_sub hf hg
  have hYzero : ∀ᵐ z ∂Q, Y 0 z = 0 := by
    have hz1 := hπfst.quasiMeasurePreserving.ae hX.zero
    have hz2 := hπsnd.quasiMeasurePreserving.ae hX.zero
    filter_upwards [hz1, hz2] with z hz1 hz2
    simp [Y, hz1, hz2]
  have hsym_of (r : ℝ≥0) (s b : ℝ)
      (hID : IdentDistrib (fun ω t ↦ X (r * t) ω) (fun ω t ↦ s * X t ω + b * t) P P) :
      IdentDistrib (fun z t ↦ Y (r * t) z) (fun z t ↦ s * Y t z) Q Q := by
    have hf : Measurable (fun ω t ↦ X (r * t) ω) := Measurable.of_eval fun t ↦ hXm _
    have hg : Measurable (fun ω t ↦ s * X t ω + b * t) :=
      Measurable.of_eval fun t ↦ ((hXm t).const_mul s).add measurable_const
    have hsub := identDistrib_sub_prod P hf hg hID
    change IdentDistrib (fun z t ↦ X (r * t) z.1 - X (r * t) z.2)
      (fun z t ↦ (s * X t z.1 + b * t) - (s * X t z.2 + b * t)) Q Q at hsub
    convert hsub using 1
    ext z t
    dsimp [Y]
    ring
  have hselfY : IsSelfSimilar Y Q := by
    intro r hr
    obtain ⟨s, b, hs, hID⟩ := h r hr
    exact ⟨s, hs, hsym_of r s b hID⟩
  have hc : TendstoInMeasure Q Y (𝓝[>] 1) (Y 1) :=
    TendstoInMeasure.mono nhdsWithin_le_nhds (hcontY 1)
  have hd := hc.tendstoInDistribution (fun r ↦ (hYm r).aemeasurable)
  have hcont : TendstoInDistribution (fun r z ↦ Y (r * 1) z) (𝓝[>] 1) (Y 1)
      (fun _ ↦ Q) Q := by simpa using hd
  obtain ⟨α, hα⟩ := exists_rpow_of_isSelfSimilar_at Q hYm hselfY hY0 hcont
  have hpointα (r : ℝ≥0) (hr : 0 < r) :
      IdentDistrib (fun z ↦ Y (r * 1) z) (fun z ↦ (r : ℝ) ^ α * Y 1 z) Q Q := by
    simpa only [Function.comp_def] using (hα r hr).comp (measurable_pi_apply 1)
  have hd0base := (hcontY 0).tendstoInDistribution (fun r ↦ (hYm r).aemeasurable)
  have hd0 : TendstoInDistribution Y (𝓝 0) (fun _ ↦ 0) (fun _ ↦ Q) Q :=
    hd0base.congr (fun _ ↦ EventuallyEq.rfl) hYzero
  have hd0r : TendstoInDistribution Y (𝓝[>] 0) (fun _ ↦ 0) (fun _ ↦ Q) Q :=
    { forall_aemeasurable := hd0.forall_aemeasurable
      aemeasurable_limit := hd0.aemeasurable_limit
      tendsto := hd0.tendsto.mono_left nhdsWithin_le_nhds }
  have hscaled : TendstoInDistribution (fun r : ℝ≥0 ↦ fun z ↦ (r : ℝ) ^ α * Y 1 z)
      (𝓝[>] 0) (fun _ ↦ 0) (fun _ ↦ Q) Q :=
    { forall_aemeasurable := fun r ↦ ((hYm 1).const_mul _).aemeasurable
      aemeasurable_limit := aemeasurable_const
      tendsto := by
        apply hd0r.tendsto.congr'
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact Subtype.ext (by simpa using (hpointα r hr).map_eq) }
  have hαpos : 0 < α := rpow_pos_of_tendstoInDistribution_zero Q hY0 hscaled
  refine ⟨α⁻¹, inv_pos.mpr hαpos, fun r hr ↦ ?_⟩
  obtain ⟨s, b, hs, hID⟩ := h r hr
  refine ⟨b, ?_⟩
  have h1 : IdentDistrib (fun z ↦ Y (r * 1) z) (fun z ↦ s * Y 1 z) Q Q := by
    simpa only [Function.comp_def] using (hsym_of r s b hID).comp (measurable_pi_apply 1)
  have hid := h1.symm.trans (hpointα r hr)
  have hseq : s = (r : ℝ) ^ α := eq_of_identDistrib_const_mul Q (hYm 1) hY0 hs
    (Real.rpow_pos_of_pos hr α) (by simpa using hid)
  simpa [hseq] using hID

end Kallenberg.Internal.LevyProcesses
