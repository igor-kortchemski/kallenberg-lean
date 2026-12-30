/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PotentialTheory.PotentialAlongPath
public import Mathlib.MeasureTheory.Integral.Prod
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Feller.Paths
public import Kallenberg.Internal.Feller.DynkinFormula
public import Kallenberg.Internal.Feller.CanonicalFellerLaws

/-! # Auxiliary results: The Feynman-Kac operator as killing at an exponential level

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.FeynmanKac`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

/-- The integral `V_s = ∫_0^s v(X_u) du` of the potential along a path, with `v(∞) = 0`. -/
private noncomputable def pathPotential {S : Type*} [TopologicalSpace S] (v : S → ℝ) (s : ℝ≥0) (ω : FellerPath S) : ℝ :=
  ∫ u in Set.Iic s, (ω.1 u).elim 0 v ∂lebesgueNNReal

/-- The integral of the potential up to the time `0` vanishes. -/
private lemma pathPotential_zero {S : Type*} [TopologicalSpace S] (v : S → ℝ) (ω : FellerPath S) : pathPotential v 0 ω = 0 := by
  unfold pathPotential
  rw [show Set.Iic (0 : ℝ≥0) = {0} by ext x; simp,
    Measure.restrict_eq_zero.2 (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0), integral_zero_measure]

/-- The integral of a nonnegative potential increases with the time. -/
private lemma pathPotential_monotone {S : Type*} [TopologicalSpace S] {v : S → ℝ} (hv : Continuous v)
    (hv0 : ∀ x, 0 ≤ v x) (hvb : ∃ C, ∀ x, v x ≤ C) (ω : FellerPath S) :
    Monotone fun s ↦ pathPotential v s ω := by
  obtain ⟨C, hC⟩ := hvb
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  have hC' : ∀ x, v x ≤ max C 0 := fun x ↦ (hC x).trans (le_max_left C 0)
  have hbdd : ∀ s, |(ω.1 s).elim 0 v| ≤ max C 0 := fun s ↦ abs_onePointElim_le hv0 hC0 hC' _
  intro s t hst
  have hdiff := Kallenberg.Internal.Feller.setIntegral_Iic_sub_setIntegral_Iic (measurable_elim_path hv ω)
    (hC := hbdd) hst
  have hnn : 0 ≤ ∫ u in Set.Iic (t - s), (ω.1 (s + u)).elim 0 v ∂lebesgueNNReal :=
    integral_nonneg fun u ↦ onePointElim_nonneg hv0 _
  unfold pathPotential
  linarith

/-- The distribution function of the exponential law of rate `1`. -/
private lemma expMeasure_one_Iic (t : ℝ) :
    expMeasure 1 (Set.Iic t) = if 0 ≤ t then ENNReal.ofReal (1 - Real.exp (-t)) else 0 := by
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  rw [← ofReal_cdf (expMeasure 1) t, cdf_expMeasure_eq (by norm_num) t]
  split_ifs <;> simp

/-- The tail of the exponential law of rate `1`. -/
private lemma expMeasure_one_Ioi {t : ℝ} (ht : 0 ≤ t) :
    expMeasure 1 (Set.Ioi t) = ENNReal.ofReal (Real.exp (-t)) := by
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  have hcompl : expMeasure 1 (Set.Ioi t) = 1 - expMeasure 1 (Set.Iic t) := by
    have h := measure_compl (μ := expMeasure 1) (s := Set.Iic t) measurableSet_Iic (measure_ne_top _ _)
    simpa [Set.compl_Iic] using h
  rw [hcompl, expMeasure_one_Iic t, ite_eq_left ht, ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]
  have hle : ENNReal.ofReal (Real.exp (-t)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hle]

private lemma expMeasure_one_singleton (a : ℝ) : expMeasure 1 {a} = 0 := by
  have hac : expMeasure 1 ≪ volume := by
    simpa [expMeasure, gammaMeasure] using
      withDensity_absolutelyContinuous (volume : Measure ℝ) (gammaPDF 1 1)
  exact hac Real.volume_singleton

private lemma debut_le_coe_of_mem {Ω : Type*} {A : Set (ℝ≥0 × Ω)} {ω : Ω} {s : ℝ≥0}
    (hs : (s, ω) ∈ A) : debut A ω ≤ (s : WithTop ℝ≥0) := by
  unfold debut
  exact csInf_le (OrderBot.bddBelow _) ⟨s, hs, rfl⟩

private lemma debut_gt_iff {S : Type*} [TopologicalSpace S] {v : S → ℝ} (hv : Continuous v)
    (hv0 : ∀ x, 0 ≤ v x) (hvb : ∃ C, ∀ x, v x ≤ C) (t : ℝ≥0) (ω : FellerPath S) {γ : ℝ}
    (hγ0 : 0 < γ) (hγne : γ ≠ pathPotential v t ω) :
    (t : WithTop ℝ≥0) <
      debut {q : ℝ≥0 × (FellerPath S × ℝ) | q.2.2 < pathPotential v q.1 q.2.1} (ω, γ) ↔
      pathPotential v t ω < γ := by
  have hVcont : Continuous fun s : ℝ≥0 ↦ pathPotential v s ω :=
    continuous_setIntegral_elim hv hv0 hvb ω
  have hVmono : Monotone fun s : ℝ≥0 ↦ pathPotential v s ω :=
    pathPotential_monotone hv hv0 hvb ω
  have hV0 : pathPotential v 0 ω = 0 := pathPotential_zero v ω
  constructor
  · intro hlt
    by_contra hnot
    have hγle : γ ≤ pathPotential v t ω := le_of_not_gt hnot
    have hγlt : γ < pathPotential v t ω := lt_of_le_of_ne hγle hγne
    have ht0 : 0 < t := by
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h | h
      · have ht_eq : t = 0 := h.symm
        rw [ht_eq, hV0] at hγlt
        linarith
      · exact h
    have hmem : ∀ᶠ s in 𝓝[<] t, s < t ∧ γ < pathPotential v s ω := by
      have h1 : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
      have h2 : ∀ᶠ s in 𝓝[<] t, γ < pathPotential v s ω :=
        nhdsWithin_le_nhds (s := Set.Iio t) (a := t)
          (hVcont.continuousAt.eventually (Ioi_mem_nhds hγlt))
      filter_upwards [h1, h2] with s hst hVs
      exact ⟨hst, hVs⟩
    obtain ⟨s, hst, hVs⟩ := @Filter.Eventually.exists _
      (fun s : ℝ≥0 => s < t ∧ γ < pathPotential v s ω) (𝓝[<] t)
      (nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩) hmem
    have hdebut : debut {q : ℝ≥0 × (FellerPath S × ℝ) | q.2.2 < pathPotential v q.1 q.2.1} (ω, γ) ≤
        (s : WithTop ℝ≥0) :=
      debut_le_coe_of_mem (show γ < pathPotential v s ω from hVs)
    exact not_lt_of_ge (hdebut.trans (WithTop.coe_le_coe.2 hst.le)) hlt
  · intro hVlt
    have hend : {s : ℝ≥0 | pathPotential v s ω < γ} ∈ 𝓝 t :=
      hVcont.continuousAt.eventually (Iio_mem_nhds hVlt)
    obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hend
    let d : ℝ≥0 := ⟨δ / 2, (half_pos hδpos).le⟩
    have hdpos : (0 : ℝ≥0) < d := by
      dsimp only [d]
      exact half_pos hδpos
    let u : ℝ≥0 := t + d
    have htu : t < u := by
      dsimp only [u]
      exact lt_add_of_pos_right _ hdpos
    have hno : ∀ s : ℝ≥0, s ≤ u → ¬ γ < pathPotential v s ω := by
      intro s hsu
      by_cases hst : s ≤ t
      · have hle := hVmono hst
        exact not_lt_of_ge (hle.trans hVlt.le)
      · have hts : t < s := lt_of_not_ge hst
        have hsub : (s - t : ℝ≥0) ≤ d := by
          rw [tsub_le_iff_right]
          calc s ≤ u := hsu
            _ = d + t := by dsimp only [u]; rw [add_comm]
        have hlt_nn : (s - t : ℝ≥0) < ⟨δ, hδpos.le⟩ := by
          refine lt_of_le_of_lt hsub ?_
          dsimp only [d]
          exact_mod_cast (show δ / 2 < δ by linarith)
        have hdist : dist s t < δ := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 hts.le))]
          rw [← NNReal.coe_sub hts.le]
          exact_mod_cast hlt_nn
        have hsball : s ∈ Metric.ball t δ := by simpa [Metric.mem_ball] using hdist
        exact not_lt_of_ge (hball hsball).le
    let Sset : Set (WithTop ℝ≥0) := (fun s : ℝ≥0 => (s : WithTop ℝ≥0)) ''
      {s | γ < pathPotential v s ω}
    have hS : debut {q : ℝ≥0 × (FellerPath S × ℝ) | q.2.2 < pathPotential v q.1 q.2.1} (ω, γ) =
        sInf Sset := rfl
    rw [hS]
    have hu_le : (u : WithTop ℝ≥0) ≤ sInf Sset := by
      by_cases hne : Sset.Nonempty
      · refine le_csInf hne ?_
        rintro x ⟨s, hs, rfl⟩
        have hsu : u ≤ s := by
          by_contra hnot
          exact hno s (le_of_not_ge hnot) hs
        exact WithTop.coe_le_coe.2 hsu
      · have hempty : Sset = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
        rw [hempty, sInf_empty]
        exact le_top
    exact (WithTop.coe_lt_coe.2 htu).trans_le hu_le

/-- [kallenberg2021], after Theorem 34.1: the Feynman-Kac transition `E_x (e^{-V_t} f(X_t))` is the
expectation of `f` at the process killed when the integrated potential exceeds an independent unit
exponential threshold. Functions on `S` are extended by `0` at `∞`, and `X` may already be killed at
its terminal time. The book also assumes that `S` is second countable; it is not needed. -/
theorem feynmanKacTransition_eq_integral_prod_expMeasure {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)}
    (hQ : IsFellerFamily T Q) {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    (hvb : ∃ C, ∀ x, v x ≤ C) {f : S → ℝ} (hf : Continuous f) (hfb : ∃ C, ∀ x, |f x| ≤ C) (t : ℝ≥0) (x : S) :
    feynmanKacTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) (fun y ↦ y.elim 0 v) t (fun y ↦ y.elim 0 f) x =
      ∫ p in {p : FellerPath S × ℝ | (t : WithTop ℝ≥0) < min (terminalTime p.1.1)
          (debut {q : ℝ≥0 × (FellerPath S × ℝ) | q.2.2 < ∫ s in Set.Iic q.1, (q.2.1.1 s).elim 0 v ∂lebesgueNNReal} p)},
        (p.1.1 t).elim 0 f ∂(Q x).prod (expMeasure 1) := by
  let F : FellerPath S × ℝ → ℝ := fun p ↦ (p.1.1 t).elim 0 f
  let A : Set (FellerPath S × ℝ) :=
    {p | (t : WithTop ℝ≥0) < min (terminalTime p.1.1)
      (debut {q : ℝ≥0 × (FellerPath S × ℝ) | q.2.2 < pathPotential v q.1 q.2.1} p)}
  let C : Set (FellerPath S × ℝ) :=
    {p | (t : WithTop ℝ≥0) < terminalTime p.1.1 ∧ pathPotential v t p.1 < p.2}
  have hprobQ : IsProbabilityMeasure (Q x) :=
    (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1.isProbabilityMeasure x
  have hprobE : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  have hprobP : IsProbabilityMeasure ((Q x).prod (expMeasure 1)) := by infer_instance
  change feynmanKacTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1)
      (fun y ↦ y.elim 0 v) t (fun y ↦ y.elim 0 f) x =
    ∫ p in A, F p ∂(Q x).prod (expMeasure 1)
  -- Measurability of the two products and the bad set where the equivalence can fail.
  have hB1 : MeasurableSet {ω : FellerPath S | (t : WithTop ℝ≥0) < terminalTime ω.1} := by
    have hset : {ω : FellerPath S | (t : WithTop ℝ≥0) < terminalTime ω.1} =
        {ω : FellerPath S | ω.1 t ≠ OnePoint.infty} := by
      ext ω
      have h := (Kallenberg.eq_infty_iff_terminalTime_le ω t).1
      constructor
      · intro ht hinf
        exact not_lt_of_ge (h.mp hinf) ht
      · intro hne
        exact not_le.mp (fun hle ↦ hne (h.mpr hle))
    rw [hset]
    exact (((measurable_pi_apply t).comp measurable_subtype_coe) (measurableSet_singleton _)).compl
  have hVt : Measurable fun ω : FellerPath S ↦ pathPotential v t ω :=
    measurable_setIntegral_elim hv t
  have hVp : Measurable fun p : FellerPath S × ℝ ↦ pathPotential v t p.1 := hVt.comp measurable_fst
  have hCmeas : MeasurableSet C := by
    dsimp only [C]
    exact (hB1.preimage measurable_fst).inter (measurableSet_lt hVp measurable_snd)
  let N : Set (FellerPath S × ℝ) := {p | p.2 ≤ 0 ∨ p.2 = pathPotential v t p.1}
  have hNmeas : MeasurableSet N := by
    dsimp only [N]
    have h1 : MeasurableSet {p : FellerPath S × ℝ | p.2 ≤ 0} :=
      (measurableSet_Iic (a := (0 : ℝ))).preimage measurable_snd
    have h2 : MeasurableSet {p : FellerPath S × ℝ | p.2 = pathPotential v t p.1} :=
      measurableSet_eq_fun measurable_snd hVp
    exact h1.union h2
  have hsection : ∀ ω : FellerPath S, expMeasure 1 (Prod.mk ω ⁻¹' N) = 0 := by
    intro ω
    have hsub : Prod.mk ω ⁻¹' N ⊆ Set.Iic (0 : ℝ) ∪ {pathPotential v t ω} := by
      intro γ hγ
      change γ ≤ 0 ∨ γ = pathPotential v t ω at hγ
      exact hγ
    refine measure_mono_null hsub ?_
    have hIic : expMeasure 1 (Set.Iic (0 : ℝ)) = 0 := by
      rw [expMeasure_one_Iic 0]
      simp
    have hsing : expMeasure 1 ({pathPotential v t ω} : Set ℝ) = 0 :=
      expMeasure_one_singleton _
    refine le_antisymm ?_ zero_le
    calc expMeasure 1 (Set.Iic (0 : ℝ) ∪ {pathPotential v t ω})
        ≤ expMeasure 1 (Set.Iic (0 : ℝ)) + expMeasure 1 ({pathPotential v t ω} : Set ℝ) :=
          measure_union_le _ _
      _ = 0 := by rw [hIic, hsing, add_zero]
  have hPnull : (Q x).prod (expMeasure 1) N = 0 :=
    Measure.measure_prod_null_of_ae_null hNmeas (ae_of_all _ hsection)
  have hNae : ∀ᵐ p ∂(Q x).prod (expMeasure 1), p ∉ N :=
    measure_eq_zero_iff_ae_notMem.mp hPnull
  have hA_ae_C : A =ᵐ[(Q x).prod (expMeasure 1)] C := by
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [hNae] with p hp
    dsimp only [N] at hp
    have hp2 : 0 < p.2 := lt_of_not_ge (fun hle : p.2 ≤ 0 ↦ hp (Or.inl hle))
    have hpne : p.2 ≠ pathPotential v t p.1 := fun h ↦ hp (Or.inr h)
    have hdebut := debut_gt_iff hv hv0 hvb t p.1 hp2 hpne
    change (t : WithTop ℝ≥0) < min (terminalTime p.1.1)
        (debut {q : ℝ≥0 × (FellerPath S × ℝ) | q.2.2 < pathPotential v q.1 q.2.1} p) ↔
      (t : WithTop ℝ≥0) < terminalTime p.1.1 ∧ pathPotential v t p.1 < p.2
    constructor
    · intro hpA
      have hmin := lt_min_iff.mp hpA
      exact ⟨hmin.1, hdebut.mp hmin.2⟩
    · rintro ⟨htζ, hVlt⟩
      exact lt_min_iff.mpr ⟨htζ, hdebut.mpr hVlt⟩
  -- Integrability of the bounded integrand on the product.
  obtain ⟨Cf, hCf⟩ := hfb
  let Mf : ℝ := max Cf 0
  have hMf0 : 0 ≤ Mf := le_max_right Cf 0
  have hFmeas : Measurable F := by
    dsimp only [F]
    exact (measurable_onePointElim hf).comp
      (((measurable_pi_apply t).comp measurable_subtype_coe).comp measurable_fst)
  have hFbound : ∀ p : FellerPath S × ℝ, |F p| ≤ Mf := by
    intro p
    dsimp only [F]
    exact abs_onePointElim_le_of_abs_le hMf0 (fun y ↦ (hCf y).trans (le_max_left Cf 0)) _
  have hCFmeas : Measurable (C.indicator F) := hFmeas.indicator hCmeas
  have hCFbound : ∀ p : FellerPath S × ℝ, ‖C.indicator F p‖ ≤ Mf := by
    intro p
    rw [Real.norm_eq_abs]
    by_cases hp : p ∈ C
    · rw [Set.indicator_of_mem hp]
      exact hFbound p
    · rw [Set.indicator_of_notMem hp, abs_zero]
      exact hMf0
  have hInt : Integrable (C.indicator F) ((Q x).prod (expMeasure 1)) :=
    Integrable.of_bound hCFmeas.aestronglyMeasurable Mf (ae_of_all _ hCFbound)
  -- Compute the inner integral in the second variable.
  have hinner : ∀ ω : FellerPath S,
      ∫ γ, C.indicator F (ω, γ) ∂(expMeasure 1) =
        if (t : WithTop ℝ≥0) < terminalTime ω.1 then
          Real.exp (-pathPotential v t ω) * (ω.1 t).elim 0 f
        else 0 := by
    intro ω
    by_cases hω : (t : WithTop ℝ≥0) < terminalTime ω.1
    · rw [ite_eq_left hω]
      have hfun : (fun γ : ℝ ↦ C.indicator F (ω, γ)) =
          (Set.Ioi (pathPotential v t ω)).indicator (fun _ : ℝ ↦ (ω.1 t).elim 0 f) := by
        funext γ
        dsimp only [C, F]
        by_cases hγ : pathPotential v t ω < γ
        · rw [Set.indicator_of_mem (show (ω, γ) ∈ {p : FellerPath S × ℝ |
              (t : WithTop ℝ≥0) < terminalTime p.1.1 ∧ pathPotential v t p.1 < p.2} from ⟨hω, hγ⟩),
            Set.indicator_of_mem (show γ ∈ Set.Ioi (pathPotential v t ω) from hγ)]
        · rw [Set.indicator_of_notMem (show (ω, γ) ∉ {p : FellerPath S × ℝ |
              (t : WithTop ℝ≥0) < terminalTime p.1.1 ∧ pathPotential v t p.1 < p.2} from
              fun hc ↦ hγ hc.2),
            Set.indicator_of_notMem (show γ ∉ Set.Ioi (pathPotential v t ω) from hγ)]
      rw [hfun, integral_indicator_const _ measurableSet_Ioi]
      have hVnn : 0 ≤ pathPotential v t ω := setIntegral_elim_nonneg hv0 t ω
      have htail : (expMeasure 1).real (Set.Ioi (pathPotential v t ω)) =
          Real.exp (-pathPotential v t ω) := by
        rw [measureReal_def, expMeasure_one_Ioi hVnn, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      rw [htail, smul_eq_mul]
    · rw [ite_eq_right hω]
      have hfun : (fun γ : ℝ ↦ C.indicator F (ω, γ)) = fun _ ↦ (0 : ℝ) := by
        funext γ
        dsimp only [C, F]
        rw [Set.indicator_of_notMem (show (ω, γ) ∉ {p : FellerPath S × ℝ |
          (t : WithTop ℝ≥0) < terminalTime p.1.1 ∧ pathPotential v t p.1 < p.2} from
          fun hc ↦ hω hc.1)]
      rw [hfun]
      simp
  have houter : ∫ ω, ∫ γ, C.indicator F (ω, γ) ∂(expMeasure 1) ∂(Q x) =
      ∫ ω, {ω : FellerPath S | (t : WithTop ℝ≥0) < terminalTime ω.1}.indicator
        (fun ω ↦ Real.exp (-pathPotential v t ω) * (ω.1 t).elim 0 f) ω ∂(Q x) := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    rw [hinner ω]
    by_cases hω : (t : WithTop ℝ≥0) < terminalTime ω.1
    · rw [ite_eq_left hω,
        Set.indicator_of_mem (show ω ∈ {ω : FellerPath S | (t : WithTop ℝ≥0) < terminalTime ω.1} from hω)]
    · rw [ite_eq_right hω,
        Set.indicator_of_notMem (show ω ∉ {ω : FellerPath S | (t : WithTop ℝ≥0) < terminalTime ω.1} from hω)]
  have hRHS : ∫ p in A, F p ∂(Q x).prod (expMeasure 1) =
      ∫ ω in {ω : FellerPath S | (t : WithTop ℝ≥0) < terminalTime ω.1},
        Real.exp (-pathPotential v t ω) * (ω.1 t).elim 0 f ∂(Q x) := by
    calc
      ∫ p in A, F p ∂(Q x).prod (expMeasure 1)
          = ∫ p in C, F p ∂(Q x).prod (expMeasure 1) := setIntegral_congr_set hA_ae_C
      _ = ∫ p, C.indicator F p ∂(Q x).prod (expMeasure 1) := (integral_indicator hCmeas).symm
      _ = ∫ ω, ∫ γ, C.indicator F (ω, γ) ∂(expMeasure 1) ∂(Q x) := integral_prod _ hInt
      _ = ∫ ω, {ω : FellerPath S | (t : WithTop ℝ≥0) < terminalTime ω.1}.indicator
            (fun ω ↦ Real.exp (-pathPotential v t ω) * (ω.1 t).elim 0 f) ω ∂(Q x) := houter
      _ = ∫ ω in {ω : FellerPath S | (t : WithTop ℝ≥0) < terminalTime ω.1},
            Real.exp (-pathPotential v t ω) * (ω.1 t).elim 0 f ∂(Q x) :=
          integral_indicator hB1
  have hLHS : feynmanKacTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1)
      (fun y ↦ y.elim 0 v) t (fun y ↦ y.elim 0 f) x =
      ∫ ω in {ω : FellerPath S | (t : WithTop ℝ≥0) < terminalTime ω.1},
        Real.exp (-pathPotential v t ω) * (ω.1 t).elim 0 f ∂(Q x) := by
    simp only [feynmanKacTransition, pathPotential]
  rw [hLHS, hRHS]

end Kallenberg.Internal.PotentialTheory
