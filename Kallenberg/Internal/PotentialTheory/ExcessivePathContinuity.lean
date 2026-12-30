/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Kallenberg.Internal.PotentialTheory.ExcessiveSuperharmonicity
public import Kallenberg.Internal.PotentialTheory.BrownianTimeReversal
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LeftRight

/-! # Auxiliary results: Excessive functions are continuous along Brownian paths

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.SuperharmonicFunctions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The positive-time transitions of an excessive function converge to it along the reciprocal
positive integers. -/
private lemma tendsto_killedTransition_oneDiv
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    Tendsto (fun n : ℕ ↦ killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D)
      (1 / ((n + 1 : ℕ) : ℝ≥0)) f x) atTop (𝓝 (f x)) := by
  have ha0 : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ≥0)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have ha : Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ≥0)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ha0, Eventually.of_forall fun n ↦ by
      show 0 < 1 / ((n + 1 : ℕ) : ℝ≥0)
      positivity⟩
  exact (hf.tendsto x hx).comp ha

/-- The reciprocal-positive-integer transitions of an excessive function increase with the index. -/
private lemma monotone_killedTransition_oneDiv (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    Monotone (fun n : ℕ ↦ killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D)
      (1 / ((n + 1 : ℕ) : ℝ≥0)) f x) := by
  intro m n hmn
  apply antitone_killedTransitionENNReal_of_isExcessiveOn hQ hD hf hx
  gcongr

/-- Meyer’s increasing-supermartingale limit gives right-continuity before killing for every bounded
natural truncation of an excessive function. -/
private lemma ae_isRightContinuous_killed_inf_const (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D) (k : ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : μ Dᶜ = 0) :
    ∀ᵐ ω ∂μ.bind Q, IsRightContinuous fun t : ℝ≥0 ↦
      if (t : WithTop ℝ≥0) < domainExitTime D ω then
        D.indicator (fun x ↦ f x ⊓ (k : ℝ≥0∞)) (ω.1 t) else 0 := by
  let _ : IsMarkovKernel Q := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  let φ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := D.indicator (fun x ↦ f x ⊓ (k : ℝ≥0∞))
  let g : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n ↦ D.indicator
    (killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D)
      (1 / ((n + 1 : ℕ) : ℝ≥0)) (fun z ↦ (φ z).toReal))
  let P : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))) := μ.bind Q
  let X : ℕ → ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ := fun n t ω ↦
    if (t : WithTop ℝ≥0) < domainExitTime D ω then g n (ω.1 t) else 0
  have htrunc : IsExcessiveOn Q (fun x ↦ f x ⊓ (k : ℝ≥0∞)) D :=
    isExcessiveOn_inf_const hQ hD hf (k : ℝ≥0∞)
  have hφexc : IsExcessiveOn Q φ D := by
    apply (isExcessiveOn_congr_of_eqOn hQ hD (f := φ)
      (g := fun x ↦ f x ⊓ (k : ℝ≥0∞)) ?_).2 htrunc
    intro x hx
    exact Set.indicator_of_mem hx _
  have hφmeas : Measurable φ := measurable_indicator_of_measurable_domRestrict hD.measurableSet htrunc.measurable
  have hφle (x) : φ x ≤ (k : ℝ≥0∞) := by
    by_cases hx : x ∈ D
    · simp only [φ, Set.indicator_of_mem hx]
      exact inf_le_right
    · simp only [φ, Set.indicator_of_notMem hx]
      exact zero_le
  have hφtop (x) : φ x ≠ ∞ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top k) (hφle x)
  have hrmeas : Measurable (fun z ↦ (φ z).toReal) := hφmeas.ennreal_toReal
  have hr0 (z) : 0 ≤ (φ z).toReal := ENNReal.toReal_nonneg
  have hrle (z) : (φ z).toReal ≤ (k : ℝ) := by
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top k) (hφle z)
  have hofreal (z) : ENNReal.ofReal (φ z).toReal = φ z := ENNReal.ofReal_toReal (hφtop z)
  have hgtrans (n : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
      ENNReal.ofReal (g n x) = killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D)
        (1 / ((n + 1 : ℕ) : ℝ≥0)) φ x := by
    calc
      ENNReal.ofReal (g n x) = ENNReal.ofReal
          (killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D)
            (1 / ((n + 1 : ℕ) : ℝ≥0)) (fun z ↦ (φ z).toReal) x) := by
        simp only [g, Set.indicator_of_mem hx]
      _ = killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D)
          (1 / ((n + 1 : ℕ) : ℝ≥0)) (fun z ↦ ENNReal.ofReal (φ z).toReal) x :=
        ofReal_killedTransition_eq Q (fun t ↦ Internal.LocalTime.measurable_continuousPath_eval t)
          (domainExitTime D) _ hrmeas hr0 ⟨(k : ℝ), hrle⟩ x
      _ = killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D)
          (1 / ((n + 1 : ℕ) : ℝ≥0)) φ x := by
        congr 1
        funext z
        exact hofreal z
  have hg0 (n : ℕ) (x) : 0 ≤ g n x := by
    by_cases hx : x ∈ D
    · simp only [g, Set.indicator_of_mem hx]
      exact killedTransition_nonneg _ hr0 x
    · simp only [g, Set.indicator_of_notMem hx]
      exact le_rfl
  have hgle (n : ℕ) (x) : g n x ≤ (k : ℝ) := by
    by_cases hx : x ∈ D
    · simp only [g, Set.indicator_of_mem hx]
      exact killedTransition_le_const hQ _ hrmeas hr0 hrle x
    · simp only [g, Set.indicator_of_notMem hx]
      positivity
  have hgcont (n : ℕ) : ContinuousOn (g n) D := by
    apply ContinuousOn.congr
      (continuousOn_killedTransition hQ hD (t := 1 / ((n + 1 : ℕ) : ℝ≥0)) (by positivity)
        hrmeas ⟨(k : ℝ), fun x ↦ by rw [abs_of_nonneg (hr0 x)]; exact hrle x⟩)
    intro x hx
    simp only [g, Set.indicator_of_mem hx]
  have hgmeas (n : ℕ) : Measurable (g n) :=
    measurable_of_continuousOn_of_eq_zero_off hD (hgcont n) fun x hx ↦ by
      simp only [g, Set.indicator_of_notMem hx]
  have hgmono (n : ℕ) (x) : g n x ≤ g (n + 1) x := by
    by_cases hx : x ∈ D
    · have H : ENNReal.ofReal (g n x) ≤ ENNReal.ofReal (g (n + 1) x) := by
        rw [hgtrans n hx, hgtrans (n + 1) hx]
        exact monotone_killedTransition_oneDiv hQ hD hφexc hx (Nat.le_succ n)
      exact (ENNReal.ofReal_le_ofReal_iff (hg0 (n + 1) x)).mp H
    · simp only [g, Set.indicator_of_notMem hx]
      exact le_rfl
  have hle (n : ℕ) (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ D) :
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
        (fun z ↦ ENNReal.ofReal (g n z)) y ≤ ENNReal.ofReal (g n y) := by
    rw [killedTransitionENNReal_indicator_eq_of_mem hQ hD _ hy t]
    have heq : D.indicator (fun z ↦ ENNReal.ofReal (g n z)) = D.indicator
        (killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D)
          (1 / ((n + 1 : ℕ) : ℝ≥0)) φ) := by
      funext z
      by_cases hz : z ∈ D
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, hgtrans n hz]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
    rw [heq, ← killedTransitionENNReal_indicator_eq_of_mem hQ hD _ hy t,
      ← killedTransitionENNReal_add hQ hD t (1 / ((n + 1 : ℕ) : ℝ≥0)) hφmeas y, hgtrans n hy]
    exact antitone_killedTransitionENNReal_of_isExcessiveOn hQ hD hφexc hy
      (self_le_add_left _ t)
  have hSM (n : ℕ) : Supermartingale (X n) (Filtration.pathRightCont Continuous) P ∧
      ∀ᵐ ω ∂P, IsRightContinuous (X n · ω) := by
    exact isSupermartingale_killedComp hQ hD (hg0 n)
      ⟨(k : ℝ), fun x ↦ by rw [abs_of_nonneg (hg0 n x)]; exact hgle n x⟩
      (hgcont n) (fun x hx ↦ by simp only [g, Set.indicator_of_notMem hx]) (hle n) hμ
  let _ : IsProbabilityMeasure P := by
    constructor
    simp only [P]
    rw [Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
    simp only [measure_univ, lintegral_const, mul_one]
  have hmono : ∀ n t, X n t ≤ᵐ[P] X (n + 1) t := by
    intro n t
    exact Eventually.of_forall fun ω ↦ by
      dsimp only [X]
      split_ifs
      · exact hgmono n (ω.1 t)
      · exact le_rfl
  have hbdd : BddAbove (Set.range fun n ↦ ∫ ω, X n 0 ω ∂P) := by
    refine ⟨(k : ℝ), ?_⟩
    rintro _ ⟨n, rfl⟩
    simpa using integral_mono_ae ((hSM n).1.integrable 0) (integrable_const (k : ℝ))
      (Eventually.of_forall fun ω ↦ by
        dsimp only [X]
        split_ifs
        · exact hgle n _
        · positivity)
  obtain ⟨hfin, hrc, -⟩ := supermartingale_iSup_of_monotone (P := P)
    (fun n ↦ (hSM n).1) (fun n ↦ (hSM n).2) hmono hbdd
  have hstart : ∀ᵐ ω ∂P, ω.1 0 ∈ D := by
    have hbad : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ω.1 0 ∉ D} :=
      hD.measurableSet.compl.preimage (Internal.LocalTime.measurable_continuousPath_eval 0)
    simp only [P]
    rw [ae_iff, Measure.bind_apply hbad Q.aemeasurable,
      lintegral_eq_zero_iff (Q.measurable_coe hbad)]
    have hxD : ∀ᵐ x ∂μ, x ∈ D := by
      rw [ae_iff]
      exact hμ
    filter_upwards [hxD] with x hx
    apply ae_iff.1
    filter_upwards [(Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x] with ω hω
    rw [hω]
    exact hx
  have hzero (t : ℝ≥0) (ω) : (0 : EReal) ≤ ⨆ n, (X n t ω : EReal) := by
    exact le_iSup_of_le 0 (by
      dsimp only [X]
      split_ifs
      · exact_mod_cast hg0 0 (ω.1 t)
      · exact le_rfl)
  have hbot (t : ℝ≥0) (ω) : (⨆ n, (X n t ω : EReal)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) (hzero t ω)
  have hrcReal : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ (⨆ n, (X n t ω : EReal)).toReal := by
    filter_upwards [hfin, hrc] with ω hfinω hrcω
    intro t
    exact (EReal.tendsto_toReal (ne_of_lt (hfinω t)) (hbot t ω)).comp (hrcω t)
  filter_upwards [hfin, hrcReal, hstart] with ω hfinω hrcω hω0
  have hAeq (t : ℝ≥0) : (⨆ n, (X n t ω : EReal)) =
      if (t : WithTop ℝ≥0) < domainExitTime D ω then (φ (ω.1 t) : EReal) else 0 := by
    split_ifs with ht
    · have hmem : ω.1 t ∈ D := by
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht0 | ht0
        · rwa [← ht0]
        · exact domainExitTime_mem_of_lt ω ht0 ht
      apply iSup_eq_of_forall_le_of_tendsto (F := atTop)
      · intro n
        dsimp only [X]
        rw [ite_eq_left ht]
        have H : ENNReal.ofReal (g n (ω.1 t)) ≤ φ (ω.1 t) := by
          rw [hgtrans n hmem]
          exact hφexc.le _ _ hmem
        have H' : ((ENNReal.ofReal (g n (ω.1 t)) : ℝ≥0∞) : EReal) ≤ (φ (ω.1 t) : EReal) := by
          exact_mod_cast H
        simpa only [EReal.coe_ennreal_ofReal, max_eq_left (hg0 n _)] using H'
      · have H := EReal.tendsto_coe_ennreal.2 (tendsto_killedTransition_oneDiv hφexc hmem)
        apply H.congr'
        filter_upwards [] with n
        dsimp only [X]
        rw [ite_eq_left ht, ← hgtrans n hmem, EReal.coe_ennreal_ofReal, max_eq_left (hg0 n _)]
    · simp only [X, ite_eq_right ht, EReal.coe_zero, iSup_const]
  have hval (t : ℝ≥0) : ENNReal.ofReal (⨆ n, (X n t ω : EReal)).toReal =
      if (t : WithTop ℝ≥0) < domainExitTime D ω then φ (ω.1 t) else 0 := by
    split_ifs with ht
    · rw [hAeq t, ite_eq_left ht, EReal.toReal_coe_ennreal, ENNReal.ofReal_toReal (hφtop _)]
    · rw [hAeq t, ite_eq_right ht]
      simp
  have hcont : IsRightContinuous fun t ↦ ENNReal.ofReal (⨆ n, (X n t ω : EReal)).toReal := by
    intro t
    exact (ENNReal.continuous_ofReal.tendsto _).comp (hrcω t)
  have heq : (fun (t : ℝ≥0) ↦ ENNReal.ofReal (⨆ n, (X n t ω : EReal)).toReal) = fun (t : ℝ≥0) ↦
      if (t : WithTop ℝ≥0) < domainExitTime D ω then φ (ω.1 t) else 0 := funext hval
  rw [heq] at hcont
  exact hcont

/-- Restricting to an event of the time-`q` path filtration and then shifting gives the Brownian
mixture of the position law on that event. -/
private lemma map_restrict_shift_eq_bind (hQ : IsBrownianFamily Q)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (q : ℝ≥0)
    {F : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hF : MeasurableSet[Filtration.pathRightCont Continuous q] F) :
    ((ν.bind Q).restrict F).map (fun ω ↦ ω.shift q) =
      (((ν.bind Q).restrict F).map (fun ω ↦ ω.1 q)).bind Q := by
  let P : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))) := ν.bind Q
  have hT := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have hshift : Measurable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.shift q) :=
    Internal.LocalTime.measurable_continuousPath_shift measurable_const
  have hev : Measurable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 q) :=
    Internal.LocalTime.measurable_continuousPath_eval q
  have hFm : MeasurableSet F := (Filtration.pathRightCont Continuous).le q F hF
  ext N hN
  calc
    ((ν.bind Q).restrict F).map (fun ω ↦ ω.shift q) N =
        ∫⁻ x, Q x ((fun ω ↦ ω.shift q) ⁻¹' N ∩ F) ∂ν := by
      rw [Measure.map_apply hshift hN, Measure.restrict_apply (hshift hN),
        Measure.bind_apply ((hshift hN).inter hFm) Q.aemeasurable]
    _ = ∫⁻ x, (∫⁻ ω in F, Q (ω.1 q) N ∂Q x) ∂ν := by
      apply lintegral_congr
      intro x
      have h := hT.setLIntegral_shift_const x q hF (measurable_one.indicator hN)
      simp only [lintegral_indicator_one hN] at h
      calc
        Q x ((fun ω ↦ ω.shift q) ⁻¹' N ∩ F) =
            ∫⁻ ω, ((fun ω ↦ ω.shift q) ⁻¹' N).indicator 1 ω ∂(Q x).restrict F := by
          rw [← Measure.restrict_apply (hshift hN), lintegral_indicator_one (hshift hN)]
        _ = ∫⁻ ω in F, N.indicator 1 (ω.shift q) ∂Q x := by
          apply lintegral_congr
          intro ω
          by_cases hω : ω.shift q ∈ N <;> simp [Set.indicator, hω]
        _ = _ := h
    _ = ∫⁻ ω in F, Q (ω.1 q) N ∂P := by
      symm
      simp_rw [← lintegral_indicator hFm]
      simp only [P]
      apply Measure.lintegral_bind Q.aemeasurable
      exact ((Q.measurable_coe hN).comp hev).indicator hFm |>.aemeasurable
    _ = (((ν.bind Q).restrict F).map (fun ω ↦ ω.1 q)).bind Q N := by
      rw [Measure.bind_apply hN Q.aemeasurable,
        lintegral_map (Q.measurable_coe hN) hev]

/-- A property valid under every Brownian initial probability supported on `D` transfers to the
shifted path whenever the path is in `D` at the shift time. -/
private lemma ae_shift_of_forall_probability (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {p : ContinuousPath (EuclideanSpace ℝ (Fin d)) → Prop}
    (hp : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
      ρ Dᶜ = 0 → ∀ᵐ ω ∂ρ.bind Q, p ω)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] (q : ℝ≥0) :
    ∀ᵐ ω ∂ν.bind Q, ω.1 q ∈ D → p (ω.shift q) := by
  let _ : IsMarkovKernel Q := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  let P : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))) := ν.bind Q
  let _ : IsProbabilityMeasure P := by
    constructor
    simp only [P]
    rw [Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
    simp only [measure_univ, lintegral_const, mul_one]
  let F : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) := {ω | ω.1 q ∈ D}
  let R : Measure (EuclideanSpace ℝ (Fin d)) := (P.map fun ω ↦ ω.1 q).restrict D
  have hF : MeasurableSet[Filtration.pathRightCont Continuous q] F :=
    hD.measurableSet.preimage (Internal.LocalTime.adapted_pathRightCont q)
  have hstate : ((ν.bind Q).restrict F).map (fun ω ↦ ω.1 q) = R := by
    simp only [R, P, F]
    rw [Measure.restrict_map (Internal.LocalTime.measurable_continuousPath_eval q) hD.measurableSet]
    rfl
  have hmap : ((ν.bind Q).restrict F).map (fun ω ↦ ω.shift q) = R.bind Q := by
    rw [map_restrict_shift_eq_bind hQ ν q hF, hstate]
  have hpR : ∀ᵐ ω ∂R.bind Q, p ω := by
    by_cases ha : (P.map fun ω ↦ ω.1 q) D = 0
    · have hR0 : R = 0 := by
        exact Measure.restrict_eq_zero.2 ha
      simp [hR0]
    · let a : ℝ≥0∞ := (P.map fun ω ↦ ω.1 q) D
      let ρ : Measure (EuclideanSpace ℝ (Fin d)) := a⁻¹ • R
      have ha_top : a ≠ ∞ := measure_ne_top _ _
      let _ : IsProbabilityMeasure ρ := by
        constructor
        simp only [ρ, R, a, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
        exact ENNReal.inv_mul_cancel ha ha_top
      have hρD : ρ Dᶜ = 0 := by
        simp [ρ, R, Measure.restrict_apply hD.measurableSet.compl]
      have hscale : R.bind Q = a • ρ.bind Q := by
        simp only [ρ]
        rw [Measure.bind_smul _ _ Q.aemeasurable, smul_smul,
          ENNReal.mul_inv_cancel ha ha_top, one_smul]
      rw [hscale]
      exact Measure.ae_smul_measure (hp ρ hρD) a
  have hmapae : ∀ᵐ ω ∂((ν.bind Q).restrict F).map (fun ω ↦ ω.shift q), p ω := by
    rwa [hmap]
  exact ae_imp_of_ae_restrict (ae_of_ae_map
    (Internal.LocalTime.measurable_continuousPath_shift measurable_const).aemeasurable hmapae)

/-- Right-continuity before killing transports from a shifted path to the original path at the end
of a segment on which the path stays in `D`. -/
private lemma continuousWithinAt_of_shift_killed (hD : IsOpen D)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))}
    {q t : ℝ≥0} (hqt : q ≤ t) (hseg : ∀ r ∈ Set.Icc q t, ω.1 r ∈ D)
    (hrc : ContinuousWithinAt
      (fun u : ℝ≥0 ↦ if (u : WithTop ℝ≥0) < domainExitTime D (ω.shift q) then
        φ ((ω.shift q).1 u) else 0) (Set.Ioi (t - q)) (t - q)) :
    ContinuousWithinAt (fun s : ℝ≥0 ↦ φ (ω.1 s)) (Set.Ioi t) t := by
  have htD : ω.1 t ∈ D := hseg t ⟨hqt, le_rfl⟩
  have huExit : ((t - q : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D (ω.shift q) := by
    have hshift : ∀ v : ℝ≥0, v ≤ t - q → (ω.shift q).1 v ∈ D := fun v hv ↦
      hseg (v + q) ⟨self_le_add_left q v, (add_le_add_left hv q).trans_eq (tsub_add_cancel_of_le hqt)⟩
    exact (lt_domainExitTime_iff hD (hshift 0 bot_le) (t - q)).2 hshift
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hD (ω.1 t) htD
  obtain ⟨δ, hδ, hδcont⟩ := Metric.continuousAt_iff.1 (ω.2.continuousAt (x := t)) ε hε
  let δ' : ℝ≥0 := ⟨δ, hδ.le⟩
  have hδ' : 0 < δ' := by exact_mod_cast hδ
  have hIoo : Set.Ioo t (t + δ') ∈ 𝓝[>] t := by
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨Set.Iio (t + δ'), (isOpen_Iio' (t + δ')).mem_nhds (lt_add_of_pos_right t hδ'),
      fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have heq : (fun s : ℝ≥0 ↦ if ((s - q : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D (ω.shift q) then
      φ ((ω.shift q).1 (s - q)) else 0) =ᶠ[𝓝[>] t] fun s ↦ φ (ω.1 s) := by
    filter_upwards [hIoo] with s hs
    have hsq : q ≤ s := hqt.trans hs.1.le
    have hAll : ∀ r ∈ Set.Icc q s, ω.1 r ∈ D := by
      intro r hr
      by_cases hrt : r ≤ t
      · exact hseg r ⟨hr.1, hrt⟩
      · have htr : t < r := lt_of_not_ge hrt
        have hdist : dist r t < δ := by
          rw [NNReal.dist_eq, abs_of_nonneg (by
            have : (t : ℝ) ≤ (r : ℝ) := by exact_mod_cast htr.le
            linarith)]
          have hrδ : r < t + δ' := lt_of_le_of_lt hr.2 hs.2
          have hr' : (r : ℝ) < (t : ℝ) + (δ' : ℝ) := by exact_mod_cast hrδ
          have hδcast : (δ' : ℝ) = δ := rfl
          linarith
        exact hεD (hδcont hdist)
    have hsExit : ((s - q : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D (ω.shift q) := by
      have hshift : ∀ v : ℝ≥0, v ≤ s - q → (ω.shift q).1 v ∈ D := fun v hv ↦
        hAll (v + q) ⟨self_le_add_left q v,
          (add_le_add_left hv q).trans_eq (tsub_add_cancel_of_le hsq)⟩
      exact (lt_domainExitTime_iff hD (hshift 0 bot_le) (s - q)).2 hshift
    rw [ite_eq_left hsExit]
    change φ (ω.1 ((s - q) + q)) = φ (ω.1 s)
    rw [tsub_add_cancel_of_le hsq]
  have hsub : Tendsto (fun s : ℝ≥0 ↦ s - q) (𝓝[>] t) (𝓝[>] (t - q)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_sub_right q).tendsto t).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun s hs ↦ tsub_lt_tsub_right_of_le hqt hs
  have hcomp := Filter.Tendsto.comp hrc hsub
  simp only [Function.comp_def] at hcomp
  rw [ite_eq_left huExit] at hcomp
  have hvalue : (ω.shift q).1 (t - q) = ω.1 t := by
    change ω.1 ((t - q) + q) = ω.1 t
    rw [tsub_add_cancel_of_le hqt]
  rw [hvalue] at hcomp
  exact hcomp.congr' heq

/-- A path visiting an open set at time `t` has a rational-time segment ending at `t` on which it
stays in that set. -/
private lemma exists_rat_segment_of_mem (hD : IsOpen D)
    {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))} {t : ℝ≥0} (ht : ω.1 t ∈ D) :
    ∃ q : ℚ≥0, (q : ℝ≥0) ≤ t ∧ ∀ r ∈ Set.Icc (q : ℝ≥0) t, ω.1 r ∈ D := by
  let B : Set ℝ≥0 := {s | s ≤ t ∧ ω.1 s ∉ D}
  have hBclosed : IsClosed B := by
    exact isClosed_Iic.inter (hD.isClosed_compl.preimage ω.2)
  have hBbdd : BddAbove B := ⟨t, fun _ hs ↦ hs.1⟩
  by_cases hBne : B.Nonempty
  · let a : ℝ≥0 := sSup B
    have ha : a ∈ B := hBclosed.csSup_mem hBne hBbdd
    have hat : a < t := by
      refine lt_of_le_of_ne ha.1 ?_
      intro h
      rw [h] at ha
      exact ha.2 ht
    obtain ⟨q, hq0, hqa, hqt⟩ := (NNReal.lt_iff_exists_rat_btwn a t).1 hat
    lift q to ℚ≥0 using hq0
    have hq : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
      ext
      have h3 : ((q : ℝ≥0) : ℝ) = (q : ℝ) := map_nnratCast NNReal.toRealHom q
      rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 q.coe_nonneg), h3]
      simp
    rw [hq] at hqa hqt
    refine ⟨q, hqt.le, fun r hr ↦ ?_⟩
    by_contra hbad
    have hra : r ≤ a := le_csSup hBbdd ⟨hr.2, hbad⟩
    exact (not_le_of_gt (hqa.trans_le hr.1)) hra
  · refine ⟨0, by simp, fun r hr ↦ ?_⟩
    by_contra hbad
    exact hBne ⟨r, hr.2, hbad⟩

/-- Under every initial probability, a bounded natural truncation of an excessive function is almost
surely right-continuous at every time at which the path is in `D`. -/
private lemma ae_rightContinuous_of_isExcessiveOn_inf_const (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D) (k : ℕ)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂ν.bind Q, ∀ t : ℝ≥0, ω.1 t ∈ D → ContinuousWithinAt
      (fun s : ℝ≥0 ↦ D.indicator (fun x ↦ f x ⊓ (k : ℝ≥0∞)) (ω.1 s)) (Set.Ioi t) t := by
  have hp : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
      ρ Dᶜ = 0 → ∀ᵐ ω ∂ρ.bind Q, IsRightContinuous fun t : ℝ≥0 ↦
        if (t : WithTop ℝ≥0) < domainExitTime D ω then
          D.indicator (fun x ↦ f x ⊓ (k : ℝ≥0∞)) (ω.1 t) else 0 := by
    intro ρ _ hρ
    exact ae_isRightContinuous_killed_inf_const hQ hD hf k hρ
  have hshift : ∀ᵐ ω ∂ν.bind Q, ∀ q : ℚ≥0, ω.1 (q : ℝ≥0) ∈ D →
      IsRightContinuous (fun u : ℝ≥0 ↦ if (u : WithTop ℝ≥0) < domainExitTime D (ω.shift (q : ℝ≥0)) then
        D.indicator (fun x ↦ f x ⊓ (k : ℝ≥0∞)) ((ω.shift (q : ℝ≥0)).1 u) else 0) :=
    ae_all_iff.2 fun q ↦ ae_shift_of_forall_probability hQ hD hp (q : ℝ≥0)
  filter_upwards [hshift] with ω hω
  intro t ht
  obtain ⟨q, hqt, hseg⟩ := exists_rat_segment_of_mem hD ht
  have hrc := hω q (hseg (q : ℝ≥0) ⟨le_rfl, hqt⟩)
  exact continuousWithinAt_of_shift_killed hD hqt hseg (hrc (t - (q : ℝ≥0)))

/-- Right-continuity at visits to `D` also holds under the Lebesgue initial mixture. -/
private lemma ae_rightContinuous_inf_const_volume (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D) (k : ℕ) :
    ∀ᵐ ω ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q,
      ∀ t : ℝ≥0, ω.1 t ∈ D → ContinuousWithinAt
        (fun s : ℝ≥0 ↦ D.indicator (fun x ↦ f x ⊓ (k : ℝ≥0∞)) (ω.1 s)) (Set.Ioi t) t := by
  let γ : Measure (EuclideanSpace ℝ (Fin d)) := (Q 0).map (fun ω ↦ ω.1 1)
  let _ : IsMarkovKernel Q := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  let _ : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff
      (Internal.LocalTime.measurable_continuousPath_eval 1).aemeasurable).2 inferInstance
  let _ : IsProbabilityMeasure (γ.bind Q) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ Q.aemeasurable]
    simp only [measure_univ, lintegral_const, mul_one]
  have hmap : γ = volume.withDensity (brownianDensity d 1) := by
    simpa only [γ, sub_zero] using
      (Internal.LocalTime.map_eq_withDensity_brownianDensity_of_isBrownianVec (hQ 0) zero_lt_one)
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))) ≪ γ := by
    rw [hmap]
    exact withDensity_absolutelyContinuous'
      (Internal.LocalTime.measurable_brownianDensity_right d 1).aemeasurable
      (ae_of_all _ fun z ↦ (brownianDensity_pos zero_lt_one z).ne')
  exact (Measure.AbsolutelyContinuous.comp_right hvol Q).ae_le
    (ae_rightContinuous_of_isExcessiveOn_inf_const hQ hD hf k (ν := γ))

/-- Right-continuity of a reversed path becomes left-continuity of the original path. -/
private lemma continuousWithinAt_left_of_reverse {φ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))} {c t : ℝ≥0} (htc : t ≤ c)
    (hrc : ContinuousWithinAt (fun u : ℝ≥0 ↦ φ ((reversePath c ω).1 u))
      (Set.Ioi (c - t)) (c - t)) :
    ContinuousWithinAt (fun s : ℝ≥0 ↦ φ (ω.1 s)) (Set.Iio t) t := by
  have hsub : Tendsto (fun s : ℝ≥0 ↦ c - s) (𝓝[<] t) (𝓝[>] (c - t)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (by fun_prop : Continuous (fun s : ℝ≥0 ↦ c - s)).continuousAt.mono_left
        nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun s hs ↦
        show c - t < c - s from tsub_lt_tsub_left_of_le
          htc (Set.mem_Iio.mp hs)
  have heq : (fun s : ℝ≥0 ↦ φ ((reversePath c ω).1 (c - s))) =ᶠ[𝓝[<] t]
      fun s ↦ φ (ω.1 s) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [reversePath_apply_of_le c ω (s := c - s) tsub_le_self,
      tsub_tsub_cancel_of_le ((Set.mem_Iio.mp hs).le.trans htc)]
  have hcomp := Filter.Tendsto.comp hrc hsub
  simp only [Function.comp_def] at hcomp
  rw [reversePath_apply_of_le c ω (s := c - t) tsub_le_self,
    tsub_tsub_cancel_of_le htc] at hcomp
  exact hcomp.congr' heq

/-- Under the Lebesgue initial mixture, a bounded natural truncation of an excessive function is
almost surely continuous at every positive time at which the path is in `D`. -/
private lemma ae_continuousAt_inf_const_volume (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D) (k : ℕ) :
    ∀ᵐ ω ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q,
      ∀ t : ℝ≥0, 0 < t → ω.1 t ∈ D → ContinuousAt
        (fun s : ℝ≥0 ↦ D.indicator (fun x ↦ f x ⊓ (k : ℝ≥0∞)) (ω.1 s)) t := by
  have hright := ae_rightContinuous_inf_const_volume hQ hD hf k
  have hrev : ∀ᵐ ω ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q,
      ∀ c : ℕ, ∀ u : ℝ≥0, (reversePath (c : ℝ≥0) ω).1 u ∈ D → ContinuousWithinAt
        (fun s : ℝ≥0 ↦ D.indicator (fun x ↦ f x ⊓ (k : ℝ≥0∞))
          ((reversePath (c : ℝ≥0) ω).1 s)) (Set.Ioi u) u := by
    exact ae_all_iff.2 fun c ↦ ae_reversePath hQ (c : ℝ≥0) hright
  filter_upwards [hright, hrev] with ω hω hωrev
  intro t _ htD
  obtain ⟨c, htc⟩ := exists_nat_ge t
  refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, hω t htD⟩
  apply continuousWithinAt_left_of_reverse htc
  apply hωrev c (c - t)
  rw [reversePath_apply_of_le (c : ℝ≥0) ω (s := (c : ℝ≥0) - t) tsub_le_self,
    tsub_tsub_cancel_of_le htc]
  exact htD

/-- Continuity at a positive shifted time gives continuity of the original path at the
corresponding later time. -/
private lemma continuousAt_of_shift {φ : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {ω : ContinuousPath (EuclideanSpace ℝ (Fin d))} {h t : ℝ≥0} (hht : h < t)
    (hcont : ContinuousAt (fun u : ℝ≥0 ↦ φ ((ω.shift h).1 u)) (t - h)) :
    ContinuousAt (fun s : ℝ≥0 ↦ φ (ω.1 s)) t := by
  have hsub : Tendsto (fun s : ℝ≥0 ↦ s - h) (𝓝 t) (𝓝 (t - h)) :=
    (continuous_sub_right h).continuousAt
  have hcomp := Filter.Tendsto.comp hcont hsub
  simp only [Function.comp_def] at hcomp
  apply ContinuousAt.congr_of_eventuallyEq hcomp
  filter_upwards [isOpen_Ioi.mem_nhds hht] with s hs
  change φ (ω.1 s) = φ (ω.1 ((s - h) + h))
  rw [show s - h + h = s by exact tsub_add_cancel_of_le hs.le]

/-- The position law at a positive time under any Brownian initial mixture is absolutely continuous
with respect to volume. -/
private lemma map_eval_bind_absolutelyContinuous_volume (hQ : IsBrownianFamily Q)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {h : ℝ≥0} (hh : 0 < h) :
    (μ.bind Q).map (fun ω ↦ ω.1 h) ≪ volume := by
  have hev : Measurable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 h) :=
    Internal.LocalTime.measurable_continuousPath_eval h
  refine Measure.AbsolutelyContinuous.mk fun A hA hvol ↦ ?_
  rw [Measure.map_apply hev hA, Measure.bind_apply (hev hA) Q.aemeasurable,
    lintegral_eq_zero_iff (Q.measurable_coe (hev hA))]
  exact ae_of_all _ fun x ↦ by
    have hx := Internal.LocalTime.map_eval_absolutelyContinuous_volume hQ x hh hvol
    rwa [Measure.map_apply hev hA] at hx

/-- The shifted law at a positive time is absolutely continuous with respect to the Lebesgue
Brownian mixture. -/
private lemma map_shift_bind_absolutelyContinuous_volume_bind (hQ : IsBrownianFamily Q)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) {h : ℝ≥0} (hh : 0 < h) :
    (μ.bind Q).map (fun ω ↦ ω.shift h) ≪
      (volume : Measure (EuclideanSpace ℝ (Fin d))).bind Q := by
  have hmap : (μ.bind Q).map (fun ω ↦ ω.shift h) =
      ((μ.bind Q).map (fun ω ↦ ω.1 h)).bind Q := by
    have H := map_restrict_shift_eq_bind hQ μ h (F := Set.univ) MeasurableSet.univ
    simpa only [Measure.restrict_univ] using H
  rw [hmap]
  exact Measure.AbsolutelyContinuous.comp_right (map_eval_bind_absolutelyContinuous_volume hQ μ hh) Q

/-- Under a supported initial probability, the Brownian path starts in `D` almost surely. -/
private lemma ae_eval_zero_mem_bind (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ Dᶜ = 0) :
    ∀ᵐ ω ∂μ.bind Q, ω.1 0 ∈ D := by
  have hbad : MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | ω.1 0 ∉ D} :=
    hD.measurableSet.compl.preimage (Internal.LocalTime.measurable_continuousPath_eval 0)
  rw [ae_iff, Measure.bind_apply hbad Q.aemeasurable,
    lintegral_eq_zero_iff (Q.measurable_coe hbad)]
  have hxD : ∀ᵐ x ∂μ, x ∈ D := by
    rw [ae_iff]
    exact hμ
  filter_upwards [hxD] with x hx
  apply ae_iff.1
  filter_upwards [(Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x] with ω hω
  rw [hω]
  exact hx

/-- A bounded natural truncation of an excessive function is almost surely continuous before the
exit time, under every initial probability supported on `D`. -/
private lemma ae_continuousAt_inf_const_of_mem (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D) (k : ℕ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] (hμ : μ Dᶜ = 0) :
    ∀ᵐ ω ∂μ.bind Q, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < domainExitTime D ω →
      ContinuousAt (fun s : ℝ≥0 ↦ D.indicator (fun x ↦ f x ⊓ (k : ℝ≥0∞)) (ω.1 s)) t := by
  have hright := ae_rightContinuous_of_isExcessiveOn_inf_const hQ hD hf k (ν := μ)
  have hstart := ae_eval_zero_mem_bind hQ hD hμ
  have hvol := ae_continuousAt_inf_const_volume hQ hD hf k
  have hshift : ∀ᵐ ω ∂μ.bind Q, ∀ n : ℕ, ∀ u : ℝ≥0, 0 < u →
      (ω.shift (1 / ((n + 1 : ℕ) : ℝ≥0))).1 u ∈ D → ContinuousAt
        (fun s : ℝ≥0 ↦ D.indicator (fun x ↦ f x ⊓ (k : ℝ≥0∞))
          ((ω.shift (1 / ((n + 1 : ℕ) : ℝ≥0))).1 s)) u := by
    apply ae_all_iff.2
    intro n
    have hn : 0 < 1 / ((n + 1 : ℕ) : ℝ≥0) := by positivity
    have hac := map_shift_bind_absolutelyContinuous_volume_bind hQ μ hn
    have hmapae := hac.ae_le hvol
    exact ae_of_ae_map (Internal.LocalTime.measurable_continuousPath_shift measurable_const).aemeasurable hmapae
  filter_upwards [hright, hstart, hshift] with ω hω hω0 hωshift
  have hmem (t : ℝ≥0) (ht : (t : WithTop ℝ≥0) < domainExitTime D ω) : ω.1 t ∈ D := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht0 | ht0
    · rwa [← ht0]
    · exact domainExitTime_mem_of_lt ω ht0 ht
  have hcont : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < domainExitTime D ω →
      ContinuousAt (fun s : ℝ≥0 ↦ D.indicator (fun x ↦ f x ⊓ (k : ℝ≥0∞)) (ω.1 s)) t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst t
      refine continuousAt_iff_continuous_left'_right'.2 ⟨?_, hω 0 hω0⟩
      have hIio : Set.Iio (0 : ℝ≥0) = ∅ := by ext s; simp
      rw [hIio]
      change Tendsto _ (𝓝[(∅ : Set ℝ≥0)] 0) _
      rw [nhdsWithin_empty]
      exact tendsto_bot
    · have htpos : 0 < t := pos_iff_ne_zero.2 ht0
      have htime : ∀ᶠ n : ℕ in atTop, 1 / ((n + 1 : ℕ) : ℝ≥0) < t :=
        (show Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ≥0)) atTop (𝓝 0) by
          simpa only [Nat.cast_add, Nat.cast_one, one_div] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))).eventually_lt_const htpos
      obtain ⟨n, hn⟩ := htime.exists
      have hnpos : 0 < 1 / ((n + 1 : ℕ) : ℝ≥0) := by positivity
      apply continuousAt_of_shift hn
      apply hωshift n (t - 1 / ((n + 1 : ℕ) : ℝ≥0)) (tsub_pos_of_lt hn)
      change ω.1 ((t - 1 / ((n + 1 : ℕ) : ℝ≥0)) + 1 / ((n + 1 : ℕ) : ℝ≥0)) ∈ D
      rw [tsub_add_cancel_of_le hn.le]
      exact hmem t ht
  exact hcont

/-- If every natural truncation of an `ℝ≥0∞`-valued function is continuous at a point, then the
function itself is continuous there. -/
private lemma continuousAt_of_forall_inf_nat {α : Type*} [TopologicalSpace α]
    {F : α → ℝ≥0∞} {x : α} (h : ∀ k : ℕ, ContinuousAt (fun y ↦ F y ⊓ (k : ℝ≥0∞)) x) :
    ContinuousAt F x := by
  by_cases hx : F x = ∞
  · change Tendsto F (𝓝 x) (𝓝 (F x))
    rw [hx]
    apply ENNReal.tendsto_nhds_top
    intro n
    have hev : ∀ᶠ y in 𝓝 x, F y ⊓ ((n + 1 : ℕ) : ℝ≥0∞) ∈ Set.Ioi (n : ℝ≥0∞) := by
      apply (h (n + 1)).eventually
      simp only
      rw [hx]
      simp only [top_inf_eq]
      exact eventually_gt_nhds (by exact_mod_cast Nat.lt_succ_self n)
    filter_upwards [hev] with y hy
    exact lt_of_lt_of_le hy inf_le_left
  · obtain ⟨k, hk⟩ := exists_nat_gt (F x).toReal
    have hFxk : F x < (k : ℝ≥0∞) := by
      rw [← ENNReal.toReal_lt_toReal hx (ENNReal.natCast_ne_top k)]
      simpa using hk
    have hmin : F x ⊓ (k : ℝ≥0∞) = F x := inf_eq_left.mpr hFxk.le
    apply ContinuousAt.congr_of_eventuallyEq (h k)
    have hev : ∀ᶠ y in 𝓝 x, F y ⊓ (k : ℝ≥0∞) ∈ Set.Iio (k : ℝ≥0∞) := by
      apply (h k).eventually
      simp only
      rw [hmin]
      exact isOpen_Iio.mem_nhds hFxk
    filter_upwards [hev] with y hy
    have hy' : F y ≤ (k : ℝ≥0∞) := by
      by_contra hnot
      have hkF : (k : ℝ≥0∞) < F y := lt_of_not_ge hnot
      have heq : F y ⊓ (k : ℝ≥0∞) = (k : ℝ≥0∞) := inf_eq_right.mpr hkF.le
      rw [heq] at hy
      exact (lt_irrefl _ (Set.mem_Iio.mp hy)).elim
    apply Eq.symm
    exact inf_eq_left.mpr hy'

/-- [kallenberg2021], Theorem 34.27 (Doob): an excessive function is almost surely continuous along
Brownian paths before the exit from its domain, for every starting point and every initial law. -/
theorem ae_continuousOn_comp_of_isExcessiveOn (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : IsExcessiveOn Q f D) :
    (∀ x ∈ D, ∀ᵐ ω ∂Q x, ContinuousOn (fun t ↦ f (ω.1 t))
      {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω}) ∧
      ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ], μ Dᶜ = 0 →
        ∀ᵐ ω ∂μ.bind Q, ContinuousOn (fun t ↦ f (ω.1 t))
          {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} := by
  have hmain : ∀ (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ], μ Dᶜ = 0 →
      ∀ᵐ ω ∂μ.bind Q, ContinuousOn (fun t ↦ f (ω.1 t))
        {t : ℝ≥0 | (t : WithTop ℝ≥0) < domainExitTime D ω} := by
    intro μ _ hμ
    have htrunc : ∀ᵐ ω ∂μ.bind Q, ∀ k : ℕ, ∀ t : ℝ≥0,
        (t : WithTop ℝ≥0) < domainExitTime D ω →
        ContinuousAt (fun s : ℝ≥0 ↦ D.indicator (fun x ↦ f x ⊓ (k : ℝ≥0∞)) (ω.1 s)) t :=
      ae_all_iff.2 fun k ↦ ae_continuousAt_inf_const_of_mem hQ hD hf k hμ
    filter_upwards [htrunc, ae_eval_zero_mem_bind hQ hD hμ] with ω hω hω0
    intro t ht
    have htD : ω.1 t ∈ D := by
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with ht0 | ht0
      · rwa [← ht0]
      · exact domainExitTime_mem_of_lt ω ht0 ht
    have hcIndicator : ContinuousAt (fun s : ℝ≥0 ↦ D.indicator f (ω.1 s)) t := by
      apply continuousAt_of_forall_inf_nat
      intro k
      apply (hω k t ht).congr_of_eventuallyEq
      exact Eventually.of_forall fun s ↦ by
        by_cases hs : ω.1 s ∈ D <;> simp [Set.indicator, hs]
    have hc : ContinuousAt (fun s : ℝ≥0 ↦ f (ω.1 s)) t := by
      apply ContinuousAt.congr_of_eventuallyEq hcIndicator
      filter_upwards [ω.2.continuousAt.eventually (hD.mem_nhds htD)] with s hs
      rw [Set.indicator_of_mem hs]
    exact hc.continuousWithinAt
  refine ⟨?_, hmain⟩
  intro x hx
  have h := hmain (Measure.dirac x) (by simp [Measure.dirac_apply' _ hD.measurableSet.compl, hx])
  simpa only [Measure.dirac_bind Q.measurable] using h

end Kallenberg.Internal.PotentialTheory
