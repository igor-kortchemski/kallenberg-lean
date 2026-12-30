/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.FunctionalConvergence.MeasurableCuts
import Kallenberg.FunctionalConvergence.PathSpaceChecks
-- `import all` for the private `isCompact_Iic_nnreal`
import all Kallenberg.Internal.FunctionalConvergence.ContinuousLimits
-- `import all` for the private `stepPath`
import all Kallenberg.Internal.FunctionalConvergence.MovingJump
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Order.Cadlag

/-! # Auxiliary results: Continuous processes and escaping jumps

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.OptionalTimeCriteria`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- If `s ≤ r ≤ s + h` in `ℝ≥0`, then `dist s r ≤ h` in `ℝ`. -/
private lemma dist_le_of_le_add {s r h : ℝ≥0} (hsr : s ≤ r) (hrh : r ≤ s + h) :
    dist s r ≤ (h : ℝ) := by
  have hsr' : (s : ℝ) ≤ (r : ℝ) := NNReal.coe_le_coe.2 hsr
  have hrh' : (r : ℝ) ≤ (s : ℝ) + (h : ℝ) := by
    simpa using NNReal.coe_le_coe.2 hrh
  rw [NNReal.dist_eq, abs_of_nonpos (by linarith)]
  linarith

/-- The truncated modulus of continuity is a measurable function of the càdlàg path. -/
private lemma measurable_min_modulusOfContinuityOn {S : Type*} [PseudoMetricSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [OpensMeasurableSpace S] (t : ℝ≥0) (h : ℝ) :
    Measurable fun x : CadlagMap ℝ≥0 S ↦
      min (modulusOfContinuityOn (Set.Iic t) (x : ℝ≥0 → S) h) 1 :=
  ((Kallenberg.Internal.FunctionalConvergence.measurable_modifiedModulus_and_modulusOfContinuityOn
    (S := S) t h).2).min measurable_const

/-- The truncated modulus of continuity of a càdlàg process that is measurable up to null sets is
measurable up to null sets. -/
private lemma aemeasurable_min_modulusOfContinuityOn {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [OpensMeasurableSpace S]
    {Z : Ω → CadlagMap ℝ≥0 S} (hZ : AEMeasurable Z P) (t : ℝ≥0) (h : ℝ) :
    AEMeasurable (fun ω ↦ min (modulusOfContinuityOn (Set.Iic t) (Z ω) h) 1) P :=
  (measurable_min_modulusOfContinuityOn (S := S) t h).comp_aemeasurable hZ

/-- For a càdlàg process that is almost surely continuous, the integral of the truncated modulus of
continuity on `[0, t]` tends to `0` as the scale tends to `0`. -/
private lemma tendsto_lintegral_min_modulusOfContinuityOn {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Z : Ω → CadlagMap ℝ≥0 S} (hZ : AEMeasurable Z P) (hZc : ∀ᵐ ω ∂P, Continuous (Z ω))
    (t : ℝ≥0) :
    Tendsto (fun h : ℝ≥0 ↦ ∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (Z ω) (h : ℝ)) 1 ∂P)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
  have hcompact : IsCompact (Set.Iic t) := isCompact_Iic_nnreal t
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun h : ℝ≥0 ↦ min (modulusOfContinuityOn (Set.Iic t) (Z ω) (h : ℝ)) 1)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
    filter_upwards [hZc] with ω hω
    have hmod : Tendsto (fun h : ℝ ↦ modulusOfContinuityOn (Set.Iic t) (Z ω) h)
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      Kallenberg.tendsto_modulusOfContinuityOn hcompact hω.continuousOn
    have hmin := (hmod.comp (NNReal.map_coe_nhdsGT 0).le).min (tendsto_const_nhds (x := (1 : ℝ≥0∞)))
    simpa using hmin
  have hmeas : ∀ᶠ h : ℝ≥0 in 𝓝[>] (0 : ℝ≥0),
      AEMeasurable (fun ω ↦ min (modulusOfContinuityOn (Set.Iic t) (Z ω) (h : ℝ)) 1) P := by
    filter_upwards with h
    exact aemeasurable_min_modulusOfContinuityOn hZ t (h : ℝ)
  have hbound : ∀ᶠ h : ℝ≥0 in 𝓝[>] (0 : ℝ≥0),
      ∀ᵐ ω ∂P, min (modulusOfContinuityOn (Set.Iic t) (Z ω) (h : ℝ)) 1 ≤ (1 : ℝ≥0∞) := by
    filter_upwards with h
    filter_upwards with ω
    exact min_le_right _ _
  have hfin : ∫⁻ ω, (1 : ℝ≥0∞) ∂P ≠ ∞ := by
    rw [lintegral_one]
    exact (IsFiniteMeasure.measure_univ_lt_top (μ := P)).ne
  simpa using tendsto_lintegral_filter_of_dominated_convergence' (fun _ ↦ 1) hmeas hbound hfin hlim

/-- Check of `AldousCondition` and `IsEquicontinuousAtTimes`: both hold when all the processes `X n`
are copies of the same process `Z`, almost surely continuous, and for all classes of random times.
-/
theorem aldousCondition_and_isEquicontinuousAtTimes_of_ae_continuous {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] [PseudoMetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] {Z : Ω → CadlagMap ℝ≥0 S}
    (hZ : AEMeasurable Z P) (hZc : ∀ᵐ ω ∂P, Continuous (Z ω)) (𝓣 : ℕ → Set (Ω → ℝ≥0)) :
    AldousCondition (fun _ ↦ Z) (fun _ ↦ P) 𝓣 ∧ IsEquicontinuousAtTimes (fun _ ↦ Z) (fun _ ↦ P) 𝓣 := by
  constructor
  · intro τ hτ hbdd h hpos hhlim ε hε
    obtain ⟨u, hu⟩ := hbdd
    have hG : Tendsto (fun n ↦ ∫⁻ ω, min (modulusOfContinuityOn (Set.Iic (u + 1)) (Z ω) (h n : ℝ)) 1 ∂P)
        atTop (𝓝 0) := by
      have hhGT : Tendsto h atTop (𝓝[>] (0 : ℝ≥0)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hhlim, Eventually.of_forall hpos⟩
      exact (tendsto_lintegral_min_modulusOfContinuityOn hZ hZc (u + 1)).comp hhGT
    let δ : ℝ≥0∞ := min ε 1
    have hδpos : 0 < δ := lt_min hε zero_lt_one
    have hδne0 : δ ≠ 0 := hδpos.ne'
    have hδnetop : δ ≠ ⊤ := by
      have hδle1 : δ ≤ 1 := min_le_right _ _
      exact ne_top_of_le_ne_top (by simp) hδle1
    have hδinv_netop : δ⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hδne0
    have hB : Tendsto (fun n ↦ δ⁻¹ * ∫⁻ ω, min (modulusOfContinuityOn (Set.Iic (u + 1)) (Z ω) (h n : ℝ)) 1 ∂P)
        atTop (𝓝 0) := by
      have h := (ENNReal.continuous_const_mul hδinv_netop).tendsto 0 |>.comp hG
      simpa only [Function.comp_def, mul_zero] using h
    have hN : P {ω | ¬ Continuous (Z ω)} = 0 := ae_iff.mp hZc
    have hEventually : ∀ᶠ n in atTop,
        P {ω | ε ≤ edist (Z ω (τ n ω)) (Z ω (τ n ω + h n))} ≤
          δ⁻¹ * ∫⁻ ω, min (modulusOfContinuityOn (Set.Iic (u + 1)) (Z ω) (h n : ℝ)) 1 ∂P := by
      have hlt1 : ∀ᶠ n in atTop, h n < 1 := by
        have := hhlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))
        simpa using this
      filter_upwards [hlt1] with n hn1
      have hn1le : h n ≤ 1 := le_of_lt hn1
      have hsub : {ω | ε ≤ edist (Z ω (τ n ω)) (Z ω (τ n ω + h n))} ⊆
          {ω | ε ≤ modulusOfContinuityOn (Set.Iic (u + 1)) (Z ω) (h n : ℝ)} ∪ {ω | ¬ Continuous (Z ω)} := by
        intro ω hω
        by_cases hcont : Continuous (Z ω)
        · left
          have hτn : τ n ω ≤ u := hu n ω
          have h1 : τ n ω ≤ τ n ω + h n := le_add_right le_rfl
          have h2 : τ n ω + h n ≤ u + 1 := add_le_add hτn hn1le
          have hdist : dist (τ n ω) (τ n ω + h n) ≤ (h n : ℝ) := dist_le_of_le_add h1 le_rfl
          have hmod := edist_le_modulusOfContinuityOn (K := Set.Iic (u + 1)) (x := (Z ω : ℝ≥0 → S))
            (s := τ n ω) (t := τ n ω + h n) (h := (h n : ℝ)) (hs := Set.mem_Iic.2 (h1.trans h2))
            (ht := Set.mem_Iic.2 h2) (hst := hdist)
          exact le_trans hω hmod
        · right
          exact hcont
      have hsub2 : {ω | ε ≤ modulusOfContinuityOn (Set.Iic (u + 1)) (Z ω) (h n : ℝ)} ⊆
          {ω | δ ≤ min (modulusOfContinuityOn (Set.Iic (u + 1)) (Z ω) (h n : ℝ)) 1} := by
        intro ω hω
        exact min_le_min (show ε ≤ modulusOfContinuityOn (Set.Iic (u + 1)) (Z ω) (h n : ℝ) from hω) le_rfl
      have hmarkov := mul_meas_ge_le_lintegral₀ (aemeasurable_min_modulusOfContinuityOn hZ (u + 1) (h n : ℝ)) δ
      calc
        P {ω | ε ≤ edist (Z ω (τ n ω)) (Z ω (τ n ω + h n))}
            ≤ P ({ω | ε ≤ modulusOfContinuityOn (Set.Iic (u + 1)) (Z ω) (h n : ℝ)} ∪ {ω | ¬ Continuous (Z ω)}) :=
              measure_mono hsub
        _ ≤ P {ω | ε ≤ modulusOfContinuityOn (Set.Iic (u + 1)) (Z ω) (h n : ℝ)} + P {ω | ¬ Continuous (Z ω)} :=
              measure_union_le _ _
        _ = P {ω | ε ≤ modulusOfContinuityOn (Set.Iic (u + 1)) (Z ω) (h n : ℝ)} := by rw [hN, add_zero]
        _ ≤ P {ω | δ ≤ min (modulusOfContinuityOn (Set.Iic (u + 1)) (Z ω) (h n : ℝ)) 1} :=
              measure_mono hsub2
        _ = δ⁻¹ * (δ * P {ω | δ ≤ min (modulusOfContinuityOn (Set.Iic (u + 1)) (Z ω) (h n : ℝ)) 1}) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hδne0 hδnetop, one_mul]
        _ ≤ δ⁻¹ * ∫⁻ ω, min (modulusOfContinuityOn (Set.Iic (u + 1)) (Z ω) (h n : ℝ)) 1 ∂P := by
              gcongr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
      (Eventually.of_forall fun _ ↦ bot_le) hEventually
  · intro t ht
    let G : ℝ≥0 → ℝ≥0∞ := fun h ↦ ∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (Z ω) (h : ℝ)) 1 ∂P
    have hG : Tendsto G (𝓝[>] (0 : ℝ≥0)) (𝓝 0) :=
      tendsto_lintegral_min_modulusOfContinuityOn hZ hZc t
    have hlimsup_le : ∀ h : ℝ≥0,
        limsup (fun n ↦ ⨆ (σ ∈ 𝓣 n) (τ ∈ 𝓣 n) (_ : ∀ ω, σ ω ≤ τ ω ∧ τ ω ≤ σ ω + h ∧ τ ω ≤ t),
          ∫⁻ ω, min (edist (Z ω (σ ω)) (Z ω (τ ω))) 1 ∂P) atTop ≤ G h := by
      intro h
      have hconst : limsup (fun _ : ℕ ↦ G h) atTop = G h := limsup_const (G h)
      rw [← hconst]
      refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
      refine iSup_le fun σ ↦ iSup_le fun hσ ↦ iSup_le fun τ ↦ iSup_le fun hτ ↦ iSup_le fun hcond ↦ ?_
      calc
        ∫⁻ ω, min (edist (Z ω (σ ω)) (Z ω (τ ω))) 1 ∂P
            ≤ ∫⁻ ω, min (modulusOfContinuityOn (Set.Iic t) (Z ω) (h : ℝ)) 1 ∂P := by
              refine lintegral_mono fun ω ↦ ?_
              have h1 : σ ω ≤ τ ω := (hcond ω).1
              have h2 : τ ω ≤ σ ω + h := (hcond ω).2.1
              have h3 : τ ω ≤ t := (hcond ω).2.2
              have h4 : σ ω ≤ t := h1.trans h3
              have hdist : dist (σ ω) (τ ω) ≤ (h : ℝ) := dist_le_of_le_add h1 h2
              have hmod := edist_le_modulusOfContinuityOn (K := Set.Iic t) (x := (Z ω : ℝ≥0 → S))
                (s := σ ω) (t := τ ω) (h := (h : ℝ)) (hs := Set.mem_Iic.2 h4) (ht := Set.mem_Iic.2 h3)
                (hst := hdist)
              exact min_le_min hmod le_rfl
        _ = G h := rfl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG
      (fun _ ↦ bot_le) hlimsup_le

/-- The value of `stepPath a` before `a` is `0`. -/
private lemma stepPath_apply_lt (a : ℝ≥0) {s : ℝ≥0} (hs : s < a) : stepPath a s = 0 := by
  simp [stepPath, not_le.mpr hs]

/-- The value of `stepPath a` from `a` onwards is `1`. -/
private lemma stepPath_apply_ge (a : ℝ≥0) {s : ℝ≥0} (hs : a ≤ s) : stepPath a s = 1 := by
  simp [stepPath, hs]

/-- The escaping jump time `n + 1 / (n + 1)`. -/
private noncomputable def jumpTime (n : ℕ) : ℝ≥0 := (n : ℝ≥0) + (1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)

/-- A counterexample for the reading of [kallenberg2021], Lemma 23.12, in which each stopping time
`τ n` is bounded separately. For the deterministic paths `X n = 1_[n + 1/(n+1), ∞)`, condition (14)
holds for the stopping times of the induced filtrations. With the constant stopping times `τ n = n`
and the positive increments `h n = 1/(n+1)` tending to `0`, one has
`ρ (X n (τ n), X n (τ n + h n)) = 1` for every `n`. -/
theorem exists_isEquicontinuousAtTimes_and_edist_eq_one :
    ∃ (X : ℕ → Unit → CadlagMap ℝ≥0 ℝ) (hX : ∀ n, Measurable (X n)) (τ h : ℕ → ℝ≥0),
      IsEquicontinuousAtTimes X (fun _ ↦ Measure.dirac ())
          (fun n ↦ {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (τ ω : WithTop ℝ≥0)}) ∧
        (∀ n, IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) fun _ ↦ (τ n : WithTop ℝ≥0)) ∧
          (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧ ∀ n, edist (X n () (τ n)) (X n () (τ n + h n)) = 1 := by
  let X : ℕ → Unit → CadlagMap ℝ≥0 ℝ := fun n _ ↦ stepPath (jumpTime n)
  have hX : ∀ n, Measurable (X n) := fun _ ↦ measurable_const
  let τ : ℕ → ℝ≥0 := fun n ↦ (n : ℝ≥0)
  let h : ℕ → ℝ≥0 := fun n ↦ (1 : ℝ≥0) / ((n + 1 : ℕ) : ℝ≥0)
  let 𝓣 : ℕ → Set (Unit → ℝ≥0) := fun n ↦
    {s | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) fun ω ↦ (s ω : WithTop ℝ≥0)}
  have hpos : ∀ n, 0 < h n := by
    intro n
    simp only [h]
    positivity
  have hlim : Tendsto h atTop (𝓝 0) := by
    simpa [h] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  have hτstop : ∀ n, IsStoppingTime (CadlagMap.inducedFiltration (X n) (hX n)) fun _ ↦ (τ n : WithTop ℝ≥0) := by
    intro n
    exact isStoppingTime_const (CadlagMap.inducedFiltration (X n) (hX n)) (τ n)
  have heq : ∀ n, edist (X n () (τ n)) (X n () (τ n + h n)) = 1 := by
    intro n
    have hlt : τ n < jumpTime n := by
      simp only [τ, jumpTime]
      exact lt_add_of_pos_right (n : ℝ≥0) (hpos n)
    have hge : jumpTime n ≤ τ n + h n := by
      simp only [jumpTime, τ, h]
      exact le_rfl
    have h0 : X n () (τ n) = 0 := by
      simp only [X]
      exact stepPath_apply_lt (jumpTime n) hlt
    have h1 : X n () (τ n + h n) = 1 := by
      simp only [X]
      exact stepPath_apply_ge (jumpTime n) hge
    rw [h0, h1]
    simp [edist_dist]
  have hequi : IsEquicontinuousAtTimes X (fun _ ↦ Measure.dirac ()) 𝓣 := by
    intro t _ht
    have hzero : ∀ hh : ℝ≥0,
        limsup (fun n ↦ ⨆ (σ ∈ 𝓣 n) (ρ ∈ 𝓣 n) (_ : ∀ ω, σ ω ≤ ρ ω ∧ ρ ω ≤ σ ω + hh ∧ ρ ω ≤ t),
          ∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (ρ ω))) 1 ∂Measure.dirac ()) atTop = 0 := by
      intro hh
      obtain ⟨N, hN⟩ := exists_nat_gt t
      have hev : ∀ᶠ n in atTop,
          (⨆ (σ ∈ 𝓣 n) (ρ ∈ 𝓣 n) (_ : ∀ ω, σ ω ≤ ρ ω ∧ ρ ω ≤ σ ω + hh ∧ ρ ω ≤ t),
            ∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (ρ ω))) 1 ∂Measure.dirac ()) = 0 := by
        filter_upwards [eventually_ge_atTop N] with n hn
        have htn : t < (n : ℝ≥0) := lt_of_lt_of_le hN (Nat.cast_le.2 hn)
        have hjump_gt_n : (n : ℝ≥0) < jumpTime n := by
          simp only [jumpTime]
          exact lt_add_of_pos_right (n : ℝ≥0) (hpos n)
        have htn_jump : t < jumpTime n := lt_trans htn hjump_gt_n
        refine iSup_eq_bot.2 fun σ => iSup_eq_bot.2 fun _hσ => iSup_eq_bot.2 fun ρ => iSup_eq_bot.2 fun _hρ =>
          iSup_eq_bot.2 fun hcond => ?_
        have hρle : ρ () ≤ t := (hcond ()).2.2
        have hρlt : ρ () < jumpTime n := lt_of_le_of_lt hρle htn_jump
        have hσle : σ () ≤ ρ () := (hcond ()).1
        have hσlt : σ () < jumpTime n := lt_of_le_of_lt hσle hρlt
        have hval0 : X n () (σ ()) = 0 := by
          simp only [X]
          exact stepPath_apply_lt (jumpTime n) hσlt
        have hval1 : X n () (ρ ()) = 0 := by
          simp only [X]
          exact stepPath_apply_lt (jumpTime n) hρlt
        have hfun : (fun ω : Unit ↦ min (edist (X n ω (σ ω)) (X n ω (ρ ω))) 1) = fun _ ↦ 0 := by
          funext ω
          cases ω
          simp [hval0, hval1]
        rw [hfun, lintegral_zero]
        exact bot_eq_zero
      have hle : limsup (fun n ↦ ⨆ (σ ∈ 𝓣 n) (ρ ∈ 𝓣 n) (_ : ∀ ω, σ ω ≤ ρ ω ∧ ρ ω ≤ σ ω + hh ∧ ρ ω ≤ t),
          ∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (ρ ω))) 1 ∂Measure.dirac ()) atTop ≤ 0 := by
        have h2 := limsup_le_limsup (hev.mono fun _ hn => hn.le)
        rwa [limsup_const] at h2
      exact le_antisymm hle bot_le
    have htend : Tendsto (fun hh : ℝ≥0 ↦
        limsup (fun n ↦ ⨆ (σ ∈ 𝓣 n) (ρ ∈ 𝓣 n) (_ : ∀ ω, σ ω ≤ ρ ω ∧ ρ ω ≤ σ ω + hh ∧ ρ ω ≤ t),
          ∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (ρ ω))) 1 ∂Measure.dirac ()) atTop)
        (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
      have hfun : (fun hh : ℝ≥0 ↦
          limsup (fun n ↦ ⨆ (σ ∈ 𝓣 n) (ρ ∈ 𝓣 n) (_ : ∀ ω, σ ω ≤ ρ ω ∧ ρ ω ≤ σ ω + hh ∧ ρ ω ≤ t),
            ∫⁻ ω, min (edist (X n ω (σ ω)) (X n ω (ρ ω))) 1 ∂Measure.dirac ()) atTop) =
          fun _ ↦ (0 : ℝ≥0∞) := funext hzero
      rw [hfun]
      exact tendsto_const_nhds
    exact htend
  exact ⟨X, hX, τ, h, hequi, hτstop, hpos, hlim, heq⟩

end Kallenberg.Internal.FunctionalConvergence
