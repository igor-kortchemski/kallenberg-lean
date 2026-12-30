/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.StrongLaw
public import Kallenberg.Internal.Conditioning.Extension
public import Kallenberg.Internal.Brownian.Reflection
public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.Internal.FunctionalConvergence.BrownianRandomWalkEmbedding
public import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing
public import Kallenberg.Internal.FunctionalConvergence.BrownianClockOscillation

/-! # Auxiliary results: approximation of a random walk by a Brownian motion on an extension

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.WalkApproximation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.FunctionalConvergence

/-- A square with integral `1` has lower integral `1`. -/
private lemma lintegral_enorm_sq_eq_one {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : Ω → ℝ}
    (hvar : ∫ ω, X ω ^ 2 ∂P = 1) : ∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂P = 1 := by
  have hint : Integrable (fun ω ↦ X ω ^ 2) P := .of_integral_ne_zero (by rw [hvar]; exact one_ne_zero)
  have h := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω ↦ sq_nonneg (X ω))
  rw [hvar, ENNReal.ofReal_one] at h
  rw [h]
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Finite optional times are measurable. -/
private lemma measurable_of_isStoppingTime_coe {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0}
    (h : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)) : Measurable τ := by
  refine measurable_of_Iic fun t ↦ ?_
  have ht := 𝓕.le t _ (h t)
  simp only [WithTop.coe_le_coe] at ht
  exact ht

/-- The strong law for times with independent and identically distributed differences of mean `1`.
-/
private lemma ae_tendsto_div_of_iIndepFun_sub {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {τ : ℕ → Ω → ℝ≥0}
    (hτm : ∀ n, Measurable (τ n)) (hτ0 : ∀ ω, τ 0 ω = 0) (hτmono : ∀ ω, Monotone fun n ↦ τ n ω)
    (hind : iIndepFun (fun n ω ↦ τ (n + 1) ω - τ n ω) P)
    (hid : ∀ n, IdentDistrib (fun ω ↦ τ (n + 1) ω - τ n ω) (fun ω ↦ τ 1 ω - τ 0 ω) P P)
    (hmean : ∫⁻ ω, ((τ 1 ω - τ 0 ω : ℝ≥0) : ℝ≥0∞) ∂P = 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (τ n ω : ℝ) / n) atTop (𝓝 1) := by
  let D : ℕ → Ω → ℝ := fun n ω ↦ ((τ (n + 1) ω - τ n ω : ℝ≥0) : ℝ)
  have hDm (n : ℕ) : Measurable (D n) := ((hτm (n + 1)).sub (hτm n)).coe_nnreal_real
  have hle : ∫⁻ ω, ENNReal.ofReal (D 0 ω) ∂P = 1 := by
    simpa only [D, ENNReal.ofReal_coe_nnreal] using hmean
  have h0 : 0 ≤ᵐ[P] D 0 := ae_of_all _ fun ω ↦ NNReal.coe_nonneg _
  have hint : Integrable (D 0) P := by
    refine ⟨(hDm 0).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h0, hle]
    exact ENNReal.one_lt_top
  have hmean' : ∫ ω, D 0 ω ∂P = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae h0 (hDm 0).aestronglyMeasurable, hle, ENNReal.toReal_one]
  have hindD : iIndepFun D P := hind.comp (fun _ x ↦ (x : ℝ)) fun _ ↦ measurable_coe_nnreal_real
  have hlaw := strong_law_ae_real D hint (fun i j hij ↦ hindD.indepFun hij)
    fun n ↦ (hid n).comp measurable_coe_nnreal_real
  rw [hmean'] at hlaw
  filter_upwards [hlaw] with ω hω
  refine hω.congr fun n ↦ ?_
  have hsum : ∑ i ∈ Finset.range n, D i ω = (τ n ω : ℝ) := by
    have : ∀ i ∈ Finset.range n, D i ω = (τ (i + 1) ω : ℝ) - (τ i ω : ℝ) := fun i _ ↦
      NNReal.coe_sub (hτmono ω i.le_succ)
    rw [Finset.sum_congr rfl this, Finset.sum_range_sub fun i ↦ (τ i ω : ℝ), hτ0 ω, NNReal.coe_zero, sub_zero]
  rw [hsum]

/-- A sequence with `t n / n → 1`, read at the integer part of a real time, is equivalent to that
time. -/
private lemma tendsto_floor_div {t : ℕ → ℝ≥0} (ht : Tendsto (fun n : ℕ ↦ (t n : ℝ) / n) atTop (𝓝 1)) :
    Tendsto (fun s : ℝ≥0 ↦ (t ⌊s⌋₊ : ℝ) / (s : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun s : ℝ≥0 ↦ (t ⌊s⌋₊ : ℝ) / (⌊s⌋₊ : ℝ)) atTop (𝓝 1) := ht.comp tendsto_nat_floor_atTop
  have h2 : Tendsto (fun s : ℝ≥0 ↦ (⌊(s : ℝ)⌋₊ : ℝ) / (s : ℝ)) atTop (𝓝 1) :=
    (tendsto_nat_floor_div_atTop (R := ℝ)).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have h3 := h1.mul h2
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with s hs
  have hfl : ((⌊s⌋₊ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.floor_pos.2 hs).ne'
  change (t ⌊s⌋₊ : ℝ) / (⌊s⌋₊ : ℝ) * ((⌊s⌋₊ : ℝ) / (s : ℝ)) = _
  rw [div_mul_div_cancel₀ hfl]

/-- A process with continuous paths whose path has the law of the path of a pre-Brownian motion is a
Brownian motion. -/
private lemma isBrownianReal_of_identDistrib {Ω Ω₁ : Type*} {m : MeasurableSpace Ω} {m₁ : MeasurableSpace Ω₁} {P : Measure Ω}
    {P₁ : Measure Ω₁} {W : Ω → C(ℝ≥0, ℝ)} {W₁ : Ω₁ → C(ℝ≥0, ℝ)} (h : IdentDistrib W W₁ P P₁)
    (h₁ : IsPreBrownianReal (fun t ω ↦ W₁ ω t) P₁) : IsBrownianReal (fun t ω ↦ W ω t) P where
  hasLaw I := by
    have hr : Measurable fun w : C(ℝ≥0, ℝ) ↦ I.restrict (fun t ↦ w t) :=
      Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (i : ℝ≥0)
    have hI := h.comp hr
    exact ⟨hI.aemeasurable_fst, hI.map_eq.trans (h₁.hasLaw I).map_eq⟩
  cont := ae_of_all _ fun ω ↦ (W ω).continuous

/-- Step for [kallenberg2021], Theorem 22.6, the embedding: on an extension of the probability space
there are a Brownian motion `B` and nondecreasing random times `τ n` with `τ n / n → 1` almost
surely, such that almost surely the random walk is `B (τ n)` for all `n`. -/
theorem exists_extension_sum_range_eq_brownian_comp {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hind : iIndepFun ξ P) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) (hmean : ∫ ω, ξ 0 ω ∂P = 0)
    (hvar : ∫ ω, ξ 0 ω ^ 2 ∂P = 1) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (B : ℝ≥0 → Ω' → ℝ) (τ : ℕ → Ω' → ℝ≥0),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsBrownianReal B P' ∧
        (∀ n, Measurable (τ n)) ∧ ∀ᵐ ω ∂P', (∀ n, ∑ k ∈ Finset.range n, ξ k (π ω) = B (τ n ω) ω) ∧
          (Monotone fun n ↦ τ n ω) ∧ Tendsto (fun n : ℕ ↦ (τ n ω : ℝ) / n) atTop (𝓝 1) := by
  have hP : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hξm (n : ℕ) : AEMeasurable (ξ n) P := (hid n).aemeasurable_fst
  have hint : Integrable (ξ 0) P := by
    refine MemLp.integrable (q := 2) one_le_two ?_
    rw [memLp_two_iff_integrable_sq (hξm 0).aestronglyMeasurable]
    exact .of_integral_ne_zero (by rw [hvar]; exact one_ne_zero)
  obtain ⟨Ω₁, m₁, P₁, 𝓕, B₁, τ₁, hP₁, hBτ, hlaw, hindτ, hidτ, hm1, -⟩ :=
    exists_isBrownianWithOptionalTimes_identDistrib_sum_range hind hid hint hmean
  have hτm (n : ℕ) : Measurable (τ₁ n) := measurable_of_isStoppingTime_coe (hBτ.isStoppingTime n)
  have hB₁ := hBτ.isFiltrationBrownianReal.isBrownianReal
  obtain ⟨Y, hYm, hYc, -, hYB⟩ := Kallenberg.Internal.Brownian.exists_continuous_modification hB₁
  have hrate : ∀ᵐ ω ∂P₁, Tendsto (fun n : ℕ ↦ (τ₁ n ω : ℝ) / n) atTop (𝓝 1) :=
    ae_tendsto_div_of_iIndepFun_sub hτm hBτ.zero hBτ.monotone hindτ hidτ
      ((hm1 0).trans (lintegral_enorm_sq_eq_one hvar))
  -- the measurable version of the walk
  let X : Ω → ℕ → ℝ := fun ω n ↦ ∑ k ∈ Finset.range n, (hξm k).mk (ξ k) ω
  have hXm : Measurable X := Measurable.of_eval fun n ↦
    Finset.measurable_fun_sum _ fun k _ ↦ (hξm k).measurable_mk
  have hXξ : ∀ᵐ ω ∂P, ∀ n, ∑ k ∈ Finset.range n, ξ k ω = X ω n := by
    filter_upwards [ae_all_iff.2 fun k ↦ (hξm k).ae_eq_mk] with ω hω n
    exact Finset.sum_congr rfl fun k _ ↦ hω k
  -- the path and the times as one random element
  have hstd : StandardBorelSpace C(ℝ≥0, ℝ) := standardBorelSpace_continuousMap
  let W : Ω₁ → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ Y t ω, hYc ω⟩
  have hWm : Measurable W := ContinuousMap.measurable_iff_eval.2 hYm
  let η : Ω₁ → C(ℝ≥0, ℝ) × (ℕ → ℝ≥0) := fun ω ↦ (W ω, fun n ↦ τ₁ n ω)
  have hηm : Measurable η := hWm.prodMk (Measurable.of_eval hτm)
  let f : C(ℝ≥0, ℝ) × (ℕ → ℝ≥0) → ℕ → ℝ := fun p n ↦ p.1 (p.2 n)
  have hev : Measurable fun q : C(ℝ≥0, ℝ) × ℝ≥0 ↦ q.1 q.2 := Continuous.measurable (by fun_prop)
  have hf : Measurable f := Measurable.of_eval fun n ↦
    hev.comp (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))
  have hident : IdentDistrib X (f ∘ η) P P₁ := by
    have h1 : IdentDistrib X (fun ω n ↦ ∑ k ∈ Finset.range n, ξ k ω) P P :=
      .of_ae_eq hXm.aemeasurable (by filter_upwards [hXξ] with ω hω using funext fun n ↦ (hω n).symm)
    have h2 : IdentDistrib (f ∘ η) (fun ω n ↦ B₁ (τ₁ n ω) ω) P₁ P₁ :=
      .of_ae_eq (hf.comp hηm).aemeasurable (by filter_upwards [hYB] with ω hω using funext fun n ↦ hω _)
    exact h1.trans (hlaw.symm.trans h2.symm)
  obtain ⟨Ω', m', P', π, η', hP', hπ, hsurj, hη', hηlaw, hη'eq⟩ :=
    Kallenberg.Internal.Conditioning.exists_extension_eq_comp (P := P) hXm hηm hf hident
  refine ⟨Ω', m', P', π, fun t ω ↦ (η' ω).1 t, fun n ω ↦ (η' ω).2 n, hP', hπ, hsurj, ?_, fun n ↦
    (measurable_pi_apply n).comp (measurable_snd.comp hη'), ?_⟩
  · refine isBrownianReal_of_identDistrib (W := fun ω ↦ (η' ω).1) (hηlaw.comp measurable_fst) ?_
    exact hB₁.toIsPreBrownianReal.congr fun t ↦ by filter_upwards [hYB] with ω hω using (hω t).symm
  · have hcoord (n : ℕ) : Measurable fun p : C(ℝ≥0, ℝ) × (ℕ → ℝ≥0) ↦ p.2 n :=
      (measurable_pi_apply n).comp measurable_snd
    have hmono : ∀ᵐ ω ∂P', ∀ n, (η' ω).2 n ≤ (η' ω).2 (n + 1) := ae_all_iff.2 fun n ↦
      hηlaw.symm.ae_snd (p := fun p ↦ p.2 n ≤ p.2 (n + 1)) (measurableSet_le (hcoord n) (hcoord (n + 1)))
        (ae_of_all _ fun ω ↦ hBτ.monotone ω n.le_succ)
    have hlim : ∀ᵐ ω ∂P', Tendsto (fun n : ℕ ↦ ((η' ω).2 n : ℝ) / n) atTop (𝓝 1) :=
      hηlaw.symm.ae_snd (p := fun p ↦ Tendsto (fun n : ℕ ↦ (p.2 n : ℝ) / n) atTop (𝓝 1))
        (measurableSet_tendsto _ fun n ↦ (hcoord n).coe_nnreal_real.div_const _) hrate
    filter_upwards [hmono, hlim, hη'eq, hπ.quasiMeasurePreserving.ae hXξ] with ω h1 h2 h3 h4
    exact ⟨fun n ↦ (h4 n).trans (congrFun h3 n), monotone_nat_of_le_succ h1, h2⟩

/-- [kallenberg2021], Theorem 22.6 (Skorohod, Strassen): let `ξ 0, ξ 1, …` be i.i.d. with mean `0`
and variance `1`, and `X n = ∑_{k < n} ξ k`. On an extension of the probability space there is one
Brownian motion `B` such that (i) `t^{-1/2} sup_{s ≤ t} |X_{[s]} - B_s| → 0` in probability, and
(ii) `(X_{[t]} - B_t) / √(2 t log log t) → 0` almost surely, as `t → ∞` through the real numbers. -/
theorem exists_isBrownianReal_tendstoInMeasure_and_ae_tendsto_sum_range {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → ℝ}
    (hind : iIndepFun ξ P) (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) (hmean : ∫ ω, ξ 0 ω ∂P = 0)
    (hvar : ∫ ω, ξ 0 ω ^ 2 ∂P = 1) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (B : ℝ≥0 → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsBrownianReal B P' ∧
        TendstoInMeasure P' (fun (t : ℝ≥0) ω ↦
          runningSup (fun s ω ↦ ∑ k ∈ Finset.range ⌊s⌋₊, ξ k (π ω) - B s ω) t ω / ENNReal.ofReal √t) atTop (fun _ ↦ 0) ∧
          ∀ᵐ ω ∂P', Tendsto (fun t : ℝ≥0 ↦
            (∑ k ∈ Finset.range ⌊t⌋₊, ξ k (π ω) - B t ω) / √(2 * t * Real.log (Real.log t))) atTop (𝓝 0) := by
  obtain ⟨Ω', m', P', π, B, τ, hP', hπ, hsurj, hB, hτm, hτ⟩ :=
    exists_extension_sum_range_eq_brownian_comp hind hid hmean hvar
  let θ : ℝ≥0 → Ω' → ℝ≥0 := fun t ω ↦ τ ⌊t⌋₊ ω
  have hθm (t : ℝ≥0) : AEMeasurable (θ t) P' := (hτm _).aemeasurable
  have hθmono : ∀ᵐ ω ∂P', Monotone fun t ↦ θ t ω := by
    filter_upwards [hτ] with ω hω s t hst using hω.2.1 (Nat.floor_mono hst)
  have hθrat : ∀ᵐ ω ∂P', Tendsto (fun t : ℝ≥0 ↦ (θ t ω : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
    filter_upwards [hτ] with ω hω using tendsto_floor_div hω.2.2
  refine ⟨Ω', m', P', π, B, hP', hπ, hsurj, hB, ?_, ?_⟩
  · refine (tendstoInMeasure_runningSup_clock hB hθm hθmono hθrat).congr' (.of_forall fun t ↦ ?_) (ae_eq_refl _)
    filter_upwards [hτ] with ω hω
    simp only [runningSup, θ, hω.1]
  · filter_upwards [ae_tendsto_clock hB hθmono hθrat, hτ] with ω h1 h2
    simpa only [θ, h2.1] using h1

end Kallenberg.Internal.FunctionalConvergence
