/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.NearbyProcessFunctionals
public import Kallenberg.Internal.FunctionalConvergence.RandomWalkBrownianApproximation
public import Kallenberg.Internal.Brownian.GaussianProcesses

/-! # Auxiliary results: functional central limit theorem on [0,1]

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.FunctionalLimitTheorems`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval BoundedContinuousFunction

namespace Kallenberg.Internal.FunctionalConvergence

private lemma isCadlag_ite_le_real (a c : ℝ) :
    IsCadlag (fun t : ℝ ↦ if a ≤ t then c else 0) := by
  refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
  · by_cases h : a ≤ b
    · rw [ContinuousWithinAt, ite_eq_left h]
      have heq : (fun _ : ℝ ↦ c) =ᶠ[𝓝[>] b] (fun t ↦ if a ≤ t then c else 0) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [h.trans ht.le]
      exact tendsto_const_nhds.congr' heq
    · have hba : b < a := lt_of_not_ge h
      rw [ContinuousWithinAt]
      simp only [h, ↓reduceIte]
      have heq : (fun _ : ℝ ↦ 0) =ᶠ[𝓝[>] b] (fun t ↦ if a ≤ t then c else 0) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hba)] with t ht
        simp [not_le.mpr ht]
      exact tendsto_const_nhds.congr' heq
  · by_cases h : a < b
    · refine ⟨c, ?_⟩
      have heq : (fun _ : ℝ ↦ c) =ᶠ[𝓝[<] b] (fun t ↦ if a ≤ t then c else 0) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds h)] with t ht
        simp [ht.le]
      exact tendsto_const_nhds.congr' heq
    · refine ⟨0, ?_⟩
      have hba : b ≤ a := le_of_not_gt h
      have heq : (fun _ : ℝ ↦ 0) =ᶠ[𝓝[<] b] (fun t ↦ if a ≤ t then c else 0) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [not_le.mpr (ht.trans_le hba)]
      exact tendsto_const_nhds.congr' heq

private lemma isCadlag_finset_sum_ite_le (s : Finset ℕ) (n : ℕ) (F : ℕ → ℝ) :
    IsCadlag (fun t : I ↦ ∑ k ∈ s,
      if ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (t : ℝ) then F k else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact IsCadlag.const
  | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      apply IsCadlag.add
      · have hmono : Monotone (fun t : I ↦ (n : ℝ) * (t : ℝ)) :=
          fun _ _ h ↦ mul_le_mul_of_nonneg_left h (by positivity)
        exact isCadlag_comp_of_monotone (isCadlag_ite_le_real ((k + 1 : ℕ) : ℝ) (F k))
          (by fun_prop) hmono
      · exact ih

/-- The rescaled partial sums form a càdlàg step function on `[0, 1]`. -/
theorem isCadlag_sum_range (x : ℕ → ℝ) (n : ℕ) :
    IsCadlag fun t : I ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range ⌊n * (t : ℝ)⌋₊, x k := by
  have hstep : IsCadlag (fun t : I ↦ ∑ k ∈ Finset.range n,
      if ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (t : ℝ) then (√(n : ℝ))⁻¹ * x k else 0) :=
    isCadlag_finset_sum_ite_le (Finset.range n) n (fun k ↦ (√(n : ℝ))⁻¹ * x k)
  have heq : (fun t : I ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range ⌊n * (t : ℝ)⌋₊, x k) =
      (fun t : I ↦ ∑ k ∈ Finset.range n,
        if ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (t : ℝ) then (√(n : ℝ))⁻¹ * x k else 0) := by
    funext t
    have hq : 0 ≤ (n : ℝ) * (t : ℝ) := mul_nonneg (by positivity) t.2.1
    have hqn : (n : ℝ) * (t : ℝ) ≤ n := by
      have ht := t.2.2
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ n) (sub_nonneg.mpr ht)]
    have hfloor : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n := Nat.floor_le_of_le hqn
    rw [Finset.mul_sum]
    calc
      (∑ k ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, (√(n : ℝ))⁻¹ * x k) =
          ∑ k ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊,
            if ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (t : ℝ) then (√(n : ℝ))⁻¹ * x k else 0 := by
        apply Finset.sum_congr rfl
        intro k hk
        have hcond : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (t : ℝ) := by
          apply (Nat.le_floor_iff hq).1
          exact Finset.mem_range.1 hk
        exact (ite_eq_left hcond).symm
      _ = ∑ k ∈ Finset.range n,
            if ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (t : ℝ) then (√(n : ℝ))⁻¹ * x k else 0 := by
        apply Finset.sum_subset (Finset.range_subset_range.2 hfloor)
        intro k hk hkf
        have hnot : ¬ ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) * (t : ℝ) := by
          intro h
          have hk' : k + 1 ≤ ⌊(n : ℝ) * (t : ℝ)⌋₊ := (Nat.le_floor_iff hq).2 h
          exact hkf (Finset.mem_range.2 (Nat.lt_of_succ_le hk'))
        exact ite_eq_right hnot
  rw [heq]
  exact hstep

/-- A Brownian motion has a measurable càdlàg version on `[0, 1]`, almost surely equal to the
original process at all times together. -/
theorem exists_cadlagMap_of_isBrownianReal {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) :
    ∃ B : Ω → CadlagMap I ℝ, Measurable B ∧
      ∀ᵐ ω ∂P, ∀ t : I, B ω t = W (unitInterval.toNNReal t) ω := by
  let _ : IsProbabilityMeasure P := hW.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨Y, hYm, hYc, -, hY⟩ := Kallenberg.Internal.Brownian.exists_continuous_modification hW
  have hto : Continuous unitInterval.toNNReal := by
    apply Continuous.congr (continuous_real_toNNReal.comp continuous_subtype_val)
    intro t
    exact Real.toNNReal_of_nonneg t.2.1
  let B : Ω → CadlagMap I ℝ := fun ω ↦
    ⟨fun t ↦ Y (unitInterval.toNNReal t) ω, ((hYc ω).comp hto).isCadlag⟩
  refine ⟨B, measurable_cadlagMap_iff.2 fun t ↦ hYm _, ?_⟩
  filter_upwards [hY] with ω hω t
  exact hω _

/-- For `r > 0`, the Brownian scaling `u ↦ r⁻¹ᐟ² W (r u)` has a measurable càdlàg version on
`[0, 1]`, with the law of the given càdlàg version of any other Brownian motion. -/
theorem exists_cadlagMap_scaled {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    {V : ℝ≥0 → Ω' → ℝ} (hV : IsBrownianReal V P') {B : Ω' → CadlagMap I ℝ}
    (hB : ∀ᵐ ω ∂P', ∀ t : I, B ω t = V (unitInterval.toNNReal t) ω)
    {r : ℝ≥0} (hr : 0 < r) :
    ∃ Y : Ω → CadlagMap I ℝ, Measurable Y ∧ IdentDistrib Y B P P' ∧
      ∀ᵐ ω ∂P, ∀ t : I, Y ω t = (√(r : ℝ))⁻¹ * W (r * unitInterval.toNNReal t) ω := by
  let _ : IsProbabilityMeasure P := hW.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let _ : IsProbabilityMeasure P' := hV.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hr0 : r ≠ 0 := hr.ne'
  obtain ⟨Y, hYm, hYc, -, hY⟩ :=
    Kallenberg.Internal.Brownian.exists_continuous_modification (hW.smul hr0)
  obtain ⟨Z, hZm, hZc, -, hZ⟩ := Kallenberg.Internal.Brownian.exists_continuous_modification hV
  have hYpre : IsPreBrownianReal Y P :=
    (hW.smul hr0).toIsPreBrownianReal.congr fun t ↦ by
      filter_upwards [hY] with ω hω using (hω t).symm
  have hZpre : IsPreBrownianReal Z P' := hV.toIsPreBrownianReal.congr fun t ↦ by
    filter_upwards [hZ] with ω hω using (hω t).symm
  have hto : Continuous unitInterval.toNNReal := by
    apply Continuous.congr (continuous_real_toNNReal.comp continuous_subtype_val)
    intro t
    exact Real.toNNReal_of_nonneg t.2.1
  let A : Ω → CadlagMap I ℝ := fun ω ↦
    ⟨fun t ↦ Y (unitInterval.toNNReal t) ω, ((hYc ω).comp hto).isCadlag⟩
  have hAm : Measurable A := measurable_cadlagMap_iff.2 fun t ↦ hYm _
  have hBm : AEMeasurable B P' := by
    rw [aemeasurable_cadlagMap_iff]
    intro t
    apply (hV.toIsPreBrownianReal.aemeasurable _).congr
    filter_upwards [hB] with ω hω using (hω t).symm
  refine ⟨A, hAm, ?_, ?_⟩
  · apply identDistrib_cadlagMap hAm.aemeasurable hBm
    intro J
    have hYZ : IdentDistrib (fun ω (t : I) ↦ Y (unitInterval.toNNReal t) ω)
        (fun ω (t : I) ↦ Z (unitInterval.toNNReal t) ω) P P' := by
      apply Kallenberg.Internal.Brownian.identDistrib_of_covariance_eq
          (fun t ↦ hYm _) (fun t ↦ hZm _)
      · simpa only [Function.comp_def] using
          hYpre.isGaussianProcess.comp_right unitInterval.toNNReal
      · simpa only [Function.comp_def] using
          hZpre.isGaussianProcess.comp_right unitInterval.toNNReal
      · intro t
        rw [hYpre.integral_eval, hZpre.integral_eval]
      · intro s t
        rw [hYpre.covariance_eval, hZpre.covariance_eval]
    have hJYZ : IdentDistrib (fun ω (t : J) ↦ Y (unitInterval.toNNReal t) ω)
        (fun ω (t : J) ↦ Z (unitInterval.toNNReal t) ω) P P' := by
      simpa only [Function.comp_def, Finset.restrict_def] using
        hYZ.comp (Finset.measurable_restrict J)
    have hBZ : IdentDistrib (fun ω (t : J) ↦ B ω t)
        (fun ω (t : J) ↦ Z (unitInterval.toNNReal t) ω) P' P' := by
      apply IdentDistrib.of_ae_eq
      · exact aemeasurable_pi_iff.2 fun t ↦ (aemeasurable_cadlagMap_iff.1 hBm t)
      · filter_upwards [hB, hZ] with ω hBω hZω
        funext t
        exact (hBω t).trans (hZω _).symm
    simpa only [A, CadlagMap.coe_mk] using hJYZ.trans hBZ.symm
  · filter_upwards [hY] with ω hω t
    exact hω _

private lemma iSup_edist_scaled_sum_range_sub_le {Ω : Type*} (ξ : ℕ → Ω → ℝ)
    (W : ℝ≥0 → Ω → ℝ) (n : ℕ) (hn : 0 < n) (ω : Ω) :
    (⨆ t : I, edist ((√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range ⌊n * (t : ℝ)⌋₊, ξ k ω)
      ((√(n : ℝ))⁻¹ * W ((n : ℝ≥0) * unitInterval.toNNReal t) ω)) ≤
        runningSup (fun s ω ↦ ∑ k ∈ Finset.range ⌊s⌋₊, ξ k ω - W s ω) n ω /
          ENNReal.ofReal √(n : ℝ) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  refine iSup_le fun t ↦ ?_
  have hq : 0 ≤ (n : ℝ) * (t : ℝ) := mul_nonneg hnR.le t.2.1
  let s : ℝ≥0 := (n : ℝ≥0) * unitInterval.toNNReal t
  have hsval : (s : ℝ) = (n : ℝ) * (t : ℝ) := by
    simp [s, unitInterval.coe_toNNReal]
  have hsn : s ≤ (n : ℝ≥0) := by
    apply mul_le_of_le_one_right zero_le
    rw [← NNReal.coe_le_coe]
    simpa [unitInterval.coe_toNNReal] using t.2.2
  have hfloor : ⌊(n : ℝ) * (t : ℝ)⌋₊ = ⌊s⌋₊ := by
    symm
    apply (Nat.floor_eq_iff hq).2
    constructor
    · rw [← hsval]
      exact_mod_cast Nat.floor_le (R := ℝ≥0) zero_le
    · rw [← hsval]
      exact_mod_cast Nat.lt_floor_add_one s
  have hrun : ENNReal.ofReal |(∑ k ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, ξ k ω) - W s ω| ≤
      runningSup (fun s ω ↦ ∑ k ∈ Finset.range ⌊s⌋₊, ξ k ω - W s ω) n ω := by
    rw [← Real.enorm_eq_ofReal_abs, hfloor]
    unfold runningSup
    exact le_iSup₂ (f := fun s (_ : s ≤ (n : ℝ≥0)) ↦
      ‖(∑ k ∈ Finset.range ⌊s⌋₊, ξ k ω) - W s ω‖ₑ) s hsn
  calc
    edist ((√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range ⌊n * (t : ℝ)⌋₊, ξ k ω)
        ((√(n : ℝ))⁻¹ * W ((n : ℝ≥0) * unitInterval.toNNReal t) ω) =
        ENNReal.ofReal ((√(n : ℝ))⁻¹ *
          |(∑ k ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, ξ k ω) - W s ω|) := by
      rw [edist_dist, Real.dist_eq, ← mul_sub, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    _ = ENNReal.ofReal |(∑ k ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊, ξ k ω) - W s ω| /
        ENNReal.ofReal √(n : ℝ) := by
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 hnR), div_eq_mul_inv, mul_comm]
    _ ≤ runningSup (fun s ω ↦ ∑ k ∈ Finset.range ⌊s⌋₊, ξ k ω - W s ω) n ω /
        ENNReal.ofReal √(n : ℝ) := ENNReal.div_le_div_right hrun _

/-- Check of the hypotheses on the paths in [kallenberg2021], Theorem 22.9: the rescaled partial
sums have càdlàg paths on `[0, 1]`, and a Brownian motion agrees on `[0, 1]`, almost surely at all
times, with a measurable random càdlàg path. -/
theorem isCadlag_sum_range_and_exists_cadlagMap_of_isBrownianReal
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} :
    (∀ (x : ℕ → ℝ) (n : ℕ), IsCadlag fun t : I ↦ (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range ⌊n * (t : ℝ)⌋₊, x k) ∧
      ∀ W : ℝ≥0 → Ω → ℝ, IsBrownianReal W P →
        ∃ B : Ω → CadlagMap I ℝ, Measurable B ∧
          ∀ᵐ ω ∂P, ∀ t : I, B ω t = W (unitInterval.toNNReal t) ω :=
  ⟨isCadlag_sum_range, fun _ hW ↦ exists_cadlagMap_of_isBrownianReal hW⟩

/-- [kallenberg2021], Theorem 22.9 (Donsker): measurable functionals of the rescaled random walk,
continuous at almost every Brownian path for the uniform topology, converge in distribution. -/
theorem tendstoInDistribution_comp_sum_range_of_isBrownianReal
    {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) (hmean : ∫ ω, ξ 0 ω ∂P = 0)
    (hvar : ∫ ω, ξ 0 ω ^ 2 ∂P = 1) {X : ℕ → Ω → CadlagMap I ℝ}
    (hX : ∀ n, ∀ᵐ ω ∂P, ∀ t : I,
      X n ω t = (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range ⌊n * (t : ℝ)⌋₊, ξ k ω)
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') {B : Ω' → CadlagMap I ℝ}
    (hB : ∀ᵐ ω ∂P', ∀ t : I, B ω t = W (unitInterval.toNNReal t) ω)
    {f : CadlagMap I ℝ → ℝ} (hf : Measurable f)
    (hfB : ∀ᵐ ω ∂P', @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ f (B ω)) :
    TendstoInDistribution (fun n ω ↦ f (X n ω)) atTop (fun ω ↦ f (B ω)) (fun _ ↦ P) P' := by
  have hBm : AEMeasurable B P' := by
    rw [aemeasurable_cadlagMap_iff]
    intro t
    apply (hW.toIsPreBrownianReal.aemeasurable _).congr
    filter_upwards [hB] with ω hω using (hω t).symm
  have hXmeas (n : ℕ) : AEMeasurable (X n) P := by
    rw [aemeasurable_cadlagMap_iff]
    intro t
    have hform : AEMeasurable (fun ω ↦ (√(n : ℝ))⁻¹ *
        ∑ k ∈ Finset.range ⌊n * (t : ℝ)⌋₊, ξ k ω) P :=
      (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hident k).aemeasurable_fst).const_mul _
    apply hform.congr
    filter_upwards [hX n] with ω hω using (hω t).symm
  have hXf (n : ℕ) : AEMeasurable (fun ω ↦ f (X n ω)) P := hf.comp_aemeasurable (hXmeas n)
  obtain ⟨Ω₁, m₁, P₁, π, V, hP₁, hπ, -, hV, happrox, -⟩ :=
    exists_isBrownianReal_tendstoInMeasure_and_ae_tendsto_sum_range hindep hident hmean hvar
  let _ : IsProbabilityMeasure P₁ := hP₁
  have hYexists (n : ℕ) : ∃ Y : Ω₁ → CadlagMap I ℝ, Measurable Y ∧ IdentDistrib Y B P₁ P' ∧
      (n = 0 ∨ ∀ᵐ ω ∂P₁, ∀ t : I,
        Y ω t = (√(n : ℝ))⁻¹ * V ((n : ℝ≥0) * unitInterval.toNNReal t) ω) := by
    by_cases hn : n = 0
    · obtain ⟨Y, hYm, hYlaw, -⟩ :=
        exists_cadlagMap_scaled hV hW hB (r := 1) zero_lt_one
      exact ⟨Y, hYm, hYlaw, Or.inl hn⟩
    · obtain ⟨Y, hYm, hYlaw, hYeq⟩ := exists_cadlagMap_scaled hV hW hB
        (r := (n : ℝ≥0)) (by exact_mod_cast Nat.pos_of_ne_zero hn)
      exact ⟨Y, hYm, hYlaw, Or.inr hYeq⟩
  choose Y hYm hYlaw hYeq using hYexists
  have hXπ (n : ℕ) : AEMeasurable (fun ω ↦ X n (π ω)) P₁ := by
    simpa only [Function.comp_def] using
      (hXmeas n).comp_quasiMeasurePreserving hπ.quasiMeasurePreserving
  have hD (ε : ℝ≥0∞) (hε : 0 < ε) : Tendsto (fun n : ℕ ↦ P₁ {ω | ε ≤
      runningSup (fun s ω ↦ ∑ k ∈ Finset.range ⌊s⌋₊, ξ k (π ω) - V s ω) n ω /
        ENNReal.ofReal √(n : ℝ)}) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ (n : ℝ≥0)) atTop atTop := tendsto_natCast_atTop_atTop
    have h := (happrox.comp hnat) ε hε
    simpa only [Function.comp_def, ENNReal.edist_zero_right, NNReal.coe_natCast] using h
  have hsub (n : ℕ) (hn : 0 < n) (ε : ℝ≥0∞) :
      {ω | ε ≤ ⨆ t, edist (X n (π ω) t) (Y n ω t)} ≤ᵐ[P₁]
        {ω | ε ≤ runningSup (fun s ω ↦ ∑ k ∈ Finset.range ⌊s⌋₊, ξ k (π ω) - V s ω) n ω /
          ENNReal.ofReal √(n : ℝ)} := by
    have hYω : ∀ᵐ ω ∂P₁, ∀ t : I,
        Y n ω t = (√(n : ℝ))⁻¹ * V ((n : ℝ≥0) * unitInterval.toNNReal t) ω :=
      (hYeq n).resolve_left hn.ne'
    filter_upwards [hπ.quasiMeasurePreserving.ae (hX n), hYω] with ω hXω hYω
    intro hmem
    apply hmem.trans
    simp only [hXω, hYω]
    exact iSup_edist_scaled_sum_range_sub_le (fun k ω ↦ ξ k (π ω)) V n hn ω
  have hXY : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n ↦ P₁ {ω | ε ≤
      ⨆ t, edist (X n (π ω) t) (Y n ω t)}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hD ε hε)
      (Eventually.of_forall fun n ↦ zero_le) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact measure_mono_ae (hsub n hn ε)
  have hDistExt : TendstoInDistribution (fun n ω ↦ f (X n (π ω))) atTop (fun ω ↦ f (B ω))
      (fun _ : ℕ ↦ P₁) P' :=
    tendstoInDistribution_comp_of_tendstoInMeasure_iSup_edist hXπ hYlaw hXY hf hfB
  have hmapf (n : ℕ) : P₁.map (fun ω ↦ f (X n (π ω))) = P.map (fun ω ↦ f (X n ω)) := by
    have hg : AEMeasurable (fun ω ↦ f (X n ω)) (P₁.map π) := by
      rw [hπ.map_eq]
      exact hXf n
    have hmap := hg.map_map_of_aemeasurable hπ.measurable.aemeasurable
    rw [hπ.map_eq] at hmap
    simpa only [Function.comp_def] using hmap.symm
  refine ⟨hXf, hf.comp_aemeasurable hBm, ?_⟩
  have hseq : (fun n ↦ (⟨P.map (fun ω ↦ f (X n ω)), inferInstance⟩ : ProbabilityMeasure ℝ)) =
      (fun n ↦ (⟨P₁.map (fun ω ↦ f (X n (π ω))), inferInstance⟩ : ProbabilityMeasure ℝ)) := by
    funext n
    apply Subtype.ext
    exact (hmapf n).symm
  rw [hseq]
  exact hDistExt.tendsto

/-- [kallenberg2021], Theorem 22.9 (Donsker), as convergence of càdlàg processes for the
locally uniform topology on `[0, 1]`. -/
theorem tendstoLocallyUniformlyInDistribution_sum_range_of_isBrownianReal
    {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ξ : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P) (hmean : ∫ ω, ξ 0 ω ∂P = 0)
    (hvar : ∫ ω, ξ 0 ω ^ 2 ∂P = 1) {X : ℕ → Ω → CadlagMap I ℝ}
    (hX : ∀ n, ∀ᵐ ω ∂P, ∀ t : I,
      X n ω t = (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range ⌊n * (t : ℝ)⌋₊, ξ k ω)
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') {B : Ω' → CadlagMap I ℝ}
    (hB : ∀ᵐ ω ∂P', ∀ t : I, B ω t = W (unitInterval.toNNReal t) ω) :
    TendstoLocallyUniformlyInDistribution X atTop B (fun _ ↦ P) P' := by
  have hBm : AEMeasurable B P' := by
    rw [aemeasurable_cadlagMap_iff]
    intro t
    apply (hW.toIsPreBrownianReal.aemeasurable _).congr
    filter_upwards [hB] with ω hω using (hω t).symm
  have hXmeas (n : ℕ) : AEMeasurable (X n) P := by
    rw [aemeasurable_cadlagMap_iff]
    intro t
    have hform : AEMeasurable (fun ω ↦ (√(n : ℝ))⁻¹ *
        ∑ k ∈ Finset.range ⌊n * (t : ℝ)⌋₊, ξ k ω) P :=
      (Finset.aemeasurable_fun_sum _ fun k _ ↦ (hident k).aemeasurable_fst).const_mul _
    apply hform.congr
    filter_upwards [hX n] with ω hω using (hω t).symm
  refine ⟨hXmeas, hBm, ?_⟩
  intro f hf hfc hfb
  have hfB : ∀ᵐ ω ∂P', @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ f (B ω) :=
    ae_of_all _ fun ω ↦
      @Continuous.continuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _ f (B ω) hfc
  have hDist := tendstoInDistribution_comp_sum_range_of_isBrownianReal hindep hident hmean hvar
    hX hW hB hf hfB
  obtain ⟨C, hC⟩ := hfb
  let x0 : CadlagMap I ℝ := ⟨fun _ ↦ 0, IsCadlag.const⟩
  have hC0 : 0 ≤ C := (abs_nonneg (f x0)).trans (hC x0)
  let g : ℝ → ℝ := fun x ↦ max (-C) (min C x)
  have hgc : Continuous g := continuous_const.max (continuous_const.min continuous_id)
  have hgb : ∀ x, ‖g x‖ ≤ C := by
    intro x
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hgf (x : CadlagMap I ℝ) : g (f x) = f x := by
    obtain ⟨hlo, hhi⟩ := abs_le.1 (hC x)
    simp only [g, min_eq_right hhi, max_eq_right hlo]
  let G : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hgc C hgb
  have hInt := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hDist.forall_aemeasurable hDist.aemeasurable_limit).1 hDist G
  change Tendsto (fun n ↦ ∫ ω, g (f (X n ω)) ∂P) atTop (𝓝 (∫ ω, g (f (B ω)) ∂P')) at hInt
  simpa only [hgf] using hInt

end Kallenberg.Internal.FunctionalConvergence
