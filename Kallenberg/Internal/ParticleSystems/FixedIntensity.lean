/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.KernelTransformComposition
public import Kallenberg.Internal.ErgodicTheory.VagueSmoothingConvergence
public import Kallenberg.ParticleSystems.InvariantScattering
-- `import all` for the private `tendsto_integral_expNeg_mul_indicator`
import all Kallenberg.Internal.PointProcesses.KernelTransformComposition
-- `import all` for the private `isAsymptoticallyInvariant_map_neg`
import all Kallenberg.Internal.ErgodicTheory.VagueSmoothingConvergence
import Kallenberg.Internal.Renewal.RenewalMeasure
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.PointProcesses.LaplaceTransforms
import Kallenberg.PointProcesses.CoxAndThinning
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.Internal.ErgodicTheory.ExtendedValueConvergenceChecks
import Kallenberg.Internal.ErgodicTheory.WeightFunctionVariation
import Kallenberg.Internal.ErgodicTheory.SamplingUnitCube
import Kallenberg.ErgodicTheory.InvariantSmoothing
import Kallenberg.ErgodicTheory.SampleAverages
import Kallenberg.Internal.VagueConvergence.CoxTransformContinuity
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Auxiliary results: Finiteness and law of a fixed process

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ConstantVelocities`.

Let the Laplace functional of a stationary random measure `ξ` be unchanged by independent
displacements of law `σ^{*n}`, for every `n`, where `σ` is non-lattice. The Laplace functional of
`ξ` is then the limit of the ones of Cox processes directed by `ξ ∗ σ^{*n}`. Tested on the unit
cube, this shows that the sample intensity is almost surely finite; tested on continuous functions,
it identifies the law of `ξ` as a mixed Poisson law. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.FixedIntensity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {d : ℕ}

local notation "D" => EuclideanSpace ℝ (Fin d)

/-- If the Laplace functional of `ξ` at `f` is unchanged by the scatterings of law `σ^{*n}`, and if
the integrals of `1 - e^{-f}` for `ξ ∗ σ^{*n}` converge to `Z` in probability, then this Laplace
functional is `E e^{-Z}`. -/
private lemma integral_expNeg_eq_of_tendsto [NeZero d] {ξ : Ω → Measure D} (hξ : Measurable ξ) {σ : Measure D} [IsProbabilityMeasure σ]
    (hs : IsNonLattice σ) {f : D → ℝ≥0} (hf : Measurable f) (hb : Bornology.IsBounded (Function.support f))
    (hi : ∀ n : ℕ, (∫ ω, ENNReal.expNeg (∫⁻ y, f y ∂ξ ω) ∂P) =
      ∫ ω, ENNReal.expNeg (∫⁻ x, ENNReal.negLog (∫ y, ENNReal.expNeg (f y) ∂displacementKernel (σ.convPower n) x) ∂ξ ω) ∂P)
    {Z : Ω → ℝ≥0∞}
    (hZ : TendstoInMeasureENNReal (fun (n : ℕ) ω ↦ ∫⁻ y, ENNReal.ofReal (1 - ENNReal.expNeg (f y)) ∂(ξ ω ∗ σ.convPower n)) atTop Z P) :
    ∫ ω, ENNReal.expNeg (∫⁻ y, f y ∂ξ ω) ∂P = ∫ ω, ENNReal.expNeg (Z ω) ∂P := by
  have hprob := Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower σ
  have hinv := (Kallenberg.Internal.ParticleSystems.isWeaklyAsymptoticallyInvariant_convPower_iff_isNonLattice σ).2 hs
  have hh : Measurable fun y ↦ ENNReal.ofReal (1 - ENNReal.expNeg (f y)) :=
    (measurable_const.sub (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp hf.coe_nnreal_ennreal)).ennreal_ofReal
  have hclose := LaplaceError.close (P := P) hξ (ν := fun n : ℕ ↦ σ.convPower n)
    (fun B hm hB ↦ SmallArrivals.escape (Or.inl hinv) hm hB) hf hb
  have hlim := VagueScatter.expected (fun n : ℕ ↦ (Measure.measurable_lintegral hh).comp
    ((Kallenberg.Internal.ErgodicTheory.measurable_conv_right (σ.convPower n)).comp hξ)) hZ
  have hsum := hclose.add hlim
  simp only [Function.comp_apply, sub_add_cancel, zero_add] at hsum
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ ?_) hsum
  exact hi n

/-- The masses `(ξ ∗ σ^{*n}) [0, 1)^d` converge in probability to the sample intensity of `ξ`, which
may be infinite. -/
private lemma tendsto_conv_euclideanCube {ξ : Ω → Measure D} (hξ : IsStationaryRandomMeasure ξ P) {σ : Measure D} [IsProbabilityMeasure σ]
    (hs : IsNonLattice σ) :
    TendstoInMeasureENNReal (fun (n : ℕ) ω ↦ (ξ ω ∗ σ.convPower n) (Kallenberg.euclideanCube 1)) atTop (sampleIntensity ξ P) P := by
  have hprob := Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower σ
  have hinv := (Kallenberg.Internal.ParticleSystems.isWeaklyAsymptoticallyInvariant_convPower_iff_isNonLattice σ).2 hs
  set C : Set D := Kallenberg.euclideanCube 1 with hCdef
  have hC : MeasurableSet C := Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
  have hC1 : volume C = 1 := Kallenberg.Internal.ErgodicTheory.volume_euclideanCube_one d
  have hρ : IsProbabilityMeasure (volume.restrict C) := Kallenberg.Internal.ErgodicTheory.isProbabilityMeasure_restrict_of_volume_eq_one hC1
  let τ : ℕ → Measure D := fun n ↦ (σ.convPower n).map fun x ↦ -x
  have hτ (n : ℕ) : IsProbabilityMeasure (τ n) := (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
  let w : ℕ → D → ℝ≥0 := fun n x ↦ (τ n {y | x - y ∈ C}).toNNReal
  have hw (n : ℕ) (x : D) : (w n x : ℝ≥0∞) = τ n {y | x - y ∈ C} := ENNReal.coe_toNNReal (measure_ne_top _ _)
  have hweight (n : ℕ) : IsWeightFunction (w n) :=
    ⟨(Kallenberg.Internal.ErgodicTheory.measurable_conv_restrict_apply hC (τ n)).ennreal_toNNReal, by
      simp only [hw]
      exact Kallenberg.Internal.ErgodicTheory.lintegral_conv_restrict_apply_eq_one hC hC1 (τ n)⟩
  let α : Measure D := (volume.restrict C).map fun x ↦ -x
  have hα : IsProbabilityMeasure α := (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
  have hαac : α ≪ volume := by
    have h := (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (μ := (volume : Measure D)) (s := C))).map
      (measurable_neg (G := D))
    have hneg : (volume : Measure D).map (Neg.neg : D → D) = volume := (Measure.measurePreserving_neg (volume : Measure D)).map_eq
    rwa [hneg] at h
  have hαmap : (α.map fun x ↦ -x) = volume.restrict C := by
    change (((volume.restrict C).map fun x ↦ -x).map fun x ↦ -x) = _
    rw [Measure.map_map measurable_neg measurable_neg]
    simp
  have hdensity (n : ℕ) : volume.withDensity (fun x ↦ (w n x : ℝ≥0∞)) = (σ.convPower n ∗ α).map fun x ↦ -x := by
    simp only [hw]
    rw [← Kallenberg.Internal.ErgodicTheory.conv_restrict_eq_withDensity hC (τ n)]
    have h := Measure.map_conv_addMonoidHom (μ := σ.convPower n) (ν := α) negAddMonoidHom measurable_neg
    change (σ.convPower n ∗ α).map (fun x ↦ -x) = (σ.convPower n).map (fun x ↦ -x) ∗ α.map (fun x ↦ -x) at h
    rw [h, hαmap]
  have hwinv : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (w n x : ℝ≥0∞)) atTop := by
    simp only [hdensity]
    exact Kallenberg.Internal.ErgodicTheory.isAsymptoticallyInvariant_map_neg (hinv.2 α inferInstance hαac)
  have hmain := Kallenberg.tendstoInMeasureENNReal_lintegral_sampleIntensity hξ hweight hwinv
  have heq (n : ℕ) (ω : Ω) : (ξ ω ∗ σ.convPower n) C = ∫⁻ x, w n x ∂ξ ω := by
    rw [← lintegral_indicator_one hC, Measure.lintegral_conv (measurable_one.indicator hC)]
    refine lintegral_congr fun x ↦ ?_
    have hset : MeasurableSet {y : D | x - y ∈ C} := (measurable_const.sub measurable_id) hC
    have hpre : (fun y : D ↦ -y) ⁻¹' {y | x - y ∈ C} = (x + ·) ⁻¹' C := by
      ext y
      simp
    rw [hw, Measure.map_apply measurable_neg hset, hpre, ← lintegral_indicator_one (measurable_const_add x hC)]
    rfl
  simpa only [heq] using hmain

/-- For a law `Q` of random measures, the second marginal of `Q ⊗ poissonKernel` is a random measure
with the Laplace functional of the mixed Poisson law, stated here for a random measure `η` with law
`Q`. -/
private lemma isRandomMeasure_and_integral_expNeg_poisson {η : Ω → Measure D} (hη : IsRandomMeasure η P) :
    IsProbabilityMeasure (P.map η ⊗ₘ poissonKernel D) ∧
      IsRandomMeasure (Prod.snd : Measure D × Measure D → Measure D) (P.map η ⊗ₘ poissonKernel D) ∧
      ∀ f : D → ℝ≥0, IsVagueTestFunction f →
        ∫ z, ENNReal.expNeg (∫⁻ s, f s ∂z.2) ∂(P.map η ⊗ₘ poissonKernel D) =
          ∫ ω, ENNReal.expNeg (∫⁻ s, (Real.toNNReal (1 - Real.exp (-(f s : ℝ))) : ℝ≥0∞) ∂η ω) ∂P := by
  have hPK : IsMarkovKernel (poissonKernel D) := (Kallenberg.isPoissonKernel_poissonKernel (S := D)).1.isMarkovKernel
  have hQ : IsProbabilityMeasure (P.map η) := (Measure.isProbabilityMeasure_map_iff hη.measurable.aemeasurable).2 inferInstance
  have hbf : ∀ᵐ μ ∂P.map η, μ.IsBoundedlyFinite := by
    rw [ae_map_iff hη.measurable.aemeasurable BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite]
    exact hη.ae_isBoundedlyFinite
  obtain ⟨hlaw, hcox⟩ := Kallenberg.isCoxProcess_snd_fst (P.map η) hbf
  refine ⟨inferInstance, (Kallenberg.isPointProcess_of_isCoxProcess hcox).toIsRandomMeasure, fun f hf ↦ ?_⟩
  have h := Kallenberg.Internal.VagueConvergence.integral_expNeg_add_of_isCoxProcess hcox hf
    (Kallenberg.Internal.VagueConvergence.isVagueTestFunction_zero (S := D))
  have hg : Measurable fun s ↦ (Real.toNNReal (1 - Real.exp (-(f s : ℝ))) : ℝ≥0∞) := by
    have := hf.continuous.measurable
    fun_prop
  have hid : IdentDistrib (Prod.fst : Measure D × Measure D → Measure D) η (P.map η ⊗ₘ poissonKernel D) P :=
    ⟨measurable_fst.aemeasurable, hη.measurable.aemeasurable, hlaw.map_eq⟩
  have h2 := (hid.comp (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (Measure.measurable_lintegral hg))).integral_eq
  simp only [ENNReal.coe_zero, lintegral_zero, add_zero] at h
  exact h.trans h2

/-- Let `ξ` be a stationary random measure on `ℝ^d`, `d ≥ 1`, whose Laplace functional is unchanged
by independent displacements of law `σ^{*n}`, for every `n`, where `σ` is a non-lattice law. Then
the sample intensity `ξ̄` is almost surely finite, and `ξ` has the law of a Poisson process with the
random intensity `ξ̄ λ^d`. -/
theorem mixture [NeZero d] {ξ : Ω → Measure D} (hξ : IsStationaryRandomMeasure ξ P)
    {σ : Measure D} [IsProbabilityMeasure σ] (hs : IsNonLattice σ)
    (hi : ∀ (n : ℕ) (f : D → ℝ≥0∞), Measurable f →
        (∫ ω, ENNReal.expNeg (∫⁻ y, f y ∂ξ ω) ∂P) =
        ∫ ω, ENNReal.expNeg (∫⁻ x, ENNReal.negLog
          (∫ y, ENNReal.expNeg (f y) ∂displacementKernel (σ.convPower n) x) ∂ξ ω) ∂P) :
    (∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) ∧
      P.map ξ = (P.map fun ω ↦ sampleIntensity ξ P ω • (volume : Measure D)).bind (poissonKernel D) := by
  have hprob := Kallenberg.Internal.Renewal.isProbabilityMeasure_convPower σ
  have hinv := (Kallenberg.Internal.ParticleSystems.isWeaklyAsymptoticallyInvariant_convPower_iff_isNonLattice σ).2 hs
  have hZm : Measurable (sampleIntensity ξ P) := (Kallenberg.Internal.ErgodicTheory.measurable_sampleIntensity ξ P).mono
    (Kallenberg.Internal.ErgodicTheory.comap_jointInvariants_translate_le hξ.measurable) le_rfl
  have hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞ := by
    set C : Set D := Kallenberg.euclideanCube 1 with hCdef
    have hC : MeasurableSet C := Kallenberg.Internal.Measure.measurableSet_euclideanCube 1
    have hCb : Bornology.IsBounded C := Kallenberg.Internal.ErgodicTheory.isBounded_euclideanCube_one d
    have hSm : MeasurableSet {ω | sampleIntensity ξ P ω < ∞} := hZm measurableSet_Iio
    -- the Laplace transform of the mass of the cube is at most the probability of a finite sample intensity
    have hle (a : ℝ≥0) (ha : 0 < a) :
        ∫ ω, ENNReal.expNeg ((a : ℝ≥0∞) * ξ ω C) ∂P ≤ P.real {ω | sampleIntensity ξ P ω < ∞} := by
      let c : ℝ≥0∞ := ENNReal.ofReal (1 - Real.exp (-(a : ℝ)))
      have hc0 : c ≠ 0 := by
        have h : Real.exp (-(a : ℝ)) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (NNReal.coe_pos.2 ha))
        exact (ENNReal.ofReal_pos.2 (sub_pos.2 h)).ne'
      let f : D → ℝ≥0 := C.indicator fun _ ↦ a
      have hf : Measurable f := measurable_const.indicator hC
      have hfb : Bornology.IsBounded (Function.support f) := hCb.subset Set.support_indicator_subset
      have hfa (μ : Measure D) : ∫⁻ y, f y ∂μ = a * μ C := by
        rw [← lintegral_indicator_const hC]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ C <;> simp [f, hy]
      have hga (μ : Measure D) : ∫⁻ y, ENNReal.ofReal (1 - ENNReal.expNeg (f y)) ∂μ = c * μ C := by
        rw [← lintegral_indicator_const hC]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ C <;> simp [f, hy, c, ENNReal.expNeg_coe, Kallenberg.Internal.PointProcesses.expNeg_zero]
      have hlim : TendstoInMeasureENNReal (fun (n : ℕ) ω ↦ ∫⁻ y, ENNReal.ofReal (1 - ENNReal.expNeg (f y)) ∂(ξ ω ∗ σ.convPower n)) atTop
          (fun ω ↦ c * sampleIntensity ξ P ω) P := by
        simp only [hga]
        exact Kallenberg.Internal.ErgodicTheory.tendstoInMeasureENNReal_const_mul (tendsto_conv_euclideanCube hξ hs) ENNReal.ofReal_lt_top
      have heq := integral_expNeg_eq_of_tendsto hξ.measurable hs hf hfb (fun n ↦ hi n _ hf.coe_nnreal_ennreal) hlim
      simp only [hfa] at heq
      rw [heq, ← integral_indicator_one hSm]
      refine integral_mono (Kallenberg.Internal.LimitTheorems.Lind.integrable_expNeg_comp (hZm.const_mul c))
        ((integrable_const (1 : ℝ)).indicator hSm) fun ω ↦ ?_
      by_cases hω : sampleIntensity ξ P ω < ∞
      · rw [Set.indicator_of_mem (show ω ∈ {ω | sampleIntensity ξ P ω < ∞} from hω)]
        exact Kallenberg.Internal.PointProcesses.expNeg_le_one _
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | sampleIntensity ξ P ω < ∞} from hω)]
        dsimp only
        rw [not_lt_top_iff.1 hω, ENNReal.mul_top hc0, ENNReal.expNeg_top]
    have hone : P.real {ω | ξ ω C ≠ ∞} = 1 := by
      have h : ∀ᵐ ω ∂P, ω ∈ {ω | ξ ω C ≠ ∞} := by
        filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
        exact (hω.measure_lt_top_of_isBounded hCb).ne
      have hm : MeasurableSet {ω | ξ ω C ≠ ∞} :=
        ((Measure.measurable_coe hC).comp hξ.measurable) (measurableSet_singleton ∞).compl
      rw [measureReal_def, (mem_ae_iff_prob_eq_one hm).1 h, ENNReal.toReal_one]
    have hlim := Kallenberg.Internal.PointProcesses.tendsto_integral_expNeg_mul_indicator (Q := P) hξ.measurable hC
    rw [hone] at hlim
    have h1 : 1 ≤ P.real {ω | sampleIntensity ξ P ω < ∞} := le_of_tendsto' hlim fun n ↦ by
      have h := hle ((n + 1 : ℕ) : ℝ≥0)⁻¹ (by positivity)
      simpa using h
    have h2 : P {ω | sampleIntensity ξ P ω < ∞} = 1 := by
      refine le_antisymm prob_le_one ?_
      have h := (ENNReal.ofReal_le_ofReal h1)
      rwa [ENNReal.ofReal_one, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
    exact (mem_ae_iff_prob_eq_one hSm).2 h2
  refine ⟨hfin, ?_⟩
  have hη : IsRandomMeasure (fun ω ↦ sampleIntensity ξ P ω • (volume : Measure D)) P := by
    refine ⟨hZm.smul_measure volume, ?_⟩
    filter_upwards [hfin] with ω hω
    exact ⟨fun B hB ↦ by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top hω hB.measure_lt_top⟩
  have hPK : IsMarkovKernel (poissonKernel D) := (Kallenberg.isPoissonKernel_poissonKernel (S := D)).1.isMarkovKernel
  obtain ⟨hQ, hsnd, hL⟩ := isRandomMeasure_and_integral_expNeg_poisson hη
  have hid : IdentDistrib ξ (Prod.snd : Measure D × Measure D → Measure D) P
      (P.map (fun ω ↦ sampleIntensity ξ P ω • (volume : Measure D)) ⊗ₘ poissonKernel D) := by
    refine Kallenberg.identDistrib_of_integral_expNeg_eq_continuous (fun B hB ↦ ?_) hξ.toIsRandomMeasure hsnd fun f hf hfb hf1 ↦ ?_
    · obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : D)).1 hB
      exact ⟨_, Metric.isOpen_ball, Metric.isBounded_ball, hR⟩
    · have hft : IsVagueTestFunction f := ⟨hf, ⟨1, hf1⟩, hfb⟩
      let g : D → ℝ≥0 := fun s ↦ Real.toNNReal (1 - Real.exp (-(f s : ℝ)))
      have hg : IsVagueTestFunction g := by
        simpa [g] using Kallenberg.Internal.VagueConvergence.isVagueTestFunction_oneSubExpNeg_add hft
          (Kallenberg.Internal.VagueConvergence.isVagueTestFunction_zero (S := D))
      have hfg (y : D) : ENNReal.ofReal (1 - ENNReal.expNeg (f y)) = (g y : ℝ≥0∞) := by
        rw [ENNReal.expNeg_coe, ← ENNReal.ofNNReal_toNNReal]
      have hlim : TendstoInMeasureENNReal (fun (n : ℕ) ω ↦ ∫⁻ y, ENNReal.ofReal (1 - ENNReal.expNeg (f y)) ∂(ξ ω ∗ σ.convPower n)) atTop
          (fun ω ↦ ∫⁻ y, (g y : ℝ≥0∞) ∂(sampleIntensity ξ P ω • (volume : Measure D))) P := by
        simp only [hfg]
        exact Kallenberg.tendstoInMeasureVague_conv_sampleIntensity_smul_volume hξ hfin hinv g hg
      rw [hL f hft]
      exact integral_expNeg_eq_of_tendsto hξ.measurable hs hf.measurable hfb
        (fun n ↦ hi n _ hf.measurable.coe_nnreal_ennreal) hlim
  rw [hid.map_eq, ← Measure.snd_compProd]
  rfl

end Kallenberg.Internal.ParticleSystems.FixedIntensity
