/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.ParticleSystems.RegroupFamilies
-- `import all` for the private `integral_expNeg_bind_step`
import all Kallenberg.Internal.ParticleSystems.RegroupFamilies
import Kallenberg.Internal.ParticleSystems.PoissonOrbit
-- `import all` for the private `lintegral_join_cluster_eq`
import all Kallenberg.Internal.ParticleSystems.PoissonOrbit
import Kallenberg.Internal.LimitTheorems.LindebergFeller
import Kallenberg.Internal.PointProcesses.ExpNeg
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.Internal.VagueConvergence.LaplaceFunctional
import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Auxiliary results: Passing one generation through vague convergence

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterStability`: one
generation of the branching process with a critical, shift invariant cluster kernel is continuous
for the vague convergence in law, along stationary point processes with the same finite intensity.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems.StepContinuity

variable {d : ℕ} {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}

/-! ### The Laplace transform of one cluster, as a function of its root -/

/-- The Laplace transform at `f` of the cluster rooted at `x`. -/
private noncomputable def clusterLaplace (ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d))))
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ m, ENNReal.expNeg (∫⁻ y, f y ∂m) ∂ν x

/-- The exponent `-log E e^{-χ f}` for the cluster `χ` rooted at `x`, as a finite number. -/
private noncomputable def exponent (ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d))))
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0 :=
  Real.toNNReal (-Real.log (clusterLaplace ν f x))

/-- The Laplace transform of the cluster rooted at `x` is computed with the cluster rooted at the
origin. -/
private lemma clusterLaplace_eq (hi : IsShiftInvariantCluster ν) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Measurable f)
    (x : EuclideanSpace ℝ (Fin d)) :
    clusterLaplace ν f x = ∫ m, ENNReal.expNeg (∫⁻ y, f (y + x) ∂m) ∂ν 0 := by
  have hE : Measurable fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦ ENNReal.expNeg (∫⁻ y, f y ∂m) :=
    Internal.PointProcesses.measurable_expNeg.comp (Measure.measurable_lintegral hf.coe_nnreal_ennreal)
  have hx : ν x = (ν 0).map (Measure.translate x) := by simpa using hi 0 x
  rw [clusterLaplace, hx, integral_map (Internal.ErgodicTheory.measurable_translate x).aemeasurable hE.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun m ↦ ?_)
  simp only [Measure.translate]
  rw [lintegral_map hf.coe_nnreal_ennreal (measurable_add_const x)]

/-- The mean measure of a critical cluster is a probability measure. -/
private lemma isProbabilityMeasure_join (hc : IsCriticalCluster ν) (x : EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (ν x).join :=
  ⟨by rw [Measure.join_apply MeasurableSet.univ]; exact hc x⟩

/-- A function at most `1` has a mean at most `1` under a probability measure. -/
private lemma lintegral_coe_le_one {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {f : S → ℝ≥0}
    (h1 : ∀ x, f x ≤ 1) : ∫⁻ y, f y ∂μ ≤ 1 :=
  calc ∫⁻ y, f y ∂μ ≤ ∫⁻ _, 1 ∂μ := lintegral_mono fun y ↦ ENNReal.coe_le_one_iff.2 (h1 y)
    _ = 1 := by simp

/-- The clusters of a critical kernel are almost surely finite. -/
private lemma ae_isFiniteMeasure (hc : IsCriticalCluster ν) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ m ∂ν x, IsFiniteMeasure m := by
  filter_upwards [ae_lt_top (Measure.measurable_coe MeasurableSet.univ) ((hc x).trans_ne ENNReal.one_ne_top)] with m hm
  exact ⟨hm⟩

/-- The Laplace transform of a cluster is a continuous function of its root. -/
private lemma continuous_clusterLaplace (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (hi : IsShiftInvariantCluster ν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Continuous f) (h1 : ∀ x, f x ≤ 1) : Continuous (clusterLaplace ν f) := by
  have := hν.isMarkovKernel
  rw [show clusterLaplace ν f = fun x ↦ ∫ m, ENNReal.expNeg (∫⁻ y, f (y + x) ∂m) ∂ν 0 from
    funext (clusterLaplace_eq hi hf.measurable)]
  have hm (x : EuclideanSpace ℝ (Fin d)) : Measurable fun y ↦ (f (y + x) : ℝ≥0∞) :=
    (hf.measurable.comp (measurable_add_const x)).coe_nnreal_ennreal
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun x ↦
      (Internal.PointProcesses.measurable_expNeg.comp (Measure.measurable_lintegral (hm x))).aestronglyMeasurable
  · refine Eventually.of_forall fun x ↦ ae_of_all _ fun m ↦ ?_
    rw [Real.norm_of_nonneg (Internal.PointProcesses.expNeg_nonneg _)]
    exact Internal.PointProcesses.expNeg_le_one _
  · filter_upwards [ae_isFiniteMeasure hc 0] with m hfin
    refine (Internal.PointProcesses.continuous_expNeg.tendsto _).comp ?_
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ≥0∞)) (Eventually.of_forall hm)
      (Eventually.of_forall fun x ↦ ae_of_all _ fun y ↦ by exact_mod_cast h1 (y + x)) (by simp) (ae_of_all _ fun y ↦ ?_)
    exact (ENNReal.continuous_coe.comp (hf.comp (continuous_const.add continuous_id))).tendsto x₀

/-- Jensen's inequality for the Laplace transform of a cluster: it is at least `e^{-E χ f}`. -/
private lemma exp_neg_le_clusterLaplace (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Measurable f) (h1 : ∀ x, f x ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    Real.exp (-(∫⁻ y, f y ∂(ν x).join).toReal) ≤ clusterLaplace ν f x := by
  have := hν.isMarkovKernel
  have := isProbabilityMeasure_join hc x
  have hF : Measurable fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦ ∫⁻ y, f y ∂m :=
    Measure.measurable_lintegral hf.coe_nnreal_ennreal
  have hj : ∫⁻ m, ∫⁻ y, f y ∂m ∂ν x = ∫⁻ y, f y ∂(ν x).join :=
    (Measure.lintegral_join hf.coe_nnreal_ennreal.aemeasurable).symm
  have hle : ∫⁻ y, f y ∂(ν x).join ≤ 1 := lintegral_coe_le_one h1
  have hne : ∫⁻ m, ∫⁻ y, f y ∂m ∂ν x ≠ ∞ := hj ▸ ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hfin : ∀ᵐ m ∂ν x, ∫⁻ y, f y ∂m < ∞ := ae_lt_top hF hne
  have hexp : (fun m : Measure (EuclideanSpace ℝ (Fin d)) ↦ ENNReal.expNeg (∫⁻ y, f y ∂m)) =ᵐ[ν x]
      Real.exp ∘ fun m ↦ -(∫⁻ y, f y ∂m).toReal := by
    filter_upwards [hfin] with m hm
    simp [ENNReal.expNeg, hm.ne]
  have h := convexOn_exp.map_integral_le (μ := ν x) (f := fun m ↦ -(∫⁻ y, f y ∂m).toReal)
    Real.continuous_exp.continuousOn isClosed_univ (by simp) (integrable_toReal_of_lintegral_ne_top hF.aemeasurable hne).neg
    ((Internal.LimitTheorems.Lind.integrable_expNeg_comp hF).congr hexp)
  rw [integral_neg, integral_toReal hF.aemeasurable hfin, hj] at h
  exact h.trans_eq (integral_congr_ae hexp).symm

/-- The Laplace transform of a cluster is positive. -/
private lemma clusterLaplace_pos (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Measurable f) (h1 : ∀ x, f x ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    0 < clusterLaplace ν f x :=
  (Real.exp_pos _).trans_le (exp_neg_le_clusterLaplace hν hc hf h1 x)

/-- The exponent is `-log` of the Laplace transform. -/
private lemma coe_exponent (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Measurable f) (h1 : ∀ x, f x ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    ENNReal.negLog (∫ m, ENNReal.expNeg (∫⁻ y, f y ∂m) ∂ν x) = exponent ν f x := by
  have h := clusterLaplace_pos hν hc hf h1 x
  rw [clusterLaplace] at h
  rw [ENNReal.negLog, ite_eq_right h.not_ge]
  rfl

/-- The exponent is continuous. -/
private lemma continuous_exponent (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (hi : IsShiftInvariantCluster ν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Continuous f) (h1 : ∀ x, f x ≤ 1) : Continuous (exponent ν f) :=
  continuous_real_toNNReal.comp
    ((continuous_clusterLaplace hν hc hi hf h1).log fun x ↦ (clusterLaplace_pos hν hc hf.measurable h1 x).ne').neg

/-- The exponent is at most the mean of `χ f`. -/
private lemma exponent_le (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Measurable f) (h1 : ∀ x, f x ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    (exponent ν f x : ℝ≥0∞) ≤ ∫⁻ y, f y ∂(ν x).join := by
  have h := Real.log_le_log (Real.exp_pos _) (exp_neg_le_clusterLaplace hν hc hf h1 x)
  rw [Real.log_exp] at h
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans ENNReal.ofReal_toReal_le

/-- The exponent is at most `1`. -/
private lemma exponent_le_one (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Measurable f) (h1 : ∀ x, f x ≤ 1) (x : EuclideanSpace ℝ (Fin d)) :
    exponent ν f x ≤ 1 := by
  have := isProbabilityMeasure_join hc x
  exact ENNReal.coe_le_one_iff.1 ((exponent_le hν hc hf h1 x).trans (lintegral_coe_le_one h1))

/-- The exponent is integrable for the Lebesgue measure. -/
private lemma lintegral_exponent_lt_top (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (hi : IsShiftInvariantCluster ν)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : IsVagueTestFunction f) (h1 : ∀ x, f x ≤ 1) :
    ∫⁻ x, exponent ν f x < ∞ := by
  have := isProbabilityMeasure_join hc 0
  have hm := hf.continuous.measurable
  have hF : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦ (f (y + x) : ℝ≥0∞)) :=
    (hm.comp (measurable_snd.add measurable_fst)).coe_nnreal_ennreal
  calc ∫⁻ x, exponent ν f x ≤ ∫⁻ x, ∫⁻ y, f (y + x) ∂(ν 0).join :=
        lintegral_mono fun x ↦ (exponent_le hν hc hm h1 x).trans_eq (Kallenberg.Internal.ParticleSystems.PoissonOrbit.lintegral_join_cluster_eq hi hm.coe_nnreal_ennreal x)
    _ = ∫⁻ y, (∫⁻ x, f (y + x)) ∂(ν 0).join := lintegral_lintegral_swap hF.aemeasurable
    _ = ∫⁻ x, f x := by
        simp_rw [lintegral_add_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) fun x ↦ (f x : ℝ≥0∞)]
        simp
    _ < ∞ := Internal.VagueConvergence.lintegral_lt_top_of_isVagueTestFunction hf ⟨fun _ hB ↦ hB.measure_lt_top⟩

/-! ### Laplace functionals and truncation -/

/-- The error in the Laplace functional of a random measure, when the test function `g` is replaced
by a smaller one `g'`, is at most the mean of the omitted part. -/
private lemma abs_integral_expNeg_sub_le {S : Type*} [MeasurableSpace S] {Q : Measure (Measure S)} [IsProbabilityMeasure Q]
    {g g' : S → ℝ≥0} (hg : Measurable g) (hg' : Measurable g') (hle : ∀ x, g' x ≤ g x)
    (hfin : ∫⁻ x, (g x - g' x : ℝ≥0) ∂Q.join ≠ ∞) :
    |∫ m, ENNReal.expNeg (∫⁻ x, g' x ∂m) ∂Q - ∫ m, ENNReal.expNeg (∫⁻ x, g x ∂m) ∂Q| ≤
      (∫⁻ x, (g x - g' x : ℝ≥0) ∂Q.join).toReal := by
  have hF {k : S → ℝ≥0} (hk : Measurable k) : Measurable fun m : Measure S ↦ ∫⁻ x, k x ∂m :=
    Measure.measurable_lintegral hk.coe_nnreal_ennreal
  have hr : Measurable fun x ↦ g x - g' x := hg.sub hg'
  have hsplit (m : Measure S) : ∫⁻ x, g x ∂m = ∫⁻ x, g' x ∂m + ∫⁻ x, (g x - g' x : ℝ≥0) ∂m := by
    rw [← lintegral_add_left hg'.coe_nnreal_ennreal]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le (hle x)]
  have hnn (m : Measure S) : 0 ≤ ENNReal.expNeg (∫⁻ x, g' x ∂m) - ENNReal.expNeg (∫⁻ x, g x ∂m) :=
    sub_nonneg.2 (Internal.PointProcesses.expNeg_anti (lintegral_mono fun x ↦ ENNReal.coe_le_coe.2 (hle x)))
  have hint {k : S → ℝ≥0} (hk : Measurable k) : Integrable (fun m : Measure S ↦ ENNReal.expNeg (∫⁻ x, k x ∂m)) Q :=
    Internal.LimitTheorems.Lind.integrable_expNeg_comp (hF hk)
  rw [← integral_sub (hint hg') (hint hg), abs_of_nonneg (integral_nonneg hnn),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnn) ((hint hg').sub (hint hg)).aestronglyMeasurable]
  refine ENNReal.toReal_mono hfin ?_
  rw [Measure.lintegral_join hr.coe_nnreal_ennreal.aemeasurable]
  refine lintegral_mono fun m ↦ ?_
  refine le_trans ?_ (Internal.PointProcesses.oneSubExpNeg_le_self _)
  rw [Internal.PointProcesses.oneSubExpNeg_eq_ofReal, hsplit m, ENNReal.expNeg_add]
  refine ENNReal.ofReal_le_ofReal ?_
  nlinarith [Internal.PointProcesses.expNeg_le_one (∫⁻ x, g' x ∂m), Internal.PointProcesses.expNeg_le_one (∫⁻ x, (g x - g' x : ℝ≥0) ∂m)]

/-- The convergence in law for the vague topology gives the convergence of the Laplace functionals
at the test functions. -/
private lemma tendsto_laplace {Q : ℕ → Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    {R : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : ∀ n, IsRandomMeasure (fun m ↦ m) (Q n))
    (hR : IsRandomMeasure (fun m ↦ m) R) (ht : TendstoInLawVague (fun _ m ↦ m) atTop (fun m ↦ m) Q R)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hg : IsVagueTestFunction g) :
    Tendsto (fun n ↦ ∫ m, ENNReal.expNeg (∫⁻ x, g x ∂m) ∂Q n) atTop (𝓝 (∫ m, ENNReal.expNeg (∫⁻ x, g x ∂m) ∂R)) := by
  have key {P : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hP : IsRandomMeasure (fun m ↦ m) P) :
      ∫ m, Internal.VagueConvergence.laplaceFunctional hg m.boundedlyFiniteVersion ∂P = ∫ m, ENNReal.expNeg (∫⁻ x, g x ∂m) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [Internal.VagueConvergence.ae_coe_boundedlyFiniteVersion_eq_of_isRandomMeasure hP] with m hm
    rw [Internal.VagueConvergence.laplaceFunctional_apply, hm]
  have h := ht (Internal.VagueConvergence.laplaceFunctional hg)
  simpa only [key hR, key (hQ _)] using h

/-! ### Passing one generation through the vague convergence -/

/-- One generation of the branching process with a critical, shift invariant cluster kernel passes
through the vague convergence in law: if stationary point processes with the same finite intensity
converge in law, then the Laplace functionals of their next generations converge, at every test
function `f ≤ 1`. -/
theorem tendsto_laplace_clusterStepKernel (hν : IsClusterKernel ν) (hc : IsCriticalCluster ν) (hi : IsShiftInvariantCluster ν)
    {Q : ℕ → Measure (Measure (EuclideanSpace ℝ (Fin d)))} {R : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hQ : ∀ n, IsStationaryPointLaw (Q n)) (hR : IsStationaryPointLaw R) {c : ℝ≥0}
    (hm : ∀ n, (Q n).join = (c : ℝ≥0∞) • volume) (hr : R.join = (c : ℝ≥0∞) • volume)
    (ht : TendstoInLawVague (fun _ m ↦ m) atTop (fun m ↦ m) Q R)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : IsVagueTestFunction f) (h1 : ∀ x, f x ≤ 1) :
    Tendsto (fun n ↦ ∫ m, ENNReal.expNeg (∫⁻ x, f x ∂m) ∂((Q n).bind (clusterStepKernel ν))) atTop
      (𝓝 (∫ m, ENNReal.expNeg (∫⁻ x, f x ∂m) ∂(R.bind (clusterStepKernel ν)))) := by
  have := hν.isMarkovKernel
  have hfm := hf.continuous.measurable
  set h := exponent ν f
  have hcont : Continuous h := continuous_exponent hν hc hi hf.continuous h1
  -- the Laplace functional of the next generation is the one of the population at the exponent
  have hred {P : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hP : IsStationaryPointLaw P) :
      ∫ m, ENNReal.expNeg (∫⁻ x, f x ∂m) ∂(P.bind (clusterStepKernel ν)) = ∫ m, ENNReal.expNeg (∫⁻ x, h x ∂m) ∂P := by
    have := hP.isProbabilityMeasure
    rw [integral_expNeg_bind_step hP.isPointProcess.ae_isPointMeasure hfm.coe_nnreal_ennreal]
    simp_rw [coe_exponent hν hc hfm h1]
    rfl
  simp_rw [hred hR, hred (hQ _)]
  -- the truncated exponents
  let k : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun N x ↦ Internal.VagueConvergence.radialCutoff 0 N x * h x
  have hkle (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) : k N x ≤ h x :=
    mul_le_of_le_one_left' (Internal.VagueConvergence.radialCutoff_le_one 0 N x)
  have hk (N : ℕ) : IsVagueTestFunction (k N) :=
    ⟨(Internal.VagueConvergence.continuous_radialCutoff 0 N).mul hcont,
      ⟨1, fun x ↦ (hkle N x).trans (exponent_le_one hν hc hfm h1 x)⟩,
      (Internal.VagueConvergence.isVagueTestFunction_radialCutoff 0 N).isBounded_support.subset
        fun x hx h0 ↦ hx (by simp only [k, h0, zero_mul])⟩
  -- the mean of the omitted part tends to `0`
  have hI : ∫⁻ x, h x < ∞ := lintegral_exponent_lt_top hν hc hi hf h1
  let e : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ x, (h x - k N x : ℝ≥0) ∂((c : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have hIc : ∫⁻ x, h x ∂((c : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin d)))) ≠ ∞ := by
    rw [lintegral_smul_measure, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hI.ne
  have hefin (N : ℕ) : e N ≠ ∞ :=
    ne_top_of_le_ne_top hIc (lintegral_mono fun x ↦ ENNReal.coe_le_coe.2 tsub_le_self)
  have he : Tendsto e atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence (μ := (c : ℝ≥0∞) • (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (F := fun N x ↦ ((h x - k N x : ℝ≥0) : ℝ≥0∞)) (f := fun _ ↦ 0) (fun x ↦ (h x : ℝ≥0∞))
      (fun N ↦ (hcont.measurable.sub (hk N).continuous.measurable).coe_nnreal_ennreal)
      (fun N ↦ ae_of_all _ fun x ↦ ENNReal.coe_le_coe.2 tsub_le_self) hIc
      (ae_of_all _ fun x ↦ ?_)
    · rwa [lintegral_zero] at this
    · obtain ⟨N₀, hN₀⟩ := exists_nat_ge (dist x 0)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) N :=
        hN₀.trans (by exact_mod_cast hN)
      simp [k, Internal.VagueConvergence.radialCutoff_eq_one hx]
  have he' : Tendsto (fun N ↦ (e N).toReal) atTop (𝓝 0) := (ENNReal.tendsto_toReal_zero_iff hefin).2 he
  -- the error of the truncation, uniform in the population
  have herr {P : Measure (Measure (EuclideanSpace ℝ (Fin d)))} (hP : IsStationaryPointLaw P)
      (hj : P.join = (c : ℝ≥0∞) • volume) (N : ℕ) :
      |∫ m, ENNReal.expNeg (∫⁻ x, k N x ∂m) ∂P - ∫ m, ENNReal.expNeg (∫⁻ x, h x ∂m) ∂P| ≤ (e N).toReal := by
    have := hP.isProbabilityMeasure
    have h := abs_integral_expNeg_sub_le (Q := P) hcont.measurable (hk N).continuous.measurable (hkle N)
      (by rw [hj]; exact hefin N)
    rwa [hj] at h
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (he'.eventually_lt_const (show (0 : ℝ) < ε / 3 by linarith)).exists
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1
    (tendsto_laplace (fun n ↦ (hQ n).isPointProcess.toIsRandomMeasure) hR.isPointProcess.toIsRandomMeasure ht (hk N)) (ε / 3)
    (by linarith)
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have h2 := hn₀ n hn
  have h3 := herr (hQ n) (hm n) N
  have h4 := herr hR hr N
  rw [Real.dist_eq] at h2 ⊢
  rw [abs_lt] at h2 ⊢
  rw [abs_le] at h3 h4
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

end Kallenberg.Internal.ParticleSystems.StepContinuity
