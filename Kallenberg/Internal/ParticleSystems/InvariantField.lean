/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Kallenberg.Internal.VagueConvergence.PointProcessLimitExistence
-- `import all` for the private `ae_isPointMeasure_coe_of_tendstoInLaw`
import all Kallenberg.Internal.VagueConvergence.PointProcessLimitExistence
import Kallenberg.Internal.ParticleSystems.PoissonOrbit
import Kallenberg.Internal.ParticleSystems.StationaryLaws
import Kallenberg.Internal.ParticleSystems.StepContinuity
import Kallenberg.Internal.ParticleSystems.Dichotomy
import Kallenberg.Internal.ParticleSystems.VanishingFields
import Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
-- `import all` for the private `exists_open_isBounded_superset_of_metric`
import all Kallenberg.Internal.VagueConvergence.ConvergenceInLawCriteria
import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization
import Kallenberg.Internal.VagueConvergence.LaplaceFunctional
import Kallenberg.Internal.VagueConvergence.MeasureVersion
import Kallenberg.PointProcesses.LaplaceTransforms
import Kallenberg.Internal.PalmMeasures.StationaryTranslations
import Kallenberg.ErgodicTheory.ShiftInvariance
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.Internal.PointProcesses.ExpNeg
import Kallenberg.Internal.PointProcesses.PointMeasure
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Auxiliary results: Stationary invariant limit at prescribed intensity

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ClusterStability`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.ParticleSystems

variable {d : ℕ} {ν : Kernel (EuclideanSpace ℝ (Fin d)) (Measure (EuclideanSpace ℝ (Fin d)))}

local instance invariantFieldMetrizableSpace :
    TopologicalSpace.MetrizableSpace (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
  Kallenberg.Internal.VagueConvergence.metrizableSpace_boundedlyFiniteMeasure

local instance invariantFieldSecondCountableTopology :
    SecondCountableTopology (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
  Kallenberg.Internal.VagueConvergence.secondCountableTopology_boundedlyFiniteMeasure

local instance invariantFieldBorelSpace :
    BorelSpace (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
  Kallenberg.Internal.VagueConvergence.borelSpace_boundedlyFiniteMeasure

local instance invariantFieldT2Space :
    T2Space (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d))) :=
  Kallenberg.Internal.VagueConvergence.t2Space_boundedlyFiniteMeasure

/-- The composition of a test function with a translation is a test function. -/
private lemma isVagueTestFunction_translate
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : IsVagueTestFunction f)
    (s : EuclideanSpace ℝ (Fin d)) :
    IsVagueTestFunction (fun y ↦ f (y + s)) where
  continuous := hf.continuous.comp (continuous_add_const s)
  exists_le := by
    obtain ⟨C, hC⟩ := hf.exists_le
    exact ⟨C, fun y ↦ hC (y + s)⟩
  isBounded_support := by
    have hsupp : Function.support (fun y : EuclideanSpace ℝ (Fin d) ↦ f (y + s)) =
        (fun y : EuclideanSpace ℝ (Fin d) ↦ s + y) ⁻¹' Function.support f := by
      ext y
      simp only [Function.mem_support, Set.mem_preimage]
      rw [add_comm y s]
    rw [hsupp]
    exact Kallenberg.Internal.PalmMeasures.isBounded_preimage_add_left s hf.isBounded_support

/-- For a stationary point law, the Laplace integral of a test function is invariant under
translation of the test function. -/
private lemma integral_expNeg_translate_eq
    {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsStationaryPointLaw Q) (s : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Measurable f) :
    ∫ μ, ENNReal.expNeg (∫⁻ x, (f x : ℝ≥0∞) ∂(μ.translate s)) ∂Q =
      ∫ μ, ENNReal.expNeg (∫⁻ x, (f x : ℝ≥0∞) ∂μ) ∂Q := by
  let E := EuclideanSpace ℝ (Fin d)
  let u : Measure E → ℝ := fun μ ↦ ENNReal.expNeg (∫⁻ x : E, (f x : ℝ≥0∞) ∂μ)
  have hu : Measurable u :=
    Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (Measure.measurable_lintegral hf.coe_nnreal_ennreal)
  have hstat := hQ.isStationaryRandomMeasure.identDistrib_translate s
  have hcomp := hstat.comp hu
  simpa [u, Function.comp_def] using hcomp.integral_eq

/-- The Laplace functional of a stationary point law at a translated test function equals its
Laplace functional at the original test function. -/
private lemma L_translate_eq
    {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsStationaryPointLaw Q) (s : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Measurable f) :
    PoissonOrbit.laplaceFunctional Q (fun y ↦ (f (y + s) : ℝ≥0∞)) =
      PoissonOrbit.laplaceFunctional Q (fun x ↦ (f x : ℝ≥0∞)) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hconv := integral_expNeg_translate_eq hQ s hf
  have hleft : (∫ μ, ENNReal.expNeg (∫⁻ x : E, (f x : ℝ≥0∞) ∂(μ.translate s)) ∂Q) =
      PoissonOrbit.laplaceFunctional Q (fun y ↦ (f (y + s) : ℝ≥0∞)) := by
    unfold PoissonOrbit.laplaceFunctional
    congr 1
    funext μ
    congr 1
    rw [Measure.translate, lintegral_map hf.coe_nnreal_ennreal (measurable_add_const s)]
  rw [hleft] at hconv
  exact hconv

/-- The mean measure of a stationary point law is a multiple of Lebesgue measure, with its
intensity on the unit cube as the factor. -/
private lemma join_eq_smul_volume_of_isStationaryPointLaw
    {Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsStationaryPointLaw Q) {c : ℝ≥0} (hjoin : Q.join (euclideanCube 1) = (c : ℝ≥0∞)) :
    Q.join = (c : ℝ≥0∞) • volume := by
  let E := EuclideanSpace ℝ (Fin d)
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have h := Kallenberg.bind_eq_smul_volume_of_isStationaryRandomMeasure
    (P := Q) (ξ := fun μ : Measure E ↦ μ) hQ.isStationaryRandomMeasure
  have hjoin_bind : Q.join = Q.bind (fun μ : Measure E ↦ μ) := by
    rw [Measure.join_eq_bind]
    congr 1
  calc
    Q.join = Q.bind (fun μ : Measure E ↦ μ) := hjoin_bind
    _ = Q.bind (fun μ : Measure E ↦ μ) (euclideanCube 1) • volume := h
    _ = Q.join (euclideanCube 1) • volume := by rw [← hjoin_bind]
    _ = (c : ℝ≥0∞) • volume := by rw [hjoin]

/-- One generation of the cluster law is obtained by applying the cluster step kernel to the
previous generation. -/
private lemma bind_clusterStepKernel_clusterLaw
    (Q : Measure (Measure (EuclideanSpace ℝ (Fin d)))) (n : ℕ) :
    (clusterLaw ν Q n).bind (clusterStepKernel ν) = clusterLaw ν Q (n + 1) := by
  unfold clusterLaw
  have hpow : clusterStepKernel ν ^ (n + 1) =
      (clusterStepKernel ν) ∘ₖ (clusterStepKernel ν ^ n) := by
    rw [add_comm n 1, Kernel.pow_add, pow_one]
  have hcomp_fun : ⇑(clusterStepKernel ν ∘ₖ (clusterStepKernel ν ^ n)) =
      fun a => ((clusterStepKernel ν ^ n) a).bind (clusterStepKernel ν) := by
    funext a
    rw [Kernel.comp_apply]
  rw [hpow, hcomp_fun]
  exact Measure.bind_bind (Kernel.measurable (clusterStepKernel ν ^ n)).aemeasurable
    (Kernel.measurable (clusterStepKernel ν)).aemeasurable

/-- Vague convergence in law from the weak convergence of the laws on the space of boundedly
finite measures. -/
private lemma tendstoInLawVague_of_tendsto_map
    {Q : ℕ → Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    [∀ k, IsProbabilityMeasure (Q k)]
    {R₀ : ProbabilityMeasure (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)))}
    (hlim : Tendsto (fun k ↦ Measure.toProbabilityMeasure
        ((Q k).map (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ.boundedlyFiniteVersion))) atTop (𝓝 R₀)) :
    TendstoInLawVague (fun _ μ ↦ μ) atTop
      (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ) Q
      ((R₀ : Measure (BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)))).map
        (fun m : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) ↦ (m : Measure (EuclideanSpace ℝ (Fin d))))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let B := BoundedlyFiniteMeasure E
  let R : Measure (Measure E) := (R₀ : Measure B).map (fun m : B ↦ (m : Measure E))
  intro F
  change Tendsto (fun i ↦ ∫ μ : Measure E, F (μ.boundedlyFiniteVersion) ∂Q i) atTop
    (𝓝 (∫ μ : Measure E, F (μ.boundedlyFiniteVersion) ∂R))
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) F
  have hleft : ∀ k, (∫ x : B, F x ∂((Q k).map (fun μ : Measure E ↦ μ.boundedlyFiniteVersion))) =
      ∫ μ : Measure E, F (μ.boundedlyFiniteVersion) ∂Q k := by
    intro k
    exact integral_map (μ := Q k) (φ := fun μ : Measure E ↦ μ.boundedlyFiniteVersion)
      Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.aemeasurable
      F.continuous.measurable.aestronglyMeasurable
  have hright : (∫ x : B, F x ∂(R₀ : Measure B)) =
      ∫ μ : Measure E, F (μ.boundedlyFiniteVersion) ∂R := by
    dsimp only [R]
    have hfmeas : Measurable fun μ : Measure E ↦ F (μ.boundedlyFiniteVersion) :=
      F.continuous.measurable.comp Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion
    have h := integral_map (μ := (R₀ : Measure B)) (φ := fun m : B ↦ (m : Measure E))
      (f := fun y : Measure E ↦ F (y.boundedlyFiniteVersion))
      BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.aemeasurable
      hfmeas.aestronglyMeasurable
    rw [h]
    refine integral_congr_ae (ae_of_all _ fun m ↦ ?_)
    dsimp only
    have hm : ((m : Measure E).boundedlyFiniteVersion : B) = m :=
      Subtype.ext (Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite m.2)
    rw [hm]
  simp only [Measure.coe_toProbabilityMeasure] at h1
  have hleft_fun : (fun i ↦ ∫ x : B, F x ∂((Q i).map (fun μ : Measure E ↦ μ.boundedlyFiniteVersion))) =
      (fun i ↦ ∫ μ : Measure E, F (μ.boundedlyFiniteVersion) ∂Q i) := funext hleft
  rw [hleft_fun, hright] at h1
  exact h1

/-- Along a subsequence converging vaguely in law, the Laplace functional of a test function
converges. -/
private lemma tendsto_L_of_tendstoInLawVague
    {Q : ℕ → Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    {R : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hQ : ∀ n, IsStationaryPointLaw (Q n))
    (hR : IsRandomMeasure (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ) R)
    {φ : ℕ → ℕ}
    (hconv : TendstoInLawVague (fun _ μ ↦ μ) atTop
      (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ) (fun k ↦ Q (φ k)) R)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : IsVagueTestFunction f) :
    Tendsto (fun k ↦ PoissonOrbit.laplaceFunctional (Q (φ k)) (fun x ↦ (f x : ℝ≥0∞))) atTop
      (𝓝 (PoissonOrbit.laplaceFunctional R (fun x ↦ (f x : ℝ≥0∞)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let F : BoundedlyFiniteMeasure E →ᵇ ℝ := Kallenberg.Internal.VagueConvergence.laplaceFunctional hf
  have hlim := hconv F
  have hF : ∀ {P : Measure (Measure E)} (hP : ∀ᵐ μ ∂P, μ.IsBoundedlyFinite),
      ∫ μ, F (μ.boundedlyFiniteVersion) ∂P = PoissonOrbit.laplaceFunctional P (fun x ↦ (f x : ℝ≥0∞)) := by
    intro P hP
    unfold PoissonOrbit.laplaceFunctional
    refine integral_congr_ae ?_
    filter_upwards [hP] with μ hμ
    rw [Kallenberg.Internal.VagueConvergence.laplaceFunctional_apply hf,
      Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hμ]
  have hQ_ae : ∀ k, ∀ᵐ μ ∂Q (φ k), μ.IsBoundedlyFinite :=
    fun k ↦ (hQ (φ k)).isPointProcess.ae_isBoundedlyFinite
  have hQ_eq : ∀ k, (∫ μ, F (μ.boundedlyFiniteVersion) ∂Q (φ k)) =
      PoissonOrbit.laplaceFunctional (Q (φ k)) (fun x ↦ (f x : ℝ≥0∞)) :=
    fun k ↦ hF (hQ_ae k)
  have hR_eq : (∫ μ, F (μ.boundedlyFiniteVersion) ∂R) =
      PoissonOrbit.laplaceFunctional R (fun x ↦ (f x : ℝ≥0∞)) :=
    hF hR.ae_isBoundedlyFinite
  simp only [hQ_eq, hR_eq] at hlim
  exact hlim

/-- The Laplace functional of the generations started from the Poisson law with intensity `c`
converges to its supremum for every test function bounded by `1`. -/
private lemma tendsto_L_start_atTop
    (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν)
    (c : ℝ≥0) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : Continuous f) :
    Tendsto (fun n ↦ PoissonOrbit.laplaceFunctional (clusterLaw ν (PoissonOrbit.poissonStart d c) n) (fun x ↦ (f x : ℝ≥0∞)))
      atTop (𝓝 (⨆ n, PoissonOrbit.laplaceFunctional (clusterLaw ν (PoissonOrbit.poissonStart d c) n) (fun x ↦ (f x : ℝ≥0∞)))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let g : E → ℝ≥0∞ := fun x ↦ (f x : ℝ≥0∞)
  have hg : Measurable g := hf.measurable.coe_nnreal_ennreal
  have hmono : Monotone fun n ↦ PoissonOrbit.laplaceFunctional (clusterLaw ν (PoissonOrbit.poissonStart d c) n) g :=
    PoissonOrbit.laplaceFunctional_mono hν hcrit hinv c hg
  have hQ_init := PoissonOrbit.isStationaryPointLaw_poissonStart (d := d) c
  have hQfin : (PoissonOrbit.poissonStart d c).join (euclideanCube 1) < ∞ := by
    rw [hQ_init.2]
    exact ENNReal.coe_lt_top
  have hQstat : ∀ n, IsStationaryPointLaw (clusterLaw ν (PoissonOrbit.poissonStart d c) n) :=
    fun n ↦ (join_clusterLaw_eq_and_isVaguelyTight hν hcrit hinv hQ_init.1 hQfin).1 n |>.1
  have hle (n : ℕ) : PoissonOrbit.laplaceFunctional (clusterLaw ν (PoissonOrbit.poissonStart d c) n) g ≤ 1 := by
    have : IsProbabilityMeasure (clusterLaw ν (PoissonOrbit.poissonStart d c) n) := (hQstat n).isProbabilityMeasure
    unfold PoissonOrbit.laplaceFunctional
    have hint : Integrable (fun m : Measure E ↦ ENNReal.expNeg (∫⁻ x : E, g x ∂m))
        (clusterLaw ν (PoissonOrbit.poissonStart d c) n) :=
      Kallenberg.Internal.LimitTheorems.Lind.integrable_expNeg_comp (Measure.measurable_lintegral hg)
    calc
      ∫ m, ENNReal.expNeg (∫⁻ x : E, g x ∂m) ∂clusterLaw ν (PoissonOrbit.poissonStart d c) n
          ≤ ∫ _m, (1 : ℝ) ∂clusterLaw ν (PoissonOrbit.poissonStart d c) n :=
            integral_mono hint (integrable_const 1) (fun m ↦ Kallenberg.Internal.PointProcesses.expNeg_le_one _)
      _ = 1 := by simp
  have hbdd : BddAbove (Set.range fun n ↦ PoissonOrbit.laplaceFunctional (clusterLaw ν (PoissonOrbit.poissonStart d c) n) g) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact hle n⟩
  exact tendsto_atTop_ciSup hmono hbdd

/-- The Laplace functional of one cluster step from `R` equals that of `R`, obtained by comparing
the monotone limits along `φ` and `φ + 1`. -/
private lemma L_bind_clusterStepKernel_eq
    (hν : IsClusterKernel ν) (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν)
    (c : ℝ≥0)
    {R : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hR_stat : IsStationaryPointLaw R)
    (hR_rand : IsRandomMeasure (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ) R)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hconv : TendstoInLawVague (fun _ μ ↦ μ) atTop
      (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ)
      (fun k ↦ clusterLaw ν (PoissonOrbit.poissonStart d c) (φ k)) R)
    (hjoinR : R.join = (c : ℝ≥0∞) • volume)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0} (hf : IsVagueTestFunction f) (hle1 : ∀ x, f x ≤ 1) :
    PoissonOrbit.laplaceFunctional (R.bind (clusterStepKernel ν)) (fun x ↦ (f x : ℝ≥0∞)) =
      PoissonOrbit.laplaceFunctional R (fun x ↦ (f x : ℝ≥0∞)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let Q₀ : Measure (Measure E) := PoissonOrbit.poissonStart d c
  let Q : ℕ → Measure (Measure E) := fun n ↦ clusterLaw ν Q₀ n
  let g : E → ℝ≥0∞ := fun x ↦ (f x : ℝ≥0∞)
  have hQ_init := PoissonOrbit.isStationaryPointLaw_poissonStart (d := d) c
  have hQfin : Q₀.join (euclideanCube 1) < ∞ := by
    dsimp [Q₀]
    rw [hQ_init.2]
    exact ENNReal.coe_lt_top
  have hstat := join_clusterLaw_eq_and_isVaguelyTight hν hcrit hinv hQ_init.1 hQfin
  have hQstat : ∀ n, IsStationaryPointLaw (Q n) := fun n ↦ (hstat.1 n).1
  have hQ0vol : Q₀.join = (c : ℝ≥0∞) • volume :=
    join_eq_smul_volume_of_isStationaryPointLaw hQ_init.1 hQ_init.2
  have hQjoin : ∀ n, (Q n).join = (c : ℝ≥0∞) • volume := by
    intro n
    rw [(hstat.1 n).2]
    exact hQ0vol
  have hmono_tendsto : Tendsto (fun n ↦ PoissonOrbit.laplaceFunctional (Q n) g) atTop (𝓝 (⨆ n, PoissonOrbit.laplaceFunctional (Q n) g)) :=
    tendsto_L_start_atTop hν hcrit hinv c hf.continuous
  have hphi_tendsto : Tendsto (fun k ↦ PoissonOrbit.laplaceFunctional (Q (φ k)) g) atTop (𝓝 (PoissonOrbit.laplaceFunctional R g)) :=
    tendsto_L_of_tendstoInLawVague hQstat hR_rand hconv hf
  have hφ_lim : (⨆ n, PoissonOrbit.laplaceFunctional (Q n) g) = PoissonOrbit.laplaceFunctional R g :=
    tendsto_nhds_unique (hmono_tendsto.comp hφ.tendsto_atTop) hphi_tendsto
  have hQsub_stat : ∀ k, IsStationaryPointLaw (Q (φ k)) := fun k ↦ hQstat (φ k)
  have hQsub_join : ∀ k, (Q (φ k)).join = (c : ℝ≥0∞) • volume := fun k ↦ hQjoin (φ k)
  have hpass := StepContinuity.tendsto_laplace_clusterStepKernel hν hcrit hinv hQsub_stat hR_stat hQsub_join hjoinR hconv hf hle1
  have hstep : ∀ k, (Q (φ k)).bind (clusterStepKernel ν) = Q (φ k + 1) := by
    intro k
    exact bind_clusterStepKernel_clusterLaw (ν := ν) Q₀ (φ k)
  have hlim_pass : Tendsto (fun k ↦ PoissonOrbit.laplaceFunctional (Q (φ k + 1)) g) atTop
      (𝓝 (PoissonOrbit.laplaceFunctional (R.bind (clusterStepKernel ν)) g)) := by
    have hfun : (fun k ↦ ∫ m, ENNReal.expNeg (∫⁻ x : E, f x ∂m) ∂((Q (φ k)).bind (clusterStepKernel ν))) =
        (fun k ↦ PoissonOrbit.laplaceFunctional (Q (φ k + 1)) g) := by
      funext k
      rw [hstep k]
      rfl
    rw [hfun] at hpass
    exact hpass
  have hφ1 : Tendsto (fun k ↦ φ k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_succ (φ k)) hφ.tendsto_atTop
  have hφ1_lim : (⨆ n, PoissonOrbit.laplaceFunctional (Q n) g) = PoissonOrbit.laplaceFunctional (R.bind (clusterStepKernel ν)) g :=
    tendsto_nhds_unique (hmono_tendsto.comp hφ1) hlim_pass
  exact hφ1_lim.symm.trans hφ_lim

/-- A subsequential vague limit in law of stationary point laws is stationary. -/
private lemma isStationaryRandomMeasure_of_tendstoInLawVague
    {Q : ℕ → Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hQ : ∀ n, IsStationaryPointLaw (Q n))
    {R : Measure (Measure (EuclideanSpace ℝ (Fin d)))}
    (hR_prob : IsProbabilityMeasure R)
    (hR_rand : IsRandomMeasure (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ) R)
    {φ : ℕ → ℕ}
    (hconv : TendstoInLawVague (fun _ μ ↦ μ) atTop
      (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ) (fun k ↦ Q (φ k)) R) :
    IsStationaryRandomMeasure (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ) R := by
  let E := EuclideanSpace ℝ (Fin d)
  have : IsProbabilityMeasure R := hR_prob
  have hR_trans_integral (s : E) {f : E → ℝ≥0} (hf_cont : Continuous f)
      (hsupp : Bornology.IsBounded (Function.support f)) (hle1 : ∀ x, f x ≤ 1) :
      ∫ μ, ENNReal.expNeg (∫⁻ x, (f x : ℝ≥0∞) ∂(μ.translate s)) ∂R =
        ∫ μ, ENNReal.expNeg (∫⁻ x, (f x : ℝ≥0∞) ∂μ) ∂R := by
    have hf_vague : IsVagueTestFunction f := ⟨hf_cont, ⟨1, hle1⟩, hsupp⟩
    have hf_s_vague : IsVagueTestFunction (fun y : E ↦ f (y + s)) :=
      isVagueTestFunction_translate hf_vague s
    have hconv_s := tendsto_L_of_tendstoInLawVague hQ hR_rand hconv hf_s_vague
    have hconv_f := tendsto_L_of_tendstoInLawVague hQ hR_rand hconv hf_vague
    have hseq : (fun k ↦ PoissonOrbit.laplaceFunctional (Q (φ k)) (fun y ↦ (f (y + s) : ℝ≥0∞))) =
        (fun k ↦ PoissonOrbit.laplaceFunctional (Q (φ k)) (fun x ↦ (f x : ℝ≥0∞))) := by
      funext k
      exact L_translate_eq (hQ (φ k)) s hf_cont.measurable
    rw [hseq] at hconv_s
    have hLR : PoissonOrbit.laplaceFunctional R (fun y ↦ (f (y + s) : ℝ≥0∞)) =
        PoissonOrbit.laplaceFunctional R (fun x ↦ (f x : ℝ≥0∞)) :=
      tendsto_nhds_unique hconv_s hconv_f
    have hLR_trans : PoissonOrbit.laplaceFunctional R (fun y ↦ (f (y + s) : ℝ≥0∞)) =
        ∫ μ, ENNReal.expNeg (∫⁻ x, (f x : ℝ≥0∞) ∂(μ.translate s)) ∂R := by
      unfold PoissonOrbit.laplaceFunctional
      congr 1
      funext μ
      congr 1
      rw [Measure.translate, lintegral_map hf_cont.measurable.coe_nnreal_ennreal (measurable_add_const s)]
    rw [hLR_trans] at hLR
    exact hLR
  refine ⟨hR_rand, fun s ↦ ?_⟩
  refine Kallenberg.identDistrib_of_integral_expNeg_eq_continuous (S := E)
    (fun B hB ↦ Kallenberg.Internal.VagueConvergence.exists_open_isBounded_superset_of_metric hB) ?_ hR_rand ?_
  · refine ⟨Internal.ErgodicTheory.measurable_translate s, ?_⟩
    filter_upwards [hR_rand.ae_isBoundedlyFinite] with μ hμ
    have hmap : μ.translate s = μ.map (s + ·) := by
      rw [Measure.translate]
      congr 1
      funext y
      exact add_comm y s
    rw [hmap]
    exact Kallenberg.Internal.PalmMeasures.isBoundedlyFinite_map_add_left hμ s
  · intro f hf_cont hsupp hle1
    exact hR_trans_integral s hf_cont hsupp hle1

/-- [kallenberg2021], Theorem 30.20, the equivalence of (i) and (iii): a critical, invariant
cluster kernel `ν` on `ℝ^d` is stable iff, for every `c > 0`, there is a stationary point process
with intensity `c` that is cluster invariant: the first generation has the law of the process. -/
theorem isStableCluster_iff_exists_clusterLaw_one_eq (hν : IsClusterKernel ν)
    (hcrit : IsCriticalCluster ν) (hinv : IsShiftInvariantCluster ν) :
    IsStableCluster ν ↔ ∀ c : ℝ≥0, 0 < c → ∃ Q : Measure (Measure (EuclideanSpace ℝ (Fin d))),
      IsStationaryPointLaw Q ∧ Q.join (euclideanCube 1) = c ∧ clusterLaw ν Q 1 = Q := by
  constructor
  · intro hstable c hc
    let E := EuclideanSpace ℝ (Fin d)
    let Q₀ : Measure (Measure E) := PoissonOrbit.poissonStart d c
    have hQ_init := PoissonOrbit.isStationaryPointLaw_poissonStart (d := d) c
    have hQ0_stat : IsStationaryPointLaw Q₀ := hQ_init.1
    have hjoinQ0 : Q₀.join (euclideanCube 1) = (c : ℝ≥0∞) := hQ_init.2
    have hfinQ0 : Q₀.join (euclideanCube 1) < ∞ := by
      rw [hjoinQ0]
      exact ENNReal.coe_lt_top
    let Q : ℕ → Measure (Measure E) := fun n ↦ clusterLaw ν Q₀ n
    have hStat := join_clusterLaw_eq_and_isVaguelyTight hν hcrit hinv hQ0_stat hfinQ0
    have hQstat : ∀ n, IsStationaryPointLaw (Q n) := fun n ↦ (hStat.1 n).1
    have hQn_join : ∀ n, (Q n).join = Q₀.join := fun n ↦ (hStat.1 n).2
    have htight : IsVaguelyTight (fun _ μ ↦ μ) Q := hStat.2
    have hQprob : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦ (hQstat n).isProbabilityMeasure
    obtain ⟨R₀, φ, hφ, hlim0⟩ :=
      Kallenberg.Internal.VagueConvergence.exists_tendsto_subseq_law_of_isTightMeasureSet
        (X := fun n (μ : Measure E) ↦ μ.boundedlyFiniteVersion) htight
    let R : Measure (Measure E) := (R₀ : Measure (BoundedlyFiniteMeasure E)).map
      (fun m : BoundedlyFiniteMeasure E ↦ (m : Measure E))
    have hlim : Tendsto (fun k ↦ Measure.toProbabilityMeasure
        ((Q (φ k)).map (fun μ : Measure E ↦ μ.boundedlyFiniteVersion))) atTop (𝓝 R₀) := by
      simpa only [Measure.toProbabilityMeasure] using hlim0
    have hconv : TendstoInLawVague (fun _ μ ↦ μ) atTop (fun μ : Measure E ↦ μ)
        (fun k ↦ Q (φ k)) R :=
      tendstoInLawVague_of_tendsto_map hlim
    have hR_prob : IsProbabilityMeasure R := by
      dsimp [R]
      infer_instance
    have hR_rand : IsRandomMeasure (fun μ : Measure E ↦ μ) R := by
      refine ⟨measurable_id, ?_⟩
      exact (ae_map_iff BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.aemeasurable
        BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite).2
        (ae_of_all _ fun m : BoundedlyFiniteMeasure E ↦ m.2)
    have hTID0 : TendstoInDistribution (fun (k : ℕ) (μ : Measure E) ↦ μ.boundedlyFiniteVersion) atTop
        (id : BoundedlyFiniteMeasure E → BoundedlyFiniteMeasure E) (fun k ↦ Q (φ k))
        (R₀ : Measure (BoundedlyFiniteMeasure E)) := by
      refine ⟨fun k ↦ Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.aemeasurable,
        measurable_id.aemeasurable, ?_⟩
      have htarget : (⟨(R₀ : Measure (BoundedlyFiniteMeasure E)).map id, inferInstance⟩ :
          ProbabilityMeasure (BoundedlyFiniteMeasure E)) = R₀ := by
        apply Subtype.ext
        simp
      rw [htarget]
      simpa only [Measure.toProbabilityMeasure] using hlim
    have hTL0 : TendstoInLaw (fun (k : ℕ) (μ : Measure E) ↦ μ.boundedlyFiniteVersion) atTop
        (id : BoundedlyFiniteMeasure E → BoundedlyFiniteMeasure E) (fun k ↦ Q (φ k))
        (R₀ : Measure (BoundedlyFiniteMeasure E)) :=
      (Kallenberg.Internal.VagueConvergence.tendstoInLaw_iff_tendstoInDistribution
        (fun k ↦ Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.aemeasurable)
        measurable_id.aemeasurable).2 hTID0
    have hae_point0 : ∀ᵐ m : BoundedlyFiniteMeasure E ∂(R₀ : Measure (BoundedlyFiniteMeasure E)),
        (m : Measure E).IsPointMeasure :=
      Kallenberg.Internal.VagueConvergence.ae_isPointMeasure_coe_of_tendstoInLaw
        (η := fun k (μ : Measure E) ↦ μ) (P := fun k ↦ Q (φ k))
        (fun k ↦ (hQstat (φ k)).isPointProcess) measurable_id hTL0
    have hae_point : ∀ᵐ μ ∂R, μ.IsPointMeasure :=
      (ae_map_iff BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.aemeasurable
        Kallenberg.Internal.PointProcesses.measurableSet_isPointMeasure).2 hae_point0
    have hR_point : IsPointProcess (fun μ : Measure E ↦ μ) R := ⟨hR_rand, hae_point⟩
    have hR_join : R.join = Q₀.join :=
      hstable Q₀ hQ0_stat hfinQ0 φ R hφ hR_prob hR_rand hconv
    have hR_shift : IsStationaryRandomMeasure (fun μ : Measure E ↦ μ) R :=
      isStationaryRandomMeasure_of_tendstoInLawVague hQstat hR_prob hR_rand hconv
    have hR_stat : IsStationaryPointLaw R := ⟨hR_prob, hR_point, hR_shift⟩
    have hRfin : R.join (euclideanCube 1) < ∞ := by
      rw [hR_join, hjoinQ0]
      exact ENNReal.coe_lt_top
    have hRvol : R.join = (c : ℝ≥0∞) • volume := by
      rw [hR_join]
      exact join_eq_smul_volume_of_isStationaryPointLaw hQ0_stat hjoinQ0
    have hcluster_stat : IsStationaryPointLaw (clusterLaw ν R 1) :=
      (join_clusterLaw_eq_and_isVaguelyTight hν hcrit hinv hR_stat hRfin).1 1 |>.1
    have hcluster_prob : IsProbabilityMeasure (clusterLaw ν R 1) := hcluster_stat.isProbabilityMeasure
    have hfix : clusterLaw ν R 1 = R := by
      have hid : IdentDistrib (fun μ : Measure E ↦ μ) (fun μ : Measure E ↦ μ)
          (clusterLaw ν R 1) R := by
        refine Kallenberg.identDistrib_of_integral_expNeg_eq_continuous (S := E)
          (fun B hB ↦ Kallenberg.Internal.VagueConvergence.exists_open_isBounded_superset_of_metric hB)
          hcluster_stat.isPointProcess.toIsRandomMeasure hR_rand ?_
        intro f hf_cont hsupp hle1
        have hf_vague : IsVagueTestFunction f := ⟨hf_cont, ⟨1, hle1⟩, hsupp⟩
        have hLaplace := L_bind_clusterStepKernel_eq hν hcrit hinv c hR_stat hR_rand hφ hconv hRvol hf_vague hle1
        have hbind : clusterLaw ν R 1 = R.bind (clusterStepKernel ν) := by
          unfold clusterLaw
          rw [pow_one]
        rw [hbind]
        exact hLaplace
      simpa using hid.map_eq
    exact ⟨R, hR_stat, by rw [hR_join, hjoinQ0], hfix⟩
  · intro hex
    have hnotvan : ¬ IsVanishingCluster ν := by
      intro hvan
      obtain ⟨Q, hQ, hjoin, hfix⟩ := hex 1 one_pos
      have hfin : Q.join (euclideanCube 1) < ∞ := by
        rw [hjoin]
        exact ENNReal.coe_lt_top
      have hpos : 0 < Q.join (euclideanCube 1) := by
        rw [hjoin]
        exact zero_lt_one
      have hne := (VanishingFields.exclude hQ hfin hpos hvan).2
      exact hne hfix
    rcases xor_isStableCluster_isVanishingCluster hν hcrit hinv with ⟨hst, _⟩ | ⟨hvan', _⟩
    · exact hst
    · exact absurd hvan' hnotvan

end Kallenberg.Internal.ParticleSystems
