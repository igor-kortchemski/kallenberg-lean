/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ParticleSystems.PositionKernel
public import Kallenberg.Internal.ParticleSystems.LaplaceError
public import Kallenberg.Internal.ParticleSystems.MarkKernels
import Kallenberg.Measure.Localized
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.PointProcesses.LaplaceTransforms
import Kallenberg.PointProcesses.CoxAndThinning
import Kallenberg.Internal.PointProcesses.Laplace
import Kallenberg.ErgodicTheory.WeightFunctions
import Kallenberg.VagueConvergence.CoxContinuity
import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Bounded

/-! # Auxiliary results: Cox representation of subsequential limits

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.ConstantVelocities`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

section DiffuseVelocities

variable {d : ℕ}

/-- For a diffuse probability measure `μ` on `ℝ^d`, the mass of the preimage of a bounded measurable
set under `v ↦ x + t • v` tends to `0` uniformly in `x` as `t → ∞`. -/
private lemma tendsto_iSup_dilated_preimage
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hBm : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    Tendsto (fun n ↦ ⨆ x : EuclideanSpace ℝ (Fin d),
      (μ.map ((t n : ℝ) • ·)) ((x + ·) ⁻¹' B)) atTop (𝓝 0) := by
  classical
  obtain ⟨R, hRpos, hBR⟩ := hBb.subset_closedBall_lt (0 : ℝ) (0 : EuclideanSpace ℝ (Fin d))
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεtop : ε = ∞
  · filter_upwards [] with n
    rw [hεtop]
    exact le_top
  have hεreal : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  set δ : ℝ := ε.toReal / 2 with hδ
  have hδpos : 0 < δ := by positivity
  set δE : ℝ≥0∞ := ENNReal.ofReal δ with hδE
  have hδEpos : 0 < δE := ENNReal.ofReal_pos.mpr hδpos
  have hδEle : δE ≤ ε := by
    rw [hδE, hδ]
    calc ENNReal.ofReal (ε.toReal / 2) ≤ ENNReal.ofReal ε.toReal :=
          ENNReal.ofReal_le_ofReal (by linarith [hεreal])
      _ = ε := ENNReal.ofReal_toReal hεtop
  have hKexists : ∃ m : ℕ, μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ))ᶜ < δE := by
    have hmono : Monotone (fun m : ℕ => Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)) := by
      intro m n hmn
      exact Metric.closedBall_subset_closedBall (by exact_mod_cast hmn)
    have hunion : (⋃ m : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
      exact Set.mem_iUnion.mpr ⟨m, by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hm⟩
    have hlim : Tendsto (fun m : ℕ => μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)))
        atTop (𝓝 (1 : ℝ≥0∞)) := by
      simpa [hunion, measure_univ, Function.comp_def] using
        tendsto_measure_iUnion_atTop (μ := μ) hmono
    have hlt : (1 : ℝ≥0∞) - δE < 1 :=
      ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδEpos.ne'
    obtain ⟨m, hm⟩ := (hlim.eventually (Ioi_mem_nhds hlt)).exists
    refine ⟨m, ?_⟩
    have hmeas : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)) :=
      Metric.isClosed_closedBall.measurableSet
    rw [measure_compl hmeas (measure_ne_top μ _), measure_univ]
    have h1 : (1 : ℝ≥0∞) < δE + μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)) :=
      ENNReal.lt_add_of_sub_lt_left (Or.inl ENNReal.one_ne_top) hm
    have hle1 : μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)) ≤ 1 := by
      simpa [measure_univ] using measure_mono (μ := μ) (Set.subset_univ
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)))
    exact ENNReal.sub_lt_of_lt_add hle1 h1
  obtain ⟨m, hmK⟩ := hKexists
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)
  have hmK' : μ Kᶜ < δE := hmK
  have hKcompact : IsCompact K := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (m : ℝ)
  have h0K : (0 : EuclideanSpace ℝ (Fin d)) ∈ K := by
    simp [K, Metric.mem_closedBall]
  have hpoint : ∀ x : EuclideanSpace ℝ (Fin d),
      ∃ r : ℝ, 0 < r ∧ (x ∈ K → μ (Metric.closedBall x r) ≤ δE) := by
    intro x
    by_cases hxK : x ∈ K
    · let s : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun j => Metric.closedBall x (1 / ((j : ℝ) + 1))
      have hanti : Antitone s := by
        intro j k hjk
        apply Metric.closedBall_subset_closedBall
        have hjk' : (j : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hjk
        have hposj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        exact one_div_le_one_div_of_le hposj hjk'
      have hmeas_s : ∀ j, NullMeasurableSet (s j) μ := fun j =>
        Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
      have hfin_s : ∃ j, μ (s j) ≠ ∞ := ⟨0, measure_ne_top μ _⟩
      have hlim_inter := tendsto_measure_iInter_atTop (μ := μ) hmeas_s hanti hfin_s
      have hinter : (⋂ j, s j) = {x} := by
        ext y
        constructor
        · intro hy
          rw [Set.mem_iInter] at hy
          have hd : dist y x ≤ 0 := by
            refine ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
              (Eventually.of_forall fun j => ?_)
            simpa [s, Metric.mem_closedBall] using hy j
          exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
        · intro hy
          rw [Set.mem_singleton_iff] at hy
          subst hy
          rw [Set.mem_iInter]
          intro j
          simp only [s, Metric.mem_closedBall, dist_self]
          positivity
      have hlim_zero : Tendsto (fun j : ℕ => μ (s j)) atTop (𝓝 0) := by
        have h := hlim_inter
        rw [hinter] at h
        simpa [Function.comp_def, NullSingletonClass.measure_singleton x] using h
      have hev : ∀ᶠ j : ℕ in atTop, μ (s j) ≤ δE :=
        (ENNReal.tendsto_nhds_zero.mp hlim_zero) δE hδEpos
      obtain ⟨j, hj⟩ := hev.exists
      refine ⟨1 / ((j : ℝ) + 1), by positivity, fun _ => ?_⟩
      simpa [s] using hj
    · exact ⟨1, zero_lt_one, fun h => (hxK h).elim⟩
  choose r hr using hpoint
  have hrpos (x : EuclideanSpace ℝ (Fin d)) : 0 < r x := (hr x).1
  have hrball (x : EuclideanSpace ℝ (Fin d)) (hxK : x ∈ K) :
      μ (Metric.closedBall x (r x)) ≤ δE := (hr x).2 hxK
  let U : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun x => if x ∈ K then Metric.ball x (r x / 2) else ∅
  have hUopen : ∀ x, IsOpen (U x) := by
    intro x
    by_cases hxK : x ∈ K
    · rw [show U x = Metric.ball x (r x / 2) by simp only [U, ite_eq_left hxK]]
      exact Metric.isOpen_ball
    · rw [show U x = ∅ by simp only [U, ite_eq_right hxK]]
      exact isOpen_empty
  have hKU : K ⊆ ⋃ x, U x := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨y, ?_⟩
    simp only [U, ite_eq_left hy]
    exact Metric.mem_ball_self (by linarith [hrpos y])
  obtain ⟨F, hF⟩ := hKcompact.elim_finite_subcover U hUopen hKU
  let F' : Finset (EuclideanSpace ℝ (Fin d)) := F.filter (fun x => x ∈ K)
  have hF'ne : F'.Nonempty := by
    obtain ⟨x, hxF, hxU⟩ := Set.mem_iUnion₂.mp (hF h0K)
    have hxK : x ∈ K := by
      by_contra hxK
      simp only [U, ite_eq_right hxK] at hxU
      exact hxU
    exact ⟨x, Finset.mem_filter.mpr ⟨hxF, hxK⟩⟩
  have hKF' : K ⊆ ⋃ x ∈ F', U x := by
    intro y hy
    obtain ⟨x, hxF, hxU⟩ := Set.mem_iUnion₂.mp (hF hy)
    have hxK : x ∈ K := by
      by_contra hxK
      simp only [U, ite_eq_right hxK] at hxU
      exact hxU
    exact Set.mem_iUnion₂.mpr ⟨x, Finset.mem_filter.mpr ⟨hxF, hxK⟩, hxU⟩
  let ρ : ℝ := F'.inf' hF'ne (fun x => r x / 2)
  have hρpos : 0 < ρ := by
    rw [Finset.lt_inf'_iff]
    intro x _
    exact half_pos (hrpos x)
  have hρle (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ F') : ρ ≤ r x / 2 :=
    Finset.inf'_le (fun x => r x / 2) hx
  have ht_real : Tendsto (fun n : ℕ => (t n : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr ht
  have hev : ∀ᶠ n : ℕ in atTop, 2 * R / ρ < (t n : ℝ) :=
    ht_real.eventually (eventually_gt_atTop (2 * R / ρ))
  filter_upwards [hev] with n hn
  refine iSup_le fun z => ?_
  have htpos : (0 : ℝ) < (t n : ℝ) := lt_trans (by positivity) hn
  let C : Set (EuclideanSpace ℝ (Fin d)) :=
    (fun w : EuclideanSpace ℝ (Fin d) => z + (t n : ℝ) • w) ⁻¹' B
  have hmap_eq : (μ.map ((t n : ℝ) • ·)) ((z + ·) ⁻¹' B) = μ C := by
    rw [Measure.map_apply (by fun_prop) (hBm.preimage (by fun_prop))]
    rfl
  have hdiam : ∀ w₁ w₂, w₁ ∈ C → w₂ ∈ C → dist w₁ w₂ < ρ := by
    intro w₁ w₂ hw₁ hw₂
    have hw₁' : z + (t n : ℝ) • w₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := hBR hw₁
    have hw₂' : z + (t n : ℝ) • w₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := hBR hw₂
    rw [Metric.mem_closedBall, dist_zero_right] at hw₁' hw₂'
    have hnorm : ‖(t n : ℝ) • (w₁ - w₂)‖ ≤ 2 * R := by
      have hsub : (t n : ℝ) • (w₁ - w₂) =
          (z + (t n : ℝ) • w₁) - (z + (t n : ℝ) • w₂) := by
        simp only [smul_sub]
        abel
      rw [hsub]
      calc ‖(z + (t n : ℝ) • w₁) - (z + (t n : ℝ) • w₂)‖
          ≤ ‖z + (t n : ℝ) • w₁‖ + ‖z + (t n : ℝ) • w₂‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add hw₁' hw₂'
        _ = 2 * R := by ring
    have hdist : dist w₁ w₂ = ‖w₁ - w₂‖ := dist_eq_norm _ _
    rw [hdist]
    have hsmul : (t n : ℝ) * ‖w₁ - w₂‖ = ‖(t n : ℝ) • (w₁ - w₂)‖ := by
      rw [norm_smul, Real.norm_of_nonneg htpos.le]
    have hle : ‖w₁ - w₂‖ ≤ 2 * R / (t n : ℝ) := by
      rw [le_div_iff₀ htpos, mul_comm, hsmul]
      exact hnorm
    have h1 : 2 * R < (t n : ℝ) * ρ := (div_lt_iff₀ hρpos).mp hn
    exact lt_of_le_of_lt hle (by
      rw [div_lt_iff₀ htpos]
      linarith)
  have hCle : μ C ≤ δE := by
    by_cases hCmeet : (C ∩ K).Nonempty
    · obtain ⟨k, hkC, hkK⟩ := hCmeet
      obtain ⟨x, hxF', hkx⟩ := Set.mem_iUnion₂.mp (hKF' hkK)
      have hxK : x ∈ K := (Finset.mem_filter.mp hxF').2
      have hCsub : C ⊆ Metric.closedBall x (r x) := by
        intro w hw
        have hwk : dist w k < ρ := hdiam w k hw hkC
        have hρx : ρ ≤ r x / 2 := hρle x hxF'
        have hkx' : dist k x < r x / 2 := by
          have hmem := hkx
          simp only [U, ite_eq_left hxK] at hmem
          exact Metric.mem_ball.mp hmem
        rw [Metric.mem_closedBall]
        exact (calc dist w x ≤ dist w k + dist k x := dist_triangle w k x
          _ < ρ + r x / 2 := add_lt_add hwk hkx'
          _ ≤ r x / 2 + r x / 2 := by linarith
          _ = r x := by ring).le
      exact (measure_mono hCsub).trans (hrball x hxK)
    · have hCsub : C ⊆ Kᶜ := by
        intro w hw
        by_cases hwK : w ∈ K
        · exact (hCmeet ⟨w, hw, hwK⟩).elim
        · exact hwK
      exact (measure_mono hCsub).trans_lt hmK' |>.le
  calc (μ.map ((t n : ℝ) • ·)) ((z + ·) ⁻¹' B) = μ C := hmap_eq
    _ ≤ δE := hCle
    _ ≤ ε := hδEle

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
  {μ : Measure (EuclideanSpace ℝ (Fin d))} {ζ : Ω → Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Corollary 30.15 (ii): in the same situation, let `μ` be diffuse. If `ξ_{t_n}`
converges in distribution to a random measure `χ`, for the vague topology and some times `t_n → ∞`,
then `χ` has the law of a Cox process. The Cox process is on another space, since the space of `χ`
may be too small for a directing measure. -/
theorem exists_isCoxProcess_identDistrib_of_tendstoInLawVague_positionsAt [NullSingletonClass μ] (hξ : IsStationaryRandomMeasure ξ P)
    (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞) (hζ : IsRandomization ζ ξ (Kernel.const _ μ) P) {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {χ : Ω' → Measure (EuclideanSpace ℝ (Fin d))} (hχ : IsRandomMeasure χ P')
    (hlim : TendstoInLawVague (fun n ω ↦ (ζ ω).positionsAt (t n)) atTop χ (fun _ ↦ P) P') :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ η₀ : Ω₀ → Measure (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ η₀ P₀ ∧ IdentDistrib ζ₀ χ P₀ P' := by
  classical
  have hμprob : IsProbabilityMeasure μ := by
    have h := hζ.isMarkovKernel
    rwa [Kallenberg.Internal.ParticleSystems.isMarkovKernel_randomizationKernel_const_iff] at h
  have hP'prob : IsProbabilityMeasure P' := by
    rw [isProbabilityMeasure_iff_real]
    let F : BoundedlyFiniteMeasure (EuclideanSpace ℝ (Fin d)) →ᵇ ℝ :=
      BoundedContinuousFunction.const _ 1
    have h := hlim F
    have h' : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (P'.real Set.univ)) := by
      simpa [F, Measure.real, integral_const] using h
    exact tendsto_nhds_unique h' tendsto_const_nhds
  let ν : ℕ → Measure (EuclideanSpace ℝ (Fin d)) := fun n => μ.map ((t n : ℝ) • ·)
  have hνprob : ∀ n, IsProbabilityMeasure (ν n) := fun n => by
    dsimp [ν]
    infer_instance
  let X : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d)) := fun n ω => (ζ ω).positionsAt (t n)
  have hX : ∀ n, IsKernelTransform (X n) ξ (displacementKernel (ν n)) P := fun n =>
    Kallenberg.Internal.ParticleSystems.isKernelTransform_positionsAt hξ hfin hζ (t n : ℝ)
  have hX_rand : ∀ n, IsRandomMeasure (X n) P := fun n => (hX n).target.toIsRandomMeasure
  let M : ℕ → Ω → Measure (EuclideanSpace ℝ (Fin d)) := fun n ω => ξ ω ∗ ν n
  have hM : ∀ n, IsStationaryRandomMeasure (M n) P := fun n =>
    Kallenberg.isStationaryRandomMeasure_conv hξ hfin (ν n)
  have hpoisson : IsMarkovKernel (poissonKernel (EuclideanSpace ℝ (Fin d))) :=
    (Kallenberg.isPoissonKernel_poissonKernel (S := EuclideanSpace ℝ (Fin d))).1.isMarkovKernel
  let Q : ℕ → Measure (Measure (EuclideanSpace ℝ (Fin d))) := fun n => P.map (M n)
  let Pn : ℕ → Measure (Measure (EuclideanSpace ℝ (Fin d)) × Measure (EuclideanSpace ℝ (Fin d))) :=
    fun n => Q n ⊗ₘ poissonKernel (EuclideanSpace ℝ (Fin d))
  have hQprob : ∀ n, IsProbabilityMeasure (Q n) := fun n => by
    dsimp [Q]
    infer_instance
  have hPnprob : ∀ n, IsProbabilityMeasure (Pn n) := fun n => by
    dsimp [Pn]
    infer_instance
  have hbf_n : ∀ n, ∀ᵐ m ∂(Q n), m.IsBoundedlyFinite := by
    intro n
    change ∀ᵐ m ∂(P.map (M n)), m.IsBoundedlyFinite
    rw [ae_map_iff (hM n).measurable.aemeasurable
      BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite]
    exact (hM n).ae_isBoundedlyFinite
  have hCox_n : ∀ n, IsCoxProcess
      (Prod.snd : Measure (EuclideanSpace ℝ (Fin d)) × Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)))
      Prod.fst (Pn n) := fun n =>
    (Kallenberg.isCoxProcess_snd_fst (Q n) (hbf_n n)).2
  have hRand_snd : ∀ n, IsRandomMeasure
      (Prod.snd : Measure (EuclideanSpace ℝ (Fin d)) × Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)))
      (Pn n) := fun n =>
    (Kallenberg.isPointProcess_of_isCoxProcess (hCox_n n)).toIsRandomMeasure
  have hlaplace : TendstoInLawVague
      (fun (n : ℕ) (p : Measure (EuclideanSpace ℝ (Fin d)) × Measure (EuclideanSpace ℝ (Fin d))) => p.2)
      atTop χ (fun n => Pn n) P' := by
    refine Kallenberg.Internal.VagueConvergence.tendstoInLawVague_of_laplace hRand_snd hχ
      (c := 1) one_pos ?_
    intro f hf _
    let fE : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y => (f y : ℝ≥0∞)
    have hfE : Measurable fE := hf.continuous.measurable.coe_nnreal_ennreal
    let L : ℕ → ℝ := fun n => ∫ ω, ENNReal.expNeg (∫⁻ y, fE y ∂ (X n ω)) ∂P
    let Lχ : ℝ := ∫ ω, ENNReal.expNeg (∫⁻ y, fE y ∂ (χ ω)) ∂P'
    let K : ℕ → ℝ := fun n => ∫ ω, ENNReal.expNeg (∫⁻ x,
      ENNReal.negLog (∫ y, ENNReal.expNeg (fE y) ∂ displacementKernel (ν n) x) ∂ ξ ω) ∂P
    let Mterm : ℕ → ℝ := fun n => ∫ ω, ENNReal.expNeg (∫⁻ y,
      ENNReal.ofReal (1 - ENNReal.expNeg (fE y)) ∂ (ξ ω ∗ ν n)) ∂P
    let C : ℕ → ℝ := fun n => ∫ p, ENNReal.expNeg (∫⁻ y, fE y ∂ p.2) ∂Pn n
    have hL_lim : Tendsto L atTop (𝓝 Lχ) := by
      have h1 : TendstoInLaw (fun n ω => ∫⁻ y, fE y ∂ (X n ω)) atTop
          (fun ω => ∫⁻ y, fE y ∂ (χ ω)) (fun _ : ℕ => P) P' :=
        Kallenberg.Internal.VagueConvergence.tendstoInLaw_lintegral_of_tendstoInLawVague
          (ξ := X) (hξ := hX_rand) (hζ := hχ) (h := hlim) hf
      exact Kallenberg.Internal.VagueConvergence.tendsto_integral_expNeg_of_tendstoInLaw h1
    have hL_eq_K : ∀ n, L n = K n := by
      intro n
      have hcond : P[fun ω ↦ ENNReal.expNeg (∫⁻ y, fE y ∂ (X n ω)) |
            MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
          fun ω ↦ ENNReal.expNeg (∫⁻ x,
            ENNReal.negLog (∫ y, ENNReal.expNeg (fE y) ∂ displacementKernel (ν n) x) ∂ ξ ω) := by
        have : IsMarkovKernel (displacementKernel (ν n)) := (hX n).isMarkovKernel
        exact Kallenberg.condExp_expNeg_of_isKernelTransform (hX n) hfE
      exact Kallenberg.Internal.PointProcesses.integral_expNeg_eq_of_condExp hξ.measurable hcond
    have hclose : Tendsto (fun n => K n - Mterm n) atTop (𝓝 0) := by
      have h := Kallenberg.Internal.ParticleSystems.LaplaceError.close (P := P) (ξ := ξ) (ν := ν)
        hξ.measurable
        (fun B hBm hBb => tendsto_iSup_dilated_preimage (μ := μ) (t := t) ht hBm hBb)
        hf.continuous.measurable hf.isBounded_support
      simpa only [K, Mterm, fE] using h
    have hC_eq_M : ∀ n, C n = Mterm n := by
      intro n
      have hCox_cond : (Pn n)[fun p =>
            ENNReal.expNeg (∫⁻ y, fE y ∂ p.2) |
            MeasurableSpace.comap (Prod.fst : Measure (EuclideanSpace ℝ (Fin d)) × Measure (EuclideanSpace ℝ (Fin d)) →
              Measure (EuclideanSpace ℝ (Fin d))) inferInstance] =ᵐ[Pn n]
          fun p => ENNReal.expNeg (∫⁻ y, ENNReal.ofReal (1 - ENNReal.expNeg (fE y)) ∂ p.1) :=
        Kallenberg.condExp_expNeg_of_isCoxProcess (hCox_n n) hfE
      have hCox_int : C n = ∫ p, ENNReal.expNeg (∫⁻ y,
          ENNReal.ofReal (1 - ENNReal.expNeg (fE y)) ∂ p.1) ∂Pn n :=
        Kallenberg.Internal.PointProcesses.integral_expNeg_eq_of_condExp measurable_fst hCox_cond
      let g : Measure (EuclideanSpace ℝ (Fin d)) → ℝ := fun m =>
        ENNReal.expNeg (∫⁻ y, ENNReal.ofReal (1 - ENNReal.expNeg (fE y)) ∂ m)
      have hh_meas : Measurable fun y : EuclideanSpace ℝ (Fin d) =>
          ENNReal.ofReal (1 - ENNReal.expNeg (fE y)) :=
        (measurable_const.sub (Kallenberg.Internal.PointProcesses.measurable_expNeg.comp hfE)).ennreal_ofReal
      have hg : Measurable g :=
        Kallenberg.Internal.PointProcesses.measurable_expNeg.comp (Measure.measurable_lintegral hh_meas)
      have hfst_law : HasLaw
          (Prod.fst : Measure (EuclideanSpace ℝ (Fin d)) × Measure (EuclideanSpace ℝ (Fin d)) →
            Measure (EuclideanSpace ℝ (Fin d))) (Q n) (Pn n) :=
        (Kallenberg.isCoxProcess_snd_fst (Q n) (hbf_n n)).1
      have htransfer1 : ∫ p, g p.1 ∂Pn n = ∫ x, g x ∂Q n := by
        have h := hfst_law.integral_comp (f := g) hg.aestronglyMeasurable
        simpa [Function.comp_def] using h
      have htransfer2 : ∫ x, g x ∂Q n = ∫ ω, g (M n ω) ∂P := by
        have hg' : AEStronglyMeasurable g (P.map (M n)) := hg.aestronglyMeasurable
        exact integral_map (hM n).measurable.aemeasurable hg'
      have htransfer : ∫ p, g p.1 ∂Pn n = ∫ ω, g (M n ω) ∂P :=
        htransfer1.trans htransfer2
      have hM_eq : ∫ ω, g (M n ω) ∂P = Mterm n := by
        rfl
      exact hCox_int.trans (htransfer.trans hM_eq)
    have hK_lim : Tendsto K atTop (𝓝 Lχ) := by
      have hLK : L = K := funext hL_eq_K
      rwa [hLK] at hL_lim
    have hC_lim : Tendsto C atTop (𝓝 Lχ) := by
      have h := hK_lim.sub hclose
      have hfun : (fun n => K n - (K n - Mterm n)) = C := by
        funext n
        rw [sub_sub_cancel, ← hC_eq_M n]
      rw [hfun] at h
      simpa using h
    simpa [C, Lχ, fE] using hC_lim
  obtain ⟨Ω₀, m₀, P₀, ζ₀, η₀, hP₀, hCox₀, hId, -, -, -⟩ :=
    (Kallenberg.exists_isCoxProcess_of_tendstoInLawVague
      (S := EuclideanSpace ℝ (Fin d)) (P := fun n => Pn n) (P' := P')
      (ξ := fun (_ : ℕ) (p : Measure (EuclideanSpace ℝ (Fin d)) × Measure (EuclideanSpace ℝ (Fin d))) => p.2)
      (η := fun (_ : ℕ) (p : Measure (EuclideanSpace ℝ (Fin d)) × Measure (EuclideanSpace ℝ (Fin d))) => p.1)
      (ζ := χ) hCox_n hχ).1 hlaplace
  exact ⟨Ω₀, m₀, P₀, ζ₀, η₀, hP₀, hCox₀, hId⟩

end DiffuseVelocities

end Kallenberg.Internal.ParticleSystems
