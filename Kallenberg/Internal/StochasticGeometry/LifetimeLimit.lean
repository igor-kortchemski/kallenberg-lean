/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Martingale.OptionalSampling
import Kallenberg.Martingale.Convergence

/-! # Auxiliary results: Compact test convergence at an announced endpoint

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticGeometry

namespace LifetimeLimit

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
  [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- Running maximum of a sequence of stopping times. -/
private noncomputable def runningMax (r : ℕ → Ω → WithTop ℝ≥0) : ℕ → Ω → WithTop ℝ≥0
  | 0 => r 0
  | n + 1 => fun ω => max (runningMax r n ω) (r (n + 1) ω)

private lemma runningMax_monotone (r : ℕ → Ω → WithTop ℝ≥0) (ω : Ω) :
    Monotone (fun i => runningMax r i ω) := by
  refine monotone_nat_of_le_succ fun n => ?_
  exact le_max_left _ _

omit [𝓕.IsRightContinuous] in
private lemma runningMax_isStoppingTime (r : ℕ → Ω → WithTop ℝ≥0)
    (hr : ∀ i, IsStoppingTime 𝓕 (r i)) : ∀ i, IsStoppingTime 𝓕 (runningMax r i) := by
  intro i
  induction i with
  | zero => exact hr 0
  | succ n ih => exact ih.max (hr (n + 1))

private lemma runningMax_eq_of_monotone (r : ℕ → Ω → WithTop ℝ≥0) (ω : Ω)
    (hmono : Monotone fun i => r i ω) : ∀ i, runningMax r i ω = r i ω := by
  intro i
  induction i with
  | zero => rfl
  | succ n ih =>
    simp only [runningMax, ih, max_eq_right (hmono (Nat.le_succ n))]

omit [IsProbabilityMeasure P] in
private lemma runningMax_eq_ae (r : ℕ → Ω → WithTop ℝ≥0)
    (hm : ∀ᵐ ω ∂P, Monotone fun i => r i ω) :
    ∀ᵐ ω ∂P, ∀ i, runningMax r i ω = r i ω := by
  filter_upwards [hm] with ω hω i
  exact runningMax_eq_of_monotone r ω hω i

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma measurableSet_of_null_ambientSpace (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω} (hA : P A = 0) :
    MeasurableSet[hτ.ambientSpace] A := by
  refine ⟨h𝓕.isComplete.out' A hA, fun t => ?_⟩
  exact h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_left hA)

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma stronglyMeasurable_ambientSpace_of_ae_eq (h𝓕 : 𝓕.IsCompleteFor P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {f g : Ω → ℝ}
    (hf : StronglyMeasurable[hτ.ambientSpace] f) (h : f =ᵐ[P] g) :
    StronglyMeasurable[hτ.ambientSpace] g := by
  refine Measurable.stronglyMeasurable fun B hB => ?_
  have h1 : MeasurableSet[hτ.ambientSpace] {ω | f ω ≠ g ω} :=
    measurableSet_of_null_ambientSpace h𝓕 hτ (ae_iff.1 h)
  have h2 : MeasurableSet[hτ.ambientSpace] (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) :=
    measurableSet_of_null_ambientSpace h𝓕 hτ
      (measure_mono_null Set.inter_subset_right (ae_iff.1 h))
  have h3 : g ⁻¹' B = (f ⁻¹' B \ {ω | f ω ≠ g ω}) ∪ (g ⁻¹' B ∩ {ω | f ω ≠ g ω}) := by
    ext ω
    by_cases hω : f ω = g ω <;> simp [hω]
  rw [h3]
  exact ((hf.measurable hB).diff h1).union h2

/-- The discrete filtration `i ↦ 𝓕_{r i ∧ T}` obtained by sampling at the truncated stopping times
`r i ∧ T`. -/
private noncomputable def discreteTimeChange (r : ℕ → Ω → WithTop ℝ≥0)
    (hr : ∀ i, IsStoppingTime 𝓕 (r i)) (hr_mono : ∀ ω, Monotone fun i => r i ω) (T : ℝ≥0) :
    Filtration ℕ m :=
  𝓕.timeChange (fun i ω => min (r i ω) (T : WithTop ℝ≥0))
    (fun i => (hr i).min_const T)
    (fun ω _ _ hij => min_le_min (hr_mono ω hij) le_rfl)

omit [𝓕.IsRightContinuous] in
private lemma discreteTimeChange_apply (r : ℕ → Ω → WithTop ℝ≥0)
    (hr : ∀ i, IsStoppingTime 𝓕 (r i)) (hr_mono : ∀ ω, Monotone fun i => r i ω) (T : ℝ≥0) (i : ℕ) :
    discreteTimeChange r hr hr_mono T i =
      ((hr i).min_const T).ambientSpace := rfl

/-- For fixed time `T`, the terminal values `N i T` form a martingale for the discrete filtration
`i ↦ 𝓕_{r i ∧ T}`. -/
private lemma discreteMartingale (h𝓕 : 𝓕.IsCompleteFor P)
    (r : ℕ → Ω → WithTop ℝ≥0) (hr : ∀ i, IsStoppingTime 𝓕 (r i))
    (hr_mono : ∀ ω, Monotone fun i => r i ω)
    (N : ℕ → ℝ≥0 → Ω → ℝ) (hn : ∀ i, Martingale (N i) 𝓕 P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous fun t => N i t ω)
    (hs : ∀ i j, i ≤ j → Indistinguishable P (N i) (stoppedProcess (N j) (r i)))
    (T : ℝ≥0) :
    Martingale (fun i ω => N i T ω) (discreteTimeChange r hr hr_mono T) P := by
  have hrc : ∀ i, ∀ᵐ ω ∂P, IsRightContinuous fun t => N i t ω :=
    fun i => (hc i).mono fun ω hω => hω.isRightContinuous
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · -- Strong adaptedness at `i`: `N i T` is measurable for `𝓕_{r i ∧ T}`.
    have hσ : IsStoppingTime 𝓕 (fun ω => min (r i ω) (T : WithTop ℝ≥0)) :=
      (hr i).min_const T
    have hcond := (Kallenberg.Internal.StochasticCalculus.integrable_and_stoppedProcess_ae_eq_condExp (hn i) (hrc i) hσ T).2
    have hstop : stoppedProcess (N i) (fun ω => min (r i ω) (T : WithTop ℝ≥0)) T =
        stoppedProcess (N i) (r i) T := by
      funext ω
      show N i (min (T : WithTop ℝ≥0) (min (r i ω) (T : WithTop ℝ≥0))).untopA ω =
        N i (min (T : WithTop ℝ≥0) (r i ω)).untopA ω
      have hmin : min (T : WithTop ℝ≥0) (min (r i ω) (T : WithTop ℝ≥0)) =
          min (T : WithTop ℝ≥0) (r i ω) := by
        rw [min_left_comm, min_self, min_comm]
      rw [hmin]
    have h1 : stoppedProcess (N i) (fun ω => min (r i ω) (T : WithTop ℝ≥0)) T =ᵐ[P]
        P[N i T | hσ.ambientSpace] := hcond
    have h2 : N i T =ᵐ[P] stoppedProcess (N i) (r i) T :=
      (hs i i le_rfl).ae_eq_eval T
    have h3 : N i T =ᵐ[P] P[N i T | hσ.ambientSpace] := by
      rw [hstop] at h1
      exact h2.trans h1
    rw [discreteTimeChange_apply]
    change StronglyMeasurable[((hr i).min_const T).ambientSpace] (fun ω => N i T ω)
    exact stronglyMeasurable_ambientSpace_of_ae_eq h𝓕 hσ stronglyMeasurable_condExp h3.symm
  · -- Conditional expectation equality for `i ≤ j`.
    have hσ : IsStoppingTime 𝓕 (fun ω => min (r i ω) (T : WithTop ℝ≥0)) :=
      (hr i).min_const T
    have hcond := (Kallenberg.Internal.StochasticCalculus.integrable_and_stoppedProcess_ae_eq_condExp (hn j) (hrc j) hσ T).2
    have hstop : stoppedProcess (N j) (fun ω => min (r i ω) (T : WithTop ℝ≥0)) T =
        stoppedProcess (N j) (r i) T := by
      funext ω
      show N j (min (T : WithTop ℝ≥0) (min (r i ω) (T : WithTop ℝ≥0))).untopA ω =
        N j (min (T : WithTop ℝ≥0) (r i ω)).untopA ω
      have hmin : min (T : WithTop ℝ≥0) (min (r i ω) (T : WithTop ℝ≥0)) =
          min (T : WithTop ℝ≥0) (r i ω) := by
        rw [min_left_comm, min_self, min_comm]
      rw [hmin]
    have h2 : N i T =ᵐ[P] stoppedProcess (N j) (r i) T :=
      (hs i j hij).ae_eq_eval T
    change P[(fun ω => N j T ω) | ((hr i).min_const T).ambientSpace] =ᵐ[P] (fun ω => N i T ω)
    rw [hstop] at hcond
    exact (h2.trans hcond).symm

/-- The candidate limit process, defined pointwise as the limsup of the sequence of processes. -/
private noncomputable def limitProcess (N : ℕ → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => Filter.limsup (fun i => N i t ω) atTop

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma measurable_limitProcess {N : ℕ → ℝ≥0 → Ω → ℝ}
    (hn : ∀ i, Martingale (N i) 𝓕 P) (t : ℝ≥0) :
    Measurable[𝓕 t] (limitProcess N t) := by
  let _ : MeasurableSpace Ω := 𝓕 t
  exact Measurable.limsup fun i => ((hn i).stronglyMeasurable t).measurable

/-- If a sequence in `ℝ≥0∞` tends to `0`, so does its square root. -/
private lemma tendsto_rpow_half_zero {u : ℕ → ℝ≥0∞}
    (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => u n ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero] at hu ⊢
  intro ε hε
  filter_upwards [hu (ε ^ (2 : ℝ)) (ENNReal.rpow_pos_of_nonneg hε (by norm_num))] with n hn
  calc
    u n ^ (1 / 2 : ℝ) ≤ (ε ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hn (by norm_num)
    _ = ε := by
      rw [← ENNReal.rpow_mul]
      norm_num

/-- If a sequence of real functions converges a.e. to `M` and is uniformly bounded, then it
converges to `M` in `L²`. -/
private lemma tendsto_eLpNorm_sub_of_bounded {Y : ℕ → Ω → ℝ} {M : Ω → ℝ}
    (hM : Measurable M) (hY : ∀ i, Measurable (Y i))
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun i => Y i ω) atTop (𝓝 (M ω)))
    (hbdd : ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ i, |Y i ω| ≤ |K|) :
    Tendsto (fun i => eLpNorm (fun ω => Y i ω - M ω) (ENNReal.ofReal 2) P) atTop (𝓝 0) := by
  obtain ⟨K, hK⟩ := hbdd
  have hM_bdd : ∀ᵐ ω ∂P, |M ω| ≤ |K| := by
    filter_upwards [hconv, hK] with ω hconvω hKω
    exact le_of_tendsto' hconvω.abs hKω
  have hdiff_meas : ∀ i, Measurable (fun ω => Y i ω - M ω) := fun i => (hY i).sub hM
  have hF_meas : ∀ i, Measurable (fun ω => ‖Y i ω - M ω‖ₑ ^ (2 : ℝ)) := fun i =>
    (ENNReal.continuous_rpow_const (y := (2 : ℝ))).measurable.comp (measurable_enorm.comp (hdiff_meas i))
  have hdom : ∀ᵐ ω ∂P, ∀ i,
      ‖Y i ω - M ω‖ₑ ^ (2 : ℝ) ≤ (ENNReal.ofReal (2 * |K|)) ^ (2 : ℝ) := by
    filter_upwards [hK, hM_bdd] with ω hKω hMω i
    have h1 : |Y i ω - M ω| ≤ 2 * |K| := by
      calc
        |Y i ω - M ω| ≤ |Y i ω| + |M ω| := abs_sub _ _
        _ ≤ |K| + |K| := add_le_add (hKω i) hMω
        _ = 2 * |K| := by ring
    have h2 : ‖Y i ω - M ω‖ₑ = ENNReal.ofReal |Y i ω - M ω| := by
      simp [Real.enorm_eq_ofReal_abs]
    rw [h2]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) (by norm_num)
  have hF_lim : ∀ᵐ ω ∂P,
      Tendsto (fun i => ‖Y i ω - M ω‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
    filter_upwards [hconv] with ω hconvω
    have hsub : Tendsto (fun i => Y i ω - M ω) atTop (𝓝 0) := by
      simpa using hconvω.sub_const (M ω)
    have h1 : Tendsto (fun i => ‖Y i ω - M ω‖ₑ) atTop (𝓝 0) := by
      have h2 := (continuous_enorm.tendsto (0 : ℝ)).comp hsub
      rw [show (fun i => ‖Y i ω - M ω‖ₑ) =
        ((fun a : ℝ => ‖a‖ₑ) ∘ fun i => Y i ω - M ω) from rfl]
      simpa [enorm_zero] using h2
    have h2 := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp h1
    rw [show (fun i => ‖Y i ω - M ω‖ₑ ^ (2 : ℝ)) =
      ((fun a : ℝ≥0∞ => a ^ (2 : ℝ)) ∘ fun i => ‖Y i ω - M ω‖ₑ) from rfl]
    simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using h2
  have hbound_fun : ∫⁻ _, (ENNReal.ofReal (2 * |K|)) ^ (2 : ℝ) ∂P ≠ ⊤ := by
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hI : Tendsto (fun i => ∫⁻ ω, ‖Y i ω - M ω‖ₑ ^ (2 : ℝ) ∂P) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := P)
      (F := fun i ω => ‖Y i ω - M ω‖ₑ ^ (2 : ℝ))
      (f := fun _ => (0 : ℝ≥0∞))
      (bound := fun _ => (ENNReal.ofReal (2 * |K|)) ^ (2 : ℝ))
      (fun i => (hF_meas i).aemeasurable)
      (fun i => hdom.mono fun ω hω => hω i)
      hbound_fun
      hF_lim
    simpa using h
  have heLp : ∀ i, eLpNorm (fun ω => Y i ω - M ω) (ENNReal.ofReal 2) P =
      (∫⁻ ω, ‖Y i ω - M ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
    intro i
    have hmeas : AEStronglyMeasurable (fun ω => Y i ω - M ω) P :=
      (hdiff_meas i).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) ENNReal.ofReal_ne_top hmeas]
    norm_num
  have hlim : Tendsto (fun i => (∫⁻ ω, ‖Y i ω - M ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_half_zero hI
  rw [show (fun i => eLpNorm (fun ω => Y i ω - M ω) (ENNReal.ofReal 2) P) =
      (fun i => (∫⁻ ω, ‖Y i ω - M ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)) from
    funext fun i => heLp i]
  exact hlim

/-- A sequence of indices along which `u` is summable, with an explicit geometric bound. -/
private lemma exists_subseq_le_half_pow {u : ℕ → ℝ≥0∞}
    (hu : Tendsto u atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, u (φ k) ≤ (1 / 2 : ℝ≥0∞) ^ (k + 1) := by
  have hε : ∀ k : ℕ, 0 < (1 / 2 : ℝ≥0∞) ^ (k + 1) := by
    intro k
    have h : (0 : ℝ≥0∞) < ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (k + 1) := by
      rw [← ENNReal.coe_pow]
      exact ENNReal.coe_pos.2 (pow_pos (by norm_num) (k + 1))
    simpa using h
  let N : ℕ → ℕ := fun k =>
    Classical.choose (Filter.eventually_atTop.1
      ((ENNReal.tendsto_nhds_zero.1 hu) ((1 / 2 : ℝ≥0∞) ^ (k + 1)) (hε k)))
  have hN : ∀ k, ∀ i ≥ N k, u i ≤ (1 / 2 : ℝ≥0∞) ^ (k + 1) := by
    intro k
    exact Classical.choose_spec (Filter.eventually_atTop.1
      ((ENNReal.tendsto_nhds_zero.1 hu) ((1 / 2 : ℝ≥0∞) ^ (k + 1)) (hε k)))
  let φ : ℕ → ℕ := Nat.rec (N 0) (fun k prev => max (prev + 1) (N (k + 1)))
  have hφsucc : ∀ k, φ (k + 1) = max (φ k + 1) (N (k + 1)) := fun k => rfl
  have hφstrict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    rw [hφsucc]
    exact lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (le_max_left _ _)
  have hφle : ∀ k, N k ≤ φ k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k =>
      rw [hφsucc]
      exact le_max_right _ _
  refine ⟨φ, hφstrict, fun k => hN k (φ k) (hφle k)⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma abs_le_of_dense_subset {D : Set ℝ≥0} {T : ℝ≥0}
    (hDsub : D ⊆ Set.Icc (0 : ℝ≥0) T)
    (hDdense : Set.Icc (0 : ℝ≥0) T ⊆ closure D)
    {g : ℝ≥0 → ℝ} (hg : ContinuousOn g (Set.Icc 0 T))
    {R : ℝ} (hD : ∀ s ∈ D, |g s| ≤ R) {t : ℝ≥0} (ht : t ∈ Set.Icc 0 T) :
    |g t| ≤ R := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have htDense : t ∈ closure D := hDdense ht
  have hcb : ContinuousWithinAt (fun u => |g u|) (Set.Icc 0 T) t :=
    hg.abs.continuousWithinAt ht
  rw [Metric.continuousWithinAt_iff] at hcb
  obtain ⟨δ, hδ, hball⟩ := hcb ε hε
  obtain ⟨s, hsD, hst⟩ := (Metric.mem_closure_iff.1 htDense) δ hδ
  have hsIcc : s ∈ Set.Icc (0 : ℝ≥0) T := hDsub hsD
  have hdist : dist |g s| |g t| < ε := hball hsIcc (by rwa [dist_comm] at hst)
  have h1 : |g t| < |g s| + ε := by
    rw [Real.dist_eq] at hdist
    linarith [abs_lt.1 hdist]
  linarith [hD s hsD]

private lemma subseq_tendstoUniformlyOn_of_summable_sup
    {D : Set ℝ≥0} {T : ℝ≥0} (hDsub : D ⊆ Set.Icc (0 : ℝ≥0) T)
    (hDdense : Set.Icc (0 : ℝ≥0) T ⊆ closure D)
    {N : ℕ → ℝ≥0 → Ω → ℝ} {φ : ℕ → ℕ} {S : ℕ → Ω → ℝ≥0∞} {ω : Ω}
    (hcont : ∀ i, Continuous fun t => N i t ω)
    (hS : ∀ k, ∀ t : D, ‖N (φ (k + 1)) t.1 ω - N (φ k) t.1 ω‖ₑ ≤ S k ω)
    (hfinite : (∑' k, S k ω) ≠ ⊤) :
    (∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      Tendsto (fun k => N (φ k) t ω) atTop
        (𝓝 (Filter.limsup (fun k => N (φ k) t ω) atTop))) ∧
      ContinuousOn (fun t => Filter.limsup (fun k => N (φ k) t ω) atTop) (Set.Icc 0 T) := by
  have htail_ne : ∀ k, (∑' r : ℕ, S (r + k) ω) ≠ ⊤ := by
    intro k
    refine ne_top_of_le_ne_top hfinite ?_
    have hinj : Function.Injective (fun r : ℕ => r + k) := by
      intro a b hab
      exact Nat.add_right_cancel hab
    exact ENNReal.tsum_comp_le_tsum_of_injective hinj (fun n => S n ω)
  have htail_tendsto : Tendsto (fun k : ℕ => (∑' r : ℕ, S (r + k) ω).toReal) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_sum_nat_add (fun k => S k ω) hfinite
    have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    simpa [Function.comp_def] using h'
  have hD_bound : ∀ k m : ℕ, k ≤ m → ∀ s : D,
      ‖N (φ m) s.1 ω - N (φ k) s.1 ω‖ₑ ≤ ∑' r : ℕ, S (r + k) ω := by
    intro k m hkm s
    have htel : N (φ m) s.1 ω - N (φ k) s.1 ω =
        ∑ r ∈ Finset.range (m - k), (N (φ (k + r + 1)) s.1 ω - N (φ (k + r)) s.1 ω) := by
      have h := Finset.sum_range_sub (fun r => N (φ (k + r)) s.1 ω) (m - k)
      rw [Nat.add_sub_of_le hkm, Nat.add_zero] at h
      rw [← h]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.add_assoc]
    rw [htel]
    calc
      ‖∑ r ∈ Finset.range (m - k), (N (φ (k + r + 1)) s.1 ω - N (φ (k + r)) s.1 ω)‖ₑ
          ≤ ∑ r ∈ Finset.range (m - k),
              ‖N (φ (k + r + 1)) s.1 ω - N (φ (k + r)) s.1 ω‖ₑ :=
            enorm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range (m - k), S (k + r) ω := by
            refine Finset.sum_le_sum fun r _ => ?_
            exact hS (k + r) s
      _ ≤ ∑' r : ℕ, S (r + k) ω := by
            refine (ENNReal.sum_le_tsum _).trans ?_
            exact ENNReal.tsum_le_tsum (fun r => by rw [add_comm r k])
  have h_bound : ∀ k m : ℕ, k ≤ m → ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      |N (φ m) t ω - N (φ k) t ω| ≤ (∑' r : ℕ, S (r + k) ω).toReal := by
    intro k m hkm t ht
    have hD : ∀ s ∈ D, |N (φ m) s ω - N (φ k) s ω| ≤ (∑' r : ℕ, S (r + k) ω).toReal := by
      intro s hsD
      have h1 := hD_bound k m hkm ⟨s, hsD⟩
      have h2 : |N (φ m) s ω - N (φ k) s ω| = (‖N (φ m) s ω - N (φ k) s ω‖ₑ).toReal := by
        simp [Real.enorm_eq_ofReal_abs]
      rw [h2]
      exact ENNReal.toReal_mono (htail_ne k) h1
    exact abs_le_of_dense_subset hDsub hDdense
      ((hcont (φ m)).sub (hcont (φ k))).continuousOn hD ht
  have hconv : ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      Tendsto (fun k => N (φ k) t ω) atTop
        (𝓝 (Filter.limsup (fun k => N (φ k) t ω) atTop)) := by
    intro t ht
    have hcauchy : CauchySeq (fun k => N (φ k) t ω) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 htail_tendsto) (ε / 2) (half_pos hε)
      refine ⟨K, fun m hm k hk => ?_⟩
      have hbound : |N (φ m) t ω - N (φ k) t ω| ≤
          (∑' r : ℕ, S (r + min m k) ω).toReal := by
        rcases le_total k m with hkm | hmk
        · have := h_bound k m hkm t ht
          simpa [min_eq_right hkm] using this
        · have := h_bound m k hmk t ht
          rw [abs_sub_comm]
          simpa [min_eq_left hmk] using this
      have hmin : K ≤ min m k := le_min hm hk
      have htail : (∑' r : ℕ, S (r + min m k) ω).toReal < ε / 2 := by
        have := hK (min m k) hmin
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at this
      rw [Real.dist_eq]
      exact hbound.trans_lt (htail.trans (half_lt_self hε))
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hL_eq : Filter.limsup (fun k => N (φ k) t ω) atTop = L := hL.limsup_eq
    rw [hL_eq]
    exact hL
  have huniform : TendstoUniformlyOn (fun k t => N (φ k) t ω)
      (fun t => Filter.limsup (fun k => N (φ k) t ω) atTop) atTop (Set.Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.1 htail_tendsto) (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop K] with k hk t ht
    have hlim : Tendsto (fun m => N (φ m) t ω) atTop
        (𝓝 (Filter.limsup (fun m => N (φ m) t ω) atTop)) := hconv t ht
    have hbound : ∀ᶠ m in atTop,
        |N (φ m) t ω - N (φ k) t ω| ≤ (∑' r : ℕ, S (r + k) ω).toReal :=
      Filter.eventually_atTop.2 ⟨k, fun m hm => h_bound k m hm t ht⟩
    have habs : |Filter.limsup (fun m => N (φ m) t ω) atTop - N (φ k) t ω| ≤
        (∑' r : ℕ, S (r + k) ω).toReal := by
      have h1 : Tendsto (fun m => |N (φ m) t ω - N (φ k) t ω|) atTop
          (𝓝 |Filter.limsup (fun m => N (φ m) t ω) atTop - N (φ k) t ω|) :=
        (hlim.sub_const (N (φ k) t ω)).abs
      exact le_of_tendsto h1 hbound
    have hk' : (∑' r : ℕ, S (r + k) ω).toReal < ε / 2 := by
      have := hK k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at this
    rw [Real.dist_eq]
    exact habs.trans_lt (hk'.trans (half_lt_self hε))
  exact ⟨hconv, huniform.continuousOn
    (Eventually.frequently (Eventually.of_forall fun k => (hcont (φ k)).continuousOn))⟩

omit [𝓕.IsRightContinuous] in
private lemma eLpNorm_iSup_enorm_sub_le
    {D : Set ℝ≥0} {T : ℝ≥0} (hDsub : D ⊆ Set.Icc (0 : ℝ≥0) T) (hTmem : T ∈ D)
    (hDcount : D.Countable)
    {N : ℕ → ℝ≥0 → Ω → ℝ} (hn : ∀ i, Martingale (N i) 𝓕 P) (a b : ℕ) :
    eLpNorm (fun ω => ⨆ t : D, ‖N a t.1 ω - N b t.1 ω‖ₑ) (ENNReal.ofReal 2) P ≤
      ENNReal.ofReal 2 *
        eLpNorm (fun ω => N a T ω - N b T ω) (ENNReal.ofReal 2) P := by
  have : Countable D := hDcount.to_subtype
  let ι := {s : D // s.1 ≤ T}
  have : Countable ι := inferInstance
  let tmax : ι := ⟨⟨T, hTmem⟩, le_rfl⟩
  let 𝓗 : Filtration ι m :=
    { seq := fun s => 𝓕 s.1.1
      mono' := fun a b hab => 𝓕.mono hab
      le' := fun s => 𝓕.le s.1.1 }
  let M : ι → Ω → ℝ := fun s ω => N a s.1.1 ω - N b s.1.1 ω
  have hΔ : Martingale (fun t ω => N a t ω - N b t ω) 𝓕 P := (hn a).sub (hn b)
  have hM : Martingale M 𝓗 P := by
    refine ⟨fun s => ?_, fun s t hst => ?_⟩
    · exact hΔ.stronglyMeasurable s.1.1
    · exact hΔ.condExp_ae_eq hst
  have hdoob := Kallenberg.eLpNorm_iSup_enorm_le hM (p := (2 : ℝ)) (q := (2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) tmax
  have hsup_eq : (fun ω => ⨆ s ≤ tmax, ‖M s ω‖ₑ) =
      (fun ω => ⨆ t : D, ‖N a t.1 ω - N b t.1 ω‖ₑ) := by
    funext ω
    refine le_antisymm ?_ ?_
    · refine iSup_le fun s => iSup_le fun _ => ?_
      exact le_iSup (fun t : D => ‖N a t.1 ω - N b t.1 ω‖ₑ) s.1
    · refine iSup_le fun t : D => ?_
      let s : ι := ⟨t, (hDsub t.2).2⟩
      have hle : ‖M s ω‖ₑ ≤ ⨆ s ≤ tmax, ‖M s ω‖ₑ :=
        le_iSup_of_le s (le_iSup_of_le (show s ≤ tmax from s.2) le_rfl)
      exact hle
  rw [hsup_eq] at hdoob
  have hMtop : (M tmax) = (fun ω => N a T ω - N b T ω) := rfl
  rwa [hMtop] at hdoob

private lemma fixedT (h𝓕 : 𝓕.IsCompleteFor P)
    (r : ℕ → Ω → WithTop ℝ≥0) (hr : ∀ i, IsStoppingTime 𝓕 (r i))
    (hr_mono : ∀ ω, Monotone fun i => r i ω)
    (N : ℕ → ℝ≥0 → Ω → ℝ) (hn : ∀ i, Martingale (N i) 𝓕 P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous fun t => N i t ω)
    (hb : ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ i t, |N i t ω| ≤ K)
    (hs : ∀ i j, i ≤ j → Indistinguishable P (N i) (stoppedProcess (N j) (r i)))
    (T : ℝ≥0) :
    ∀ᵐ ω ∂P,
      ContinuousOn (fun t => limitProcess N t ω) (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc (0 : ℝ≥0) T,
        Tendsto (fun i => N i t ω) atTop (𝓝 (limitProcess N t ω))) ∧
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
        N i t ω = stoppedProcess (limitProcess N) (r i) t ω) := by
  classical
  obtain ⟨K, hK⟩ := hb
  have hKabs : ∀ᵐ ω ∂P, ∀ i t, |N i t ω| ≤ |K| :=
    hK.mono fun ω hω i t => (hω i t).trans (le_abs_self K)
  have hY : Martingale (fun i ω => N i T ω) (discreteTimeChange r hr hr_mono T) P :=
    discreteMartingale h𝓕 r hr hr_mono N hn hc hs T
  have hY_bdd : ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ i, |N i T ω| ≤ K :=
    ⟨K, hK.mono fun ω hω i => hω i T⟩
  have hconvT : ∀ᵐ ω ∂P, ∃ L : ℝ, Tendsto (fun i => N i T ω) atTop (𝓝 L) := by
    obtain ⟨K, hK⟩ := hY_bdd
    have hKabs : ∀ᵐ ω ∂P, ∀ i, |N i T ω| ≤ |K| :=
      hK.mono fun ω hω i => (hω i).trans (le_abs_self K)
    have hP : P ≠ 0 := by
      intro h
      have := measure_univ (μ := P)
      simp [h] at this
    have hconst : eLpNorm (fun _ : Ω => (|K| : ℝ)) (1 : ℝ≥0∞) P = ENNReal.ofReal |K| := by
      rw [eLpNorm_const]
      · simp [Real.enorm_eq_ofReal_abs]
      · simp
      · exact hP
    refine hY.submartingale.exists_ae_tendsto_of_bdd (R := Real.toNNReal |K|) fun i => ?_
    calc
      eLpNorm (fun ω => N i T ω) (1 : ℝ≥0∞) P
          ≤ eLpNorm (fun _ : Ω => (|K| : ℝ)) (1 : ℝ≥0∞) P := by
            refine eLpNorm_mono_enorm_ae ?_ ?_
            · exact ((hY.stronglyMeasurable i).measurable.mono
                (Filtration.le (discreteTimeChange r hr hr_mono T) i) le_rfl).aestronglyMeasurable
            · filter_upwards [hKabs] with ω hω
              have h1 : ‖N i T ω‖ₑ = ENNReal.ofReal |N i T ω| := by
                simp [Real.enorm_eq_ofReal_abs]
              have h2 : ‖(|K| : ℝ)‖ₑ = ENNReal.ofReal |K| := by
                simp [Real.enorm_eq_ofReal_abs]
              rw [h1, h2]
              exact ENNReal.ofReal_le_ofReal (hω i)
      _ = ENNReal.ofReal |K| := hconst
  have hconvT_lim : ∀ᵐ ω ∂P,
      Tendsto (fun i => N i T ω) atTop (𝓝 (limitProcess N T ω)) := by
    filter_upwards [hconvT] with ω hω
    obtain ⟨L, hL⟩ := hω
    have hlim : limitProcess N T ω = L := hL.limsup_eq
    rwa [hlim]
  have hL2 : Tendsto
      (fun i => eLpNorm (fun ω => N i T ω - limitProcess N T ω) (ENNReal.ofReal 2) P)
      atTop (𝓝 0) :=
    tendsto_eLpNorm_sub_of_bounded
      ((measurable_limitProcess hn T).mono (𝓕.le T) le_rfl)
      (fun i => ((hn i).stronglyMeasurable T).measurable.mono (𝓕.le T) le_rfl)
      hconvT_lim ⟨K, hKabs.mono fun ω hω i => hω i T⟩
  obtain ⟨φ, hφ_strict, hφ_bound⟩ := exists_subseq_le_half_pow hL2
  have hΔ_bound : ∀ k : ℕ,
      eLpNorm (fun ω => N (φ (k + 1)) T ω - N (φ k) T ω) (ENNReal.ofReal 2) P ≤
        (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    have htri : eLpNorm (fun ω => N (φ (k + 1)) T ω - N (φ k) T ω)
          (ENNReal.ofReal 2) P ≤
        eLpNorm (fun ω => N (φ (k + 1)) T ω - limitProcess N T ω) (ENNReal.ofReal 2) P +
          eLpNorm (fun ω => N (φ k) T ω - limitProcess N T ω) (ENNReal.ofReal 2) P := by
      have h := eLpNorm_sub_le (μ := P) (p := ENNReal.ofReal 2)
        (f := fun ω => N (φ (k + 1)) T ω - limitProcess N T ω)
        (g := fun ω => N (φ k) T ω - limitProcess N T ω) (by norm_num)
      refine le_trans (le_of_eq ?_) h
      congr 1
      funext ω
      simp only [Pi.sub_apply]
      ring
    have h1 := hφ_bound (k + 1)
    have h2 := hφ_bound k
    have hsum : (1 / 2 : ℝ≥0∞) ^ (k + 2) + (1 / 2 : ℝ≥0∞) ^ (k + 1) ≤
        (1 / 2 : ℝ≥0∞) ^ k := by
      have hA : (1 / 2 : ℝ≥0∞) ^ (k + 2) ≤ (1 / 2 : ℝ≥0∞) ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (by positivity) (by norm_num)
      calc
        (1 / 2 : ℝ≥0∞) ^ (k + 2) + (1 / 2 : ℝ≥0∞) ^ (k + 1)
            ≤ (1 / 2 : ℝ≥0∞) ^ (k + 1) + (1 / 2 : ℝ≥0∞) ^ (k + 1) := by
              exact add_le_add hA le_rfl
        _ = (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ (k + 1) := by rw [two_mul]
        _ = (1 / 2 : ℝ≥0∞) ^ k := by
              rw [pow_succ']
              rw [← mul_assoc]
              have htwo : (2 : ℝ≥0∞) * (1 / 2) = 1 := by
                have h := ENNReal.mul_inv_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
                simpa using h
              rw [htwo, one_mul]
    exact htri.trans ((add_le_add h1 h2).trans hsum)
  obtain ⟨D0, hD0count, hD0sub, hD0dense⟩ :=
    TopologicalSpace.exists_countable_dense_subset (Set.Icc (0 : ℝ≥0) T)
  let D : Set ℝ≥0 := insert T D0
  have hDcount : D.Countable := hD0count.insert T
  have hDsub : D ⊆ Set.Icc (0 : ℝ≥0) T := by
    intro s hs
    rcases hs with rfl | hs
    · exact ⟨zero_le, le_rfl⟩
    · exact hD0sub hs
  have hTmem : T ∈ D := Set.mem_insert T D0
  have hDdense : Set.Icc (0 : ℝ≥0) T ⊆ closure D := fun s hs =>
    closure_mono (Set.subset_insert T D0) (hD0dense hs)
  have : Countable D := hDcount.to_subtype
  let S : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    ⨆ t : D, ‖N (φ (k + 1)) t.1 ω - N (φ k) t.1 ω‖ₑ
  have hS_meas : ∀ k, Measurable (S k) := by
    intro k
    refine Measurable.iSup fun t : D => ?_
    have h1 : Measurable (fun ω => N (φ (k + 1)) t.1 ω) :=
      ((hn (φ (k + 1))).stronglyMeasurable t.1).measurable.mono (𝓕.le t.1) le_rfl
    have h2 : Measurable (fun ω => N (φ k) t.1 ω) :=
      ((hn (φ k)).stronglyMeasurable t.1).measurable.mono (𝓕.le t.1) le_rfl
    exact measurable_enorm.comp (h1.sub h2)
  have h_int_S : ∀ k, ∫⁻ ω, S k ω ∂P ≤ (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    have hle1 : eLpNorm (S k) (1 : ℝ≥0∞) P ≤ eLpNorm (S k) (ENNReal.ofReal 2) P :=
      eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
    have heq : eLpNorm (S k) (1 : ℝ≥0∞) P = ∫⁻ ω, S k ω ∂P := by
      rw [eLpNorm_one_eq_lintegral_enorm (hS_meas k).aestronglyMeasurable]
      simp
    have hdoob := eLpNorm_iSup_enorm_sub_le hDsub hTmem hDcount hn (φ (k + 1)) (φ k)
    have hle2 : eLpNorm (S k) (ENNReal.ofReal 2) P ≤
        (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ k := by
      calc
        eLpNorm (S k) (ENNReal.ofReal 2) P
            ≤ ENNReal.ofReal 2 *
                eLpNorm (fun ω => N (φ (k + 1)) T ω - N (φ k) T ω)
                  (ENNReal.ofReal 2) P := hdoob
        _ ≤ ENNReal.ofReal 2 * (1 / 2 : ℝ≥0∞) ^ k := by
              gcongr
              exact hΔ_bound k
        _ = (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ k := by norm_num
    rw [← heq]
    exact hle1.trans hle2
  have h_sum_int_ne : (∑' k : ℕ, ∫⁻ ω, S k ω ∂P) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h_int_S)
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top (by norm_num) ?_
    rw [show (1 / 2 : ℝ≥0∞) = 2⁻¹ by norm_num, ENNReal.tsum_geometric_two]
    norm_num
  have h_lintegral_tsum_ne : ∫⁻ ω, (∑' k, S k ω) ∂P ≠ ⊤ := by
    rw [lintegral_tsum (fun k => (hS_meas k).aemeasurable)]
    exact h_sum_int_ne
  have hsum_ae : ∀ᵐ ω ∂P, (∑' k, S k ω) ≠ ⊤ := by
    filter_upwards [ae_lt_top (Measurable.tsum hS_meas) h_lintegral_tsum_ne] with ω hω
    exact hω.ne
  have hdist : ∀ᵐ ω ∂P, ∀ i j, i ≤ j → ∀ t, N i t ω = stoppedProcess (N j) (r i) t ω := by
    have h1 : ∀ p : {p : ℕ × ℕ // p.1 ≤ p.2}, ∀ᵐ ω ∂P, ∀ t,
        N p.1.1 t ω = stoppedProcess (N p.1.2) (r p.1.1) t ω :=
      fun p => hs p.1.1 p.1.2 p.2
    have h2 : ∀ᵐ ω ∂P, ∀ p : {p : ℕ × ℕ // p.1 ≤ p.2}, ∀ t,
        N p.1.1 t ω = stoppedProcess (N p.1.2) (r p.1.1) t ω := ae_all_iff.2 h1
    filter_upwards [h2] with ω hω i j hij t
    exact hω ⟨(i, j), hij⟩ t
  have hcont_all : ∀ᵐ ω ∂P, ∀ i, Continuous fun t => N i t ω := ae_all_iff.2 hc
  have hgood : ∀ᵐ ω ∂P,
      (∀ i, Continuous fun t => N i t ω) ∧
      (∀ i j, i ≤ j → ∀ t, N i t ω = stoppedProcess (N j) (r i) t ω) ∧
      (∑' k, S k ω) ≠ ⊤ := by
    filter_upwards [hcont_all, hdist, hsum_ae] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  filter_upwards [hgood] with ω hgoodω
  obtain ⟨hcontω, hdistω, hsumω⟩ := hgoodω
  let fT : ℝ≥0 → Ω → ℝ := fun t ω => Filter.limsup (fun k => N (φ k) t ω) atTop
  have hsub := subseq_tendstoUniformlyOn_of_summable_sup hDsub hDdense hcontω
    (fun k t => le_iSup (fun t' : D =>
      ‖N (φ (k + 1)) t'.1 ω - N (φ k) t'.1 ω‖ₑ) t) hsumω
  have hconv_sub : ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      Tendsto (fun k => N (φ k) t ω) atTop (𝓝 (fT t ω)) := hsub.1
  have hfT_cont : ContinuousOn (fun t => fT t ω) (Set.Icc 0 T) := hsub.2
  have hunstop_le : ∀ (τ : WithTop ℝ≥0) (t : ℝ≥0),
      (min (t : WithTop ℝ≥0) τ).untopA ≤ t := by
    intro τ t
    cases τ with
    | top =>
      rw [Kallenberg.Internal.StochasticCalculus.untopA_min_top]
    | coe c =>
      rw [Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
      exact min_le_left _ _
  have hrec_fT : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      N i t ω = stoppedProcess fT (r i) t ω := by
    intro i t ht
    let u : ℝ≥0 := (min (t : WithTop ℝ≥0) (r i ω)).untopA
    have hu_mem : u ∈ Set.Icc (0 : ℝ≥0) T :=
      ⟨zero_le, (hunstop_le (r i ω) t).trans ht.2⟩
    have hconv_u : Tendsto (fun k => N (φ k) u ω) atTop (𝓝 (fT u ω)) := hconv_sub u hu_mem
    have h_eq : ∀ᶠ k in atTop, N i t ω = N (φ k) u ω := by
      filter_upwards [eventually_ge_atTop i] with k hk
      have hik : i ≤ φ k := (hφ_strict.id_le i).trans (hφ_strict.monotone hk)
      have hdist := hdistω i (φ k) hik t
      rw [hdist]
      rfl
    have h_lim : Tendsto (fun k => N i t ω) atTop (𝓝 (fT u ω)) :=
      hconv_u.congr' (h_eq.mono fun k hk => hk.symm)
    have heq : N i t ω = fT u ω := tendsto_nhds_unique tendsto_const_nhds h_lim
    rw [heq]
    rfl
  let rLim : Ω → WithTop ℝ≥0 := fun ω => ⨆ i, r i ω
  have hr_tendsto : Tendsto (fun i => r i ω) atTop (𝓝 (rLim ω)) :=
    tendsto_atTop_iSup (hr_mono ω)
  have hφr_tendsto : Tendsto (fun k => r (φ k) ω) atTop (𝓝 (rLim ω)) :=
    hr_tendsto.comp hφ_strict.tendsto_atTop
  have hmin_φ_tendsto : ∀ t : ℝ≥0,
      Tendsto (fun k => min (t : WithTop ℝ≥0) (r (φ k) ω)) atTop
        (𝓝 (min (t : WithTop ℝ≥0) (rLim ω))) := fun t =>
    ((Continuous.min continuous_const continuous_id).tendsto (rLim ω)).comp hφr_tendsto
  have hτ_φ_tendsto : ∀ t : ℝ≥0,
      Tendsto (fun k => (min (t : WithTop ℝ≥0) (r (φ k) ω)).untopA) atTop
        (𝓝 ((min (t : WithTop ℝ≥0) (rLim ω)).untopA)) := by
    intro t
    have hne : min (t : WithTop ℝ≥0) (rLim ω) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
    exact (WithTop.tendsto_untopA (ι := ℝ≥0) hne).comp (hmin_φ_tendsto t)
  have hconst : ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      fT t ω = fT ((min (t : WithTop ℝ≥0) (rLim ω)).untopA) ω := by
    intro t ht
    let uLim : ℝ≥0 := (min (t : WithTop ℝ≥0) (rLim ω)).untopA
    have huLim_mem : uLim ∈ Set.Icc (0 : ℝ≥0) T :=
      ⟨zero_le, (hunstop_le (rLim ω) t).trans ht.2⟩
    have hτ_mem : ∀ᶠ k in atTop,
        (min (t : WithTop ℝ≥0) (r (φ k) ω)).untopA ∈ Set.Icc (0 : ℝ≥0) T :=
      Eventually.of_forall fun k => ⟨zero_le, (hunstop_le (r (φ k) ω) t).trans ht.2⟩
    have hfT_tendsto : Tendsto
        (fun k => fT ((min (t : WithTop ℝ≥0) (r (φ k) ω)).untopA) ω)
        atTop (𝓝 (fT uLim ω)) :=
      (hfT_cont.continuousWithinAt huLim_mem).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hτ_φ_tendsto t, hτ_mem⟩)
    have h1 : Tendsto (fun k => N (φ k) t ω) atTop (𝓝 (fT t ω)) := hconv_sub t ht
    have h2 : Tendsto (fun k => N (φ k) t ω) atTop (𝓝 (fT uLim ω)) := by
      refine hfT_tendsto.congr' ?_
      filter_upwards with k
      have h := hrec_fT (φ k) t ht
      simpa [stoppedProcess] using h.symm
    exact tendsto_nhds_unique h1 h2
  have hN_tendsto_fT : ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      Tendsto (fun i => N i t ω) atTop (𝓝 (fT t ω)) := by
    intro t ht
    let uLim : ℝ≥0 := (min (t : WithTop ℝ≥0) (rLim ω)).untopA
    have huLim_mem : uLim ∈ Set.Icc (0 : ℝ≥0) T :=
      ⟨zero_le, (hunstop_le (rLim ω) t).trans ht.2⟩
    have hu_tendsto : Tendsto (fun i => (min (t : WithTop ℝ≥0) (r i ω)).untopA) atTop
        (𝓝 uLim) := by
      have hmin : Tendsto (fun i => min (t : WithTop ℝ≥0) (r i ω)) atTop
          (𝓝 (min (t : WithTop ℝ≥0) (rLim ω))) :=
        ((Continuous.min continuous_const continuous_id).tendsto (rLim ω)).comp hr_tendsto
      have hne : min (t : WithTop ℝ≥0) (rLim ω) ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
      exact (WithTop.tendsto_untopA (ι := ℝ≥0) hne).comp hmin
    have hfT_tendsto : Tendsto (fun i => fT ((min (t : WithTop ℝ≥0) (r i ω)).untopA) ω)
        atTop (𝓝 (fT uLim ω)) := by
      have hmemi : ∀ᶠ i in atTop,
          (min (t : WithTop ℝ≥0) (r i ω)).untopA ∈ Set.Icc (0 : ℝ≥0) T :=
        Eventually.of_forall fun i => ⟨zero_le, (hunstop_le (r i ω) t).trans ht.2⟩
      exact (hfT_cont.continuousWithinAt huLim_mem).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hu_tendsto, hmemi⟩)
    have hN_tendsto : Tendsto (fun i => N i t ω) atTop (𝓝 (fT uLim ω)) := by
      refine hfT_tendsto.congr' ?_
      filter_upwards with i
      have h := hrec_fT i t ht
      simpa [stoppedProcess] using h.symm
    have hconst_t : fT t ω = fT uLim ω := hconst t ht
    rw [hconst_t]
    exact hN_tendsto
  have hlimit_eq : ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      limitProcess N t ω = fT t ω := by
    intro t ht
    have hlimsup := (hN_tendsto_fT t ht).limsup_eq
    simpa [limitProcess] using hlimsup
  have hconv_lim : ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      Tendsto (fun i => N i t ω) atTop (𝓝 (limitProcess N t ω)) := by
    intro t ht
    rw [hlimit_eq t ht]
    exact hN_tendsto_fT t ht
  have hcont_lim : ContinuousOn (fun t => limitProcess N t ω) (Set.Icc 0 T) :=
    hfT_cont.congr (fun t ht => hlimit_eq t ht)
  have hstop_lim : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ≥0) T,
      N i t ω = stoppedProcess (limitProcess N) (r i) t ω := by
    intro i t ht
    let u : ℝ≥0 := (min (t : WithTop ℝ≥0) (r i ω)).untopA
    have hu_mem : u ∈ Set.Icc (0 : ℝ≥0) T :=
      ⟨zero_le, (hunstop_le (r i ω) t).trans ht.2⟩
    rw [hrec_fT i t ht]
    change fT u ω = limitProcess N u ω
    exact (hlimit_eq u hu_mem).symm
  exact ⟨hcont_lim, hconv_lim, hstop_lim⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma measurable_limitProcess_ambient {N : ℕ → ℝ≥0 → Ω → ℝ}
    (hn : ∀ i, Martingale (N i) 𝓕 P) (t : ℝ≥0) :
    Measurable (limitProcess N t) :=
  (measurable_limitProcess hn t).mono (𝓕.le t) le_rfl

/-- Given continuous bounded martingales `N i` that are consistently stopped at increasing stopping
times `r i`, there is a continuous martingale `M` such that `N i` is `M` stopped at `r i` for every
`i`. -/
theorem limit (h𝓕 : 𝓕.IsCompleteFor P)
    (r : ℕ → Ω → WithTop ℝ≥0) (hr : ∀ i, IsStoppingTime 𝓕 (r i))
    (hm : ∀ᵐ ω ∂P, Monotone fun i => r i ω)
    (N : ℕ → ℝ≥0 → Ω → ℝ) (hn : ∀ i, Martingale (N i) 𝓕 P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous fun t => N i t ω)
    (hb : ∃ K : ℝ, ∀ᵐ ω ∂P, ∀ i t, |N i t ω| ≤ K)
    (hs : ∀ i j, i ≤ j → Indistinguishable P (N i) (stoppedProcess (N j) (r i))) :
    ∃ M, Martingale M 𝓕 P ∧
      (∀ i, Indistinguishable P (N i) (stoppedProcess M (r i))) ∧
      ∀ᵐ ω ∂P, Continuous fun t => M t ω := by
  classical
  -- Replace `r` by its running maximum so that it is monotone everywhere.
  let r' : ℕ → Ω → WithTop ℝ≥0 := runningMax r
  have hr' : ∀ i, IsStoppingTime 𝓕 (r' i) := runningMax_isStoppingTime r hr
  have hr'_mono : ∀ ω, Monotone fun i => r' i ω := runningMax_monotone r
  have hr'_eq : ∀ᵐ ω ∂P, ∀ i, r' i ω = r i ω := runningMax_eq_ae r hm
  have hs' : ∀ i j, i ≤ j → Indistinguishable P (N i) (stoppedProcess (N j) (r' i)) := by
    intro i j hij
    refine (hs i j hij).trans ?_
    filter_upwards [hr'_eq] with ω hω t
    exact (Kallenberg.Internal.StochasticCalculus.stoppedProcess_congr_time
      (M := N j) (σ := r' i) (τ := r i) (hω i) t).symm
  -- For every integer time `H`, the limit process is continuous on `[0, H]`, is the a.s. limit of
  -- `N i`, and recovers all stopped processes on `[0, H]`.
  have hfixed : ∀ H : ℕ, ∀ᵐ ω ∂P,
      ContinuousOn (fun t => limitProcess N t ω) (Set.Icc 0 (H : ℝ≥0)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ≥0) (H : ℝ≥0),
        Tendsto (fun i => N i t ω) atTop (𝓝 (limitProcess N t ω))) ∧
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ≥0) (H : ℝ≥0),
        N i t ω = stoppedProcess (limitProcess N) (r' i) t ω) :=
    fun H => fixedT h𝓕 r' hr' hr'_mono N hn hc hb hs' (H : ℝ≥0)
  have hall : ∀ᵐ ω ∂P, ∀ H : ℕ,
      ContinuousOn (fun t => limitProcess N t ω) (Set.Icc 0 (H : ℝ≥0)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ≥0) (H : ℝ≥0),
        Tendsto (fun i => N i t ω) atTop (𝓝 (limitProcess N t ω))) ∧
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ≥0) (H : ℝ≥0),
        N i t ω = stoppedProcess (limitProcess N) (r' i) t ω) :=
    ae_all_iff.2 hfixed
  -- Global continuity of the limit process.
  have hcont : ∀ᵐ ω ∂P, Continuous fun t => limitProcess N t ω := by
    filter_upwards [hall] with ω hω
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨H, hH⟩ := exists_nat_gt t
    have ht_mem : t ∈ Set.Icc (0 : ℝ≥0) (H : ℝ≥0) := ⟨zero_le, le_of_lt hH⟩
    have hmem_nhds : Set.Icc (0 : ℝ≥0) (H : ℝ≥0) ∈ 𝓝 t := by
      refine Filter.mem_of_superset (isOpen_Iio.mem_nhds hH) ?_
      intro s hs
      exact ⟨zero_le, le_of_lt hs⟩
    exact ((hω H).1.continuousWithinAt ht_mem).continuousAt hmem_nhds
  -- Global a.s. convergence of `N i t` to the limit process.
  have hconv_all : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Tendsto (fun i => N i t ω) atTop (𝓝 (limitProcess N t ω)) := by
    filter_upwards [hall] with ω hω t
    obtain ⟨H, hH⟩ := exists_nat_gt t
    exact (hω H).2.1 t ⟨zero_le, le_of_lt hH⟩
  -- The limit process recovers every stopped process.
  have hind : ∀ i, Indistinguishable P (N i) (stoppedProcess (limitProcess N) (r i)) := by
    have hind' : ∀ i, Indistinguishable P (N i) (stoppedProcess (limitProcess N) (r' i)) := by
      intro i
      filter_upwards [hall] with ω hω t
      obtain ⟨H, hH⟩ := exists_nat_gt t
      exact (hω H).2.2 i t ⟨zero_le, le_of_lt hH⟩
    intro i
    refine (hind' i).trans ?_
    filter_upwards [hr'_eq] with ω hω t
    exact Kallenberg.Internal.StochasticCalculus.stoppedProcess_congr_time
      (M := limitProcess N) (σ := r' i) (τ := r i) (hω i) t
  -- Integrability and a.e. boundedness of the limit process.
  obtain ⟨K, hK⟩ := hb
  have hKabs : ∀ᵐ ω ∂P, ∀ i t, |N i t ω| ≤ |K| :=
    hK.mono fun ω hω i t => (hω i t).trans (le_abs_self K)
  have hM_bdd : ∀ᵐ ω ∂P, ∀ t, |limitProcess N t ω| ≤ |K| := by
    filter_upwards [hKabs, hconv_all] with ω hKω hconvω t
    exact le_of_tendsto' (hconvω t).abs (fun i => hKω i t)
  have hM_int : ∀ t, Integrable (limitProcess N t) P := by
    intro t
    refine Integrable.mono' (integrable_const (|K|))
      (measurable_limitProcess_ambient hn t).aestronglyMeasurable ?_
    filter_upwards [hM_bdd] with ω hω
    simpa [Real.norm_eq_abs] using hω t
  -- Martingale property via bounded convergence of conditional expectations.
  have hM_mart : Martingale (limitProcess N) 𝓕 P := by
    refine ⟨fun t => (measurable_limitProcess hn t).stronglyMeasurable, fun s t hst => ?_⟩
    have hbound : ∀ n, ∀ᵐ ω ∂P, ‖N n t ω‖ ≤ |K| := by
      intro n
      filter_upwards [hKabs] with ω hω
      simpa [Real.norm_eq_abs] using hω n t
    have hbound_s : ∀ n, ∀ᵐ ω ∂P, ‖N n s ω‖ ≤ |K| := by
      intro n
      filter_upwards [hKabs] with ω hω
      simpa [Real.norm_eq_abs] using hω n s
    have hfg : ∀ n, P[N n t | 𝓕 s] =ᵐ[P] P[N n s | 𝓕 s] := by
      intro n
      have hcond_self : P[N n s | 𝓕 s] =ᵐ[P] N n s :=
        Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝓕.le s)
          ((hn n).stronglyMeasurable s) ((hn n).integrable s))
      exact ((hn n).condExp_ae_eq hst).trans hcond_self.symm
    have hcond_ts := tendsto_condExp_unique (m := 𝓕 s) (μ := P)
      (fun n => N n t) (fun n => N n s) (limitProcess N t) (limitProcess N s)
      (fun n => (hn n).integrable t) (fun n => (hn n).integrable s)
      (hconv_all.mono fun ω hω => hω t) (hconv_all.mono fun ω hω => hω s)
      (fun _ => |K|) (integrable_const (|K|)) (fun _ => |K|) (integrable_const (|K|))
      hbound hbound_s hfg
    refine hcond_ts.trans ?_
    exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝓕.le s)
      (measurable_limitProcess hn s).stronglyMeasurable (hM_int s))
  exact ⟨limitProcess N, hM_mart, hind, hcont⟩

end LifetimeLimit

end Kallenberg.Internal.StochasticGeometry
