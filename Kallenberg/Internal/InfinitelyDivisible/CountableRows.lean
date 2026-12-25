/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.InfinitelyDivisible.CountableDefinitions
public import Kallenberg.Internal.InfinitelyDivisible.Approximation
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Countable rows: finite laws in `[-∞, ∞]^d`, finite subrows, Proposition 7.2(i) -/

@[expose] public section

set_option linter.style.haveILetI false

namespace Kallenberg.Internal.InfinitelyDivisible.Countable

open Filter MeasureTheory ProbabilityTheory Topology
open scoped Topology ENNReal NNReal

variable {d : ℕ}

/-- `extVec` is continuous. -/
theorem continuous_extVec : Continuous (@extVec d) := by
  exact continuous_pi fun _ ↦ continuous_coe_real_ereal.comp (PiLp.continuous_apply 2 _ _)

/-- `extVec` is measurable. -/
theorem measurable_extVec : Measurable (@extVec d) := continuous_extVec.measurable

/-- The coordinatewise real-valued left inverse of `extVec`, extended arbitrarily at infinite
coordinates. -/
def extVecLeftInv (x : Fin d → EReal) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (x i).toReal

/-- The measurable left inverse fixes every finite vector. -/
@[simp] theorem extVecLeftInv_extVec (x : EuclideanSpace ℝ (Fin d)) :
    extVecLeftInv (extVec x) = x := by
  ext i
  simp [extVecLeftInv, extVec]

/-- `extVec` is injective. -/
theorem injective_extVec : Function.Injective (@extVec d) := by
  intro x y h
  have := congrArg extVecLeftInv h
  simpa only [extVecLeftInv_extVec] using this

/-- `extVecLeftInv` is measurable. -/
theorem measurable_extVecLeftInv : Measurable (@extVecLeftInv d) := by
  apply (WithLp.measurable_toLp 2 _).comp
  apply Measurable.of_eval
  intro i
  exact measurable_ereal_toReal.comp (measurable_pi_apply i)

/-- `extVecLeftInv` is continuous at every finite extended vector. -/
theorem continuousAt_extVecLeftInv (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousAt extVecLeftInv (extVec x) := by
  apply (PiLp.continuous_toLp 2 _).continuousAt.comp
  apply continuousAt_pi.mpr
  intro i
  exact (EReal.tendsto_toReal (by simp [extVec]) (by simp [extVec])).comp
    (continuous_apply i).continuousAt

/-- `extVec` is an open embedding of finite-dimensional Euclidean space into `[-∞,∞]^d`. -/
theorem isOpenEmbedding_extVec : Topology.IsOpenEmbedding (@extVec d) := by
  have hto : Topology.IsOpenEmbedding
      (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
    (PiLp.homeomorph 2 fun _ : Fin d ↦ ℝ).isOpenEmbedding
  have hpi : Topology.IsOpenEmbedding (Pi.map fun _ : Fin d ↦ (Real.toEReal : ℝ → EReal)) :=
    Topology.IsOpenEmbedding.piMap fun _ ↦ EReal.isOpenEmbedding_coe
  exact hpi.comp hto

/-- Weak convergence of probability laws on Euclidean space is equivalent to weak convergence of
their images under `extVec`. -/
theorem tendsto_probabilityMeasure_map_extVec_iff
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (μ : ι → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun n ↦ μ n |>.map extVec) l
        (𝓝 (ρ.map extVec)) ↔ Tendsto μ l (𝓝 ρ) := by
  constructor
  · intro h
    apply MeasureTheory.tendsto_of_forall_isOpen_le_liminf'
    intro G hG
    have hopen : IsOpen (extVec '' G) := isOpenEmbedding_extVec.isOpenMap G hG
    have hlim := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hopen
    have hmap (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        (ν.map extVec : Measure (Fin d → EReal)) (extVec '' G) =
          (ν : Measure (EuclideanSpace ℝ (Fin d))) G := by
      change (Measure.map extVec (ν : Measure _)) (extVec '' G) = _
      rw [Measure.map_apply measurable_extVec hopen.measurableSet,
        Set.preimage_image_eq G injective_extVec]
    simpa only [hmap] using hlim
  · intro h
    exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ρ h continuous_extVec

/-- Convergence in distribution to a finite vector is equivalent after applying `extVec`. The
probability spaces may vary with the index. -/
theorem tendstoInDistribution_extVec_iff
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {Ω : ι → Type*} {Ω' : Type*}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : (n : ι) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (n : ι) → Ω n → EuclideanSpace ℝ (Fin d)}
    {Z : Ω' → EuclideanSpace ℝ (Fin d)} :
    TendstoInDistribution (fun n ω ↦ extVec (X n ω)) l (fun ω ↦ extVec (Z ω)) P P' ↔
      TendstoInDistribution X l Z P P' := by
  constructor
  · intro h
    have hX : ∀ n, AEMeasurable (X n) (P n) := fun n ↦ by
      simpa only [Function.comp_def, extVecLeftInv_extVec] using
        measurable_extVecLeftInv.comp_aemeasurable (h.forall_aemeasurable n)
    have hZ : AEMeasurable Z P' := by
      simpa only [Function.comp_def, extVecLeftInv_extVec] using
        measurable_extVecLeftInv.comp_aemeasurable h.aemeasurable_limit
    refine ⟨hX, hZ, ?_⟩
    have himg : Tendsto (fun n ↦
        ProbabilityMeasure.map (⟨(P n).map (X n), inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (@extVec d)) l
        (𝓝 (ProbabilityMeasure.map (⟨P'.map Z, inferInstance⟩ :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (@extVec d))) := by
      have hmap (n : ι) :
          ProbabilityMeasure.map (⟨(P n).map (X n), inferInstance⟩ :
            ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (@extVec d) =
            (⟨(P n).map (fun ω ↦ extVec (X n ω)), inferInstance⟩ :
              ProbabilityMeasure (Fin d → EReal)) := by
        apply ProbabilityMeasure.toMeasure_injective
        change Measure.map extVec ((P n).map (X n)) =
          (P n).map (fun ω ↦ extVec (X n ω))
        exact AEMeasurable.map_map_of_aemeasurable measurable_extVec.aemeasurable (hX n)
      have hmapZ :
          ProbabilityMeasure.map (⟨P'.map Z, inferInstance⟩ :
            ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) (@extVec d) =
            (⟨P'.map (fun ω ↦ extVec (Z ω)), inferInstance⟩ :
              ProbabilityMeasure (Fin d → EReal)) := by
        apply ProbabilityMeasure.toMeasure_injective
        change Measure.map extVec (P'.map Z) = P'.map (fun ω ↦ extVec (Z ω))
        exact AEMeasurable.map_map_of_aemeasurable measurable_extVec.aemeasurable hZ
      rw [hmapZ]
      exact h.tendsto.congr' (Eventually.of_forall fun n ↦ (hmap n).symm)
    exact (tendsto_probabilityMeasure_map_extVec_iff
      (fun n ↦ (⟨(P n).map (X n), inferInstance⟩ : ProbabilityMeasure _))
      (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure _)).mp himg
  · intro h
    simpa only [Function.comp_def] using h.continuous_comp continuous_extVec

/-- The extended sum of a countable family of a.e.-measurable vectors is a.e.-measurable. -/
theorem aemeasurable_extSum {κ Ω : Type*} [Countable κ] [MeasurableSpace Ω] {P : Measure Ω}
    {x : κ → Ω → EuclideanSpace ℝ (Fin d)} (hx : ∀ j, AEMeasurable (x j) P) :
    AEMeasurable (fun ω ↦ extSum fun j ↦ x j ω) P := by
  apply AEMeasurable.of_eval
  intro i
  apply AEMeasurable.coe_ereal_ennreal
  apply AEMeasurable.tsum
  intro j
  exact ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _) |>.comp_aemeasurable
    (hx j)).ennreal_ofReal

/-- For a finite family with nonnegative coordinates, `extSum` agrees with `extVec` of its sum. -/
theorem extSum_eq_extVec_sum {κ : Type*} [Fintype κ] {x : κ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j i, 0 ≤ x j i) : extSum x = extVec (∑ j, x j) := by
  ext i
  simp only [extSum, extVec, WithLp.ofLp_sum, Finset.sum_apply]
  rw [tsum_fintype]
  symm
  calc
    ((∑ j, x j i : ℝ) : EReal) = (ENNReal.ofReal (∑ j, x j i) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (Finset.sum_nonneg fun j _ ↦ hx j i)]
    _ = ↑(∑ j, ENNReal.ofReal (x j i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hx j i)]

/-- Finite partial sums converge to `extSum` in the compact extended topology when all coordinates
are nonnegative. -/
theorem tendsto_extVec_sum_atTop {κ : Type*} {x : κ → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j i, 0 ≤ x j i) :
    Tendsto (fun s : Finset κ ↦ extVec (∑ j ∈ s, x j)) atTop (𝓝 (extSum x)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hsum : HasSum (fun j ↦ ENNReal.ofReal (x j i)) (∑' j, ENNReal.ofReal (x j i)) :=
    ENNReal.summable.hasSum
  have h := (continuous_coe_ennreal_ereal.tendsto (∑' j, ENNReal.ofReal (x j i))).comp hsum
  rw [SummationFilter.unconditional_filter] at h
  convert h using 1
  ext s
  simp only [Function.comp_def, extVec, WithLp.ofLp_sum, Finset.sum_apply]
  calc
    ((∑ j ∈ s, x j i : ℝ) : EReal) = (ENNReal.ofReal (∑ j ∈ s, x j i) : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left (Finset.sum_nonneg fun j _ ↦ hx j i)]
    _ = ↑(∑ j ∈ s, ENNReal.ofReal (x j i)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hx j i)]
  simp only [extSum]

private lemma abs_integral_sub_le_of_uniform_dist {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u v : Ω → ℝ} {C : ℝ}
    (hu : Integrable u P) (hv : Integrable v P) (hC : ∀ ω, |u ω - v ω| ≤ C) :
    |(∫ ω, u ω ∂P) - ∫ ω, v ω ∂P| ≤ C := by
  rw [← integral_sub hu hv]
  calc
    |∫ ω, u ω - v ω ∂P| ≤ ∫ ω, |u ω - v ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ _ω, C ∂P := integral_mono (hu.sub hv).abs (integrable_const C) hC
    _ = C := by simp

private lemma abs_integral_sub_le_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {u v : Ω → ℝ} {M δ : ℝ}
    (_hM : 0 ≤ M) (hδ : 0 ≤ δ) (hu : AEStronglyMeasurable u P)
    (hv : AEStronglyMeasurable v P) (huM : ∀ ω, |u ω| ≤ M) (hvM : ∀ ω, |v ω| ≤ M) :
    |(∫ ω, u ω ∂P) - ∫ ω, v ω ∂P| ≤
      δ + 2 * M * P.real {ω | δ ≤ |u ω - v ω|} := by
  have huint : Integrable u P := Integrable.of_bound hu M (ae_of_all _ huM)
  have hvint : Integrable v P := Integrable.of_bound hv M (ae_of_all _ hvM)
  have hnorm : Integrable (fun ω ↦ |u ω - v ω|) P := (huint.sub hvint).abs
  rw [← integral_sub huint hvint]
  calc
    |∫ ω, u ω - v ω ∂P| ≤ ∫ ω, |u ω - v ω| ∂P := abs_integral_le_integral_abs
    _ = (∫ ω in {ω | |u ω - v ω| < δ}, |u ω - v ω| ∂P) +
        ∫ ω in {ω | δ ≤ |u ω - v ω|}, |u ω - v ω| ∂P := by
      symm
      simp_rw [← not_lt]
      refine integral_add_compl₀ ?_ hnorm
      exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
    _ ≤ (∫ _ω in {ω | |u ω - v ω| < δ}, δ ∂P) +
        ∫ _ω in {ω | δ ≤ |u ω - v ω|}, 2 * M ∂P := by
      gcongr ?_ + ?_
      · refine setIntegral_mono_on₀ hnorm.integrableOn integrableOn_const ?_ ?_
        · exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
        · exact fun _ hx ↦ hx.le
      · refine setIntegral_mono hnorm.integrableOn integrableOn_const fun ω ↦ ?_
        exact (abs_sub (u ω) (v ω)).trans (add_le_add (huM ω) (hvM ω)) |>.trans_eq (by ring)
    _ = δ * P.real {ω | |u ω - v ω| < δ} +
        2 * M * P.real {ω | δ ≤ |u ω - v ω|} := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
        smul_eq_mul]
      ring
    _ ≤ δ + 2 * M * P.real {ω | δ ≤ |u ω - v ω|} := by
      have hprob : P.real {ω | |u ω - v ω| < δ} ≤ 1 := measureReal_le_one
      nlinarith

/-- Finite sums of a.e.-measurable vectors, viewed by `extVec`, are a.e.-measurable. -/
theorem aemeasurable_extVec_sum {κ Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {x : κ → Ω → EuclideanSpace ℝ (Fin d)} (hx : ∀ j, AEMeasurable (x j) P)
    (s : Finset κ) : AEMeasurable (fun ω ↦ extVec (∑ j ∈ s, x j ω)) P := by
  exact measurable_extVec.comp_aemeasurable (s.aemeasurable_fun_sum fun j _ ↦ hx j)

/-- Diagonal finite-subrow principle: one can choose finite initial sets, uniformly for all larger
finite subsets, so that convergence of the extended row sums in distribution is equivalent to
convergence of the corresponding finite sums along every subsequence. -/
theorem exists_finset_extSubseqEquiv
    {Ω : ℕ → Type*} {ι : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Countable (ι n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → ι n → Ω n → EuclideanSpace ℝ (Fin d)} {R : (n : ℕ) → Ω n → Fin d → EReal}
    (hX : ∀ n j, AEMeasurable (X n j) (P n)) (hR : ∀ n, IsExtSumInProbability (X n) (R n) (P n)) :
    ∃ s₀ : ∀ n, Finset (ι n), ∀ s : ∀ n, Finset (ι n), (∀ n, s₀ n ⊆ s n) →
      ∀ k : ℕ → ℕ, StrictMono k → ∀ ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
        TendstoInDistribution (fun n ↦ R (k n)) atTop extVec (fun n ↦ P (k n))
            (ρ : Measure (EuclideanSpace ℝ (Fin d))) ↔
          TendstoInDistribution (fun n ω ↦ extVec (∑ j ∈ s (k n), X (k n) j ω)) atTop extVec
            (fun n ↦ P (k n)) (ρ : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  let g : ℕ → C(Fin d → EReal, ℝ) := TopologicalSpace.denseSeq _
  have hg : DenseRange g := TopologicalSpace.denseRange_denseSeq _
  have hδ : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hchoose (n : ℕ) : ∃ t : Finset (ι n), ∀ u, t ⊆ u → ∀ q : Fin (n + 1),
      (P n).real {ω | (1 : ℝ) / (n + 1) ≤
        ‖g q (extVec (∑ j ∈ u, X n j ω)) - g q (R n ω)‖} < (1 : ℝ) / (n + 1) := by
    have hq (q : Fin (n + 1)) : ∀ᶠ u : Finset (ι n) in atTop,
        (P n).real {ω | (1 : ℝ) / (n + 1) ≤
          ‖g q (extVec (∑ j ∈ u, X n j ω)) - g q (R n ω)‖} < (1 : ℝ) / (n + 1) := by
      have h := tendstoInMeasure_iff_measureReal_norm.mp ((hR n).2 (g q))
      exact (h ((1 : ℝ) / (n + 1)) (by positivity)).eventually_lt_const (by positivity)
    exact eventually_atTop.1 (eventually_all.2 hq)
  choose s₀ hs₀ using hchoose
  refine ⟨s₀, fun s hs k hk ρ ↦ ?_⟩
  let A (F : C(Fin d → EReal, ℝ)) (n : ℕ) := ∫ ω, F (R (k n) ω) ∂P (k n)
  let B (F : C(Fin d → EReal, ℝ)) (n : ℕ) :=
    ∫ ω, F (extVec (∑ j ∈ s (k n), X (k n) j ω)) ∂P (k n)
  have hmeasR : ∀ n, AEMeasurable (R n) (P n) := fun n ↦ (hR n).1
  have hmeasS : ∀ n, AEMeasurable (fun ω ↦ extVec (∑ j ∈ s n, X n j ω)) (P n) := fun n ↦
    aemeasurable_extVec_sum (hX n) (s n)
  have hintR (F : C(Fin d → EReal, ℝ)) (n : ℕ) :
      Integrable (fun ω ↦ F (R (k n) ω)) (P (k n)) := by
    apply Integrable.of_bound
      (F.continuous.measurable.comp_aemeasurable (hmeasR (k n))).aestronglyMeasurable ‖F‖
    exact ae_of_all _ fun ω ↦ F.norm_coe_le_norm _
  have hintB (F : C(Fin d → EReal, ℝ)) (n : ℕ) :
      Integrable (fun ω ↦ F (extVec (∑ j ∈ s (k n), X (k n) j ω))) (P (k n)) := by
    apply Integrable.of_bound
      (F.continuous.measurable.comp_aemeasurable (hmeasS (k n))).aestronglyMeasurable ‖F‖
    exact ae_of_all _ fun ω ↦ F.norm_coe_le_norm _
  have hsmall (q : ℕ) : ∀ᶠ n in atTop,
      (P (k n)).real {ω | (1 : ℝ) / (k n + 1) ≤
        ‖g q (extVec (∑ j ∈ s (k n), X (k n) j ω)) - g q (R (k n) ω)‖} <
          (1 : ℝ) / (k n + 1) := by
    filter_upwards [eventually_ge_atTop q] with n hn
    have hq : q < k n + 1 := Nat.lt_succ_of_le (hn.trans hk.le_apply)
    exact hs₀ (k n) (s (k n)) (hs (k n)) ⟨q, hq⟩
  have hAB (q : ℕ) : Tendsto (fun n ↦ A (g q) n - B (g q) n) atTop (𝓝 0) := by
    have hδk := hδ.comp hk.tendsto_atTop
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, sub_zero]
    apply squeeze_zero' (Eventually.of_forall fun n ↦ abs_nonneg (A (g q) n - B (g q) n)) ?_
      (by simpa using hδk.add (hδk.const_mul (2 * ‖g q‖)))
    filter_upwards [hsmall q] with n hn
    have hbound := abs_integral_sub_le_of_bound (P := P (k n))
      (u := fun ω ↦ g q (R (k n) ω))
      (v := fun ω ↦ g q (extVec (∑ j ∈ s (k n), X (k n) j ω)))
      (M := ‖g q‖) (δ := (1 : ℝ) / (k n + 1)) (norm_nonneg _) (by positivity)
      (g q |>.continuous.measurable.comp_aemeasurable (hmeasR (k n))).aestronglyMeasurable
      (g q |>.continuous.measurable.comp_aemeasurable (hmeasS (k n))).aestronglyMeasurable
      (fun ω ↦ by simpa [Real.norm_eq_abs] using (g q).norm_coe_le_norm (R (k n) ω))
      (fun ω ↦ by simpa [Real.norm_eq_abs] using
        (g q).norm_coe_le_norm (extVec (∑ j ∈ s (k n), X (k n) j ω)))
    dsimp only [A, B]
    refine hbound.trans ?_
    have hn' : (P (k n)).real {ω | (1 : ℝ) / (k n + 1) ≤
        |g q (R (k n) ω) - g q (extVec (∑ j ∈ s (k n), X (k n) j ω))|} ≤
          (1 : ℝ) / (k n + 1) := by
      simpa only [Real.norm_eq_abs, abs_sub_comm] using hn.le
    have hm := mul_le_mul_of_nonneg_left hn' (show 0 ≤ 2 * ‖g q‖ by positivity)
    simpa only [one_div] using add_le_add (le_refl ((1 : ℝ) / (k n + 1))) hm
  have hdiff (F : C(Fin d → EReal, ℝ)) : Tendsto (fun n ↦ A F n - B F n) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨q, hq⟩ := hg.exists_dist_lt F (show 0 < ε / 8 by positivity)
    have hev := (Metric.tendsto_nhds.mp (hAB q)) (ε / 2) (by positivity)
    filter_upwards [hev] with n hn
    have hA : |A F n - A (g q) n| ≤ dist F (g q) := by
      apply abs_integral_sub_le_of_uniform_dist (hintR F n) (hintR (g q) n)
      intro ω
      simpa only [Real.dist_eq] using (ContinuousMap.dist_le (f := F) (g := g q) dist_nonneg).mp le_rfl (R (k n) ω)
    have hB : |B (g q) n - B F n| ≤ dist F (g q) := by
      have h := abs_integral_sub_le_of_uniform_dist (hintB (g q) n) (hintB F n)
        (C := dist F (g q)) (fun ω ↦ ?_)
      · dsimp only [B] at h ⊢
        exact h
      · simpa only [Real.dist_eq, abs_sub_comm] using
          (ContinuousMap.dist_le (f := F) (g := g q) dist_nonneg).mp le_rfl
            (extVec (∑ j ∈ s (k n), X (k n) j ω))
    have htri : |A F n - B F n| ≤
        |A F n - A (g q) n| + |A (g q) n - B (g q) n| + |B (g q) n - B F n| := by
      have h1 := abs_sub_le (A F n) (A (g q) n) (B F n)
      have h2 := abs_sub_le (A (g q) n) (B (g q) n) (B F n)
      linarith
    have hn' : |A (g q) n - B (g q) n| < ε / 2 := by simpa [Real.dist_eq] using hn
    dsimp only [Real.dist_eq] at hn ⊢
    simp only [sub_zero] at hn ⊢
    linarith
  have hmeasRk : ∀ n, AEMeasurable (R (k n)) (P (k n)) := fun n ↦ hmeasR (k n)
  have hmeasSk : ∀ n, AEMeasurable (fun ω ↦ extVec (∑ j ∈ s (k n), X (k n) j ω)) (P (k n)) :=
    fun n ↦ hmeasS (k n)
  have hlimit : AEMeasurable (@extVec d) (ρ : Measure (EuclideanSpace ℝ (Fin d))) :=
    measurable_extVec.aemeasurable
  constructor
  · intro h
    apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hmeasSk hlimit).mpr
    intro F
    have hconv := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hmeasRk hlimit).mp h
      (BoundedContinuousFunction.mkOfCompact F.toContinuousMap)
    have hres := hconv.sub (hdiff F.toContinuousMap)
    simpa only [A, B, sub_sub_cancel, sub_zero, neg_zero, BoundedContinuousFunction.mkOfCompact_apply,
      BoundedContinuousFunction.coe_toContinuousMap] using hres
  · intro h
    apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hmeasRk hlimit).mpr
    intro F
    have hconv := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hmeasSk hlimit).mp h
      (BoundedContinuousFunction.mkOfCompact F.toContinuousMap)
    have hneg : Tendsto (fun n ↦ B F.toContinuousMap n - A F.toContinuousMap n) atTop (𝓝 0) := by
      simpa only [neg_sub, neg_zero] using (hdiff F.toContinuousMap).neg
    have hres := hconv.sub hneg
    simpa only [A, B, sub_sub_cancel, sub_zero, neg_zero, BoundedContinuousFunction.mkOfCompact_apply,
      BoundedContinuousFunction.coe_toContinuousMap] using hres

/-- Reindexing a finite sum by the canonical equivalence with `Fin s.card` leaves it unchanged. -/
theorem sum_equivFin_symm {κ E : Type*} [AddCommMonoid E] (s : Finset κ) (x : κ → E) :
    (∑ j : Fin s.card, x (s.equivFin.symm j)) = ∑ j ∈ s, x j := by
  rw [← Equiv.sum_comp s.equivFin (fun j ↦ x (s.equivFin.symm j))]
  simp only [Equiv.symm_apply_apply]
  exact Finset.sum_attach s x

/-- Restricting each row of a null array to a prescribed finite subset and reindexing by cardinality
again gives a null array. -/
theorem isNullArray_finset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {x : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray x P) (s : ∀ n, Finset (ι n)) :
    IsNullArray (fun n (j : Fin (s n).card) ω ↦ x n (s n |>.equivFin.symm j) ω) P := by
  refine ⟨fun n j ↦ hnull.measurable n _, fun n ↦ ?_, ?_⟩
  · exact iIndepFun.precomp
      (f := fun j : ι n ↦ x n j) (μ := P)
      (g := fun j : Fin (s n).card ↦ ((s n).equivFin.symm j : ι n))
      (Subtype.coe_injective.comp (s n).equivFin.symm.injective) (hnull.iIndepFun_row n)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ ↦ (0 : ℝ≥0∞))
      tendsto_const_nhds hnull.tendsto_iSup_lintegral
    · exact Eventually.of_forall fun _ ↦ bot_le
    · apply Eventually.of_forall
      intro n
      apply iSup_le
      intro j
      exact le_iSup (fun j ↦ ∫⁻ ω, min ‖x n j ω‖ₑ 1 ∂P) (s n |>.equivFin.symm j)

private theorem tendstoInMeasure_finset_of_tendsto_ae {κ Ω E : Type*} [Countable κ]
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] [PseudoEMetricSpace E]
    {u : Finset κ → Ω → E} {v : Ω → E}
    (hu : ∀ s, AEStronglyMeasurable (u s) P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun s : Finset κ ↦ u s ω) atTop (𝓝 (v ω))) :
    TendstoInMeasure P u atTop v := by
  intro ε hε
  apply tendsto_of_seq_tendsto
  intro s hs
  apply (tendstoInMeasure_of_tendsto_ae (fun n ↦ hu (s n)) ?_) ε hε
  filter_upwards [h] with ω hω
  exact hω.comp hs

/-- A countable nonnegative row converges in probability to its extended sum along finite subsets.
-/
theorem isExtSumInProbability_extSum {κ Ω : Type*} [Countable κ] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x : κ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx : ∀ j, AEMeasurable (x j) P) (hpos : ∀ j, ∀ᵐ ω ∂P, x j ω ∈ nonnegOrthant d) :
    IsExtSumInProbability x (fun ω ↦ extSum fun j ↦ x j ω) P := by
  refine ⟨aemeasurable_extSum hx, fun f ↦ ?_⟩
  apply tendstoInMeasure_finset_of_tendsto_ae
  · intro s
    have hsum : AEMeasurable (fun ω ↦ ∑ j ∈ s, x j ω) P :=
      s.aemeasurable_fun_sum fun j _ ↦ hx j
    exact (f.continuous.measurable.comp_aemeasurable
      (measurable_extVec.comp_aemeasurable hsum)).aestronglyMeasurable
  · filter_upwards [ae_all_iff.2 hpos] with ω hω
    exact f.continuous.tendsto _ |>.comp (tendsto_extVec_sum_atTop fun j i ↦ hω j i)

private theorem nonnegOrthant_add_mem {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ nonnegOrthant d) (hy : y ∈ nonnegOrthant d) : x + y ∈ nonnegOrthant d := by
  intro i
  exact add_nonneg (hx i) (hy i)

private theorem zero_mem_nonnegOrthant_countable : (0 : EuclideanSpace ℝ (Fin d)) ∈ nonnegOrthant d := by
  intro i
  simp

private theorem measurableSet_nonnegOrthant_countable : MeasurableSet (nonnegOrthant d) :=
  Kallenberg.Internal.LimitTheorems.isClosed_nonneg_orthant.measurableSet

private theorem isProbabilityMeasure_map_of_aemeasurable_countable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {x : Ω → EuclideanSpace ℝ (Fin d)}
    (hx : AEMeasurable x P) : IsProbabilityMeasure (P.map x) := by
  constructor
  rw [Measure.map_apply_of_aemeasurable hx MeasurableSet.univ]
  simp

private theorem convPower_ae_mem_nonnegOrthant_countable
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d) (n : ℕ) :
    ∀ᵐ x ∂(ν.convPower n), x ∈ nonnegOrthant d := by
  induction n with
  | zero =>
      rw [Measure.convPower]
      simp [zero_mem_nonnegOrthant_countable]
  | succ n ih =>
      letI := isFiniteMeasure_convPower ν n
      rw [Measure.convPower, Measure.conv]
      rw [ae_map_iff (f := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ p.1 + p.2)
        (μ := (ν.convPower n).prod ν) (by fun_prop)
        (by simpa using measurableSet_nonnegOrthant_countable)]
      rw [Measure.ae_prod_iff_ae_ae
        (measurableSet_nonnegOrthant_countable.preimage
          (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            p.1 + p.2))]
      filter_upwards [ih] with x hx
      filter_upwards [hν] with y hy
      exact nonnegOrthant_add_mem hx hy

private theorem compoundPoisson_ae_mem_nonnegOrthant_countable
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ nonnegOrthant d) :
    ∀ᵐ x ∂ν.compoundPoisson, x ∈ nonnegOrthant d := by
  have hterm (n : ℕ) : (ν.convPower n) (nonnegOrthant d)ᶜ = 0 := by
    have h := convPower_ae_mem_nonnegOrthant_countable hν n
    rwa [ae_iff] at h
  have hcompl : ν.compoundPoisson (nonnegOrthant d)ᶜ = 0 := by
    rw [Measure.compoundPoisson, Measure.smul_apply, smul_eq_mul,
      Measure.sum_apply _ measurableSet_nonnegOrthant_countable.compl]
    simp_rw [Measure.smul_apply, smul_eq_mul, hterm, mul_zero]
    simp
  rwa [ae_iff]

private theorem tendstoInDistribution_extVec_iff_tendsto_probabilityMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hμ : ∀ n, HasLaw (X n) (μ n) P) (ρ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
    TendstoInDistribution X atTop id (fun _ ↦ P) (ρ : Measure (EuclideanSpace ℝ (Fin d))) ↔
      Tendsto μ atTop (𝓝 ρ) := by
  have heq : (fun n ↦ (⟨P.map (X n), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))) = μ := by
    funext n
    apply ProbabilityMeasure.toMeasure_injective
    exact (hμ n).map_eq
  have hρ : (⟨(ρ : Measure (EuclideanSpace ℝ (Fin d))), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) = ρ :=
    ProbabilityMeasure.toMeasure_injective rfl
  constructor
  · intro h
    rw [← heq, ← hρ]
    simpa only [Measure.map_id, ProbabilityMeasure.coe_mk] using h.tendsto
  · intro h
    refine ⟨fun n ↦ (hμ n).aemeasurable, measurable_id.aemeasurable, ?_⟩
    rw [← heq] at h
    simpa only [Measure.map_id, ProbabilityMeasure.coe_mk, hρ] using h

/-- [kallenberg2021], Proposition 7.2(i), countable rows: for a null array in the nonnegative
orthant, the row sums and those of the associated compound Poisson array are equivalent along
subsequences. -/
theorem extSubseqEquiv_compoundPoisson_of_nonneg
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ι : ℕ → Type*} [∀ n, Countable (ι n)]
    {ξ : (n : ℕ) → ι n → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ' : (n : ℕ) → ι n → Ω' → EuclideanSpace ℝ (Fin d)}
    (hnull : IsNullArray ξ P)
    (hpos : ∀ n j, ∀ᵐ ω ∂P, ξ n j ω ∈ nonnegOrthant d) (hindep : ∀ n, iIndepFun (ξ' n) P')
    (hlaw : ∀ n j, HasLaw (ξ' n j) (P.map (ξ n j)).compoundPoisson P') :
    ExtSubseqEquiv (fun n ω ↦ extSum fun j ↦ ξ n j ω) P
      (fun n ω ↦ extSum fun j ↦ ξ' n j ω) P' := by
  classical
  have hν_supp : ∀ n j, ∀ᵐ x ∂(P.map (ξ n j)), x ∈ nonnegOrthant d := by
    intro n j
    rw [ae_map_iff (hnull.measurable n j).aemeasurable
      (by simpa using measurableSet_nonnegOrthant_countable)]
    exact hpos n j
  have hcp_supp : ∀ n j, ∀ᵐ x ∂((P.map (ξ n j)).compoundPoisson), x ∈ nonnegOrthant d := by
    intro n j
    letI : IsProbabilityMeasure (P.map (ξ n j)) :=
      isProbabilityMeasure_map_of_aemeasurable_countable (hnull.measurable n j).aemeasurable
    exact compoundPoisson_ae_mem_nonnegOrthant_countable (hν_supp n j)
  have hpos' : ∀ n j, ∀ᵐ ω ∂P', ξ' n j ω ∈ nonnegOrthant d := by
    intro n j
    exact ((hlaw n j).ae_iff (by simpa using measurableSet_nonnegOrthant_countable)).mpr
      (hcp_supp n j)
  have hX : ∀ n j, AEMeasurable (ξ n j) P := fun n j ↦ (hnull.measurable n j).aemeasurable
  have hX' : ∀ n j, AEMeasurable (ξ' n j) P' := fun n j ↦ (hlaw n j).aemeasurable
  have hR : ∀ n, IsExtSumInProbability (ξ n) (fun ω ↦ extSum fun j ↦ ξ n j ω) P := fun n ↦
    isExtSumInProbability_extSum (hX n) (hpos n)
  have hR' : ∀ n, IsExtSumInProbability (ξ' n) (fun ω ↦ extSum fun j ↦ ξ' n j ω) P' := fun n ↦
    isExtSumInProbability_extSum (hX' n) (hpos' n)
  obtain ⟨t, ht⟩ := exists_finset_extSubseqEquiv hX hR
  obtain ⟨u, hu⟩ := exists_finset_extSubseqEquiv hX' hR'
  let s : ∀ n, Finset (ι n) := fun n ↦ t n ∪ u n
  have hst : ∀ n, t n ⊆ s n := fun _ ↦ Finset.subset_union_left
  have hsu : ∀ n, u n ⊆ s n := fun _ ↦ Finset.subset_union_right
  let Y : (n : ℕ) → Fin (s n).card → Ω → EuclideanSpace ℝ (Fin d) :=
    fun n j ω ↦ ξ n (s n |>.equivFin.symm j) ω
  let Y' : (n : ℕ) → Fin (s n).card → Ω' → EuclideanSpace ℝ (Fin d) :=
    fun n j ω ↦ ξ' n (s n |>.equivFin.symm j) ω
  have hYnull : IsNullArray Y P := isNullArray_finset hnull s
  have hYpos : ∀ n j, ∀ᵐ ω ∂P, Y n j ω ∈ nonnegOrthant d := fun n j ↦ hpos n _
  have hY'indep : ∀ n, iIndepFun (Y' n) P' := by
    intro n
    exact iIndepFun.precomp (f := fun j : ι n ↦ ξ' n j) (μ := P')
      (g := fun j : Fin (s n).card ↦ ((s n).equivFin.symm j : ι n))
      (Subtype.coe_injective.comp (s n).equivFin.symm.injective) (hindep n)
  have hYlaw : ∀ n j, HasLaw (Y' n j) (P.map (Y n j)).compoundPoisson P' := fun n j ↦ hlaw n _
  have hYsum : ∀ n, AEMeasurable (fun ω ↦ ∑ j, Y n j ω) P := fun n ↦ by
    apply Finset.aemeasurable_fun_sum
    intro j _
    exact (hnull.measurable n _).aemeasurable
  have hY'sum : ∀ n, AEMeasurable (fun ω ↦ ∑ j, Y' n j ω) P' := fun n ↦ by
    apply Finset.aemeasurable_fun_sum
    intro j _
    exact (hlaw n _).aemeasurable
  let μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⟨P.map (fun ω ↦ ∑ j, Y n j ω), isProbabilityMeasure_map_of_aemeasurable_countable (hYsum n)⟩
  let μ' : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := fun n ↦
    ⟨P'.map (fun ω ↦ ∑ j, Y' n j ω), isProbabilityMeasure_map_of_aemeasurable_countable (hY'sum n)⟩
  have hμ : ∀ n, HasLaw (fun ω ↦ ∑ j, Y n j ω) (μ n) P := fun n ↦ hasLaw_map (hYsum n)
  have hμ' : ∀ n, HasLaw (fun ω ↦ ∑ j, Y' n j ω) (μ' n) P' := fun n ↦ hasLaw_map (hY'sum n)
  have hfin := Kallenberg.Internal.InfinitelyDivisible.subseqEquiv_compoundPoisson_of_nonneg
    hYnull hYpos hY'indep hYlaw hμ hμ'
  intro k hk ρ
  rw [ht s (fun n ↦ hst n) k hk ρ]
  rw [hu s (fun n ↦ hsu n) k hk ρ]
  have hleft := tendstoInDistribution_extVec_iff (l := atTop)
    (P := fun _ : ℕ ↦ P) (P' := (ρ : Measure (EuclideanSpace ℝ (Fin d))))
    (X := fun n ω ↦ ∑ j, Y (k n) j ω) (Z := fun ω ↦ ω)
  have hright := tendstoInDistribution_extVec_iff (l := atTop)
    (P := fun _ : ℕ ↦ P') (P' := (ρ : Measure (EuclideanSpace ℝ (Fin d))))
    (X := fun n ω ↦ ∑ j, Y' (k n) j ω) (Z := fun ω ↦ ω)
  have heqL : (fun n ω ↦ extVec (∑ j ∈ s (k n), ξ (k n) j ω)) =
      (fun n ω ↦ extVec (∑ j, Y (k n) j ω)) := by
    funext n ω
    simp only [Y]
    exact congrArg extVec (sum_equivFin_symm (s (k n)) (fun j ↦ ξ (k n) j ω)).symm
  have heqR : (fun n ω ↦ extVec (∑ j ∈ s (k n), ξ' (k n) j ω)) =
      (fun n ω ↦ extVec (∑ j, Y' (k n) j ω)) := by
    funext n ω
    simp only [Y']
    exact congrArg extVec (sum_equivFin_symm (s (k n)) (fun j ↦ ξ' (k n) j ω)).symm
  rw [heqL, heqR, hleft, hright]
  have hl := tendstoInDistribution_extVec_iff_tendsto_probabilityMeasure
    (X := fun n ω ↦ ∑ j, Y (k n) j ω) (μ := μ ∘ k) (fun n ↦ hμ (k n)) ρ
  have hr := tendstoInDistribution_extVec_iff_tendsto_probabilityMeasure
    (X := fun n ω ↦ ∑ j, Y' (k n) j ω) (μ := μ' ∘ k) (fun n ↦ hμ' (k n)) ρ
  change TendstoInDistribution (fun n ω ↦ ∑ j, Y (k n) j ω) atTop id
      (fun _ ↦ P) (ρ : Measure (EuclideanSpace ℝ (Fin d))) ↔
    TendstoInDistribution (fun n ω ↦ ∑ j, Y' (k n) j ω) atTop id
      (fun _ ↦ P') (ρ : Measure (EuclideanSpace ℝ (Fin d)))
  rw [hl, hr]
  exact hfin k hk ρ

end Kallenberg.Internal.InfinitelyDivisible.Countable
