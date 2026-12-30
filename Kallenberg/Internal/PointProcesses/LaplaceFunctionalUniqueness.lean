/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.DissectingSemiring
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence
public import Kallenberg.Internal.InfinitelyDivisible.Uniqueness
public import Kallenberg.Internal.PointProcesses.LaplaceIdentDistrib
public import Kallenberg.Internal.PointProcesses.SimpleLaplaceFunctions

/-! # Auxiliary results ([kallenberg2021], 15.1)

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.LaplaceTransforms`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Kallenberg.Internal.PointProcesses

/-- The support of a simple function over bounded sets is bounded. -/
private lemma support_isBounded_of_isSimpleOver {S : Type*} [MeasurableSpace S] [Bornology S]
    {C : Set (Set S)} (hC : IsDissectingSemiring C) {f : S → ℝ≥0} (hf : IsSimpleOver C f) :
    Bornology.IsBounded (Function.support f) := by
  classical
  obtain ⟨F, c, hFC, hf_eq⟩ := hf
  have hsupp : Function.support f ⊆ ⋃₀ (↑F : Set (Set S)) := by
    intro s hs
    rw [Function.mem_support] at hs
    rw [Set.mem_sUnion]
    by_contra hnot
    have hzero : ∀ B ∈ F, B.indicator (fun _ => c B) s = 0 := by
      intro B hB
      have hsB : s ∉ B := fun hsB => hnot ⟨B, hB, hsB⟩
      simp [hsB]
    rw [hf_eq] at hs
    exact hs (Finset.sum_eq_zero hzero)
  have hUnionBounded : Bornology.IsBounded (⋃₀ (↑F : Set (Set S))) :=
    (Bornology.isBounded_sUnion F.finite_toSet).mpr
      (fun B hB => (hC.measurableAndBounded B (hFC hB)).2)
  exact hUnionBounded.subset hsupp

/-- [kallenberg2021], Lemma 15.1 (ii): two random measures have the same law if their Laplace
transforms agree at all measurable functions `f ≥ 0` with bounded support. -/
theorem identDistrib_of_integral_expNeg_eq {Ω Ω' S : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {η : Ω' → Measure S} (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    (h : ∀ f : S → ℝ≥0, Measurable f → Bornology.IsBounded (Function.support f) →
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω) ∂P') :
    IdentDistrib ξ η P P' := by
  classical
  have hC : IsDissectingSemiring {B : Set S | MeasurableSet B ∧ Bornology.IsBounded B} :=
    isDissectingSemiring_boundedMeasurable
  refine identDistrib_of_integral_expNeg_eq_simple_le_one hξ hη hC ?_
  intro f hf _hfle
  exact h f (measurable_of_isSimpleOver (fun B hB => (hC.measurableAndBounded B hB).1) hf) (support_isBounded_of_isSimpleOver hC hf)

/-- An open bounded set is the increasing pointwise limit of continuous `[0, 1]`-valued
functions with bounded support contained in it. -/
private lemma exists_continuous_approx_open {S : Type*} [TopologicalSpace S]
    [TopologicalSpace.PseudoMetrizableSpace S] [Bornology S]
    (G : Set S) (hGo : IsOpen G) (hGb : Bornology.IsBounded G) :
    ∃ g : ℕ → S → ℝ≥0,
      (∀ n, Continuous (g n)) ∧
      (∀ n, Bornology.IsBounded (Function.support (g n))) ∧
      (∀ n s, g n s ≤ 1) ∧
      (∀ n s, g n s ≤ G.indicator (fun _ => (1 : ℝ≥0)) s) ∧
      (∀ n s, g n s ≤ g (n + 1) s) ∧
      (∀ s, Tendsto (fun n => g n s) atTop
        (𝓝 (G.indicator (fun _ => (1 : ℝ≥0)) s))) := by
  classical
  by_cases hGuniv : G = Set.univ
  · refine ⟨fun _ _ => 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n
      exact continuous_const
    · intro n
      have hsupp1 : Function.support (fun _ : S => (1 : ℝ≥0)) = Set.univ := by
        ext x
        simp [Function.mem_support]
      rw [hsupp1]
      simpa [hGuniv] using hGb
    · intro n s
      exact le_rfl
    · intro n s
      rw [hGuniv]
      simp
    · intro n s
      exact le_rfl
    · intro s
      rw [hGuniv]
      simp
  · let : PseudoMetricSpace S := TopologicalSpace.pseudoMetrizableSpacePseudoMetric S
    have hEclosed : IsClosed Gᶜ := hGo.isClosed_compl
    have hEne : (Gᶜ).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hempty
      apply hGuniv
      rw [Set.eq_univ_iff_forall]
      intro x
      by_contra hx
      have hxE : x ∈ Gᶜ := hx
      rw [hempty] at hxE
      exact hxE
    let f : ℕ → S → ℝ≥0 := fun n s =>
      Real.toNNReal (min (1 : ℝ) ((n : ℝ) * Metric.infDist s Gᶜ))
    have hcont : ∀ n, Continuous (f n) := by
      intro n
      refine continuous_real_toNNReal.comp ?_
      refine Continuous.min continuous_const ?_
      exact continuous_const.mul (Metric.continuous_infDist_pt Gᶜ)
    have hsupp_subset : ∀ n, Function.support (f n) ⊆ G := by
      intro n s hs
      by_contra hsG
      have hsE : s ∈ Gᶜ := hsG
      have hzero : Metric.infDist s Gᶜ = 0 := Metric.infDist_zero_of_mem hsE
      have : f n s = 0 := by
        simp [f, hzero]
      exact hs this
    have hsupp_bounded : ∀ n, Bornology.IsBounded (Function.support (f n)) :=
      fun n => hGb.subset (hsupp_subset n)
    have hle1 : ∀ n s, f n s ≤ 1 := by
      intro n s
      simp [f]
    have hind : ∀ n s, f n s ≤ G.indicator (fun _ => (1 : ℝ≥0)) s := by
      intro n s
      by_cases hsG : s ∈ G
      · rw [Set.indicator_of_mem hsG]
        exact hle1 n s
      · rw [Set.indicator_of_notMem hsG]
        have hzero : Metric.infDist s Gᶜ = 0 := Metric.infDist_zero_of_mem (by simpa using hsG)
        have : f n s = 0 := by simp [f, hzero]
        rw [this]
    have hmono : ∀ n s, f n s ≤ f (n + 1) s := by
      intro n s
      refine Real.toNNReal_mono ?_
      refine min_le_min le_rfl ?_
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith)
        (Metric.infDist_nonneg : 0 ≤ Metric.infDist s Gᶜ)
    have htend : ∀ s, Tendsto (fun n => f n s) atTop
        (𝓝 (G.indicator (fun _ => (1 : ℝ≥0)) s)) := by
      intro s
      by_cases hsG : s ∈ G
      · rw [Set.indicator_of_mem hsG]
        have hdpos : 0 < Metric.infDist s Gᶜ := by
          refine (hEclosed.notMem_iff_infDist_pos hEne).mp ?_
          intro hsE
          exact hsE hsG
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / Metric.infDist s Gᶜ)
        have hN' : (1 : ℝ) ≤ (N : ℝ) * Metric.infDist s Gᶜ := by
          have := (div_lt_iff₀ hdpos).mp hN
          linarith
        refine tendsto_atTop_of_eventually_const (i₀ := N) ?_
        intro n hn
        have hn' : (1 : ℝ) ≤ (n : ℝ) * Metric.infDist s Gᶜ := by
          have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
          have hd := Metric.infDist_nonneg (x := s) (s := Gᶜ)
          calc
            (1 : ℝ) ≤ (N : ℝ) * Metric.infDist s Gᶜ := hN'
            _ ≤ (n : ℝ) * Metric.infDist s Gᶜ := mul_le_mul_of_nonneg_right hNn hd
        have hmin : min (1 : ℝ) ((n : ℝ) * Metric.infDist s Gᶜ) = 1 :=
          min_eq_left hn'
        simp only [f, hmin, Real.toNNReal_one]
      · rw [Set.indicator_of_notMem hsG]
        have hzero : Metric.infDist s Gᶜ = 0 := Metric.infDist_zero_of_mem (by simpa using hsG)
        have hconst : ∀ n, f n s = 0 := by
          intro n
          simp [f, hzero]
        simpa only [hconst] using (tendsto_const_nhds (x := (0 : ℝ≥0)))
    exact ⟨f, hcont, hsupp_bounded, hle1, hind, hmono, htend⟩

/-- Monotone convergence in the measure argument gives convergence of Laplace functionals. -/
private lemma tendsto_laplace_of_tendsto_lintegral {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure S} (hξ : IsRandomMeasure ξ P) {s : ℕ → S → ℝ≥0} {f : S → ℝ≥0}
    (hsm : ∀ n, Measurable fun x => (s n x : ℝ≥0∞))
    (hmono : ∀ n x, s n x ≤ s (n + 1) x)
    (htend : ∀ x, Tendsto (fun n => (s n x : ℝ≥0∞)) atTop (𝓝 (f x : ℝ≥0∞))) :
    Tendsto (fun n => ∫ ω, ENNReal.expNeg (∫⁻ x, (s n x : ℝ≥0∞) ∂ξ ω) ∂P) atTop
      (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ x, (f x : ℝ≥0∞) ∂ξ ω) ∂P)) := by
  classical
  let F : ℕ → Ω → ℝ := fun n ω => ENNReal.expNeg (∫⁻ x, (s n x : ℝ≥0∞) ∂ξ ω)
  let Flim : Ω → ℝ := fun ω => ENNReal.expNeg (∫⁻ x, (f x : ℝ≥0∞) ∂ξ ω)
  have hcontExp : Continuous ENNReal.expNeg :=
    Kallenberg.Internal.LimitTheorems.Lind.continuous_expNeg
  have hFmeas : ∀ n, AEStronglyMeasurable (F n) P := by
    intro n
    have hlint : Measurable fun ω => ∫⁻ x, (s n x : ℝ≥0∞) ∂ξ ω :=
      (Measure.measurable_lintegral (hsm n)).comp hξ.measurable
    exact (hcontExp.measurable.comp hlint).aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ a ∂P, ‖F n a‖ ≤ (1 : ℝ) := by
    intro n
    refine ae_of_all _ fun ω => ?_
    have hnn : 0 ≤ F n ω := Kallenberg.Internal.LimitTheorems.Lind.expNeg_nonneg _
    have hle : F n ω ≤ 1 := Kallenberg.Internal.LimitTheorems.Lind.expNeg_le_one _
    rw [Real.norm_of_nonneg hnn]
    exact hle
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (Flim ω)) := by
    refine ae_of_all _ fun ω => ?_
    have hmono_ae : ∀ᵐ x ∂ξ ω, Monotone fun n => (s n x : ℝ≥0∞) := by
      refine ae_of_all _ fun x => monotone_nat_of_le_succ fun n => ?_
      exact_mod_cast hmono n x
    have htend_ae : ∀ᵐ x ∂ξ ω, Tendsto (fun n => (s n x : ℝ≥0∞)) atTop
        (𝓝 ((f x : ℝ≥0∞))) := ae_of_all _ htend
    have hlint := lintegral_tendsto_of_tendsto_of_monotone
      (μ := ξ ω) (fun n => (hsm n).aemeasurable) hmono_ae htend_ae
    exact (hcontExp.tendsto _).comp hlint
  have h := tendsto_integral_of_dominated_convergence (μ := P) (F := F) (f := Flim)
    (fun _ => (1 : ℝ)) hFmeas (integrable_const (1 : ℝ)) hbound hlim
  simpa only [F, Flim] using h

/-- Laplace identities for continuous functions with bounded support imply Laplace identities
for simple functions over bounded open sets with values at most one. -/
private lemma laplace_eq_of_continuous_approx_simple_le_one {Ω Ω' S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace S] [TopologicalSpace S]
    [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S] [Bornology S]
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {ξ : Ω → Measure S} {η : Ω' → Measure S} (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    (h : ∀ f : S → ℝ≥0, Continuous f → Bornology.IsBounded (Function.support f) →
      (∀ s, f s ≤ 1) →
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
      ∫ ω', ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω') ∂P')
    {f : S → ℝ≥0} (hf : IsSimpleOver {G : Set S | IsOpen G ∧ Bornology.IsBounded G} f)
    (hf_le : ∀ s, f s ≤ 1) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
    ∫ ω', ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω') ∂P' := by
  classical
  let C : Set (Set S) := {G : Set S | IsOpen G ∧ Bornology.IsBounded G}
  obtain ⟨F, c, hFC, hf_eq⟩ := hf
  let gsub : {B // B ∈ F} → ℕ → S → ℝ≥0 := fun B =>
    Classical.choose (exists_continuous_approx_open B.1 (hFC B.2).1 (hFC B.2).2)
  have hgsub : ∀ B : {B // B ∈ F},
      (∀ n, Continuous (gsub B n)) ∧
      (∀ n, Bornology.IsBounded (Function.support (gsub B n))) ∧
      (∀ n x, gsub B n x ≤ 1) ∧
      (∀ n x, gsub B n x ≤ B.1.indicator (fun _ => (1 : ℝ≥0)) x) ∧
      (∀ n x, gsub B n x ≤ gsub B (n + 1) x) ∧
      (∀ x, Tendsto (fun n => gsub B n x) atTop
        (𝓝 (B.1.indicator (fun _ => (1 : ℝ≥0)) x))) :=
    fun B => Classical.choose_spec (exists_continuous_approx_open B.1 (hFC B.2).1 (hFC B.2).2)
  let a : ℕ → S → ℝ≥0 := fun n x => ∑ B ∈ F.attach, c B.1 * gsub B n x
  have hcont_a : ∀ n, Continuous (a n) := by
    intro n
    refine continuous_finsetSum F.attach fun B _ => ?_
    exact continuous_const.mul ((hgsub B).1 n)
  have ham : ∀ n, Measurable fun x => (a n x : ℝ≥0∞) := by
    intro n
    exact measurable_coe_nnreal_ennreal.comp (hcont_a n).measurable
  have hfmeas : Measurable fun x => (f x : ℝ≥0∞) := by
    have hmC : ∀ B ∈ C, MeasurableSet B := fun B hB => hB.1.measurableSet
    have hfm : Measurable f := measurable_of_isSimpleOver hmC ⟨F, c, hFC, hf_eq⟩
    exact measurable_coe_nnreal_ennreal.comp hfm
  have hsupp_subset : ∀ n, Function.support (a n) ⊆ ⋃₀ (↑F : Set (Set S)) := by
    intro n x hx
    rw [Function.mem_support] at hx
    rw [Set.mem_sUnion]
    by_contra hnot
    have hzero : a n x = 0 := by
      dsimp only [a]
      refine Finset.sum_eq_zero fun B hB => ?_
      have hxnotB : x ∉ B.1 := fun hxB => hnot ⟨B.1, B.2, hxB⟩
      have hgz : gsub B n x = 0 := by
        apply le_antisymm _ (by positivity : (0 : ℝ≥0) ≤ gsub B n x)
        have hle := (hgsub B).2.2.2.1 n x
        simpa [Set.indicator_of_notMem hxnotB] using hle
      simp [hgz]
    exact hx hzero
  have hsupp_bounded : ∀ n, Bornology.IsBounded (Function.support (a n)) := by
    intro n
    have hUnionBounded : Bornology.IsBounded (⋃₀ (↑F : Set (Set S))) :=
      (Bornology.isBounded_sUnion F.finite_toSet).mpr (fun B hB => (hFC hB).2)
    exact hUnionBounded.subset (hsupp_subset n)
  have hsum_attach_f : ∀ x,
      (∑ B ∈ F.attach, c B.1 * B.1.indicator (fun _ => (1 : ℝ≥0)) x) = f x := by
    intro x
    rw [hf_eq]
    change (∑ B ∈ F.attach, c B.1 * B.1.indicator (fun _ => (1 : ℝ≥0)) x) =
      ∑ B ∈ F, B.indicator (fun _ => c B) x
    rw [← Finset.sum_attach F (fun B : Set S => B.indicator (fun _ => c B) x)]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hx : x ∈ B.1 <;> simp [hx]
  have hle_f : ∀ n x, a n x ≤ f x := by
    intro n x
    rw [← hsum_attach_f x]
    dsimp only [a]
    refine Finset.sum_le_sum fun B hB => ?_
    exact mul_le_mul_of_nonneg_left ((hgsub B).2.2.2.1 n x) (by positivity)
  have hle_a : ∀ n x, a n x ≤ 1 := fun n x => (hle_f n x).trans (hf_le x)
  have hmono_a : ∀ n x, a n x ≤ a (n + 1) x := by
    intro n x
    dsimp only [a]
    refine Finset.sum_le_sum fun B hB => ?_
    exact mul_le_mul_of_nonneg_left ((hgsub B).2.2.2.2.1 n x) (by positivity)
  have htend_a_nn : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 (f x)) := by
    intro x
    have hsum : Tendsto (fun n => ∑ B ∈ F.attach, c B.1 * gsub B n x) atTop
        (𝓝 (∑ B ∈ F.attach, c B.1 * B.1.indicator (fun _ => (1 : ℝ≥0)) x)) := by
      refine tendsto_finsetSum F.attach fun B _ => ?_
      exact tendsto_const_nhds.mul ((hgsub B).2.2.2.2.2 x)
    rw [← hsum_attach_f x]
    simpa only [a] using hsum
  have htend_a_en : ∀ x, Tendsto (fun n => (a n x : ℝ≥0∞)) atTop (𝓝 (f x : ℝ≥0∞)) := by
    intro x
    exact ENNReal.continuous_coe.tendsto (f x) |>.comp (htend_a_nn x)
  have hξlim := tendsto_laplace_of_tendsto_lintegral hξ (s := a) (f := f)
    ham hmono_a htend_a_en
  have hηlim := tendsto_laplace_of_tendsto_lintegral hη (s := a) (f := f)
    ham hmono_a htend_a_en
  have hfun : ∀ n, (∫ ω, ENNReal.expNeg (∫⁻ s, (a n s : ℝ≥0∞) ∂ξ ω) ∂P) =
      (∫ ω', ENNReal.expNeg (∫⁻ s, (a n s : ℝ≥0∞) ∂η ω') ∂P') :=
    fun n => h (a n) (hcont_a n) (hsupp_bounded n) (hle_a n)
  have hξlim' : Tendsto
      (fun n => ∫ ω', ENNReal.expNeg (∫⁻ s, (a n s : ℝ≥0∞) ∂η ω') ∂P') atTop
      (𝓝 (∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P)) :=
    hξlim.congr' (Eventually.of_forall hfun)
  exact tendsto_nhds_unique hξlim' hηlim

/-- [kallenberg2021], Lemma 15.1, closing sentence, for (ii): on a metrizable space it is enough
to take `f` continuous with bounded support, and moreover `f ≤ 1`. The hypothesis on the bounded
sets is that of `identDistrib_of_identDistrib_lintegral_continuous`. -/
theorem identDistrib_of_integral_expNeg_eq_continuous {Ω Ω' S : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {η : Ω' → Measure S}
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    (hopen : ∀ B : Set S, Bornology.IsBounded B → ∃ G, IsOpen G ∧ Bornology.IsBounded G ∧ B ⊆ G)
    (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    (h : ∀ f : S → ℝ≥0, Continuous f → Bornology.IsBounded (Function.support f) → (∀ s, f s ≤ 1) →
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω) ∂P') :
    IdentDistrib ξ η P P' := by
  classical
  let C : Set (Set S) := {G : Set S | IsOpen G ∧ Bornology.IsBounded G}
  have hmC : ∀ G ∈ C, MeasurableSet G :=
    fun G hG => hG.1.measurableSet
  have hCpi : IsPiSystem C := by
    rintro G₁ ⟨hG₁o, hG₁b⟩ G₂ ⟨hG₂o, hG₂b⟩ _
    exact ⟨hG₁o.inter hG₂o, hG₁b.subset Set.inter_subset_left⟩
  have hCgen : MeasurableSpace.generateFrom C = ‹MeasurableSpace S› := by
    rw [(inferInstance : BorelSpace S).measurable_eq]
    unfold borel
    apply le_antisymm
    · refine MeasurableSpace.generateFrom_le fun G hG => ?_
      exact MeasurableSpace.measurableSet_generateFrom hG.1
    · refine MeasurableSpace.generateFrom_le fun O hO => ?_
      let G : ℕ → Set S := fun n =>
        Classical.choose (hopen (LocalizedSpace.seq S n) (LocalizedSpace.isBounded_seq n))
      have hGspec : ∀ n, IsOpen (G n) ∧ Bornology.IsBounded (G n) ∧
          LocalizedSpace.seq S n ⊆ G n :=
        fun n => Classical.choose_spec
          (hopen (LocalizedSpace.seq S n) (LocalizedSpace.isBounded_seq n))
      have hOunion : O = ⋃ n, O ∩ G n := by
        ext x
        constructor
        · intro hx
          have hxseq : x ∈ ⋃ n, LocalizedSpace.seq S n := by
            rw [LocalizedSpace.iUnion_seq]
            trivial
          obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxseq
          exact Set.mem_iUnion.mpr ⟨n, hx, (hGspec n).2.2 hxn⟩
        · intro hx
          obtain ⟨n, hx⟩ := Set.mem_iUnion.mp hx
          exact hx.1
      rw [hOunion]
      refine MeasurableSet.iUnion fun n => ?_
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨hO.inter (hGspec n).1, (hGspec n).2.1.subset Set.inter_subset_right⟩
  have hm : ∀ G ∈ C, MeasurableSet G := hmC
  have hb : ∀ G ∈ C, Bornology.IsBounded G := fun G hG => hG.2
  have hcover : ∀ B : Set S, MeasurableSet B → Bornology.IsBounded B → ∃ U ∈ C, B ⊆ U := by
    intro B _ hBb
    obtain ⟨G, hGo, hGb, hBG⟩ := hopen B hBb
    exact ⟨G, ⟨hGo, hGb⟩, hBG⟩
  have hUM : ∀ U ∈ C, MeasurableSet U ∧ Bornology.IsBounded U :=
    fun U hU => ⟨hmC U hU, hU.2⟩
  have hUmeas : ∀ U ∈ C, @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => μ.1 U) :=
    fun U hU => measurable_eval_of_mem_basicEvalSpace hU
  have hIM : ∀ I ∈ C, ∀ U ∈ C, @Measurable _ _ (basicEvalSpace C) _
      (fun μ : BoundedlyFiniteMeasure S => μ.1 (I ∩ U)) := by
    intro I hI U hU
    exact measurable_eval_of_mem_basicEvalSpace
      ⟨hI.1.inter hU.1, hU.2.subset Set.inter_subset_right⟩
  have hsimple : ∀ f : S → ℝ≥0, IsSimpleOver C f → (∀ s, f s ≤ 1) →
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
      ∫ ω', ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω') ∂P' :=
    fun f hf hfle => laplace_eq_of_continuous_approx_simple_le_one hξ hη h hf hfle
  have hLap : ∀ f : S → ℝ≥0, IsSimpleOver C f →
      ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P =
      ∫ ω', ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂η ω') ∂P' :=
    fun f hf => laplace_eq_of_isSimpleOver hξ hη hm hsimple hf
  exact identDistrib_of_laplace_simple hξ hη hCpi hCgen hm hb hcover hUM hUmeas hIM hLap

/-- [kallenberg2021], Lemma 15.1, closing sentence, for (i): on a metrizable space it is enough
to take `f` continuous with bounded support, and moreover `f ≤ 1`. Every bounded set must be
contained in a bounded open set. This holds for the metric bornology (balls), and for the
relatively compact sets of a locally compact space. -/
theorem identDistrib_of_identDistrib_lintegral_continuous {Ω Ω' S : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {η : Ω' → Measure S}
    [TopologicalSpace S] [TopologicalSpace.PseudoMetrizableSpace S] [BorelSpace S]
    (hopen : ∀ B : Set S, Bornology.IsBounded B → ∃ G, IsOpen G ∧ Bornology.IsBounded G ∧ B ⊆ G)
    (hξ : IsRandomMeasure ξ P) (hη : IsRandomMeasure η P')
    (h : ∀ f : S → ℝ≥0, Continuous f → Bornology.IsBounded (Function.support f) → (∀ s, f s ≤ 1) →
      IdentDistrib (fun ω ↦ ∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω)
        (fun ω ↦ ∫⁻ s, (f s : ℝ≥0∞) ∂η ω) P P') :
    IdentDistrib ξ η P P' := by
  refine identDistrib_of_integral_expNeg_eq_continuous hopen hξ hη ?_
  intro f hf hsupp hfle
  exact ((h f hf hsupp hfle).comp measurable_expNeg).integral_eq

end Kallenberg.Internal.PointProcesses
