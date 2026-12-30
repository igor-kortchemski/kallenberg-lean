/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeStopping
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.ItoFormulaChecks
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Order.Cadlag

/-! # Compact exhaustions and first entry times for the local Itô formula

Smooth cutoffs, compact exhaustions of open sets in `ℝ^d`, and helpers for first entry
and exit times used in the local Itô formula.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

/-! ### Smooth cutoffs -/

/-- A function of class `C²` on an open set of `ℝ^d` extends to a function of class `C²` on all of
`ℝ^d` that agrees with it on a neighbourhood of any given compact subset. -/
theorem exists_contDiff_eqOn_nhds_compact {d : ℕ} {D : Set (Fin d → ℝ)} (hD : IsOpen D)
    {f : (Fin d → ℝ) → ℝ} (hf : ContDiffOn ℝ 2 f D) {K : Set (Fin d → ℝ)}
    (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ g : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 g ∧ Set.EqOn g f K ∧ ∀ᶠ x in 𝓝ˢ K, g x = f x := by
  classical
  let E := Fin d → ℝ
  obtain ⟨χ, hχ0, hχ1, -⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓘(ℝ, E)) (n := 2)
      hD.isClosed_compl hK.isClosed (Set.disjoint_compl_left_iff_subset.mpr hKD)
  have hχdiff : ContDiff ℝ 2 (fun x : E => (χ x : ℝ)) := by
    exact contMDiff_iff_contDiff.mp χ.contMDiff
  let g : E → ℝ := fun x => if x ∈ D then (χ x : ℝ) * f x else 0
  have hg : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ D
    · have hfD : ContDiffAt ℝ 2 f x := hf.contDiffAt (hD.mem_nhds hx)
      have heq : g =ᶠ[𝓝 x] fun y => (χ y : ℝ) * f y := by
        filter_upwards [hD.mem_nhds hx] with y hy
        simp [g, hy]
      exact (hχdiff.contDiffAt.mul hfD).congr_of_eventuallyEq heq
    · have hxcompl : x ∈ Dᶜ := hx
      have hev : ∀ᶠ y in 𝓝 x, (χ y : ℝ) = 0 :=
        (eventually_nhdsSet_iff_forall.mp hχ0) x hxcompl
      have heq : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hev] with y hy
        have hy' : (χ y : ℝ) = 0 := hy
        by_cases hyD : y ∈ D
        · simp [g, hyD, hy']
        · simp [g, hyD]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq heq
  have hKev : ∀ᶠ x in 𝓝ˢ K, x ∈ D :=
    eventually_of_mem (hD.mem_nhdsSet.mpr hKD) fun _ hx => hx
  have hev : ∀ᶠ x in 𝓝ˢ K, g x = f x := by
    filter_upwards [hχ1, hKev] with x hx1 hxD
    have hx1' : (χ x : ℝ) = 1 := hx1
    have hxD' : x ∈ D := hxD
    simp [g, hxD', hx1']
  exact ⟨g, hg, hev.self_of_nhdsSet, hev⟩

/-- Partial derivatives agree at a point where the functions agree on a neighbourhood. -/
lemma partialDeriv_eq_of_eventuallyEq {d : ℕ} {f g : (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (i : Fin d) (h : f =ᶠ[𝓝 x] g) : partialDeriv i f x = partialDeriv i g x := by
  simp only [partialDeriv]
  rw [h.fderiv_eq (𝕜 := ℝ)]

/-- Second partial derivatives agree at a point of a set where the functions agree on a
neighbourhood. -/
lemma partialDeriv_partialDeriv_eq_of_eventuallyEq {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    {K : Set (Fin d → ℝ)} (i j : Fin d) (h : f =ᶠ[𝓝ˢ K] g) {x : Fin d → ℝ} (hx : x ∈ K) :
    partialDeriv i (partialDeriv j f) x = partialDeriv i (partialDeriv j g) x := by
  have hx' : f =ᶠ[𝓝 x] g := (eventually_nhdsSet_iff_forall.mp h) x hx
  have hpd : partialDeriv j f =ᶠ[𝓝 x] partialDeriv j g := by
    filter_upwards [hx'.fderiv (𝕜 := ℝ)] with y hy
    simp [partialDeriv, hy]
  exact partialDeriv_eq_of_eventuallyEq i hpd

/-! ### Continuity and adaptedness of continuous semi-martingales -/

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A continuous semi-martingale has almost surely continuous paths. -/
lemma IsContinuousSemimartingale.continuous {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) :
    ∀ᵐ ω ∂P, Continuous fun t => X t ω := by
  obtain ⟨M, A, hdec⟩ := hX
  filter_upwards [hdec.isContinuousLocalMartingale.continuous, hdec.continuous_variation,
    hdec.indistinguishable] with ω hM hA hX
  have hcont : Continuous fun t => M t ω + A t ω := hM.add hA
  have heq : (fun t => M t ω + A t ω) = fun t => X t ω := funext fun t => (hX t).symm
  rwa [heq] at hcont

/-- A continuous semi-martingale is adapted. -/
lemma IsContinuousSemimartingale.adapted {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) : Adapted 𝓕 X := by
  obtain ⟨M, A, hdec⟩ := hX
  exact hdec.adapted

/-! ### Gluing along an announcing sequence -/

/-- Processes `Z n` that are consistent along a sequence of times `θ n` nondecreasing up to `ζ` are
glued on `[0, ζ)` into one process `Y`, which agrees with `Z n` up to `θ n` for every `n`. -/
theorem exists_glue_before {E : Type*} [Zero E] {θ : ℕ → Ω → WithTop ℝ≥0}
    (hθ : ∀ᵐ ω ∂P, Monotone fun n => θ n ω) {Z : ℕ → ℝ≥0 → Ω → E}
    (hZ : ∀ n, Indistinguishable P (stoppedProcess (Z n) (θ n)) (stoppedProcess (Z (n+1)) (θ n))) :
    ∃ Y : ℝ≥0 → Ω → E,
      (∀ n, Indistinguishable P (stoppedProcess Y (θ n)) (stoppedProcess (Z n) (θ n))) ∧
      (∀ᵐ ω ∂P, ∀ n (s : ℝ≥0), (s : WithTop ℝ≥0) ≤ θ n ω → Y s ω = Z n s ω) := by
  classical
  let Y : ℝ≥0 → Ω → E := fun t ω =>
    if h : ∃ n, (t : WithTop ℝ≥0) ≤ θ n ω then Z (Nat.find h) t ω else 0
  have hY : ∀ᵐ ω ∂P, ∀ (n : ℕ) (s : ℝ≥0), (s : WithTop ℝ≥0) ≤ θ n ω → Y s ω = Z n s ω := by
    filter_upwards [hθ, ae_all_iff.2 hZ] with ω hmono heq
    have hagree : ∀ n k, n ≤ k → ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ θ n ω → Z n s ω = Z k s ω := by
      intro n k hnk
      induction k, hnk using Nat.le_induction with
      | base => intro s _; rfl
      | succ k hnk ih =>
        intro s hs
        have hsk : (s : WithTop ℝ≥0) ≤ θ k ω := hs.trans (hmono hnk)
        have h := heq k s
        rw [stoppedProcess_eq_of_le hsk, stoppedProcess_eq_of_le hsk] at h
        exact (ih s hs).trans h
    intro n s hs
    have hex : ∃ k, (s : WithTop ℝ≥0) ≤ θ k ω := ⟨n, hs⟩
    have hval : Y s ω = Z (Nat.find hex) s ω := dite_eq_left hex
    rw [hval]
    have hk : Nat.find hex ≤ n := Nat.find_min' hex hs
    exact hagree _ _ hk s (Nat.find_spec hex)
  refine ⟨Y, fun n => ?_, hY⟩
  filter_upwards [hY] with ω hω t
  simp only [stoppedProcess]
  by_cases hle : (t : WithTop ℝ≥0) ≤ θ n ω
  · rw [min_eq_left hle]
    exact hω n t hle
  · have hlt : θ n ω < (t : WithTop ℝ≥0) := lt_of_not_ge hle
    rw [min_eq_right hlt.le]
    have hle' : ((θ n ω).untopA : WithTop ℝ≥0) ≤ θ n ω := by
      cases h : θ n ω with
      | top => exact le_top
      | coe c =>
        rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    exact hω n (θ n ω).untopA hle'

/-! ### Congruence of path integrals on an interval -/

/-- Two paths that agree on `[0, t]` have the same Stieltjes integral against a fixed integrand. -/
private lemma pathIntegral_congr_on_Icc {v x y : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hx : LocallyBoundedVariationOn x Set.univ) (hxrc : IsRightContinuous x)
    (hy : LocallyBoundedVariationOn y Set.univ) (hyrc : IsRightContinuous y)
    (hxy : ∀ s ≤ t, x s = y s) :
    pathIntegral v x t = pathIntegral v y t := by
  have h1 := pathIntegral_stop hx hxrc v t t
  have h2 := pathIntegral_stop hy hyrc v t t
  simp only [min_self] at h1 h2
  rw [← h1, ← h2]
  congr 1
  funext s
  exact hxy (min s t) (min_le_right s t)

/-! ### Measures of stopped paths -/

/-- Two measures without mass at `0` that agree on all intervals `(0, t]` are equal. -/
private lemma measure_ext_Ioc_zero {μ ν : Measure ℝ≥0} (hμ : μ {0} = 0) (hν : ν {0} = 0)
    (hfin : ∀ t, μ (Set.Ioc 0 t) ≠ ∞) (h : ∀ t, μ (Set.Ioc 0 t) = ν (Set.Ioc 0 t)) : μ = ν := by
  have key (ρ : Measure ℝ≥0) (hρ : ρ {0} = 0) (t : ℝ≥0) : ρ (Set.Iic t) = ρ (Set.Ioc 0 t) := by
    refine le_antisymm ?_ (measure_mono fun s hs => hs.2)
    calc ρ (Set.Iic t) ≤ ρ ({0} ∪ Set.Ioc 0 t) := measure_mono fun s hs => by
          rcases eq_or_ne s 0 with rfl | h0
          · exact Or.inl rfl
          · exact Or.inr ⟨pos_iff_ne_zero.2 h0, hs⟩
      _ ≤ ρ {0} + ρ (Set.Ioc 0 t) := measure_union_le _ _
      _ = ρ (Set.Ioc 0 t) := by rw [hρ, zero_add]
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range Set.Iic) (fun n : ℕ => Set.Iic (n : ℝ≥0))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic _)) isPiSystem_Iic ?_
    (fun n => ⟨n, rfl⟩) (fun n => by rw [key μ hμ]; exact hfin n) ?_
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  · rintro _ ⟨t, rfl⟩
    rw [key μ hμ, key ν hν, h]

/-- The path measure of a nondecreasing continuous path stopped at a `WithTop` time is the path
measure restricted to the times up to that time. -/
private lemma pathMeasure_stoppedPath {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a)
    (τ : WithTop ℝ≥0) :
    pathMeasure (fun s => a (min (s : WithTop ℝ≥0) τ).untopA) =
      (pathMeasure a).restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ} := by
  cases τ with
  | top =>
      have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} = Set.univ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_top
      rw [hset, Measure.restrict_univ]
      have hfun : (fun s : ℝ≥0 => a (min (s : WithTop ℝ≥0) (⊤ : WithTop ℝ≥0)).untopA) = a := by
        funext s; rw [untopA_min_top]
      rw [hfun]
  | coe c =>
      have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} = Set.Iic c := by
        ext s; exact WithTop.coe_le_coe
      rw [hset]
      have hfun : (fun s : ℝ≥0 => a (min (s : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA) = fun s => a (min s c) := by
        funext s; simp only [untopA_min_coe]
      rw [hfun]
      have hmono : Monotone (fun s : ℝ≥0 => a (min s c)) :=
        fun s t hst => ha (min_le_min_right c hst)
      have hcont : Continuous (fun s : ℝ≥0 => a (min s c)) :=
        hac.comp (continuous_id.min continuous_const)
      have hval (t : ℝ≥0) :
          pathMeasure (fun s : ℝ≥0 => a (min s c)) (Set.Ioc 0 t) =
            (pathMeasure a).restrict (Set.Iic c) (Set.Ioc 0 t) := by
        rw [(Kallenberg.pathMeasure_spec hmono hcont.isRightContinuous).1 0 t,
          Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Iic,
          (Kallenberg.pathMeasure_spec ha hac.isRightContinuous).1 0 (min t c)]
        simp
      have hzero : (pathMeasure a).restrict (Set.Iic c) {0} = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton (0 : ℝ≥0))]
        have hsing : ({0} : Set ℝ≥0) ∩ Set.Iic c = {0} := by
          ext s
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Iic]
          constructor
          · rintro ⟨rfl, _⟩; rfl
          · rintro rfl; exact ⟨rfl, zero_le⟩
        rw [hsing]
        exact pathMeasure_singleton_zero ha hac.isRightContinuous
      have hfin : ∀ t : ℝ≥0, (pathMeasure (fun s : ℝ≥0 => a (min s c))) (Set.Ioc 0 t) ≠ ∞ := by
        intro t
        rw [hval t, Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Iic]
        exact (pathMeasure_lt_top ha hac.isRightContinuous (min t c)).ne
      exact measure_ext_Ioc_zero (pathMeasure_singleton_zero hmono hcont.isRightContinuous) hzero hfin hval

/-- The variation measure of a right-continuous path of locally finite variation stopped at a
`WithTop` time is the variation measure restricted to the times up to that time. -/
private lemma pathVariationMeasure_stoppedPath {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) (τ : WithTop ℝ≥0) :
    pathVariationMeasure (fun s => x (min (s : WithTop ℝ≥0) τ).untopA) =
      (pathVariationMeasure x).restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ} := by
  cases τ with
  | top =>
      have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} = Set.univ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_top
      rw [hset, Measure.restrict_univ]
      have hfun : (fun s : ℝ≥0 => x (min (s : WithTop ℝ≥0) (⊤ : WithTop ℝ≥0)).untopA) = x := by
        funext s; rw [untopA_min_top]
      rw [hfun]
  | coe c =>
      have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} = Set.Iic c := by
        ext s; exact WithTop.coe_le_coe
      rw [hset]
      have hfun : (fun s : ℝ≥0 => x (min (s : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA) = fun s => x (min s c) := by
        funext s; simp only [untopA_min_coe]
      rw [hfun]
      exact pathVariationMeasure_stop hx hrc c

/-- The integrator measure of a stopped canonical decomposition is the restriction of the integrator
measure to the times up to the stopping time. -/
private lemma integratorMeasure_stoppedProcess_eq_restrict (h𝓕 : 𝓕.IsCompleteFor P) [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] {M A : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hAcont : ∀ᵐ ω ∂P, Continuous fun t => A t ω) (hAvar : HasLocallyFiniteVariation P A)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    ∀ᵐ ω ∂P, integratorMeasure 𝓕 P (stoppedProcess M τ) (stoppedProcess A τ) ω =
      (integratorMeasure 𝓕 P M A ω).restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω} := by
  have hMτ : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M τ) :=
    isContinuousLocalMartingale_stoppedProcess h𝓕 hM hτ
  have hQ : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  have hQτ : IsCovariation 𝓕 P (stoppedProcess M τ) (stoppedProcess M τ)
      (stoppedProcess (covariation 𝓕 P M M) τ) :=
    (isCovariation_stoppedProcess h𝓕 hM hM hQ hτ).2
  have hind : Indistinguishable P (covariation 𝓕 P (stoppedProcess M τ) (stoppedProcess M τ))
      (stoppedProcess (covariation 𝓕 P M M) τ) :=
    isCovariation_unique h𝓕 hMτ hMτ (isCovariation_covariation h𝓕 hMτ hMτ).1 hQτ
  have hpm := (pathMeasure_congr_of_indistinguishable hind).1
  filter_upwards [hpm, hQ.continuous, (isCovariation_self_monotone h𝓕 hM).1 _ hQ,
    hAcont, hAvar] with ω hpmω hcont hmono hAcontω hAvarω
  have hcov : pathMeasure (fun t => covariation 𝓕 P (stoppedProcess M τ) (stoppedProcess M τ) t ω) =
      (pathMeasure fun t => covariation 𝓕 P M M t ω).restrict
        {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω} := by
    rw [hpmω]
    simp only [stoppedProcess]
    exact pathMeasure_stoppedPath hmono hcont (τ ω)
  have hvar : pathVariationMeasure (fun t => stoppedProcess A τ t ω) =
      (pathVariationMeasure fun t => A t ω).restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω} := by
    simp only [stoppedProcess]
    exact pathVariationMeasure_stoppedPath hAvarω hAcontω.isRightContinuous (τ ω)
  simp only [integratorMeasure, hcov, hvar]
  rw [← Measure.restrict_add]

/-- The integrator measure of a stopped canonical decomposition is supported on `(0, τ]`. -/
lemma ae_mem_Ioc_of_integratorMeasure_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    [IsProbabilityMeasure P] [𝓕.IsRightContinuous] {M A : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hAcont : ∀ᵐ ω ∂P, Continuous fun t => A t ω)
    (hAvar : HasLocallyFiniteVariation P A) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    ∀ᵐ ω ∂P, ∀ᵐ (s : ℝ≥0) ∂integratorMeasure 𝓕 P (stoppedProcess M τ) (stoppedProcess A τ) ω,
      0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω := by
  have hQ : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  filter_upwards [integratorMeasure_stoppedProcess_eq_restrict h𝓕 hM hAcont hAvar hτ,
    hQ.continuous, (isCovariation_self_monotone h𝓕 hM).1 _ hQ, hAcont, hAvar] with ω hμ hcovcont
    hcovmono hAcontω hAvarω
  have hzero : integratorMeasure 𝓕 P M A ω {0} = 0 := by
    simp only [integratorMeasure, Measure.add_apply]
    rw [pathMeasure_singleton_zero hcovmono hcovcont.isRightContinuous,
      pathVariationMeasure_singleton_zero hAvarω hAcontω.isRightContinuous, add_zero]
  have hmeas1 : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω} := by
    cases h : τ ω with
    | top =>
      have : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} = Set.univ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_top
      rw [this]
      exact MeasurableSet.univ
    | coe c =>
      have : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} = Set.Iic c := by
        ext s; exact WithTop.coe_le_coe
      rw [this]
      exact measurableSet_Iic
  rw [hμ, ae_iff]
  have hset : {s : ℝ≥0 | ¬ (0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω)} =
      {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}ᶜ ∪ {0} := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro h
      by_cases hs : (s : WithTop ℝ≥0) ≤ τ ω
      · exact Or.inr (le_antisymm (le_of_not_gt fun hpos => h ⟨hpos, hs⟩) zero_le)
      · exact Or.inl hs
    · rintro (hs | rfl)
      · exact fun h => hs h.2
      · exact fun h => not_lt_of_ge le_rfl h.1
  rw [hset]
  have hdisj : Disjoint {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}ᶜ ({0} : Set ℝ≥0) := by
    rw [Set.disjoint_iff]
    intro s hs
    have hs' : s ∈ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}ᶜ ∧ s = 0 := by simpa using hs
    rcases hs' with ⟨hsc, rfl⟩
    have h0mem : (0 : ℝ≥0) ∈ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω} := by
      change ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω
      exact bot_le
    exact hsc h0mem
  have hcomplzero : ((integratorMeasure 𝓕 P M A ω).restrict
      {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}) {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}ᶜ = 0 := by
    rw [Measure.restrict_apply hmeas1.compl, Set.compl_inter_self, measure_empty]
  have h0zero : ((integratorMeasure 𝓕 P M A ω).restrict
      {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω}) {0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton 0)]
    have h0S : ({0} : Set ℝ≥0) ∩ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω} = {0} := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨rfl, _⟩; rfl
      · rintro rfl; exact ⟨rfl, bot_le⟩
    rw [h0S, hzero]
  rw [measure_union hdisj (measurableSet_singleton 0), hcomplzero, h0zero, add_zero]

/-! ### Compact exhaustion of an open set -/

/-- The compact exhaustion of an open set `D` in `ℝ^d` by points at distance at least `(n + 1)⁻¹`
from `Dᶜ` inside the ball of radius `n`. -/
noncomputable def compactExhaustion {d : ℕ} (D : Set (Fin d → ℝ)) (n : ℕ) : Set (Fin d → ℝ) :=
  {x | ((n : ℝ≥0∞) + 1)⁻¹ ≤ Metric.infEDist x Dᶜ} ∩ Metric.closedBall 0 (n : ℝ)

/-- The sets in the compact exhaustion of an open set are compact. -/
lemma compactExhaustion_compact {d : ℕ} (D : Set (Fin d → ℝ)) (n : ℕ) :
    IsCompact (compactExhaustion D n) := by
  rw [compactExhaustion, Set.inter_comm]
  exact (isCompact_closedBall (0 : Fin d → ℝ) (n : ℝ)).inter_right
    (IsClosed.preimage Metric.continuous_infEDist isClosed_Ici)

/-- The compact exhaustion of an open set is monotone in the index. -/
lemma compactExhaustion_mono {d : ℕ} (D : Set (Fin d → ℝ)) (n : ℕ) :
    compactExhaustion D n ⊆ compactExhaustion D (n+1) := by
  intro x hx
  rcases hx with ⟨hdist, hball⟩
  change ((n : ℝ≥0∞) + 1)⁻¹ ≤ Metric.infEDist x Dᶜ at hdist
  constructor
  · refine le_trans ?_ hdist
    apply ENNReal.inv_le_inv.mpr
    norm_num
  · rw [Metric.mem_closedBall] at hball ⊢
    have hn : (n : ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    exact hball.trans hn

/-- Each set in the compact exhaustion of an open set is contained in that open set. -/
lemma compactExhaustion_subset {d : ℕ} {D : Set (Fin d → ℝ)} (n : ℕ) :
    compactExhaustion D n ⊆ D := by
  intro x hx
  rcases hx with ⟨hdist, -⟩
  change ((n : ℝ≥0∞) + 1)⁻¹ ≤ Metric.infEDist x Dᶜ at hdist
  have hpos : 0 < ((n : ℝ≥0∞) + 1)⁻¹ := by
    rw [ENNReal.inv_pos]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, by simp⟩
  have hnot : x ∉ Dᶜ := by
    intro hxD
    have hzero : Metric.infEDist x Dᶜ = 0 := Metric.infEDist_zero_of_mem hxD
    rw [hzero] at hdist
    exact not_lt_of_ge hdist hpos
  simpa using hnot

/-- If `τ ≤ σ` almost surely, stopping a process first at `σ` and then at `τ` is indistinguishable
from stopping it at `τ`. -/
lemma stoppedProcess_stoppedProcess_of_ae_le {E : Type*} {u : ℝ≥0 → Ω → E}
    {τ σ : Ω → WithTop ℝ≥0} (h : ∀ᵐ ω ∂P, τ ω ≤ σ ω) :
    Indistinguishable P (stoppedProcess (stoppedProcess u σ) τ) (stoppedProcess u τ) := by
  rw [stoppedProcess_stoppedProcess]
  filter_upwards [h] with ω hω t
  simp only [stoppedProcess, Pi.inf_apply]
  congr 1
  rw [min_eq_left hω]

private lemma compactExhaustion_subset_interior_succ {d : ℕ} (D : Set (Fin d → ℝ)) (n : ℕ) :
    compactExhaustion D n ⊆ interior (compactExhaustion D (n+1)) := by
  intro x hx
  rw [mem_interior_iff_mem_nhds]
  rcases hx with ⟨hdist, hball⟩
  change ((n : ℝ≥0∞) + 1)⁻¹ ≤ Metric.infEDist x Dᶜ at hdist
  rw [Metric.mem_closedBall] at hball
  have hlt : (((n+1 : ℕ) : ℝ≥0∞) + 1)⁻¹ < Metric.infEDist x Dᶜ := by
    refine lt_of_lt_of_le ?_ hdist
    apply ENNReal.inv_lt_inv.mpr
    norm_num
    exact_mod_cast Nat.lt_succ_self n
  have hU : {y : Fin d → ℝ | (((n+1 : ℕ) : ℝ≥0∞) + 1)⁻¹ < Metric.infEDist y Dᶜ} ∈ 𝓝 x :=
    (isOpen_lt continuous_const Metric.continuous_infEDist).mem_nhds hlt
  let ε : ℝ := (n : ℝ) + 1 - dist x 0
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hV : Metric.ball x ε ∈ 𝓝 x := Metric.ball_mem_nhds x hε
  refine Filter.mem_of_superset (Filter.inter_mem hU hV) ?_
  intro y ⟨hyU, hyV⟩
  constructor
  · change (((n+1 : ℕ) : ℝ≥0∞) + 1)⁻¹ < Metric.infEDist y Dᶜ at hyU
    exact le_of_lt hyU
  · rw [Metric.mem_closedBall]
    rw [Metric.mem_ball] at hyV
    have h1 : dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
    have h2 : dist y x < ε := hyV
    have h3 : ((n+1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_num
    rw [h3]
    dsimp [ε] at h2
    linarith

private lemma compactExhaustion_cover {d : ℕ} (D : Set (Fin d → ℝ)) (hD : IsOpen D) :
    ∀ x ∈ D, ∃ n, x ∈ compactExhaustion D n := by
  intro x hx
  have hxnot : x ∉ Dᶜ := by simpa using hx
  have hpos : 0 < Metric.infEDist x Dᶜ := by
    rw [Metric.infEDist_pos_iff_notMem_closure, hD.isClosed_compl.closure_eq]
    exact hxnot
  have htend : Tendsto (fun m : ℕ => ((m : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun m : ℕ => (((m + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    refine h.congr (fun m => ?_)
    congr 1
    push_cast
    rfl
  obtain ⟨m1, hm1⟩ := (htend.eventually (Iio_mem_nhds hpos)).exists
  obtain ⟨m2, hm2⟩ := exists_nat_ge (dist x 0)
  let m := max m1 m2
  refine ⟨m, ?_⟩
  rw [compactExhaustion, Set.mem_inter_iff]
  constructor
  · change ((m : ℝ≥0∞) + 1)⁻¹ ≤ Metric.infEDist x Dᶜ
    refine le_of_lt ?_
    refine lt_of_le_of_lt ?_ hm1
    apply ENNReal.inv_le_inv.mpr
    norm_num
    exact_mod_cast le_max_left m1 m2
  · rw [Metric.mem_closedBall]
    exact hm2.trans (by exact_mod_cast le_max_right m1 m2)

/-- The compact exhaustion of an open set is monotone along `≤` of the indices. -/
lemma compactExhaustion_mono_le {d : ℕ} (D : Set (Fin d → ℝ)) {a b : ℕ} (hab : a ≤ b) :
    compactExhaustion D a ⊆ compactExhaustion D b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hnk ih => exact ih.trans (compactExhaustion_mono D k)

/-- Every compact subset of an open set is contained in the interior of some set of its compact
exhaustion. -/
lemma compact_subset_compactExhaustion {d : ℕ} {D : Set (Fin d → ℝ)} (hD : IsOpen D)
    {C : Set (Fin d → ℝ)} (hC : IsCompact C) (hCD : C ⊆ D) :
    ∃ N, C ⊆ interior (compactExhaustion D N) := by
  have hopen : ∀ n : ℕ, IsOpen (interior (compactExhaustion D n)) := fun n => isOpen_interior
  have hcover : C ⊆ ⋃ n : ℕ, interior (compactExhaustion D n) := by
    intro x hx
    obtain ⟨n, hn⟩ := compactExhaustion_cover D hD x (hCD hx)
    exact Set.mem_iUnion.mpr ⟨n + 1, compactExhaustion_subset_interior_succ D n hn⟩
  obtain ⟨s, hsub⟩ := hC.elim_finite_subcover (fun n : ℕ => interior (compactExhaustion D n)) hopen hcover
  let N := s.sup id
  refine ⟨N, ?_⟩
  intro x hx
  obtain ⟨n, hnS, hxn⟩ := Set.mem_iUnion₂.mp (hsub hx)
  have hnN : n ≤ N := Finset.le_sup (f := id) hnS
  exact interior_mono (compactExhaustion_mono_le D hnN) hxn

/-- The infimum of a set of times, as an element of `WithTop ℝ≥0`: it is `⊤` for the empty set. -/
noncomputable def firstInfSet (S : Set ℝ≥0) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' S)

private lemma firstInf_le_coe {S : Set ℝ≥0} {t : ℝ≥0} (ht : t ∈ S) :
    firstInfSet S ≤ ((t : ℝ≥0) : WithTop ℝ≥0) :=
  sInf_le (Set.mem_image_of_mem _ ht)

private lemma firstInf_lt_coe_iff {S : Set ℝ≥0} {t : ℝ≥0} :
    firstInfSet S < ((t : ℝ≥0) : WithTop ℝ≥0) ↔ ∃ s ∈ S, s < t := by
  unfold firstInfSet
  rw [sInf_lt_iff]
  constructor
  · rintro ⟨y, hy, hlt⟩
    rcases hy with ⟨s, hs, rfl⟩
    exact ⟨s, hs, WithTop.coe_lt_coe.mp hlt⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨((s : ℝ≥0) : WithTop ℝ≥0), Set.mem_image_of_mem _ hs, WithTop.coe_lt_coe.mpr hst⟩

/-- A real number `t` is at most `firstInfSet S` iff it is at most every element of `S`. -/
lemma coe_le_firstInfSet_iff {S : Set ℝ≥0} {t : ℝ≥0} :
    ((t : ℝ≥0) : WithTop ℝ≥0) ≤ firstInfSet S ↔ ∀ s ∈ S, t ≤ s := by
  rw [firstInfSet, le_sInf_iff]
  constructor
  · intro h s hs
    have hmem : ((s : ℝ≥0) : WithTop ℝ≥0) ∈ (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' S :=
      Set.mem_image_of_mem _ hs
    exact WithTop.coe_le_coe.mp (h _ hmem)
  · intro h y hy
    rcases hy with ⟨s, hs, rfl⟩
    exact WithTop.coe_le_coe.mpr (h s hs)

private lemma le_firstInf_of_forall_le {S : Set ℝ≥0} {a : WithTop ℝ≥0}
    (h : ∀ s ∈ S, a ≤ ((s : ℝ≥0) : WithTop ℝ≥0)) : a ≤ firstInfSet S := by
  unfold firstInfSet
  refine le_sInf ?_
  rintro y ⟨s, hs, rfl⟩
  exact h s hs

/-- `firstInfSet` is antitone in the set. -/
lemma firstInfSet_mono {S T : Set ℝ≥0} (h : S ⊆ T) : firstInfSet T ≤ firstInfSet S := by
  unfold firstInfSet
  exact sInf_le_sInf (Set.image_mono h)

/-- The debut of a set is the `firstInfSet` of its section at a fixed path. -/
lemma debut_eq_firstInf (A : Set (ℝ≥0 × Ω)) (ω : Ω) :
    debut A ω = firstInfSet {t : ℝ≥0 | (t, ω) ∈ A} := rfl

/-- A time at which a path enters a set is at least the debut of that set. -/
lemma debut_le_coe {A : Set (ℝ≥0 × Ω)} {ω : Ω} {t : ℝ≥0} (ht : (t, ω) ∈ A) :
    debut A ω ≤ (t : WithTop ℝ≥0) := by
  rw [debut_eq_firstInf]
  exact firstInf_le_coe ht

private lemma min_firstInf_eq_of_eqOn_Iic {S : WithTop ℝ≥0} {A B : Set ℝ≥0}
    (h : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ S → (t ∈ A ↔ t ∈ B)) :
    min S (firstInfSet A) = min S (firstInfSet B) := by
  cases S with
  | top =>
    have hAB : A = B := Set.ext fun t => h t le_top
    rw [hAB]
  | coe c =>
    refine le_antisymm ?_ ?_
    · by_cases hB : firstInfSet B < ((c : ℝ≥0) : WithTop ℝ≥0)
      · obtain ⟨y, hyB, hyc⟩ := firstInf_lt_coe_iff.mp hB
        have hyA : y ∈ A := (h y (WithTop.coe_le_coe.mpr hyc.le)).2 hyB
        have hAy : firstInfSet A ≤ ((y : ℝ≥0) : WithTop ℝ≥0) := firstInf_le_coe hyA
        have hAS : firstInfSet A ≤ ((c : ℝ≥0) : WithTop ℝ≥0) := hAy.trans (WithTop.coe_le_coe.mpr hyc.le)
        have hABinf : firstInfSet A ≤ firstInfSet B := by
          apply le_firstInf_of_forall_le
          intro s hsB
          by_cases hsS : ((s : ℝ≥0) : WithTop ℝ≥0) < ((c : ℝ≥0) : WithTop ℝ≥0)
          · exact firstInf_le_coe ((h s hsS.le).2 hsB)
          · exact hAS.trans (le_of_not_gt hsS)
        have hAc : firstInfSet A < ((c : ℝ≥0) : WithTop ℝ≥0) :=
          hAy.trans_lt (WithTop.coe_lt_coe.mpr hyc)
        rw [min_eq_right hB.le, min_eq_right hAc.le]
        exact hABinf
      · rw [min_eq_left (le_of_not_gt hB)]
        exact min_le_left _ _
    · by_cases hA : firstInfSet A < ((c : ℝ≥0) : WithTop ℝ≥0)
      · obtain ⟨y, hyA, hyc⟩ := firstInf_lt_coe_iff.mp hA
        have hyB : y ∈ B := (h y (WithTop.coe_le_coe.mpr hyc.le)).1 hyA
        have hBy : firstInfSet B ≤ ((y : ℝ≥0) : WithTop ℝ≥0) := firstInf_le_coe hyB
        have hBS : firstInfSet B ≤ ((c : ℝ≥0) : WithTop ℝ≥0) := hBy.trans (WithTop.coe_le_coe.mpr hyc.le)
        have hBAinf : firstInfSet B ≤ firstInfSet A := by
          apply le_firstInf_of_forall_le
          intro s hsA
          by_cases hsS : ((s : ℝ≥0) : WithTop ℝ≥0) < ((c : ℝ≥0) : WithTop ℝ≥0)
          · exact firstInf_le_coe ((h s hsS.le).1 hsA)
          · exact hBS.trans (le_of_not_gt hsS)
        have hBc : firstInfSet B < ((c : ℝ≥0) : WithTop ℝ≥0) :=
          hBy.trans_lt (WithTop.coe_lt_coe.mpr hyc)
        rw [min_eq_right hA.le, min_eq_right hBc.le]
        exact hBAinf
      · rw [min_eq_left (le_of_not_gt hA)]
        exact min_le_left _ _

/-- If two sets agree up to a time `S` along a path, their debuts truncated at `S` coincide. -/
lemma min_debut_eq_of_eqOn_Iic {S : WithTop ℝ≥0} {A B : Set (ℝ≥0 × Ω)} {ω : Ω}
    (h : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ S → ((t, ω) ∈ A ↔ (t, ω) ∈ B)) :
    min S (debut A ω) = min S (debut B ω) := by
  simpa only [debut_eq_firstInf] using
    min_firstInf_eq_of_eqOn_Iic (S := S) (A := {t : ℝ≥0 | (t, ω) ∈ A})
      (B := {t : ℝ≥0 | (t, ω) ∈ B}) h

/-- Before the first exit time from `D`, the process takes values in `D`. -/
lemma firstExitTime_mem_of_lt {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ} {D : Set (Fin d → ℝ)}
    {ω : Ω} {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) < firstExitTime X D ω) : X t ω ∈ D := by
  by_contra h
  have hle : firstExitTime X D ω ≤ (t : WithTop ℝ≥0) :=
    debut_le_coe (show (t, ω) ∈ {p : ℝ≥0 × Ω | X p.1 p.2 ∉ D} from h)
  exact not_lt_of_ge hle ht

end Kallenberg.Internal.StochasticCalculus
