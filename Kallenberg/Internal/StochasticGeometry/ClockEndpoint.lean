/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.Internal.StochasticGeometry.ClockRecovery
public import Kallenberg.Internal.StochasticGeometry.CompactOperator
public import Kallenberg.Internal.BrownianCalculus.InfiniteClockTimeChange
-- opened for the private lemma `continuous_of_comp_clock`
import all Kallenberg.Internal.BrownianCalculus.InfiniteClockTimeChange
import Kallenberg.StochasticGeometry.ManifoldIntegrals
import Kallenberg.StochasticCalculus.IntegrationByParts
import Kallenberg.Internal.BrownianCalculus.ComplexExponentialMartingale
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.Martingale.OptionalTimes

/-! # Auxiliary results: Compactification limit and constancy on flats

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.BrownianTimeChange`: the
path of an isotropic martingale, read along the inverse of its clock, is a continuous path in the
one-point compactification, constant after the terminal value of the clock. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Integrals of bounded functions along a continuous clock -/

/-- The increments of the integral of a continuous function bounded by `C` along a continuous
nondecreasing path are bounded by `C` times those of the path. -/
private lemma abs_pathIntegral_sub_le {a g : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a) (hg : Continuous g) {C : ℝ}
    (hgC : ∀ r, |g r| ≤ C) {s t : ℝ≥0} (hst : s ≤ t) :
    |pathIntegral g a t - pathIntegral g a s| ≤ C * (a t - a s) := by
  have hrc : IsRightContinuous a := hac.isRightContinuous
  have hint := ((pathIntegral_spec (ha.monotoneOn Set.univ).locallyBoundedVariationOn hrc).2.2.2 ha).2
  have hmeas := (Kallenberg.Internal.Compensator.pathMeasure_spec ha hrc).1
  have hfin : ∀ u v, pathMeasure a (Set.Ioc u v) < ⊤ := fun u v ↦ by
    rw [hmeas]
    exact ENNReal.ofReal_lt_top
  have hi : ∀ u v, IntegrableOn g (Set.Ioc u v) (pathMeasure a) := fun u v ↦
    Measure.integrableOn_of_bounded (M := C) (hfin u v).ne hg.aestronglyMeasurable (.of_forall hgC)
  have hsplit : pathIntegral g a t - pathIntegral g a s = ∫ r in Set.Ioc s t, g r ∂pathMeasure a := by
    rw [hint, hint, ← Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ s) hst,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi 0 s) (hi s t)]
    ring
  rw [hsplit, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (hfin s t) fun r _ ↦ hgC r).trans (le_of_eq ?_)
  rw [measureReal_def, hmeas, ENNReal.toReal_ofReal (sub_nonneg.2 (ha hst))]

/-- A path whose increments are bounded by those of a bounded nondecreasing path has a limit at
infinity. -/
private lemma exists_tendsto_of_abs_sub_le {a v : ℝ≥0 → ℝ} (ha : Monotone a) {K C : ℝ} (hK : ∀ t, a t ≤ K) (hC : 0 ≤ C)
    (hv : ∀ s t, s ≤ t → |v t - v s| ≤ C * (a t - a s)) : ∃ l : ℝ, Tendsto v atTop (𝓝 l) := by
  have h1 : Monotone fun t ↦ v t + C * a t := fun s t hst ↦ by
    have := (abs_le.1 (hv s t hst)).1
    dsimp only
    linarith
  have h2 : BddAbove (Set.range fun t ↦ v t + C * a t) := by
    refine ⟨v 0 + C * (K - a 0) + C * K, ?_⟩
    rintro _ ⟨t, rfl⟩
    have h3 := (abs_le.1 (hv 0 t zero_le)).2
    have h4 := mul_le_mul_of_nonneg_left (hK t) hC
    dsimp only
    nlinarith
  have h5 : BddAbove (Set.range a) := ⟨K, by rintro _ ⟨t, rfl⟩; exact hK t⟩
  have h6 := (tendsto_atTop_ciSup h1 h2).sub ((tendsto_atTop_ciSup ha h5).const_mul C)
  exact ⟨_, h6.congr fun t ↦ by ring⟩

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-! ### Bounds for the traces -/

/-- The Laplacian of a smooth function with compact support is continuous and bounded. -/
private lemma metricTrace_hessian_bounded [T2Space S] (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) (f : C^∞⟮I, S; ℝ⟯)
    (hf : HasCompactSupport f) :
    Continuous (fun x ↦ metricTrace ρ x (D.hessian f x)) ∧ ∃ C, ∀ x, |metricTrace ρ x (D.hessian f x)| ≤ C := by
  have hc := (TraceTensor.smooth ρ (D.hessian f)).continuous
  refine ⟨hc, ?_⟩
  have hs := CompactOperator.hasCompactSupport_op D 0 (TraceTensor.tr ρ) (TraceTensor.smooth ρ) f hf
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous (CompactOperator.calculus D 0 (TraceTensor.tr ρ) (TraceTensor.smooth ρ) f).1.continuous
  refine ⟨2 * C, fun x ↦ ?_⟩
  have h := hC x
  have h0 : mvfderiv I f x ((0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) x) = 0 := map_zero _
  rw [DenseJets.op, h0, add_zero, TraceTensor.apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  linarith

/-- The trace of a smooth form equal to `df ⊗ df`, for a smooth function `f` with compact support,
is continuous and bounded. -/
private lemma metricTrace_square_bounded [T2Space S] (ρ : SmoothRiemannianMetric I S) (f : C^∞⟮I, S; ℝ⟯) (hf : HasCompactSupport f)
    (q : SmoothBilinearForm I S) (hq : ∀ x, q x = tensorForm I (fun x ↦ mvfderiv I f x) (fun x ↦ mvfderiv I f x) x) :
    Continuous (fun x ↦ metricTrace ρ x (q x)) ∧ ∃ C, ∀ x, |metricTrace ρ x (q x)| ≤ C := by
  have hc : Continuous (fun x ↦ metricTrace ρ x (q x)) := (TraceTensor.smooth ρ q).continuous
  have hs : HasCompactSupport fun x ↦ metricTrace ρ x (q x) := by
    refine hf.mono' fun x hx ↦ ?_
    by_contra hxf
    refine hx ?_
    have h0 : (f : S → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 hxf
    have h1 : mvfderiv I f x = 0 := by
      refine Eq.trans ?_ (mvfderiv_const (I := I) (x := x) (0 : ℝ))
      rw [mvfderiv, mvfderiv, h0.mfderiv_eq]
      ext v
      rfl
    have h2 : q x = 0 := by
      rw [hq x]
      ext u v
      simp [tensorForm, h1]
    change metricTrace ρ x (q x) = 0
    rw [h2, ← TraceTensor.apply, map_zero]
  exact ⟨hc, hs.exists_bound_of_continuous hc⟩

variable [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-! ### The clock -/

/-- The rate process of an isotropic martingale is a trace clock, in every dimension, and it is
almost surely continuous. -/
theorem ClockEndpoint.clock {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S} {M : ℝ≥0 → Ω → S}
    (hM : IsIsotropicMartingale ρ D 𝓕 P M) {T : ℝ≥0 → Ω → ℝ} (hT : IsRateProcess ρ 𝓕 P M T) :
    IsTraceClock ρ 𝓕 P M T ∧ ∀ᵐ ω ∂P, Continuous (fun t ↦ T t ω) := by
  have hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ T t ω := by
    obtain ⟨V, hV, hTV⟩ := hT
    filter_upwards [hV.continuous, hTV] with ω h1 h2
    rw [show (fun t ↦ T t ω) = fun t ↦ V t ω / Module.finrank ℝ E from funext h2]
    exact h1.div_const _
  refine ⟨?_, hcont⟩
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hE | hE
  · have hT0 : Indistinguishable P (fun _ _ ↦ (0 : ℝ)) T := by
      obtain ⟨V, -, hTV⟩ := hT
      filter_upwards [hTV] with ω h t
      rw [h t, hE, Nat.cast_zero, div_zero]
    obtain ⟨T', hT'⟩ :=
      (Kallenberg.Internal.StochasticGeometry.isIsotropicMartingale_iff_exists_isTraceClock h𝓕 ρ hM.isConnectionMartingale).1 hM
    refine ⟨(stronglyAdapted_of_indistinguishable h𝓕 (fun _ ↦ stronglyMeasurable_const) hT0).adapted, ?_, ?_, ?_, fun b ↦ ?_⟩
    · filter_upwards [hT0] with ω h using (h 0).symm
    · filter_upwards [hT0] with ω h s t _
      change T s ω ≤ T t ω
      rw [← h s, ← h t]
    · exact hcont.mono fun ω h ↦ h.isRightContinuous
    · have hz : ∀ (x : S) (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), metricTrace ρ x b = 0 := fun x b ↦ by
        have hsub : Subsingleton (TangentSpace I x) := (Module.finrank_zero_iff (R := ℝ) (M := E)).1 hE
        rw [show b = 0 from ContinuousLinearMap.ext fun u ↦ by rw [Subsingleton.elim u 0, map_zero, map_zero], ← TraceTensor.apply,
          map_zero]
      have h1 := hT'.isManifoldCovariation b
      have h2 : ∀ A : ℝ≥0 → Ω → ℝ, finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (b (M s ω))) A = fun _ _ ↦ 0 := fun A ↦ by
        funext t ω
        simp [finiteVariationIntegral, pathIntegral, hz]
      rw [h2] at h1 ⊢
      exact h1
  · exact (IsIsotropicMartingale_isTraceClock_iff_isRateProcess h𝓕 hE hM T).2 hT

/-! ### Smooth functions with compact support along the martingale -/

/-- For a smooth function `f` with compact support and an isotropic martingale `M` with clock `T`,
almost surely `f(M)` is constant where `T` is constant, and `f(M)` has a finite limit if `T` is
bounded. -/
theorem ClockEndpoint.ae_flat_and_tendsto {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
    [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {ρ : SmoothRiemannianMetric I S}
    {D : HessianConnection I S} {M : ℝ≥0 → Ω → S} (hM : IsIsotropicMartingale ρ D 𝓕 P M) {T : ℝ≥0 → Ω → ℝ}
    (hT : IsRateProcess ρ 𝓕 P M T) (f : C^∞⟮I, S; ℝ⟯) (hf : HasCompactSupport f) :
    ∀ᵐ ω ∂P, (∀ s t : ℝ≥0, s ≤ t → T s ω = T t ω → f (M s ω) = f (M t ω)) ∧
      ∀ K : ℝ, (∀ t, T t ω ≤ K) → ∃ l : ℝ, Tendsto (fun t ↦ f (M t ω)) atTop (𝓝 l) := by
  obtain ⟨hclock, hTc⟩ := ClockEndpoint.clock h𝓕 hM hT
  have hX : IsManifoldSemimartingale I 𝓕 P M := hM.isConnectionMartingale.isManifoldSemimartingale
  -- the drift term
  obtain ⟨V, hV, hN⟩ := hM.isConnectionMartingale.exists_covariation f
  have hVI : Indistinguishable P V (finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (D.hessian f (M s ω))) T) :=
    (((exists_isManifoldCovariation_and_unique h𝓕 hX (D.hessian f)).2 _ V
      (hclock.isManifoldCovariation (D.hessian f))).1 hV).2
  -- the bracket
  obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv f
  obtain ⟨q, hq⟩ := exists_smoothBilinearForm_eq_tensorForm α α
  have hq' : ∀ x, q x = tensorForm I (fun x ↦ mvfderiv I f x) (fun x ↦ mvfderiv I f x) x := fun x ↦ by
    rw [(hq x).1, show (⇑α) = fun x ↦ mvfderiv I f x from funext hα]
  let Q : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (q (M s ω))) T
  have hQ : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (M t ω)) (fun t ω ↦ f (M t ω)) Q := by
    refine (isManifoldCovariation_tensorForm_iff h𝓕 hX f f Q).1 ?_
    have h := hclock.isManifoldCovariation q
    rwa [show (fun x ↦ q x) = tensorForm I (fun x ↦ mvfderiv I f x) (fun x ↦ mvfderiv I f x) from funext hq'] at h
  have hdec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ f (M t ω)) (fun t ω ↦ f (M t ω) - V t ω / 2)
      fun t ω ↦ V t ω / 2 := by
    obtain ⟨M', A', h⟩ := hX.isContinuousSemimartingale f
    refine ⟨h.adapted, hN, fun t ↦ (hV.adapted t).div_const 2, ?_, ?_, ?_, ?_⟩
    · exact hV.continuous.mono fun ω h ↦ h.div_const 2
    · exact hV.zero.mono fun ω h ↦ by simp [h]
    · have h2 := hasLocallyFiniteVariation_const_mul hV.hasLocallyFiniteVariation (1 / 2)
      have h3 : (fun t ω ↦ V t ω / 2) = fun t ω ↦ (1 / 2 : ℝ) * V t ω := by
        funext t ω
        ring
      rw [h3]
      exact h2
    · exact .of_forall fun ω t ↦ by ring
  have hNQ := (isSemimartingaleCovariation_iff h𝓕 hdec hdec Q).1 hQ
  obtain ⟨hc1, C₁, hC₁⟩ := metricTrace_hessian_bounded ρ D f hf
  obtain ⟨hc2, C₂, hC₂⟩ := metricTrace_square_bounded ρ f hf q hq'
  filter_upwards [hVI, hTc, hclock.monotone, hclock.zero, hX.continuous, Internal.BrownianCalculus.ae_flat_of_covariation_flat h𝓕 hN hNQ,
    Internal.BrownianCalculus.ae_tendsto_of_terminalValue_lt_top h𝓕 hN hNQ] with ω h1 h2 h3 h4 h5 h6 h7
  have hVb : ∀ s t : ℝ≥0, s ≤ t → |V t ω - V s ω| ≤ C₁ * (T t ω - T s ω) := fun s t hst ↦ by
    rw [h1 s, h1 t]
    exact abs_pathIntegral_sub_le h3 h2 (hc1.comp h5) (fun r ↦ hC₁ (M r ω)) hst
  have hQb : ∀ s t : ℝ≥0, s ≤ t → |Q t ω - Q s ω| ≤ C₂ * (T t ω - T s ω) := fun s t hst ↦
    abs_pathIntegral_sub_le h3 h2 (hc2.comp h5) (fun r ↦ hC₂ (M r ω)) hst
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ (M 0 ω))
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ (M 0 ω))
  refine ⟨fun s t hst hTst ↦ ?_, fun K hK ↦ ?_⟩
  · have h8 := hVb s t hst
    have h9 := hQb s t hst
    rw [hTst, sub_self, mul_zero] at h8 h9
    have h10 := h6 s t hst (sub_eq_zero.1 (abs_nonpos_iff.1 h9)).symm
    have h11 := sub_eq_zero.1 (abs_nonpos_iff.1 h8)
    rw [h11] at h10
    linarith
  · obtain ⟨l, hl⟩ := exists_tendsto_of_abs_sub_le h3 hK hC₁0 hVb
    have hQ0 : Q 0 ω = 0 := pathIntegral_zero_time _ _
    obtain ⟨l', hl'⟩ := h7 <| lt_of_le_of_lt (b := ENNReal.ofReal (C₂ * K)) (iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (by
      have h8 := (abs_le.1 (hQb 0 t zero_le)).2
      rw [hQ0, h4, sub_zero, sub_zero] at h8
      exact h8.trans (mul_le_mul_of_nonneg_left (hK t) hC₂0))) ENNReal.ofReal_lt_top
    exact ⟨_, (hl'.add (hl.div_const 2)).congr fun t ↦ by ring⟩

/-! ### Separation of the points of the compactification -/

/-- A countable family of smooth functions with compact support, extended by `0` at `∞`, embeds the
one-point compactification in a countable product of lines. -/
theorem ClockEndpoint.exists_isClosedEmbedding (ρ : SmoothRiemannianMetric I S) (D : HessianConnection I S) :
    ∃ F : ℕ → C^∞⟮I, S; ℝ⟯, (∀ i, HasCompactSupport (F i)) ∧
      Topology.IsClosedEmbedding fun (y : OnePoint S) (i : ℕ) ↦ y.elim 0 (F i) := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨F, B, hF, hdense⟩ := DenseJets.dense D (0 : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (TraceTensor.tr ρ)
  have happrox : ∀ (f : C^∞⟮I, S; ℝ⟯) (K : Set S), IsCompact K → ∃ j, ∀ x ∈ K, |F j x - f x| ≤ 1 / 3 := fun f K hK ↦ by
    obtain ⟨n, h, -⟩ := hdense K hK
    obtain ⟨j, hj⟩ := h f (1 / 3) (by norm_num)
    exact ⟨j, fun x hx ↦ (hj x hx).1⟩
  have hinf : ∀ x : S, ∃ j, F j x ≠ 0 := fun x ↦ by
    obtain ⟨j, hj⟩ := happrox (1 : C^∞⟮I, S; ℝ⟯) {x} isCompact_singleton
    refine ⟨j, fun h ↦ ?_⟩
    have h1 := hj x rfl
    rw [h, show (1 : C^∞⟮I, S; ℝ⟯) x = 1 from rfl] at h1
    norm_num at h1
  refine ⟨F, hF, Continuous.isClosedEmbedding (continuous_pi fun i ↦ CompactOperator.continuous_elim (F i).contMDiff.continuous (hF i)) ?_⟩
  intro y z hyz
  have h : ∀ i, y.elim 0 (F i) = z.elim 0 (F i) := fun i ↦ congrFun hyz i
  induction y using OnePoint.rec with
  | infty =>
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      obtain ⟨j, hj⟩ := hinf z
      exact absurd (h j).symm hj
  | coe y =>
    induction z using OnePoint.rec with
    | infty =>
      obtain ⟨j, hj⟩ := hinf y
      exact absurd (h j) hj
    | coe z =>
      by_contra hne
      have hne' : y ≠ z := fun h ↦ hne (by rw [h])
      obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) I (isClosed_singleton (x := y))
        (isClosed_singleton (x := z)) (Set.disjoint_singleton.2 hne')
      obtain ⟨j, hj⟩ := happrox f {y, z} (Set.toFinite _).isCompact
      have h1 := hj y (by simp)
      have h2 := hj z (by simp)
      have h3 : F j y = F j z := h j
      rw [hf0 rfl, Pi.zero_apply, abs_le] at h1
      rw [hf1 rfl, Pi.one_apply, abs_le] at h2
      linarith [h1.2, h2.1]

/-! ### The path read along the inverse clock -/

/-- Let `c` be a continuous nondecreasing path in `[0, ∞)`, started at `0`, and `p` a continuous
path, constant where `c` is constant and with a limit if `c` is bounded. Then `p = w ∘ c` for a
continuous path `w`, whose values from the terminal value of `c` on are the limit of `p`, and whose
values before are values of `p`. -/
private lemma exists_path {X : Type*} [TopologicalSpace X] [T2Space X] {c : ℝ≥0 → ℝ} (hc : Continuous c) (hmono : Monotone c)
    (h0 : c 0 = 0) {p : ℝ≥0 → X} (hp : Continuous p) (hflat : ∀ s t, s ≤ t → c s = c t → p s = p t)
    (hlim : ∀ K : ℝ, (∀ t, c t ≤ K) → ∃ y, Tendsto p atTop (𝓝 y)) :
    ∃ w : C(ℝ≥0, X), (∀ t, w (c t).toNNReal = p t) ∧ (∀ s : ℝ≥0, (∀ t, c t ≤ s) → Tendsto p atTop (𝓝 (w s))) ∧
      ∀ s : ℝ≥0, (∃ t, (s : ℝ) < c t) → ∃ t, w s = p t := by
  classical
  have hnn : ∀ t, 0 ≤ c t := fun t ↦ by
    rw [← h0]
    exact hmono zero_le
  have hreach : ∀ s : ℝ≥0, (∃ t, (s : ℝ) < c t) → ∃ t, (c t).toNNReal = s := by
    rintro s ⟨t, ht⟩
    obtain ⟨u, -, hu⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ t) hc.continuousOn
      (show (s : ℝ) ∈ Set.Icc (c 0) (c t) from ⟨by rw [h0]; exact s.2, ht.le⟩)
    exact ⟨u, by rw [hu, Real.toNNReal_coe]⟩
  have : Nonempty X := ⟨p 0⟩
  let L : X := limUnder atTop p
  let w : ℝ≥0 → X := fun s ↦ if h : ∃ t, (c t).toNNReal = s then p h.choose else L
  have hw : ∀ t, w (c t).toNNReal = p t := fun t ↦ by
    have hex : ∃ u, (c u).toNNReal = (c t).toNNReal := ⟨t, rfl⟩
    have h1 : w (c t).toNNReal = p hex.choose := dite_eq_left hex
    have h2 : c hex.choose = c t := (Real.toNNReal_eq_toNNReal_iff (hnn _) (hnn _)).1 hex.choose_spec
    rw [h1]
    rcases le_total hex.choose t with h | h
    · exact hflat _ _ h h2
    · exact (hflat _ _ h h2.symm).symm
  have hnot : ∀ s, (∀ t, (c t).toNNReal ≠ s) → w s = L ∧ Tendsto p atTop (𝓝 L) := fun s hs ↦ by
    refine ⟨dite_eq_right (not_exists.2 hs), tendsto_nhds_limUnder (hlim s fun t ↦ ?_)⟩
    by_contra ht
    obtain ⟨u, hu⟩ := hreach s ⟨t, not_le.1 ht⟩
    exact hs u hu
  have hwc : Continuous w := Internal.BrownianCalculus.continuous_of_comp_clock (c := fun t ↦ (c t).toNNReal) (L := L)
    (continuous_real_toNNReal.comp hc) (fun s t h ↦ Real.toNNReal_mono (hmono h)) (by simp [h0]) hp hw hnot
  refine ⟨⟨w, hwc⟩, hw, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · change Tendsto p atTop (𝓝 (w s))
    by_cases h : ∃ t, (c t).toNNReal = s
    · obtain ⟨t, rfl⟩ := h
      rw [hw]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop t] with u hu
      refine hflat t u hu (le_antisymm (hmono hu) ?_)
      have h1 := hs u
      rwa [Real.coe_toNNReal _ (hnn t)] at h1
    · obtain ⟨h1, h2⟩ := hnot s (not_exists.1 h)
      rwa [h1]
  · obtain ⟨t, rfl⟩ := hreach s hs
    exact ⟨t, hw t⟩

/-- Let `X` be a real adapted process, almost surely continuous. If its values at the inverse of the
clock `T` at `s`, truncated by the integers, tend almost surely to `Z`, then `Z` belongs to the past
of the inverse clock at `s`. -/
private lemma measurable_of_tendsto_truncated {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
    (h𝓕 : 𝓕.IsCompleteFor P) {X T : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω)
    (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate T s)) (s : ℝ≥0) {Z : Ω → ℝ}
    (hZ : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ X (min (inverseRate T s ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA ω) atTop (𝓝 (Z ω))) :
    Measurable[inverseRateFiltration 𝓕 T hτ s] Z := by
  obtain ⟨X', hX', hX'c, hXX'⟩ := exists_continuous_indistinguishable h𝓕 hX hXc
  have hprog := isStronglyProgressive_of_isRightContinuous hX' fun ω ↦ (hX'c ω).isRightContinuous
  refine (stronglyMeasurable_of_tendsto_ae (Internal.BrownianCalculus.isCompleteFor_inverseRateFiltration h𝓕 hτ) (t := s)
    (f := fun n : ℕ ↦ stoppedValue X' fun ω ↦ min (inverseRate T s ω) ((n : ℝ≥0) : WithTop ℝ≥0)) (fun n ↦ ?_) ?_).measurable
  · have h1 := measurable_stoppedValue hprog ((hτ s).min_const (n : ℝ≥0))
    refine Measurable.stronglyMeasurable (h1.mono ?_ le_rfl)
    exact (((hτ s).min_const (n : ℝ≥0)).measurableSpace_mono (hτ s) fun ω ↦ min_le_left _ _).trans
      (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace (hτ s))
  · filter_upwards [hZ, hXX'] with ω h1 h2
    exact h1.congr fun n ↦ h2 _

/-- A map to a space embedded as a closed set in a countable product of lines is measurable if its
coordinates are. -/
private lemma measurable_of_coordinates {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {_ : MeasurableSpace Ω}
    {Φ : X → ℕ → ℝ} (hΦ : Topology.IsClosedEmbedding Φ) {g : Ω → X} (h : ∀ i, Measurable fun ω ↦ Φ (g ω) i) : Measurable g :=
  hΦ.measurableEmbedding.measurable_comp_iff.1 (measurable_pi_iff.2 h)

/-! ### The compactified path and its endpoint -/

/-- An isotropic martingale `M` with clock `T` is `Y ∘ T`, for a continuous path `Y` in the
one-point compactification, adapted to the filtration of the inverse clock. The path `Y` is constant
from the terminal value `r` of `T` on, and `r` is an optional time. The value from `r` on is the
limit of `M`, which can be the point `∞`. -/
theorem ClockEndpoint.endpoint [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {ρ : SmoothRiemannianMetric I S} {D : HessianConnection I S} {M : ℝ≥0 → Ω → S} (hM : IsIsotropicMartingale ρ D 𝓕 P M)
    {T : ℝ≥0 → Ω → ℝ} (hT : IsRateProcess ρ 𝓕 P M T) :
    ∃ (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate T s)) (r : Ω → WithTop ℝ≥0) (Y : Ω → C(ℝ≥0, OnePoint S)),
      Adapted (inverseRateFiltration 𝓕 T hτ) (fun t ω ↦ Y ω t) ∧ IsStoppingTime (inverseRateFiltration 𝓕 T hτ) r ∧
        ∀ᵐ ω ∂P, IsFellerPath (Y ω) ∧ (∀ t, Y ω (T t ω).toNNReal = ↑(M t ω)) ∧
          (∀ t : ℝ≥0, ((t : WithTop ℝ≥0) < r ω ↔ ∃ s, (t : ℝ) < T s ω) ∧ (r ω ≤ ↑t → ∀ u ≥ t, Y ω u = Y ω t)) := by
  classical
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨hclock, hTc⟩ := ClockEndpoint.clock h𝓕 hM hT
  have hX : IsManifoldSemimartingale I 𝓕 P M := hM.isConnectionMartingale.isManifoldSemimartingale
  obtain ⟨hτ, hspec⟩ := Internal.BrownianCalculus.isStoppingTime_inverseRate h𝓕 hclock.adapted hTc hclock.monotone hclock.zero
  obtain ⟨F, hF, hΦ⟩ := ClockEndpoint.exists_isClosedEmbedding ρ D
  have hFM := ae_all_iff.2 fun i ↦ ClockEndpoint.ae_flat_and_tendsto h𝓕 hM hT (F i) (hF i)
  -- `good ω w`: the path `w` represents `M` read along the inverse clock
  let good : Ω → C(ℝ≥0, OnePoint S) → Prop := fun ω w ↦ (∀ t, w (T t ω).toNNReal = ↑(M t ω)) ∧
    (∀ s : ℝ≥0, (∀ t, T t ω ≤ s) → Tendsto (fun t ↦ (M t ω : OnePoint S)) atTop (𝓝 (w s))) ∧
      ∀ s : ℝ≥0, (∃ t, (s : ℝ) < T t ω) → ∃ t, w s = ↑(M t ω)
  have hpath : ∀ᵐ ω ∂P, ∃ w, good ω w := by
    filter_upwards [hTc, hclock.monotone, hclock.zero, hX.continuous, hFM] with ω h1 h2 h3 h4 h5
    refine exists_path h1 h2 h3 (OnePoint.continuous_coe.comp h4) (fun s t hst hTst ↦ hΦ.injective ?_) fun K hK ↦ ?_
    · funext i
      exact (h5 i).1 s t hst hTst
    · choose l hl using fun i ↦ (h5 i).2 K hK
      have h6 : Tendsto (fun t i ↦ (M t ω : OnePoint S).elim 0 (F i)) atTop (𝓝 l) := tendsto_pi_nhds.2 hl
      obtain ⟨y, rfl⟩ := hΦ.isClosed_range.mem_of_tendsto h6 (.of_forall fun t ↦ ⟨_, rfl⟩)
      exact ⟨y, hΦ.isInducing.tendsto_nhds_iff.2 h6⟩
  have hchoice : ∀ ω, ∃ w, (∃ w', good ω w') → good ω w := fun ω ↦ by
    by_cases h : ∃ w, good ω w
    · obtain ⟨w, hw⟩ := h
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨ContinuousMap.const _ OnePoint.infty, fun h' ↦ absurd h' h⟩
  choose Y hYspec using hchoice
  have hY : ∀ᵐ ω ∂P, good ω (Y ω) := hpath.mono fun ω h ↦ hYspec ω h
  have hlt : ∀ ω (t : ℝ≥0), (t : ℝ≥0∞) < terminalValue T ω ↔ ∃ s, (t : ℝ) < T s ω := fun ω t ↦ by
    rw [terminalValue, lt_iSup_iff]
    refine exists_congr fun s ↦ ?_
    rw [ENNReal.ofReal, ENNReal.coe_lt_coe, Real.lt_toNNReal_iff_coe_lt]
  have hle : ∀ ω (t : ℝ≥0), terminalValue T ω ≤ (t : ℝ≥0∞) → ∀ s, T s ω ≤ t := fun ω t h s ↦
    not_lt.1 fun h' ↦ not_lt.2 h ((hlt ω t).2 ⟨s, h'⟩)
  refine ⟨hτ, fun ω ↦ terminalValue T ω, Y, fun s ↦ ?_, fun s ↦ ?_, ?_⟩
  · refine measurable_of_coordinates hΦ fun i ↦ ?_
    refine measurable_of_tendsto_truncated h𝓕 (X := fun t ω ↦ F i (M t ω)) ?_ ?_ hτ s ?_
    · obtain ⟨M', A', h⟩ := hX.isContinuousSemimartingale (F i)
      exact h.adapted.stronglyAdapted
    · exact hX.continuous.mono fun ω h ↦ (F i).contMDiff.continuous.comp h
    · filter_upwards [hY, hspec] with ω h1 h2
      have hc : Continuous fun y : OnePoint S ↦ y.elim 0 (F i) :=
        CompactOperator.continuous_elim (F i).contMDiff.continuous (hF i)
      suffices h : Tendsto (fun n : ℕ ↦ (M (min (inverseRate T s ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopA ω : OnePoint S)) atTop
          (𝓝 (Y ω s)) from (hc.tendsto _).comp h
      cases h3 : inverseRate T (s : ℝ) ω with
      | top =>
        have h4 : ∀ t, T t ω ≤ s := hle ω s (not_lt.1 fun h ↦ ((h2 s).1.2 h).ne h3)
        refine ((h1.2.1 s h4).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
        rw [min_eq_right le_top, WithTop.untopA_coe_nnreal]
        rfl
      | coe a =>
        have h4 : Y ω s = ↑(M a ω) := by
          have h5 := h1.1 a
          rwa [(h2 s).2 a h3, Real.toNNReal_coe] at h5
        rw [h4]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually_ge_atTop a] with n hn
        rw [min_eq_left (WithTop.coe_le_coe.2 hn), WithTop.untopA_coe_nnreal]
  · exact Internal.BrownianCalculus.measurableSet_terminalValue_le_inverseRateFiltration h𝓕 hclock.adapted hTc hclock.monotone hclock.zero hτ s
  · filter_upwards [hY] with ω h1
    have hfreeze : ∀ t : ℝ≥0, terminalValue T ω ≤ (t : ℝ≥0∞) → ∀ u ≥ t, Y ω u = Y ω t := fun t ht u hu ↦
      tendsto_nhds_unique (h1.2.1 u (hle ω u (ht.trans (ENNReal.coe_le_coe.2 hu)))) (h1.2.1 t (hle ω t ht))
    refine ⟨⟨(Y ω).continuous.isCadlag, fun t ht u hu ↦ ?_⟩, h1.1, fun t ↦ ⟨hlt ω t, hfreeze t⟩⟩
    rw [((Y ω).continuous.continuousWithinAt (s := Set.Iic t)).leftLim_eq, or_self] at ht
    rcases lt_or_ge (t : ℝ≥0∞) (terminalValue T ω) with h | h
    · obtain ⟨v, hv⟩ := h1.2.2 t ((hlt ω t).1 h)
      rw [ht] at hv
      exact absurd hv (OnePoint.infty_ne_coe _)
    · rw [hfreeze t h u hu, ht]

end Geometry

end Kallenberg.Internal.StochasticGeometry
