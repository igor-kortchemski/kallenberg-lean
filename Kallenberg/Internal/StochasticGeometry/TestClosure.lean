/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.Internal.StochasticGeometry.DenseJets
public import Kallenberg.Internal.StochasticGeometry.StoppedTests
import Kallenberg.Internal.Measure.Groups
import Kallenberg.Internal.Semimartingales.LocalMartingales
import Kallenberg.Internal.StochasticCalculus.Stopped
import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
import Kallenberg.Internal.StochasticGeometry.AdaptedTests
import Kallenberg.Internal.StochasticGeometry.CompactStops
import Kallenberg.Internal.StochasticGeometry.RateProblem

/-! # Auxiliary results: Closedness of the local test identities

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RateProblemLaws`.

The local martingale problem with autonomous measurable rates on a manifold, which has one identity
for every smooth function, is equivalent to a problem with countably many tests of compact support.
The set of the admissible paths of this problem is defined by the integrability of countably many
functions, and it is stable by translation in time. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.StochasticEquations

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.TestClosure

open StoppedTests

/-! ### Test processes along continuous paths -/

section Tests

variable {Z : Type*} [TopologicalSpace Z]

/-- The test process `f (p t) - f (p 0) - ∫_0^t g (p r) dr` of the path `p`. -/
private noncomputable def testProc (f g : Z → ℝ) (t : ℝ≥0) (p : C(ℝ≥0, Z)) : ℝ :=
  f (p t) - f (p 0) - ∫ r in Set.Ioc 0 t, g (p r) ∂lebesgueNNReal

/-- A bound for a test process at a time before which the path stays in `K`. -/
private lemma abs_testProc_le {f g u : Z → ℝ} {K : Set Z} {C L M : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf : ∀ x ∈ K, |f x| ≤ C) (hg : ∀ x ∈ K, |g x| ≤ L * u x) {s : ℝ≥0} {p : C(ℝ≥0, Z)}
    (hK : s ≠ 0 → ∀ r ≤ s, p r ∈ K) (hu : IntegrableOn (fun r ↦ u (p r)) (Set.Ioc 0 s) lebesgueNNReal)
    (hs : ∫ r in Set.Ioc 0 s, u (p r) ∂lebesgueNNReal ≤ M) : |testProc f g s p| ≤ 2 * C + L * M := by
  rcases eq_or_ne s 0 with rfl | hs0
  · have h0 : testProc f g 0 p = 0 := by simp [testProc]
    rw [h0, abs_zero]
    positivity
  have h := hK hs0
  have h1 := hf _ (h s le_rfl)
  have h2 := hf _ (h 0 zero_le)
  have h3 : |∫ r in Set.Ioc 0 s, g (p r) ∂lebesgueNNReal| ≤ L * M := by
    have h4 : ‖∫ r in Set.Ioc 0 s, g (p r) ∂lebesgueNNReal‖ ≤ ∫ r in Set.Ioc 0 s, L * u (p r) ∂lebesgueNNReal := by
      refine norm_integral_le_of_norm_le (hu.const_mul L) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hg _ (h r hr.2)
    rw [integral_const_mul, Real.norm_eq_abs] at h4
    exact h4.trans (mul_le_mul_of_nonneg_left hs hL)
  rw [testProc]
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- The difference of two test processes is a test process. -/
private lemma testProc_sub {f f' g g' : Z → ℝ} {t : ℝ≥0} {p : C(ℝ≥0, Z)}
    (hg : IntegrableOn (fun r ↦ g (p r)) (Set.Ioc 0 t) lebesgueNNReal) (hg' : IntegrableOn (fun r ↦ g' (p r)) (Set.Ioc 0 t) lebesgueNNReal) :
    testProc f g t p - testProc f' g' t p = testProc (fun x ↦ f x - f' x) (fun x ↦ g x - g' x) t p := by
  simp only [testProc]
  rw [integral_sub hg hg']
  ring

/-- Test processes with a continuous function and a density that is integrable along the path are
continuous. -/
private lemma continuous_testProc {f g : Z → ℝ} (hf : Continuous f) {p : C(ℝ≥0, Z)}
    (hg : ∀ t, IntegrableOn (fun r ↦ g (p r)) (Set.Ioc 0 t) lebesgueNNReal) : Continuous fun t ↦ testProc f g t p :=
  ((hf.comp p.continuous).sub continuous_const).sub (continuous_integral_Ioc hg)

variable [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {X : Ω → C(ℝ≥0, Z)}

/-- A measurable function of an adapted random path is strongly progressive. -/
private lemma isStronglyProgressive_comp (hX : Adapted 𝓕 fun t ω ↦ X ω t) {h : Z → ℝ} (hh : Measurable h) :
    IsStronglyProgressive 𝓕 fun t ω ↦ h (X ω t) := by
  have hp : IsStronglyProgressive 𝓕 fun t ω ↦ X ω t :=
    hX.stronglyAdapted.isStronglyProgressive_of_continuous fun ω ↦ (X ω).continuous
  exact fun t ↦ (hh.comp (hp t).measurable).stronglyMeasurable

/-- The test processes of an adapted random path are adapted. -/
private lemma stronglyAdapted_testProc (hX : Adapted 𝓕 fun t ω ↦ X ω t) {f g : Z → ℝ} (hf : Continuous f) (hg : Measurable g) :
    StronglyAdapted 𝓕 fun t ω ↦ testProc f g t (X ω) := fun t ↦
  (((isStronglyProgressive_comp hX hf.measurable).stronglyAdapted t).sub
    (((isStronglyProgressive_comp hX hf.measurable).stronglyAdapted 0).mono (𝓕.mono zero_le))).sub
      (stronglyMeasurable_integral_Ioc_of_isStronglyProgressive (isStronglyProgressive_comp hX hg) t)

variable {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- Closedness of the local test identities: let the path, stopped at `τ`, stay in the set `K`,
where the pairs `(F j, G j)` approximate `(f, g)`, with a weight `u` for the densities. If the test
processes of all `(F j, G j)` are local martingales, then so is the test process of `(f, g)`,
stopped at `τ`. -/
private lemma isLocalMartingale_stoppedProcess_testProc (h𝓕 : 𝓕.IsCompleteFor P) (hX : Adapted 𝓕 fun t ω ↦ X ω t)
    {F G : ℕ → Z → ℝ} {f g u : Z → ℝ} (hF : ∀ j, Continuous (F j)) (hf : Continuous f) (hg : Measurable g) (hu : Measurable u)
    (hu0 : ∀ x, 0 ≤ u x)
    (hGi : ∀ᵐ ω ∂P, ∀ j t, IntegrableOn (fun r ↦ G j (X ω r)) (Set.Ioc 0 t) lebesgueNNReal)
    (hgi : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun r ↦ g (X ω r)) (Set.Ioc 0 t) lebesgueNNReal)
    (hui : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun r ↦ u (X ω r)) (Set.Ioc 0 t) lebesgueNNReal)
    (hM : ∀ j, IsLocalMartingale 𝓕 P fun t ω ↦ testProc (F j) (G j) t (X ω))
    {K : Set Z} {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hfC : ∀ x ∈ K, |f x| ≤ C) (hgL : ∀ x ∈ K, |g x| ≤ L * u x)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ j, ∀ x ∈ K, |F j x - f x| ≤ ε ∧ |G j x - g x| ≤ ε * u x)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hK : ∀ᵐ ω ∂P, τ ω ≠ 0 → ∀ t, stoppedProcess (fun t ω ↦ X ω t) τ t ω ∈ K) :
    IsLocalMartingale 𝓕 P (stoppedProcess (fun t ω ↦ testProc f g t (X ω)) τ) := by
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ r in Set.Ioc 0 t, u (X ω r) ∂lebesgueNNReal
  have hWa : StronglyAdapted 𝓕 W := fun t ↦
    stronglyMeasurable_integral_Ioc_of_isStronglyProgressive (isStronglyProgressive_comp hX hu) t
  have hWc : ∀ᵐ ω ∂P, Continuous fun t ↦ W t ω := hui.mono fun ω hω ↦ continuous_integral_Ioc hω
  obtain ⟨ρ, hρ, -, hρb⟩ := exists_isLocalizingSequence_bounded_pair h𝓕 (ι := Unit) (X := fun _ ↦ W) (fun _ ↦ hWa) fun _ ↦ hWc
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ testProc f g t (X ω) :=
    hgi.mono fun ω hω t ↦ (continuous_testProc hf hω).continuousWithinAt
  refine (Kallenberg.isLocalMartingale_iff_forall_stoppedProcess h𝓕
    (hrc.mono fun ω hω ↦ isRightContinuous_stoppedProcess (M := fun t ω ↦ testProc f g t (X ω)) hω τ) hρ).2 fun n ↦ ?_
  rw [stoppedProcess_stoppedProcess]
  have hθ : IsStoppingTime 𝓕 (ρ n ⊓ τ) := (hρ.isStoppingTime n).min hτ
  have hM0 : (0 : ℝ) ≤ n + 1 := by positivity
  -- the path before the time `ρ n ⊓ τ`
  have hpath : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ s : ℝ≥0, (∀ h : C(ℝ≥0, Z) → ℝ≥0 → ℝ,
      stoppedProcess (fun t ω ↦ h (X ω) t) (ρ n ⊓ τ) t ω = h (X ω) s) ∧ (s ≠ 0 → ∀ r ≤ s, X ω r ∈ K) ∧
        ∫ r in Set.Ioc 0 s, u (X ω r) ∂lebesgueNNReal ≤ n + 1 := by
    filter_upwards [hK, hρb] with ω h1 h2 t
    have hs := coe_untopA_min t ((ρ n ⊓ τ) ω)
    refine ⟨(min (t : WithTop ℝ≥0) ((ρ n ⊓ τ) ω)).untopA, fun h ↦ rfl, ?_, ?_⟩
    · intro hs0 r hr
      have hrτ : (r : WithTop ℝ≥0) ≤ τ ω :=
        ((WithTop.coe_le_coe.2 hr).trans hs.le).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hsτ := hs.le.trans ((min_le_right _ _).trans (min_le_right (ρ n ω) (τ ω)))
      have hτ0 : τ ω ≠ 0 := by
        intro h0
        rw [h0] at hsτ
        exact hs0 (le_antisymm (WithTop.coe_le_coe.1 hsτ) zero_le)
      have h3 := h1 hτ0 r
      rwa [stoppedProcess_eq_of_le hrτ] at h3
    · have hsρ := hs.le.trans ((min_le_right _ _).trans (min_le_left (ρ n ω) (τ ω)))
      have h3 := h2 n () (min (t : WithTop ℝ≥0) ((ρ n ⊓ τ) ω)).untopA
      rw [stoppedProcess_eq_of_le hsρ] at h3
      have h4 : W 0 ω = 0 := by simp [W]
      rw [h4, sub_zero] at h3
      exact (le_abs_self _).trans h3
  have hε (k : ℕ) : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hε1 (k : ℕ) : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  choose j hj using fun k : ℕ ↦ happ _ (hε k)
  refine isLocalMartingale_of_martingale (Kallenberg.Internal.Semimartingales.martingale_of_tendsto_lintegral
    (f := fun k ↦ stoppedProcess (fun t ω ↦ testProc (F (j k)) (G (j k)) t (X ω)) (ρ n ⊓ τ)) (fun k ↦ ?_)
    (stronglyAdapted_stoppedProcess_of_rc h𝓕 (stronglyAdapted_testProc hX hf hg) hrc hθ) fun t ↦ ?_)
  · -- the stopped approximating processes are bounded
    have hrck : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ testProc (F (j k)) (G (j k)) t (X ω) :=
      hGi.mono fun ω hω t ↦ (continuous_testProc (hF _) (hω _)).continuousWithinAt
    refine Kallenberg.martingale_of_isLocalMartingale_of_bounded (Kallenberg.isLocalMartingale_stoppedProcess h𝓕 (hM (j k)) hrck hθ)
      (C := 2 * (C + 1) + (L + 1) * (n + 1)) ?_
    filter_upwards [hpath, hui] with ω h1 h2 t
    obtain ⟨s, hs1, hs2, hs3⟩ := h1 t
    rw [hs1 fun p t ↦ testProc (F (j k)) (G (j k)) t p]
    refine abs_testProc_le (by linarith) (by linarith) hM0 (fun x hx ↦ ?_) (fun x hx ↦ ?_) hs2 (h2 s) hs3
    · have h3 := (hj k x hx).1
      have h4 := hfC x hx
      have h5 := abs_sub_abs_le_abs_sub (F (j k) x) (f x)
      linarith [hε1 k]
    · have h3 := (hj k x hx).2
      have h4 := hgL x hx
      have h5 := abs_sub_abs_le_abs_sub (G (j k) x) (g x)
      have h6 := mul_le_mul_of_nonneg_right (hε1 k) (hu0 x)
      linarith
  · -- the stopped approximating processes converge uniformly
    have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (2 * (1 / ((k : ℝ) + 1)) + 1 / ((k : ℝ) + 1) * (n + 1))) atTop (𝓝 0) := by
      have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h2 := ENNReal.tendsto_ofReal ((h1.const_mul 2).add (h1.mul_const ((n : ℝ) + 1)))
      simpa using h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) fun k ↦ ?_
    refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (2 * (1 / ((k : ℝ) + 1)) + 1 / ((k : ℝ) + 1) * (n + 1))) ?_).trans (by simp)
    filter_upwards [hpath, hui, hgi, hGi] with ω h1 h2 h3 h4
    obtain ⟨s, hs1, hs2, hs3⟩ := h1 t
    rw [hs1 fun p t ↦ testProc (F (j k)) (G (j k)) t p, hs1 fun p t ↦ testProc f g t p, testProc_sub (h4 _ s) (h3 s), Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal
      (abs_testProc_le (hε k).le (hε k).le hM0 (fun x hx ↦ (hj k x hx).1) (fun x hx ↦ (hj k x hx).2) hs2 (h2 s) hs3)

end Tests

/-- A local martingale plus a random variable known at time `0` is a local martingale. -/
private lemma isLocalMartingale_add_initial {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝓕 0] ξ) : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω + ξ ω := by
  obtain ⟨σ, hσ, hm⟩ := hM.exists_localizing
  refine ⟨fun t ↦ (hM.stronglyAdapted t).add (hξ.mono (𝓕.mono zero_le)), σ, hσ, fun n ↦ ?_⟩
  convert hm n using 1
  funext t ω
  simp only [stoppedProcess]
  ring

/-! ### The problem with countably many tests -/

section Manifolds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- The dense sequence of smooth test functions with compact support, chosen for the rates `a` and
`c`. -/
noncomputable def tests (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) : ℕ → C^∞⟮I, S; ℝ⟯ :=
  (DenseJets.dense D a c).choose

/-- The sequence of smooth bilinear forms that, together with the functions `tests`, controls the
rates `a` and `c`. -/
noncomputable def forms (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) : ℕ → SmoothBilinearForm I S :=
  (DenseJets.dense D a c).choose_spec.choose

/-- The function `|dF_i(a)| + |⟨c, B_i⟩|`, for the test function `F_i` and the bilinear form `B_i`.
-/
noncomputable def probe (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (i : ℕ) (x : S) : ℝ :=
  |mvfderiv I (tests D a c i) x (a x)| + |c x (forms D a c i x)|

variable {D : HessianConnection I S} {a : ∀ x : S, TangentSpace I x} {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}

/-- The test functions have compact support. -/
theorem hasCompactSupport_tests (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (i : ℕ) : HasCompactSupport (tests D a c i) :=
  (DenseJets.dense D a c).choose_spec.choose_spec.1 i

/-- On a compact set the test functions are dense, and finitely many functions `probe` control all
the rates. -/
private lemma tests_dense (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) {K : Set S} (hK : IsCompact K) :
    ∃ n, (∀ (f : C^∞⟮I, S; ℝ⟯) (ε : ℝ), 0 < ε → ∃ j, ∀ x ∈ K, |tests D a c j x - f x| ≤ ε ∧
        |DenseJets.op D a c (tests D a c j) x - DenseJets.op D a c f x| ≤ ε * (1 + ∑ i ∈ Finset.range n, probe D a c i x)) ∧
      ∀ (f : C^∞⟮I, S; ℝ⟯) (b : SmoothBilinearForm I S), ∃ L : ℝ, ∀ x ∈ K,
        |mvfderiv I f x (a x)| + |c x (b x)| ≤ L * (1 + ∑ i ∈ Finset.range n, probe D a c i x) :=
  (DenseJets.dense D a c).choose_spec.choose_spec.2 K hK

/-- The functions `probe` are nonnegative. -/
theorem probe_nonneg (i : ℕ) (x : S) : 0 ≤ probe D a c i x := add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- The weights are at least `1`. -/
private lemma one_le_weight (n : ℕ) (x : S) : 1 ≤ 1 + ∑ i ∈ Finset.range n, probe D a c i x :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ probe_nonneg i x)

variable [MeasurableSpace S]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- The operator `½ ⟨c, ∇f⟩ + df(a)` gives measurable functions. -/
theorem measurable_op (ha : IsMeasurableVectorField I a) (hc : IsMeasurableTensorField I c) (f : C^∞⟮I, S; ℝ⟯) :
    Measurable (DenseJets.op D a c f) :=
  ((hc (D.hessian f)).const_mul (1 / 2)).add (ha f)

/-- The functions `probe` are measurable. -/
theorem measurable_probe (ha : IsMeasurableVectorField I a) (hc : IsMeasurableTensorField I c) (i : ℕ) : Measurable (probe D a c i) :=
  (continuous_abs.measurable.comp (ha _)).add (continuous_abs.measurable.comp (hc _))

variable [BorelSpace S]

/-- The local martingale problem with countably many tests for the rates `a` and `c`: the test
functions are `tests D a c`, their densities are `½ ⟨c, ∇f⟩ + df(a)`, and a path is admissible if
all functions `probe D a c i` are integrable along it on bounded time intervals. -/
noncomputable def spec (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (ha : IsMeasurableVectorField I a) (hc : IsMeasurableTensorField I c) :
    Spec S where
  good := {p | ∀ i k : ℕ, ∫⁻ r in Set.Ioc 0 (k : ℝ≥0), ‖probe D a c i (p r)‖ₑ ∂lebesgueNNReal < ⊤}
  mg := by
    have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
    have hpol : PolishSpace S := Kallenberg.Internal.Measure.polishSpace_of_locallyCompact S
    simp only [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun k ↦ measurableSet_lt ?_ measurable_const
    have h1 : IsProgressive (ContinuousMap.evalFiltration S) fun (t : ℝ≥0) (p : C(ℝ≥0, S)) ↦ ‖probe D a c i (p t)‖ₑ := fun t ↦
      measurable_enorm.comp ((measurable_probe ha hc i).comp (isStronglyProgressive_eval t).measurable)
    exact ((isProgressive_lintegral_Ioc h1).adapted k).mono ((ContinuousMap.evalFiltration S).le _) le_rfl
  f i := ⟨tests D a c i, (tests D a c i).contMDiff.continuous⟩
  g i := DenseJets.op D a c (tests D a c i)
  mg' i := measurable_op ha hc _

variable {ha : IsMeasurableVectorField I a} {hc : IsMeasurableTensorField I c} {p : C(ℝ≥0, S)}

/-- A path is admissible iff the functions `probe D a c i` are integrable along it on bounded time
intervals. -/
theorem mem_good_iff : p ∈ (spec D a c ha hc).good ↔ ∀ i t, IntegrableOn (fun r ↦ probe D a c i (p r)) (Set.Ioc 0 t) lebesgueNNReal := by
  refine forall_congr' fun i ↦ ⟨fun hp t ↦ ?_, fun hp k ↦ hasFiniteIntegral_iff_enorm.1 (hp k).2⟩
  obtain ⟨k, hk⟩ := exists_nat_ge t
  exact (integrableOn_of_lintegral_lt_top ((measurable_probe ha hc i).comp p.continuous.measurable) (hp k)).mono_set
    (Set.Ioc_subset_Ioc_right hk)

/-- The admissible paths are stable by translation in time. -/
theorem shift_mem_good (hp : p ∈ (spec D a c ha hc).good) (t : ℝ≥0) :
    (⟨fun s ↦ p (s + t), by fun_prop⟩ : C(ℝ≥0, S)) ∈ (spec D a c ha hc).good := by
  intro i k
  obtain ⟨N, hN⟩ := exists_nat_ge (t + k)
  have h := lintegral_lebesgueNNReal_Ioc_add (fun r ↦ ‖probe D a c i (p r)‖ₑ) t 0 k
  simp only [ContinuousMap.coe_mk, add_comm _ t]
  rw [← h]
  exact (lintegral_mono_set (Set.Ioc_subset_Ioc zero_le hN)).trans_lt (hp i N)

/-- The weights are integrable along an admissible path. -/
private lemma integrableOn_weight (hp : p ∈ (spec D a c ha hc).good) (n : ℕ) (t : ℝ≥0) :
    IntegrableOn (fun r ↦ 1 + ∑ i ∈ Finset.range n, probe D a c i (p r)) (Set.Ioc 0 t) lebesgueNNReal := by
  have h1 : IntegrableOn (fun _ : ℝ≥0 ↦ (1 : ℝ)) (Set.Ioc 0 t) lebesgueNNReal :=
    integrableOn_const (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; finiteness)
  exact h1.add (integrable_finsetSum _ fun i _ ↦ mem_good_iff.1 hp i t)

/-- Along an admissible path all the rates are integrable on bounded time intervals. -/
private lemma integrableOn_rates (hp : p ∈ (spec D a c ha hc).good) (f : C^∞⟮I, S; ℝ⟯) (b : SmoothBilinearForm I S) (t : ℝ≥0) :
    IntegrableOn (fun r ↦ mvfderiv I f (p r) (a (p r))) (Set.Ioc 0 t) lebesgueNNReal ∧
      IntegrableOn (fun r ↦ c (p r) (b (p r))) (Set.Ioc 0 t) lebesgueNNReal := by
  obtain ⟨n, -, hn⟩ := tests_dense D a c ((isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).image p.continuous)
  obtain ⟨L, hL⟩ := hn f b
  have hw := (integrableOn_weight hp n t).const_mul L
  have hb : ∀ᵐ r ∂lebesgueNNReal.restrict (Set.Ioc 0 t), |mvfderiv I f (p r) (a (p r))| + |c (p r) (b (p r))| ≤
      L * (1 + ∑ i ∈ Finset.range n, probe D a c i (p r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hL _ ⟨r, ⟨zero_le, hr.2⟩, rfl⟩
  constructor
  · refine hw.mono' ((ha f).comp p.continuous.measurable).aestronglyMeasurable (hb.mono fun r hr ↦ ?_)
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hr
  · refine hw.mono' ((hc b).comp p.continuous.measurable).aestronglyMeasurable (hb.mono fun r hr ↦ ?_)
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hr

/-- Along an admissible path the densities `½ ⟨c, ∇f⟩ + df(a)` are integrable on bounded time
intervals. -/
private lemma integrableOn_op (hp : p ∈ (spec D a c ha hc).good) (f : C^∞⟮I, S; ℝ⟯) (t : ℝ≥0) :
    IntegrableOn (fun r ↦ DenseJets.op D a c f (p r)) (Set.Ioc 0 t) lebesgueNNReal :=
  ((integrableOn_rates hp f (D.hessian f) t).2.const_mul (1 / 2)).add (integrableOn_rates hp f (D.hessian f) t).1

section Process

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {X : Ω → C(ℝ≥0, S)}

/-- For a solution of the problem with countably many tests, the test process of every smooth
function is a local martingale. -/
private lemma isLocalMartingale_of_runs (h𝓕 : 𝓕.IsCompleteFor P) (h : IsRuns (spec D a c ha hc) 𝓕 P X) (f : C^∞⟮I, S; ℝ⟯) :
    IsLocalMartingale 𝓕 P fun t ω ↦ testProc f (DenseJets.op D a c f) t (X ω) := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace S := Kallenberg.Internal.Measure.polishSpace_of_locallyCompact S
  obtain ⟨hX, hok, hM⟩ := h
  have hf : Continuous f := f.contMDiff.continuous
  have hgi : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun r ↦ DenseJets.op D a c f (X ω r)) (Set.Ioc 0 t) lebesgueNNReal :=
    hok.mono fun ω hω t ↦ integrableOn_op hω.1 f t
  obtain ⟨K, τ, -, hK, hτ, hin⟩ := CompactStops.exhaust (P := P) hX (.of_forall fun ω ↦ (X ω).continuous) isOpen_univ
    (.of_forall fun _ _ ↦ Set.mem_univ _)
  refine (Kallenberg.isLocalMartingale_iff_forall_stoppedProcess h𝓕
    (hgi.mono fun ω hω t ↦ (continuous_testProc hf hω).continuousWithinAt) hτ).2 fun n ↦ ?_
  obtain ⟨N, happ, hbd⟩ := tests_dense D a c (hK n).1
  obtain ⟨L, hL⟩ := hbd f (D.hessian f)
  obtain ⟨C, hC⟩ := (hK n).1.exists_bound_of_continuousOn hf.continuousOn
  refine isLocalMartingale_stoppedProcess_testProc h𝓕 hX (F := fun j ↦ tests D a c j) (G := fun j ↦ DenseJets.op D a c (tests D a c j))
    (u := fun x ↦ 1 + ∑ i ∈ Finset.range N, probe D a c i x) (fun j ↦ (tests D a c j).contMDiff.continuous) hf (measurable_op ha hc f)
    (measurable_const.add (Finset.measurable_fun_sum _ fun i _ ↦ measurable_probe ha hc i))
    (fun x ↦ zero_le_one.trans (one_le_weight N x)) (hok.mono fun ω hω j t ↦ integrableOn_op hω.1 _ t) hgi
    (hok.mono fun ω hω t ↦ integrableOn_weight hω.1 N t) (fun j ↦ (hM j).toIsLocalMartingale) (le_max_right C 0) (le_max_right L 0)
    (fun x hx ↦ (hC x hx).trans (le_max_left _ _)) (fun x hx ↦ ?_) (happ f) (hτ.isStoppingTime n) (hin.mono fun ω hω ↦ hω n)
  have h1 := hL x hx
  have h2 : L * (1 + ∑ i ∈ Finset.range N, probe D a c i x) ≤ max L 0 * (1 + ∑ i ∈ Finset.range N, probe D a c i x) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (one_le_weight N x))
  refine le_trans ?_ (h1.trans h2)
  rw [DenseJets.op]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [abs_nonneg (c x (D.hessian f x))]

/-- A solution of the problem with countably many tests solves the local martingale problem with the
rates `a(X)` and `c(X)`. -/
private lemma isRateMartingaleProblemSolution_of_runs (h𝓕 : 𝓕.IsCompleteFor P) (h : IsRuns (spec D a c ha hc) 𝓕 P X)
    (hs : ∀ t ω, ∀ b b' : TangentSpace I (X ω t) →L[ℝ] TangentSpace I (X ω t) →L[ℝ] ℝ, (∀ u v, b' u v = b v u) → c (X ω t) b' = c (X ω t) b) :
    IsRateMartingaleProblemSolution D 𝓕 P (fun t ω ↦ X ω t) (fun t ω ↦ a (X ω t)) fun t ω ↦ c (X ω t) := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace S := Kallenberg.Internal.Measure.polishSpace_of_locallyCompact S
  have hint (f : C^∞⟮I, S; ℝ⟯) : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun r ↦ DenseJets.op D a c f (X ω r)) (Set.Ioc 0 t) lebesgueNNReal :=
    h.2.1.mono fun ω hω t ↦ integrableOn_op hω.1 f t
  have hfp (f : C^∞⟮I, S; ℝ⟯) : IsStronglyProgressive 𝓕 fun t ω ↦ f (X ω t) :=
    isStronglyProgressive_comp h.1 f.contMDiff.continuous.measurable
  have hM (f : C^∞⟮I, S; ℝ⟯) : IsContinuousLocalMartingale 𝓕 P fun t ω ↦
      f (X ω t) - ∫ s in Set.Ioc 0 t, DenseJets.op D a c f (X ω s) ∂lebesgueNNReal := by
    constructor
    · convert isLocalMartingale_add_initial (isLocalMartingale_of_runs h𝓕 h f) ((hfp f).stronglyAdapted 0) using 1
      funext t ω
      simp only [testProc]
      ring
    · filter_upwards [hint f] with ω hω
      exact (f.contMDiff.continuous.comp (X ω).continuous).sub (continuous_integral_Ioc hω)
  refine ⟨⟨.of_forall fun ω ↦ (X ω).continuous, fun f ↦ ⟨_, _, RateProblem.decomposition
    (fun t ↦ ((hfp f).stronglyAdapted t).measurable) (isStronglyProgressive_comp h.1 (measurable_op ha hc f)) (hint f) (hM f)⟩⟩,
    hs, fun f ↦ isStronglyProgressive_comp h.1 (ha f), fun b ↦ isStronglyProgressive_comp h.1 (hc b), fun f ↦ ?_, fun b ↦ ?_, hM⟩
  · filter_upwards [h.2.1] with ω hω t
    exact hasFiniteIntegral_iff_enorm.1 (integrableOn_rates hω.1 f 0 t).1.2
  · filter_upwards [h.2.1] with ω hω t
    exact hasFiniteIntegral_iff_enorm.1 (integrableOn_rates hω.1 0 b t).2.2

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A continuous solution of the local martingale problem with the rates `a(X)` and `c(X)` solves
the problem with countably many tests. -/
private lemma runs_of_isRateMartingaleProblemSolution
    (h : IsRateMartingaleProblemSolution D 𝓕 P (fun t ω ↦ X ω t) (fun t ω ↦ a (X ω t)) fun t ω ↦ c (X ω t)) :
    IsRuns (spec D a c ha hc) 𝓕 P X := by
  have hgood : ∀ᵐ ω ∂P, X ω ∈ (spec D a c ha hc).good := by
    filter_upwards [ae_all_iff.2 fun i ↦ h.lintegral_drift_lt_top (tests D a c i),
      ae_all_iff.2 fun i ↦ h.lintegral_diffusion_lt_top (forms D a c i)] with ω h1 h2
    refine mem_good_iff.2 fun i t ↦ ?_
    have h3 := integrableOn_of_lintegral_lt_top ((ha (tests D a c i)).comp (X ω).continuous.measurable) (h1 i t)
    have h4 := integrableOn_of_lintegral_lt_top ((hc (forms D a c i)).comp (X ω).continuous.measurable) (h2 i t)
    exact h3.abs.add h4.abs
  have hok : ∀ᵐ ω ∂P, IsOK (spec D a c ha hc) (X ω) := hgood.mono fun ω hω ↦ ⟨hω, fun i t ↦ integrableOn_op hω _ t⟩
  refine ⟨IsManifoldSemimartingale_adapted h.isManifoldSemimartingale, hok, fun i ↦ ⟨?_, hok.mono fun ω hω ↦ continuous_val hω i⟩⟩
  convert Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.sub_initial
    (h.isContinuousLocalMartingale (tests D a c i)).toIsLocalMartingale using 1
  funext t ω
  have h0 : ∫ s in Set.Ioc (0 : ℝ≥0) 0, (1 / 2 * c (X ω s) (D.hessian (tests D a c i) (X ω s)) +
      mvfderiv I (tests D a c i) (X ω s) (a (X ω s))) ∂lebesgueNNReal = 0 := by simp
  rw [h0, sub_zero, sub_right_comm]
  rfl

end Process

/-- The local martingale problem with countably many tests `spec D a c ha hc` is equivalent to the
local martingale problem with the autonomous rates `a(X)` and `c(X)`, for continuous random paths on
any filtered probability space, if the tensors `c(X)` are symmetric. Its admissible paths are stable
by translation in time, and its test functions have compact support. -/
theorem characterize (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (ha : IsMeasurableVectorField I a) (hc : IsMeasurableTensorField I c) :
    let d := spec D a c ha hc
    (∀ p ∈ d.good, ∀ t : ℝ≥0, (⟨fun s ↦ p (s + t), by fun_prop⟩ : C(ℝ≥0, S)) ∈ d.good) ∧ (∀ i, HasCompactSupport (d.f i)) ∧
      ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous],
        𝓕.IsCompleteFor P → ∀ X : Ω → C(ℝ≥0, S),
          (∀ t ω (b b' : TangentSpace I (X ω t) →L[ℝ] TangentSpace I (X ω t) →L[ℝ] ℝ), (∀ u v, b' u v = b v u) → c (X ω t) b' = c (X ω t) b) →
            (IsRuns d 𝓕 P X ↔
              IsRateMartingaleProblemSolution D 𝓕 P (fun t ω ↦ X ω t) (fun t ω ↦ a (X ω t)) (fun t ω ↦ c (X ω t))) := by
  intro d
  refine ⟨fun p hp t ↦ shift_mem_good hp t, fun i ↦ hasCompactSupport_tests D a c i, ?_⟩
  intro Ω m P _ 𝓕 _ h𝓕 X hs
  exact ⟨fun h ↦ isRateMartingaleProblemSolution_of_runs h𝓕 h hs, runs_of_isRateMartingaleProblemSolution⟩

end Manifolds

end Kallenberg.Internal.StochasticGeometry.TestClosure
