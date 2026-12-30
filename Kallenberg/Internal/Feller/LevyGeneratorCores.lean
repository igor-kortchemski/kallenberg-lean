/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.LevyOperator
public import Kallenberg.Internal.Feller.LevyGeneratorFormula
public import Kallenberg.Internal.Feller.LevySemigroup
public import Kallenberg.Internal.Feller.SmoothFunctionSpaceChecks
public import Kallenberg.Internal.Feller.LocalOperatorChecks
public import Kallenberg.Internal.Feller.GeneratorCores
public import Kallenberg.Internal.Feller.OperatorCoreChecks
public import Kallenberg.Internal.Feller.LevyProcessChecks
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Auxiliary results ([kallenberg2021], 17.10 (ii): the two cores)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Levy`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Bornology
open scoped ENNReal NNReal Topology ZeroAtInfty ContDiff UniformConvergence

namespace Kallenberg.Internal.Feller

private lemma integrable_of_bound_enorm {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → E} [TopologicalSpace E] [ContinuousENorm E]
    (C : ℝ≥0∞) (hf_meas : AEStronglyMeasurable f μ) (hfC : ∀ᵐ a ∂μ, ‖f a‖ₑ ≤ C) (hC : C ≠ ⊤) :
    Integrable f μ :=
  ⟨hf_meas, HasFiniteIntegral.of_bounded_enorm hC hfC⟩

private theorem hasFDerivAt_integral_add_of_bounded {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {μ : Measure E} [IsFiniteMeasure μ] {g : E → F} {x : E} {C M : ℝ}
    (hg : ContDiff ℝ 1 g) (hM : ∀ z, ‖g z‖ ≤ M) (hC : ∀ z, ‖fderiv ℝ g z‖ ≤ C) :
    HasFDerivAt (fun z => ∫ y, g (z + y) ∂μ)
      (∫ y, fderiv ℝ g (x + y) ∂μ) x := by
  have hg_cont : Continuous g := hg.continuous
  have hdg_cont : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hF_meas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (fun y => g (z + y)) μ :=
    Eventually.of_forall fun z =>
      (hg_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have hF_int : Integrable (fun y => g (x + y)) μ :=
    integrable_of_bound_enorm (C := ENNReal.ofReal M)
      ((hg_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      (ae_of_all _ fun y => by
        simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hM (x + y)))
      (by simp)
  have hF'_meas : AEStronglyMeasurable (fun y => fderiv ℝ g (x + y)) μ :=
    (hdg_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂μ, ∀ z ∈ (Set.univ : Set E), ‖fderiv ℝ g (z + y)‖ ≤ C :=
    ae_of_all _ fun y z _ => hC (z + y)
  have hbound_int : Integrable (fun _ : E => C) μ := integrable_const C
  have h_diff : ∀ᵐ y ∂μ, ∀ z ∈ (Set.univ : Set E),
      HasFDerivAt (fun w => g (w + y)) (fderiv ℝ g (z + y)) z := by
    refine ae_of_all _ fun y z _ => ?_
    have h1 : HasFDerivAt (fun w : E => w + y) (ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).add_const y
    have h2 : HasFDerivAt g (fderiv ℝ g (z + y)) (z + y) :=
      (hg.differentiable_one (z + y)).hasFDerivAt
    simpa [Function.comp_def] using h2.comp z h1
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff

/-- Differentiation under the integral sign for a smooth function with bounded derivatives:
if `f : E → ℝ` is smooth with all its iterated derivatives bounded, then for any finite measure
`μ` on `E`, `x ↦ ∫ y, f (x + y) ∂μ` is smooth, and its `n`-th iterated derivative at `x` is
`∫ y, iteratedFDeriv ℝ n f (x + y) ∂μ`. -/
theorem iteratedFDeriv_integral_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f)
    (hbd : ∀ n : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
    ContDiff ℝ ∞ (fun x => ∫ y, f (x + y) ∂μ) ∧
      ∀ (n : ℕ) (x : E), iteratedFDeriv ℝ n (fun x => ∫ y, f (x + y) ∂μ) x =
        ∫ y, iteratedFDeriv ℝ n f (x + y) ∂μ := by
  let H : E → ℝ := fun x => ∫ y, f (x + y) ∂μ
  let I : (n : ℕ) → E → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ :=
    fun n x => ∫ y, iteratedFDeriv ℝ n f (x + y) ∂μ
  have hcont_iter (n : ℕ) : Continuous (fun x => iteratedFDeriv ℝ n f x) :=
    hf.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)
  have hiter_diff (n : ℕ) : ContDiff ℝ 1 (iteratedFDeriv ℝ n f) :=
    hf.iteratedFDeriv_right (m := 1) (i := n) (by simp)
  have hI_integrable (n : ℕ) (x : E) :
      Integrable (fun y => iteratedFDeriv ℝ n f (x + y)) μ := by
    obtain ⟨C, hC⟩ := hbd n
    refine integrable_of_bound_enorm (C := ENNReal.ofReal C)
      ((hcont_iter n).comp (continuous_const.add continuous_id)).aestronglyMeasurable ?_ (by simp)
    filter_upwards with y
    simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal (hC (x + y))
  have hcont_fderiv_iter (n : ℕ) :
      Continuous (fun z => fderiv ℝ (iteratedFDeriv ℝ n f) z) := by
    have h := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).continuous.comp
      (hcont_iter (n + 1))
    convert h using 1
    funext z
    rw [fderiv_iteratedFDeriv]
  have hJ_integrable (n : ℕ) (x : E) :
      Integrable (fun y => fderiv ℝ (iteratedFDeriv ℝ n f) (x + y)) μ := by
    obtain ⟨C, hC⟩ := hbd (n + 1)
    refine integrable_of_bound_enorm (C := ENNReal.ofReal C)
      ((hcont_fderiv_iter n).comp (continuous_const.add continuous_id)).aestronglyMeasurable ?_ (by simp)
    filter_upwards with y
    simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal (by
      rw [norm_fderiv_iteratedFDeriv]
      exact hC (x + y))
  have hI_deriv (n : ℕ) (x : E) :
      HasFDerivAt (I n) (∫ y, fderiv ℝ (iteratedFDeriv ℝ n f) (x + y) ∂μ) x := by
    obtain ⟨Cn, hCn⟩ := hbd n
    obtain ⟨C, hC⟩ := hbd (n + 1)
    exact hasFDerivAt_integral_add_of_bounded (g := iteratedFDeriv ℝ n f) (x := x)
      (C := C) (M := Cn) (hiter_diff n) hCn (fun z => by
        rw [norm_fderiv_iteratedFDeriv]
        exact hC z)
  have heq_zero : ∀ x, iteratedFDeriv ℝ 0 H x = I 0 x := by
    intro x
    ext m
    rw [ContinuousMultilinearMap.integral_apply (hI_integrable 0 x) m]
    simp [H]
  have heq (n : ℕ) : ∀ x, iteratedFDeriv ℝ n H x = I n x := by
    induction n with
    | zero => exact heq_zero
    | succ n ih =>
      intro x
      have hderiv : HasFDerivAt (iteratedFDeriv ℝ n H)
          (∫ y, fderiv ℝ (iteratedFDeriv ℝ n f) (x + y) ∂μ) x :=
        (hI_deriv n x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ih z)
      have hCLM_int := hJ_integrable n x
      ext m
      have hCM_int : Integrable
          (fun y => fderiv ℝ (iteratedFDeriv ℝ n f) (x + y) (m 0)) μ := by
        obtain ⟨C, hC⟩ := hbd (n + 1)
        refine integrable_of_bound_enorm (C := ENNReal.ofReal (C * ‖m 0‖)) ?_ ?_ (by simp)
        · exact (((hcont_fderiv_iter n).comp (continuous_const.add continuous_id)).clm_apply
            continuous_const).aestronglyMeasurable
        · filter_upwards with y
          have hle : ‖fderiv ℝ (iteratedFDeriv ℝ n f) (x + y) (m 0)‖ ≤ C * ‖m 0‖ := by
            calc
              ‖fderiv ℝ (iteratedFDeriv ℝ n f) (x + y) (m 0)‖
                  ≤ ‖fderiv ℝ (iteratedFDeriv ℝ n f) (x + y)‖ * ‖m 0‖ :=
                    ContinuousLinearMap.le_opNorm _ _
              _ = ‖iteratedFDeriv ℝ (n + 1) f (x + y)‖ * ‖m 0‖ := by
                    rw [norm_fderiv_iteratedFDeriv]
              _ ≤ C * ‖m 0‖ := by
                    gcongr
                    exact hC (x + y)
          simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal hle
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hderiv.fderiv]
      rw [continuousMultilinearCurryLeftEquiv_symm_apply]
      rw [ContinuousLinearMap.integral_apply hCLM_int (m 0)]
      rw [ContinuousMultilinearMap.integral_apply hCM_int (Fin.tail m)]
      rw [ContinuousMultilinearMap.integral_apply (hI_integrable (n + 1) x) m]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (x := x + y) (n := n) (m := m)).symm
  have hdiff : ∀ m : ℕ, Differentiable ℝ (fun x => iteratedFDeriv ℝ m H x) := by
    intro m x
    have h := (hI_deriv m x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => heq m z)
    exact h.differentiableAt
  exact ⟨contDiff_of_differentiable_iteratedFDeriv (fun m _ => hdiff m), heq⟩

section LevyCore

variable {d : ℕ}

/-- [kallenberg2021], Theorem 17.10 (ii): the space `C₀^∞` is a core for the generator of the
semigroup `T_t f (x) = E f(x + X_t)` of a Lévy process `X` in `ℝᵈ`. -/
theorem IsLevyProcess_hasCore_smoothSubmodule {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {U : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    (hX : IsLevyProcess X P) (hU : ∀ t f x, U t f x = ∫ a, f (x + X t a) ∂P) :
    (semigroupGenerator U).HasCore
      (ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let D : Submodule ℝ C₀(E, ℝ) := ZeroAtInftyContinuousMap.smoothSubmodule E
  have hcg : (cocompact E).IsCountablyGenerated := isCountablyGenerated_cocompact E
  obtain ⟨V, hV, hFeller, _⟩ := IsLevyProcess_exists_isFellerSemigroup hX
  have hUV : U = V := by
    funext t
    ext f x
    rw [hU, hV]
  rw [← hUV] at hFeller
  have hP : IsProbabilityMeasure P := (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).1
  have hAe : ∀ t, AEMeasurable (X t) P :=
    (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).2
  have hD : D ≤ (semigroupGenerator U).domain := by
    intro f hf
    obtain ⟨T, hT, _⟩ := IsLevyProcess_existsUnique_hasCharacteristics hX
    exact (IsLevyProcess_semigroupGenerator_eq_levyOperator hX hT hU hf).choose
  have hdense : Dense (D : Set C₀(E, ℝ)) :=
    smoothSubmodule_dense_and_hasCompactSupport_mem.1
  refine hasCore_semigroupGenerator_of_dense_of_invariant hFeller hD hdense ?_
  intro t f hf
  have hf_smooth : ContDiff ℝ ∞ (f : E → ℝ) := hf.1
  have hf_bd : ∀ n : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C :=
    bounded_iteratedFDeriv_of_mem_smoothSubmodule hf
  let μ : Measure E := P.map (X t)
  have hμ : IsFiniteMeasure μ := inferInstance
  let H : E → ℝ := fun x => ∫ y, f (x + y) ∂μ
  have hH_smooth : ContDiff ℝ ∞ H := (iteratedFDeriv_integral_add hf_smooth hf_bd).1
  have hH_deriv : ∀ (n : ℕ) (x : E), iteratedFDeriv ℝ n H x =
      ∫ y, iteratedFDeriv ℝ n f (x + y) ∂μ := (iteratedFDeriv_integral_add hf_smooth hf_bd).2
  have hUf_eq : ((U t f : C₀(E, ℝ)) : E → ℝ) = H := by
    funext x
    rw [hU]
    have hmeas : AEStronglyMeasurable (fun y : E => f (x + y)) μ :=
      (hf_smooth.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    exact (integral_map (hAe t) hmeas).symm
  refine ⟨?_, ?_⟩
  · show ContDiff ℝ ∞ ((U t f : C₀(E, ℝ)) : E → ℝ)
    rw [hUf_eq]
    exact hH_smooth
  · intro n
    rw [hUf_eq]
    have hfun : iteratedFDeriv ℝ n H =
        fun x => ∫ y, iteratedFDeriv ℝ n f (x + y) ∂μ := funext (hH_deriv n)
    rw [hfun]
    obtain ⟨C, hC⟩ := hf_bd n
    have hlim : Tendsto (fun x : E => ∫ y, iteratedFDeriv ℝ n f (x + y) ∂μ)
        (cocompact E) (𝓝 (∫ _ : E, (0 : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (μ := μ)
        (F := fun x y => iteratedFDeriv ℝ n f (x + y))
        (f := fun _ => 0) (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
      · exact Eventually.of_forall fun x =>
          ((hf_smooth.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).comp
            (continuous_const.add continuous_id)).aestronglyMeasurable
      · exact Eventually.of_forall fun x => ae_of_all _ fun y => hC (x + y)
      · exact ae_of_all _ fun y =>
          (hf.2 n).comp (tendsto_add_right_cocompact y)
    simpa using hlim

/-- Smooth compactly supported cutoffs approximate a function `f ∈ C₀^∞` in `C₀` norm, and their
Lévy operators converge to the Lévy operator of `f` in `C₀` norm. -/
private lemma exists_tendsto_smoothCompactSupport {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {U : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    (hX : IsLevyProcess X P) {T : LevyTriple d}
    (hT : HasCharacteristics (P.map (X 1)) T)
    (hU : ∀ t f x, U t f x = ∫ a, f (x + X t a) ∂P)
    {f : C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    (hf : f ∈ ZeroAtInftyContinuousMap.smoothSubmodule (EuclideanSpace ℝ (Fin d)))
    (hdomf : f ∈ (semigroupGenerator U).domain) :
    ∃ g : ℕ → C₀(EuclideanSpace ℝ (Fin d), ℝ),
      (∀ n, g n ∈ smoothCompactSupport (EuclideanSpace ℝ (Fin d))) ∧
      ∃ (hdomg : ∀ n, g n ∈ (semigroupGenerator U).domain),
        Tendsto g atTop (𝓝 f) ∧
        Tendsto (fun n => semigroupGenerator U ⟨g n, hdomg n⟩) atTop
          (𝓝 (semigroupGenerator U ⟨f, hdomf⟩)) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨χ, hχ, hcomp, hχ0, hχ1, V, hVopen, hball, hχV⟩ :=
    exists_smooth_cutoff (isCompact_closedBall (0 : E) 1)
  let g : ℕ → C₀(E, ℝ) := fun n =>
    { toContinuousMap :=
        ⟨fun y => χ ((n + 1 : ℝ)⁻¹ • y) * f y,
          ((hχ.comp (by fun_prop)).mul hf.1).continuous⟩
      zero_at_infty' := ((hcomp.comp_smul (inv_ne_zero (by positivity))).mul_right).is_zero_at_infty }
  have hg_smooth (n : ℕ) : ContDiff ℝ ∞ (g n) := (hχ.comp (by fun_prop)).mul hf.1
  have hg_comp (n : ℕ) : HasCompactSupport (g n) :=
    (hcomp.comp_smul (inv_ne_zero (by positivity))).mul_right
  have hg_mem (n : ℕ) : g n ∈ smoothCompactSupport E := ⟨hg_smooth n, hg_comp n⟩
  have hgD (n : ℕ) : g n ∈ ZeroAtInftyContinuousMap.smoothSubmodule E :=
    smoothSubmodule_dense_and_hasCompactSupport_mem.2 (g n) (hg_smooth n) (hg_comp n)
  have hdomg (n : ℕ) : g n ∈ (semigroupGenerator U).domain :=
    (IsLevyProcess_semigroupGenerator_eq_levyOperator hX hT hU (hgD n)).choose
  have hgnA (n : ℕ) : ∀ x, semigroupGenerator U ⟨g n, hdomg n⟩ x =
      T.levyOperator (g n) x :=
    fun x => (IsLevyProcess_semigroupGenerator_eq_levyOperator hX hT hU (hgD n)).choose_spec x |>.2
  have hfA : ∀ x, semigroupGenerator U ⟨f, hdomf⟩ x = T.levyOperator f x :=
    fun x => (IsLevyProcess_semigroupGenerator_eq_levyOperator hX hT hU hf).choose_spec x |>.2
  have hB : TendstoUniformly (fun n x => T.levyOperator (g n) x)
      (fun x => T.levyOperator f x) atTop :=
    tendstoUniformly_levyOperator_cutoff hf hχ hcomp hχ0 hχ1 hVopen hball hχV T
  have hg_lim : Tendsto g atTop (𝓝 f) :=
    ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly.mpr
      (tendstoUniformly_cutoff hf hχ hcomp hχ0 hχ1 hVopen hball hχV)
  have hAg : Tendsto (fun n => semigroupGenerator U ⟨g n, hdomg n⟩) atTop
      (𝓝 (semigroupGenerator U ⟨f, hdomf⟩)) := by
    rw [ZeroAtInftyContinuousMap.tendsto_iff_tendstoUniformly]
    convert hB using 1
    · funext n x
      exact hgnA n x
    · funext x
      exact hfA x
  exact ⟨g, hg_mem, hdomg, hg_lim, hAg⟩

/-- A supplement to [kallenberg2021], Theorem 17.10 (ii): the smaller space `Ĉ^∞` of all smooth
functions with compact support is also a core for the generator of the semigroup of a Lévy process
in `ℝᵈ`. -/
theorem IsLevyProcess_hasCore_smoothCompactSupport {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {U : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ)}
    (hX : IsLevyProcess X P) (hU : ∀ t f x, U t f x = ∫ a, f (x + X t a) ∂P) :
    (semigroupGenerator U).HasCore (smoothCompactSupport (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let D := ZeroAtInftyContinuousMap.smoothSubmodule E
  let D' := smoothCompactSupport E
  let A := semigroupGenerator U
  obtain ⟨V, hV, hFeller, _⟩ := IsLevyProcess_exists_isFellerSemigroup hX
  have hUV : U = V := by
    funext t
    ext f x
    rw [hU, hV]
  rw [← hUV] at hFeller
  have hcoreD : A.HasCore D := IsLevyProcess_hasCore_smoothSubmodule hX hU
  have hD'_le_D : D' ≤ D := by
    intro f hf
    exact smoothSubmodule_dense_and_hasCompactSupport_mem.2 f hf.1 hf.2
  have hD'_le_dom : D' ≤ A.domain := le_trans hD'_le_D hcoreD.le_domain
  have hAclosed : A.IsClosed := isClosed_semigroupGenerator hFeller
  have hD_graph : (A.domRestrict D).graph.topologicalClosure = A.graph :=
    (List.TFAE.out (hasCore_tfae hAclosed hcoreD.le_domain) 1 2 rfl rfl).mp hcoreD
  have hD'_graph : (A.domRestrict D').graph.topologicalClosure = A.graph := by
    apply le_antisymm
    · exact Submodule.topologicalClosure_minimal (A.domRestrict D').graph
        (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le) hAclosed
    · rw [← hD_graph]
      refine Submodule.topologicalClosure_minimal (A.domRestrict D).graph ?_
        (Submodule.isClosed_topologicalClosure _)
      intro p hp
      rcases p with ⟨f, k⟩
      rw [mem_graph_domRestrict_iff] at hp
      obtain ⟨hfD, hpA⟩ := hp
      rw [LinearPMap.mem_graph_iff] at hpA
      obtain ⟨x, hx1, hx2⟩ := hpA
      dsimp only at hx1 hx2
      rw [← hx1] at hfD ⊢
      rw [← hx2]
      obtain ⟨T, hT, _⟩ := IsLevyProcess_existsUnique_hasCharacteristics hX
      obtain ⟨g, hg_mem, hdomg, hg_lim, hAg⟩ :=
        exists_tendsto_smoothCompactSupport hX hT hU hfD x.2
      have hseq : ∀ n : ℕ, ((g n, A ⟨g n, hdomg n⟩) : C₀(E, ℝ) × C₀(E, ℝ)) ∈
          (A.domRestrict D').graph := by
        intro n
        rw [mem_graph_domRestrict_iff]
        refine ⟨hg_mem n, ?_⟩
        rw [LinearPMap.mem_graph_iff]
        exact ⟨⟨g n, hdomg n⟩, rfl, rfl⟩
      have hconv : Tendsto (fun n => ((g n, A ⟨g n, hdomg n⟩) : C₀(E, ℝ) × C₀(E, ℝ))) atTop
          (𝓝 ((x : C₀(E, ℝ)), A x)) := by
        rw [nhds_prod_eq]
        refine hg_lim.prodMk ?_
        exact hAg
      exact mem_closure_iff_seq_limit.mpr
        ⟨fun n => (g n, A ⟨g n, hdomg n⟩), hseq, hconv⟩
  exact (List.TFAE.out (hasCore_tfae hAclosed hD'_le_dom) 1 2 rfl rfl).mpr hD'_graph

end LevyCore

end Kallenberg.Internal.Feller
