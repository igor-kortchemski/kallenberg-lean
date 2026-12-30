/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.Semimartingales.SiteKernel
-- `import all` for the private `measurableSet_valid`, `valid`, `valid_iff`
import all Kallenberg.Internal.Semimartingales.SiteKernel
public import Kallenberg.Internal.Semimartingales.GaussianPaths
public import Kallenberg.Internal.Semimartingales.MatrixRoot
public import Kallenberg.Internal.Semimartingales.AtomLevels
public import Kallenberg.Internal.Semimartingales.PastFields
public import Kallenberg.Internal.Semimartingales.Pullback
public import Kallenberg.Internal.Semimartingales.DirectedCounts
-- `import all` for the private `node_stronglyAdapted_stoppedProcess_of_rightContinuous`
import all Kallenberg.Internal.Compensator.DualPredictable
import Kallenberg.Internal.StochasticIntegrators.IntegratorIncreasingProcesses
public import Kallenberg.Internal.Semimartingales.JumpWindows
public import Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
-- `import all` for the private `measurePreserving_completion`, `setIntegral_condExp_of_forall_gt`
import all Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
import Kallenberg.Internal.BrownianCalculus.StandardExtensionProperties
import Kallenberg.Internal.BrownianCalculus.Completion
import Kallenberg.Internal.Martingale.ContinuousTime
import Kallenberg.Internal.Brownian.FutureIncrements
import Kallenberg.Compensator.PredictableCriteria
import Kallenberg.PointProcesses.IndependentIncrements
import Kallenberg.Internal.LevyProcesses.SigmaFields
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Auxiliary results: Completed extension with causal past

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialConstruction`: an
extension of a filtered space that carries, conditionally on the local characteristics `(ν, C, A)`,
a Gaussian process with the covariance `C` and an extended Poisson process with the intensity `ν`. A
process on the product space is a martingale as soon as its sections are martingales for the
conditional law of the noise, so all the martingale properties are proved for deterministic
characteristics. -/

@[expose] public section

attribute [local instance] Kallenberg.Internal.Semimartingales.GaussianPaths.gaussianPathsMarkov Kallenberg.Internal.Semimartingales.SiteKernel.siteKernelMarkov

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales.NoiseSpace

/-! ### Martingales on a product space, from their sections -/

section Sections

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α} [IsProbabilityMeasure μ]
  {κ : Kernel α β} [IsMarkovKernel κ] {𝓚 : Filtration ℝ≥0 mβ} {𝓡 : Filtration ℝ≥0 (mα.prod mβ)}

/-- A process whose sections are martingales for the conditional laws is a martingale, for every
filtration that knows at most the first coordinate and the past of the second one. -/
private lemma martingale_of_sections (h𝓡 : ∀ t, 𝓡 t ≤ mα.prod (𝓚 t)) {Z : ℝ≥0 → α × β → ℝ} (had : StronglyAdapted 𝓡 Z)
    (hf : ∀ a, Martingale (fun t b ↦ Z t (a, b)) 𝓚 (κ a))
    (hb : ∀ t, ∃ g : α → ℝ, Integrable g μ ∧ ∀ a, ∫ b, ‖Z t (a, b)‖ ∂κ a ≤ g a) : Martingale Z 𝓡 (μ ⊗ₘ κ) := by
  have hm (t : ℝ≥0) : StronglyMeasurable (Z t) := (had t).mono (𝓡.le t)
  have hint (t : ℝ≥0) : Integrable (Z t) (μ ⊗ₘ κ) := by
    obtain ⟨g, hg, hgb⟩ := hb t
    refine (Measure.integrable_compProd_iff (hm t).aestronglyMeasurable).2 ⟨ae_of_all _ fun a ↦ (hf a).integrable t, ?_⟩
    refine hg.mono' (hm t).norm.integral_kernel_prod_right'.aestronglyMeasurable (ae_of_all _ fun a ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact hgb a
  refine ⟨had, fun s t hst ↦ (ae_eq_condExp_of_forall_setIntegral_eq (𝓡.le s) (hint t) (fun _ _ _ ↦ (hint s).integrableOn)
    (fun B hB _ ↦ ?_) (had s).aestronglyMeasurable).symm⟩
  have hBm : MeasurableSet B := 𝓡.le s B hB
  have key (r : ℝ≥0) : ∫ x in B, Z r x ∂(μ ⊗ₘ κ) = ∫ a, ∫ b in Prod.mk a ⁻¹' B, Z r (a, b) ∂κ a ∂μ := by
    rw [← integral_indicator hBm, Measure.integral_compProd ((hint r).indicator hBm)]
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    dsimp only
    rw [← integral_indicator (measurable_prodMk_left hBm)]
    rfl
  rw [key, key]
  refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
  exact (hf a).setIntegral_eq hst (@measurable_prodMk_left α β mα (𝓚 s) a B (h𝓡 s B hB))

/-- A martingale stopped at a deterministic time is a martingale. -/
private lemma martingale_stop_const {P : Measure β} [IsProbabilityMeasure P] {M : ℝ≥0 → β → ℝ} (hM : Martingale M 𝓚 P) (r : WithTop ℝ≥0) :
    Martingale (fun (t : ℝ≥0) b ↦ M (min (t : WithTop ℝ≥0) r).untopA b) 𝓚 P := by
  induction r using WithTop.recTopCoe with
  | top => simpa only [Kallenberg.Internal.StochasticCalculus.untopA_min_top] using hM
  | coe r =>
    simp only [Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
    refine ⟨fun t ↦ (hM.stronglyAdapted _).mono (𝓚.mono (min_le_left _ _)), fun s t hst ↦ ?_⟩
    dsimp only
    rcases le_total s r with h | h
    · rw [min_eq_left h]
      exact hM.2 s (min t r) (le_min hst h)
    · rw [min_eq_right h, min_eq_right (h.trans hst)]
      exact (condExp_of_stronglyMeasurable (𝓚.le s) ((hM.stronglyAdapted r).mono (𝓚.mono h)) (hM.integrable r)).eventuallyEq

/-- A right-continuous martingale is a martingale for the augmented filtration, on the completed
space. -/
private lemma martingale_augmentation {P : Measure β} [IsProbabilityMeasure P] {M : ℝ≥0 → β → ℝ} (hM : Martingale M 𝓚 P)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) :
    Martingale (m0 := (inferInstance : MeasurableSpace (NullMeasurableSpace β P))) M (𝓚.augmentation P) P.completion := by
  have h1 := Kallenberg.Internal.Martingale.submartingale_augmentation hM.submartingale hrc
  have h2 := Kallenberg.Internal.Martingale.submartingale_augmentation hM.neg.submartingale (hrc.mono fun _ hω ↦ hω.neg)
  exact martingale_iff.2 ⟨h2.neg.congr h1.1 fun t ↦ .of_forall fun ω ↦ neg_neg (M t ω), h1⟩

/-- For a complete filtration, measurability is not changed on a null set. -/
private lemma stronglyMeasurable_of_ae_eq {P : Measure β} (hc : 𝓚.IsCompleteFor P) {f g : β → ℝ} {t : ℝ≥0}
    (hf : StronglyMeasurable[𝓚 t] f) (h : g =ᵐ[P] f) : StronglyMeasurable[𝓚 t] g := by
  refine Measurable.stronglyMeasurable fun B hB ↦ ?_
  have h1 : MeasurableSet[𝓚 t] {ω | g ω ≠ f ω} := hc.measurableSet_of_null t _ (ae_iff.1 h)
  have h2 : MeasurableSet[𝓚 t] (g ⁻¹' B ∩ {ω | g ω ≠ f ω}) :=
    hc.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right (ae_iff.1 h))
  have h3 : g ⁻¹' B = (f ⁻¹' B \ {ω | g ω ≠ f ω}) ∪ (g ⁻¹' B ∩ {ω | g ω ≠ f ω}) := by
    ext ω
    by_cases hω : g ω = f ω <;> simp [hω]
  rw [h3]
  exact ((hf.measurable hB).diff h1).union h2

/-- For a complete filtration, a process that is indistinguishable from a local martingale is a
local martingale. -/
private lemma isLocalMartingale_of_ae_eq {P : Measure β} (hc : 𝓚.IsCompleteFor P) {M N : ℝ≥0 → β → ℝ} (hM : IsLocalMartingale 𝓚 P M)
    (h : ∀ᵐ ω ∂P, ∀ t, N t ω = M t ω) : IsLocalMartingale 𝓚 P N := by
  obtain ⟨τ, hτ, hmart⟩ := hM.exists_localizing
  refine ⟨fun t ↦ stronglyMeasurable_of_ae_eq hc (hM.stronglyAdapted t) (h.mono fun ω hω ↦ hω t), τ, hτ, fun n ↦ ?_⟩
  have e (t : ℝ≥0) : (fun ω ↦ stoppedProcess N (τ n) t ω - N 0 ω) =ᵐ[P] fun ω ↦ stoppedProcess M (τ n) t ω - M 0 ω := by
    filter_upwards [h] with ω hω
    simp only [stoppedProcess, hω]
  exact ⟨fun t ↦ stronglyMeasurable_of_ae_eq hc ((hmart n).stronglyAdapted t) (e t), fun s t hst ↦
    (condExp_congr_ae (e t)).trans (((hmart n).2 s t hst).trans (e s).symm)⟩

variable {𝓕 : Filtration ℝ≥0 mα}

/-- A process on the product space whose sections are martingales is a local martingale for the
augmented filtration, if it is localized by optional times that depend on the first coordinate only.
-/
private lemma isLocalMartingale_of_sections (h𝓡 : ∀ t, 𝓡 t ≤ mα.prod (𝓚 t)) (h𝓕 : ∀ t, (𝓕 t).comap Prod.fst ≤ 𝓡 t) {M : ℝ≥0 → α × β → ℝ}
    (had : Adapted 𝓡 M) (hrc : ∀ x, IsRightContinuous fun t ↦ M t x) (hz : ∀ᵐ x ∂(μ ⊗ₘ κ), M 0 x = 0)
    (hf : ∀ a, Martingale (fun t b ↦ M t (a, b)) 𝓚 (κ a)) {τ : ℕ → α → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ μ)
    (hb : ∀ n (t : ℝ≥0), ∃ g : α → ℝ, Integrable g μ ∧ ∀ a, ∫ b, ‖M (min (t : WithTop ℝ≥0) (τ n a)).untopA (a, b)‖ ∂κ a ≤ g a) :
    IsLocalMartingale (m := (inferInstance : MeasurableSpace (NullMeasurableSpace (α × β) (μ ⊗ₘ κ)))) (𝓡.augmentation (μ ⊗ₘ κ))
      (μ ⊗ₘ κ).completion M := by
  obtain ⟨⟨-, hcomp, hle⟩, -⟩ := Kallenberg.augmentation_isLeast 𝓡 (μ ⊗ₘ κ)
  have hfst : MeasurePreserving Prod.fst (μ ⊗ₘ κ) μ := ⟨measurable_fst, Measure.fst_compProd μ κ⟩
  have hst (n : ℕ) : IsStoppingTime 𝓡 fun x : α × β ↦ τ n x.1 := fun t ↦ h𝓕 t _ ⟨_, hτ.isStoppingTime n t, rfl⟩
  refine ⟨fun t ↦ (Measurable.mono (had t) (hle t) le_rfl).stronglyMeasurable, fun n x ↦ τ n x.1, ⟨⟨fun n t ↦ hle t _ (hst n t), ?_⟩, ?_⟩, fun n ↦ ?_⟩
  · exact hfst.quasiMeasurePreserving.ae hτ.tendsto_top
  · exact hfst.quasiMeasurePreserving.ae hτ.mono
  have h1 : Martingale (stoppedProcess M fun x ↦ τ n x.1) 𝓡 (μ ⊗ₘ κ) :=
    martingale_of_sections h𝓡 (Kallenberg.Internal.Compensator.node_stronglyAdapted_stoppedProcess_of_rightContinuous had hrc (hst n))
      (fun a ↦ martingale_stop_const (hf a) (τ n a)) (hb n)
  have h2 := martingale_augmentation h1 (ae_of_all _ fun x ↦ Kallenberg.Internal.StochasticCalculus.isRightContinuous_stoppedProcess (hrc x) _)
  have e (t : ℝ≥0) : (fun x ↦ stoppedProcess M (fun x ↦ τ n x.1) t x - M 0 x) =ᵐ[(μ ⊗ₘ κ).completion] stoppedProcess M (fun x ↦ τ n x.1) t := by
    have hz' : ∀ᵐ x ∂(μ ⊗ₘ κ).completion, M 0 x = 0 := hz
    filter_upwards [hz'] with x hx
    rw [hx, sub_zero]
    rfl
  exact ⟨fun t ↦ stronglyMeasurable_of_ae_eq hcomp (h2.stronglyAdapted t) (e t), fun s t hst ↦
    (condExp_congr_ae (e t)).trans ((h2.2 s t hst).trans (e s).symm)⟩

end Sections

variable {d : ℕ}

local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

/-! ### The Gaussian coordinate, for a deterministic clock -/

section Gaussian

/-- The matrix clocks for which the kernel `GaussianPaths.law` is characterized. -/
private structure IsClock (c : ℝ≥0 → Fin d → Fin d → ℝ) : Prop where
  zero : c 0 = 0
  continuous : Continuous c
  posSemidef : ∀ s t, s ≤ t → (Matrix.of (c t) - Matrix.of (c s)).PosSemidef

private lemma measurable_path (t : ℝ≥0) : Measurable fun w : C(ℝ≥0, 𝐄) ↦ w t := ContinuousMap.measurable_eval t

private lemma measurable_coord (i : Fin d) : Measurable fun x : 𝐄 ↦ x i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable

private lemma measurable_coord_continuous (i : Fin d) : Continuous fun x : 𝐄 ↦ x i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- The raw filtration of the continuous paths. -/
private noncomputable def pathFiltration (d : ℕ) : Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :=
  Filtration.induced (fun t w ↦ w t) measurable_path

private lemma measurable_pathFiltration {s t : ℝ≥0} (hst : s ≤ t) (i : Fin d) :
    Measurable[pathFiltration d t] fun w : C(ℝ≥0, 𝐄) ↦ w s i := by
  have h : Measurable[pathFiltration d t] fun w : C(ℝ≥0, 𝐄) ↦ w s :=
    (comap_measurable _).mono (le_iSup₂ (f := fun (r : ℝ≥0) (_ : r ≤ t) ↦ MeasurableSpace.comap (fun w : C(ℝ≥0, 𝐄) ↦ w r) inferInstance) s hst) le_rfl
  exact (measurable_coord i).comp h

variable {c : ℝ≥0 → Fin d → Fin d → ℝ}

private lemma memLp_coord (hc : IsClock c) (t : ℝ≥0) (i : Fin d) : MemLp (fun w : C(ℝ≥0, 𝐄) ↦ w t i) 2 (GaussianPaths.law d c) := by
  have h := (GaussianPaths.spec c hc.zero hc.continuous hc.posSemidef).1.isGaussianProcess.hasGaussianLaw_eval t
  exact (EuclideanSpace.proj (𝕜 := ℝ) i : 𝐄 →L[ℝ] ℝ).comp_memLp' h.memLp_two

private lemma integral_coord (hc : IsClock c) (t : ℝ≥0) (i : Fin d) : ∫ w : C(ℝ≥0, 𝐄), w t i ∂GaussianPaths.law d c = 0 := by
  have hs := (GaussianPaths.spec c hc.zero hc.continuous hc.posSemidef).1
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i : 𝐄 →L[ℝ] ℝ).integral_comp_comm (hs.isGaussianProcess.hasGaussianLaw_eval t).integrable
  refine h1.trans ?_
  rw [hs.integral_eq_zero t, map_zero]

private lemma integral_increment_mul (hc : IsClock c) {s t : ℝ≥0} (hst : s ≤ t) (i j : Fin d) :
    ∫ w : C(ℝ≥0, 𝐄), (w t i - w s i) * (w t j - w s j) ∂GaussianPaths.law d c = c t i j - c s i j := by
  have hl := (GaussianPaths.spec c hc.zero hc.continuous hc.posSemidef).2.1 s t hst
  have h1 := covariance_eval_multivariateGaussian (μ := (0 : 𝐄)) (hc.posSemidef s t hst) i j
  rw [← hl.map_eq, covariance_map (measurable_coord i).aestronglyMeasurable (measurable_coord j).aestronglyMeasurable hl.aemeasurable] at h1
  have hm (i : Fin d) : MemLp (fun w : C(ℝ≥0, 𝐄) ↦ w t i - w s i) 2 (GaussianPaths.law d c) := (memLp_coord hc t i).sub (memLp_coord hc s i)
  have hz (i : Fin d) : ∫ w : C(ℝ≥0, 𝐄), (w t i - w s i) ∂GaussianPaths.law d c = 0 := by
    rw [integral_sub ((memLp_coord hc t i).integrable one_le_two) ((memLp_coord hc s i).integrable one_le_two), integral_coord hc, integral_coord hc,
      sub_zero]
  have h2 := covariance_eq_sub (hm i) (hm j)
  rw [hz i, hz j, mul_zero, sub_zero] at h2
  exact h2.symm.trans h1

private lemma condExp_increment (hc : IsClock c) {s t : ℝ≥0} (hst : s ≤ t) {g : 𝐄 → ℝ} (hg : Measurable g) :
    (GaussianPaths.law d c)[fun w : C(ℝ≥0, 𝐄) ↦ g (w t - w s) | pathFiltration d s] =ᵐ[GaussianPaths.law d c]
      fun _ ↦ ∫ w : C(ℝ≥0, 𝐄), g (w t - w s) ∂GaussianPaths.law d c := by
  have hs := (GaussianPaths.spec c hc.zero hc.continuous hc.posSemidef).1
  have h := (Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le.1
    (Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced_of_hasIndepIncrements measurable_path hs.zero hs.hasIndepIncrements)).2 s t hst
  exact condExp_indep_eq ((measurable_path t).sub (measurable_path s)).comap_le ((pathFiltration d).le s)
    (hg.comp (comap_measurable _)).stronglyMeasurable h

private lemma martingale_of_condExp_sub {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓚 : Filtration ℝ≥0 m}
    {M : ℝ≥0 → Ω → ℝ} (had : StronglyAdapted 𝓚 M) (hint : ∀ t, Integrable (M t) P)
    (h : ∀ s t, s ≤ t → P[fun ω ↦ M t ω - M s ω | 𝓚 s] =ᵐ[P] 0) : Martingale M 𝓚 P := by
  refine ⟨had, fun s t hst ↦ ?_⟩
  have h1 := condExp_sub (hint t) (hint s) (𝓚 s)
  rw [condExp_of_stronglyMeasurable (𝓚.le s) (had s) (hint s)] at h1
  filter_upwards [h1, h s t hst] with ω h2 h3
  have h4 : (P[M t - M s | 𝓚 s]) ω = 0 := h3
  rw [h4] at h2
  exact (sub_eq_zero.1 h2.symm)

private lemma martingale_coord (hc : IsClock c) (i : Fin d) :
    Martingale (fun t (w : C(ℝ≥0, 𝐄)) ↦ w t i) (pathFiltration d) (GaussianPaths.law d c) := by
  refine martingale_of_condExp_sub (fun t ↦ (measurable_pathFiltration le_rfl i).stronglyMeasurable)
    (fun t ↦ (memLp_coord hc t i).integrable one_le_two) fun s t hst ↦ ?_
  refine (condExp_increment hc hst (measurable_coord i)).trans (ae_of_all _ fun _ ↦ ?_)
  change ∫ w : C(ℝ≥0, 𝐄), (w t i - w s i) ∂GaussianPaths.law d c = 0
  rw [integral_sub ((memLp_coord hc t i).integrable one_le_two) ((memLp_coord hc s i).integrable one_le_two), integral_coord hc, integral_coord hc,
    sub_zero]

private lemma martingale_coord_mul (hc : IsClock c) (i j : Fin d) :
    Martingale (fun t (w : C(ℝ≥0, 𝐄)) ↦ w t i * w t j - c t i j) (pathFiltration d) (GaussianPaths.law d c) := by
  have hm (t : ℝ≥0) (i : Fin d) := memLp_coord hc t i
  have hD (s t : ℝ≥0) (i : Fin d) : MemLp (fun w : C(ℝ≥0, 𝐄) ↦ w t i - w s i) 2 (GaussianPaths.law d c) := (hm t i).sub (hm s i)
  refine martingale_of_condExp_sub
    (fun t ↦ (((measurable_pathFiltration le_rfl i).mul (measurable_pathFiltration le_rfl j)).sub_const _).stronglyMeasurable)
    (fun t ↦ ((hm t i).integrable_mul (hm t j)).sub (integrable_const _)) fun s t hst ↦ ?_
  have hz (i : Fin d) : (GaussianPaths.law d c)[fun w : C(ℝ≥0, 𝐄) ↦ w t i - w s i | pathFiltration d s] =ᵐ[GaussianPaths.law d c] 0 := by
    refine (condExp_increment hc hst (measurable_coord i)).trans (ae_of_all _ fun _ ↦ ?_)
    change ∫ w : C(ℝ≥0, 𝐄), (w t i - w s i) ∂GaussianPaths.law d c = 0
    rw [integral_sub ((hm t i).integrable one_le_two) ((hm s i).integrable one_le_two), integral_coord hc, integral_coord hc, sub_zero]
  have h1 : (GaussianPaths.law d c)[fun w : C(ℝ≥0, 𝐄) ↦ (w t i - w s i) * (w t j - w s j) - (c t i j - c s i j) | pathFiltration d s]
      =ᵐ[GaussianPaths.law d c] 0 := by
    refine (condExp_increment hc hst (((measurable_coord i).mul (measurable_coord j)).sub_const (c t i j - c s i j))).trans (ae_of_all _ fun _ ↦ ?_)
    change ∫ w : C(ℝ≥0, 𝐄), ((w t i - w s i) * (w t j - w s j) - (c t i j - c s i j)) ∂GaussianPaths.law d c = 0
    have i0 : Integrable (fun w : C(ℝ≥0, 𝐄) ↦ (w t i - w s i) * (w t j - w s j)) (GaussianPaths.law d c) := (hD s t i).integrable_mul (hD s t j)
    rw [integral_sub i0 (integrable_const _), integral_increment_mul hc hst, integral_const, probReal_univ, one_smul,
      sub_self]
  have h2 (i j : Fin d) : (GaussianPaths.law d c)[(fun w : C(ℝ≥0, 𝐄) ↦ w s i) * (fun w ↦ w t j - w s j) | pathFiltration d s]
      =ᵐ[GaussianPaths.law d c] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left (measurable_pathFiltration le_rfl i).stronglyMeasurable
      ((hm s i).integrable_mul (hD s t j)) ((hD s t j).integrable one_le_two)).trans ?_
    filter_upwards [hz j] with w hw
    rw [Pi.mul_apply, hw, Pi.zero_apply, mul_zero]
  have i1 : Integrable (fun w : C(ℝ≥0, 𝐄) ↦ (w t i - w s i) * (w t j - w s j) - (c t i j - c s i j)) (GaussianPaths.law d c) :=
    ((hD s t i).integrable_mul (hD s t j)).sub (integrable_const _)
  have i2 (i j : Fin d) : Integrable ((fun w : C(ℝ≥0, 𝐄) ↦ w s i) * (fun w ↦ w t j - w s j)) (GaussianPaths.law d c) :=
    (hm s i).integrable_mul (hD s t j)
  have e : (fun w : C(ℝ≥0, 𝐄) ↦ w t i * w t j - c t i j - (w s i * w s j - c s i j)) =
      (fun w ↦ (w t i - w s i) * (w t j - w s j) - (c t i j - c s i j)) + ((fun w ↦ w s i) * (fun w ↦ w t j - w s j) +
        (fun w ↦ w s j) * (fun w ↦ w t i - w s i)) := by
    funext w
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  rw [e]
  filter_upwards [condExp_add i1 ((i2 i j).add (i2 j i)) (pathFiltration d s), condExp_add (i2 i j) (i2 j i) (pathFiltration d s), h1, h2 i j, h2 j i]
    with w a1 a2 a3 a4 a5
  rw [a1, Pi.add_apply, a2, Pi.add_apply, a3, a4, a5]
  simp

private lemma integral_coord_mul (hc : IsClock c) (t : ℝ≥0) (i j : Fin d) :
    ∫ w : C(ℝ≥0, 𝐄), w t i * w t j ∂GaussianPaths.law d c = c t i j := by
  have hs := (GaussianPaths.spec c hc.zero hc.continuous hc.posSemidef).1
  have h := integral_increment_mul hc (zero_le (a := t)) i j
  rw [hc.zero] at h
  simp only [Pi.zero_apply, sub_zero] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hs.zero] with w hw
  simp [hw]

private lemma integral_norm_coord_le (hc : IsClock c) (t : ℝ≥0) (i : Fin d) :
    ∫ w : C(ℝ≥0, 𝐄), ‖w t i‖ ∂GaussianPaths.law d c ≤ 1 + c t i i := by
  have h2 : Integrable (fun w : C(ℝ≥0, 𝐄) ↦ w t i * w t i) (GaussianPaths.law d c) := (memLp_coord hc t i).integrable_mul (memLp_coord hc t i)
  rw [← integral_coord_mul hc t i i]
  have h3 : ∫ w : C(ℝ≥0, 𝐄), (1 + w t i * w t i) ∂GaussianPaths.law d c = 1 + ∫ w : C(ℝ≥0, 𝐄), w t i * w t i ∂GaussianPaths.law d c := by
    rw [integral_add (integrable_const _) h2, integral_const, probReal_univ, one_smul]
  rw [← h3]
  refine integral_mono ((memLp_coord hc t i).integrable one_le_two).norm ((integrable_const _).add h2) fun w ↦ ?_
  dsimp only
  rw [Real.norm_eq_abs]
  nlinarith [abs_mul_abs_self (w t i), sq_nonneg (|w t i| - 1), abs_nonneg (w t i)]

private lemma integral_norm_coord_mul_le (hc : IsClock c) (t : ℝ≥0) (i j : Fin d) :
    ∫ w : C(ℝ≥0, 𝐄), ‖w t i * w t j - c t i j‖ ∂GaussianPaths.law d c ≤ c t i i + c t j j := by
  have i1 (i j : Fin d) : Integrable (fun w : C(ℝ≥0, 𝐄) ↦ w t i * w t j) (GaussianPaths.law d c) :=
    (memLp_coord hc t i).integrable_mul (memLp_coord hc t j)
  have hb (w : C(ℝ≥0, 𝐄)) : ‖w t i * w t j‖ ≤ (w t i * w t i + w t j * w t j) / 2 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (w t i + w t j), sq_nonneg (w t i - w t j)]
  have h1 : ∫ w : C(ℝ≥0, 𝐄), ‖w t i * w t j‖ ∂GaussianPaths.law d c ≤ (c t i i + c t j j) / 2 := by
    refine (integral_mono (i1 i j).norm (((i1 i i).add (i1 j j)).div_const 2) hb).trans_eq ?_
    refine (integral_div 2 _).trans ?_
    rw [← integral_coord_mul hc t i i, ← integral_coord_mul hc t j j]
    exact congrArg (· / 2) (integral_add (i1 i i) (i1 j j))
  have h2 : ‖c t i j‖ ≤ (c t i i + c t j j) / 2 := by
    refine le_trans ?_ h1
    rw [← integral_coord_mul hc t i j]
    exact norm_integral_le_integral_norm _
  have h3 : ∫ w : C(ℝ≥0, 𝐄), (‖w t i * w t j‖ + ‖c t i j‖) ∂GaussianPaths.law d c =
      ∫ w : C(ℝ≥0, 𝐄), ‖w t i * w t j‖ ∂GaussianPaths.law d c + ‖c t i j‖ := by
    rw [integral_add (i1 i j).norm (integrable_const _), integral_const, probReal_univ, one_smul]
  refine (integral_mono ((i1 i j).sub (integrable_const _)).norm ((i1 i j).norm.add (integrable_const _)) fun w ↦ norm_sub_le _ _).trans ?_
  refine h3.le.trans ?_
  linarith

end Gaussian

/-! ### The counting coordinate, for a deterministic intensity -/

section Counting

open Classical in
/-- The measure itself if it is an admissible intensity, and `0` otherwise. -/
private noncomputable def clean (a : Measure 𝐉) : Measure 𝐉 := if SiteKernel.valid a then a else 0

private lemma valid_zero : SiteKernel.valid (0 : Measure 𝐉) :=
  SiteKernel.valid_iff.2 ⟨⟨fun _ _ ↦ by simp⟩, by simp, fun _ ↦ by simp⟩

private lemma valid_clean (a : Measure 𝐉) : SiteKernel.valid (clean a) := by
  unfold clean
  split_ifs with h
  · exact h
  · exact valid_zero

private lemma measurable_clean : Measurable (clean (d := d)) := by
  classical
  exact Measurable.ite SiteKernel.measurableSet_valid measurable_id measurable_const

private lemma isMarkedRandomMeasure_clean {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Measure 𝐉} (hf : Measurable f) :
    IsMarkedRandomMeasure fun ω ↦ clean (f ω) where
  measurable := measurable_clean.comp hf
  measure_zero _ := (SiteKernel.valid_iff.1 (valid_clean _)).2.1
  isBoundedlyFinite _ := (SiteKernel.valid_iff.1 (valid_clean _)).1

private lemma spec_of_valid {n : Measure 𝐉} (hn : SiteKernel.valid n) :
    IsExtendedPoissonProcess id (SiteKernel.law d n) ∧ (SiteKernel.law d n).bind id = n ∧ ∀ t : ℝ≥0,
      (SiteKernel.law d n).map (fun a ↦ a.restrict (Set.Iic t ×ˢ Set.univ)) = SiteKernel.law d (n.restrict (Set.Iic t ×ˢ Set.univ)) :=
  SiteKernel.spec n (SiteKernel.valid_iff.1 hn).1 (SiteKernel.valid_iff.1 hn).2.1 (SiteKernel.valid_iff.1 hn).2.2

private lemma ae_clean_eq {n : Measure 𝐉} (hn : SiteKernel.valid n) : ∀ᵐ a ∂SiteKernel.law d n, clean a = a := by
  obtain ⟨h1, h2, -⟩ := spec_of_valid hn
  have hz : ∀ᵐ a ∂SiteKernel.law d n, a (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set (JumpVector 𝐄))) = 0 := by
    have hS : MeasurableSet (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set (JumpVector 𝐄))) := (measurableSet_singleton _).prod MeasurableSet.univ
    refine (lintegral_eq_zero_iff (Measure.measurable_coe hS)).1 ?_
    have h3 := Measure.bind_apply (m := SiteKernel.law d n) (f := id) hS aemeasurable_id
    rw [h2] at h3
    exact h3.symm.trans (SiteKernel.valid_iff.1 hn).2.1
  filter_upwards [hz, h1.isMarkedPointProcess.ae_isBoundedlyFinite, h1.isMarkedPointProcess.ae_le_one] with a a1 a2 a3
  exact ite_eq_left (SiteKernel.valid_iff.2 ⟨a2, a1, a3⟩)

private lemma ae_isPointMeasure_clean {n : Measure 𝐉} (hn : SiteKernel.valid n) : ∀ᵐ a ∂SiteKernel.law d n, (clean a).IsPointMeasure := by
  filter_upwards [ae_clean_eq hn, (spec_of_valid hn).1.isMarkedPointProcess.ae_isPointMeasure] with a a1 a2
  rw [a1]
  exact a2

variable (d) in
/-- The past at the time `t` of the noise. The first coordinate is the point process, the second one
the Gaussian path. -/
private noncomputable def noiseFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Measure 𝐉 × C(ℝ≥0, 𝐄))) where
  seq t := (timePast (clean (d := d)) t).prod (pathFiltration d t)
  mono' s t hst := by
    refine sup_le_sup (MeasurableSpace.comap_mono ?_) (MeasurableSpace.comap_mono ((pathFiltration d).mono hst))
    have hm : Measurable fun a : Measure 𝐉 ↦ a.restrict (Set.Iic s ×ˢ Set.univ) :=
      Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ)
    have e : (fun a : Measure 𝐉 ↦ (clean a).restrict (Set.Iic s ×ˢ Set.univ)) =
        (fun a : Measure 𝐉 ↦ a.restrict (Set.Iic s ×ˢ Set.univ)) ∘ fun a ↦ (clean a).restrict (Set.Iic t ×ˢ Set.univ) := by
      funext a
      rw [Function.comp_apply, Measure.restrict_restrict (measurableSet_Iic.prod MeasurableSet.univ),
        Set.inter_eq_left.2 (Set.prod_mono (Set.Iic_subset_Iic.2 hst) subset_rfl)]
    rw [timePast, e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hm.comap_le
  le' t := by
    refine sup_le_sup (MeasurableSpace.comap_mono ?_) (MeasurableSpace.comap_mono ((pathFiltration d).le t))
    exact ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ)).comp measurable_clean).comap_le

/-- The process of the counts is adapted to the past of the point process. -/
private lemma measurable_count {t : ℝ≥0} {B : Set (JumpVector 𝐄)} (hB : MeasurableSet B) :
    Measurable[timePast (clean (d := d)) t] fun a : Measure 𝐉 ↦ (clean a (Set.Ioc 0 t ×ˢ B)).toReal := by
  have h1 : Measurable[timePast (clean (d := d)) t] fun a : Measure 𝐉 ↦ (clean a).restrict (Set.Iic t ×ˢ Set.univ) := comap_measurable _
  have h2 := ((Measure.measurable_coe (measurableSet_Ioc.prod hB : MeasurableSet (Set.Ioc 0 t ×ˢ B))).comp h1).ennreal_toReal
  have e : (fun a : Measure 𝐉 ↦ (clean a (Set.Ioc 0 t ×ˢ B)).toReal) =
      fun a ↦ ((clean a).restrict (Set.Iic t ×ˢ Set.univ) (Set.Ioc 0 t ×ˢ B)).toReal := by
    funext a
    rw [Measure.restrict_apply (measurableSet_Ioc.prod hB), Set.inter_eq_left.2 (Set.prod_mono Set.Ioc_subset_Iic_self (Set.subset_univ _))]
  rw [e]
  exact h2

private lemma adapted_count_noise {B : Set (JumpVector 𝐄)} (hB : MeasurableSet B) :
    Adapted (noiseFiltration d) (markProcess (fun e : Measure 𝐉 × C(ℝ≥0, 𝐄) ↦ clean e.1) B) := fun t ↦
  Measurable.comp (mβ := timePast (clean (d := d)) t) (measurable_count hB) (Measurable.mono (comap_measurable _) le_sup_left le_rfl)

private lemma count_ne_top {n : Measure 𝐉} (hn : SiteKernel.valid n) {B : Set (JumpVector 𝐄)} (hb : Bornology.IsBounded B) (t : ℝ≥0) :
    n (Set.Ioc 0 t ×ˢ B) ≠ ∞ :=
  ((SiteKernel.valid_iff.1 hn).1.measure_lt_top_of_isBounded ((Metric.isBounded_Ioc (0 : ℝ≥0) t).prod hb)).ne

/-- For a deterministic intensity, the compensated counts are a martingale, for the joint past of
the noise. -/
private lemma martingale_count {n : Measure 𝐉} (hn : SiteKernel.valid n) (γ : Measure C(ℝ≥0, 𝐄)) [IsProbabilityMeasure γ] {B : Set (JumpVector 𝐄)} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) :
    Martingale (fun t (e : Measure 𝐉 × C(ℝ≥0, 𝐄)) ↦ (clean e.1 (Set.Ioc 0 t ×ˢ B)).toReal - (n (Set.Ioc 0 t ×ˢ B)).toReal) (noiseFiltration d)
      ((SiteKernel.law d n).prod γ) := by
  obtain ⟨h1, h2, -⟩ := spec_of_valid hn
  let ζ : Measure 𝐉 × C(ℝ≥0, 𝐄) → Measure 𝐉 := fun e ↦ clean e.1
  let η : Measure 𝐉 × C(ℝ≥0, 𝐄) → Measure 𝐉 := fun _ ↦ n
  have hv := SiteKernel.valid_iff.1 hn
  have hζ : IsMarkedRandomMeasure ζ := isMarkedRandomMeasure_clean measurable_fst
  have hη : IsMarkedRandomMeasure η := ⟨measurable_const, fun _ ↦ hv.2.1, fun _ ↦ hv.1⟩
  have hmono {s t : ℝ≥0} (hst : s ≤ t) : (n (Set.Ioc 0 s ×ˢ B)).toReal ≤ (n (Set.Ioc 0 t ×ˢ B)).toReal :=
    ENNReal.toReal_mono (count_ne_top hn hb t) (measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right hst) subset_rfl))
  have hT (T : ℝ≥0) := DirectedCounts.stopped (P := (SiteKernel.law d n).prod γ) (𝓕 := noiseFiltration d) hζ hη
    (fun B hB _ ↦ adapted_count_noise hB) (fun B _ _ t ↦ (measurable_const : Measurable[noiseFiltration d t] fun _ ↦ (n (Set.Ioc 0 t ×ˢ B)).toReal))
    (a := MeasurableSpace.comap Prod.snd inferInstance) measurable_snd.comap_le measurable_const
    (fun s D hD ↦ ⟨D, by
      refine (sup_le ?_ ?_ : noiseFiltration d s ≤ _) D hD
      · refine le_trans (le_of_eq ?_) le_sup_right
        rw [timePast, timePast, MeasurableSpace.comap_comp]
        rfl
      · exact le_trans (MeasurableSpace.comap_mono ((pathFiltration d).le s)) le_sup_left, ae_eq_refl _⟩)
    (K := fun _ ↦ SiteKernel.law d n) measurable_const ?_
    (ae_of_all _ fun _ ↦ ⟨inferInstance, h1.isMarkedPointProcess.toIsRandomMeasure,
      (hasIndepMarkedMasses_iff_isExtendedPoissonProcess h1.isMarkedPointProcess).2 h1, h2⟩)
    hB hb (ρ := fun _ ↦ (T : WithTop ℝ≥0)) (isStoppingTime_const _ T) measurable_const ?_
  · refine ⟨fun t ↦ ((adapted_count_noise hB t).sub_const _).stronglyMeasurable, fun s t hst ↦ ?_⟩
    have e {r : ℝ≥0} (hr : r ≤ t) (F : ℝ≥0 → Measure 𝐉 × C(ℝ≥0, 𝐄) → ℝ) : stoppedProcess F (fun _ ↦ (t : WithTop ℝ≥0)) r = F r := by
      funext x
      simp only [stoppedProcess, Kallenberg.Internal.StochasticCalculus.untopA_min_coe, min_eq_left hr]
    have h := (hT t).2 s t hst
    rw [e le_rfl, e hst] at h
    exact h
  · rintro _ ⟨D, hD, rfl⟩
    ext A hA
    have e : ((SiteKernel.law d n).prod γ).restrict (Prod.snd ⁻¹' D) = (SiteKernel.law d n).prod (γ.restrict D) := by
      rw [← Set.univ_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [e, Measure.map_apply hζ.measurable hA, Measure.bind_apply hA measurable_const.aemeasurable, lintegral_const]
    have e2 : ζ ⁻¹' A = (clean ⁻¹' A) ×ˢ Set.univ := by
      ext x
      simp [ζ]
    rw [e2, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := SiteKernel.law d n), one_mul]
    congr 1
    refine measure_congr ?_
    filter_upwards [ae_clean_eq hn] with a ha
    exact congrArg (· ∈ A) ha
  · refine (lintegral_mono (g := fun _ ↦ ENNReal.ofReal (n (Set.Ioc 0 T ×ˢ B)).toReal) fun e ↦ iSup_le fun t ↦ ?_).trans_lt ?_
    · refine ENNReal.ofReal_le_ofReal ?_
      simp only [stoppedProcess, Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
      exact hmono (min_le_right _ _)
    · rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top

private lemma integral_norm_count_le {n : Measure 𝐉} (hn : SiteKernel.valid n) (γ : Measure C(ℝ≥0, 𝐄)) [IsProbabilityMeasure γ] {B : Set (JumpVector 𝐄)}
    (hB : MeasurableSet B) (hb : Bornology.IsBounded B) (t : ℝ≥0) :
    ∫ e : Measure 𝐉 × C(ℝ≥0, 𝐄), ‖(clean e.1 (Set.Ioc 0 t ×ˢ B)).toReal - (n (Set.Ioc 0 t ×ˢ B)).toReal‖ ∂((SiteKernel.law d n).prod γ) ≤
      2 * (n (Set.Ioc 0 t ×ˢ B)).toReal := by
  have hM := martingale_count hn γ hB hb
  have h0 : ∫ e : Measure 𝐉 × C(ℝ≥0, 𝐄), ((clean e.1 (Set.Ioc 0 t ×ˢ B)).toReal - (n (Set.Ioc 0 t ×ˢ B)).toReal) ∂((SiteKernel.law d n).prod γ) = 0 := by
    have h := hM.setIntegral_eq (zero_le (a := t)) (s := Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ, Set.Ioc_self, Set.empty_prod, measure_empty, ENNReal.toReal_zero, sub_self, integral_zero] at h
    exact h.symm
  have h1 : ∫ e : Measure 𝐉 × C(ℝ≥0, 𝐄), (((clean e.1 (Set.Ioc 0 t ×ˢ B)).toReal - (n (Set.Ioc 0 t ×ˢ B)).toReal) + 2 * (n (Set.Ioc 0 t ×ˢ B)).toReal)
      ∂((SiteKernel.law d n).prod γ) = 2 * (n (Set.Ioc 0 t ×ˢ B)).toReal := by
    rw [integral_add (hM.integrable t) (integrable_const _), h0, integral_const, probReal_univ, one_smul, zero_add]
  rw [← h1]
  refine integral_mono (hM.integrable t).norm ((hM.integrable t).add (integrable_const _)) fun e ↦ ?_
  have a1 : 0 ≤ (clean e.1 (Set.Ioc 0 t ×ˢ B)).toReal := ENNReal.toReal_nonneg
  have a2 : 0 ≤ (n (Set.Ioc 0 t ×ˢ B)).toReal := ENNReal.toReal_nonneg
  simp only [Real.norm_eq_abs]
  rw [abs_le]
  constructor <;> linarith

/-- A martingale of the Gaussian coordinate is a martingale for the joint past of the noise. -/
private lemma martingale_snd {f : ℝ≥0 → C(ℝ≥0, 𝐄) → ℝ} {γ : Measure C(ℝ≥0, 𝐄)} [IsProbabilityMeasure γ] (hf : Martingale f (pathFiltration d) γ)
    (σ : Measure (Measure 𝐉)) [IsProbabilityMeasure σ] :
    Martingale (fun t (e : Measure 𝐉 × C(ℝ≥0, 𝐄)) ↦ f t e.2) (noiseFiltration d) (σ.prod γ) := by
  rw [← Measure.compProd_const]
  refine martingale_of_sections (𝓚 := pathFiltration d) (fun t ↦ sup_le_sup (MeasurableSpace.comap_mono ?_) le_rfl) (fun t ↦ ?_) (fun _ ↦ hf)
    fun t ↦ ⟨fun _ ↦ ∫ w, ‖f t w‖ ∂γ, integrable_const _, fun _ ↦ le_rfl⟩
  · exact ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ)).comp measurable_clean).comap_le
  · have h : @Measurable _ _ (noiseFiltration d t) (pathFiltration d t) (Prod.snd : Measure 𝐉 × C(ℝ≥0, 𝐄) → C(ℝ≥0, 𝐄)) :=
      measurable_iff_comap_le.2 le_sup_right
    exact (hf.stronglyAdapted t).comp_measurable h

end Counting

/-! ### The noise over the original space -/

section Noise

variable {Ω : Type u} {m : MeasurableSpace Ω}

/-- Characteristics that are regular for every `ω`, and adapted to `𝓕`. -/
private structure IsRegular (𝓕 : Filtration ℝ≥0 m) (c : Ω → ℝ≥0 → Fin d → Fin d → ℝ) (n : Ω → Measure 𝐉) : Prop where
  clock : ∀ ω, IsClock (c ω)
  valid : ∀ ω, SiteKernel.valid (n ω)
  adapted_clock : ∀ t, Measurable[𝓕 t] fun ω ↦ c ω t
  adapted_restrict : ∀ t, Measurable[𝓕 t] fun ω ↦ (n ω).restrict (Set.Iic t ×ˢ Set.univ)

private lemma measurable_prod_past {A B : Type*} {mA' mA : MeasurableSpace A} {mB' mB : MeasurableSpace B} (hA : mA' ≤ mA) (hB : mB' ≤ mB)
    {m₀ : MeasurableSpace Ω} {σ : Ω → Measure A} {γ : Ω → Measure B} [∀ ω, IsProbabilityMeasure (σ ω)] [∀ ω, IsProbabilityMeasure (γ ω)]
    (h1 : ∀ D, MeasurableSet[mA'] D → Measurable[m₀] fun ω ↦ σ ω D) (h2 : ∀ D, MeasurableSet[mB'] D → Measurable[m₀] fun ω ↦ γ ω D) {D : Set (A × B)}
    (hD : MeasurableSet[mA'.prod mB'] D) : Measurable[m₀] fun ω ↦ (σ ω).prod (γ ω) D := by
  have hle : mA'.prod mB' ≤ mA.prod mB := sup_le_sup (MeasurableSpace.comap_mono hA) (MeasurableSpace.comap_mono hB)
  induction D, hD using MeasurableSpace.induction_on_inter (@generateFrom_prod A B mA' mB').symm (@isPiSystem_prod A B mA' mB') with
  | empty => simp
  | basic D hD =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hD
    simp only [Measure.prod_prod]
    exact (h1 a ha).mul (h2 b hb)
  | compl D hD ih =>
    have e : (fun ω ↦ (σ ω).prod (γ ω) Dᶜ) = fun ω ↦ 1 - (σ ω).prod (γ ω) D := funext fun ω ↦ prob_compl_eq_one_sub (hle D hD)
    rw [e]
    exact measurable_const.sub ih
  | iUnion f hd hf ih =>
    have e : (fun ω ↦ (σ ω).prod (γ ω) (⋃ i, f i)) = fun ω ↦ ∑' i, (σ ω).prod (γ ω) (f i) := funext fun ω ↦ measure_iUnion hd fun i ↦ hle _ (hf i)
    rw [e]
    exact Measurable.tsum ih

private lemma measurable_site_past {𝓕 : Filtration ℝ≥0 m} {c : Ω → ℝ≥0 → Fin d → Fin d → ℝ} {n : Ω → Measure 𝐉} (h : IsRegular 𝓕 c n) (u : ℝ≥0)
    {D : Set (Measure 𝐉)} (hD : MeasurableSet[timePast (clean (d := d)) u] D) : Measurable[𝓕 u] fun ω ↦ SiteKernel.law d (n ω) D := by
  obtain ⟨D', hD', rfl⟩ := hD
  have hr : Measurable fun a : Measure 𝐉 ↦ a.restrict (Set.Iic u ×ˢ Set.univ) :=
    Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ)
  have e : (fun ω ↦ SiteKernel.law d (n ω) ((fun a ↦ (clean a).restrict (Set.Iic u ×ˢ Set.univ)) ⁻¹' D')) =
      fun ω ↦ SiteKernel.law d ((n ω).restrict (Set.Iic u ×ˢ Set.univ)) D' := by
    funext ω
    rw [← (spec_of_valid (h.valid ω)).2.2 u, Measure.map_apply hr hD']
    refine measure_congr ?_
    filter_upwards [ae_clean_eq (h.valid ω)] with a ha
    change ((clean a).restrict (Set.Iic u ×ˢ Set.univ) ∈ D') = (a.restrict (Set.Iic u ×ˢ Set.univ) ∈ D')
    rw [ha]
  rw [e]
  exact (Kernel.measurable_coe (SiteKernel.law d) hD').comp (h.adapted_restrict u)

private lemma measurable_path_past {𝓕 : Filtration ℝ≥0 m} {c : Ω → ℝ≥0 → Fin d → Fin d → ℝ} {n : Ω → Measure 𝐉} (h : IsRegular 𝓕 c n) (u : ℝ≥0)
    {D : Set C(ℝ≥0, 𝐄)} (hD : MeasurableSet[pathFiltration d u] D) : Measurable[𝓕 u] fun ω ↦ GaussianPaths.law d (c ω) D := by
  have hs : Measurable fun (w : C(ℝ≥0, 𝐄)) (s : ℝ≥0) ↦ w (s ⊓ u) := measurable_pi_iff.2 fun s ↦ measurable_path _
  have hle : pathFiltration d u ≤ MeasurableSpace.comap (fun (w : C(ℝ≥0, 𝐄)) (s : ℝ≥0) ↦ w (s ⊓ u)) inferInstance := by
    refine iSup₂_le fun s hsu ↦ ?_
    have h1 : Measurable[MeasurableSpace.comap (fun (w : C(ℝ≥0, 𝐄)) (s : ℝ≥0) ↦ w (s ⊓ u)) inferInstance] fun w : C(ℝ≥0, 𝐄) ↦ w (s ⊓ u) :=
      (measurable_pi_apply s).comp (comap_measurable fun (w : C(ℝ≥0, 𝐄)) (s : ℝ≥0) ↦ w (s ⊓ u))
    rw [inf_eq_left.2 hsu] at h1
    exact h1.comap_le
  obtain ⟨D', hD', rfl⟩ := hle D hD
  have e : (fun ω ↦ GaussianPaths.law d (c ω) ((fun (w : C(ℝ≥0, 𝐄)) (s : ℝ≥0) ↦ w (s ⊓ u)) ⁻¹' D')) =
      fun ω ↦ GaussianPaths.law d (fun s ↦ c ω (s ⊓ u)) ((fun (w : C(ℝ≥0, 𝐄)) (s : ℝ≥0) ↦ w (s ⊓ u)) ⁻¹' D') := by
    funext ω
    have h1 := (GaussianPaths.spec (c ω) (h.clock ω).zero (h.clock ω).continuous (h.clock ω).posSemidef).2.2 u
    have h2 := congrArg (fun ρ : Measure (ℝ≥0 → 𝐄) ↦ ρ D') h1
    rwa [Measure.map_apply hs hD', Measure.map_apply hs hD'] at h2
  rw [e]
  refine (Kernel.measurable_coe (GaussianPaths.law d) (hs hD')).comp ?_
  exact @measurable_pi_iff _ _ _ (𝓕 u) _ _ |>.2 fun s ↦ (h.adapted_clock (s ⊓ u)).mono (𝓕.mono inf_le_right) le_rfl

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- The filtration generated by a filtration of the original space and the past of the noise. -/
private noncomputable def rawFiltration (d : ℕ) (𝓕 : Filtration ℝ≥0 m) :
    Filtration ℝ≥0 (m.prod (inferInstance : MeasurableSpace (Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) × C(ℝ≥0, EuclideanSpace ℝ (Fin d))))) where
  seq t := (𝓕 t).prod (noiseFiltration d t)
  mono' _ _ hst := sup_le_sup (MeasurableSpace.comap_mono (𝓕.mono hst)) (MeasurableSpace.comap_mono ((noiseFiltration d).mono hst))
  le' t := sup_le_sup (MeasurableSpace.comap_mono (𝓕.le t)) (MeasurableSpace.comap_mono ((noiseFiltration d).le t))

/-- The conditional law of the noise depends on the past of the characteristics only, so the past of
the noise does not help to predict a variable of the original space. -/
private lemma setIntegral_condExp_raw {c : Ω → ℝ≥0 → Fin d → Fin d → ℝ} {n : Ω → Measure 𝐉} (h : IsRegular 𝓕 c n)
    {κ : Kernel Ω (Measure 𝐉 × C(ℝ≥0, 𝐄))} [IsMarkovKernel κ] (hκ : ∀ ω, κ ω = (SiteKernel.law d (n ω)).prod (GaussianPaths.law d (c ω)))
    {f : Ω → ℝ} (hf : Integrable f P) (u : ℝ≥0) {B : Set (Ω × (Measure 𝐉 × C(ℝ≥0, 𝐄)))} (hB : MeasurableSet[rawFiltration d 𝓕 u] B) :
    ∫ x in B, f x.1 ∂(P ⊗ₘ κ) = ∫ x in B, (P[f | 𝓕 u]) x.1 ∂(P ⊗ₘ κ) := by
  have hBm : MeasurableSet B := (rawFiltration d 𝓕).le u B hB
  have hfst : MeasurePreserving Prod.fst (P ⊗ₘ κ) P := ⟨measurable_fst, Measure.fst_compProd P κ⟩
  let g : Ω → ℝ := fun ω ↦ (κ ω).real (Prod.mk ω ⁻¹' B)
  have hpast (D : Set (Measure 𝐉 × C(ℝ≥0, 𝐄))) (hD : MeasurableSet[noiseFiltration d u] D) : Measurable[𝓕 u] fun ω ↦ κ ω D := by
    simp only [hκ]
    refine measurable_prod_past (mA' := timePast clean u) (mB' := pathFiltration d u) ?_ ((pathFiltration d).le u) (fun D hD ↦ measurable_site_past h u hD) (fun D hD ↦ measurable_path_past h u hD) hD
    exact ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ)).comp measurable_clean).comap_le
  have hg : Measurable[𝓕 u] g := by
    have hN := (noiseFiltration d).le u
    let κ' : @Kernel Ω (Measure 𝐉 × C(ℝ≥0, 𝐄)) (𝓕 u) (noiseFiltration d u) :=
      @Kernel.mk Ω _ (𝓕 u) (noiseFiltration d u) (fun ω ↦ (κ ω).trim hN) (@Measure.measurable_of_measurable_coe _ _ (noiseFiltration d u) (𝓕 u) _
        fun D hD ↦ by simpa only [trim_measurableSet_eq hN hD] using hpast D hD)
    have hκ' : @IsMarkovKernel Ω _ (𝓕 u) (noiseFiltration d u) κ' := ⟨fun ω ↦ ⟨(trim_measurableSet_eq hN MeasurableSet.univ).trans measure_univ⟩⟩
    have h1 := @Kernel.measurable_kernel_prodMk_left Ω _ (𝓕 u) (noiseFiltration d u) κ' _ B hB
    have e (ω : Ω) : κ' ω (Prod.mk ω ⁻¹' B) = κ ω (Prod.mk ω ⁻¹' B) :=
      trim_measurableSet_eq hN (@measurable_prodMk_left Ω _ (𝓕 u) (noiseFiltration d u) ω B hB)
    simp only [e] at h1
    exact h1.ennreal_toReal
  have key {f : Ω → ℝ} (hf : Integrable f P) : ∫ x in B, f x.1 ∂(P ⊗ₘ κ) = ∫ ω, f ω * g ω ∂P := by
    have hi : Integrable (fun x : Ω × (Measure 𝐉 × C(ℝ≥0, 𝐄)) ↦ f x.1) (P ⊗ₘ κ) := hfst.integrable_comp_of_integrable hf
    rw [← integral_indicator hBm, Measure.integral_compProd (hi.indicator hBm)]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have e : (fun b ↦ B.indicator (fun x : Ω × (Measure 𝐉 × C(ℝ≥0, 𝐄)) ↦ f x.1) (ω, b)) = (Prod.mk ω ⁻¹' B).indicator fun _ ↦ f ω := rfl
    dsimp only
    rw [e, integral_indicator (measurable_prodMk_left hBm), setIntegral_const, smul_eq_mul, mul_comm]
  have hgb (ω : Ω) : ‖g ω‖ ≤ 1 := by
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hfg : Integrable (f * g) P := hf.mul_bdd (hg.mono (𝓕.le u) le_rfl).aestronglyMeasurable (ae_of_all _ hgb)
  rw [key hf, key integrable_condExp]
  have h1 := condExp_mul_of_stronglyMeasurable_right (m := 𝓕 u) hg.stronglyMeasurable hfg hf
  exact (integral_condExp (𝓕.le u)).symm.trans (integral_congr_ae h1)

private lemma setIntegral_completion {β : Type*} {mβ : MeasurableSpace β} {Q : Measure β} {g : β → ℝ} (hg : StronglyMeasurable g) {B : Set β}
    (hB : MeasurableSet B) : ∫ x in B, g x ∂Q.completion = ∫ x in B, g x ∂Q := by
  have hid := Kallenberg.Internal.BrownianCalculus.measurePreserving_completion (MeasurePreserving.id Q)
  conv_rhs => rw [← hid.map_eq]
  rw [setIntegral_map hB hg.aestronglyMeasurable hid.measurable.aemeasurable]
  rfl

/-- The product space, with the augmented filtration of the past of the noise, is a standard
extension. -/
private lemma isStandardExtensionBy_raw [𝓕.IsRightContinuous] {c : Ω → ℝ≥0 → Fin d → Fin d → ℝ} {n : Ω → Measure 𝐉} (h : IsRegular 𝓕 c n)
    {κ : Kernel Ω (Measure 𝐉 × C(ℝ≥0, 𝐄))} [IsMarkovKernel κ] (hκ : ∀ ω, κ ω = (SiteKernel.law d (n ω)).prod (GaussianPaths.law d (c ω))) :
    IsStandardExtensionBy (Ω' := NullMeasurableSpace (Ω × (Measure 𝐉 × C(ℝ≥0, 𝐄))) (P ⊗ₘ κ)) 𝓕 P ((rawFiltration d 𝓕).augmentation (P ⊗ₘ κ))
      (P ⊗ₘ κ).completion (fun x ↦ Prod.fst (α := Ω) (β := Measure 𝐉 × C(ℝ≥0, 𝐄)) x) := by
  have hP' : IsProbabilityMeasure (P ⊗ₘ κ).completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion _
  have hfst : MeasurePreserving Prod.fst (P ⊗ₘ κ) P := ⟨measurable_fst, Measure.fst_compProd P κ⟩
  let π : NullMeasurableSpace (Ω × (Measure 𝐉 × C(ℝ≥0, 𝐄))) (P ⊗ₘ κ) → Ω := fun x ↦ Prod.fst (α := Ω) (β := Measure 𝐉 × C(ℝ≥0, 𝐄)) x
  have hπ : MeasurePreserving π (P ⊗ₘ κ).completion P := Kallenberg.Internal.BrownianCalculus.measurePreserving_completion hfst
  have hπs : Function.Surjective π := fun ω ↦ ⟨(ω, 0, 0), rfl⟩
  obtain ⟨⟨hrc, hcomp, hle⟩, -⟩ := Kallenberg.augmentation_isLeast (rawFiltration d 𝓕) (P ⊗ₘ κ)
  have hle' (t : ℝ≥0) : (𝓕.comap π hπ.measurable) t ≤ (rawFiltration d 𝓕).augmentation (P ⊗ₘ κ) t := fun A hA ↦
    hle t A ((le_sup_left : _ ≤ rawFiltration d 𝓕 t) A hA)
  refine ⟨hπ, hπs, hrc, hcomp, (Kallenberg.Internal.BrownianCalculus.isStandardExtension_iff_condExp hle').2 fun ξ hξm hξ s ↦ ?_⟩
  have hrc' : (𝓕.comap π hπ.measurable).IsRightContinuous := Kallenberg.Internal.BrownianCalculus.isRightContinuous_comap _ hπs
  refine (ae_eq_condExp_of_forall_setIntegral_eq (((rawFiltration d 𝓕).augmentation (P ⊗ₘ κ)).le s) hξ (fun _ _ _ ↦ integrable_condExp.integrableOn)
    (fun A hA _ ↦ ?_) (stronglyMeasurable_condExp.mono (hle' s)).aestronglyMeasurable).symm
  obtain ⟨B, hB, hAB⟩ := ((Kallenberg.augmentation_eq (rawFiltration d 𝓕) (P ⊗ₘ κ) s).1 A).1 hA
  have hAB' : A =ᵐ[(P ⊗ₘ κ).completion] B := hAB
  rw [setIntegral_congr_set hAB', setIntegral_congr_set hAB']
  refine (Kallenberg.Internal.BrownianCalculus.setIntegral_condExp_of_forall_gt hξ fun u hu ↦ ?_).symm
  have hsup : (⨆ t, (𝓕.comap π hπ.measurable) t) ≤ m.comap π := iSup_le fun t ↦ MeasurableSpace.comap_mono (𝓕.le t)
  obtain ⟨f, hf, rfl⟩ := (hξm.mono hsup).exists_eq_measurable_comp
  have hfi : Integrable f P := (hπ.integrable_comp hf.aestronglyMeasurable).1 hξ
  have hpull := Kallenberg.Internal.BrownianCalculus.condExp_comp_of_measurePreserving (𝓕.le u) hπ hfi
  have hBm : MeasurableSet B := (rawFiltration d 𝓕).le u B (hB u hu)
  have h1 := setIntegral_condExp_raw h hκ hfi u (hB u hu)
  rw [← setIntegral_completion (g := fun x : Ω × (Measure 𝐉 × C(ℝ≥0, 𝐄)) ↦ f x.1) (hf.comp_measurable measurable_fst) hBm,
    ← setIntegral_completion (g := fun x : Ω × (Measure 𝐉 × C(ℝ≥0, 𝐄)) ↦ (P[f|𝓕 u]) x.1)
      ((stronglyMeasurable_condExp.mono (𝓕.le u)).comp_measurable measurable_fst) hBm] at h1
  exact h1.trans (integral_congr_ae (ae_restrict_of_ae hpull)).symm

omit [IsProbabilityMeasure P] in
/-- Optional times that localize the clock: they stop it when its trace reaches an integer level. -/
private lemma exists_localizing {c : Ω → ℝ≥0 → Fin d → Fin d → ℝ} {n : Ω → Measure 𝐉} (h : IsRegular 𝓕 c n) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ ∀ k (t : ℝ≥0) ω i, c ω (min (t : WithTop ℝ≥0) (τ k ω)).untopA i i ≤ k := by
  let A : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i, c ω t i i
  have hd (ω : Ω) {s t : ℝ≥0} (hst : s ≤ t) (i : Fin d) : c ω s i i ≤ c ω t i i := sub_nonneg.1 ((h.clock ω).posSemidef s t hst).diag_nonneg
  have h0 (ω : Ω) (t : ℝ≥0) (i : Fin d) : 0 ≤ c ω t i i := by
    refine le_trans (le_of_eq ?_) (hd ω (zero_le (a := t)) i)
    rw [(h.clock ω).zero]
    rfl
  have hmono (ω : Ω) : Monotone fun t ↦ A t ω := fun s t hst ↦ Finset.sum_le_sum fun i _ ↦ hd ω hst i
  have hcont (ω : Ω) : Continuous fun t ↦ A t ω :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp ((continuous_apply i).comp (h.clock ω).continuous)
  have hA0 (ω : Ω) : A 0 ω = 0 := by simp [A, (h.clock ω).zero]
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun k ↦ debut {p : ℝ≥0 × Ω | (k : ℝ) ≤ A p.1 p.2}
  have hiff (k : ℕ) (ω : Ω) (t : ℝ≥0) : τ k ω ≤ t ↔ (k : ℝ) ≤ A t ω :=
    Kallenberg.Internal.Semimartingales.debut_level_le_iff (hmono ω) (hcont ω).isRightContinuous k t
  refine ⟨τ, ⟨⟨fun k t ↦ ?_, .of_forall fun ω ↦ ?_⟩, .of_forall fun ω a b hab ↦ ?_⟩, fun k t ω i ↦ ?_⟩
  · simp only [hiff]
    have hm : Measurable[𝓕 t] fun ω ↦ A t ω := Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp ((measurable_pi_apply i).comp (h.adapted_clock t))
    exact hm measurableSet_Ici
  · refine (WithTop.tendsto_nhds_top_iff _).2 fun t ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (A t ω)
    filter_upwards [eventually_ge_atTop N] with k hk
    exact not_le.1 fun h ↦ absurd ((hiff k ω t).1 h) (not_le.2 (hN.trans_le (Nat.cast_le.2 hk)))
  · refine sInf_le_sInf (Set.image_mono fun t ht ↦ ?_)
    exact (Nat.cast_le.2 hab).trans (show (b : ℝ) ≤ A t ω from ht)
  · have hu : (((min (t : WithTop ℝ≥0) (τ k ω)).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ τ k ω :=
      (Kallenberg.Internal.StochasticCalculus.coe_untopA_min t (τ k ω)).trans_le (min_le_right _ _)
    generalize (min (t : WithTop ℝ≥0) (τ k ω)).untopA = u at hu ⊢
    refine (Finset.single_le_sum (f := fun i ↦ c ω u i i) (fun i _ ↦ h0 ω u i) (Finset.mem_univ i)).trans ?_
    change A u ω ≤ k
    by_contra hlt
    have hlt := not_le.1 hlt
    have hu0 : 0 < u := by
      refine pos_iff_ne_zero.2 fun hu0 ↦ ?_
      rw [hu0, hA0] at hlt
      exact absurd (Nat.cast_nonneg (α := ℝ) k) (not_le.2 hlt)
    have : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu0⟩
    have hev : ∀ᶠ v in 𝓝[<] u, (k : ℝ) < A v ω := ((hcont ω).tendsto u).mono_left nhdsWithin_le_nhds |>.eventually (lt_mem_nhds hlt)
    obtain ⟨v, hv1, hv2⟩ := (hev.and self_mem_nhdsWithin).exists
    exact absurd (WithTop.coe_le_coe.1 (hu.trans ((hiff k ω v).2 hv1.le))) (not_le.2 hv2)

section LocalMartingales

variable {c : Ω → ℝ≥0 → Fin d → Fin d → ℝ} {n : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
  {κ : Kernel Ω (Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)))} [IsMarkovKernel κ]
  {𝓡 : Filtration ℝ≥0 (m.prod (inferInstance : MeasurableSpace (Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)))))}

omit [IsMarkovKernel κ] in
private lemma measurable_noise (h2 : ∀ t, rawFiltration d 𝓕 t ≤ 𝓡 t) (t : ℝ≥0) :
    @Measurable _ _ (𝓡 t) (noiseFiltration d t) (Prod.snd : Ω × (Measure 𝐉 × C(ℝ≥0, 𝐄)) → _) :=
  measurable_iff_comap_le.2 (le_sup_right.trans (h2 t))

private lemma measurable_base (h2 : ∀ t, rawFiltration d 𝓕 t ≤ 𝓡 t) (t : ℝ≥0) :
    @Measurable _ _ (𝓡 t) (𝓕 t) (Prod.fst : Ω × (Measure 𝐉 × C(ℝ≥0, 𝐄)) → _) :=
  measurable_iff_comap_le.2 (le_sup_left.trans (h2 t))

private lemma measurable_noise_coord (h2 : ∀ t, rawFiltration d 𝓕 t ≤ 𝓡 t) (t : ℝ≥0) (i : Fin d) :
    Measurable[𝓡 t] fun x : Ω × (Measure 𝐉 × C(ℝ≥0, 𝐄)) ↦ x.2.2 t i := by
  have h : @Measurable _ _ (noiseFiltration d t) (pathFiltration d t) (Prod.snd : Measure 𝐉 × C(ℝ≥0, 𝐄) → C(ℝ≥0, 𝐄)) :=
    measurable_iff_comap_le.2 le_sup_right
  exact (measurable_pathFiltration le_rfl i).comp (h.comp (measurable_noise h2 t))

omit [IsProbabilityMeasure P] [IsMarkovKernel κ] in
private lemma ae_noise_zero (h : IsRegular 𝓕 c n) (hκ : ∀ ω, κ ω = (SiteKernel.law d (n ω)).prod (GaussianPaths.law d (c ω))) :
    ∀ᵐ x ∂(P ⊗ₘ κ), x.2.2 0 = 0 := by
  refine Measure.ae_compProd_of_ae_ae (((measurable_path 0).comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton 0)) (ae_of_all _ fun ω ↦ ?_)
  rw [hκ ω]
  exact Measure.quasiMeasurePreserving_snd.ae
    (GaussianPaths.spec (c ω) (h.clock ω).zero (h.clock ω).continuous (h.clock ω).posSemidef).1.zero

private lemma isLocalMartingale_coord (h : IsRegular 𝓕 c n) (hκ : ∀ ω, κ ω = (SiteKernel.law d (n ω)).prod (GaussianPaths.law d (c ω)))
    (h1 : ∀ t, 𝓡 t ≤ m.prod (noiseFiltration d t)) (h2 : ∀ t, rawFiltration d 𝓕 t ≤ 𝓡 t) (i : Fin d) :
    IsLocalMartingale (m := (inferInstance : MeasurableSpace (NullMeasurableSpace _ (P ⊗ₘ κ)))) (𝓡.augmentation (P ⊗ₘ κ)) (P ⊗ₘ κ).completion
      fun t x ↦ x.2.2 t i := by
  obtain ⟨τ, hτ, hb⟩ := exists_localizing (P := P) h
  refine isLocalMartingale_of_sections h1 (fun t ↦ le_sup_left.trans (h2 t)) (fun t ↦ measurable_noise_coord h2 t i)
    (fun x ↦ ((measurable_coord_continuous i).comp x.2.2.continuous).isRightContinuous) ?_ (fun a ↦ ?_) hτ fun k t ↦ ⟨fun _ ↦ 1 + k, integrable_const _, fun a ↦ ?_⟩
  · filter_upwards [ae_noise_zero h hκ] with x hx
    rw [hx]
    rfl
  · rw [hκ a]
    exact martingale_snd (martingale_coord (h.clock a) i) _
  · rw [hκ a]
    refine (integral_fun_snd fun w : C(ℝ≥0, 𝐄) ↦ ‖w (min (t : WithTop ℝ≥0) (τ k a)).untopA i‖).trans_le ?_
    rw [probReal_univ, one_smul]
    exact (integral_norm_coord_le (h.clock a) _ i).trans (add_le_add_right (hb k t a i) 1)

private lemma isLocalMartingale_coord_mul (h : IsRegular 𝓕 c n) (hκ : ∀ ω, κ ω = (SiteKernel.law d (n ω)).prod (GaussianPaths.law d (c ω)))
    (h1 : ∀ t, 𝓡 t ≤ m.prod (noiseFiltration d t)) (h2 : ∀ t, rawFiltration d 𝓕 t ≤ 𝓡 t) (i j : Fin d) :
    IsLocalMartingale (m := (inferInstance : MeasurableSpace (NullMeasurableSpace _ (P ⊗ₘ κ)))) (𝓡.augmentation (P ⊗ₘ κ)) (P ⊗ₘ κ).completion
      fun t x ↦ x.2.2 t i * x.2.2 t j - c x.1 t i j := by
  obtain ⟨τ, hτ, hb⟩ := exists_localizing (P := P) h
  have hc (t : ℝ≥0) : Measurable[𝓕 t] fun ω ↦ c ω t i j := (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (h.adapted_clock t))
  refine isLocalMartingale_of_sections h1 (fun t ↦ le_sup_left.trans (h2 t))
    (fun t ↦ ((measurable_noise_coord h2 t i).mul (measurable_noise_coord h2 t j)).sub ((hc t).comp (measurable_base h2 t)))
    (fun x ↦ ((((measurable_coord_continuous i).comp x.2.2.continuous).mul ((measurable_coord_continuous j).comp x.2.2.continuous)).sub
      ((continuous_apply j).comp ((continuous_apply i).comp (h.clock x.1).continuous))).isRightContinuous) ?_ (fun a ↦ ?_) hτ
      fun k t ↦ ⟨fun _ ↦ k + k, integrable_const _, fun a ↦ ?_⟩
  · filter_upwards [ae_noise_zero h hκ] with x hx
    rw [hx, (h.clock x.1).zero]
    simp
  · rw [hκ a]
    exact martingale_snd (martingale_coord_mul (h.clock a) i j) _
  · rw [hκ a]
    refine (integral_fun_snd fun w : C(ℝ≥0, 𝐄) ↦ ‖w (min (t : WithTop ℝ≥0) (τ k a)).untopA i * w (min (t : WithTop ℝ≥0) (τ k a)).untopA j -
      c a (min (t : WithTop ℝ≥0) (τ k a)).untopA i j‖).trans_le ?_
    rw [probReal_univ, one_smul]
    exact (integral_norm_coord_mul_le (h.clock a) _ i j).trans (add_le_add (hb k t a i) (hb k t a j))

private lemma isLocalMartingale_count (h : IsRegular 𝓕 c n) (hκ : ∀ ω, κ ω = (SiteKernel.law d (n ω)).prod (GaussianPaths.law d (c ω)))
    (h1 : ∀ t, 𝓡 t ≤ m.prod (noiseFiltration d t)) (h2 : ∀ t, rawFiltration d 𝓕 t ≤ 𝓡 t) (hn : Measurable n) {B : Set (JumpVector 𝐄)}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P)
    (hint : ∀ k (t : ℝ≥0), Integrable (stoppedProcess (markProcess n B) (τ k) t) P) :
    IsLocalMartingale (m := (inferInstance : MeasurableSpace (NullMeasurableSpace _ (P ⊗ₘ κ)))) (𝓡.augmentation (P ⊗ₘ κ)) (P ⊗ₘ κ).completion
      fun t x ↦ (clean x.2.1 (Set.Ioc 0 t ×ˢ B)).toReal - (n x.1 (Set.Ioc 0 t ×ˢ B)).toReal := by
  have hN : IsMarkedRandomMeasure n := ⟨hn, fun ω ↦ (SiteKernel.valid_iff.1 (h.valid ω)).2.1, fun ω ↦ (SiteKernel.valid_iff.1 (h.valid ω)).1⟩
  have hNa : IsAdaptedMeasure 𝓕 n := fun B hB _ t ↦ by
    have hS : MeasurableSet (Set.Ioc 0 t ×ˢ B) := measurableSet_Ioc.prod hB
    have h3 := ((Measure.measurable_coe hS).comp (h.adapted_restrict t)).ennreal_toReal
    have e : markProcess n B t = fun ω ↦ ((n ω).restrict (Set.Iic t ×ˢ Set.univ) (Set.Ioc 0 t ×ˢ B)).toReal := by
      funext ω
      rw [markProcess, Measure.restrict_apply hS, Set.inter_eq_left.2 (Set.prod_mono Set.Ioc_subset_Iic_self (Set.subset_univ _))]
    rw [e]
    exact h3
  have hN' := Kallenberg.isIncreasingProcess_markProcess hN hNa hB hBb
  have hZ' := Kallenberg.isIncreasingProcess_markProcess (𝓕 := noiseFiltration d)
    (ξ := fun e : Measure 𝐉 × C(ℝ≥0, 𝐄) ↦ clean e.1) (isMarkedRandomMeasure_clean measurable_fst) (fun B hB _ ↦ adapted_count_noise hB) hB hBb
  refine isLocalMartingale_of_sections h1 (fun t ↦ le_sup_left.trans (h2 t))
    (fun t ↦ ((hZ'.adapted t).comp (measurable_noise h2 t)).sub ((hN'.adapted t).comp (measurable_base h2 t)))
    (fun x ↦ (hZ'.isRightContinuous x.2).sub (hN'.isRightContinuous x.1)) (ae_of_all _ fun x ↦ by simp) (fun a ↦ ?_) hτ
      fun k t ↦ ⟨fun a ↦ 2 * stoppedProcess (markProcess n B) (τ k) t a, (hint k t).const_mul 2, fun a ↦ ?_⟩
  · rw [hκ a]
    exact martingale_count (h.valid a) _ hB hBb
  · rw [hκ a]
    exact integral_norm_count_le (h.valid a) _ hB hBb _

end LocalMartingales

omit [IsProbabilityMeasure P] in
/-- The properties of a compensator, without the martingale property, are kept by a larger
filtration. -/
private lemma isCompensator_of_le {𝓖 𝓗 : Filtration ℝ≥0 m} (hle : ∀ t, 𝓖 t ≤ 𝓗 t) {Y Z N : ℝ≥0 → Ω → ℝ} (hN : IsCompensator 𝓖 P Y N)
    (hZ : IsLocalMartingale 𝓗 P fun t ω ↦ Z t ω - N t ω) (hr : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω) : IsCompensator 𝓗 P Z N := by
  obtain ⟨τ, hτ, hi⟩ := hN.hasLocallyIntegrableLimit
  exact ⟨⟨fun t ↦ Measurable.mono (hN.isIncreasingProcess.adapted t) (hle t) le_rfl, hN.isIncreasingProcess.zero, hN.isIncreasingProcess.mono,
    hN.isIncreasingProcess.isRightContinuous⟩, ⟨τ, ⟨⟨fun n t ↦ hle t _ (hτ.isStoppingTime n t), hτ.tendsto_top⟩, hτ.mono⟩, hi⟩,
    StronglyMeasurable.mono hN.isPredictable (Kallenberg.Internal.LevyProcesses.predictable_mono_of_le hle), hZ, hr⟩

omit [IsProbabilityMeasure P] in
/-- Characteristics that satisfy almost surely the conditions of a clock and of an intensity have a
regular version. -/
private lemma exists_isRegular (hf : 𝓕.IsCompleteFor P) {ν : Ω → Measure 𝐉} {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} (hν : IsMarkedRandomMeasure ν)
    (hνa : IsAdaptedMeasure 𝓕 ν) (hCa : ∀ t, Measurable[𝓕 t] (C t)) (hg : ∀ᵐ ω ∂P, IsClock (fun t ↦ C t ω) ∧ SiteKernel.valid (ν ω)) :
    ∃ (c : Ω → ℝ≥0 → Fin d → Fin d → ℝ) (n : Ω → Measure 𝐉), IsRegular 𝓕 c n ∧ Measurable c ∧ Measurable n ∧
      ∀ᵐ ω ∂P, (∀ t, c ω t = C t ω) ∧ n ω = ν ω := by
  classical
  let G : Set Ω := {ω | IsClock (fun t ↦ C t ω) ∧ SiteKernel.valid (ν ω)}
  have hG (t : ℝ≥0) : MeasurableSet[𝓕 t] G := by
    have h := hf.measurableSet_of_null t Gᶜ (ae_iff.1 hg)
    have h2 := @MeasurableSet.compl _ _ (𝓕 t) h
    rwa [compl_compl] at h2
  have hc0 : IsClock (0 : ℝ≥0 → Fin d → Fin d → ℝ) := ⟨rfl, continuous_const, fun s t _ ↦ by simpa using Matrix.PosSemidef.zero⟩
  have hca (t : ℝ≥0) : Measurable[𝓕 t] fun ω ↦ (if ω ∈ G then fun s ↦ C s ω else 0 : ℝ≥0 → Fin d → Fin d → ℝ) t := by
    have e : (fun ω ↦ (if ω ∈ G then fun s ↦ C s ω else 0 : ℝ≥0 → Fin d → Fin d → ℝ) t) = fun ω ↦ if ω ∈ G then C t ω else 0 := by
      funext ω
      split_ifs <;> rfl
    rw [e]
    exact Measurable.ite (hG t) (hCa t) measurable_const
  refine ⟨fun ω ↦ if ω ∈ G then fun t ↦ C t ω else 0, fun ω ↦ if ω ∈ G then ν ω else 0, ⟨fun ω ↦ ?_, fun ω ↦ ?_, hca, fun t ↦ ?_⟩,
    measurable_pi_iff.2 fun t ↦ (hca t).mono (𝓕.le t) le_rfl, Measurable.ite (𝓕.le 0 _ (hG 0)) hν.measurable measurable_const, ?_⟩
  · split_ifs with h
    · exact h.1
    · exact hc0
  · split_ifs with h
    · exact h.2
    · exact valid_zero
  · have e : (fun ω ↦ (if ω ∈ G then ν ω else 0).restrict (Set.Iic t ×ˢ Set.univ)) =
        fun ω ↦ if ω ∈ G then (ν ω).restrict (Set.Iic t ×ˢ Set.univ) else 0 := by
      funext ω
      split_ifs
      · rfl
      · exact Measure.restrict_zero _
    rw [e]
    exact Measurable.ite (hG t) (measurable_iff_comap_le.2 (PastFields.le_of_adapted hν hνa t)) measurable_const
  · filter_upwards [hg] with ω hω
    have h : ω ∈ G := hω
    exact ⟨fun t ↦ congrFun (ite_eq_left h) t, ite_eq_left h⟩

/-- An extension of a filtered space that carries the drivers of a tangential process: a continuous
process `W` with the covariation `C`, and a marked point process `ζ` with the compensator `ν`. The
same holds for a larger filtration `𝓗` whose initial σ-field contains all the events of the original
space. -/
theorem drivers {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d : ℕ}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ}
    {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hf : 𝓕.IsCompleteFor P) (hx : IsLocalCharacteristics 𝓕 P X ν C A) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : Measure Ω') (𝓖 𝓗 : Filtration ℝ≥0 m') (π : Ω' → Ω) (W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d))
      (ζ : Ω' → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))),
      IsProbabilityMeasure P' ∧ IsStandardExtensionBy 𝓕 P 𝓖 P' π ∧ 𝓗.IsRightContinuous ∧ 𝓗.IsCompleteFor P' ∧ (∀ t, 𝓖 t ≤ 𝓗 t) ∧
      MeasurableSpace.comap π m ≤ 𝓗 0 ∧ IsMarkedPointProcess ζ P' ∧ (∀ᵐ a ∂P', W 0 a = 0) ∧
      ∀ F ∈ ({𝓖, 𝓗} : Set (Filtration ℝ≥0 m')), IsCompensatorMeasure F P' ζ (ν ∘ π) ∧
        (∀ i, IsContinuousLocalMartingale F P' fun t a ↦ W t a i) ∧
          ∀ i j, IsCovariation F P' (fun t a ↦ W t a i) (fun t a ↦ W t a j) (fun t ↦ (fun a ↦ C t (π a) i j)) := by
  obtain ⟨ξ, hξ, hcomp⟩ := hx.exists_isCompensatorMeasure
  obtain ⟨M, hM, hcov⟩ := hx.exists_isContinuousMartingalePart
  have hp := JumpWindows.point (fun i ↦ (hM i).isSemimartingale) hcomp.source.measurable hξ
  have hν := hcomp.isMarkedRandomMeasure
  have hνa : IsAdaptedMeasure 𝓕 ν := fun B hB hb ↦ (hcomp.isCompensator B hB hb).isIncreasingProcess.adapted
  have hCa (t : ℝ≥0) : Measurable[𝓕 t] (C t) := @measurable_pi_iff _ _ _ (𝓕 t) _ _ |>.2 fun i ↦ @measurable_pi_iff _ _ _ (𝓕 t) _ _ |>.2 fun j ↦
    (Kallenberg.stronglyAdapted_of_isCovariation (hM i).isContinuousLocalMartingale.stronglyAdapted
      (hM j).isContinuousLocalMartingale.stronglyAdapted (hcov i j) t).measurable
  have hgood : ∀ᵐ ω ∂P, IsClock (fun t ↦ C t ω) ∧ SiteKernel.valid (ν ω) := by
    filter_upwards [(MatrixRoot.factor hf hx).1, (AtomLevels.times hf hcomp hp).2, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ (hcov i j).continuous,
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ (hcov i j).zero] with ω h1 h2 h3 h4
    exact ⟨⟨funext fun i ↦ funext fun j ↦ h4 i j, continuous_pi fun i ↦ continuous_pi fun j ↦ h3 i j, h1⟩,
      SiteKernel.valid_iff.2 ⟨hν.isBoundedlyFinite ω, hν.measure_zero ω, h2⟩⟩
  obtain ⟨c, n, hreg, hcm, hnm, hcn⟩ := exists_isRegular hf hν hνa hCa hgood
  let κ : Kernel Ω (Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) × C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :=
    ((SiteKernel.law d).comap n hnm) ×ₖ ((GaussianPaths.law d).comap c hcm)
  have hκ (ω : Ω) : κ ω = (SiteKernel.law d (n ω)).prod (GaussianPaths.law d (c ω)) := by
    rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.comap_apply]
  let Ω' : Type u := NullMeasurableSpace (Ω × (Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) (P ⊗ₘ κ)
  let P' : Measure Ω' := (P ⊗ₘ κ).completion
  have hP' : IsProbabilityMeasure P' := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion _
  let π : Ω' → Ω := fun x ↦ x.1
  let W : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d) := fun t x ↦ x.2.2 t
  let ζ : Ω' → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := fun x ↦ clean x.2.1
  let 𝓡 := rawFiltration d (Filtration.const ℝ≥0 m le_rfl)
  let 𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω') := (rawFiltration d 𝓕).augmentation (P ⊗ₘ κ)
  have hraw (t : ℝ≥0) : rawFiltration d 𝓕 t ≤ 𝓡 t := sup_le_sup (MeasurableSpace.comap_mono (𝓕.le t)) le_rfl
  have e : IsStandardExtensionBy 𝓕 P 𝓖 P' π := isStandardExtensionBy_raw hreg hκ
  have hπ := e.measurePreserving.quasiMeasurePreserving
  have hid := (Kallenberg.Internal.BrownianCalculus.measurePreserving_completion (MeasurePreserving.id (P ⊗ₘ κ))).measurable
  have h21 : Measurable fun x : Ω × (Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) × C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ x.2.1 :=
    measurable_fst.comp measurable_snd
  have hζ : IsMarkedRandomMeasure ζ := isMarkedRandomMeasure_clean (h21.comp hid)
  have hcn' : ∀ᵐ x ∂P', (∀ t, c (π x) t = C t (π x)) ∧ n (π x) = ν (π x) := hπ.ae hcn
  have hmono {𝓢 : Filtration ℝ≥0 (m.prod (inferInstance : MeasurableSpace (Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) ×
      C(ℝ≥0, EuclideanSpace ℝ (Fin d)))))} (h2 : ∀ t, rawFiltration d 𝓕 t ≤ 𝓢 t) (t : ℝ≥0) :
      𝓖 t ≤ (𝓢.augmentation (P ⊗ₘ κ) : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω')) t := fun D hD ↦ by
    obtain ⟨B, hB, hDB⟩ := ((Kallenberg.augmentation_eq (rawFiltration d 𝓕) (P ⊗ₘ κ) t).1 D).1 hD
    exact ((Kallenberg.augmentation_eq 𝓢 (P ⊗ₘ κ) t).1 D).2 ⟨B, fun u hu ↦ h2 u B (hB u hu), hDB⟩
  have key {𝓢 : Filtration ℝ≥0 (m.prod (inferInstance : MeasurableSpace (Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) ×
      C(ℝ≥0, EuclideanSpace ℝ (Fin d)))))} (h1 : ∀ t, 𝓢 t ≤ m.prod (noiseFiltration d t)) (h2 : ∀ t, rawFiltration d 𝓕 t ≤ 𝓢 t)
      {F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω')} (hF : F = 𝓢.augmentation (P ⊗ₘ κ)) :
      IsCompensatorMeasure F P' ζ (ν ∘ π) ∧ (∀ i, IsContinuousLocalMartingale F P' fun t a ↦ W t a i) ∧
        ∀ i j, IsCovariation F P' (fun t a ↦ W t a i) (fun t a ↦ W t a j) (fun t ↦ (fun a ↦ C t (π a) i j)) := by
    subst hF
    have hcF := (Kallenberg.augmentation_isLeast 𝓢 (P ⊗ₘ κ)).1.2.1
    refine ⟨⟨hζ, (Pullback.marks e hcomp).isMarkedRandomMeasure, fun B hB hb ↦ ?_⟩, fun i ↦ ⟨isLocalMartingale_coord hreg hκ h1 h2 i, ?_⟩, fun i j ↦ ?_⟩
    · obtain ⟨τ, hτ, hi⟩ := (hcomp.isCompensator B hB hb).hasLocallyIntegrableLimit
      have hint (k : ℕ) (t : ℝ≥0) : Integrable (stoppedProcess (markProcess n B) (τ k) t) P := by
        refine (Kallenberg.Internal.StochasticIntegrators.integrable_stoppedProcess (hcomp.isCompensator B hB hb).isIncreasingProcess (hτ.isStoppingTime k)
          (hi k) t).congr ?_
        filter_upwards [hcn] with ω hω
        simp only [stoppedProcess, markProcess, hω.2]
      refine isCompensator_of_le (hmono h2) ((Pullback.marks e hcomp).isCompensator B hB hb)
        (isLocalMartingale_of_ae_eq hcF (isLocalMartingale_count hreg hκ h1 h2 hnm hB hb hτ hint) ?_) (ae_of_all _ fun x ↦ ?_)
      · filter_upwards [hcn'] with x hx t
        change (clean x.2.1 (Set.Ioc 0 t ×ˢ B)).toReal - (ν (π x) (Set.Ioc 0 t ×ˢ B)).toReal = _
        rw [← hx.2]
      · exact (Kallenberg.isIncreasingProcess_markProcess (𝓕 := noiseFiltration d)
          (ξ := fun e : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) × C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ clean e.1)
          (isMarkedRandomMeasure_clean measurable_fst) (fun B hB _ ↦ adapted_count_noise hB) hB hb).isRightContinuous x.2
    · exact ae_of_all _ fun x ↦ (measurable_coord_continuous i).comp x.2.2.continuous
    · refine ⟨hπ.ae (hcov i j).continuous, hπ.ae (hcov i j).zero, hπ.ae (hcov i j).hasLocallyFiniteVariation,
        isLocalMartingale_of_ae_eq hcF (isLocalMartingale_coord_mul hreg hκ h1 h2 i j) ?_⟩
      filter_upwards [hcn'] with x hx t
      change x.2.2 t i * x.2.2 t j - C t (π x) i j = x.2.2 t i * x.2.2 t j - c (π x) t i j
      rw [hx.1 t]
  obtain ⟨⟨hrc, hcF, hle⟩, -⟩ := Kallenberg.augmentation_isLeast 𝓡 (P ⊗ₘ κ)
  refine ⟨Ω', inferInstance, P', 𝓖, 𝓡.augmentation (P ⊗ₘ κ), π, W, ζ, hP', e, hrc, hcF, hmono hraw, fun D hD ↦ hle 0 D (le_sup_left (a := m.comap Prod.fst) D hD),
    ⟨⟨⟨hζ.measurable, ae_of_all _ hζ.isBoundedlyFinite⟩, ?_⟩, ae_of_all _ fun x ↦ (SiteKernel.valid_iff.1 (valid_clean x.2.1)).2.2⟩,
    ae_noise_zero hreg hκ, ?_⟩
  · have h : ∀ᵐ x ∂(P ⊗ₘ κ), (clean x.2.1).IsPointMeasure := by
      refine Measure.ae_compProd_of_ae_ae ((measurable_clean.comp (measurable_fst.comp measurable_snd)) Internal.PointProcesses.measurableSet_isPointMeasure)
        (ae_of_all _ fun ω ↦ ?_)
      rw [hκ ω]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_isPointMeasure_clean (hreg.valid ω))
    exact h
  · rintro F (rfl | hF)
    · exact key (fun t ↦ sup_le_sup (MeasurableSpace.comap_mono (𝓕.le t)) le_rfl) (fun _ ↦ le_rfl) rfl
    · exact key (𝓢 := 𝓡) (fun _ ↦ le_rfl) hraw hF

end Noise

end Kallenberg.Internal.Semimartingales.NoiseSpace
