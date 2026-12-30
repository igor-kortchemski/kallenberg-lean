/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.TensorDerivatives
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-! # Auxiliary results: Representatives and dominated convergence

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.CylinderCalculus`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Bridge between the smooth graph and its closure. -/
theorem hasMalliavinDerivative_of_isSmoothCylinderDerivative {ζ : H → Ω → ℝ} {P : Measure Ω} {p : ℝ≥0∞}
    {ξ : Ω → ℝ} {U : Ω → H} (h : IsSmoothCylinderDerivative ζ ξ U)
    (hξ : MemGaussianLp ζ ξ p P)
    (hU : MemGaussianLp ζ U p P) : HasMalliavinDerivative ζ P p ξ U := by
  refine ⟨hξ, hU, fun _ ↦ ξ, fun _ ↦ U, fun _ ↦ h, ?_, ?_⟩
  · have hzero : (fun n : ℕ ↦ eLpNorm (fun ω ↦ ξ ω - ξ ω) p P) = fun _ ↦ (0 : ℝ≥0∞) := by
      funext n
      simp
    rw [hzero]
    exact tendsto_const_nhds
  · have hzero : (fun n : ℕ ↦ eLpNorm (fun ω ↦ U ω - U ω) p P) = fun _ ↦ (0 : ℝ≥0∞) := by
      funext n
      simp
    rw [hzero]
    exact tendsto_const_nhds

/-- The closed derivative graph depends only on almost-everywhere classes. -/
theorem hasMalliavinDerivative_congr {ζ : H → Ω → ℝ} {P : Measure Ω} {p : ℝ≥0∞} {ξ ξ' : Ω → ℝ}
    {U U' : Ω → H}
    (h : HasMalliavinDerivative ζ P p ξ U) (hξ : ξ =ᵐ[P] ξ') (hU : U =ᵐ[P] U') :
    HasMalliavinDerivative ζ P p ξ' U' := by
  rcases h with ⟨hξ_mem, hU_mem, ξs, Us, hS, hξs, hUs⟩
  refine ⟨⟨hξ_mem.1.ae_eq hξ, hξ_mem.2.congr hξ⟩,
    ⟨hU_mem.1.ae_eq hU, hU_mem.2.congr hU⟩, ξs, Us, hS, ?_, ?_⟩
  · have hfun : (fun n ↦ eLpNorm (fun ω ↦ ξs n ω - ξ' ω) p P) =
        (fun n ↦ eLpNorm (fun ω ↦ ξs n ω - ξ ω) p P) := by
      funext n
      refine eLpNorm_congr_ae ?_
      filter_upwards [hξ] with ω hω
      simp [hω]
    rwa [hfun]
  · have hfun : (fun n ↦ eLpNorm (fun ω ↦ Us n ω - U' ω) p P) =
        (fun n ↦ eLpNorm (fun ω ↦ Us n ω - U ω) p P) := by
      funext n
      refine eLpNorm_congr_ae ?_
      filter_upwards [hU] with ω hω
      simp [hω]
    rwa [hfun]

/-- The divergence relation depends only on almost-everywhere classes. -/
theorem hasDivergence_congr {ζ : H → Ω → ℝ} {P : Measure Ω} {Y Y' : Ω → H} {γ γ' : Ω → ℝ}
    (h : HasDivergence ζ P Y γ) (hY : Y =ᵐ[P] Y') (hγ : γ =ᵐ[P] γ') :
    HasDivergence ζ P Y' γ' := by
  rcases h with ⟨hY_mem, hγ_mem, hdual⟩
  refine ⟨⟨hY_mem.1.ae_eq hY, hY_mem.2.congr hY⟩,
    ⟨hγ_mem.1.ae_eq hγ, hγ_mem.2.congr hγ⟩, ?_⟩
  intro ξ U hξU
  have h1 := hdual ξ U hξU
  calc
    ∫ ω, inner ℝ (U ω) (Y' ω) ∂P = ∫ ω, inner ℝ (U ω) (Y ω) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hY] with ω hω
      simp [hω]
    _ = ∫ ω, ξ ω * γ ω ∂P := h1
    _ = ∫ ω, ξ ω * γ' ω ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hγ] with ω hω
      simp [hω]

/-- Check of `HasDivergence`: the zero element has divergence zero. -/
theorem hasDivergence_zero (ζ : H → Ω → ℝ) (P : Measure Ω) :
    HasDivergence ζ P (0 : Ω → H) (0 : Ω → ℝ) := by
  refine ⟨memGaussianLp_zero ζ 2 P, memGaussianLp_zero ζ 2 P, ?_⟩
  intro ξ U _
  simp

end

/-- Dominated convergence in `eLpNorm` for a sequence bounded a.e. by an `L^p` function. -/
theorem GraphLimits.dominated {Ω : Type*} {E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {P : Measure Ω} [IsFiniteMeasure P] {p : ℝ≥0∞} (hp : 1 ≤ p) (ht : p ≠ ∞)
    {X : ℕ → Ω → E} {x : Ω → E} {B : Ω → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (X n) P) (hb : MemLp B p P)
    (hle : ∀ n, ∀ᵐ w ∂P, ‖X n w‖ ≤ B w)
    (hl : ∀ᵐ w ∂P, Tendsto (fun n ↦ X n w) atTop (𝓝 (x w))) :
    Tendsto (fun n ↦ eLpNorm (X n - x) p P) atTop (𝓝 0) := by
  have hmeas : AEStronglyMeasurable x P :=
    aestronglyMeasurable_of_tendsto_ae atTop hm hl
  have hle_all : ∀ᵐ w ∂P, ∀ n, ‖X n w‖ ≤ B w := ae_all_iff.mpr hle
  have hx_bound : ∀ᵐ w ∂P, ‖x w‖ ≤ B w := by
    filter_upwards [hle_all, hl] with w hw hlim
    exact le_of_tendsto' hlim.norm hw
  have hx_mem : MemLp x p P :=
    (eLpNorm_mono_ae_real hmeas hx_bound).trans_lt hb
  have hB_ui : UnifIntegrable (fun _ : ℕ ↦ B) p P :=
    unifIntegrable_const hp ht hb
  have hX_ui : UnifIntegrable X p P := by
    rw [unifIntegrable_iff] at hB_ui ⊢
    intro ε hε
    obtain ⟨δ, hδ, hBδ⟩ := hB_ui ε hε
    refine ⟨δ, hδ, fun n s hs ↦ ?_⟩
    refine (eLpNorm_mono_ae_real ((hm n).restrict) ?_).trans (hBδ n s hs)
    exact ae_restrict_of_ae (hle n)
  exact tendsto_Lp_finite_of_tendsto_ae hp ht hm hx_mem hX_ui hl

/-- Factorization of an element of `L^p(ζ)` through the coordinate process. -/
theorem GraphLimits.factor {Ω : Type*} {I : Type*} {E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [CompleteSpace E] {P : Measure Ω} {Z : I → Ω → ℝ} (hm : ∀ i, Measurable (Z i)) {p : ℝ≥0∞}
    {X : Ω → E} (h : MemGaussianLp Z X p P) :
    ∃ F : (I → ℝ) → E, StronglyMeasurable F ∧ MemLp F p (P.map fun w i ↦ Z i w) ∧
      X =ᵐ[P] fun w ↦ F (fun i ↦ Z i w) := by
  classical
  let T : Ω → (I → ℝ) := fun w i ↦ Z i w
  obtain ⟨g, hg_strong, hXg⟩ := h.2
  have hT_meas : Measurable T := Measurable.of_eval hm
  have hpi : MeasurableSpace.comap T MeasurableSpace.pi = processMeasurableSpace Z := by
    simp only [T, processMeasurableSpace, MeasurableSpace.pi, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp, Function.comp_def]
  have hg_pi : StronglyMeasurable[MeasurableSpace.comap T MeasurableSpace.pi] g := by
    rwa [hpi]
  obtain ⟨F, hF_strong, hgF⟩ :=
    hg_pi.exists_eq_measurable_comp (mY := MeasurableSpace.pi) (f := T)
  have hg_mem : MemLp g p P := h.1.ae_eq hXg
  have hFT_mem : MemLp (F ∘ T) p P := by rwa [← hgF]
  have hF_mem : MemLp F p (P.map T) :=
    (memLp_map_measure_iff hF_strong.aestronglyMeasurable hT_meas.aemeasurable).2 hFT_mem
  refine ⟨F, hF_strong, ?_, ?_⟩
  · simpa only [T] using hF_mem
  · refine hXg.trans ?_
    rw [hgF]
    rfl

end Kallenberg.Internal.MalliavinCalculus
