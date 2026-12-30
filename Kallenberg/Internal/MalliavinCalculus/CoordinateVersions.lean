/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosKernels
public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.ZeroGradient
import all Kallenberg.Internal.MalliavinCalculus.ZeroGradient -- private `isIsonormal_congr_ae`, `exists_smoothCylinderDerivative_modification`
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.MeasurableSpace.EventuallyMeasurable
import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Measurable coordinates and transport of graphs

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.KernelIntegrals`.

The coordinates of an isonormal process may be replaced by measurable versions. Measurability up to
null sets for the σ-field of the process, and the graphs of the derivative and of the divergence, do
not change under such a replacement. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

/-! ### Measurability up to null sets -/

section Transfer

variable {α : Type*} {m₀ : MeasurableSpace α} {μ : Measure α}
variable {E : Type*} [NormedAddCommGroup E]

/-- A simple function for the σ-field `G` completed by null sets is almost everywhere equal to a
strongly `G`-measurable function. -/
private theorem exists_stronglyMeasurable_ae_eq_simpleFunc (G : MeasurableSpace α)
    (s : @SimpleFunc α (eventuallyMeasurableSpace G (ae μ)) E) :
    ∃ g : α → E, StronglyMeasurable[G] g ∧ (s : α → E) =ᵐ[μ] g := by
  classical
  have hs (y : E) : ∃ t, MeasurableSet[G] t ∧ (s : α → E) ⁻¹' {y} =ᵐ[μ] t :=
    @SimpleFunc.measurableSet_fiber α E (eventuallyMeasurableSpace G (ae μ)) s y
  choose t ht hst using hs
  let R : Finset E := @SimpleFunc.range α E (eventuallyMeasurableSpace G (ae μ)) s
  refine ⟨fun x ↦ ∑ y ∈ R, (t y).indicator (fun _ ↦ y) x, ?_, ?_⟩
  · refine Finset.stronglyMeasurable_fun_sum R fun y _ ↦ ?_
    exact (stronglyMeasurable_const : StronglyMeasurable[G] fun _ : α ↦ y).indicator (ht y)
  · have hall : ∀ᵐ x ∂μ, ∀ y ∈ R, (x ∈ (s : α → E) ⁻¹' {y} ↔ x ∈ t y) :=
      (ae_ball_iff R.countable_toSet).2 fun y _ ↦ (hst y).mem_iff
    filter_upwards [hall] with x hx
    have hxR : s x ∈ R := @SimpleFunc.mem_range_self α E (eventuallyMeasurableSpace G (ae μ)) s x
    rw [Finset.sum_eq_single_of_mem (s x) hxR]
    · rw [Set.indicator_of_mem ((hx _ hxR).1 rfl)]
    · intro y hy hne
      exact Set.indicator_of_notMem (fun h ↦ hne ((hx y hy).2 h).symm) _

/-- Almost everywhere strong measurability passes to a σ-field that contains the first one up to
null sets. -/
private theorem aestronglyMeasurable_of_le_eventually [CompleteSpace E] {F G : MeasurableSpace α}
    (hFG : F ≤ eventuallyMeasurableSpace G (ae μ)) {f : α → E} (hf : AEStronglyMeasurable[F] f μ) :
    AEStronglyMeasurable[G] f μ := by
  obtain ⟨g, hg, hfg⟩ := hf
  have hg' : StronglyMeasurable[eventuallyMeasurableSpace G (ae μ)] g := hg.mono hFG
  obtain ⟨s, hs⟩ := hg'
  choose a ha hsa using fun n ↦ exists_stronglyMeasurable_ae_eq_simpleFunc G (s n)
  refine ⟨fun x ↦ limUnder atTop fun n ↦ a n x, StronglyMeasurable.limUnder ha, ?_⟩
  filter_upwards [hfg, ae_all_iff.2 hsa] with x hx hax
  have hlim : Tendsto (fun n ↦ a n x) atTop (𝓝 (g x)) := by
    simpa only [hax] using hs x
  rw [hx, hlim.limUnder_eq]

end Transfer

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
variable {H : Type v}

/-- The σ-field of a process is contained, up to null sets, in that of every process with almost
surely equal coordinates. -/
private theorem processMeasurableSpace_le_eventually {ζ Z : H → Ω → ℝ} (e : ∀ h, ζ h =ᵐ[P] Z h) :
    processMeasurableSpace ζ ≤ eventuallyMeasurableSpace (processMeasurableSpace Z) (ae P) := by
  refine iSup_le fun h ↦ ?_
  have hZ : Measurable[processMeasurableSpace Z] (Z h) :=
    measurable_iff_comap_le.2 (le_iSup (fun k : H ↦ MeasurableSpace.comap (Z k) inferInstance) h)
  exact (hZ.eventuallyMeasurable_of_eventuallyEq (e h)).comap_le

/-- The same inclusion for the product with a σ-field of parameters. -/
private theorem prod_processMeasurableSpace_le_eventually {S : Type*} [MeasurableSpace S] {ν : Measure S} [SFinite P]
    {ζ Z : H → Ω → ℝ} (e : ∀ h, ζ h =ᵐ[P] Z h) :
    (inferInstance : MeasurableSpace S).prod (processMeasurableSpace ζ) ≤
      eventuallyMeasurableSpace ((inferInstance : MeasurableSpace S).prod (processMeasurableSpace Z)) (ae (ν.prod P)) := by
  refine sup_le ?_ ?_
  · exact le_sup_left.trans le_eventuallyMeasurableSpace
  · rintro A ⟨B, hB, rfl⟩
    obtain ⟨t, ht, hBt⟩ := processMeasurableSpace_le_eventually e B hB
    exact ⟨Prod.snd ⁻¹' t, le_sup_right (a := MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace S)) _ ⟨t, ht, rfl⟩,
      Measure.quasiMeasurePreserving_snd.preimage_ae_eq hBt⟩

/-- A function has a version measurable for the σ-field of a process exactly when it has one for the
σ-field of any process with almost surely equal coordinates. -/
theorem CoordinateVersions.small {ζ Z : H → Ω → ℝ} {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : Ω → E}
    (e : ∀ h, ζ h =ᵐ[P] Z h) :
    AEStronglyMeasurable[processMeasurableSpace ζ] f P ↔ AEStronglyMeasurable[processMeasurableSpace Z] f P :=
  ⟨aestronglyMeasurable_of_le_eventually (processMeasurableSpace_le_eventually e),
    aestronglyMeasurable_of_le_eventually (processMeasurableSpace_le_eventually fun h ↦ (e h).symm)⟩

/-- Joint measurability up to null sets, for a parameter and the σ-field of a process, does not
change when the coordinates of the process are replaced by almost surely equal ones. -/
theorem CoordinateVersions.prod {ζ Z : H → Ω → ℝ} {S : Type*} [MeasurableSpace S] {ν : Measure S} [SigmaFinite ν]
    [IsProbabilityMeasure P] {f : S × Ω → ℝ} (e : ∀ h, ζ h =ᵐ[P] Z h) :
    AEStronglyMeasurable[(inferInstance : MeasurableSpace S).prod (processMeasurableSpace ζ)] f (ν.prod P) ↔
      AEStronglyMeasurable[(inferInstance : MeasurableSpace S).prod (processMeasurableSpace Z)] f (ν.prod P) :=
  ⟨aestronglyMeasurable_of_le_eventually (prod_processMeasurableSpace_le_eventually e),
    aestronglyMeasurable_of_le_eventually (prod_processMeasurableSpace_le_eventually fun h ↦ (e h).symm)⟩

/-- Membership in `Lᵖ` of the process does not change with the versions of the coordinates. -/
private theorem memGaussianLp_iff {ζ Z : H → Ω → ℝ} {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : Ω → E}
    {p : ℝ≥0∞} (e : ∀ h, ζ h =ᵐ[P] Z h) : MemGaussianLp ζ f p P ↔ MemGaussianLp Z f p P :=
  and_congr_right fun _ ↦ CoordinateVersions.small e

/-- Replacing the approximating functions by almost everywhere equal ones keeps the convergence in
`Lᵖ`. -/
private theorem tendsto_eLpNorm_sub_congr {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {f g : ℕ → Ω → E} {l : Ω → E}
    (hfg : ∀ n, g n =ᵐ[P] f n) (hf : Tendsto (fun n ↦ eLpNorm (fun ω ↦ f n ω - l ω) p P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ g n ω - l ω) p P) atTop (𝓝 0) := by
  refine hf.congr fun n ↦ eLpNorm_congr_ae ?_
  filter_upwards [hfg n] with ω hω
  rw [hω]

/-! ### Isonormal processes and their graphs -/

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ Z : H → Ω → ℝ}

/-- Every isonormal process has a version with measurable coordinates, and this version is
isonormal. -/
theorem CoordinateVersions.exists_measurable_version (hζ : IsIsonormal ζ P) :
    ∃ Z : H → Ω → ℝ, IsIsonormal Z P ∧ (∀ h, Measurable (Z h)) ∧ ∀ h, ζ h =ᵐ[P] Z h := by
  have hm (h : H) : AEMeasurable (ζ h) P := hζ.isGaussianProcess.aemeasurable h
  exact ⟨fun h ↦ (hm h).mk (ζ h), isIsonormal_congr_ae hζ fun h ↦ (hm h).ae_eq_mk, fun h ↦ (hm h).measurable_mk,
    fun h ↦ (hm h).ae_eq_mk⟩

private theorem hasMalliavinDerivative_of_ae_eq [CompleteSpace H] (e : ∀ h, ζ h =ᵐ[P] Z h) {p : ℝ≥0∞} {x : Ω → ℝ}
    {U : Ω → H} (hx : HasMalliavinDerivative ζ P p x U) : HasMalliavinDerivative Z P p x U := by
  obtain ⟨hxm, hUm, xs, Us, hs, hxs, hUs⟩ := hx
  choose ys Vs hys hy hV using fun n ↦ exists_smoothCylinderDerivative_modification (P := P) (hs n) e
  exact ⟨(memGaussianLp_iff e).1 hxm, (memGaussianLp_iff e).1 hUm, ys, Vs, hys,
    tendsto_eLpNorm_sub_congr hy hxs, tendsto_eLpNorm_sub_congr hV hUs⟩

/-- The graph of the Malliavin derivative does not change when the coordinates are replaced by
almost surely equal ones. -/
theorem CoordinateVersions.derivative [CompleteSpace H] (e : ∀ h, ζ h =ᵐ[P] Z h) {p : ℝ≥0∞} {x : Ω → ℝ} {U : Ω → H} :
    HasMalliavinDerivative ζ P p x U ↔ HasMalliavinDerivative Z P p x U :=
  ⟨hasMalliavinDerivative_of_ae_eq e, hasMalliavinDerivative_of_ae_eq fun h ↦ (e h).symm⟩

/-- The graph of the divergence does not change when the coordinates are replaced by almost surely
equal ones. -/
theorem CoordinateVersions.divergence [CompleteSpace H] (e : ∀ h, ζ h =ᵐ[P] Z h) {U : Ω → H} {y : Ω → ℝ} :
    HasDivergence ζ P U y ↔ HasDivergence Z P U y := by
  unfold HasDivergence
  rw [memGaussianLp_iff e, memGaussianLp_iff e]
  simp only [CoordinateVersions.derivative e]

private theorem exists_smoothHilbertValuedDerivative_modification {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] (e : ∀ h, ζ h =ᵐ[P] Z h) {Y : Ω → K} {W : Ω → UniformSpace.Completion (H ⊗[ℝ] K)}
    (hY : IsSmoothHilbertValuedDerivative ζ Y W) :
    ∃ Y' W', IsSmoothHilbertValuedDerivative Z Y' W' ∧ Y' =ᵐ[P] Y ∧ W' =ᵐ[P] W := by
  obtain ⟨n, x, U, k, hx, rfl, rfl⟩ := hY
  choose x' U' hx' hxx hUU using fun i ↦ exists_smoothCylinderDerivative_modification (P := P) (hx i) e
  refine ⟨_, _, ⟨n, x', U', k, hx', rfl, rfl⟩, ?_, ?_⟩
  · filter_upwards [ae_all_iff.2 hxx] with ω hω
    simp only [hω]
  · filter_upwards [ae_all_iff.2 hUU] with ω hω
    simp only [hω]

private theorem hasMalliavinDerivativeHilbertValued_of_ae_eq [CompleteSpace H] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] (e : ∀ h, ζ h =ᵐ[P] Z h) {p : ℝ≥0∞} {Y : Ω → K}
    {W : Ω → UniformSpace.Completion (H ⊗[ℝ] K)} (hY : HasMalliavinDerivativeHilbertValued ζ P p Y W) :
    HasMalliavinDerivativeHilbertValued Z P p Y W := by
  obtain ⟨hYm, hWm, Ys, Ws, hs, hYs, hWs⟩ := hY
  choose Ys' Ws' hs' hY' hW' using fun n ↦ exists_smoothHilbertValuedDerivative_modification (P := P) e (hs n)
  exact ⟨(memGaussianLp_iff e).1 hYm, (memGaussianLp_iff e).1 hWm, Ys', Ws', hs',
    tendsto_eLpNorm_sub_congr hY' hYs, tendsto_eLpNorm_sub_congr hW' hWs⟩

/-- The graph of the Malliavin derivative of Hilbert-valued variables does not change when the
coordinates are replaced by almost surely equal ones. -/
theorem CoordinateVersions.hilbert [CompleteSpace H] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace K] (e : ∀ h, ζ h =ᵐ[P] Z h) {p : ℝ≥0∞} {Y : Ω → K} {W : Ω → UniformSpace.Completion (H ⊗[ℝ] K)} :
    HasMalliavinDerivativeHilbertValued ζ P p Y W ↔ HasMalliavinDerivativeHilbertValued Z P p Y W :=
  ⟨hasMalliavinDerivativeHilbertValued_of_ae_eq e, hasMalliavinDerivativeHilbertValued_of_ae_eq fun h ↦ (e h).symm⟩

/-! ### Processes -/

section Processes

variable {T : Type*} [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ] [IsProbabilityMeasure P]
variable {A B : Lp ℝ 2 μ → Ω → ℝ}

private theorem isLpProcessVersion_iff (e : ∀ h, A h =ᵐ[P] B h) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} :
    IsLpProcessVersion A P X Y ↔ IsLpProcessVersion B P X Y := by
  unfold IsLpProcessVersion
  rw [CoordinateVersions.prod e, memGaussianLp_iff e]

private theorem hasMalliavinDerivativeProcess_iff (e : ∀ h, A h =ᵐ[P] B h) {x : Ω → ℝ} {U : T → Ω → ℝ} :
    HasMalliavinDerivativeProcess A P x U ↔ HasMalliavinDerivativeProcess B P x U :=
  exists_congr fun _ ↦ and_congr (CoordinateVersions.derivative e) (isLpProcessVersion_iff e)

/-- The space of square integrable processes with a two-time Malliavin derivative does not change
when the coordinates are replaced by almost surely equal ones. -/
theorem CoordinateVersions.sobolev (e : ∀ h, A h =ᵐ[P] B h) {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} {W : T → T → Ω → ℝ} :
    MemMalliavinSobolevProcess A P X Y W ↔ MemMalliavinSobolevProcess B P X Y W := by
  unfold MemMalliavinSobolevProcess
  rw [isLpProcessVersion_iff e, CoordinateVersions.prod e]
  simp only [hasMalliavinDerivativeProcess_iff e]

end Processes

end

end Kallenberg.Internal.MalliavinCalculus
