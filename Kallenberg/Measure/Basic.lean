/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.UnifTight
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.Egorov

/-! # Measurable functions and integration

[kallenberg2021], Chapter 1.

Statements of Chapter 1 that follow from Mathlib by a short argument. The other results of the
chapter are in `Kallenberg.Measure.Supplements` and `Kallenberg.Measure.Integration`. -/

public section

open Filter Function Set TopologicalSpace
open scoped ENNReal MeasureTheory Topology
open Filter Function Set MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction

namespace Kallenberg

/-- [kallenberg2021], Theorem 1.1. Mathlib's `DynkinSystem` uses
complements and disjoint countable unions in place of the book's proper differences and
increasing unions. -/
theorem monotone_class_of_isPiSystem {α : Type*} {C : Set (Set α)}
    (D : MeasurableSpace.DynkinSystem α) (hC : IsPiSystem C) (hCD : ∀ s ∈ C, D.Has s) :
    ∀ s, MeasurableSet[MeasurableSpace.generateFrom C] s → D.Has s := by
  intro s hs
  rw [MeasurableSpace.DynkinSystem.generateFrom_eq hC] at hs
  exact MeasurableSpace.DynkinSystem.generate_le D hCD s hs

/-- [kallenberg2021], Lemma 1.2. Separable metric spaces are second countable;
their Borel product measurable space is Mathlib's `MeasurableSpace.pi`. -/
theorem borel_countable_pi {S : ℕ → Type*} [∀ n, MetricSpace (S n)]
    [∀ n, SeparableSpace (S n)] [∀ n, MeasurableSpace (S n)] [∀ n, BorelSpace (S n)] :
    borel (∀ n, S n) = MeasurableSpace.pi := by
  exact BorelSpace.measurable_eq.symm

/-- [kallenberg2021], Lemma 1.4. -/
theorem measurable_iff_preimage_mem_of_generateFrom {α β : Type*} [MeasurableSpace α]
    {C : Set (Set β)} {f : α → β} :
    @Measurable α β _ (MeasurableSpace.generateFrom C) f ↔
      ∀ s ∈ C, MeasurableSet (f ⁻¹' s) := by
  constructor
  · exact fun hf s hs => hf (MeasurableSpace.measurableSet_generateFrom hs)
  · exact measurable_generateFrom

/-- [kallenberg2021], Lemma 1.6. The subtype measurable space is the comap by
the inclusion, identifying the subspace Borel σ-field. -/
theorem borel_subtype_eq_comap {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] (A : Set α) :
    (inferInstance : MeasurableSpace A) = borel A := by
  exact BorelSpace.measurable_eq

/-- [kallenberg2021], Theorem 1.8(i). Mathlib's Hilbert cube is
`ℕ → Set.Icc 0 1`, and an embedding is identified with a homeomorphism onto its range. -/
theorem polish_homeomorph_borel_subset_hilbert_cube (S : Type*) [TopologicalSpace S]
    [PolishSpace S] :
    ∃ B : Set (ℕ → Set.Icc (0 : ℝ) 1), MeasurableSet B ∧ Nonempty (S ≃ₜ B) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable S
  obtain ⟨F, hF⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := S)
  exact ⟨range F, MeasureTheory.measurableSet_range_of_continuous_injective
    hF.continuous hF.injective, ⟨hF.toHomeomorph⟩⟩

/-- [kallenberg2021], Lemma 1.9. -/
theorem measurable_pi_iff_coordinates {ι Ω : Type*} {S : ι → Type*} [MeasurableSpace Ω]
    [∀ i, MeasurableSpace (S i)] (f : ∀ i, Ω → S i) :
    Measurable (fun ω i => f i ω) ↔ ∀ i, Measurable (f i) := by
  exact measurable_pi_iff

/-- [kallenberg2021], Lemma 1.10. The book's extended real line is Mathlib's
`EReal`. -/
theorem measurable_bounds_and_limits {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → EReal}
    (hf : ∀ n, Measurable (f n)) :
    (Measurable fun x => ⨆ n, f n x) ∧ (Measurable fun x => ⨅ n, f n x) ∧
      (Measurable fun x => limsup (fun n => f n x) atTop) ∧
      Measurable fun x => liminf (fun n => f n x) atTop := by
  exact ⟨Measurable.iSup hf, Measurable.iInf hf, Measurable.limsup hf, Measurable.liminf hf⟩

/-- [kallenberg2021], Lemma 1.11(i). -/
theorem measurableSet_convergence {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [SeparableSpace S] [CompleteSpace S] [MeasurableSpace S] [BorelSpace S]
    {f : ℕ → Ω → S} (hf : ∀ n, Measurable (f n)) :
    MeasurableSet {ω | ∃ c, Tendsto (fun n => f n ω) atTop (𝓝 c)} := by
  exact MeasureTheory.measurableSet_exists_tendsto hf

/-- [kallenberg2021], Lemma 1.11(ii). Pointwise convergence is convergence for
the product topology on the function space. -/
theorem measurable_of_pointwise_tendsto {Ω S : Type*} [MeasurableSpace Ω] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {f : ℕ → Ω → S} {g : Ω → S}
    (hf : ∀ n, Measurable (f n))
    (hlim : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) : Measurable g := by
  exact measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.mpr hlim)

/-- [kallenberg2021], Lemma 1.12. We use nonnegative extended real values;
`eapprox_lt_top` shows that each simple approximation is finite-valued. -/
theorem exists_simple_measurable_mono_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    ∃ F : ℕ → MeasureTheory.SimpleFunc Ω ℝ≥0∞, Monotone F ∧
      (∀ n x, F n x < ∞) ∧ ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
  exact ⟨MeasureTheory.SimpleFunc.eapprox f, MeasureTheory.SimpleFunc.monotone_eapprox f,
    MeasureTheory.SimpleFunc.eapprox_lt_top f, MeasureTheory.SimpleFunc.tendsto_eapprox hf⟩

/-- [kallenberg2021], Lemma 1.13(i). Products and linear combinations of
measurable real-valued functions are measurable, without any hypothesis on `g`. -/
theorem measurable_mul_and_linear_combination {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (a b : ℝ) :
    Measurable (fun x => f x * g x) ∧ Measurable (fun x => a * f x + b * g x) := by
  exact ⟨hf.mul hg, (measurable_const.mul hf).add (measurable_const.mul hg)⟩

/-- [kallenberg2021], Lemma 1.13(ii). The quotient is stated with the book's
nonzero-denominator hypothesis; Mathlib proves measurable division more generally. -/
theorem measurable_div_of_ne_zero {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (_hg0 : ∀ x, g x ≠ 0) :
    Measurable fun x => f x / g x := by
  exact hf.div hg

/-- [kallenberg2021], Lemma 1.15(i). Increasing convergence of sets and of their
measures is expressed by monotonicity, a union, and `Tendsto`. This generalizes the book's
statement: the sets need not be measurable. -/
theorem tendsto_measure_of_monotone {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (A : ℕ → Set Ω) (a : Set Ω)
    (hA : Monotone A) (hunion : ⋃ n, A n = a) :
    Tendsto (fun n => μ (A n)) atTop (𝓝 (μ a)) := by
  simpa only [Function.comp_def, hunion] using
    MeasureTheory.tendsto_measure_iUnion_atTop (μ := μ) hA

/-- [kallenberg2021], Lemma 1.15(ii). -/
theorem tendsto_measure_of_antitone {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (A : ℕ → Set Ω) (a : Set Ω)
    (hmeas : ∀ n, MeasurableSet (A n)) (hA : Antitone A) (hinter : ⋂ n, A n = a)
    (hfin : μ (A 0) ≠ ∞) :
    Tendsto (fun n => μ (A n)) atTop (𝓝 (μ a)) := by
  simpa only [Function.comp_def, hinter] using
    MeasureTheory.tendsto_measure_iInter_atTop (μ := μ)
      (fun n => (hmeas n).nullMeasurableSet) hA ⟨0, hfin⟩

/-- [kallenberg2021], Lemma 1.18. Bounded measures are represented by
`IsFiniteMeasure`; the whole-space equality required by Mathlib follows from `univ ∈ C`. -/
theorem finite_measure_ext_iff_of_isPiSystem {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    [MeasureTheory.IsFiniteMeasure ν] {C : Set (Set Ω)}
    (hC : IsPiSystem C) (huniv : Set.univ ∈ C)
    (hgen : (inferInstance : MeasurableSpace Ω) = MeasurableSpace.generateFrom C) :
    μ = ν ↔ ∀ A ∈ C, μ A = ν A := by
  constructor
  · exact fun h A _ => congrArg (fun ρ : MeasureTheory.Measure Ω => ρ A) h
  · intro h
    exact MeasureTheory.ext_of_generate_finite C hgen hC h (h univ huniv)

/-- [kallenberg2021], Lemma 1.20. Nonnegative functions and their integrals
are valued in `ℝ≥0∞`; for a monotone sequence, the book's limit is written as its supremum. -/
theorem simple_lintegral_le_iSup_of_monotone {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {f : Ω → ℝ≥0∞}
    (F : ℕ → MeasureTheory.SimpleFunc Ω ℝ≥0∞) (G : MeasureTheory.SimpleFunc Ω ℝ≥0∞)
    (hF : Monotone F) (hFf : (fun x => ⨆ n, F n x) = f) (hGf : ∀ x, G x ≤ f x) :
    G.lintegral μ ≤ ⨆ n, (F n).lintegral μ := by
  calc
    G.lintegral μ = ∫⁻ x, G x ∂μ := (G.lintegral_eq_lintegral μ).symm
    _ ≤ ∫⁻ x, f x ∂μ := MeasureTheory.lintegral_mono hGf
    _ = ∫⁻ x, ⨆ n, F n x ∂μ := by rw [hFf]
    _ = ⨆ n, ∫⁻ x, F n x ∂μ :=
      MeasureTheory.lintegral_iSup (fun n => (F n).measurable) hF
    _ = ⨆ n, (F n).lintegral μ := by simp only [MeasureTheory.SimpleFunc.lintegral_eq_lintegral]

/-- [kallenberg2021], Theorem 1.21. The book's increasing limit is
represented by a pointwise supremum of `ℝ≥0∞`-valued functions. -/
theorem monotone_convergence {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (hmono : Monotone f) :
    Tendsto (fun n => ∫⁻ x, f n x ∂μ) atTop (𝓝 (∫⁻ x, ⨆ n, f n x ∂μ)) := by
  rw [MeasureTheory.lintegral_iSup hf hmono]
  exact tendsto_atTop_iSup fun _ _ h => MeasureTheory.lintegral_mono fun x => hmono h x

/-- [kallenberg2021], Lemma 1.22. The book's nonnegative integral is
Mathlib's `lintegral` into `ℝ≥0∞`. -/
theorem fatou {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    ∫⁻ x, liminf (fun n => f n x) atTop ∂μ ≤
      liminf (fun n => ∫⁻ x, f n x ∂μ) atTop :=
  MeasureTheory.lintegral_liminf_le hf

/-- [kallenberg2021], Lemma 1.24. The pushforward `μ ∘ f⁻¹` is
`Measure.map f μ`, and existence is expressed by `Integrable`. -/
theorem change_of_variables {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (μ : MeasureTheory.Measure Ω) {f : Ω → S} (hf : Measurable f)
    {g : S → ℝ} (hg : Measurable g) :
    (Integrable (g ∘ f) μ ↔ Integrable g (μ.map f)) ∧
      (∫ x, g (f x) ∂μ = ∫ y, g y ∂(μ.map f)) := by
  constructor
  · exact (MeasureTheory.integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable).symm
  · exact (MeasureTheory.integral_map hf.aemeasurable hg.aestronglyMeasurable).symm

/-- [kallenberg2021], Lemma 1.25. Nonnegative real densities are
represented by `ℝ≥0`, whose scalar action on `ℝ` is multiplication. -/
theorem withDensity_integral {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {f : α → ℝ≥0} (hf : Measurable f) (g : α → ℝ) :
    (Integrable (fun x => f x • g x) μ ↔ Integrable g (μ.withDensity fun x => f x)) ∧
      (∫ x, f x • g x ∂μ = ∫ x, g x ∂(μ.withDensity fun x => f x)) := by
  constructor
  · exact (MeasureTheory.integrable_withDensity_iff_integrable_smul hf).symm
  · exact (integral_withDensity_eq_integral_smul hf g).symm

/-- [kallenberg2021], Lemma 1.26. Nonnegative measurable functions are
encoded directly as `ℝ≥0∞`-valued functions. -/
theorem integral_eq_zero_iff_ae_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {f : α → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ) = 0 ↔ f =ᵐ[μ] 0 :=
  MeasureTheory.lintegral_eq_zero_iff hf

/-- [kallenberg2021], Lemma 1.28. Nonnegative real-valued integrands are
encoded in `ℝ≥0∞`; the first coordinate is integrated. -/
theorem measurable_sections {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {μ : MeasureTheory.Measure S} [MeasureTheory.SFinite μ]
    {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    (∀ t, Measurable fun s => f (s, t)) ∧ Measurable fun t => ∫⁻ s, f (s, t) ∂μ := by
  exact ⟨fun _ => hf.comp measurable_prodMk_right, hf.lintegral_prod_left'⟩

/-- [kallenberg2021], Theorem 1.29(i). The product measurable space and
`Measure.prod` implement the book's product measure. -/
theorem existsUnique_product_measure {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ : MeasureTheory.Measure S) (ν : MeasureTheory.Measure T)
    [MeasureTheory.SigmaFinite μ] [MeasureTheory.SigmaFinite ν] :
    ∃! ρ : MeasureTheory.Measure (S × T), ∀ s t, MeasurableSet s → MeasurableSet t →
      ρ (s ×ˢ t) = μ s * ν t := by
  refine ⟨μ.prod ν, fun s t _ _ => MeasureTheory.Measure.prod_prod s t, ?_⟩
  intro ρ hρ
  exact (MeasureTheory.Measure.prod_eq fun s t hs ht => hρ s t hs ht).symm

/-- [kallenberg2021], Theorem 1.29(ii). Finite unsigned integral of the
absolute value is expressed by Bochner integrability. -/
theorem fubini_iterated_integral {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {μ : MeasureTheory.Measure S} {ν : MeasureTheory.Measure T}
    [MeasureTheory.SFinite μ] [MeasureTheory.SFinite ν]
    {f : S × T → ℝ} (hf : Integrable f (μ.prod ν)) :
    (∫ z, f z ∂(μ.prod ν)) = (∫ s, ∫ t, f (s, t) ∂ν ∂μ) ∧
      (∫ z, f z ∂(μ.prod ν)) = (∫ t, ∫ s, f (s, t) ∂μ ∂ν) := by
  exact ⟨MeasureTheory.integral_prod f hf, MeasureTheory.integral_prod_symm f hf⟩

/-- [kallenberg2021], Theorem 1.31(iii). The function-space form is
stated for `ℝ≥0∞`, with the book's `p`-th power sum of norms on the right. -/
theorem minkowski_le_one {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    (∫⁻ a, (f a + g a) ^ p ∂μ) ^ (1 / p) ≤
      ((∫⁻ a, f a ^ p ∂μ) + (∫⁻ a, g a ^ p ∂μ)) ^ (1 / p) := by
  rw [← MeasureTheory.lintegral_add_left' (hf.pow_const p)]
  gcongr with a
  exact ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1

/-- [kallenberg2021], Theorem 1.35. Almost-everywhere equality in the
book is equality in the quotient space `Lp`; the result is stated in the same
form for any real Hilbert space. -/
theorem orthogonal_decomposition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (M : Submodule ℝ E)
    (hM : IsClosed (M : Set E)) (f : E) :
    ∃ g ∈ M, ∃ h ∈ Mᗮ, f = g + h ∧
      ∀ g' ∈ M, ∀ h' ∈ Mᗮ, f = g' + h' → g' = g ∧ h' = h := by
  let : CompleteSpace M := hM.completeSpace_coe
  obtain ⟨g, hg, h, hh, hf⟩ := M.exists_add_mem_mem_orthogonal f
  refine ⟨g, hg, h, hh, hf, ?_⟩
  intro g' hg' h' hh' hf'
  have hdM : g' - g ∈ M := M.sub_mem hg' hg
  have hdO : g' - g ∈ Mᗮ := by
    have heq : g' + h' = g + h := hf'.symm.trans hf
    have heq'' : g' - g = h - h' := by
      rw [sub_eq_sub_iff_add_eq_add]
      simpa [add_comm] using heq
    rw [heq'']
    exact Mᗮ.sub_mem hh hh'
  have hd0 : g' - g = 0 := by
    have hi : inner ℝ (g' - g) (g' - g) = 0 := M.inner_left_of_mem_orthogonal hdM hdO
    exact inner_self_eq_zero.mp hi
  have hgg : g' = g := sub_eq_zero.mp hd0
  subst g'
  have heq : g + h' = g + h := hf'.symm.trans hf
  exact ⟨rfl, add_left_cancel heq⟩

/-- [kallenberg2021], Lemma 1.36. Bounded measure is translated to
`IsFiniteMeasure`; on metric spaces the required regularity is an instance. -/
theorem bounded_measure_regularity {α : Type*} [MetricSpace α] [MeasurableSpace α]
    [BorelSpace α] (μ : MeasureTheory.Measure α) [IsFiniteMeasure μ]
    {B : Set α} (hB : MeasurableSet B) :
    μ B = (⨆ F, ⨆ (_ : F ⊆ B), ⨆ (_ : IsClosed F), μ F) ∧
      μ B = (⨅ G, ⨅ (_ : B ⊆ G), ⨅ (_ : IsOpen G), μ G) := by
  exact ⟨hB.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ B),
    Set.measure_eq_iInf_isOpen B μ⟩

/-- [kallenberg2021], Lemma 1.37. Convergence of the book's `L^p` norms
is expressed equivalently by convergence to zero of the integrals of the `p`-th
powers of the errors. -/
theorem boundedContinuous_denseLp {α : Type*} [MetricSpace α] [MeasurableSpace α]
    [BorelSpace α] {μ : MeasureTheory.Measure α} [IsFiniteMeasure μ]
    {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∃ g : ℕ → (α →ᵇ ℝ), (∀ n, MemLp (g n) (ENNReal.ofReal p) μ) ∧
      Tendsto (fun n => ∫ x, ‖f x - g n x‖ ^ p ∂μ) atTop (𝓝 0) := by
  choose g hg using fun n : ℕ => hf.exists_boundedContinuous_integral_rpow_sub_le hp
    (ε := (n + 1 : ℝ)⁻¹) (by positivity)
  refine ⟨g, fun n => (hg n).2, squeeze_zero (fun n => integral_nonneg fun x => ?_) (fun n => (hg n).1)
    (by simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))⟩
  positivity

/-- [kallenberg2021], Lemma 1.38. Egorov's exceptional set is `t`; its
complement is the book's set on which convergence is uniform. -/
theorem egorov {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    [MeasureTheory.IsFiniteMeasure μ] {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hfg : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t, MeasurableSet t ∧ μ t ≤ ε ∧ TendstoUniformlyOn f g atTop tᶜ := by
  exact MeasureTheory.tendstoUniformlyOn_of_ae_tendsto_of_measurable_edist'
    (fun n => (hf n).edist hg) (Filter.Eventually.of_forall hfg) hε

end Kallenberg
