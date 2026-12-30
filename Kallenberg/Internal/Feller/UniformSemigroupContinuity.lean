/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Markov.ProcessLaws

/-! # Auxiliary results ([kallenberg2021], 17.3: strong continuity (F3))

Lemmas for the proofs of the statements of `Kallenberg.Feller.Properties`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.Feller

/-! ### The bounded metric `min (dist x y) 1` -/

/-- The bounded metric `min (dist x y) 1` on a metric space. -/
private abbrev distCap {S : Type*} [MetricSpace S] (x y : S) : ℝ := min (dist x y) 1

private lemma distCap_nonneg {S : Type*} [MetricSpace S] (x y : S) : 0 ≤ distCap x y :=
  le_min dist_nonneg zero_le_one

private lemma distCap_le_one {S : Type*} [MetricSpace S] (x y : S) : distCap x y ≤ 1 :=
  min_le_right _ _

private lemma distCap_le_dist {S : Type*} [MetricSpace S] (x y : S) : distCap x y ≤ dist x y :=
  min_le_left _ _

private lemma distCap_comm {S : Type*} [MetricSpace S] (x y : S) : distCap x y = distCap y x := by
  simp only [distCap, dist_comm]

private lemma distCap_ge_of_le {S : Type*} [MetricSpace S] {x y : S} {d : ℝ}
    (hd1 : d ≤ 1) (hd : d ≤ dist x y) : d ≤ distCap x y :=
  le_min hd hd1

private lemma distCap_triangle {S : Type*} [MetricSpace S] (x y z : S) :
    distCap x z ≤ distCap x y + distCap y z := by
  rcases le_total (dist x y) 1 with h1 | h1
  · rcases le_total (dist y z) 1 with h2 | h2
    · simp only [distCap, min_eq_left h1, min_eq_left h2]
      exact le_trans (min_le_left _ _) (dist_triangle x y z)
    · have hy : distCap y z = 1 := min_eq_right h2
      have hxy := distCap_nonneg x y
      have hxz := distCap_le_one x z
      linarith
  · have hx : distCap x y = 1 := min_eq_right h1
    have hy := distCap_nonneg y z
    have hxz := distCap_le_one x z
    linarith

private lemma continuous_distCap_uncurry {S : Type*} [MetricSpace S] :
    Continuous fun p : S × S => distCap p.1 p.2 := by
  change Continuous fun p : S × S => min (dist p.1 p.2) 1
  exact continuous_dist.min continuous_const

private lemma continuous_distCap_left {S : Type*} [MetricSpace S] (x : S) :
    Continuous fun y : S => distCap x y :=
  continuous_distCap_uncurry.comp (continuous_const.prodMk continuous_id)

private lemma measurable_distCap_uncurry {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] :
    Measurable fun p : S × S => distCap p.1 p.2 := by
  change Measurable fun p : S × S => min (dist p.1 p.2) 1
  exact measurable_dist.min measurable_const

private lemma measurable_distCap_left {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] (x : S) : Measurable fun y : S => distCap x y :=
  (continuous_distCap_left x).measurable

private lemma dist_eq_coe_sub {s t : ℝ≥0} (h : s ≤ t) : dist s t = ((t - s : ℝ≥0) : ℝ) := by
  rw [NNReal.dist_eq]
  have hle : (s : ℝ) ≤ t := by exact_mod_cast h
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  exact (NNReal.coe_sub h).symm

private lemma dist_toNNReal_eq_sub {s t : ℝ≥0} (h : s ≤ t) : Real.toNNReal (dist s t) = t - s := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ dist_nonneg]
  exact dist_eq_coe_sub h

private lemma dist_toNNReal_zero_left (h : ℝ≥0) : Real.toNNReal (dist (0 : ℝ≥0) h) = h := by
  apply NNReal.eq
  rw [Real.coe_toNNReal _ dist_nonneg, NNReal.dist_eq]
  simp

/-! ### Laws of the process at two times -/

private lemma measurable_X
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S}
    {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)} {P : ∀ x, Measure (Ω x)}
    {𝓕 : ∀ x, Filtration ℝ≥0 (m x)} {X : ∀ x, ℝ≥0 → Ω x → S}
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (x : S) (t : ℝ≥0) : Measurable (X x t) :=
  (hX x).adapted t |>.mono ((𝓕 x).le t) le_rfl

private lemma law_eq
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S}
    {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)} {P : ∀ x, Measure (Ω x)}
    [∀ x, IsProbabilityMeasure (P x)]
    {𝓕 : ∀ x, Filtration ℝ≥0 (m x)} {X : ∀ x, ℝ≥0 → Ω x → S}
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x) (x : S) (s : ℝ≥0) :
    (P x).map (X x s) = μ s x := by
  rw [Kallenberg.Internal.Markov.map_eq_bind_initial (hX x) s, h0 x]
  exact Measure.dirac_bind (Kernel.measurable _) x

private lemma map_pair_eq_compProd
    {S : Type*} [MeasurableSpace S] {μ : ℝ≥0 → Kernel S S}
    {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)} {P : ∀ x, Measure (Ω x)}
    [∀ x, IsProbabilityMeasure (P x)]
    {𝓕 : ∀ x, Filtration ℝ≥0 (m x)} {X : ∀ x, ℝ≥0 → Ω x → S}
    (hμ : Kernel.IsTransitionSemigroup μ)
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x) (x : S) {s t : ℝ≥0} (hst : s ≤ t) :
    (P x).map (fun ω ↦ (X x s ω, X x t ω)) = (μ s x) ⊗ₘ μ (t - s) := by
  have hMt : IsMarkovKernel (μ (t - s)) := hμ.isMarkovKernel (t - s)
  have hcond : ∀ A, MeasurableSet[𝓕 x s] A →
      Measure.map (X x t) ((P x).restrict A) =
        (μ (t - s)) ∘ₘ Measure.map (X x s) ((P x).restrict A) := by
    intro A hA
    exact (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict ((𝓕 x).le s)
      ((hX x).adapted s) (measurable_X hX x t) (μ (t - s))).1 ((hX x).condProb hst) A hA
  have h := Kallenberg.Internal.Markov.map_prodMk_restrict_eq_compProd (P := P x) ((𝓕 x).le s)
    ((hX x).adapted s) (measurable_X hX x t) (μ (t - s)) hcond MeasurableSet.univ
  rw [Measure.restrict_univ, law_eq hX h0 x s] at h
  exact h

private lemma integral_distCap_pair_eq
    {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)} {P : ∀ x, Measure (Ω x)}
    [∀ x, IsProbabilityMeasure (P x)]
    {𝓕 : ∀ x, Filtration ℝ≥0 (m x)} {X : ∀ x, ℝ≥0 → Ω x → S}
    {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ)
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x)
    (x : S) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, distCap (X x s ω) (X x t ω) ∂(P x)
      = ∫ y, ∫ z, distCap y z ∂(μ (t - s) y) ∂(μ s x) := by
  have hMs : IsMarkovKernel (μ s) := hμ.isMarkovKernel s
  have hMt : IsMarkovKernel (μ (t - s)) := hμ.isMarkovKernel (t - s)
  have hmap := map_pair_eq_compProd hμ hX h0 x hst
  have hmeas : Measurable fun p : S × S => distCap p.1 p.2 := measurable_distCap_uncurry
  have hpair : Measurable fun ω : Ω x => (X x s ω, X x t ω) :=
    (measurable_X hX x s).prodMk (measurable_X hX x t)
  have hint : Integrable (fun p : S × S => distCap p.1 p.2) ((μ s x) ⊗ₘ μ (t - s)) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (distCap_nonneg p.1 p.2)]
    exact distCap_le_one p.1 p.2
  calc ∫ ω, distCap (X x s ω) (X x t ω) ∂(P x)
      = ∫ ω, (fun p : S × S => distCap p.1 p.2) (X x s ω, X x t ω) ∂(P x) := rfl
    _ = ∫ p, (fun p : S × S => distCap p.1 p.2) p
          ∂((P x).map (fun ω => (X x s ω, X x t ω))) :=
        (MeasureTheory.integral_map hpair.aemeasurable hmeas.aestronglyMeasurable).symm
    _ = ∫ p, (fun p : S × S => distCap p.1 p.2) p ∂((μ s x) ⊗ₘ μ (t - s)) := by rw [hmap]
    _ = ∫ y, ∫ z, distCap y z ∂(μ (t - s) y) ∂(μ s x) := Measure.integral_compProd hint

/-! ### The supremum `D_h = sup_x ∫ min (dist x y) 1 dμ_h(x, ·)` -/

private noncomputable def supDist {S : Type*} [MetricSpace S] [MeasurableSpace S]
    (μ : ℝ≥0 → Kernel S S) (h : ℝ≥0) : ℝ :=
  ⨆ x, ∫ y, distCap x y ∂(μ h x)

private lemma integrable_distCap_left {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S]
    {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ) (t : ℝ≥0) (x i : S) :
    Integrable (fun y : S => distCap i y) (μ t x) := by
  have ht : IsMarkovKernel (μ t) := hμ.isMarkovKernel t
  refine Integrable.of_bound (measurable_distCap_left i).aestronglyMeasurable 1
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (distCap_nonneg i y)]
  exact distCap_le_one i y

private lemma supDist_bddAbove {S : Type*} [MetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S]
    {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ) (h : ℝ≥0) :
    BddAbove (Set.range fun x => ∫ y, distCap x y ∂(μ h x)) := by
  have hh : IsMarkovKernel (μ h) := hμ.isMarkovKernel h
  refine ⟨1, ?_⟩
  rintro r ⟨x, rfl⟩
  calc ∫ y, distCap x y ∂(μ h x)
      ≤ ∫ _ : S, (1 : ℝ) ∂(μ h x) :=
        integral_mono (integrable_distCap_left hμ h x x) (integrable_const 1)
          (fun y => distCap_le_one x y)
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]

private lemma supDist_nonneg {S : Type*} [MetricSpace S] [MeasurableSpace S]
    (μ : ℝ≥0 → Kernel S S) (h : ℝ≥0) : 0 ≤ supDist μ h :=
  Real.iSup_nonneg fun x => integral_nonneg fun y => distCap_nonneg x y

private lemma integral_distCap_pair_le_supDist
    {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)} {P : ∀ x, Measure (Ω x)}
    [∀ x, IsProbabilityMeasure (P x)]
    {𝓕 : ∀ x, Filtration ℝ≥0 (m x)} {X : ∀ x, ℝ≥0 → Ω x → S}
    {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ)
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x)
    (x : S) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, distCap (X x s ω) (X x t ω) ∂(P x) ≤ supDist μ (t - s) := by
  rw [integral_distCap_pair_eq hμ hX h0 x hst]
  have hMs : IsMarkovKernel (μ s) := hμ.isMarkovKernel s
  calc ∫ y, ∫ z, distCap y z ∂(μ (t - s) y) ∂(μ s x)
      ≤ ∫ _ : S, supDist μ (t - s) ∂(μ s x) :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun y => integral_nonneg fun z => distCap_nonneg y z)
          (integrable_const _)
          (Eventually.of_forall fun y => le_ciSup (supDist_bddAbove hμ (t - s)) y)
    _ = supDist μ (t - s) := by rw [integral_const, probReal_univ, one_smul]

private lemma supDist_eq_pairSup_zero
    {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)} {P : ∀ x, Measure (Ω x)}
    [∀ x, IsProbabilityMeasure (P x)]
    {𝓕 : ∀ x, Filtration ℝ≥0 (m x)} {X : ∀ x, ℝ≥0 → Ω x → S}
    {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ)
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x) (h : ℝ≥0) :
    (⨆ x, ∫ ω, distCap (X x 0 ω) (X x h ω) ∂(P x)) = supDist μ h := by
  unfold supDist
  congr 1
  funext x
  rw [integral_distCap_pair_eq hμ hX h0 x (zero_le : (0 : ℝ≥0) ≤ h)]
  simp only [tsub_zero]
  have hMh : IsMarkovKernel (μ h) := hμ.isMarkovKernel h
  have hF : StronglyMeasurable fun y : S => ∫ z, distCap y z ∂(μ h y) :=
    StronglyMeasurable.integral_kernel_prod_right
      (f := fun y z : S => distCap y z) continuous_distCap_uncurry.stronglyMeasurable
  rw [hμ.zero, Kernel.id_apply, MeasureTheory.integral_dirac' _ _ hF]

private lemma pairSup_nonneg
    {S : Type*} [MetricSpace S] {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)}
    (P : ∀ x, Measure (Ω x)) (X : ∀ x, ℝ≥0 → Ω x → S) (s t : ℝ≥0) :
    0 ≤ ⨆ x, ∫ ω, distCap (X x s ω) (X x t ω) ∂(P x) :=
  Real.iSup_nonneg fun _ => integral_nonneg fun _ => distCap_nonneg _ _

private lemma pairSup_le_supDist
    {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)} {P : ∀ x, Measure (Ω x)}
    [∀ x, IsProbabilityMeasure (P x)]
    {𝓕 : ∀ x, Filtration ℝ≥0 (m x)} {X : ∀ x, ℝ≥0 → Ω x → S}
    {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ)
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x) (s t : ℝ≥0) :
    (⨆ x, ∫ ω, distCap (X x s ω) (X x t ω) ∂(P x)) ≤
      supDist μ (Real.toNNReal (dist s t)) := by
  refine Real.iSup_le (fun x => ?_) (supDist_nonneg μ _)
  rcases le_total s t with hst | hts
  · rw [dist_toNNReal_eq_sub hst]
    exact integral_distCap_pair_le_supDist hμ hX h0 x hst
  · have hcomm : ∫ ω, distCap (X x s ω) (X x t ω) ∂(P x)
        = ∫ ω, distCap (X x t ω) (X x s ω) ∂(P x) := by
      congr 1
      funext ω
      exact distCap_comm _ _
    rw [hcomm, dist_comm s t, dist_toNNReal_eq_sub hts]
    exact integral_distCap_pair_le_supDist hμ hX h0 x hts

/-! ### Equivalence of the right-hand side with `D_h → 0` -/

private lemma tendsto_pairSup_iff_tendsto_supDist
    {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)} {P : ∀ x, Measure (Ω x)}
    [∀ x, IsProbabilityMeasure (P x)]
    {𝓕 : ∀ x, Filtration ℝ≥0 (m x)} {X : ∀ x, ℝ≥0 → Ω x → S}
    {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ)
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x) :
    Tendsto (fun p : ℝ≥0 × ℝ≥0 ↦
        ⨆ x, ∫ ω, distCap (X x p.1 ω) (X x p.2 ω) ∂(P x))
      (comap (fun p : ℝ≥0 × ℝ≥0 ↦ dist p.1 p.2) (𝓝 0)) (𝓝 0) ↔
      Tendsto (supDist μ) (𝓝 0) (𝓝 0) := by
  have hgNN : Tendsto (fun p : ℝ≥0 × ℝ≥0 => Real.toNNReal (dist p.1 p.2))
      (comap (fun p : ℝ≥0 × ℝ≥0 => dist p.1 p.2) (𝓝 0)) (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine (Filter.tendsto_comap (f := fun p : ℝ≥0 × ℝ≥0 => dist p.1 p.2) (x := 𝓝 (0 : ℝ))).congr fun p => ?_
    symm
    conv_lhs => rw [NNReal.dist_eq]
    rw [NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _), Real.coe_toNNReal _ dist_nonneg]
  constructor
  · intro hG
    have hφ : Tendsto (fun h : ℝ≥0 => (0, h)) (𝓝 0)
        (comap (fun p : ℝ≥0 × ℝ≥0 => dist p.1 p.2) (𝓝 0)) := by
      rw [Filter.tendsto_comap_iff]
      have hcomp : ((fun p : ℝ≥0 × ℝ≥0 => dist p.1 p.2) ∘ fun h : ℝ≥0 => (0, h)) =
          fun h : ℝ≥0 => (h : ℝ) := by
        funext h
        rw [Function.comp_apply, NNReal.dist_eq]
        simp
      rw [hcomp]
      exact NNReal.continuous_coe.tendsto 0
    have h := hG.comp hφ
    have h' : Tendsto (fun h : ℝ≥0 => ⨆ x, ∫ ω, distCap (X x 0 ω) (X x h ω) ∂(P x))
        (𝓝 0) (𝓝 0) := h
    have hfun : (fun h : ℝ≥0 => ⨆ x, ∫ ω, distCap (X x 0 ω) (X x h ω) ∂(P x)) =
        supDist μ := by
      funext h
      exact supDist_eq_pairSup_zero hμ hX h0 h
    rwa [hfun] at h' 
  · intro hD
    exact squeeze_zero (fun p => pairSup_nonneg P X p.1 p.2)
      (fun p => pairSup_le_supDist hμ hX h0 p.1 p.2) (hD.comp hgNN)

/-! ### Pointwise estimate for the transition operator -/

private lemma abs_sub_le_distCap {S : Type*} [MetricSpace S] [CompactSpace S]
    (f : C(S, ℝ)) {d ε : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1)
    (huc : ∀ x y : S, dist y x < d → |f y - f x| < ε) (hε : 0 ≤ ε) (x y : S) :
    |f y - f x| ≤ ε + (2 * ‖f‖ / d) * distCap x y := by
  have hCnonneg : 0 ≤ 2 * ‖f‖ / d :=
    div_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) hd.le
  by_cases hlt : dist y x < d
  · have h1 : |f y - f x| < ε := huc x y hlt
    have h2 : 0 ≤ (2 * ‖f‖ / d) * distCap x y := mul_nonneg hCnonneg (distCap_nonneg x y)
    linarith
  · have hle : d ≤ dist y x := not_lt.mp hlt
    have hbound : |f y - f x| ≤ 2 * ‖f‖ := by
      calc |f y - f x| ≤ |f y| + |f x| := abs_sub _ _
        _ = ‖f y‖ + ‖f x‖ := by rw [Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm y) (f.norm_coe_le_norm x)
        _ = 2 * ‖f‖ := by ring
    have hcap : d ≤ distCap x y :=
      distCap_ge_of_le hd1 (by rw [dist_comm]; exact hle)
    have hmul : 2 * ‖f‖ ≤ (2 * ‖f‖ / d) * distCap x y := by
      calc 2 * ‖f‖ = (2 * ‖f‖ / d) * d := (div_mul_cancel₀ (2 * ‖f‖) hd.ne').symm
        _ ≤ (2 * ‖f‖ / d) * distCap x y := mul_le_mul_of_nonneg_left hcap hCnonneg
    linarith

private lemma abs_transitionOp_sub_le_supDist {S : Type*} [MetricSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ) (f : C(S, ℝ))
    {d ε : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (huc : ∀ x y : S, dist y x < d → |f y - f x| < ε) (hε : 0 ≤ ε) (x : S) (t : ℝ≥0) :
    |(μ t).transitionOp f x - f x| ≤ ε + (2 * ‖f‖ / d) * supDist μ t := by
  have ht : IsMarkovKernel (μ t) := hμ.isMarkovKernel t
  have hT : (μ t).transitionOp f x - f x = ∫ y, (f y - f x) ∂(μ t x) := by
    unfold Kernel.transitionOp
    have hfint : Integrable f (μ t x) := by
      refine Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun y => f.norm_coe_le_norm y)
    have hcint : Integrable (fun _ : S => f x) (μ t x) := integrable_const _
    rw [integral_sub hfint hcint, integral_const, probReal_univ, one_smul]
  rw [hT]
  have hCnonneg : 0 ≤ 2 * ‖f‖ / d :=
    div_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) hd.le
  calc |∫ y, (f y - f x) ∂(μ t x)|
      ≤ ∫ y, |f y - f x| ∂(μ t x) := abs_integral_le_integral_abs
    _ ≤ ∫ y, (ε + (2 * ‖f‖ / d) * distCap x y) ∂(μ t x) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => abs_nonneg _)
          ((integrable_const ε).add ((integrable_distCap_left hμ t x x).const_mul _))
          (Eventually.of_forall fun y => abs_sub_le_distCap f hd hd1 huc hε x y)
    _ ≤ ε + (2 * ‖f‖ / d) * supDist μ t := by
        rw [integral_add (integrable_const ε) ((integrable_distCap_left hμ t x x).const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
        have hle : ∫ y, distCap x y ∂(μ t x) ≤ supDist μ t :=
          le_ciSup (supDist_bddAbove hμ t) x
        have hmul := mul_le_mul_of_nonneg_left hle hCnonneg
        linarith

/-! ### (F3) from `D_h → 0` -/

private lemma tendstoUniformly_transitionOp_of_tendsto_supDist
    {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ)
    (hD : Tendsto (supDist μ) (𝓝 0) (𝓝 0)) :
    ∀ f : C(S, ℝ), TendstoUniformly (fun t ↦ (μ t).transitionOp f) f (𝓝 0) := by
  intro f
  rw [Metric.tendstoUniformly_iff]
  intro η hη
  let ε : ℝ := η / 4
  have hεpos : 0 < ε := by positivity
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  obtain ⟨δ0, hδ0pos, hδ0⟩ := Metric.uniformContinuous_iff.mp huc ε hεpos
  let d : ℝ := min δ0 1
  have hdpos : 0 < d := lt_min hδ0pos zero_lt_one
  have hd1 : d ≤ 1 := min_le_right _ _
  have hd_le : d ≤ δ0 := min_le_left _ _
  let C : ℝ := 2 * ‖f‖ / d
  have hCnonneg : 0 ≤ C := div_nonneg (mul_nonneg zero_le_two (norm_nonneg _)) hdpos.le
  have hεdivpos : 0 < ε / (C + 1) := div_pos hεpos (by linarith)
  have hev : ∀ᶠ t in 𝓝 0, dist (supDist μ t) 0 < ε / (C + 1) :=
    Metric.tendsto_nhds.mp hD (ε / (C + 1)) hεdivpos
  filter_upwards [hev] with t ht x
  have hsup_lt : supDist μ t < ε / (C + 1) := by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (supDist_nonneg μ t)] at ht
  have huc' : ∀ x y : S, dist y x < d → |f y - f x| < ε := by
    intro x y hyx
    have hdist : dist (f y) (f x) < ε := hδ0 (lt_of_lt_of_le hyx hd_le)
    rwa [Real.dist_eq] at hdist
  have hbound := abs_transitionOp_sub_le_supDist hμ f hdpos hd1 huc' hεpos.le x t
  have hCD : C * supDist μ t ≤ ε := by
    have h1 : C * supDist μ t ≤ C * (ε / (C + 1)) :=
      mul_le_mul_of_nonneg_left hsup_lt.le hCnonneg
    have h2 : C * (ε / (C + 1)) ≤ ε := by
      have hC1pos : 0 < C + 1 := by linarith
      have hfrac : C / (C + 1) ≤ 1 := by
        rw [div_le_one hC1pos]
        linarith
      calc C * (ε / (C + 1)) = (C / (C + 1)) * ε := by ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right hfrac hεpos.le
        _ = ε := one_mul _
    exact le_trans h1 h2
  have hηdist : dist (f x) ((μ t).transitionOp f x) < η := by
    rw [Real.dist_eq, abs_sub_comm]
    refine lt_of_le_of_lt hbound ?_
    have hsum : ε + C * supDist μ t ≤ ε + ε := by linarith
    have htwo : ε + ε = η / 2 := by
      dsimp [ε]
      ring
    linarith
  exact hηdist

/-! ### `D_h → 0` from (F3) -/

private lemma tendsto_supDist_of_tendstoUniformly
    {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    {μ : ℝ≥0 → Kernel S S} (hμ : Kernel.IsTransitionSemigroup μ)
    (hA : ∀ f : C(S, ℝ), TendstoUniformly (fun t ↦ (μ t).transitionOp f) f (𝓝 0)) :
    Tendsto (supDist μ) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  let ε : ℝ := η / 4
  have hεpos : 0 < ε := by positivity
  obtain ⟨cover, _, hcover_fin, hcover⟩ :=
    finite_cover_balls_of_compact (s := (Set.univ : Set S)) isCompact_univ hεpos
  let fi : S → C(S, ℝ) := fun i =>
    ⟨fun y => distCap i y, continuous_distCap_left i⟩
  have hev_all : ∀ᶠ t in 𝓝 0, ∀ i ∈ cover, ∀ x : S,
      dist ((fi i) x) ((μ t).transitionOp (fi i) x) < ε := by
    rw [Filter.eventually_all_finite hcover_fin]
    intro i _
    exact Metric.tendstoUniformly_iff.mp (hA (fi i)) ε hεpos
  obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp hev_all
  have hδpos' : (0 : ℝ≥0) < ⟨δ, hδpos.le⟩ := hδpos
  filter_upwards [Iio_mem_nhds hδpos'] with t ht
  have htM : IsMarkovKernel (μ t) := hμ.isMarkovKernel t
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (supDist_nonneg μ t)]
  have htball : (t : ℝ≥0) ∈ Metric.ball (0 : ℝ≥0) δ := by
    rw [Metric.mem_ball]
    have ht' : (t : ℝ) < δ := ht
    have hdist : dist t (0 : ℝ≥0) = (t : ℝ) := by
      rw [NNReal.dist_eq]
      have h0 : ((0 : ℝ≥0) : ℝ) = 0 := by simp
      rw [h0, sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t : ℝ))]
    rw [hdist]
    exact ht'
  have hbound : ∀ x : S, ∫ y, distCap x y ∂(μ t x) ≤ ε + ε + ε := by
    intro x
    obtain ⟨i, hi, hix⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ x))
    have hxiball : x ∈ Metric.ball i ε := hix
    have hdist_xi : dist x i < ε := by
      simpa [Metric.mem_ball, dist_comm] using hxiball
    have hTle : ∫ y, distCap x y ∂(μ t x) ≤ distCap x i + (μ t).transitionOp (fi i) x := by
      have htri : ∀ y, distCap x y ≤ distCap x i + distCap i y := fun y =>
        distCap_triangle x i y
      have hint1 : Integrable (fun y : S => distCap x i + distCap i y) (μ t x) :=
        (integrable_const (distCap x i)).add (integrable_distCap_left hμ t x i)
      calc ∫ y, distCap x y ∂(μ t x)
          ≤ ∫ y, (distCap x i + distCap i y) ∂(μ t x) :=
            integral_mono_of_nonneg (Eventually.of_forall fun y => distCap_nonneg x y)
              hint1 (Eventually.of_forall htri)
        _ = ∫ _ : S, distCap x i ∂(μ t x) + ∫ y, distCap i y ∂(μ t x) :=
            integral_add (integrable_const _) (integrable_distCap_left hμ t x i)
        _ = distCap x i + (μ t).transitionOp (fi i) x := by
            rw [integral_const, probReal_univ, one_smul]
            rfl
    have hTerr : dist ((fi i) x) ((μ t).transitionOp (fi i) x) < ε :=
      (hδball htball) i hi x
    have hTerr' : |(μ t).transitionOp (fi i) x - (fi i) x| < ε := by
      rw [Real.dist_eq] at hTerr
      rwa [abs_sub_comm]
    have hfix : (fi i) x = distCap i x := rfl
    have hdist_ix : dist i x < ε := by rwa [dist_comm] at hdist_xi
    have hfix' : distCap x i < ε := by
      rw [distCap_comm]
      exact lt_of_le_of_lt (distCap_le_dist i x) hdist_ix
    have hfix_i : distCap i x < ε := by rwa [distCap_comm]
    have hTle2 : (μ t).transitionOp (fi i) x < (fi i) x + ε := by
      have := (abs_lt.mp hTerr').2
      linarith
    have htri_final : ∫ y, distCap x y ∂(μ t x) < ε + ε + ε := by
      calc ∫ y, distCap x y ∂(μ t x)
          ≤ distCap x i + (μ t).transitionOp (fi i) x := hTle
        _ ≤ distCap x i + ((fi i) x + ε) := by linarith
        _ = distCap x i + (distCap i x + ε) := by rw [hfix]
        _ < ε + (ε + ε) := by linarith [hfix', hfix_i]
        _ = ε + ε + ε := by ring
    linarith
  have hsup_le : supDist μ t ≤ ε + ε + ε := by
    exact Real.iSup_le hbound (by positivity)
  have hη' : ε + ε + ε < η := by
    dsimp [ε]
    linarith
  exact lt_of_le_of_lt hsup_le hη'

/-! ### The equivalence of [kallenberg2021], Lemma 17.3, (F3) and (iii) -/

/-- [kallenberg2021], Lemma 17.3, (F3) ⇔ (iii): with the same `μ` and `X^x`, `T_t f → f` uniformly
on `S` as `t → 0`, for all `f ∈ C(S)`, iff `sup_x E_x (ρ(X_s, X_t) ∧ 1) → 0` as `|s - t| → 0`. Here
(F1) is not assumed. -/
theorem tendstoUniformly_transitionOp_iff_iSup_integral_dist
    {S : Type*} [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    {μ : ℝ≥0 → Kernel S S}
    {Ω : S → Type*} {m : ∀ x, MeasurableSpace (Ω x)} {P : ∀ x, Measure (Ω x)}
    [∀ x, IsProbabilityMeasure (P x)]
    {𝓕 : ∀ x, Filtration ℝ≥0 (m x)} {X : ∀ x, ℝ≥0 → Ω x → S}
    (hμ : Kernel.IsTransitionSemigroup μ)
    (hX : ∀ x, HasTransitionKernels (X x) (𝓕 x) (fun s t ↦ μ (t - s)) (P x))
    (h0 : ∀ x, (P x).map (X x 0) = Measure.dirac x) :
    (∀ f : C(S, ℝ), TendstoUniformly (fun t ↦ (μ t).transitionOp f) f (𝓝 0)) ↔
      Tendsto (fun p : ℝ≥0 × ℝ≥0 ↦ ⨆ x, ∫ ω, min (dist (X x p.1 ω) (X x p.2 ω)) 1 ∂P x)
        (comap (fun p : ℝ≥0 × ℝ≥0 ↦ dist p.1 p.2) (𝓝 0)) (𝓝 0) := by
  have hleft : (∀ f : C(S, ℝ), TendstoUniformly (fun t ↦ (μ t).transitionOp f) f (𝓝 0)) ↔
      Tendsto (supDist μ) (𝓝 0) (𝓝 0) :=
    ⟨tendsto_supDist_of_tendstoUniformly hμ,
      tendstoUniformly_transitionOp_of_tendsto_supDist hμ⟩
  have hright : Tendsto (fun p : ℝ≥0 × ℝ≥0 ↦
        ⨆ x, ∫ ω, min (dist (X x p.1 ω) (X x p.2 ω)) 1 ∂P x)
      (comap (fun p : ℝ≥0 × ℝ≥0 ↦ dist p.1 p.2) (𝓝 0)) (𝓝 0) ↔
      Tendsto (supDist μ) (𝓝 0) (𝓝 0) :=
    tendsto_pairSup_iff_tendsto_supDist hμ hX h0
  rw [hleft, hright]

end Kallenberg.Internal.Feller
