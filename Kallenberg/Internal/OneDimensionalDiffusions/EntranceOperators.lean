/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.OneDimensionalDiffusions.ExtendedFamily
import Kallenberg.Internal.Feller.ZeroAtInfty
import Kallenberg.Internal.LocalTime.FunctionalFromPotential
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-! # Auxiliary results: Restriction to functions vanishing at omitted ends

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.EntranceLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P Q : Kernel EReal (ContinuousPath EReal)}

namespace EntranceOperators

/-- The augmented interval is contained in the closure of the interval in the extended line. -/
private lemma withEntranceBoundaries_subset_closure :
    withEntranceBoundaries I P ⊆ closure ((↑) '' I : Set EReal) := by
  intro x hx
  rcases hx with ⟨y, hy, rfl⟩ | hx
  · exact subset_closure (Set.mem_image_of_mem _ hy)
  · exact hx.mem_intervalEndpoints.1

/-- The points of the closure of the interval outside the augmented interval are contained in the
two endpoints of the interval. -/
private lemma closure_sdiff_withEntranceBoundaries_subset (hp : IsRegularDiffusion I P) :
    ∃ a b : EReal, a < b ∧
      closure ((↑) '' I : Set EReal) \ withEntranceBoundaries I P ⊆ {a, b} := by
  obtain ⟨a, b, hab, hcl, hint, -, -⟩ :=
    IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  refine ⟨a, b, hab, ?_⟩
  rintro y ⟨hyD, hyJ⟩
  have hyIoo : y ∉ Set.Ioo a b := by
    intro hy
    have hy' : y ∈ ((↑) '' interior I : Set EReal) := by rwa [hint]
    obtain ⟨x, hx, rfl⟩ := hy'
    exact hyJ (Or.inl (Set.mem_image_of_mem _ (interior_subset hx)))
  rw [hcl] at hyD
  have : y ∈ Set.Icc a b \ Set.Ioo a b := ⟨hyD, hyIoo⟩
  simpa [Set.Icc_sdiff_Ioo_same hab.le] using this

/-- The closure of the interval in the extended line has finite complement in the augmented
interval. -/
private lemma finite_sdiff_withEntranceBoundaries (hp : IsRegularDiffusion I P) :
    (closure ((↑) '' I : Set EReal) \ withEntranceBoundaries I P).Finite := by
  obtain ⟨a, b, -, hsub⟩ := closure_sdiff_withEntranceBoundaries_subset hp
  exact (Set.toFinite ({a, b} : Set EReal)).subset hsub

/-- The augmented interval is a Borel subset of the extended line. -/
private lemma measurableSet_withEntranceBoundaries (hp : IsRegularDiffusion I P) :
    MeasurableSet (withEntranceBoundaries I P) := by
  have hsub : withEntranceBoundaries I P ⊆ closure ((↑) '' I : Set EReal) :=
    withEntranceBoundaries_subset_closure
  have hfin := finite_sdiff_withEntranceBoundaries hp
  have hJeq : withEntranceBoundaries I P =
      closure ((↑) '' I : Set EReal) \
        (closure ((↑) '' I : Set EReal) \ withEntranceBoundaries I P) := by
    ext x
    simp only [Set.mem_sdiff]
    exact ⟨fun hx => ⟨hsub hx, fun h => h.2 hx⟩, fun h => by
      by_contra hx
      exact h.2 ⟨h.1, hx⟩⟩
  rw [hJeq]
  exact (isClosed_closure.measurableSet).diff (hfin.isClosed.measurableSet)

/-- The augmented interval is relatively open in the closure of the interval. -/
private lemma isOpen_preimage_withEntranceBoundaries (hp : IsRegularDiffusion I P) :
    IsOpen (Subtype.val ⁻¹' (withEntranceBoundaries I P : Set EReal) :
      Set (closure ((↑) '' I : Set EReal))) := by
  have hfin := finite_sdiff_withEntranceBoundaries hp
  have hclosed : IsClosed (Subtype.val ⁻¹'
      (closure ((↑) '' I : Set EReal) \ withEntranceBoundaries I P) :
        Set (closure ((↑) '' I : Set EReal))) :=
    hfin.isClosed.preimage continuous_subtype_val
  have hcomp : (Subtype.val ⁻¹' (withEntranceBoundaries I P : Set EReal) :
      Set (closure ((↑) '' I : Set EReal)))ᶜ =
      Subtype.val ⁻¹' (closure ((↑) '' I : Set EReal) \ withEntranceBoundaries I P) := by
    ext y
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff]
    exact ⟨fun hy => ⟨y.2, hy⟩, fun h => h.2⟩
  have hcomp' : (Subtype.val ⁻¹' (withEntranceBoundaries I P : Set EReal) :
      Set (closure ((↑) '' I : Set EReal))) =
      (Subtype.val ⁻¹' (closure ((↑) '' I : Set EReal) \ withEntranceBoundaries I P) :
        Set (closure ((↑) '' I : Set EReal)))ᶜ := by
    rw [← compl_compl (Subtype.val ⁻¹' (withEntranceBoundaries I P : Set EReal) :
      Set (closure ((↑) '' I : Set EReal))), hcomp]
  rw [hcomp']
  exact hclosed.isOpen_compl

/-- Under the extended kernel, the paths started in the closure of the interval stay in the closure.
-/
private lemma ae_mem_closure_of_mem (hp : IsRegularDiffusion I P) {Q : Kernel EReal (ContinuousPath EReal)}
    (hQeq : ∀ x, ¬ IsEntranceBoundary I P x → Q x = P x)
    (hQmarkov : IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (hQent : ∀ e, IsEntranceBoundary I P e → ∀ᵐ ω ∂Q e, ∀ t, 0 < t →
      ω.1 t ∈ closure ((↑) '' I : Set EReal) ∧ ω.1 t ≠ e)
    {x : EReal} (hx : x ∈ closure ((↑) '' I : Set EReal)) :
    ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, ω.1 t ∈ closure ((↑) '' I : Set EReal) := by
  by_cases hxe : IsEntranceBoundary I P x
  · have h0 := hQmarkov.ae_eval_zero x
    have h1 := hQent x hxe
    filter_upwards [h0, h1] with ω hω0 hω1 t
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
    · rw [hω0]
      exact hxe.mem_intervalEndpoints.1
    · exact (hω1 t ht).1
  · have hQx : Q x = P x := hQeq x hxe
    rw [hQx]
    by_cases hxI : x ∈ ((↑) '' I : Set EReal)
    · obtain ⟨y, hy, rfl⟩ := hxI
      exact hp.ae_mem_closure y hy
    · filter_upwards [hp.ae_eq_of_notMem x hxI] with ω hω t
      rw [hω t]
      exact hx

/-- The closure of the interval in the extended line is compact. -/
private lemma isCompact_closure_interval (hp : IsRegularDiffusion I P) :
    IsCompact (closure ((↑) '' I : Set EReal)) := by
  obtain ⟨a, b, -, hcl, -, -, -⟩ :=
    IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  rw [hcl]
  exact isCompact_Icc

/-- A continuous function vanishing at infinity on the augmented interval extends by zero to a
continuous function on the closure of the interval. -/
private lemma exists_continuousMap_closureInterval (hp : IsRegularDiffusion I P)
    (f : C₀(withEntranceBoundaries I P, ℝ)) :
    ∃ g : C(closure ((↑) '' I : Set EReal), ℝ),
      ∀ y : closure ((↑) '' I : Set EReal),
        g y = Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (y : EReal) := by
  classical
  let J := withEntranceBoundaries I P
  let D := closure ((↑) '' I : Set EReal)
  let gfun : D → ℝ := fun y => if h : (y : EReal) ∈ J then f ⟨(y : EReal), h⟩ else 0
  have hJsub : J ⊆ D := withEntranceBoundaries_subset_closure
  let U : Set D := {y : D | (y : EReal) ∈ J}
  have hUopen : IsOpen U := isOpen_preimage_withEntranceBoundaries hp
  have hUU : Continuous fun y : U => gfun y := by
    have hφ : Continuous fun y : U =>
        (⟨((y : D) : EReal), y.2⟩ : J) :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2
    have hcomp : Continuous fun y : U => f ⟨((y : D) : EReal), y.2⟩ :=
      f.continuous.comp hφ
    convert hcomp using 1
    ext y
    exact dite_eq_left y.2
  have hUcont : ContinuousOn gfun U := by
    rw [hUopen.continuousOn_iff]
    intro y hy
    exact ((continuousWithinAt_iff_continuousAt_domRestrict gfun hy).mpr hUU.continuousAt).continuousAt (hUopen.mem_nhds hy)
  have hgcont : Continuous gfun := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hyU : y ∈ U
    · exact hUcont.continuousAt (hUopen.mem_nhds hyU)
    · have hyJ : (y : EReal) ∉ J := hyU
      have htend : Tendsto gfun (𝓝 y) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hmem : f ⁻¹' Metric.ball (0 : ℝ) ε ∈ cocompact J :=
          f.zero_at_infty' (Metric.ball_mem_nhds (0 : ℝ) hε)
        obtain ⟨K, hK, hKsub⟩ := Filter.mem_cocompact.mp hmem
        let K' : Set EReal := Subtype.val '' K
        have hK'closed : IsClosed K' := (hK.image continuous_subtype_val).isClosed
        have hyK' : (y : EReal) ∉ K' := by
          rintro ⟨z, hzK, hzy⟩
          exact hyJ (hzy ▸ z.2)
        have hpre : (Subtype.val ⁻¹' K'ᶜ : Set D) ∈ 𝓝 y :=
          continuous_subtype_val.continuousAt.preimage_mem_nhds
            (hK'closed.isOpen_compl.mem_nhds hyK')
        filter_upwards [hpre] with z hz
        have hzK' : (z : EReal) ∉ K' := hz
        by_cases hzJ : (z : EReal) ∈ J
        · have hzK : (⟨(z : EReal), hzJ⟩ : J) ∉ K := by
            intro hmemK
            exact hzK' (Set.mem_image_of_mem _ hmemK)
          have hzball : f ⟨(z : EReal), hzJ⟩ ∈ Metric.ball (0 : ℝ) ε := hKsub hzK
          have hdist : dist (f ⟨(z : EReal), hzJ⟩) 0 < ε := Metric.mem_ball.1 hzball
          simpa only [gfun, dite_eq_left hzJ] using hdist
        · have hg0 : gfun z = 0 := dite_eq_right hzJ
          rw [hg0]
          simpa using hε
      have hg0 : gfun y = 0 := dite_eq_right hyJ
      rw [ContinuousAt, hg0]
      exact htend
  refine ⟨⟨gfun, hgcont⟩, ?_⟩
  intro y
  change gfun y = _
  have hy := y.2
  by_cases hyJ : (y : EReal) ∈ J
  · simp only [gfun, dite_eq_left hyJ]
    exact (Subtype.val_injective.extend_apply f 0 ⟨(y : EReal), hyJ⟩).symm
  · have hb : ¬∃ z : J, (z : EReal) = (y : EReal) := by
      rintro ⟨z, hz⟩
      exact hyJ (hz ▸ z.2)
    simp only [gfun, dite_eq_right hyJ]
    rw [Function.extend_apply' (f := (Subtype.val : J → EReal)) (g := f) (e' := 0)
      (b := (y : EReal)) hb]
    rfl

/-- A continuous function vanishing at infinity on the augmented interval has a continuous extension
to the extended line that agrees with its zero extension on the closure of the interval. -/
private lemma exists_continuousMap_ereal (hp : IsRegularDiffusion I P)
    (f : C₀(withEntranceBoundaries I P, ℝ)) :
    ∃ F : C(EReal, ℝ), ∀ y ∈ closure ((↑) '' I : Set EReal),
      F y = Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 y := by
  obtain ⟨a, b, hab, hcl, -, -, -⟩ :=
    IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  obtain ⟨g, hg⟩ := exists_continuousMap_closureInterval hp f
  let clamp : EReal → closure ((↑) '' I : Set EReal) := fun y =>
    ⟨max a (min b y), by
      rw [hcl]
      exact ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩⟩
  have hclamp : Continuous clamp := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.max (continuous_const.min continuous_id)
  refine ⟨g.comp ⟨clamp, hclamp⟩, ?_⟩
  intro y hy
  have hyD : y ∈ Set.Icc a b := by rwa [hcl] at hy
  have hfix : clamp y = ⟨y, hy⟩ := by
    apply Subtype.ext
    change max a (min b y) = y
    rw [min_eq_right hyD.2, max_eq_right hyD.1]
  change g (clamp y) = _
  rw [hfix]
  exact hg ⟨y, hy⟩

/-- The zero extension of a function in `C₀` from the augmented interval to the extended line is
measurable. -/
private lemma measurable_zeroExtend (hp : IsRegularDiffusion I P)
    (f : C₀(withEntranceBoundaries I P, ℝ)) :
    Measurable (Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0) := by
  obtain ⟨g, hg⟩ := exists_continuousMap_closureInterval hp f
  let D := closure ((↑) '' I : Set EReal)
  have hD : MeasurableSet D := isClosed_closure.measurableSet
  have hJsub : withEntranceBoundaries I P ⊆ D := withEntranceBoundaries_subset_closure
  refine measurable_of_restrict_of_restrict_compl hD ?_ ?_
  · have hrest : D.domRestrict
        (Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0) = g := by
      ext y
      exact (hg y).symm
    rw [hrest]
    exact g.continuous.measurable
  · have hrest : Dᶜ.domRestrict
        (Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0) = 0 := by
      ext y
      change Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (y : EReal) = 0
      have hyD : (y : EReal) ∉ D := y.2
      have hb : ¬∃ z : withEntranceBoundaries I P, (z : EReal) = (y : EReal) := by
        rintro ⟨z, hz⟩
        exact hyD (hJsub (hz ▸ z.2))
      rw [Function.extend_apply' (f := (Subtype.val : withEntranceBoundaries I P → EReal))
        (g := f) (e' := 0) (b := (y : EReal)) hb]
      rfl
    rw [hrest]
    exact measurable_const

/-- The zero extension of a function in `C₀` is bounded by its norm. -/
private lemma abs_zeroExtend_le (f : C₀(withEntranceBoundaries I P, ℝ)) (y : EReal) :
    |Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 y| ≤ ‖f‖ := by
  by_cases hy : ∃ z : withEntranceBoundaries I P, (z : EReal) = y
  · obtain ⟨z, rfl⟩ := hy
    rw [Subtype.val_injective.extend_apply]
    exact Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty f z
  · rw [Function.extend_apply' (f := (Subtype.val : withEntranceBoundaries I P → EReal))
      (g := f) (e' := 0) (b := y) hy]
    simp [norm_nonneg]

/-- The zero extension of a function in `C₀`, composed with the state at a fixed time, is
integrable under a probability law. -/
private lemma integrable_zeroExtend_comp (hp : IsRegularDiffusion I P)
    (hQmeas : ∀ x, IsProbabilityMeasure (Q x))
    (f : C₀(withEntranceBoundaries I P, ℝ)) (t : ℝ≥0) (x : EReal) :
    Integrable (fun ω : ContinuousPath EReal =>
      Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (ω.1 t)) (Q x) := by
  have hmeas : Measurable (fun ω : ContinuousPath EReal =>
      Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (ω.1 t)) :=
    (measurable_zeroExtend hp f).comp
      ((measurable_pi_apply t).comp measurable_subtype_coe)
  exact Integrable.of_bound hmeas.aestronglyMeasurable ‖f‖
    (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using abs_zeroExtend_le f (ω.1 t))

/-- A continuous function on a compact set that vanishes on a finite complement of a subset gives
a function on the subset that vanishes at infinity. -/
private lemma zeroAtInfty_of_continuousOn_compact {D J : Set EReal} {g : EReal → ℝ}
    (hDcomp : IsCompact D) (hJsub : J ⊆ D) (hgcont : ContinuousOn g D)
    (hg0 : ∀ y ∈ D, y ∉ J → g y = 0) :
    Tendsto (fun x : J => g (x : EReal)) (cocompact J) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcontD : Continuous fun y : D => g (y : EReal) :=
    continuousOn_iff_continuous_domRestrict.mp hgcont
  let K_D : Set D := {y : D | ε ≤ |g (y : EReal)|}
  have hKDclosed : IsClosed K_D := by
    have : K_D = (fun y : D => |g (y : EReal)|) ⁻¹' Set.Ici ε := rfl
    rw [this]
    exact isClosed_Ici.preimage (continuous_abs.comp hcontD)
  have hKDcompact : IsCompact (Subtype.val '' K_D) :=
    IsCompact.of_isClosed_subset hDcomp
      (hDcomp.isClosed.isClosedMap_subtype_val K_D hKDclosed)
      (by rintro z ⟨y, -, rfl⟩; exact y.2)
  let K_J : Set J := {x : J | ε ≤ |g (x : EReal)|}
  have hKDsubJ : ∀ y ∈ K_D, (y : EReal) ∈ J := by
    intro y hy
    by_contra hyJ
    have h0 := hg0 (y : EReal) y.2 hyJ
    have hle : ε ≤ 0 := by simpa [K_D, h0] using hy
    linarith
  have hKJimage : IsCompact (Subtype.val '' K_J) := by
    have himg : Subtype.val '' K_J = Subtype.val '' K_D := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨(x : EReal), hJsub x.2⟩, by
          change ε ≤ |g (x : EReal)|
          exact hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨⟨(y : EReal), hKDsubJ y hy⟩, hy, rfl⟩
    rw [himg]
    exact hKDcompact
  have hKJcompact : IsCompact K_J := by
    exact (Topology.IsEmbedding.subtypeVal (p := fun z : EReal => z ∈ J)).isCompact_iff.mpr hKJimage
  have hmem : K_Jᶜ ∈ cocompact J := Filter.mem_cocompact.mpr ⟨K_J, hKJcompact, subset_rfl⟩
  filter_upwards [hmem] with x hx
  have hlt : |g (x : EReal)| < ε := not_le.mp hx
  simpa [Real.dist_eq] using hlt

/-- The expectation of a function in `C₀` on the augmented interval at a fixed time. -/
private noncomputable def Tfun (Q : Kernel EReal (ContinuousPath EReal)) (t : ℝ≥0)
    (f : C₀(withEntranceBoundaries I P, ℝ)) (x : withEntranceBoundaries I P) : ℝ :=
  ∫ ω, Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (ω.1 t) ∂Q (x : EReal)

/-- On the augmented interval, the expectation of the continuous extension of `f` agrees with
`Tfun`. -/
private lemma obs_eq_Tfun_on_J (hp : IsRegularDiffusion I P) {Q : Kernel EReal (ContinuousPath EReal)}
    (hQeq : ∀ x, ¬ IsEntranceBoundary I P x → Q x = P x)
    (hQmarkov : IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (hQent : ∀ e, IsEntranceBoundary I P e → ∀ᵐ ω ∂Q e, ∀ t, 0 < t →
      ω.1 t ∈ closure ((↑) '' I : Set EReal) ∧ ω.1 t ≠ e)
    {f : C₀(withEntranceBoundaries I P, ℝ)} {F : C(EReal, ℝ)}
    (hF : ∀ y ∈ closure ((↑) '' I : Set EReal),
      F y = Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 y)
    (t : ℝ≥0) (x : withEntranceBoundaries I P) :
    StateContinuity.obs Q F t (x : EReal) = Tfun Q t f x := by
  have hae := ae_mem_closure_of_mem hp hQeq hQmarkov hQent (withEntranceBoundaries_subset_closure x.2)
  have hlim : ∀ᵐ ω ∂Q (x : EReal),
      F (ω.1 t) = Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (ω.1 t) :=
    hae.mono fun ω hω => hF (ω.1 t) (hω t)
  exact integral_congr_ae hlim

/-- On an omitted endpoint of the augmented interval, the expectation of the continuous extension
is zero. -/
private lemma obs_eq_zero_of_mem_sdiff (hp : IsRegularDiffusion I P)
    {Q : Kernel EReal (ContinuousPath EReal)}
    (hQeq : ∀ x, ¬ IsEntranceBoundary I P x → Q x = P x)
    {f : C₀(withEntranceBoundaries I P, ℝ)} {F : C(EReal, ℝ)}
    (hF : ∀ y ∈ closure ((↑) '' I : Set EReal),
      F y = Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 y)
    (t : ℝ≥0) {x : EReal} (hxD : x ∈ closure ((↑) '' I : Set EReal))
    (hxJ : x ∉ withEntranceBoundaries I P) :
    StateContinuity.obs Q F t x = 0 := by
  have hxI : x ∉ ((↑) '' I : Set EReal) := fun h => hxJ (Or.inl h)
  have hnotEnt : ¬ IsEntranceBoundary I P x := fun h => hxJ (Or.inr h)
  have hQx : Q x = P x := hQeq x hnotEnt
  have hae : ∀ᵐ ω ∂Q x, ω.1 t = x := by
    rw [hQx]
    filter_upwards [hp.ae_eq_of_notMem x hxI] with ω hω
    exact hω t
  have hlim : ∀ᵐ ω ∂Q x, F (ω.1 t) = 0 := by
    filter_upwards [hae] with ω hω
    rw [hω]
    rw [hF x hxD]
    have hb : ¬∃ z : withEntranceBoundaries I P, (z : EReal) = x := by
      rintro ⟨z, hz⟩
      exact hxJ (hz ▸ z.2)
    exact Function.extend_apply' (f := (Subtype.val : withEntranceBoundaries I P → EReal))
      (g := f) (e' := 0) (b := x) hb
  rw [StateContinuity.obs, integral_congr_ae hlim]
  simp

/-- The function `Tfun` at a fixed time and a fixed element of `C₀` is continuous on the augmented
interval. -/
private lemma continuous_Tfun (hp : IsRegularDiffusion I P) {Q : Kernel EReal (ContinuousPath EReal)}
    (hQeq : ∀ x, ¬ IsEntranceBoundary I P x → Q x = P x)
    (hQmarkov : IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (hQent : ∀ e, IsEntranceBoundary I P e → ∀ᵐ ω ∂Q e, ∀ t, 0 < t →
      ω.1 t ∈ closure ((↑) '' I : Set EReal) ∧ ω.1 t ≠ e)
    (hQcont : ∀ t (F : C(EReal, ℝ)),
      ContinuousOn (StateContinuity.obs Q F t) (closure ((↑) '' I : Set EReal)))
    (t : ℝ≥0) (f : C₀(withEntranceBoundaries I P, ℝ)) :
    Continuous (Tfun Q t f) := by
  obtain ⟨F, hF⟩ := exists_continuousMap_ereal hp f
  let D := closure ((↑) '' I : Set EReal)
  have hι : Continuous fun x : withEntranceBoundaries I P =>
      (⟨(x : EReal), withEntranceBoundaries_subset_closure x.2⟩ : D) :=
    Continuous.subtype_mk continuous_subtype_val _
  have hcontD : Continuous fun y : D => StateContinuity.obs Q F t (y : EReal) :=
    continuousOn_iff_continuous_domRestrict.mp (hQcont t F)
  have hcomp : Continuous fun x : withEntranceBoundaries I P =>
      StateContinuity.obs Q F t (x : EReal) := hcontD.comp hι
  have heq : (Tfun Q t f : withEntranceBoundaries I P → ℝ) =
      fun x : withEntranceBoundaries I P => StateContinuity.obs Q F t (x : EReal) := by
    funext x
    exact (obs_eq_Tfun_on_J hp hQeq hQmarkov hQent hF t x).symm
  rw [heq]
  exact hcomp

/-- The function `Tfun` at a fixed time and a fixed element of `C₀` vanishes at infinity on the
augmented interval. -/
private lemma zeroAtInfty_Tfun (hp : IsRegularDiffusion I P)
    {Q : Kernel EReal (ContinuousPath EReal)}
    (hQeq : ∀ x, ¬ IsEntranceBoundary I P x → Q x = P x)
    (hQmarkov : IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (hQent : ∀ e, IsEntranceBoundary I P e → ∀ᵐ ω ∂Q e, ∀ t, 0 < t →
      ω.1 t ∈ closure ((↑) '' I : Set EReal) ∧ ω.1 t ≠ e)
    (hQcont : ∀ t (F : C(EReal, ℝ)),
      ContinuousOn (StateContinuity.obs Q F t) (closure ((↑) '' I : Set EReal)))
    (t : ℝ≥0) (f : C₀(withEntranceBoundaries I P, ℝ)) :
    Tendsto (Tfun Q t f) (cocompact (withEntranceBoundaries I P)) (𝓝 0) := by
  obtain ⟨F, hF⟩ := exists_continuousMap_ereal hp f
  have hzero : Tendsto
      (fun x : withEntranceBoundaries I P => StateContinuity.obs Q F t (x : EReal))
      (cocompact (withEntranceBoundaries I P)) (𝓝 0) := by
    refine zeroAtInfty_of_continuousOn_compact
      (D := closure ((↑) '' I : Set EReal))
      (hDcomp := isCompact_closure_interval hp)
      (hJsub := withEntranceBoundaries_subset_closure)
      (hgcont := hQcont t F) ?_
    intro y hyD hyJ
    exact obs_eq_zero_of_mem_sdiff hp hQeq hF t hyD hyJ
  exact Tendsto.congr'
    (f₁ := fun x : withEntranceBoundaries I P => StateContinuity.obs Q F t (x : EReal))
    (f₂ := Tfun Q t f)
    (Filter.Eventually.of_forall fun x =>
      obs_eq_Tfun_on_J hp hQeq hQmarkov hQent hF t x) hzero

/-- The Markov shift identity for a bounded, measurable, nonnegative function of the future path. -/
private lemma integral_shift_eq_of_nonneg {Q : Kernel EReal (ContinuousPath EReal)}
    (hQmarkov : IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (x : EReal) (t : ℝ≥0) {ξ : ContinuousPath EReal → ℝ}
    (hξ : Measurable ξ) (h0 : ∀ ω, 0 ≤ ξ ω) {C : ℝ} (hC : ∀ ω, ξ ω ≤ C) :
    ∫ ω, ξ (ContinuousPath.shift t ω) ∂Q x =
      ∫ ω, ∫ ω', ξ ω' ∂Q (ω.1 t) ∂Q x := by
  have hprob : IsProbabilityMeasure (Q x) := hQmarkov.isMarkovKernel.isProbabilityMeasure x
  have hξZ : Measurable fun ω : ContinuousPath EReal => ENNReal.ofReal (ξ ω) :=
    ENNReal.measurable_ofReal.comp hξ
  have hshift : Measurable
      (ContinuousPath.shift t : ContinuousPath EReal → ContinuousPath EReal) :=
    hQmarkov.measurable_shift t
  have hcoord : Measurable fun ω : ContinuousPath EReal => ω.1 t :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  have hfinZ : ∀ ω : ContinuousPath EReal, ENNReal.ofReal (ξ ω) < ∞ := fun _ =>
    ENNReal.ofReal_lt_top
  have hL : ∫ ω, ξ (ContinuousPath.shift t ω) ∂Q x =
      (∫⁻ ω, ENNReal.ofReal (ξ (ContinuousPath.shift t ω)) ∂Q x).toReal := by
    have heq : (fun ω : ContinuousPath EReal => ξ (ContinuousPath.shift t ω)) =
        fun ω => (ENNReal.ofReal (ξ (ContinuousPath.shift t ω))).toReal := by
      funext ω
      exact (ENNReal.toReal_ofReal (h0 _)).symm
    rw [heq]
    exact integral_toReal (hξZ.comp hshift).aemeasurable (ae_of_all _ fun ω => hfinZ _)
  have hHmeas : Measurable fun ω : ContinuousPath EReal =>
      ∫⁻ ω', ENNReal.ofReal (ξ ω') ∂Q (ω.1 t) :=
    (hξZ.lintegral_kernel (κ := Q)).comp hcoord
  have hH_le (ω : ContinuousPath EReal) :
      ∫⁻ ω', ENNReal.ofReal (ξ ω') ∂Q (ω.1 t) ≤ ENNReal.ofReal C := by
    have hprob' : IsProbabilityMeasure (Q (ω.1 t)) :=
      hQmarkov.isMarkovKernel.isProbabilityMeasure (ω.1 t)
    calc ∫⁻ ω', ENNReal.ofReal (ξ ω') ∂Q (ω.1 t)
        ≤ ∫⁻ _, ENNReal.ofReal C ∂Q (ω.1 t) :=
          lintegral_mono fun ω' => ENNReal.ofReal_le_ofReal (hC ω')
      _ = ENNReal.ofReal C := by
          rw [lintegral_const, measure_univ, mul_one]
  have hR : ∫ ω, (∫ ω', ξ ω' ∂Q (ω.1 t)) ∂Q x =
      (∫⁻ ω, ∫⁻ ω', ENNReal.ofReal (ξ ω') ∂Q (ω.1 t) ∂Q x).toReal := by
    have hinner (ω : ContinuousPath EReal) :
        ∫ ω', ξ ω' ∂Q (ω.1 t) =
          (∫⁻ ω', ENNReal.ofReal (ξ ω') ∂Q (ω.1 t)).toReal := by
      have heq : (fun ω' : ContinuousPath EReal => ξ ω') =
          fun ω' => (ENNReal.ofReal (ξ ω')).toReal := by
        funext ω'
        exact (ENNReal.toReal_ofReal (h0 _)).symm
      rw [heq]
      exact integral_toReal hξZ.aemeasurable (ae_of_all _ fun ω' => hfinZ ω')
    simp_rw [hinner]
    exact integral_toReal hHmeas.aemeasurable
      (ae_of_all _ fun ω => (hH_le ω).trans_lt ENNReal.ofReal_lt_top)
  rw [hL, hR]
  congr 1
  have hmarkov := Kallenberg.Internal.LocalTime.IsMarkovFamily.setLIntegral_shift hQmarkov x t
    (F := Set.univ) MeasurableSet.univ hξZ
  simpa using hmarkov

/-- The Markov shift identity for a bounded measurable function of the future path. -/
private lemma integral_shift_eq {Q : Kernel EReal (ContinuousPath EReal)}
    (hQmarkov : IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (x : EReal) (t : ℝ≥0) {ξ : ContinuousPath EReal → ℝ}
    (hξ : Measurable ξ) {C : ℝ} (hC : ∀ ω, |ξ ω| ≤ C) (hC0 : 0 ≤ C) :
    ∫ ω, ξ (ContinuousPath.shift t ω) ∂Q x =
      ∫ ω, ∫ ω', ξ ω' ∂Q (ω.1 t) ∂Q x := by
  have hprob : IsProbabilityMeasure (Q x) := hQmarkov.isMarkovKernel.isProbabilityMeasure x
  have hshift : Measurable
      (ContinuousPath.shift t : ContinuousPath EReal → ContinuousPath EReal) :=
    hQmarkov.measurable_shift t
  have hcoord : Measurable fun ω : ContinuousPath EReal => ω.1 t :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  let ξp : ContinuousPath EReal → ℝ := fun ω => max (ξ ω) 0
  let ξm : ContinuousPath EReal → ℝ := fun ω => max (-ξ ω) 0
  have hξp_meas : Measurable ξp := hξ.max measurable_const
  have hξm_meas : Measurable ξm := hξ.neg.max measurable_const
  have hξp_nonneg : ∀ ω, 0 ≤ ξp ω := fun _ => le_max_right _ _
  have hξm_nonneg : ∀ ω, 0 ≤ ξm ω := fun _ => le_max_right _ _
  have hle (ω : ContinuousPath EReal) : -C ≤ ξ ω ∧ ξ ω ≤ C := abs_le.mp (hC ω)
  have hξp_le : ∀ ω, ξp ω ≤ C := fun ω => max_le (hle ω).2 hC0
  have hξm_le : ∀ ω, ξm ω ≤ C := fun ω => max_le (by linarith [(hle ω).1]) hC0
  have hsplit : ∀ a : ℝ, a = max a 0 - max (-a) 0 := by
    intro a
    rcases le_total 0 a with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hint_p_shift : Integrable
      (fun ω : ContinuousPath EReal => ξp (ContinuousPath.shift t ω)) (Q x) :=
    Integrable.of_bound (hξp_meas.comp hshift).aestronglyMeasurable C
      (ae_of_all _ fun ω => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hξp_nonneg _)] using hξp_le _)
  have hint_m_shift : Integrable
      (fun ω : ContinuousPath EReal => ξm (ContinuousPath.shift t ω)) (Q x) :=
    Integrable.of_bound (hξm_meas.comp hshift).aestronglyMeasurable C
      (ae_of_all _ fun ω => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hξm_nonneg _)] using hξm_le _)
  have hint_p_inner : Integrable
      (fun ω : ContinuousPath EReal => ∫ ω', ξp ω' ∂Q (ω.1 t)) (Q x) := by
    have hmeas : Measurable fun y : EReal => ∫ ω', ξp ω' ∂Q y :=
      (hξp_meas.stronglyMeasurable.integral_kernel (κ := Q)).measurable
    refine Integrable.of_bound (hmeas.comp hcoord).aestronglyMeasurable C
      (ae_of_all _ fun ω => ?_)
    have hprob' : IsProbabilityMeasure (Q (ω.1 t)) :=
      hQmarkov.isMarkovKernel.isProbabilityMeasure (ω.1 t)
    have h := norm_integral_le_of_norm_le_const (μ := Q (ω.1 t))
      (f := fun ω' : ContinuousPath EReal => ξp ω')
      (ae_of_all _ fun ω' => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hξp_nonneg _)] using hξp_le ω')
    rwa [probReal_univ, mul_one] at h
  have hint_m_inner : Integrable
      (fun ω : ContinuousPath EReal => ∫ ω', ξm ω' ∂Q (ω.1 t)) (Q x) := by
    have hmeas : Measurable fun y : EReal => ∫ ω', ξm ω' ∂Q y :=
      (hξm_meas.stronglyMeasurable.integral_kernel (κ := Q)).measurable
    refine Integrable.of_bound (hmeas.comp hcoord).aestronglyMeasurable C
      (ae_of_all _ fun ω => ?_)
    have hprob' : IsProbabilityMeasure (Q (ω.1 t)) :=
      hQmarkov.isMarkovKernel.isProbabilityMeasure (ω.1 t)
    have h := norm_integral_le_of_norm_le_const (μ := Q (ω.1 t))
      (f := fun ω' : ContinuousPath EReal => ξm ω')
      (ae_of_all _ fun ω' => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hξm_nonneg _)] using hξm_le ω')
    rwa [probReal_univ, mul_one] at h
  have hsplit_integral (y : EReal) : ∫ ω', ξ ω' ∂Q y =
      ∫ ω', ξp ω' ∂Q y - ∫ ω', ξm ω' ∂Q y := by
    have hprob_y : IsProbabilityMeasure (Q y) := hQmarkov.isMarkovKernel.isProbabilityMeasure y
    have hp_int : Integrable (fun ω' : ContinuousPath EReal => ξp ω') (Q y) :=
      Integrable.of_bound hξp_meas.aestronglyMeasurable C
        (ae_of_all _ fun ω' => by
          simpa [Real.norm_eq_abs, abs_of_nonneg (hξp_nonneg _)] using hξp_le _)
    have hm_int : Integrable (fun ω' : ContinuousPath EReal => ξm ω') (Q y) :=
      Integrable.of_bound hξm_meas.aestronglyMeasurable C
        (ae_of_all _ fun ω' => by
          simpa [Real.norm_eq_abs, abs_of_nonneg (hξm_nonneg _)] using hξm_le _)
    rw [← integral_sub hp_int hm_int]
    exact integral_congr_ae (ae_of_all _ fun ω' => by
      dsimp only [ξp, ξm]
      exact hsplit (ξ ω'))
  calc ∫ ω, ξ (ContinuousPath.shift t ω) ∂Q x
      = ∫ ω, (ξp (ContinuousPath.shift t ω) - ξm (ContinuousPath.shift t ω)) ∂Q x := by
        congr 1
        funext ω
        dsimp only [ξp, ξm]
        exact hsplit (ξ (ContinuousPath.shift t ω))
    _ = ∫ ω, ξp (ContinuousPath.shift t ω) ∂Q x -
        ∫ ω, ξm (ContinuousPath.shift t ω) ∂Q x := integral_sub hint_p_shift hint_m_shift
    _ = ∫ ω, ∫ ω', ξp ω' ∂Q (ω.1 t) ∂Q x -
        ∫ ω, ∫ ω', ξm ω' ∂Q (ω.1 t) ∂Q x := by
        rw [integral_shift_eq_of_nonneg hQmarkov x t hξp_meas hξp_nonneg hξp_le,
          integral_shift_eq_of_nonneg hQmarkov x t hξm_meas hξm_nonneg hξm_le]
    _ = ∫ ω, (∫ ω', ξp ω' ∂Q (ω.1 t) - ∫ ω', ξm ω' ∂Q (ω.1 t)) ∂Q x :=
        (integral_sub hint_p_inner hint_m_inner).symm
    _ = ∫ ω, ∫ ω', ξ ω' ∂Q (ω.1 t) ∂Q x := by
        congr 1
        funext ω
        exact (hsplit_integral (ω.1 t)).symm

/-- The zero extension is additive in the function. -/
private lemma zeroExtend_add (f g : C₀(withEntranceBoundaries I P, ℝ)) :
    Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) (f + g) 0 =
      Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 +
        Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) g 0 := by
  funext y
  by_cases hy : ∃ z : withEntranceBoundaries I P, (z : EReal) = y
  · obtain ⟨z, rfl⟩ := hy
    simp
  · have hb : ¬∃ z : withEntranceBoundaries I P, (z : EReal) = y := hy
    rw [Function.extend_apply' (f := (Subtype.val : withEntranceBoundaries I P → EReal))
        (g := f + g) (e' := 0) (b := y) hb, Pi.add_apply,
      Function.extend_apply' (f := (Subtype.val : withEntranceBoundaries I P → EReal))
        (g := f) (e' := 0) (b := y) hb,
      Function.extend_apply' (f := (Subtype.val : withEntranceBoundaries I P → EReal))
        (g := g) (e' := 0) (b := y) hb]
    simp

/-- The zero extension is homogeneous in the function. -/
private lemma zeroExtend_smul (c : ℝ) (f : C₀(withEntranceBoundaries I P, ℝ)) :
    Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) (c • f) 0 =
      c • Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 := by
  funext y
  by_cases hy : ∃ z : withEntranceBoundaries I P, (z : EReal) = y
  · obtain ⟨z, rfl⟩ := hy
    simp
  · have hb : ¬∃ z : withEntranceBoundaries I P, (z : EReal) = y := hy
    rw [Function.extend_apply' (f := (Subtype.val : withEntranceBoundaries I P → EReal))
        (g := c • f) (e' := 0) (b := y) hb, Pi.smul_apply, smul_eq_mul,
      Function.extend_apply' (f := (Subtype.val : withEntranceBoundaries I P → EReal))
        (g := f) (e' := 0) (b := y) hb]
    simp

/-- Additivity of `Tfun` in the function. -/
private lemma Tfun_add (hp : IsRegularDiffusion I P) {Q : Kernel EReal (ContinuousPath EReal)}
    (hQmarkov : IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (t : ℝ≥0) (f g : C₀(withEntranceBoundaries I P, ℝ)) (x : withEntranceBoundaries I P) :
    Tfun Q t (f + g) x = Tfun Q t f x + Tfun Q t g x := by
  have hprob : IsProbabilityMeasure (Q (x : EReal)) :=
    hQmarkov.isMarkovKernel.isProbabilityMeasure (x : EReal)
  have hint_f := integrable_zeroExtend_comp hp
    (fun y => hQmarkov.isMarkovKernel.isProbabilityMeasure y) f t (x : EReal)
  have hint_g := integrable_zeroExtend_comp hp
    (fun y => hQmarkov.isMarkovKernel.isProbabilityMeasure y) g t (x : EReal)
  change ∫ ω, Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) (f + g) 0 (ω.1 t)
      ∂Q (x : EReal) =
    (∫ ω, Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (ω.1 t)
      ∂Q (x : EReal)) +
    ∫ ω, Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) g 0 (ω.1 t)
      ∂Q (x : EReal)
  rw [zeroExtend_add]
  simp_rw [Pi.add_apply]
  exact integral_add hint_f hint_g

/-- Homogeneity of `Tfun` in the function. -/
private lemma Tfun_smul (t : ℝ≥0) (c : ℝ) (f : C₀(withEntranceBoundaries I P, ℝ))
    (x : withEntranceBoundaries I P) :
    Tfun Q t (c • f) x = c * Tfun Q t f x := by
  change ∫ ω, Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) (c • f) 0 (ω.1 t)
      ∂Q (x : EReal) =
    c * ∫ ω, Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (ω.1 t)
      ∂Q (x : EReal)
  rw [zeroExtend_smul]
  simp_rw [Pi.smul_apply, smul_eq_mul]
  exact integral_const_mul c _

/-- The bounded continuous function `Tfun` at a fixed time and a fixed element of `C₀`. -/
private noncomputable def TfunC₀ (Q : Kernel EReal (ContinuousPath EReal)) (hp : IsRegularDiffusion I P)
    (hQeq : ∀ x, ¬ IsEntranceBoundary I P x → Q x = P x)
    (hQmarkov : IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (hQent : ∀ e, IsEntranceBoundary I P e → ∀ᵐ ω ∂Q e, ∀ t, 0 < t →
      ω.1 t ∈ closure ((↑) '' I : Set EReal) ∧ ω.1 t ≠ e)
    (hQcont : ∀ t (F : C(EReal, ℝ)),
      ContinuousOn (StateContinuity.obs Q F t) (closure ((↑) '' I : Set EReal)))
    (t : ℝ≥0) (f : C₀(withEntranceBoundaries I P, ℝ)) :
    C₀(withEntranceBoundaries I P, ℝ) where
  toFun := Tfun Q t f
  continuous_toFun := continuous_Tfun hp hQeq hQmarkov hQent hQcont t f
  zero_at_infty' := zeroAtInfty_Tfun hp hQeq hQmarkov hQent hQcont t f

/-- The norm of `TfunC₀` is bounded by the norm of its argument. -/
private lemma norm_TfunC₀_le (hp : IsRegularDiffusion I P) {Q : Kernel EReal (ContinuousPath EReal)}
    (hQeq : ∀ x, ¬ IsEntranceBoundary I P x → Q x = P x)
    (hQmarkov : IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (hQent : ∀ e, IsEntranceBoundary I P e → ∀ᵐ ω ∂Q e, ∀ t, 0 < t →
      ω.1 t ∈ closure ((↑) '' I : Set EReal) ∧ ω.1 t ≠ e)
    (hQcont : ∀ t (F : C(EReal, ℝ)),
      ContinuousOn (StateContinuity.obs Q F t) (closure ((↑) '' I : Set EReal)))
    (t : ℝ≥0) (f : C₀(withEntranceBoundaries I P, ℝ)) :
    ‖TfunC₀ Q hp hQeq hQmarkov hQent hQcont t f‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (norm_nonneg f)]
  intro x
  change ‖Tfun Q t f x‖ ≤ ‖f‖
  have hprob : IsProbabilityMeasure (Q (x : EReal)) :=
    hQmarkov.isMarkovKernel.isProbabilityMeasure (x : EReal)
  have h := norm_integral_le_of_norm_le_const (μ := Q (x : EReal))
    (f := fun ω : ContinuousPath EReal =>
      Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (ω.1 t))
    (ae_of_all _ fun ω => by
      simpa [Real.norm_eq_abs] using abs_zeroExtend_le f (ω.1 t))
  rwa [probReal_univ, mul_one] at h

/-- The continuous linear operator `T_t f(x) = E_x[f(X_t)]` on `C₀` of the augmented interval. -/
private noncomputable def TCLM (Q : Kernel EReal (ContinuousPath EReal)) (hp : IsRegularDiffusion I P)
    (hQeq : ∀ x, ¬ IsEntranceBoundary I P x → Q x = P x)
    (hQmarkov : IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (hQent : ∀ e, IsEntranceBoundary I P e → ∀ᵐ ω ∂Q e, ∀ t, 0 < t →
      ω.1 t ∈ closure ((↑) '' I : Set EReal) ∧ ω.1 t ≠ e)
    (hQcont : ∀ t (F : C(EReal, ℝ)),
      ContinuousOn (StateContinuity.obs Q F t) (closure ((↑) '' I : Set EReal)))
    (t : ℝ≥0) :
    C₀(withEntranceBoundaries I P, ℝ) →L[ℝ] C₀(withEntranceBoundaries I P, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f => TfunC₀ Q hp hQeq hQmarkov hQent hQcont t f
      map_add' := fun f g => by
        ext x
        exact Tfun_add hp hQmarkov t f g x
      map_smul' := fun c f => by
        ext x
        change Tfun Q t (c • f) x = c * Tfun Q t f x
        exact Tfun_smul t c f x }
    1
    (fun f => by
      rw [one_mul]
      exact norm_TfunC₀_le hp hQeq hQmarkov hQent hQcont t f)

/-- The value of `TCLM` is `Tfun`. -/
private lemma TCLM_apply (Q : Kernel EReal (ContinuousPath EReal)) (hp : IsRegularDiffusion I P)
    (hQeq : ∀ x, ¬ IsEntranceBoundary I P x → Q x = P x)
    (hQmarkov : IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (hQent : ∀ e, IsEntranceBoundary I P e → ∀ᵐ ω ∂Q e, ∀ t, 0 < t →
      ω.1 t ∈ closure ((↑) '' I : Set EReal) ∧ ω.1 t ≠ e)
    (hQcont : ∀ t (F : C(EReal, ℝ)),
      ContinuousOn (StateContinuity.obs Q F t) (closure ((↑) '' I : Set EReal)))
    (t : ℝ≥0) (f : C₀(withEntranceBoundaries I P, ℝ)) :
    ⇑(TCLM Q hp hQeq hQmarkov hQent hQcont t f) = Tfun Q t f := rfl

/-- `TCLM` has operator norm at most one. -/
private lemma norm_TCLM_le_one (Q : Kernel EReal (ContinuousPath EReal)) (hp : IsRegularDiffusion I P)
    (hQeq : ∀ x, ¬ IsEntranceBoundary I P x → Q x = P x)
    (hQmarkov : IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (hQent : ∀ e, IsEntranceBoundary I P e → ∀ᵐ ω ∂Q e, ∀ t, 0 < t →
      ω.1 t ∈ closure ((↑) '' I : Set EReal) ∧ ω.1 t ≠ e)
    (hQcont : ∀ t (F : C(EReal, ℝ)),
      ContinuousOn (StateContinuity.obs Q F t) (closure ((↑) '' I : Set EReal)))
    (t : ℝ≥0) :
    ‖TCLM Q hp hQeq hQmarkov hQent hQcont t‖ ≤ 1 := by
  unfold TCLM
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The zero extension of `Tfun` agrees on the closure of the interval with the inner integral
defining `Tfun`. -/
private lemma zeroExtend_Tfun_eq_integral (hp : IsRegularDiffusion I P)
    {Q : Kernel EReal (ContinuousPath EReal)}
    (hQeq : ∀ x, ¬ IsEntranceBoundary I P x → Q x = P x)
    (t : ℝ≥0) (f : C₀(withEntranceBoundaries I P, ℝ)) {y : EReal} :
    Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) (Tfun Q t f) 0 y =
      ∫ ω, Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (ω.1 t)
        ∂Q y := by
  by_cases hyJ : y ∈ withEntranceBoundaries I P
  · have h := Subtype.val_injective.extend_apply (Tfun Q t f) 0
      (⟨y, hyJ⟩ : withEntranceBoundaries I P)
    have h' : Function.extend (Subtype.val : withEntranceBoundaries I P → EReal)
        (Tfun Q t f) 0 y = Tfun Q t f ⟨y, hyJ⟩ := by
      simpa using h
    rw [h']
    rfl
  · have hb : ¬∃ z : withEntranceBoundaries I P, (z : EReal) = y := by
      rintro ⟨z, hz⟩
      exact hyJ (hz ▸ z.2)
    rw [Function.extend_apply' (f := (Subtype.val : withEntranceBoundaries I P → EReal))
      (g := Tfun Q t f) (e' := 0) (b := y) hb]
    symm
    have hxI : y ∉ ((↑) '' I : Set EReal) := fun h => hyJ (Or.inl h)
    have hnotEnt : ¬ IsEntranceBoundary I P y := fun h => hyJ (Or.inr h)
    have hQy : Q y = P y := hQeq y hnotEnt
    have hae : ∀ᵐ ω ∂Q y, ω.1 t = y := by
      rw [hQy]
      filter_upwards [hp.ae_eq_of_notMem y hxI] with ω hω
      exact hω t
    have hlim : ∀ᵐ ω ∂Q y,
        Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (ω.1 t) = 0 := by
      filter_upwards [hae] with ω hω
      rw [hω]
      exact Function.extend_apply' (f := (Subtype.val : withEntranceBoundaries I P → EReal))
        (g := f) (e' := 0) (b := y) hb
    rw [integral_congr_ae hlim]
    simp

/-- The semigroup property of `Tfun` at two times. -/
private lemma Tfun_add_time (hp : IsRegularDiffusion I P)
    {Q : Kernel EReal (ContinuousPath EReal)}
    (hQeq : ∀ x, ¬ IsEntranceBoundary I P x → Q x = P x)
    (hQmarkov : IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (hQent : ∀ e, IsEntranceBoundary I P e → ∀ᵐ ω ∂Q e, ∀ t, 0 < t →
      ω.1 t ∈ closure ((↑) '' I : Set EReal) ∧ ω.1 t ≠ e)
    (hQcont : ∀ t (F : C(EReal, ℝ)),
      ContinuousOn (StateContinuity.obs Q F t) (closure ((↑) '' I : Set EReal)))
    (s t : ℝ≥0) (f : C₀(withEntranceBoundaries I P, ℝ))
    (x : withEntranceBoundaries I P) :
    Tfun Q (s + t) f x =
      Tfun Q s (TfunC₀ Q hp hQeq hQmarkov hQent hQcont t f) x := by
  let ξ : ContinuousPath EReal → ℝ := fun ω =>
    Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (ω.1 t)
  have hξ_meas : Measurable ξ :=
    (measurable_zeroExtend hp f).comp ((measurable_pi_apply t).comp measurable_subtype_coe)
  have hξ_bound : ∀ ω, |ξ ω| ≤ ‖f‖ := fun ω => abs_zeroExtend_le f (ω.1 t)
  have hL : Tfun Q (s + t) f x = ∫ ω, ξ (ContinuousPath.shift s ω) ∂Q (x : EReal) := by
    rw [Tfun]
    congr 1
    funext ω
    dsimp only [ξ]
    have hshift : (ContinuousPath.shift s ω).1 t = ω.1 (s + t) := by
      change ω.1 (t + s) = ω.1 (s + t)
      rw [add_comm]
    rw [hshift]
  have hae := ae_mem_closure_of_mem hp hQeq hQmarkov hQent
    (withEntranceBoundaries_subset_closure x.2)
  calc Tfun Q (s + t) f x
      = ∫ ω, ξ (ContinuousPath.shift s ω) ∂Q (x : EReal) := hL
    _ = ∫ ω, ∫ ω', ξ ω' ∂Q (ω.1 s) ∂Q (x : EReal) :=
        integral_shift_eq hQmarkov (x : EReal) s hξ_meas hξ_bound (norm_nonneg f)
    _ = ∫ ω, Function.extend (Subtype.val : withEntranceBoundaries I P → EReal)
          (Tfun Q t f) 0 (ω.1 s) ∂Q (x : EReal) := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with ω hω
        exact (zeroExtend_Tfun_eq_integral hp hQeq t f).symm
    _ = Tfun Q s (TfunC₀ Q hp hQeq hQmarkov hQent hQcont t f) x := rfl

/-- The identity law at time zero. -/
private lemma Tfun_zero {Q : Kernel EReal (ContinuousPath EReal)}
    (hQmarkov : IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (f : C₀(withEntranceBoundaries I P, ℝ)) (x : withEntranceBoundaries I P) :
    Tfun Q 0 f x = f x := by
  have hprob : IsProbabilityMeasure (Q (x : EReal)) :=
    hQmarkov.isMarkovKernel.isProbabilityMeasure (x : EReal)
  have hae : ∀ᵐ ω ∂Q (x : EReal), ω.1 0 = (x : EReal) :=
    hQmarkov.ae_eval_zero (x : EReal)
  have hlim : ∀ᵐ ω ∂Q (x : EReal),
      Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (ω.1 0) =
        Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (x : EReal) :=
    hae.mono fun ω hω => by rw [hω]
  rw [Tfun, integral_congr_ae hlim, integral_const, probReal_univ, one_smul]
  exact Subtype.val_injective.extend_apply f 0 x

/-- Nonnegativity of `Tfun`. -/
private lemma Tfun_nonneg (f : C₀(withEntranceBoundaries I P, ℝ))
    (hf : ∀ x, 0 ≤ f x) (t : ℝ≥0) (x : withEntranceBoundaries I P) :
    0 ≤ Tfun Q t f x := by
  change 0 ≤ ∫ ω, Function.extend (Subtype.val : withEntranceBoundaries I P → EReal)
    f 0 (ω.1 t) ∂Q (x : EReal)
  refine integral_nonneg fun ω => ?_
  by_cases hy : ∃ z : withEntranceBoundaries I P, (z : EReal) = ω.1 t
  · obtain ⟨z, hz⟩ := hy
    rw [← hz]
    rw [Subtype.val_injective.extend_apply]
    exact hf z
  · rw [Function.extend_apply' (f := (Subtype.val : withEntranceBoundaries I P → EReal))
      (g := f) (e' := 0) (b := ω.1 t) hy]
    simp

/-- Continuity at time zero of `Tfun`, for a fixed function and state. -/
private lemma Tfun_tendsto_zero (hp : IsRegularDiffusion I P)
    {Q : Kernel EReal (ContinuousPath EReal)}
    (hQeq : ∀ x, ¬ IsEntranceBoundary I P x → Q x = P x)
    (hQmarkov : IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (hQent : ∀ e, IsEntranceBoundary I P e → ∀ᵐ ω ∂Q e, ∀ t, 0 < t →
      ω.1 t ∈ closure ((↑) '' I : Set EReal) ∧ ω.1 t ≠ e)
    (f : C₀(withEntranceBoundaries I P, ℝ)) (x : withEntranceBoundaries I P) :
    Tendsto (fun t : ℝ≥0 => Tfun Q t f x) (𝓝 0) (𝓝 (f x)) := by
  have hprob : IsProbabilityMeasure (Q (x : EReal)) :=
    hQmarkov.isMarkovKernel.isProbabilityMeasure (x : EReal)
  obtain ⟨g, hg⟩ := exists_continuousMap_closureInterval hp f
  have haeD := ae_mem_closure_of_mem hp hQeq hQmarkov hQent
    (withEntranceBoundaries_subset_closure x.2)
  have hae0 := hQmarkov.ae_eval_zero (x : EReal)
  have hlim : ∀ᵐ ω ∂Q (x : EReal), Tendsto (fun t : ℝ≥0 =>
      Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (ω.1 t))
      (𝓝 0) (𝓝 (Function.extend (Subtype.val : withEntranceBoundaries I P → EReal)
        f 0 (x : EReal))) := by
    filter_upwards [haeD, hae0] with ω hωD hω0
    have hφ : Continuous fun t : ℝ≥0 =>
        (⟨ω.1 t, hωD t⟩ : closure ((↑) '' I : Set EReal)) :=
      Continuous.subtype_mk ω.2 hωD
    have h1 : Tendsto (fun t : ℝ≥0 => g ⟨ω.1 t, hωD t⟩) (𝓝 0)
        (𝓝 (g ⟨x, withEntranceBoundaries_subset_closure x.2⟩)) := by
      have h0 : (⟨ω.1 0, hωD 0⟩ : closure ((↑) '' I : Set EReal)) =
          ⟨x, withEntranceBoundaries_subset_closure x.2⟩ := by
        apply Subtype.ext
        exact hω0
      have hcont := (g.continuous.tendsto
        (⟨ω.1 0, hωD 0⟩ : closure ((↑) '' I : Set EReal))).comp (hφ.tendsto 0)
      rwa [h0] at hcont
    have hfun : (fun t : ℝ≥0 => g ⟨ω.1 t, hωD t⟩) =
        fun t => Function.extend (Subtype.val : withEntranceBoundaries I P → EReal)
          f 0 (ω.1 t) := by
      funext t
      exact hg ⟨ω.1 t, hωD t⟩
    have htarget : g ⟨x, withEntranceBoundaries_subset_closure x.2⟩ =
        Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (x : EReal) :=
      hg ⟨x, withEntranceBoundaries_subset_closure x.2⟩
    rwa [hfun, htarget] at h1
  have hmeas : ∀ t : ℝ≥0, AEStronglyMeasurable (fun ω : ContinuousPath EReal =>
      Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (ω.1 t))
      (Q (x : EReal)) := fun t =>
    ((measurable_zeroExtend hp f).comp
      ((measurable_pi_apply t).comp measurable_subtype_coe)).aestronglyMeasurable
  have hbound : ∀ᶠ t in 𝓝 (0 : ℝ≥0), ∀ᵐ ω ∂Q (x : EReal),
      ‖Function.extend (Subtype.val : withEntranceBoundaries I P → EReal) f 0 (ω.1 t)‖ ≤ ‖f‖ :=
    Filter.Eventually.of_forall fun t => ae_of_all _ fun ω => by
      simpa [Real.norm_eq_abs] using abs_zeroExtend_le f (ω.1 t)
  have hbound_int : Integrable (fun _ : ContinuousPath EReal => ‖f‖) (Q (x : EReal)) :=
    integrable_const _
  have hconv := tendsto_integral_filter_of_dominated_convergence
    (l := 𝓝 (0 : ℝ≥0)) (μ := Q (x : EReal))
    (F := fun t ω => Function.extend (Subtype.val : withEntranceBoundaries I P → EReal)
      f 0 (ω.1 t))
    (f := fun _ => Function.extend (Subtype.val : withEntranceBoundaries I P → EReal)
      f 0 (x : EReal))
    (bound := fun _ => ‖f‖) (Filter.Eventually.of_forall hmeas) hbound hbound_int hlim
  have hconv' : Tendsto (fun t : ℝ≥0 => Tfun Q t f x) (𝓝 0)
      (𝓝 (Function.extend (Subtype.val : withEntranceBoundaries I P → EReal)
        f 0 (x : EReal))) := by
    simpa [Tfun, integral_const, probReal_univ] using hconv
  have hxval : Function.extend (Subtype.val : withEntranceBoundaries I P → EReal)
      f 0 (x : EReal) = f x :=
    Subtype.val_injective.extend_apply f 0 x
  rwa [hxval] at hconv'

/-- `TCLM` is a Feller semigroup on the augmented interval. -/
private lemma TCLM_isFellerSemigroup (Q : Kernel EReal (ContinuousPath EReal))
    (hp : IsRegularDiffusion I P)
    (hQeq : ∀ x, ¬ IsEntranceBoundary I P x → Q x = P x)
    (hQmarkov : IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t)
      (Filtration.pathRightCont Continuous) ContinuousPath.shift Q)
    (hQent : ∀ e, IsEntranceBoundary I P e → ∀ᵐ ω ∂Q e, ∀ t, 0 < t →
      ω.1 t ∈ closure ((↑) '' I : Set EReal) ∧ ω.1 t ≠ e)
    (hQcont : ∀ t (F : C(EReal, ℝ)),
      ContinuousOn (StateContinuity.obs Q F t) (closure ((↑) '' I : Set EReal))) :
    IsFellerSemigroup (TCLM Q hp hQeq hQmarkov hQent hQcont) where
  zero := by
    ext f x
    change Tfun Q 0 f x = f x
    exact Tfun_zero hQmarkov f x
  add := by
    intro s t
    ext f x
    change Tfun Q (s + t) f x =
      Tfun Q s (TfunC₀ Q hp hQeq hQmarkov hQent hQcont t f) x
    exact Tfun_add_time hp hQeq hQmarkov hQent hQcont s t f x
  nonneg := by
    intro t f hf x
    change 0 ≤ Tfun Q t f x
    exact Tfun_nonneg f hf t x
  norm_le_one := by
    intro t
    exact norm_TCLM_le_one Q hp hQeq hQmarkov hQent hQcont t
  tendsto_zero := by
    intro f x
    change Tendsto (fun t : ℝ≥0 => Tfun Q t f x) (𝓝 0) (𝓝 (f x))
    exact Tfun_tendsto_zero hp hQeq hQmarkov hQent f x

end EntranceOperators

/-- [kallenberg2021], Theorem 33.13: let `X` be a regular diffusion in `I`, on any scale, and let
`Ī` be the interval `I` with the entrance boundaries of `X` attached. Then `X` extends to a
continuous Feller process on `Ī`: there are a Feller semigroup `T` on `C₀(Ī)` and laws `Q_x`, on the
continuous paths in the extended line, such that `Q_x = P_x` if `x` is not an entrance boundary, `Q`
is a Markov family, and `T_t f(x) = E_x (f(X_t) ; X_t ∈ Ī)`. The process is killed when it reaches
an endpoint outside `I`. Started at an entrance boundary `e`, it leaves `e` at once and does not
come back. -/
theorem exists_isFellerSemigroup_withEntranceBoundaries (hP : IsRegularDiffusion I P) :
    ∃ (T : ℝ≥0 → C₀(withEntranceBoundaries I P, ℝ) →L[ℝ] C₀(withEntranceBoundaries I P, ℝ)) (Q : Kernel EReal (ContinuousPath EReal)),
      IsFellerSemigroup T ∧ (∀ x, ¬ IsEntranceBoundary I P x → Q x = P x) ∧
        IsMarkovFamily (fun t (ω : ContinuousPath EReal) ↦ ω.1 t) (Filtration.pathRightCont Continuous) ContinuousPath.shift Q ∧
        (∀ t (f : C₀(withEntranceBoundaries I P, ℝ)) (x : withEntranceBoundaries I P),
          T t f x = ∫ ω, Function.extend Subtype.val f 0 (ω.1 t) ∂Q (x : EReal)) ∧
        ∀ e, IsEntranceBoundary I P e → ∀ᵐ ω ∂Q e, ∀ t, 0 < t → ω.1 t ∈ closure ((↑) '' I : Set EReal) ∧ ω.1 t ≠ e := by
  obtain ⟨Q, hQeq, hQmarkov, hQent, hQcont⟩ := ExtendedFamily.extend hP
  refine ⟨EntranceOperators.TCLM Q hP hQeq hQmarkov hQent hQcont, Q, ?_, hQeq, hQmarkov, ?_, hQent⟩
  · exact EntranceOperators.TCLM_isFellerSemigroup Q hP hQeq hQmarkov hQent hQcont
  · intro t f x
    change EntranceOperators.Tfun Q t f x = _
    rfl

end Kallenberg.Internal.OneDimensionalDiffusions
