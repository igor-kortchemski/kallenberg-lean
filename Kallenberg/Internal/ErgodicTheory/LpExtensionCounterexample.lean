/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsContractions
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Analysis.Real.Cardinality

/-! # Auxiliary results: Without σ-finiteness there may be no action on L^∞

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.L1LinftyContractions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- Two copies of the real line, without any inherited measurable-space structure. -/
private structure TwoLines where
  x : ℝ
  b : Bool

private def twoLinesSection (B : Set TwoLines) (b : Bool) : Set ℝ :=
  {x | (⟨x, b⟩ : TwoLines) ∈ B}

@[instance_reducible]
private def twoLinesMeasurableSpace : MeasurableSpace TwoLines where
  MeasurableSet' B := ∀ b : Bool, (twoLinesSection B b).Countable ∨ (twoLinesSection B b)ᶜ.Countable
  measurableSet_empty := by
    intro b
    left
    change ({x | (⟨x, b⟩ : TwoLines) ∈ (∅ : Set TwoLines)}).Countable
    simp
  measurableSet_compl := by
    intro B hB b
    have hsec : twoLinesSection Bᶜ b = (twoLinesSection B b)ᶜ := by
      ext x
      simp [twoLinesSection]
    rw [hsec, compl_compl]
    rcases hB b with h | h
    · exact Or.inr h
    · exact Or.inl h
  measurableSet_iUnion := by
    intro s hs b
    have hsec : twoLinesSection (⋃ i, s i) b = ⋃ i, twoLinesSection (s i) b := by
      ext x
      simp [twoLinesSection]
    rw [hsec]
    by_cases h : ∃ i, (twoLinesSection (s i) b)ᶜ.Countable
    · right
      rcases h with ⟨i, hi⟩
      refine hi.mono ?_
      intro x hx hxi
      exact hx (Set.mem_iUnion.2 ⟨i, hxi⟩)
    · left
      refine Set.countable_iUnion fun i => ?_
      rcases hs i b with hi | hi
      · exact hi
      · exact False.elim (h ⟨i, hi⟩)

attribute [local instance] twoLinesMeasurableSpace

private lemma measurableSet_iff_sections (B : Set TwoLines) :
    MeasurableSet B ↔ ∀ b : Bool, (twoLinesSection B b).Countable ∨ (twoLinesSection B b)ᶜ.Countable :=
  Iff.rfl

private lemma measurableSet_of_countable {s : Set TwoLines} (hs : s.Countable) : MeasurableSet s := by
  rw [measurableSet_iff_sections]
  intro b
  left
  have hpre : twoLinesSection s b =
      (fun x : ℝ => (⟨x, b⟩ : TwoLines)) ⁻¹' s := by
    ext x
    rfl
  rw [hpre]
  exact hs.preimage (f := fun x : ℝ => (⟨x, b⟩ : TwoLines))
    (fun x y h => congrArg TwoLines.x h)

private lemma measurableSet_of_countable_compl {s : Set TwoLines} (hs : sᶜ.Countable) :
    MeasurableSet s := by
  simpa using (measurableSet_of_countable hs).compl

private lemma measurableSingletonClass_twoLines : MeasurableSingletonClass TwoLines where
  measurableSet_singleton p := measurableSet_of_countable (Set.countable_singleton p)

attribute [local instance] measurableSingletonClass_twoLines

private noncomputable def flipPoint (p : TwoLines) : TwoLines :=
  if p.x < 0 then ⟨p.x, !p.b⟩ else p

private lemma flipPoint_involutive : Function.Involutive flipPoint := by
  intro p
  unfold flipPoint
  by_cases hp : p.x < 0
  · simp [hp]
  · simp [hp]

private noncomputable def flipEquiv : TwoLines ≃ TwoLines where
  toFun := flipPoint
  invFun := flipPoint
  left_inv := flipPoint_involutive
  right_inv := flipPoint_involutive

private lemma countable_preimage_flipPoint {s : Set TwoLines} (hs : s.Countable) :
    (flipPoint ⁻¹' s).Countable := by
  have h : flipPoint ⁻¹' s = flipPoint '' s := by
    ext p
    constructor
    · intro hp
      refine ⟨flipPoint p, hp, ?_⟩
      exact flipPoint_involutive p
    · rintro ⟨q, hq, rfl⟩
      simpa [flipPoint_involutive q] using hq
  rw [h]
  exact hs.image flipPoint

private lemma measurable_of_countable_support {f : TwoLines → ℝ}
    (hf : (Function.support f).Countable) : Measurable f := by
  intro U hU
  by_cases h0 : (0 : ℝ) ∈ U
  · apply measurableSet_of_countable_compl
    refine hf.mono ?_
    intro p hp
    by_contra hps
    have hfzero : f p = 0 := by simpa [Function.mem_support] using hps
    exact hp (by change f p ∈ U; rw [hfzero]; exact h0)
  · apply measurableSet_of_countable
    refine hf.mono ?_
    intro p hp
    change f p ≠ 0
    intro hz
    exact h0 (hz ▸ hp)

private lemma support_comp_flipPoint_countable {f : TwoLines → ℝ}
    (hf : (Function.support f).Countable) :
    (Function.support (f ∘ flipPoint)).Countable := by
  change (flipPoint ⁻¹' Function.support f).Countable
  exact countable_preimage_flipPoint hf

private lemma support_countable_of_memLp_one {f : TwoLines → ℝ}
    (hf : MemLp f 1 (Measure.count : Measure TwoLines)) :
    (Function.support f).Countable := by
  have hsum_ne_top : ∑' p : TwoLines, ‖f p‖ₑ ≠ ∞ := by
    rw [← lintegral_count (fun p : TwoLines => ‖f p‖ₑ)]
    rw [← eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable]
    exact hf.ne
  have hsupport_norm : (Function.support fun p : TwoLines => ‖f p‖ₑ).Countable :=
    Summable.countable_support_ennreal hsum_ne_top
  refine Set.Countable.mono ?_ hsupport_norm
  intro p hp
  change ‖f p‖ₑ ≠ 0
  simpa [Function.mem_support] using hp

private lemma measurable_comp_flipPoint_of_memLp_one {f : TwoLines → ℝ}
    (hf : MemLp f 1 (Measure.count : Measure TwoLines)) : Measurable (f ∘ flipPoint) :=
  measurable_of_countable_support (support_comp_flipPoint_countable (support_countable_of_memLp_one hf))

private lemma eLpNorm_one_comp_flipPoint {f : TwoLines → ℝ}
    (hf : MemLp f 1 (Measure.count : Measure TwoLines)) :
    eLpNorm (f ∘ flipPoint) 1 Measure.count = eLpNorm f 1 Measure.count := by
  rw [eLpNorm_one_eq_lintegral_enorm (measurable_comp_flipPoint_of_memLp_one hf).aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable, lintegral_count, lintegral_count]
  exact (flipEquiv).tsum_eq (fun p : TwoLines => ‖f p‖ₑ)

private lemma toLp_apply_count {p : ℝ≥0∞} {g : TwoLines → ℝ}
    (h : MemLp g p (Measure.count : Measure TwoLines)) (x : TwoLines) :
    ((h.toLp g : Lp ℝ p Measure.count) : TwoLines → ℝ) x = g x :=
  Measure.ae_count_iff.mp (MemLp.coeFn_toLp h) x

private lemma Lp_add_apply_count {p : ℝ≥0∞} (f g : Lp ℝ p Measure.count) (x : TwoLines) :
    ((f + g : Lp ℝ p Measure.count) : TwoLines → ℝ) x = f x + g x :=
  Measure.ae_count_iff.mp (Lp.coeFn_add f g) x

private lemma Lp_smul_apply_count {p : ℝ≥0∞} (c : ℝ) (f : Lp ℝ p Measure.count)
    (x : TwoLines) :
    ((c • f : Lp ℝ p Measure.count) : TwoLines → ℝ) x = c * f x := by
  simpa using Measure.ae_count_iff.mp (Lp.coeFn_smul c f) x

private lemma Lp_le_iff_forall {p : ℝ≥0∞} (f g : Lp ℝ p Measure.count) :
    f ≤ g ↔ ∀ x : TwoLines, (f : TwoLines → ℝ) x ≤ g x := by
  rw [← Lp.coeFn_le]
  exact Measure.ae_count_iff

private lemma Lp_zero_le_iff_forall {p : ℝ≥0∞} (f : Lp ℝ p Measure.count) :
    0 ≤ f ↔ ∀ x : TwoLines, 0 ≤ (f : TwoLines → ℝ) x := by
  rw [← Lp.coeFn_nonneg]
  exact Measure.ae_count_iff

private lemma memLp_comp_flipPoint_one {f : TwoLines → ℝ}
    (hf : MemLp f 1 (Measure.count : Measure TwoLines)) :
    MemLp (f ∘ flipPoint) 1 (Measure.count : Measure TwoLines) := by
  rw [memLp_iff, eLpNorm_one_comp_flipPoint hf]
  exact hf.eLpNorm_lt_top

private noncomputable def flipLp (f : Lp ℝ 1 (Measure.count : Measure TwoLines)) :
    Lp ℝ 1 (Measure.count : Measure TwoLines) :=
  (memLp_comp_flipPoint_one (Lp.memLp f)).toLp ((f : TwoLines → ℝ) ∘ flipPoint)

private lemma flipLp_apply (f : Lp ℝ 1 (Measure.count : Measure TwoLines)) (x : TwoLines) :
    (flipLp f : TwoLines → ℝ) x = (f : TwoLines → ℝ) (flipPoint x) :=
  toLp_apply_count _ x

private lemma flipLp_add (f g : Lp ℝ 1 (Measure.count : Measure TwoLines)) :
    flipLp (f + g) = flipLp f + flipLp g := by
  apply Lp.ext
  refine Measure.ae_count_iff.mpr ?_
  intro x
  rw [flipLp_apply, Lp_add_apply_count, Lp_add_apply_count, flipLp_apply, flipLp_apply]

private lemma flipLp_smul (c : ℝ) (f : Lp ℝ 1 (Measure.count : Measure TwoLines)) :
    flipLp (c • f) = c • flipLp f := by
  apply Lp.ext
  refine Measure.ae_count_iff.mpr ?_
  intro x
  rw [flipLp_apply, Lp_smul_apply_count, Lp_smul_apply_count, flipLp_apply]

private noncomputable def flipLpLinearMap :
    Lp ℝ 1 (Measure.count : Measure TwoLines) →ₗ[ℝ]
      Lp ℝ 1 (Measure.count : Measure TwoLines) where
  toFun := flipLp
  map_add' := flipLp_add
  map_smul' := flipLp_smul

private lemma flipLp_norm (f : Lp ℝ 1 (Measure.count : Measure TwoLines)) :
    ‖flipLp f‖ = ‖f‖ := by
  rw [flipLp, Lp.norm_toLp, Lp.norm_def, eLpNorm_one_comp_flipPoint (Lp.memLp f)]

private noncomputable def flipLpCLM :
    Lp ℝ 1 (Measure.count : Measure TwoLines) →L[ℝ]
      Lp ℝ 1 (Measure.count : Measure TwoLines) :=
  flipLpLinearMap.mkContinuous 1 fun f => by
    change ‖flipLp f‖ ≤ 1 * ‖f‖
    rw [flipLp_norm]
    simp

private lemma flipLpCLM_apply (f : Lp ℝ 1 (Measure.count : Measure TwoLines)) :
    flipLpCLM f = flipLp f := rfl

private lemma eLpNorm_top_comp_flipPoint_eq {f : TwoLines → ℝ}
    (hf : AEStronglyMeasurable f (Measure.count : Measure TwoLines))
    (hfp : AEStronglyMeasurable (f ∘ flipPoint) (Measure.count : Measure TwoLines)) :
    eLpNorm (f ∘ flipPoint) ∞ (Measure.count : Measure TwoLines) =
      eLpNorm f ∞ (Measure.count : Measure TwoLines) := by
  rw [eLpNorm_exponent_top hfp, eLpNorm_exponent_top hf,
    eLpNormEssSup_count, eLpNormEssSup_count]
  exact (flipEquiv).iSup_comp (g := fun p : TwoLines => ‖f p‖ₑ)

private lemma eLpNorm_top_flipLp_le (f : Lp ℝ 1 (Measure.count : Measure TwoLines)) :
    eLpNorm (flipLpCLM f) ∞ (Measure.count : Measure TwoLines) ≤
      eLpNorm (f : TwoLines → ℝ) ∞ (Measure.count : Measure TwoLines) := by
  have hfp_meas : AEStronglyMeasurable ((f : TwoLines → ℝ) ∘ flipPoint)
      (Measure.count : Measure TwoLines) :=
    (measurable_comp_flipPoint_of_memLp_one (Lp.memLp f)).aestronglyMeasurable
  have hcongr : (flipLpCLM f : TwoLines → ℝ) =ᵐ[Measure.count]
      ((f : TwoLines → ℝ) ∘ flipPoint) := by
    refine Measure.ae_count_iff.mpr ?_
    intro x
    rw [flipLpCLM_apply]
    exact flipLp_apply f x
  rw [eLpNorm_congr_ae hcongr]
  rw [eLpNorm_top_comp_flipPoint_eq (Lp.aestronglyMeasurable f) hfp_meas]

private lemma flipLpCLM_isPositiveL1LinftyContractionOnL1 :
    IsPositiveL1LinftyContractionOnL1
      (flipLpCLM : Lp ℝ 1 (Measure.count : Measure TwoLines) →L[ℝ]
        Lp ℝ 1 (Measure.count : Measure TwoLines)) := by
  constructor
  · constructor
    · intro f hf
      rw [flipLpCLM_apply, Lp_zero_le_iff_forall]
      intro x
      rw [flipLp_apply]
      exact (Lp_zero_le_iff_forall f).mp hf (flipPoint x)
    · intro f
      rw [flipLpCLM_apply]
      exact (flipLp_norm f).le
  · intro f
    rw [flipLpCLM_apply]
    exact eLpNorm_top_flipLp_le f

private def lineSet (b : Bool) : Set TwoLines :=
  {p | p.b = b}

private lemma measurableSet_lineSet (b : Bool) : MeasurableSet (lineSet b) := by
  rw [measurableSet_iff_sections]
  intro b'
  by_cases h : b' = b
  · right
    have hsec : twoLinesSection (lineSet b) b' = Set.univ := by
      ext x
      simp [twoLinesSection, lineSet, h]
    rw [hsec]
    simp
  · left
    have hsec : twoLinesSection (lineSet b) b' = ∅ := by
      ext x
      simp [twoLinesSection, lineSet, h]
    rw [hsec]
    exact Set.countable_empty

private lemma memLp_indicator_one_top (s : Set TwoLines) (hs : MeasurableSet s) :
    MemLp (s.indicator fun _ : TwoLines => (1 : ℝ)) ∞
      (Measure.count : Measure TwoLines) := by
  refine memLp_top_of_bound (stronglyMeasurable_const.indicator hs).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ∈ s <;> simp [Set.indicator, hx]

private noncomputable def indicatorOneTop (s : Set TwoLines) (hs : MeasurableSet s) :
    Lp ℝ ∞ (Measure.count : Measure TwoLines) :=
  (memLp_indicator_one_top s hs).toLp (s.indicator fun _ : TwoLines => (1 : ℝ))

private lemma indicatorOneTop_apply (s : Set TwoLines) (hs : MeasurableSet s) (x : TwoLines) :
    (indicatorOneTop s hs : TwoLines → ℝ) x = s.indicator (fun _ : TwoLines => (1 : ℝ)) x := by
  rw [indicatorOneTop, toLp_apply_count]

private lemma memLp_one_top :
    MemLp (fun _ : TwoLines => (1 : ℝ)) ∞ (Measure.count : Measure TwoLines) := by
  refine memLp_top_of_bound stronglyMeasurable_const.aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun _ => by simp

private noncomputable def constOneTop : Lp ℝ ∞ (Measure.count : Measure TwoLines) :=
  memLp_one_top.toLp (fun _ : TwoLines => (1 : ℝ))

private lemma constOneTop_apply (x : TwoLines) :
    (constOneTop : TwoLines → ℝ) x = 1 := by
  rw [constOneTop, toLp_apply_count]

private lemma memLp_indicator_one_one (s : Set TwoLines) (hs : MeasurableSet s)
    (hfin : Measure.count s ≠ ∞) :
    MemLp (s.indicator fun _ : TwoLines => (1 : ℝ)) 1
      (Measure.count : Measure TwoLines) :=
  memLp_indicator_const 1 hs.nullMeasurableSet (1 : ℝ) (Or.inr hfin)

private noncomputable def singletonOneL1 (p : TwoLines) :
    Lp ℝ 1 (Measure.count : Measure TwoLines) :=
  (memLp_indicator_one_one {p} (measurableSet_singleton p) (by simp)).toLp
    (({p} : Set TwoLines).indicator fun _ : TwoLines => (1 : ℝ))

private lemma singletonOneL1_apply (p x : TwoLines) :
    (singletonOneL1 p : TwoLines → ℝ) x = ({p} : Set TwoLines).indicator (fun _ : TwoLines => (1 : ℝ)) x := by
  rw [singletonOneL1, toLp_apply_count]

private noncomputable def singletonOneTop (p : TwoLines) :
    Lp ℝ ∞ (Measure.count : Measure TwoLines) :=
  indicatorOneTop {p} (measurableSet_singleton p)

private lemma singletonOneTop_apply (p x : TwoLines) :
    (singletonOneTop p : TwoLines → ℝ) x = ({p} : Set TwoLines).indicator (fun _ : TwoLines => (1 : ℝ)) x := by
  rw [singletonOneTop, indicatorOneTop_apply]

private lemma flipLp_singletonOneL1 (p : TwoLines) :
    flipLp (singletonOneL1 p) = singletonOneL1 (flipPoint p) := by
  classical
  apply Lp.ext
  refine Measure.ae_count_iff.mpr ?_
  intro x
  rw [flipLp_apply, singletonOneL1_apply, singletonOneL1_apply]
  by_cases hx : x = flipPoint p
  · have hfx : flipPoint x = p := by rw [hx, flipPoint_involutive p]
    rw [Set.indicator_of_mem (by simpa using hfx), Set.indicator_of_mem (by simpa using hx)]
  · have hfx : flipPoint x ≠ p := by
      intro h
      apply hx
      calc x = flipPoint (flipPoint x) := (flipPoint_involutive x).symm
        _ = flipPoint p := by rw [h]
    rw [Set.indicator_of_notMem (by simpa using hfx), Set.indicator_of_notMem (by simpa using hx)]

private lemma singletonOneL1_ae_singletonOneTop (p : TwoLines) :
    (singletonOneL1 p : TwoLines → ℝ) =ᵐ[Measure.count]
      (singletonOneTop p : TwoLines → ℝ) := by
  refine Measure.ae_count_iff.mpr ?_
  intro x
  rw [singletonOneL1_apply, singletonOneTop_apply]

private lemma singletonOneTop_le_lineSet (p : TwoLines) :
    singletonOneTop p ≤ indicatorOneTop (lineSet p.b) (measurableSet_lineSet p.b) := by
  classical
  rw [Lp_le_iff_forall]
  intro x
  rw [singletonOneTop_apply, indicatorOneTop_apply]
  by_cases hxp : x = p
  · rw [hxp]
    simp [Set.indicator, lineSet]
  · have hxnot : x ∉ ({p} : Set TwoLines) := by simpa using hxp
    by_cases hxl : x ∈ lineSet p.b <;> simp [Set.indicator, hxnot, hxl]

private lemma norm_constOneTop : ‖constOneTop‖ = 1 := by
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable constOneTop),
    eLpNormEssSup_count]
  have hsup : (⨆ x : TwoLines, ‖(constOneTop : TwoLines → ℝ) x‖ₑ) = (1 : ℝ≥0∞) := by
    apply le_antisymm
    · refine iSup_le ?_
      intro x
      simp [constOneTop_apply]
    · have h0 : ‖(constOneTop : TwoLines → ℝ) ⟨0, false⟩‖ₑ ≤
          ⨆ x : TwoLines, ‖(constOneTop : TwoLines → ℝ) x‖ₑ :=
        le_iSup (fun x : TwoLines => ‖(constOneTop : TwoLines → ℝ) x‖ₑ) ⟨0, false⟩
      simpa [constOneTop_apply] using h0
  rw [hsup]
  simp

private lemma norm_le_one_pointwise {g : Lp ℝ ∞ (Measure.count : Measure TwoLines)}
    (hg : ‖g‖ ≤ 1) (x : TwoLines) : ‖(g : TwoLines → ℝ) x‖ ≤ 1 := by
  have hen : ‖g‖ₑ ≤ (1 : ℝ≥0∞) := by
    rw [← ofReal_norm]
    simpa using ENNReal.ofReal_le_ofReal hg
  rw [Lp.enorm_def] at hen
  rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable g), eLpNormEssSup_count] at hen
  have hx : ‖(g : TwoLines → ℝ) x‖ₑ ≤ (1 : ℝ≥0∞) :=
    (le_iSup (fun x : TwoLines => ‖(g : TwoLines → ℝ) x‖ₑ) x).trans hen
  rw [← ofReal_norm, ← ENNReal.ofReal_one] at hx
  exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp hx

private noncomputable def lineIndicatorTop (b : Bool) :
    Lp ℝ ∞ (Measure.count : Measure TwoLines) :=
  indicatorOneTop (lineSet b) (measurableSet_lineSet b)

private lemma lineIndicatorTop_apply (b : Bool) (x : TwoLines) :
    (lineIndicatorTop b : TwoLines → ℝ) x =
      (lineSet b).indicator (fun _ : TwoLines => (1 : ℝ)) x := by
  rw [lineIndicatorTop, indicatorOneTop_apply]

private lemma lineIndicatorTop_nonneg (b : Bool) : 0 ≤ lineIndicatorTop b := by
  classical
  rw [Lp_zero_le_iff_forall]
  intro x
  rw [lineIndicatorTop_apply]
  by_cases hx : x ∈ lineSet b <;> simp [Set.indicator, hx]

private lemma lineIndicatorTop_false_add_true :
    lineIndicatorTop false + lineIndicatorTop true = constOneTop := by
  apply Lp.ext
  refine Measure.ae_count_iff.mpr ?_
  intro x
  rw [Lp_add_apply_count, lineIndicatorTop_apply, lineIndicatorTop_apply, constOneTop_apply]
  rcases x with ⟨xr, b⟩
  cases b <;> simp [Set.indicator, lineSet]

private lemma section_flipPoint_image_lineSet_false :
    twoLinesSection (flipPoint '' lineSet false) false = Set.Ici (0 : ℝ) := by
  ext x
  constructor
  · rintro ⟨p, hp, hpeq⟩
    change p.b = false at hp
    change 0 ≤ x
    by_contra hx
    rw [not_le] at hx
    have hflipx : (flipPoint p).x = p.x := by
      unfold flipPoint
      split_ifs <;> rfl
    have hpx : p.x = x := hflipx.symm.trans (congrArg TwoLines.x hpeq)
    have hpflip : flipPoint p = ⟨x, !p.b⟩ := by
      unfold flipPoint
      rw [hpx]
      simp [hx]
    rw [hpflip, hp] at hpeq
    have hb : (!false) = false := congrArg TwoLines.b hpeq
    simp at hb
  · intro hx
    refine ⟨⟨x, false⟩, ?_, ?_⟩
    · rfl
    · unfold flipPoint
      simp [not_lt.mpr hx]

private lemma not_countable_Ici_zero : ¬ (Set.Ici (0 : ℝ)).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ici_real]
  exact not_le.mpr Cardinal.aleph0_lt_continuum

private lemma not_countable_Iio_zero : ¬ (Set.Iio (0 : ℝ)).Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Iio_real]
  exact not_le.mpr Cardinal.aleph0_lt_continuum

private lemma not_exists_isLpVersion_top_flipLp :
    ¬ ∃ U : Lp ℝ ∞ (Measure.count : Measure TwoLines) →L[ℝ]
        Lp ℝ ∞ (Measure.count : Measure TwoLines),
      IsPositiveLpContraction U ∧ IsLpVersion flipLpCLM U := by
  rintro ⟨U, hU, hver⟩
  let v : Lp ℝ ∞ (Measure.count : Measure TwoLines) := U (lineIndicatorTop false)
  let w : Lp ℝ ∞ (Measure.count : Measure TwoLines) := U (lineIndicatorTop true)
  have hv_nonneg_Lp : 0 ≤ v := by
    dsimp [v]
    exact hU.nonneg _ (lineIndicatorTop_nonneg false)
  have hw_nonneg_Lp : 0 ≤ w := by
    dsimp [w]
    exact hU.nonneg _ (lineIndicatorTop_nonneg true)
  have hv_nonneg : ∀ x : TwoLines, 0 ≤ (v : TwoLines → ℝ) x :=
    (Lp_zero_le_iff_forall v).mp hv_nonneg_Lp
  have hw_nonneg : ∀ x : TwoLines, 0 ≤ (w : TwoLines → ℝ) x :=
    (Lp_zero_le_iff_forall w).mp hw_nonneg_Lp
  have hvaddw : v + w = U constOneTop := by
    change U (lineIndicatorTop false) + U (lineIndicatorTop true) = U constOneTop
    rw [← map_add, lineIndicatorTop_false_add_true]
  have hUconst_norm : ‖U constOneTop‖ ≤ 1 := by
    have h := hU.norm_le constOneTop
    simpa [norm_constOneTop] using h
  have hUconst_point : ∀ x : TwoLines,
      ‖(U constOneTop : TwoLines → ℝ) x‖ ≤ 1 :=
    fun x => norm_le_one_pointwise hUconst_norm x
  have hsum_le_one : ∀ x : TwoLines,
      (v : TwoLines → ℝ) x + (w : TwoLines → ℝ) x ≤ 1 := by
    intro x
    have hval : (U constOneTop : TwoLines → ℝ) x =
        (v : TwoLines → ℝ) x + (w : TwoLines → ℝ) x := by
      rw [← hvaddw]
      exact Lp_add_apply_count v w x
    calc
      (v : TwoLines → ℝ) x + (w : TwoLines → ℝ) x
          = (U constOneTop : TwoLines → ℝ) x := hval.symm
      _ ≤ |(U constOneTop : TwoLines → ℝ) x| := le_abs_self _
      _ = ‖(U constOneTop : TwoLines → ℝ) x‖ := (Real.norm_eq_abs _).symm
      _ ≤ 1 := hUconst_point x
  have hsingle_eval : ∀ p : TwoLines,
      (U (singletonOneTop p) : TwoLines → ℝ) (flipPoint p) = 1 := by
    intro p
    have hae : (singletonOneL1 p : TwoLines → ℝ) =ᵐ[Measure.count]
        (singletonOneTop p : TwoLines → ℝ) := singletonOneL1_ae_singletonOneTop p
    have hverp : (flipLpCLM (singletonOneL1 p) : TwoLines → ℝ) =ᵐ[Measure.count]
        (U (singletonOneTop p) : TwoLines → ℝ) :=
      hver (singletonOneL1 p) (singletonOneTop p) hae
    have hpoint := Measure.ae_count_iff.mp hverp (flipPoint p)
    have hleft : (flipLpCLM (singletonOneL1 p) : TwoLines → ℝ) (flipPoint p) = 1 := by
      classical
      rw [flipLpCLM_apply, flipLp_singletonOneL1, singletonOneL1_apply]
      simp [Set.indicator]
    rw [← hpoint]
    exact hleft
  have hU_single_le_line (p : TwoLines) :
      U (singletonOneTop p) ≤ U (lineIndicatorTop p.b) := by
    refine (monotone_iff_map_nonneg U).2 hU.nonneg ?_
    simpa [lineIndicatorTop] using singletonOneTop_le_lineSet p
  have hge_false : ∀ p : TwoLines, p.b = false → 1 ≤ (v : TwoLines → ℝ) (flipPoint p) := by
    intro p hp
    have hle := (Lp_le_iff_forall _ _).mp (hU_single_le_line p) (flipPoint p)
    have hR : (U (lineIndicatorTop p.b) : TwoLines → ℝ) (flipPoint p) =
        (v : TwoLines → ℝ) (flipPoint p) := by
      dsimp [v]
      rw [hp]
    rw [hsingle_eval p, hR] at hle
    exact hle
  have hge_true : ∀ p : TwoLines, p.b = true → 1 ≤ (w : TwoLines → ℝ) (flipPoint p) := by
    intro p hp
    have hle := (Lp_le_iff_forall _ _).mp (hU_single_le_line p) (flipPoint p)
    have hR : (U (lineIndicatorTop p.b) : TwoLines → ℝ) (flipPoint p) =
        (w : TwoLines → ℝ) (flipPoint p) := by
      dsimp [w]
      rw [hp]
    rw [hsingle_eval p, hR] at hle
    exact hle
  have hcase_false : ∀ p : TwoLines, p.b = false →
      (v : TwoLines → ℝ) (flipPoint p) = 1 := by
    intro p hp
    have hge := hge_false p hp
    have hsum := hsum_le_one (flipPoint p)
    have hw0 := hw_nonneg (flipPoint p)
    linarith
  have hcase_true : ∀ p : TwoLines, p.b = true →
      (v : TwoLines → ℝ) (flipPoint p) = 0 := by
    intro p hp
    have hge := hge_true p hp
    have hsum := hsum_le_one (flipPoint p)
    have hv0 := hv_nonneg (flipPoint p)
    linarith
  have hset : {x : TwoLines | (v : TwoLines → ℝ) x = 1} =
      flipPoint '' lineSet false := by
    ext x
    constructor
    · intro hx
      by_contra hnot
      have hpb : (flipPoint x).b = true := by
        cases hb : (flipPoint x).b
        · exfalso
          apply hnot
          refine ⟨flipPoint x, ?_, ?_⟩
          · change (flipPoint x).b = false
            exact hb
          · exact flipPoint_involutive x
        · rfl
      have hvzero := hcase_true (flipPoint x) hpb
      rw [flipPoint_involutive x] at hvzero
      change (v : TwoLines → ℝ) x = 1 at hx
      rw [hvzero] at hx
      norm_num at hx
    · rintro ⟨p, hp, rfl⟩
      exact hcase_false p (by simpa [lineSet] using hp)
  have hv_meas : Measurable (v : TwoLines → ℝ) := (Lp.stronglyMeasurable v).measurable
  have hmeas_set : MeasurableSet {x : TwoLines | (v : TwoLines → ℝ) x = 1} := by
    simpa [Set.preimage, Set.mem_singleton_iff] using
      hv_meas (measurableSet_singleton (1 : ℝ))
  rw [hset] at hmeas_set
  have hsec := (measurableSet_iff_sections (flipPoint '' lineSet false)).mp hmeas_set false
  rw [section_flipPoint_image_lineSet_false] at hsec
  have hcomp : (Set.Ici (0 : ℝ))ᶜ = Set.Iio 0 := by
    ext x
    simp
  rw [hcomp] at hsec
  rcases hsec with h | h
  · exact not_countable_Ici_zero h
  · exact not_countable_Iio_zero h

/-- Without σ-finiteness, the condition on `L¹` alone does not always admit an extension to `L^∞`:
on two copies of an uncountable set with the countable-or-co-countable σ-field and counting measure,
the permutation that swaps the two copies on a half-line gives a positive `L¹`-`L^∞`-contraction on
`L¹` with no positive `L^∞`-contraction extending it. -/
theorem exists_isPositiveL1LinftyContractionOnL1_not_exists_isLpVersion_top :
    ∃ (S : Type) (_ : MeasurableSpace S) (μ : Measure S) (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ),
      IsPositiveL1LinftyContractionOnL1 T ∧
      ¬ ∃ U : Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ, IsPositiveLpContraction U ∧ IsLpVersion T U := by
  refine ⟨TwoLines, twoLinesMeasurableSpace, Measure.count, flipLpCLM, ?_, ?_⟩
  · exact flipLpCLM_isPositiveL1LinftyContractionOnL1
  · exact not_exists_isLpVersion_top_flipLp

end Kallenberg.Internal.ErgodicTheory
