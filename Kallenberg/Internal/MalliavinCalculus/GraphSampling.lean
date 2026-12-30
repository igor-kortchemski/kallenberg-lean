/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.SectionIsometry
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.L2Space

/-! # Auxiliary results: Sampling Sobolev sections on finite cells

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.GaussianConditioning`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

variable {Ω : Type u} {T : Type w} {m : MeasurableSpace Ω} [MeasurableSpace T]
variable {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}

/-- Check of `MemMalliavinSobolevProcess`: the zero process has zero two-time derivative. -/
theorem memMalliavinSobolevProcess_zero (ζ : Lp ℝ 2 μ → Ω → ℝ) (P : Measure Ω) :
    MemMalliavinSobolevProcess ζ P (0 : T → Ω → ℝ) (0 : Ω → Lp ℝ 2 μ)
      (0 : T → T → Ω → ℝ) := by
  have hDerivZero : HasMalliavinDerivativeProcess ζ P (0 : Ω → ℝ) (0 : T → Ω → ℝ) := by
    refine ⟨0, ?_, ?_⟩
    · refine ⟨memGaussianLp_zero ζ 2 P, memGaussianLp_zero ζ 2 P,
        fun _ ↦ (0 : Ω → ℝ), fun _ ↦ (0 : Ω → Lp ℝ 2 μ), ?_, ?_, ?_⟩
      · intro n
        refine ⟨0, Fin.elim0, fun _ ↦ (0 : ℝ), contDiff_const, ?_, rfl, ?_⟩
        · exact ⟨0, fun i ↦ Fin.elim0 i⟩
        · ext ω
          simp
      · simp
      · simp
    · refine ⟨?_, ?_, memGaussianLp_zero ζ 2 P, ?_⟩
      · change MemLp (fun _ : T × Ω ↦ (0 : ℝ)) 2 (μ.prod P)
        exact MemLp.zero
      · have hstrong : @StronglyMeasurable (T × Ω) ℝ _
            ((inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))
            (fun _ : T × Ω ↦ (0 : ℝ)) := stronglyMeasurable_zero
        change AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
          (fun _ : T × Ω ↦ (0 : ℝ)) (μ.prod P)
        exact hstrong.aestronglyMeasurable
      · intro h
        apply Filter.Eventually.of_forall
        intro ω
        simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, memGaussianLp_zero ζ 2 P, ?_⟩
    · change MemLp (fun _ : T × Ω ↦ (0 : ℝ)) 2 (μ.prod P)
      exact MemLp.zero
    · have hstrong : @StronglyMeasurable (T × Ω) ℝ _
          ((inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ))
          (fun _ : T × Ω ↦ (0 : ℝ)) := stronglyMeasurable_zero
      change AEStronglyMeasurable[(inferInstance : MeasurableSpace T).prod (processMeasurableSpace ζ)]
        (fun _ : T × Ω ↦ (0 : ℝ)) (μ.prod P)
      exact hstrong.aestronglyMeasurable
    · intro h
      apply Filter.Eventually.of_forall
      intro ω
      simp
  · change MemLp (fun _ : (T × T) × Ω ↦ (0 : ℝ)) 2 ((μ.prod μ).prod P)
    exact MemLp.zero
  · have hstrong : @StronglyMeasurable ((T × T) × Ω) ℝ _
        ((inferInstance : MeasurableSpace (T × T)).prod (processMeasurableSpace ζ))
        (fun _ : (T × T) × Ω ↦ (0 : ℝ)) := stronglyMeasurable_zero
    change AEStronglyMeasurable[(inferInstance : MeasurableSpace (T × T)).prod (processMeasurableSpace ζ)]
      (fun _ : (T × T) × Ω ↦ (0 : ℝ)) ((μ.prod μ).prod P)
    exact hstrong.aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun _ ↦ hDerivZero

namespace GraphSampling

/-- A measurable indicator of finite mass times an `L²` function is `L²` on the product. -/
private theorem memLp_indicator_mul_prod {α X : Type*} [MeasurableSpace α] [MeasurableSpace X]
    {μ : Measure α} {ν : Measure X} [SFinite ν] {C : Set α} (hC : MeasurableSet C) (hμC : μ C ≠ ∞)
    {g : X → ℝ} (hg : MemLp g 2 ν) :
    MemLp (fun p : α × X ↦ C.indicator (1 : α → ℝ) p.1 * g p.2) 2 (μ.prod ν) := by
  have hf_asm : AEStronglyMeasurable
      (fun p : α × X ↦ C.indicator (1 : α → ℝ) p.1 * g p.2) (μ.prod ν) := by
    have hind : Measurable (C.indicator (1 : α → ℝ)) :=
      measurable_const.indicator hC
    exact (hind.comp measurable_fst).aestronglyMeasurable.mul
      (hg.aestronglyMeasurable.comp_snd (μ := μ))
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hf_asm]
  have heq : ∀ᵐ p ∂(μ.prod ν),
      ‖C.indicator (1 : α → ℝ) p.1 * g p.2‖ₑ ^ (2 : ℝ≥0∞).toReal =
        C.indicator (fun _ : α ↦ (1 : ℝ≥0∞)) p.1 * ‖g p.2‖ₑ ^ (2 : ℝ≥0∞).toReal := by
    apply Filter.Eventually.of_forall
    intro p
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num]
    by_cases hp : p.1 ∈ C
    · simp [Set.indicator_of_mem hp]
    · simp [Set.indicator_of_notMem hp]
  have hconst : Measurable (fun _ : α ↦ (1 : ℝ≥0∞)) := measurable_const
  have hmeas_ind : AEMeasurable (C.indicator (fun _ : α ↦ (1 : ℝ≥0∞))) μ :=
    (hconst.indicator hC).aemeasurable
  have hmeas_g : AEMeasurable (fun x : X ↦ ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal) ν :=
    hg.aestronglyMeasurable.enorm.pow_const _
  rw [lintegral_congr_ae heq, lintegral_prod_mul hmeas_ind hmeas_g]
  have hCint : ∫⁻ s, C.indicator (fun _ : α ↦ (1 : ℝ≥0∞)) s ∂μ = μ C := by
    simp [lintegral_indicator hC]
  rw [hCint]
  have hgint : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ν < ∞ :=
    lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hg.eLpNorm_lt_top
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hμC) hgint

/-- The reordering of `(t, s, ω)` into `(s, (t, ω))`. -/
private noncomputable def reorderEquiv : (T × T) × Ω ≃ᵐ T × (T × Ω) :=
  ((MeasurableEquiv.prodComm (α := T) (β := T)).prodCongr (MeasurableEquiv.refl Ω)).trans
    (MeasurableEquiv.prodAssoc (α := T) (β := T) (γ := Ω))

private theorem reorderEquiv_apply (p : (T × T) × Ω) :
    (reorderEquiv (m := m)) p = (p.1.2, (p.1.1, p.2)) := by
  rfl

private theorem reorderEquiv_symm_apply (q : T × (T × Ω)) :
    (reorderEquiv (m := m)).symm q = ((q.2.1, q.1), q.2.2) := by
  rfl

private theorem reorderEquiv_measurePreserving [SigmaFinite μ] [IsProbabilityMeasure P] :
    MeasurePreserving (reorderEquiv (m := m)) ((μ.prod μ).prod P) (μ.prod (μ.prod P)) := by
  have hswap : MeasurePreserving
      (Prod.map Prod.swap (id : Ω → Ω) : (T × T) × Ω → (T × T) × Ω)
      ((μ.prod μ).prod P) ((μ.prod μ).prod P) := by
    exact (Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id P)
  have hassoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (T × T) × Ω → T × (T × Ω))
      ((μ.prod μ).prod P) (μ.prod (μ.prod P)) :=
    measurePreserving_prodAssoc μ μ P
  exact (hassoc.comp hswap)

/-- The `L²` isometry induced by the reordering `(t, s, ω) ↦ (s, (t, ω))`. -/
private noncomputable def reorderLp [SigmaFinite μ] [IsProbabilityMeasure P] :
    Lp ℝ 2 ((μ.prod μ).prod P) ≃ₗᵢ[ℝ] Lp ℝ 2 (μ.prod (μ.prod P)) :=
  let r : (T × T) × Ω ≃ᵐ T × (T × Ω) := reorderEquiv (m := m)
  let h : MeasurePreserving r ((μ.prod μ).prod P) (μ.prod (μ.prod P)) :=
    reorderEquiv_measurePreserving (μ := μ) (P := P)
  let F : Lp ℝ 2 ((μ.prod μ).prod P) →ₗᵢ[ℝ] Lp ℝ 2 (μ.prod (μ.prod P)) :=
    Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℝ) ℝ r.symm h.symm
  let G : Lp ℝ 2 (μ.prod (μ.prod P)) →ₗᵢ[ℝ] Lp ℝ 2 ((μ.prod μ).prod P) :=
    Lp.compMeasurePreservingₗᵢ (p := 2) (E := ℝ) ℝ r h
  LinearIsometryEquiv.ofLinearIsometry F G
    (by
      ext y
      have h1 : ⇑(F (G y)) =ᵐ[μ.prod (μ.prod P)] (G y) ∘ r.symm := by
        exact Lp.coeFn_compMeasurePreserving (G y) h.symm
      have h2 : ⇑(G y) =ᵐ[(μ.prod μ).prod P] y ∘ r := by
        exact Lp.coeFn_compMeasurePreserving y h
      have h3 : (⇑(G y) ∘ r.symm) =ᵐ[μ.prod (μ.prod P)] (y ∘ r) ∘ r.symm :=
        h.symm.quasiMeasurePreserving.ae_eq_comp h2
      filter_upwards [h1, h3] with q hq1 hq3
      change ⇑(F (G y)) q = ⇑y q
      rw [hq1, hq3]
      simp [Function.comp])
    (by
      ext x
      have h1 : ⇑(G (F x)) =ᵐ[(μ.prod μ).prod P] (F x) ∘ r := by
        exact Lp.coeFn_compMeasurePreserving (F x) h
      have h2 : ⇑(F x) =ᵐ[μ.prod (μ.prod P)] x ∘ r.symm := by
        exact Lp.coeFn_compMeasurePreserving x h.symm
      have h3 : (⇑(F x) ∘ r) =ᵐ[(μ.prod μ).prod P] (x ∘ r.symm) ∘ r :=
        h.quasiMeasurePreserving.ae_eq_comp h2
      filter_upwards [h1, h3] with p hp1 hp3
      change ⇑(G (F x)) p = ⇑x p
      rw [hp1, hp3]
      simp [Function.comp])

private theorem reorderLp_coeFn [SigmaFinite μ] [IsProbabilityMeasure P]
    (x : Lp ℝ 2 ((μ.prod μ).prod P)) :
    ⇑(reorderLp (μ := μ) (P := P) x) =ᵐ[μ.prod (μ.prod P)]
      x ∘ (reorderEquiv (m := m)).symm := by
  change ⇑(Lp.compMeasurePreserving (reorderEquiv (m := m)).symm
    (reorderEquiv_measurePreserving (μ := μ) (P := P)).symm x) =ᵐ[μ.prod (μ.prod P)] _
  exact Lp.coeFn_compMeasurePreserving _ _

private theorem reorderLp_symm_coeFn [SigmaFinite μ] [IsProbabilityMeasure P]
    (y : Lp ℝ 2 (μ.prod (μ.prod P))) :
    ⇑((reorderLp (μ := μ) (P := P)).symm y) =ᵐ[(μ.prod μ).prod P]
      y ∘ (reorderEquiv (m := m)) := by
  change ⇑(Lp.compMeasurePreserving (reorderEquiv (m := m))
    (reorderEquiv_measurePreserving (μ := μ) (P := P)) y) =ᵐ[(μ.prod μ).prod P] _
  exact Lp.coeFn_compMeasurePreserving _ _

/-- The `L²` class of `1_C(s) g(x)` on a product. -/
private noncomputable def indicatorTimes {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {μ : Measure S} {ν : Measure X} [SFinite ν] {C : Set S} (hC : MeasurableSet C)
    (hμC : μ C ≠ ∞) {g : X → ℝ} (hg : MemLp g 2 ν) : Lp ℝ 2 (μ.prod ν) :=
  (memLp_indicator_mul_prod hC hμC hg).toLp
    (fun p : S × X ↦ C.indicator (1 : S → ℝ) p.1 * g p.2)

/-- The section isometry sends a product indicator to a constant indicator in the iterated space. -/
private theorem sections_indicatorTimes {S X : Type*} [MeasurableSpace S] [MeasurableSpace X]
    {μ : Measure S} {ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    {e : Lp ℝ 2 (μ.prod ν) ≃ₗᵢ[ℝ] Lp (Lp ℝ 2 ν) 2 μ}
    (he : ∀ f : Lp ℝ 2 (μ.prod ν), ∀ᵐ s ∂μ, (fun t : X ↦ f (s,t)) =ᵐ[ν] ⇑(e f s))
    {C : Set S} (hC : MeasurableSet C) (hμC : μ C ≠ ∞)
    {g : X → ℝ} (hg : MemLp g 2 ν) (y : Lp ℝ 2 ν) (hyg : y =ᵐ[ν] g) :
    e (indicatorTimes hC hμC hg) = indicatorConstLp 2 hC hμC y := by
  classical
  set z : Lp ℝ 2 (μ.prod ν) := indicatorTimes hC hμC hg
  have hz : ⇑z =ᵐ[μ.prod ν] (fun p : S × X ↦ C.indicator (1 : S → ℝ) p.1 * g p.2) :=
    (memLp_indicator_mul_prod hC hμC hg).coeFn_toLp
  have hcoet : ∀ᵐ s ∂μ, ∀ᵐ t ∂ν,
      z (s,t) = C.indicator (1 : S → ℝ) s * g t := Measure.ae_ae_of_ae_prod hz
  have hsec : ∀ᵐ s ∂μ, (fun t : X ↦ z (s,t)) =ᵐ[ν] ⇑(e z s) := he z
  have hrhs : ∀ᵐ s ∂μ, (indicatorConstLp (E := Lp ℝ 2 ν) 2 hC hμC y) s =
      if s ∈ C then y else 0 := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hC) (hμs := hμC) (c := y)] with s hs
    by_cases h : s ∈ C <;> simp [hs, h]
  apply Lp.ext
  filter_upwards [hcoet, hsec, hrhs] with s hs hsec_s hr
  rw [hr]
  apply Lp.ext
  by_cases h : s ∈ C
  · simp only [h, ↓reduceIte]
    filter_upwards [hsec_s.symm, hs, hyg] with t ht1 ht2 ht3
    rw [ht1, ht2, ht3]
    simp [h]
  · simp only [h, ↓reduceIte]
    have h0 : ⇑(0 : Lp ℝ 2 ν) =ᵐ[ν] (fun _ : X ↦ (0 : ℝ)) := Lp.coeFn_zero ℝ 2 ν
    filter_upwards [hsec_s.symm, hs, h0] with t ht1 ht2 ht0
    rw [ht1, ht2, ht0]
    simp [h]

/-- The ambient product space `L²(μ × P) × L²((μ × μ) × P)` for two-time process graphs. -/
abbrev E (μ : Measure T) (P : Measure Ω) : Type _ :=
  Lp ℝ 2 (μ.prod P) × Lp ℝ 2 ((μ.prod μ).prod P)

/-- The public generator predicate for the closed-span sampling statement. -/
def atoms (ζ : Lp ℝ 2 μ → Ω → ℝ) (P : Measure Ω) (A : Set Ω) : Set (E μ P) :=
  {z | ∃ (C : Set T) (_ : MeasurableSet C) (_ : μ C ≠ ∞) (f : Ω → ℝ) (u : T → Ω → ℝ),
    HasMalliavinDerivativeProcess ζ P f u ∧ f =ᵐ[P.restrict A] 0 ∧
      ⇑z.1 =ᵐ[μ.prod P] (fun p ↦ C.indicator (1 : T → ℝ) p.1 * f p.2) ∧
      ⇑z.2 =ᵐ[(μ.prod μ).prod P]
        (fun p ↦ C.indicator (1 : T → ℝ) p.1.2 * u p.1.1 p.2)}

/-- Separate the sample path of a jointly square-integrable Sobolev process into admissible
finite-cell graph generators. -/
theorem sample [SigmaFinite μ] [IsProbabilityMeasure P]
    {X : T → Ω → ℝ} {Y : Ω → Lp ℝ 2 μ} {W : T → T → Ω → ℝ}
    (hX : MemMalliavinSobolevProcess ζ P X Y W)
    {A : Set Ω}
    (hX0 : ∀ᵐ p ∂(μ.prod (P.restrict A)), X p.1 p.2 = 0) :
    (hX.1.1.toLp (Function.uncurry X),
      hX.2.1.toLp (fun p : (T × T) × Ω ↦ W p.1.1 p.1.2 p.2)) ∈
        (Submodule.span ℝ (atoms ζ P A)).topologicalClosure := by
  classical
  let xLp : Lp ℝ 2 (μ.prod P) := hX.1.1.toLp (Function.uncurry X)
  let W2 : (T × T) × Ω → ℝ := fun p ↦ W p.1.1 p.1.2 p.2
  let wLp : Lp ℝ 2 ((μ.prod μ).prod P) := hX.2.1.toLp W2
  let W' : T × (T × Ω) → ℝ := fun q ↦ W q.2.1 q.1 q.2.2
  obtain ⟨eX, heX⟩ := SectionIsometry.sections μ P
  obtain ⟨eW, heW⟩ := SectionIsometry.sections μ (μ.prod P)
  let rLp : Lp ℝ 2 ((μ.prod μ).prod P) ≃ₗᵢ[ℝ] Lp ℝ 2 (μ.prod (μ.prod P)) :=
    reorderLp (μ := μ) (P := P)
  let Φ₂ : Lp ℝ 2 ((μ.prod μ).prod P) ≃ₗᵢ[ℝ] Lp (Lp ℝ 2 (μ.prod P)) 2 μ :=
    rLp.trans eW
  let w'Lp : Lp ℝ 2 (μ.prod (μ.prod P)) := rLp wLp
  let h : T → Lp ℝ 2 P × Lp ℝ 2 (μ.prod P) :=
    fun s ↦ (eX xLp s, eW w'Lp s)
  have h_strong : StronglyMeasurable h :=
    (Lp.stronglyMeasurable (eX xLp)).prodMk (Lp.stronglyMeasurable (eW w'Lp))
  have h_mem : MemLp h 2 μ := by
    have ha : MemLp (fun s ↦ eX xLp s) 2 μ := Lp.memLp (eX xLp)
    have hb : MemLp (fun s ↦ eW w'Lp s) 2 μ := Lp.memLp (eW w'Lp)
    have hsum : MemLp (fun s ↦ ‖eX xLp s‖ + ‖eW w'Lp s‖) 2 μ := ha.norm.add hb.norm
    refine hsum.mono' h_strong.aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hsecX : ∀ᵐ s ∂μ, (fun ω ↦ X s ω) =ᵐ[P] ⇑(eX xLp s) := by
    filter_upwards [heX xLp, Measure.ae_ae_of_ae_prod hX.1.1.coeFn_toLp] with s hs hraw
    filter_upwards [hs, hraw] with ω h1 h2
    change (Function.uncurry X (s, ω)) = (eX xLp s) ω
    rw [← h2, h1]
  have hW'_ae : ⇑w'Lp =ᵐ[μ.prod (μ.prod P)] W' := by
    have h1 : ⇑w'Lp =ᵐ[μ.prod (μ.prod P)] wLp ∘ (reorderEquiv (m := m)).symm :=
      reorderLp_coeFn wLp
    have h2 : (wLp ∘ (reorderEquiv (m := m)).symm) =ᵐ[μ.prod (μ.prod P)]
        (W2 ∘ (reorderEquiv (m := m)).symm) := by
      exact (MeasurePreserving.symm (reorderEquiv (m := m))
        (reorderEquiv_measurePreserving (μ := μ) (P := P))).quasiMeasurePreserving.ae_eq_comp
        hX.2.1.coeFn_toLp
    have h3 : W2 ∘ (reorderEquiv (m := m)).symm = W' := by
      funext q
      simp [W2, W', reorderEquiv_symm_apply]
    rw [h3] at h2
    exact h1.trans h2
  have hsecW : ∀ᵐ s ∂μ, (fun q : T × Ω ↦ W q.1 s q.2) =ᵐ[μ.prod P] ⇑(eW w'Lp s) := by
    filter_upwards [heW w'Lp, Measure.ae_ae_of_ae_prod hW'_ae] with s hs hraw
    filter_upwards [hs, hraw] with q h1 h2
    change W' (s, q) = (eW w'Lp s) q
    rw [← h2, h1]
  let Good : T → Prop := fun s ↦
    HasMalliavinDerivativeProcess ζ P (X s) (fun t ↦ W t s) ∧
    (fun ω ↦ X s ω) =ᵐ[P] ⇑(eX xLp s) ∧
    (fun q : T × Ω ↦ W q.1 s q.2) =ᵐ[μ.prod P] ⇑(eW w'Lp s) ∧
    ∀ᵐ ω ∂(P.restrict A), X s ω = 0
  have hgood : ∀ᵐ s ∂μ, Good s := by
    filter_upwards [hX.2.2.2, hsecX, hsecW, Measure.ae_ae_of_ae_prod hX0] with s h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hnull : μ {s | ¬ Good s} = 0 := ae_iff.mp hgood
  obtain ⟨N, hsubN, hNmeas, hNnull⟩ := exists_measurable_superset_of_null hnull
  let h' : T → Lp ℝ 2 P × Lp ℝ 2 (μ.prod P) := fun s ↦ if s ∈ N then 0 else h s
  have hnotN : ∀ᵐ s ∂μ, s ∉ N := by
    rw [ae_iff]
    simpa using hNnull
  have hh'_ae : h' =ᵐ[μ] h := by
    filter_upwards [hnotN] with s hs
    simp [h', hs]
  have h'_strong : StronglyMeasurable h' := by
    have hsub : StronglyMeasurable (fun s ↦ h s - N.indicator h s) :=
      h_strong.sub (h_strong.indicator hNmeas)
    convert hsub using 1
    funext s
    by_cases hs : s ∈ N <;> simp [h', hs]
  have h'_mem : MemLp h' 2 μ := h_mem.ae_eq hh'_ae.symm
  borelize (Lp ℝ 2 P × Lp ℝ 2 (μ.prod P))
  have h'_meas : Measurable h' := h'_strong.measurable
  have graphSamplingRangeSeparable :
      SeparableSpace (Set.range h' ∪ {0} : Set (Lp ℝ 2 P × Lp ℝ 2 (μ.prod P))) :=
    h'_strong.separableSpace_range_union_singleton
  let g : ℕ → SimpleFunc T (Lp ℝ 2 P × Lp ℝ 2 (μ.prod P)) :=
    fun n ↦ SimpleFunc.approxOn h' h'_meas (Set.range h' ∪ {0}) 0 (by simp) n
  have hg_mem : ∀ n, MemLp (g n) 2 μ := fun n ↦
    SimpleFunc.memLp_approxOn_range (p := 2) h'_meas h'_mem n
  let H : Lp (Lp ℝ 2 P × Lp ℝ 2 (μ.prod P)) 2 μ := h'_mem.toLp h'
  let Hn : ℕ → Lp (Lp ℝ 2 P × Lp ℝ 2 (μ.prod P)) 2 μ := fun n ↦ (hg_mem n).toLp (g n)
  have hHn_tendsto : Tendsto Hn atTop (𝓝 H) := by
    simpa [Hn, H, g, hg_mem] using
      SimpleFunc.tendsto_approxOn_range_Lp (p := 2) (by norm_num) h'_meas h'_mem
  let L1 : (Lp ℝ 2 P × Lp ℝ 2 (μ.prod P)) →L[ℝ] Lp ℝ 2 P :=
    ContinuousLinearMap.fst ℝ (Lp ℝ 2 P) (Lp ℝ 2 (μ.prod P))
  let L2 : (Lp ℝ 2 P × Lp ℝ 2 (μ.prod P)) →L[ℝ] Lp ℝ 2 (μ.prod P) :=
    ContinuousLinearMap.snd ℝ (Lp ℝ 2 P) (Lp ℝ 2 (μ.prod P))
  let a : ℕ → Lp (Lp ℝ 2 P) 2 μ := fun n ↦ ContinuousLinearMap.compLpL 2 μ L1 (Hn n)
  let b : ℕ → Lp (Lp ℝ 2 (μ.prod P)) 2 μ := fun n ↦ ContinuousLinearMap.compLpL 2 μ L2 (Hn n)
  have ha_tendsto : Tendsto a atTop (𝓝 (ContinuousLinearMap.compLpL 2 μ L1 H)) :=
    ((ContinuousLinearMap.compLpL 2 μ L1).continuous.tendsto H).comp hHn_tendsto
  have hb_tendsto : Tendsto b atTop (𝓝 (ContinuousLinearMap.compLpL 2 μ L2 H)) :=
    ((ContinuousLinearMap.compLpL 2 μ L2).continuous.tendsto H).comp hHn_tendsto
  have hL1H : ContinuousLinearMap.compLpL 2 μ L1 H = eX xLp := by
    apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLpL L1 H, h'_mem.coeFn_toLp, hh'_ae] with s hs1 hs2 hs3
    rw [hs1, hs2, hs3]
    rfl
  have hL2H : ContinuousLinearMap.compLpL 2 μ L2 H = eW w'Lp := by
    apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLpL L2 H, h'_mem.coeFn_toLp, hh'_ae] with s hs1 hs2 hs3
    rw [hs1, hs2, hs3]
    rfl

  have mkAtom_exists : ∀ (s : T), Good s → ∀ {C : Set T} (hC : MeasurableSet C) (hμC : μ C ≠ ∞),
      ∃ Z : E μ P, Z ∈ atoms ζ P A ∧
        eX Z.1 = indicatorConstLp (E := Lp ℝ 2 P) 2 hC hμC (eX xLp s) ∧
        Φ₂ Z.2 = indicatorConstLp (E := Lp ℝ 2 (μ.prod P)) 2 hC hμC (eW w'Lp s) := by
    intro s hGood C hC hμC
    dsimp only [Good] at hGood
    rcases hGood with ⟨hHas, hXeq, hWeq, hX0s⟩
    have hHasCopy := hHas
    obtain ⟨V, hDeriv, hVer⟩ := hHas
    have hf_mem : MemLp (X s) 2 P := hDeriv.1.1
    have hu_mem : MemLp (Function.uncurry (fun t ↦ W t s)) 2 (μ.prod P) := hVer.1
    let Z1 : Lp ℝ 2 (μ.prod P) :=
      indicatorTimes (S := T) (X := Ω) (μ := μ) (ν := P) hC hμC hf_mem
    let iter2 : Lp ℝ 2 (μ.prod (μ.prod P)) :=
      indicatorTimes (S := T) (X := T × Ω) (μ := μ) (ν := μ.prod P) hC hμC hu_mem
    let Z2 : Lp ℝ 2 ((μ.prod μ).prod P) :=
      (reorderLp (μ := μ) (P := P)).symm iter2
    let Z : E μ P := (Z1, Z2)
    refine ⟨Z, ?_, ?_, ?_⟩
    · refine ⟨C, hC, hμC, X s, fun t ↦ W t s, hHasCopy, hX0s, ?_, ?_⟩
      · simpa [Z, Z1, indicatorTimes] using
          (memLp_indicator_mul_prod (μ := μ) (ν := P) hC hμC hf_mem).coeFn_toLp
      · have hiter_coe : ⇑iter2 =ᵐ[μ.prod (μ.prod P)]
            (fun q : T × (T × Ω) ↦
              C.indicator (1 : T → ℝ) q.1 * (Function.uncurry (fun t ↦ W t s)) q.2) := by
          simpa [iter2, indicatorTimes] using
            (memLp_indicator_mul_prod (μ := μ) (ν := μ.prod P) hC hμC hu_mem).coeFn_toLp
        have hZ2_re : ⇑Z2 =ᵐ[(μ.prod μ).prod P]
            iter2 ∘ (reorderEquiv (m := m)) := by
          simpa [Z2] using reorderLp_symm_coeFn iter2
        have hiter_pull : (iter2 ∘ (reorderEquiv (m := m))) =ᵐ[(μ.prod μ).prod P]
            ((fun q : T × (T × Ω) ↦
              C.indicator (1 : T → ℝ) q.1 * (Function.uncurry (fun t ↦ W t s)) q.2) ∘
                (reorderEquiv (m := m))) :=
          (reorderEquiv_measurePreserving (μ := μ) (P := P)).quasiMeasurePreserving.ae_eq_comp hiter_coe
        have hcomp_fun : ((fun q : T × (T × Ω) ↦
              C.indicator (1 : T → ℝ) q.1 * (Function.uncurry (fun t ↦ W t s)) q.2) ∘
                (reorderEquiv (m := m))) =
            (fun p : (T × T) × Ω ↦
              C.indicator (1 : T → ℝ) p.1.2 * W p.1.1 s p.2) := by
          funext p
          simp [reorderEquiv_apply, Function.uncurry]
        rw [hcomp_fun] at hiter_pull
        exact hZ2_re.trans hiter_pull
    · have hXeq' : eX xLp s =ᵐ[P] X s := hXeq.symm
      have h := sections_indicatorTimes (e := eX) heX hC hμC hf_mem (eX xLp s) hXeq'
      simpa [Z1] using h
    · have hWeq' : eW w'Lp s =ᵐ[μ.prod P]
          Function.uncurry (fun t ↦ W t s) := by
        filter_upwards [hWeq.symm] with q hq
        rw [hq]
        rfl
      have h := sections_indicatorTimes (e := eW) heW hC hμC hu_mem (eW w'Lp s) hWeq'
      have hre : rLp Z2 = iter2 := by
        dsimp only [rLp, Z2]
        exact LinearIsometryEquiv.apply_symm_apply _ _
      have hΦ : Φ₂ Z2 = eW iter2 := by
        change eW (rLp Z2) = eW iter2
        rw [hre]
      rw [hΦ]
      simpa [iter2] using h
  let Sn : ℕ → Finset (Lp ℝ 2 P × Lp ℝ 2 (μ.prod P)) :=
    fun n ↦ (g n).range.filter (fun y ↦ y ≠ 0)
  have h_exists_good : ∀ (n : ℕ) (y : Lp ℝ 2 P × Lp ℝ 2 (μ.prod P)),
      y ∈ Sn n → ∃ s : T, Good s ∧ h' s = y := by
    intro n y hy
    rcases Finset.mem_filter.mp hy with ⟨hy_range_g, hy_ne⟩
    obtain ⟨s0, hs0⟩ := SimpleFunc.mem_range.mp hy_range_g
    have hmem : g n s0 ∈ Set.range h' ∪ {0} :=
      SimpleFunc.approxOn_mem h'_meas (s := Set.range h' ∪ {0}) (y₀ := 0) (by simp) n s0
    have hy_range : y ∈ Set.range h' := by
      have hmem' : y ∈ Set.range h' ∪ ({0} : Set (Lp ℝ 2 P × Lp ℝ 2 (μ.prod P))) := by
        simpa [hs0] using hmem
      rcases hmem' with h | h
      · exact h
      · exact absurd h hy_ne
    obtain ⟨s, hs⟩ := hy_range
    have hs_notN : s ∉ N := by
      intro hsN
      have hzero : h' s = 0 := by simp [h', hsN]
      exact hy_ne (by rw [← hs, hzero])
    have hGood : Good s := by
      by_contra hng
      exact hs_notN (hsubN hng)
    exact ⟨s, hGood, hs⟩
  let sOf : (n : ℕ) → (y : {y // y ∈ Sn n}) → T :=
    fun n y ↦ Classical.choose (h_exists_good n y.1 y.2)
  have hsOf_spec : ∀ (n : ℕ) (y : {y // y ∈ Sn n}),
      Good (sOf n y) ∧ h' (sOf n y) = y.1 := by
    intro n y
    dsimp only [sOf]
    exact Classical.choose_spec (h_exists_good n y.1 y.2)
  have hμC : ∀ (n : ℕ) (y : Lp ℝ 2 P × Lp ℝ 2 (μ.prod P)), y ∈ Sn n →
      μ ((g n) ⁻¹' {y}) ≠ ∞ := by
    intro n y hy
    have hlt : μ ((g n) ⁻¹' {y}) < ∞ :=
      SimpleFunc.measure_preimage_lt_top_of_memLp
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
        (g n) (hg_mem n) y (Finset.mem_filter.mp hy).2
    exact hlt.ne
  have hsOf_comp : ∀ (n : ℕ) (y : {y // y ∈ Sn n}),
      eX xLp (sOf n y) = y.1.1 ∧ eW w'Lp (sOf n y) = y.1.2 := by
    intro n y
    have hyne : y.1 ≠ 0 := (Finset.mem_filter.mp y.2).2
    have hhs : h' (sOf n y) = y.1 := (hsOf_spec n y).2
    have hsnotN : sOf n y ∉ N := by
      intro hmem
      have hzero : h' (sOf n y) = 0 := by simp [h', hmem]
      exact hyne (by rw [← hhs, hzero])
    have hpair : y.1 = (eX xLp (sOf n y), eW w'Lp (sOf n y)) := by
      have hh_eq : h' (sOf n y) = h (sOf n y) := by simp [h', hsnotN]
      rw [← hhs, hh_eq]
    exact ⟨(congrArg Prod.fst hpair).symm, (congrArg Prod.snd hpair).symm⟩
  let ZOf : (n : ℕ) → (y : {y // y ∈ Sn n}) → E μ P :=
    fun n y ↦ Classical.choose (mkAtom_exists (sOf n y) (hsOf_spec n y).1
      ((g n).measurableSet_fiber y.1) (hμC n y.1 y.2))
  have hZOf_spec : ∀ (n : ℕ) (y : {y // y ∈ Sn n}),
      ZOf n y ∈ atoms ζ P A ∧
      eX (ZOf n y).1 = indicatorConstLp (E := Lp ℝ 2 P) 2 ((g n).measurableSet_fiber y.1)
        (hμC n y.1 y.2) (eX xLp (sOf n y)) ∧
      Φ₂ (ZOf n y).2 = indicatorConstLp (E := Lp ℝ 2 (μ.prod P)) 2
        ((g n).measurableSet_fiber y.1) (hμC n y.1 y.2) (eW w'Lp (sOf n y)) := by
    intro n y
    dsimp only [ZOf]
    exact Classical.choose_spec (mkAtom_exists (sOf n y) (hsOf_spec n y).1
      ((g n).measurableSet_fiber y.1) (hμC n y.1 y.2))
  have hZ1_ind : ∀ (n : ℕ) (y : {y // y ∈ Sn n}),
      eX (ZOf n y).1 = indicatorConstLp (E := Lp ℝ 2 P) 2 ((g n).measurableSet_fiber y.1)
        (hμC n y.1 y.2) y.1.1 := by
    intro n y
    rw [← (hsOf_comp n y).1]
    exact (hZOf_spec n y).2.1
  have hZ2_ind : ∀ (n : ℕ) (y : {y // y ∈ Sn n}),
      Φ₂ (ZOf n y).2 = indicatorConstLp (E := Lp ℝ 2 (μ.prod P)) 2
        ((g n).measurableSet_fiber y.1) (hμC n y.1 y.2) y.1.2 := by
    intro n y
    rw [← (hsOf_comp n y).2]
    exact (hZOf_spec n y).2.2
  have hdecomp1 : ∀ (n : ℕ) (s : T),
      (g n s).1 = ∑ y : {y // y ∈ Sn n},
        (if s ∈ (g n) ⁻¹' {y.1} then y.1.1 else 0) := by
    intro n s
    by_cases hs : g n s = 0
    · have hz1 : (g n s).1 = 0 := by simp [hs]
      rw [hz1]
      symm
      apply Finset.sum_eq_zero
      intro y _
      have hyne : y.1 ≠ 0 := (Finset.mem_filter.mp y.2).2
      have hnot : s ∉ (g n) ⁻¹' {y.1} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        intro hEq
        exact hyne (hEq ▸ hs)
      simp [hnot]
    · let y0 : {y // y ∈ Sn n} :=
        ⟨g n s, Finset.mem_filter.mpr ⟨SimpleFunc.mem_range_self (g n) s, hs⟩⟩
      rw [Finset.sum_eq_single y0]
      · simp [y0]
      · intro y _ hyne
        have hne : y.1 ≠ g n s := by
          intro hEq
          exact hyne (Subtype.ext hEq)
        have hnot : s ∉ (g n) ⁻¹' {y.1} := by
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          intro hEq
          exact hne hEq.symm
        simp [hnot]
      · intro hnot
        exact absurd (Finset.mem_univ y0) hnot
  have hdecomp2 : ∀ (n : ℕ) (s : T),
      (g n s).2 = ∑ y : {y // y ∈ Sn n},
        (if s ∈ (g n) ⁻¹' {y.1} then y.1.2 else 0) := by
    intro n s
    by_cases hs : g n s = 0
    · have hz2 : (g n s).2 = 0 := by simp [hs]
      rw [hz2]
      symm
      apply Finset.sum_eq_zero
      intro y _
      have hyne : y.1 ≠ 0 := (Finset.mem_filter.mp y.2).2
      have hnot : s ∉ (g n) ⁻¹' {y.1} := by
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        intro hEq
        exact hyne (hEq ▸ hs)
      simp [hnot]
    · let y0 : {y // y ∈ Sn n} :=
        ⟨g n s, Finset.mem_filter.mpr ⟨SimpleFunc.mem_range_self (g n) s, hs⟩⟩
      rw [Finset.sum_eq_single y0]
      · simp [y0]
      · intro y _ hyne
        have hne : y.1 ≠ g n s := by
          intro hEq
          exact hyne (Subtype.ext hEq)
        have hnot : s ∉ (g n) ⁻¹' {y.1} := by
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          intro hEq
          exact hne hEq.symm
        simp [hnot]
      · intro hnot
        exact absurd (Finset.mem_univ y0) hnot

  have ha_eq : ∀ n : ℕ,
      ContinuousLinearMap.compLpL 2 μ L1 (Hn n) =
        ∑ y : {y // y ∈ Sn n},
          indicatorConstLp (E := Lp ℝ 2 P) 2 ((g n).measurableSet_fiber y.1)
            (hμC n y.1 y.2) y.1.1 := by
    intro n
    apply Lp.ext
    have hcomp := ContinuousLinearMap.coeFn_compLpL L1 (Hn n)
    have hHn : ⇑(Hn n) =ᵐ[μ] ⇑(g n) := (hg_mem n).coeFn_toLp
    have hsum := Lp.coeFn_fun_finsetSum (μ := μ) (p := 2) (E := Lp ℝ 2 P) Finset.univ
      (fun y : {y // y ∈ Sn n} =>
        indicatorConstLp (E := Lp ℝ 2 P) 2 ((g n).measurableSet_fiber y.1)
          (hμC n y.1 y.2) y.1.1)
    have hind : ∀ᵐ s ∂μ, ∀ y : {y // y ∈ Sn n},
        (indicatorConstLp (E := Lp ℝ 2 P) 2 ((g n).measurableSet_fiber y.1)
          (hμC n y.1 y.2) y.1.1 : Lp (Lp ℝ 2 P) 2 μ) s =
          (if s ∈ (g n) ⁻¹' {y.1} then y.1.1 else 0) := by
      exact Filter.eventually_all.mpr fun y => by
        filter_upwards [indicatorConstLp_coeFn (p := 2)
          (hs := (g n).measurableSet_fiber y.1) (hμs := hμC n y.1 y.2)
          (c := y.1.1)] with s hs
        by_cases h : s ∈ (g n) ⁻¹' {y.1} <;> simp [hs, h]
    filter_upwards [hcomp, hHn, hsum, hind] with s hs_comp hs_Hn hs_sum hs_ind
    rw [hs_sum]
    have hsum_eval : ∑ y : {y // y ∈ Sn n},
        (indicatorConstLp (E := Lp ℝ 2 P) 2 ((g n).measurableSet_fiber y.1)
          (hμC n y.1 y.2) y.1.1 : Lp (Lp ℝ 2 P) 2 μ) s =
        ∑ y : {y // y ∈ Sn n}, (if s ∈ (g n) ⁻¹' {y.1} then y.1.1 else 0) :=
      Finset.sum_congr rfl fun y _ => hs_ind y
    rw [hsum_eval, ← hdecomp1 n s]
    rw [hs_comp, hs_Hn]
    rfl
  have hb_eq : ∀ n : ℕ,
      ContinuousLinearMap.compLpL 2 μ L2 (Hn n) =
        ∑ y : {y // y ∈ Sn n},
          indicatorConstLp (E := Lp ℝ 2 (μ.prod P)) 2 ((g n).measurableSet_fiber y.1)
            (hμC n y.1 y.2) y.1.2 := by
    intro n
    apply Lp.ext
    have hcomp := ContinuousLinearMap.coeFn_compLpL L2 (Hn n)
    have hHn : ⇑(Hn n) =ᵐ[μ] ⇑(g n) := (hg_mem n).coeFn_toLp
    have hsum := Lp.coeFn_fun_finsetSum (μ := μ) (p := 2) (E := Lp ℝ 2 (μ.prod P)) Finset.univ
      (fun y : {y // y ∈ Sn n} =>
        indicatorConstLp (E := Lp ℝ 2 (μ.prod P)) 2 ((g n).measurableSet_fiber y.1)
          (hμC n y.1 y.2) y.1.2)
    have hind : ∀ᵐ s ∂μ, ∀ y : {y // y ∈ Sn n},
        (indicatorConstLp (E := Lp ℝ 2 (μ.prod P)) 2 ((g n).measurableSet_fiber y.1)
          (hμC n y.1 y.2) y.1.2 : Lp (Lp ℝ 2 (μ.prod P)) 2 μ) s =
          (if s ∈ (g n) ⁻¹' {y.1} then y.1.2 else 0) := by
      exact Filter.eventually_all.mpr fun y => by
        filter_upwards [indicatorConstLp_coeFn (p := 2)
          (hs := (g n).measurableSet_fiber y.1) (hμs := hμC n y.1 y.2)
          (c := y.1.2)] with s hs
        by_cases h : s ∈ (g n) ⁻¹' {y.1} <;> simp [hs, h]
    filter_upwards [hcomp, hHn, hsum, hind] with s hs_comp hs_Hn hs_sum hs_ind
    rw [hs_sum]
    have hsum_eval : ∑ y : {y // y ∈ Sn n},
        (indicatorConstLp (E := Lp ℝ 2 (μ.prod P)) 2 ((g n).measurableSet_fiber y.1)
          (hμC n y.1 y.2) y.1.2 : Lp (Lp ℝ 2 (μ.prod P)) 2 μ) s =
        ∑ y : {y // y ∈ Sn n}, (if s ∈ (g n) ⁻¹' {y.1} then y.1.2 else 0) :=
      Finset.sum_congr rfl fun y _ => hs_ind y
    rw [hsum_eval, ← hdecomp2 n s]
    rw [hs_comp, hs_Hn]
    rfl
  have hsum1 : ∀ n : ℕ,
      ∑ y : {y // y ∈ Sn n}, (ZOf n y).1 =
        eX.symm (ContinuousLinearMap.compLpL 2 μ L1 (Hn n)) := by
    intro n
    apply eX.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hmap : eX (∑ y : {y // y ∈ Sn n}, (ZOf n y).1) =
        ∑ y : {y // y ∈ Sn n}, eX (ZOf n y).1 := by
      exact map_sum eX (fun y : {y // y ∈ Sn n} => (ZOf n y).1) Finset.univ
    rw [hmap]
    have hcongr : ∑ y : {y // y ∈ Sn n}, eX (ZOf n y).1 =
        ∑ y : {y // y ∈ Sn n},
          indicatorConstLp (E := Lp ℝ 2 P) 2 ((g n).measurableSet_fiber y.1)
            (hμC n y.1 y.2) y.1.1 :=
      Finset.sum_congr rfl fun y _ => hZ1_ind n y
    rw [hcongr]
    exact (ha_eq n).symm
  have hsum2 : ∀ n : ℕ,
      ∑ y : {y // y ∈ Sn n}, (ZOf n y).2 =
        Φ₂.symm (ContinuousLinearMap.compLpL 2 μ L2 (Hn n)) := by
    intro n
    apply Φ₂.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hmap : Φ₂ (∑ y : {y // y ∈ Sn n}, (ZOf n y).2) =
        ∑ y : {y // y ∈ Sn n}, Φ₂ (ZOf n y).2 := by
      exact map_sum Φ₂ (fun y : {y // y ∈ Sn n} => (ZOf n y).2) Finset.univ
    rw [hmap]
    have hcongr : ∑ y : {y // y ∈ Sn n}, Φ₂ (ZOf n y).2 =
        ∑ y : {y // y ∈ Sn n},
          indicatorConstLp (E := Lp ℝ 2 (μ.prod P)) 2 ((g n).measurableSet_fiber y.1)
            (hμC n y.1 y.2) y.1.2 :=
      Finset.sum_congr rfl fun y _ => hZ2_ind n y
    rw [hcongr]
    exact (hb_eq n).symm
  have hZtot_span : ∀ n : ℕ,
      ((∑ y : {y // y ∈ Sn n}, (ZOf n y).1),
        ∑ y : {y // y ∈ Sn n}, (ZOf n y).2) ∈ Submodule.span ℝ (atoms ζ P A) := by
    intro n
    have hpair : ((∑ y : {y // y ∈ Sn n}, (ZOf n y).1),
        ∑ y : {y // y ∈ Sn n}, (ZOf n y).2) =
        ∑ y : {y // y ∈ Sn n}, ZOf n y := by
      apply Prod.ext
      · simp only [Prod.fst_sum]
      · simp only [Prod.snd_sum]
    rw [hpair]
    exact Submodule.sum_mem (Submodule.span ℝ (atoms ζ P A)) (t := Finset.univ)
      (f := fun y : {y // y ∈ Sn n} => ZOf n y)
      (fun y _ => Submodule.subset_span (hZOf_spec n y).1)
  have hpair_tendsto : Tendsto
      (fun n : ℕ => ((∑ y : {y // y ∈ Sn n}, (ZOf n y).1),
        ∑ y : {y // y ∈ Sn n}, (ZOf n y).2)) atTop (𝓝 (xLp, wLp)) := by
    have ha_lim : Tendsto
        (fun n : ℕ => eX.symm (ContinuousLinearMap.compLpL 2 μ L1 (Hn n)))
        atTop (𝓝 xLp) := by
      have h1 : Tendsto (fun n : ℕ => ContinuousLinearMap.compLpL 2 μ L1 (Hn n))
          atTop (𝓝 (eX xLp)) := by
        simpa [a, hL1H] using ha_tendsto
      have h2 : Tendsto (fun n : ℕ => eX.symm (ContinuousLinearMap.compLpL 2 μ L1 (Hn n)))
          atTop (𝓝 (eX.symm (eX xLp))) :=
        (eX.symm.continuous.tendsto (eX xLp)).comp h1
      simpa [LinearIsometryEquiv.symm_apply_apply] using h2
    have hb_lim : Tendsto
        (fun n : ℕ => Φ₂.symm (ContinuousLinearMap.compLpL 2 μ L2 (Hn n)))
        atTop (𝓝 wLp) := by
      have hΦ₂w : Φ₂ wLp = eW w'Lp := by rfl
      have h1 : Tendsto (fun n : ℕ => ContinuousLinearMap.compLpL 2 μ L2 (Hn n))
          atTop (𝓝 (Φ₂ wLp)) := by
        simpa [b, hL2H, hΦ₂w] using hb_tendsto
      have h2 : Tendsto (fun n : ℕ => Φ₂.symm (ContinuousLinearMap.compLpL 2 μ L2 (Hn n)))
          atTop (𝓝 (Φ₂.symm (Φ₂ wLp))) :=
        (Φ₂.symm.continuous.tendsto (Φ₂ wLp)).comp h1
      simpa [LinearIsometryEquiv.symm_apply_apply] using h2
    have hfun_eq :
        (fun n : ℕ => (eX.symm (ContinuousLinearMap.compLpL 2 μ L1 (Hn n)),
          Φ₂.symm (ContinuousLinearMap.compLpL 2 μ L2 (Hn n)))) =ᶠ[atTop]
        (fun n : ℕ => ((∑ y : {y // y ∈ Sn n}, (ZOf n y).1),
          ∑ y : {y // y ∈ Sn n}, (ZOf n y).2)) := by
      filter_upwards with n
      apply Prod.ext
      · exact (hsum1 n).symm
      · exact (hsum2 n).symm
    exact (ha_lim.prodMk_nhds hb_lim).congr' hfun_eq
  have hmem_closure : (xLp, wLp) ∈
      closure ((Submodule.span ℝ (atoms ζ P A) : Submodule ℝ (E μ P)) : Set (E μ P)) :=
    mem_closure_of_tendsto hpair_tendsto (Filter.Eventually.of_forall hZtot_span)
  change (xLp, wLp) ∈
    (((Submodule.span ℝ (atoms ζ P A)).topologicalClosure : Submodule ℝ (E μ P)) : Set (E μ P))
  rw [Submodule.topologicalClosure_coe]
  exact hmem_closure

end GraphSampling

end

end Kallenberg.Internal.MalliavinCalculus
