/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.PathProcessChecks
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto
public import Kallenberg.PointProcesses.MarkedPoisson
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.JumpSets

/-! # Checks of the conditions on the intensity and of the compensated integral

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Classical
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LevyProcesses

/-! ### Helpers for `levyIntensity` -/

/-- The integral of a nonnegative function of the jump depending only on its value, against
`levyIntensity ν`, is the product of the time length and the integral against `ν`. -/
private lemma setLIntegral_levyIntensity_prod {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    [SFinite ν] {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f)
    (hν0 : ν {0} = 0) (s : Set ℝ≥0) :
    ∫⁻ p in s ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d)))),
        f p.2.val ∂levyIntensity ν
      = lebesgueNNReal s * ∫⁻ x, f x ∂ν := by
  let E := EuclideanSpace ℝ (Fin d)
  have : SFinite (ν.comap (JumpVector.val : JumpVector E → E)) := sfinite_comap_jumpVector_val
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hmeas : Measurable (fun p : ℝ≥0 × JumpVector E => f p.2.val) :=
    hf.comp (JumpVector.measurable_val.comp measurable_snd)
  rw [levyIntensity, setLIntegral_prod _ hmeas.aemeasurable]
  simp only [Measure.restrict_univ]
  have hinner : ∫⁻ y : JumpVector E, f y.val ∂(ν.comap (JumpVector.val : JumpVector E → E))
      = ∫⁻ y, f y ∂ν := by
    have hs0 : MeasurableSet {x : E | x ≠ 0} := by
      rw [show {x : E | x ≠ 0} = ({0}ᶜ : Set E) by ext x; simp]
      exact (measurableSet_singleton (0 : E)).compl
    have hemb : MeasurableEmbedding (JumpVector.val : JumpVector E → E) :=
      MeasurableEmbedding.subtype_coe (MeasurableSet.compl (measurableSet_singleton (0 : E)))
    have hrange : Set.range (JumpVector.val : JumpVector E → E) = {x : E | x ≠ 0} := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩; exact y.2
      · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    have hstep : ∫⁻ y : JumpVector E, f y.val ∂(ν.comap (JumpVector.val : JumpVector E → E))
        = ∫⁻ y in ({x : E | x ≠ 0}), f y ∂ν := by
      calc ∫⁻ y : JumpVector E, f y.val ∂(ν.comap (JumpVector.val : JumpVector E → E))
          = ∫⁻ x : E, f x ∂((ν.comap (JumpVector.val : JumpVector E → E)).map
              (JumpVector.val : JumpVector E → E)) :=
            (hemb.lintegral_map f).symm
        _ = ∫⁻ x : E, f x ∂(ν.restrict {x : E | x ≠ 0}) := by
            rw [hemb.map_comap ν, hrange]
        _ = ∫⁻ x in ({x : E | x ≠ 0}), f x ∂ν := rfl
    rw [hstep, show {x : E | x ≠ 0} = ({0} : Set E)ᶜ by ext x; simp]
    have hsig : ∫⁻ y in ({0} : Set E), f y ∂ν = 0 := by
      rw [← lintegral_indicator (measurableSet_singleton (0 : E))]
      have hind : ({0} : Set E).indicator f = ({0} : Set E).indicator (fun _ => f 0) := by
        ext x; by_cases hx : x = 0 <;> simp [Set.indicator, hx]
      rw [hind, lintegral_indicator_const (measurableSet_singleton (0 : E)), hν0, mul_zero]
    have hsum := lintegral_add_compl (μ := ν) f
      (s := ({0}ᶜ : Set E)) (measurableSet_singleton (0 : E)).compl
    rw [compl_compl, hsig, add_zero] at hsum
    exact hsum
  rw [hinner, setLIntegral_const, mul_comm]

/-- Check of `Measure.IsJumpIntensity`: for a Lévy measure `ν`, the measure `λ ⊗ ν` has no fixed
sites, is finite on bounded sets, and satisfies condition (3) of Chapter 16 of [kallenberg2021]. -/
theorem isJumpIntensity_levyIntensity {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : ν.IsLevyMeasure) :
    (levyIntensity ν).fixedSites = ∅ ∧ (levyIntensity ν).IsBoundedlyFinite ∧ (levyIntensity ν).IsJumpIntensity := by
  let E := EuclideanSpace ℝ (Fin d)
  have : SigmaFinite ν := Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_isLevyMeasure hν
  have : SFinite (ν.comap (JumpVector.val : JumpVector E → E)) := sfinite_comap_jumpVector_val
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hfix : (levyIntensity ν).fixedSites = ∅ := by
    ext s
    simp [Measure.fixedSites, levyIntensity, Measure.prod_prod,
      Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]
  refine ⟨hfix, ?_, ?_⟩
  · refine ⟨fun B hB => ?_⟩
    obtain ⟨T, hT⟩ := hB.image_fst.bddAbove
    obtain ⟨r, hrpos, hr⟩ := (JumpVector_isBounded_iff (Prod.snd '' B)).mp hB.image_snd
    have hsub : B ⊆ (Set.Iic T) ×ˢ {x : JumpVector E | r ≤ ‖x.val‖} := by
      rintro p hp
      exact ⟨hT ⟨p, hp, rfl⟩, hr p.2 ⟨p, hp, rfl⟩⟩
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    have hC : levyIntensity ν ((Set.Iic T) ×ˢ {x : JumpVector E | r ≤ ‖x.val‖})
        = lebesgueNNReal (Set.Iic T) *
          (ν.comap (JumpVector.val : JumpVector E → E)) {x : JumpVector E | r ≤ ‖x.val‖} := by
      rw [levyIntensity, Measure.prod_prod]
    rw [hC]
    have hTfin : lebesgueNNReal (Set.Iic T) < ∞ := by
      have hsub' : Set.Iic T ⊆ Set.Ioc 0 (T + 1) ∪ {0} := by
        intro x hx
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ x) with h | h
        · right; exact h.symm
        · left; exact ⟨h, hx.trans (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0) ≤ 1))⟩
      calc lebesgueNNReal (Set.Iic T) ≤ lebesgueNNReal (Set.Ioc 0 (T + 1) ∪ {0}) :=
            measure_mono hsub'
        _ ≤ lebesgueNNReal (Set.Ioc 0 (T + 1)) + lebesgueNNReal {0} := measure_union_le _ _
        _ = ((T + 1 : ℝ≥0) : ℝ≥0∞) := by
            rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc,
              Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]
            simp
        _ < ∞ := ENNReal.coe_lt_top
    have hν'fin : (ν.comap (JumpVector.val : JumpVector E → E)) {x : JumpVector E | r ≤ ‖x.val‖} < ∞ := by
      have hmeas : MeasurableSet {x : JumpVector E | r ≤ ‖x.val‖} := by
        have hf : Measurable fun x : JumpVector E => ‖x.val‖ :=
          measurable_norm.comp JumpVector.measurable_val
        exact measurableSet_le measurable_const hf
      rw [Measure.comap_apply _ jumpVector_val_injective
        (fun _ hs => measurableSet_image_jumpVector_val hs) ν hmeas]
      have himg : (JumpVector.val : JumpVector E → E) '' {x : JumpVector E | r ≤ ‖x.val‖}
          = {y : E | r ≤ ‖y‖} := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy
          have hyne : y ≠ 0 := by
            rintro rfl
            simp at hy
            linarith
          exact ⟨⟨y, hyne⟩, hy, rfl⟩
      rw [himg]
      have hsub : {y : E | r ≤ ‖y‖} ⊆
          {y : E | r / 2 < ‖y‖ ∧ ‖y‖ ≤ 1} ∪ {y : E | 1 < ‖y‖} := by
        intro y hy
        have hy' : r ≤ ‖y‖ := hy
        by_cases h1 : ‖y‖ ≤ 1
        · left; exact ⟨by linarith, h1⟩
        · right; exact lt_of_not_ge h1
      have h1 := Kallenberg.Internal.InfinitelyDivisible.levy_measure_annulus_ne_top hν
        (show 0 < r / 2 by linarith)
      have h2 := Kallenberg.Internal.InfinitelyDivisible.levy_measure_gt_one_ne_top hν
      have hle : ν {y : E | r ≤ ‖y‖} ≤
          ν {y : E | r / 2 < ‖y‖ ∧ ‖y‖ ≤ 1} + ν {y : E | 1 < ‖y‖} :=
        le_trans (measure_mono hsub) (measure_union_le _ _)
      exact lt_of_le_of_lt hle
        (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr h1, lt_top_iff_ne_top.mpr h2⟩)
    exact ENNReal.mul_lt_top hTfin hν'fin
  · refine ⟨?_, ?_, ?_⟩
    · rw [levyIntensity, Measure.prod_prod, Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton, zero_mul]
    · intro t
      rw [hfix, Set.sdiff_empty]
      calc ∫⁻ p in Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector E)),
            min (‖p.2.val‖ₑ ^ 2) 1 ∂levyIntensity ν
          = lebesgueNNReal (Set.Ioc 0 t) * ∫⁻ x : E, min (‖x‖ₑ ^ 2) 1 ∂ν :=
            setLIntegral_levyIntensity_prod (f := fun x : E => min (‖x‖ₑ ^ 2) 1)
              (by fun_prop) hν.zero (Set.Ioc 0 t)
        _ = (t : ℝ≥0∞) * ∫⁻ x : E, min (‖x‖ₑ ^ 2) 1 ∂ν := by
            rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp
        _ < ∞ := by
            refine ENNReal.mul_lt_top ?_ hν.lintegral_lt_top
            simp
    · intro t
      rw [hfix]
      simp

/-- With no fixed sites, the approximating jumps are the jumps above the truncation radius. -/
private lemma approximatingJumps_empty {E : Type*} [NormedAddCommGroup E] (F : Finset ℝ≥0) (r : ℝ) :
    approximatingJumps E (∅ : Set ℝ≥0) F r = jumpsAbove E r := by
  ext p
  simp [approximatingJumps, jumpsAbove]

/-- Check of `IsCompensatedJumpIntegral`: if there are no fixed sites, the elementary integrals are
the processes `Y^r` before Proposition 16.4 of [kallenberg2021], with the jumps `|x| > r`, and the
limit is as `r → 0`. -/
theorem isCompensatedJumpIntegral_iff_of_fixedSites_eq_empty {Ω : Type u} {E : Type v}
    {m : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E] [MeasurableSpace E] [NormedSpace ℝ E]
    {Z : ℝ≥0 → Ω → E} {η : Ω → Measure (ℝ≥0 × JumpVector E)} (h : (P.bind η).fixedSites = ∅) :
    IsCompensatedJumpIntegral Z η P ↔ (∀ᵐ ω ∂P, IsCadlag fun t ↦ Z t ω) ∧ ∀ t, TendstoInMeasure P
      (fun (r : ℝ) ω ↦ compensatedJumpSum (η ω) (P.bind η) (jumpsAbove E r) t) (𝓝[>] 0) (Z t) := by
  have : Nonempty (Finset ℝ≥0) := ⟨∅⟩
  have hmap : map Prod.snd ((atTop : Filter (Finset ℝ≥0)) ×ˢ (𝓝[>] (0 : ℝ))) = 𝓝[>] (0 : ℝ) :=
    Filter.map_snd_prod _ _
  have hassemble : ∀ t : ℝ≥0,
      (fun (q : Finset ℝ≥0 × ℝ) ω ↦ compensatedJumpSum (η ω) (P.bind η)
        (approximatingJumps E (P.bind η).fixedSites q.1 q.2) t)
        = fun q ω ↦ compensatedJumpSum (η ω) (P.bind η) (jumpsAbove E q.2) t := by
    intro t
    funext q ω
    rw [h, approximatingJumps_empty]
  have hconv : ∀ (f : ℝ → Ω → E) (t : ℝ≥0),
      TendstoInMeasure P (fun q : Finset ℝ≥0 × ℝ => f q.2) (atTop ×ˢ 𝓝[>] (0 : ℝ)) (Z t) ↔
        TendstoInMeasure P f (𝓝[>] 0) (Z t) := by
    intro f t
    constructor
    · intro h ε hε
      have hh := h ε hε
      have hh' : map (fun r : ℝ => P {ω | ε ≤ edist (f r ω) (Z t ω)})
          (map (Prod.snd : Finset ℝ≥0 × ℝ → ℝ) (atTop ×ˢ 𝓝[>] (0 : ℝ))) ≤ 𝓝 (0 : ℝ≥0∞) := by
        rw [Filter.map_map]
        exact hh
      rw [hmap] at hh'
      exact hh'
    · intro h ε hε
      have hh := h ε hε
      have hh' : map (fun q : Finset ℝ≥0 × ℝ => P {ω | ε ≤ edist (f q.2 ω) (Z t ω)})
          (atTop ×ˢ 𝓝[>] (0 : ℝ)) ≤ 𝓝 (0 : ℝ≥0∞) := by
        rw [show (fun q : Finset ℝ≥0 × ℝ => P {ω | ε ≤ edist (f q.2 ω) (Z t ω)})
            = (fun r : ℝ => P {ω | ε ≤ edist (f r ω) (Z t ω)}) ∘ (Prod.snd : Finset ℝ≥0 × ℝ → ℝ) from rfl]
        rw [← Filter.map_map, hmap]
        exact hh
      exact hh'
  constructor
  · intro hZ
    refine ⟨hZ.isCadlag, fun t => ?_⟩
    have hZt := hZ.tendstoInMeasure t
    rw [hassemble t] at hZt
    exact (hconv _ t).mp hZt
  · rintro ⟨hcad, hlim⟩
    refine ⟨hcad, fun t => ?_⟩
    rw [hassemble t]
    exact (hconv _ t).mpr (hlim t)

/-! ### Helpers for `Measure.siteMean` and `Measure.siteSpread` -/

/-- The constant zero path has no jumps. -/
private lemma pathJump_const_zero {E : Type*} [NormedAddCommGroup E] {t : ℝ≥0} :
    pathJump (fun _ : ℝ≥0 => (0 : E)) t = 0 := by
  simp [pathJump, leftLim_const]

/-- The constant zero path has jump point measure `0`. -/
private lemma jumpPointMeasure_const_zero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] :
    jumpPointMeasure (fun _ : ℝ≥0 => (0 : E)) = 0 := by
  ext B hB
  rw [jumpPointMeasure, Measure.sum_apply _ hB]
  have : IsEmpty {t : ℝ≥0 // 0 < t ∧ pathJump (fun _ : ℝ≥0 => (0 : E)) t ≠ 0} := by
    constructor
    intro t
    exact t.2.2 (by simp [pathJump_const_zero])
  simp

/-- For the process with a single jump `ξ` at a fixed time `s > 0`, the jump measure is a
measurable function of `ω`. -/
private lemma measurable_jumpMeasure_indicator {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E] {s : ℝ≥0} (hs : 0 < s)
    {ξ : Ω → E} (hξ : Measurable ξ) :
    Measurable fun ω => jumpMeasure (fun t ω => (Set.Ici s).indicator (fun _ => ξ ω) t) ω := by
  rw [Measure.measurable_measure]
  intro B hB
  have hpair : Measurable (fun x : JumpVector E => ((s, x) : ℝ≥0 × JumpVector E)) :=
    measurable_const.prodMk measurable_id
  have hS : MeasurableSet {x : JumpVector E | (s, x) ∈ B} := hB.preimage hpair
  have hemb : MeasurableEmbedding (JumpVector.val : JumpVector E → E) :=
    MeasurableEmbedding.subtype_coe (MeasurableSet.compl (measurableSet_singleton (0 : E)))
  have hC : MeasurableSet ((JumpVector.val : JumpVector E → E) '' {x | (s, x) ∈ B}) :=
    hemb.measurableSet_image.mpr hS
  have hT : MeasurableSet (ξ ⁻¹' ((JumpVector.val : JumpVector E → E) '' {x | (s, x) ∈ B})) :=
    hC.preimage hξ
  have hEq : (fun ω => (jumpMeasure (fun t ω => (Set.Ici s).indicator (fun _ => ξ ω) t) ω) B)
      = (ξ ⁻¹' ((JumpVector.val : JumpVector E → E) '' {x | (s, x) ∈ B})).indicator
          (fun _ => (1 : ℝ≥0∞)) := by
    funext ω
    rw [jumpMeasure]
    by_cases hy : ξ ω = 0
    · have hpath : (fun t : ℝ≥0 => (Set.Ici s).indicator (fun _ : ℝ≥0 => ξ ω) t) =
          fun _ => (0 : E) := by
        ext t; simp [Set.indicator, hy]
      rw [hpath, jumpPointMeasure_const_zero]
      have hmem0 : ξ ω ∉ (JumpVector.val : JumpVector E → E) '' {x | (s, x) ∈ B} := by
        rintro ⟨x, _, hx⟩
        exact x.2 (hx.trans hy)
      rw [Set.indicator_of_notMem
        (s := ξ ⁻¹' ((JumpVector.val : JumpVector E → E) '' {x | (s, x) ∈ B}))
        (f := fun _ => (1 : ℝ≥0∞)) (fun hω => hmem0 hω)]
      simp
    · rw [jumpPointMeasure_indicator hs hy]
      have hmem : ξ ω ∈ (JumpVector.val : JumpVector E → E) '' {x | (s, x) ∈ B} ↔
          (s, (⟨ξ ω, hy⟩ : JumpVector E)) ∈ B := by
        constructor
        · rintro ⟨x, hx, hxy⟩
          have hx' : x = (⟨ξ ω, hy⟩ : JumpVector E) := Subtype.ext hxy
          rwa [hx'] at hx
        · intro hB'; exact ⟨⟨ξ ω, hy⟩, hB', rfl⟩
      by_cases hB' : (s, (⟨ξ ω, hy⟩ : JumpVector E)) ∈ B
      · have hmem' : ξ ω ∈ (JumpVector.val : JumpVector E → E) '' {x | (s, x) ∈ B} := hmem.mpr hB'
        calc (Measure.dirac (s, (⟨ξ ω, hy⟩ : JumpVector E))) B
            = 1 := Measure.dirac_apply_of_mem hB'
          _ = (ξ ⁻¹' ((JumpVector.val : JumpVector E → E) '' {x | (s, x) ∈ B})).indicator
                (fun _ => (1 : ℝ≥0∞)) ω := by
              rw [Set.indicator_of_mem (s := ξ ⁻¹' ((JumpVector.val : JumpVector E → E) '' {x | (s, x) ∈ B}))
                (f := fun _ => (1 : ℝ≥0∞)) hmem']
      · have hmem' : ξ ω ∉ (JumpVector.val : JumpVector E → E) '' {x | (s, x) ∈ B} := by
          rwa [hmem]
        calc (Measure.dirac (s, (⟨ξ ω, hy⟩ : JumpVector E))) B
            = 0 := (dirac_eq_zero_iff_notMem (a := (s, (⟨ξ ω, hy⟩ : JumpVector E)))
              (s := B) hB).mpr hB'
          _ = (ξ ⁻¹' ((JumpVector.val : JumpVector E → E) '' {x | (s, x) ∈ B})).indicator
                (fun _ => (1 : ℝ≥0∞)) ω := by
              rw [Set.indicator_of_notMem
                (s := ξ ⁻¹' ((JumpVector.val : JumpVector E → E) '' {x | (s, x) ∈ B}))
                (f := fun _ => (1 : ℝ≥0∞)) (fun hω => hmem' hω)]
  rw [hEq]
  exact measurable_const.indicator hT

/-- For the process with a single jump `ξ` at a fixed time `s > 0`, the law of the jump at `s`
off `0`, pushed to `E`, is the law of `ξ` restricted to `{0}ᶜ`. -/
private lemma marksOver_jumpMeasure_indicator_map {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E] {P : Measure Ω} {s : ℝ≥0} (hs : 0 < s)
    {ξ : Ω → E} (hξ : Measurable ξ) :
    ((P.bind (jumpMeasure fun t ω => (Set.Ici s).indicator (fun _ => ξ ω) t)).marksOver {s}).map
        (JumpVector.val : JumpVector E → E) = (P.map ξ).restrict {0}ᶜ := by
  let X : ℝ≥0 → Ω → E := fun t ω => (Set.Ici s).indicator (fun _ => ξ ω) t
  have hXmeas : Measurable fun ω => jumpMeasure X ω := measurable_jumpMeasure_indicator hs hξ
  ext B hB
  rw [Measure.map_apply JumpVector.measurable_val hB,
    Kallenberg.Internal.PointProcesses.marksOver_apply _ (measurableSet_singleton s)
      (hB.preimage JumpVector.measurable_val)]
  have hset : MeasurableSet (({s} : Set ℝ≥0) ×ˢ (JumpVector.val ⁻¹' B)) :=
    (measurableSet_singleton s).prod (hB.preimage JumpVector.measurable_val)
  rw [Measure.bind_apply hset hXmeas.aemeasurable]
  have hpt : (fun ω => (jumpMeasure X ω) ({s} ×ˢ (JumpVector.val ⁻¹' B)))
      = fun ω => (B ∩ {0}ᶜ : Set E).indicator (fun _ => (1 : ℝ≥0∞)) (ξ ω) := by
    funext ω
    rw [jumpMeasure]
    by_cases hy : ξ ω = 0
    · have hpath : (fun t : ℝ≥0 => X t ω) = fun _ => (0 : E) := by
        ext t; simp [X, Set.indicator, hy]
      rw [hpath, jumpPointMeasure_const_zero]
      simp [Set.indicator, hy]
    · rw [jumpPointMeasure_indicator hs hy]
      by_cases hB' : ξ ω ∈ B
      · have hmem : (s, (⟨ξ ω, hy⟩ : JumpVector E)) ∈ ({s} ×ˢ (JumpVector.val ⁻¹' B)) := by
          refine ⟨rfl, ?_⟩
          exact hB'
        have hdirac : (Measure.dirac (s, (⟨ξ ω, hy⟩ : JumpVector E)))
            ({s} ×ˢ (JumpVector.val ⁻¹' B)) = 1 := Measure.dirac_apply_of_mem hmem
        calc (Measure.dirac (s, (⟨ξ ω, hy⟩ : JumpVector E)))
              ({s} ×ˢ (JumpVector.val ⁻¹' B))
            = 1 := hdirac
          _ = (B ∩ {0}ᶜ : Set E).indicator (fun _ => (1 : ℝ≥0∞)) (ξ ω) := by
              rw [Set.indicator_of_mem (s := B ∩ {0}ᶜ) (f := fun _ => (1 : ℝ≥0∞)) ⟨hB', hy⟩]
      · have hmem : (s, (⟨ξ ω, hy⟩ : JumpVector E)) ∉ ({s} ×ˢ (JumpVector.val ⁻¹' B)) := by
          rintro ⟨-, h⟩
          exact hB' h
        have hdirac : (Measure.dirac (s, (⟨ξ ω, hy⟩ : JumpVector E)))
            ({s} ×ˢ (JumpVector.val ⁻¹' B)) = 0 :=
          (dirac_eq_zero_iff_notMem (a := (s, (⟨ξ ω, hy⟩ : JumpVector E)))
            (s := ({s} ×ˢ (JumpVector.val ⁻¹' B))) hset).mpr hmem
        calc (Measure.dirac (s, (⟨ξ ω, hy⟩ : JumpVector E)))
              ({s} ×ˢ (JumpVector.val ⁻¹' B))
            = 0 := hdirac
          _ = (B ∩ {0}ᶜ : Set E).indicator (fun _ => (1 : ℝ≥0∞)) (ξ ω) := by
              rw [Set.indicator_of_notMem (s := B ∩ {0}ᶜ) (f := fun _ => (1 : ℝ≥0∞))
                (fun h : ξ ω ∈ B ∩ {0}ᶜ => hB' h.1)]
  rw [hpt]
  have hBm : MeasurableSet (B ∩ {0}ᶜ : Set E) :=
    hB.inter (measurableSet_singleton (0 : E)).compl
  rw [lintegral_indicator_const_comp hξ hBm 1, one_mul,
    Measure.restrict_apply hB, Measure.map_apply hξ hBm]

/-- For a measure `κ` on nonzero jumps that is the law of `ξ` off `0`, the integral against `κ`
of a nonnegative function of the jump value vanishing at `0` is the integral against `P`. -/
private lemma lintegral_marksOver_eq_of_law_off_zero {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E]
    {P : Measure Ω} {ξ : Ω → E} (hξ : Measurable ξ)
    {κ : Measure (JumpVector E)} (hκ : (P.map ξ).restrict {0}ᶜ = κ.map (JumpVector.val : JumpVector E → E))
    {f : E → ℝ≥0∞} (hf : Measurable f) (hf0 : f 0 = 0) :
    ∫⁻ x : JumpVector E, f x.val ∂κ = ∫⁻ ω, f (ξ ω) ∂P := by
  have hemb : MeasurableEmbedding (JumpVector.val : JumpVector E → E) :=
    MeasurableEmbedding.subtype_coe (MeasurableSet.compl (measurableSet_singleton (0 : E)))
  calc ∫⁻ x : JumpVector E, f x.val ∂κ
      = ∫⁻ y : E, f y ∂(κ.map (JumpVector.val : JumpVector E → E)) :=
        (hemb.lintegral_map f).symm
    _ = ∫⁻ y : E, f y ∂((P.map ξ).restrict {0}ᶜ) := by rw [← hκ]
    _ = ∫⁻ y in ({0} : Set E)ᶜ, f y ∂(P.map ξ) := rfl
    _ = ∫⁻ y : E, f y ∂(P.map ξ) := by
        have hsig : ∫⁻ y in ({0} : Set E), f y ∂(P.map ξ) = 0 := by
          rw [← lintegral_indicator (measurableSet_singleton (0 : E))]
          have hind : ({0} : Set E).indicator f = ({0} : Set E).indicator (fun _ => f 0) := by
            ext x; by_cases hx : x = 0 <;> simp [Set.indicator, hx]
          rw [hind, lintegral_indicator_const (measurableSet_singleton (0 : E)), hf0, zero_mul]
        have hsum := lintegral_add_compl (μ := P.map ξ) f
          (s := ({0}ᶜ : Set E)) (measurableSet_singleton (0 : E)).compl
        rw [compl_compl, hsig, add_zero] at hsum
        exact hsum
    _ = ∫⁻ ω, f (ξ ω) ∂P := lintegral_map hf hξ

/-- For a measure `κ` on nonzero jumps that is the law of `ξ` off `0`, the Bochner integral
against `κ` of a measurable function of the jump value vanishing at `0` is the integral against
`P`. -/
private lemma integral_marksOver_eq_of_law_off_zero {Ω E G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E]
    [NormedAddCommGroup G] [MeasurableSpace G] [NormedSpace ℝ G] [OpensMeasurableSpace G]
    [SecondCountableTopology G]
    {P : Measure Ω} {ξ : Ω → E} (hξ : Measurable ξ)
    {κ : Measure (JumpVector E)} (hκ : (P.map ξ).restrict {0}ᶜ = κ.map (JumpVector.val : JumpVector E → E))
    {F : E → G} (hF : Measurable F) (hF0 : F 0 = 0) :
    ∫ x : JumpVector E, F x.val ∂κ = ∫ ω, F (ξ ω) ∂P := by
  have hemb : MeasurableEmbedding (JumpVector.val : JumpVector E → E) :=
    MeasurableEmbedding.subtype_coe (MeasurableSet.compl (measurableSet_singleton (0 : E)))
  calc ∫ x : JumpVector E, F x.val ∂κ
      = ∫ y : E, F y ∂(κ.map (JumpVector.val : JumpVector E → E)) :=
        (hemb.integral_map F).symm
    _ = ∫ y : E, F y ∂((P.map ξ).restrict {0}ᶜ) := by rw [← hκ]
    _ = ∫ y in ({0} : Set E)ᶜ, F y ∂(P.map ξ) := rfl
    _ = ∫ y : E, F y ∂(P.map ξ) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
          have hy0 : y = 0 := by simpa using hy
          simpa [hy0] using hF0)
    _ = ∫ ω, F (ξ ω) ∂P := integral_map hξ.aemeasurable hF.aestronglyMeasurable

/-- For the process with a single jump `ξ` at a fixed time `s > 0`, the integral of a nonnegative
measurable function of the jump value vanishing at `0` against the law of the jump at `s` is the
integral against `P`. -/
theorem lintegral_marksOver_jumpMeasure_indicator {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E] {P : Measure Ω}
    {s : ℝ≥0} (hs : 0 < s) {ξ : Ω → E} (hξ : Measurable ξ)
    {f : E → ℝ≥0∞} (hf : Measurable f) (hf0 : f 0 = 0) :
    ∫⁻ x : JumpVector E, f x.val ∂
        (P.bind (jumpMeasure fun t ω => (Set.Ici s).indicator (fun _ => ξ ω) t)).marksOver {s}
      = ∫⁻ ω, f (ξ ω) ∂P :=
  lintegral_marksOver_eq_of_law_off_zero hξ
    (marksOver_jumpMeasure_indicator_map hs hξ).symm hf hf0

/-- For the process with a single jump `ξ` at a fixed time `s > 0`, the Bochner integral of a
measurable function of the jump value vanishing at `0` against the law of the jump at `s` is the
integral against `P`. -/
theorem integral_marksOver_jumpMeasure_indicator {Ω E G : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSingletonClass E]
    [NormedAddCommGroup G] [MeasurableSpace G] [NormedSpace ℝ G] [OpensMeasurableSpace G]
    [SecondCountableTopology G] {P : Measure Ω} {s : ℝ≥0} (hs : 0 < s) {ξ : Ω → E}
    (hξ : Measurable ξ) {F : E → G} (hF : Measurable F) (hF0 : F 0 = 0) :
    ∫ x : JumpVector E, F x.val ∂
        (P.bind (jumpMeasure fun t ω => (Set.Ici s).indicator (fun _ => ξ ω) t)).marksOver {s}
      = ∫ ω, F (ξ ω) ∂P :=
  integral_marksOver_eq_of_law_off_zero hξ
    (marksOver_jumpMeasure_indicator_map hs hξ).symm hF hF0

/-- For a probability `P` and a random vector `ξ` whose law off `0` is the law of the jumps at a
site `s` of a measure `μ`, the site mean is the truncated mean of `ξ` and the site spread is the
truncated variance plus the probability of a jump larger than `1`. -/
theorem siteMean_and_siteSpread_of_law_off_zero {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {s : ℝ≥0}
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ)
    (hκ : (P.map ξ).restrict {0}ᶜ =
      (μ.marksOver {s}).map (JumpVector.val : JumpVector (EuclideanSpace ℝ (Fin d)) →
        EuclideanSpace ℝ (Fin d))) :
    μ.siteMean s = Kallenberg.truncMeanOf ξ P 1 ∧
      μ.siteSpread s = unitTruncVariance ξ P + P {ω | 1 < ‖ξ ω‖} := by
  let E := EuclideanSpace ℝ (Fin d)
  let S : Set E := {y : E | y ≠ 0 ∧ ‖y‖ ≤ 1}
  have h1meas : MeasurableSet {y : E | ‖y‖ ≤ 1} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have hS : MeasurableSet S := by
    have : S = {y : E | y ≠ 0} ∩ {y : E | ‖y‖ ≤ 1} := rfl
    rw [this]
    exact ((measurableSet_singleton (0 : E)).compl).inter h1meas
  let F : E → E := S.indicator (fun y => y)
  have hFmeas : Measurable F := measurable_id.indicator hS
  have hF0 : F 0 = 0 := by simp [F, S]
  have hFval : ∀ y : E, F y = if y = 0 then 0 else if ‖y‖ ≤ 1 then y else 0 := by
    intro y
    by_cases hy : y = 0
    · simp [F, S, hy]
    · by_cases hle : ‖y‖ ≤ 1
      · have hyS : y ∈ S := ⟨hy, hle⟩
        simp [F, Set.indicator_of_mem hyS, hy, hle]
      · have hyS : y ∉ S := fun h => hle h.2
        simp [F, Set.indicator_of_notMem hyS, hy, hle]
  have hA : MeasurableSet {x : JumpVector E | ‖x.val‖ ≤ 1} := by
    have hf : Measurable fun x : JumpVector E => ‖x.val‖ :=
      measurable_norm.comp JumpVector.measurable_val
    exact measurableSet_le hf measurable_const
  have hm : μ.siteMean s = Kallenberg.truncMeanOf ξ P 1 := by
    calc μ.siteMean s
        = ∫ x in {x : JumpVector E | ‖x.val‖ ≤ 1}, x.val ∂μ.marksOver {s} := rfl
      _ = ∫ x : JumpVector E,
            ({x : JumpVector E | ‖x.val‖ ≤ 1}).indicator (fun x => x.val) x ∂μ.marksOver {s} :=
          (integral_indicator (f := fun x : JumpVector E => x.val) hA).symm
      _ = ∫ x : JumpVector E, F x.val ∂μ.marksOver {s} := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          by_cases hle : ‖x.val‖ ≤ 1
          · have hxmem : x ∈ {x : JumpVector E | ‖x.val‖ ≤ 1} := hle
            have hxS : x.val ∈ S := ⟨x.2, hle⟩
            rw [Set.indicator_of_mem hxmem]
            simp [hFval, hle]
          · have hxnot : x ∉ {x : JumpVector E | ‖x.val‖ ≤ 1} := hle
            have hxS : x.val ∉ S := fun h => hle h.2
            rw [Set.indicator_of_notMem hxnot]
            simp [hFval, hle]
      _ = ∫ ω, F (ξ ω) ∂P :=
          integral_marksOver_eq_of_law_off_zero hξ hκ hFmeas hF0
      _ = ∫ ω in {ω | ‖ξ ω‖ ≤ 1}, ξ ω ∂P := by
          have hSmeas : MeasurableSet {ω | ‖ξ ω‖ ≤ 1} :=
            measurableSet_le (measurable_norm.comp hξ) measurable_const
          rw [← integral_indicator (f := fun ω => ξ ω) hSmeas]
          refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
          by_cases hy : ξ ω = 0
          · simp [hFval, Set.indicator, hy]
          · by_cases hle : ‖ξ ω‖ ≤ 1
            · simp [hFval, Set.indicator, hy, hle]
            · simp [hFval, Set.indicator, hy, hle]
      _ = Kallenberg.truncMeanOf ξ P 1 := rfl
  refine ⟨hm, ?_⟩
  let κ := μ.marksOver {s}
  let mm := μ.siteMean s
  let B : Set (JumpVector E) := {x | 1 < ‖x.val‖}
  let S0 : Set Ω := {ω | ξ ω = 0}
  let Sp : Set Ω := {ω | ξ ω ≠ 0 ∧ ‖ξ ω‖ ≤ 1}
  let Sl : Set Ω := {ω | 1 < ‖ξ ω‖}
  have hB : MeasurableSet B := by
    have hf : Measurable fun x : JumpVector E => ‖x.val‖ :=
      measurable_norm.comp JumpVector.measurable_val
    exact measurableSet_lt measurable_const hf
  have hS0 : MeasurableSet S0 := (measurableSet_singleton (0 : E)).preimage hξ
  have hSl : MeasurableSet Sl := by
    have hf : Measurable fun y : E => ‖y‖ := measurable_norm
    have : MeasurableSet {y : E | 1 < ‖y‖} := measurableSet_lt measurable_const hf
    exact this.preimage hξ
  have hSp : MeasurableSet Sp := by
    have hle : MeasurableSet {ω | ‖ξ ω‖ ≤ 1} :=
      measurableSet_le (measurable_norm.comp hξ) measurable_const
    have : Sp = S0ᶜ ∩ {ω | ‖ξ ω‖ ≤ 1} := by
      ext ω; simp [Sp, S0]
    rw [this]
    exact hS0.compl.inter hle
  have hSpcompl : Spᶜ = S0 ∪ Sl := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_union, S0, Sl, Sp, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_cases h0 : ξ ω = 0
      · exact Or.inl h0
      · exact Or.inr (lt_of_not_ge fun hle => h ⟨h0, hle⟩)
    · rintro (h0 | hlt)
      · exact fun h => h.1 h0
      · exact fun h => not_lt_of_ge h.2 hlt
  have hdisj : Disjoint S0 Sl := by
    rw [Set.disjoint_left]
    intro ω h0 hlt
    simp only [S0, Sl, Set.mem_ofPred_eq] at h0 hlt
    rw [h0, norm_zero] at hlt
    linarith
  have hSpcP : P Spᶜ = P S0 + P Sl := by
    rw [hSpcompl, measure_union hdisj hSl]
  have hSpcP' : 1 - P Sp = P Spᶜ := by
    rw [measure_compl hSp (measure_ne_top P Sp), measure_univ]
  -- κ A = P Sp
  have hκA : κ {x : JumpVector E | ‖x.val‖ ≤ 1} = P Sp := by
    let f1 : E → ℝ≥0∞ := S.indicator (fun _ => (1 : ℝ≥0∞))
    have hf1 : Measurable f1 := measurable_const.indicator hS
    have hf10 : f1 0 = 0 := by simp [f1, S]
    have hint : ∫⁻ x : JumpVector E, f1 x.val ∂κ = κ {x : JumpVector E | ‖x.val‖ ≤ 1} := by
      calc ∫⁻ x : JumpVector E, f1 x.val ∂κ
          = ∫⁻ x : JumpVector E,
              ({x : JumpVector E | ‖x.val‖ ≤ 1}).indicator (fun _ => (1 : ℝ≥0∞)) x ∂κ := by
            refine lintegral_congr fun x => ?_
            by_cases hle : ‖x.val‖ ≤ 1
            · have hxS : x.val ∈ S := ⟨x.2, hle⟩
              simp [f1, Set.indicator, hle, hxS]
            · have hxS : x.val ∉ S := fun h => hle h.2
              simp [f1, Set.indicator, hle, hxS]
        _ = ∫⁻ x in {x : JumpVector E | ‖x.val‖ ≤ 1}, (1 : ℝ≥0∞) ∂κ :=
              lintegral_indicator hA _
        _ = κ {x : JumpVector E | ‖x.val‖ ≤ 1} := by
              rw [setLIntegral_const]; simp
    rw [← hint, lintegral_marksOver_eq_of_law_off_zero hξ hκ hf1 hf10]
    calc ∫⁻ ω, f1 (ξ ω) ∂P
        = ∫⁻ ω, Sp.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
          refine lintegral_congr fun ω => ?_
          by_cases h0 : ξ ω = 0
          · have hnot : ω ∉ Sp := by simp [Sp, h0]
            have hnotS : ξ ω ∉ S := fun h => h.1 h0
            dsimp only [f1]
            rw [Set.indicator_of_notMem (s := S) (f := fun _ => (1 : ℝ≥0∞)) hnotS,
              Set.indicator_of_notMem (s := Sp) (f := fun _ => (1 : ℝ≥0∞)) hnot]
          · by_cases hle : ‖ξ ω‖ ≤ 1
            · have hin : ω ∈ Sp := ⟨h0, hle⟩
              have hinS : ξ ω ∈ S := ⟨h0, hle⟩
              dsimp only [f1]
              rw [Set.indicator_of_mem (s := S) (f := fun _ => (1 : ℝ≥0∞)) hinS,
                Set.indicator_of_mem (s := Sp) (f := fun _ => (1 : ℝ≥0∞)) hin]
            · have hnot : ω ∉ Sp := fun h => hle h.2
              have hnotS : ξ ω ∉ S := fun h => hle h.2
              dsimp only [f1]
              rw [Set.indicator_of_notMem (s := S) (f := fun _ => (1 : ℝ≥0∞)) hnotS,
                Set.indicator_of_notMem (s := Sp) (f := fun _ => (1 : ℝ≥0∞)) hnot]
      _ = P Sp := by rw [lintegral_indicator_const hSp (1 : ℝ≥0∞)]; simp
  -- κ B = P Sl
  have hκB : κ B = P Sl := by
    let Tset : Set E := {y : E | 1 < ‖y‖}
    have hTset : MeasurableSet Tset := by
      have hf : Measurable fun y : E => ‖y‖ := measurable_norm
      exact measurableSet_lt measurable_const hf
    let f2 : E → ℝ≥0∞ := Tset.indicator (fun _ => (1 : ℝ≥0∞))
    have hf2 : Measurable f2 := measurable_const.indicator hTset
    have hf20 : f2 0 = 0 := by simp [f2, Tset]
    have hint : ∫⁻ x : JumpVector E, f2 x.val ∂κ = κ B := by
      calc ∫⁻ x : JumpVector E, f2 x.val ∂κ
          = ∫⁻ x : JumpVector E, B.indicator (fun _ => (1 : ℝ≥0∞)) x ∂κ := by
            refine lintegral_congr fun x => ?_
            by_cases hlt : 1 < ‖x.val‖
            · have hxT : x.val ∈ Tset := hlt
              have hxB : x ∈ B := hlt
              simp [f2, Set.indicator, hxB, hxT]
            · have hxT : x.val ∉ Tset := hlt
              have hxB : x ∉ B := hlt
              simp [f2, Set.indicator, hxB, hxT]
        _ = ∫⁻ x in B, (1 : ℝ≥0∞) ∂κ := lintegral_indicator hB _
        _ = κ B := by rw [setLIntegral_const]; simp
    rw [← hint, lintegral_marksOver_eq_of_law_off_zero hξ hκ hf2 hf20]
    calc ∫⁻ ω, f2 (ξ ω) ∂P
        = ∫⁻ ω, Sl.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
          refine lintegral_congr fun ω => ?_
          by_cases hlt : 1 < ‖ξ ω‖
          · have hin : ω ∈ Sl := hlt
            have hinT : ξ ω ∈ Tset := hlt
            dsimp only [f2]
            rw [Set.indicator_of_mem (s := Tset) (f := fun _ => (1 : ℝ≥0∞)) hinT,
              Set.indicator_of_mem (s := Sl) (f := fun _ => (1 : ℝ≥0∞)) hin]
          · have hnot : ω ∉ Sl := hlt
            have hnotT : ξ ω ∉ Tset := hlt
            dsimp only [f2]
            rw [Set.indicator_of_notMem (s := Tset) (f := fun _ => (1 : ℝ≥0∞)) hnotT,
              Set.indicator_of_notMem (s := Sl) (f := fun _ => (1 : ℝ≥0∞)) hnot]
      _ = P Sl := by rw [lintegral_indicator_const hSl (1 : ℝ≥0∞)]; simp
  -- I = ∫ over Sp
  have hI : ∫⁻ x in {x : JumpVector E | ‖x.val‖ ≤ 1}, ‖x.val - mm‖ₑ ^ 2 ∂κ
      = ∫⁻ ω in Sp, ‖ξ ω - mm‖ₑ ^ 2 ∂P := by
    let f3 : E → ℝ≥0∞ := fun y => if y = 0 then 0 else if ‖y‖ ≤ 1 then ‖y - mm‖ₑ ^ 2 else 0
    have hf3pow : Measurable fun y : E => ‖y - mm‖ₑ ^ 2 :=
      (measurable_enorm.comp (measurable_id.sub measurable_const)).pow_const 2
    have hf3 : Measurable f3 := by
      have hset : MeasurableSet {y : E | y = 0} := measurableSet_singleton 0
      have hle : MeasurableSet {y : E | ‖y‖ ≤ 1} := h1meas
      exact Measurable.ite hset measurable_const (Measurable.ite hle hf3pow measurable_const)
    have hf30 : f3 0 = 0 := by simp [f3]
    have hint : ∫⁻ x in {x : JumpVector E | ‖x.val‖ ≤ 1}, ‖x.val - mm‖ₑ ^ 2 ∂κ
        = ∫⁻ x : JumpVector E, f3 x.val ∂κ := by
      rw [← lintegral_indicator hA (fun x : JumpVector E => ‖x.val - mm‖ₑ ^ 2)]
      refine lintegral_congr fun x => ?_
      by_cases hle : ‖x.val‖ ≤ 1
      · have hxmem : x ∈ {x : JumpVector E | ‖x.val‖ ≤ 1} := hle
        rw [Set.indicator_of_mem hxmem]
        have hxne : x.val ≠ 0 := x.2
        have hf3x : f3 x.val = ‖x.val - mm‖ₑ ^ 2 := by
          dsimp only [f3]
          rw [ite_eq_right hxne, ite_eq_left hle]
        rw [hf3x]
      · have hxnot : x ∉ {x : JumpVector E | ‖x.val‖ ≤ 1} := hle
        rw [Set.indicator_of_notMem hxnot]
        have hxne : x.val ≠ 0 := x.2
        have hf3x : f3 x.val = 0 := by
          dsimp only [f3]
          rw [ite_eq_right hxne, ite_eq_right hle]
        rw [hf3x]
    rw [hint, lintegral_marksOver_eq_of_law_off_zero hξ hκ hf3 hf30]
    calc ∫⁻ ω, f3 (ξ ω) ∂P
        = ∫⁻ ω, Sp.indicator (fun ω => ‖ξ ω - mm‖ₑ ^ 2) ω ∂P := by
          refine lintegral_congr fun ω => ?_
          by_cases h0 : ξ ω = 0
          · have hnot : ω ∉ Sp := by simp [Sp, h0]
            have hf3ω : f3 (ξ ω) = 0 := by
              dsimp only [f3]; rw [ite_eq_left h0]
            rw [hf3ω, Set.indicator_of_notMem (s := Sp) (f := fun ω => ‖ξ ω - mm‖ₑ ^ 2) hnot]
          · by_cases hle : ‖ξ ω‖ ≤ 1
            · have hin : ω ∈ Sp := ⟨h0, hle⟩
              have hf3ω : f3 (ξ ω) = ‖ξ ω - mm‖ₑ ^ 2 := by
                dsimp only [f3]; rw [ite_eq_right h0, ite_eq_left hle]
              rw [hf3ω, Set.indicator_of_mem (s := Sp) (f := fun ω => ‖ξ ω - mm‖ₑ ^ 2) hin]
            · have hnot : ω ∉ Sp := fun h => hle h.2
              have hf3ω : f3 (ξ ω) = 0 := by
                dsimp only [f3]; rw [ite_eq_right h0, ite_eq_right hle]
              rw [hf3ω, Set.indicator_of_notMem (s := Sp) (f := fun ω => ‖ξ ω - mm‖ₑ ^ 2) hnot]
      _ = ∫⁻ ω in Sp, ‖ξ ω - mm‖ₑ ^ 2 ∂P := lintegral_indicator hSp _
  -- unitTruncVariance
  have hunit : unitTruncVariance ξ P
      = ∫⁻ ω in Sp, ‖ξ ω - mm‖ₑ ^ 2 ∂P + ‖mm‖ₑ ^ 2 * P Spᶜ := by
    have hm' : Kallenberg.truncMeanOf ξ P 1 = mm := hm.symm
    rw [unitTruncVariance, hm']
    have hband : ∀ ω : Ω,
        ‖({ω | ‖ξ ω‖ ≤ 1}.indicator ξ ω) - mm‖ₑ ^ 2
          = Sp.indicator (fun ω => ‖ξ ω - mm‖ₑ ^ 2) ω
            + Spᶜ.indicator (fun _ => ‖mm‖ₑ ^ 2) ω := by
      intro ω
      by_cases h0 : ξ ω = 0
      · have hnot : ω ∉ Sp := by simp [Sp, h0]
        have hin : ω ∈ {ω | ‖ξ ω‖ ≤ 1} := by simp [h0]
        have hmem : ω ∈ Spᶜ := hnot
        simp [Set.indicator, hnot, hin, h0, hSpcompl, S0]
      · by_cases hle : ‖ξ ω‖ ≤ 1
        · have hin : ω ∈ Sp := ⟨h0, hle⟩
          have hnot : ω ∉ Spᶜ := by simp [hin]
          have hin' : ω ∈ {ω | ‖ξ ω‖ ≤ 1} := hle
          simp [Set.indicator, hin, hnot, hin']
        · have hnot : ω ∉ Sp := fun h => hle h.2
          have hmem : ω ∈ Spᶜ := hnot
          have hnot' : ω ∉ {ω | ‖ξ ω‖ ≤ 1} := hle
          simp [Set.indicator, hnot, hmem, hnot']
    calc ∫⁻ ω, ‖({ω | ‖ξ ω‖ ≤ 1}.indicator ξ ω) - mm‖ₑ ^ 2 ∂P
        = ∫⁻ ω, (Sp.indicator (fun ω => ‖ξ ω - mm‖ₑ ^ 2) ω
            + Spᶜ.indicator (fun _ => ‖mm‖ₑ ^ 2) ω) ∂P := by
          refine lintegral_congr hband
      _ = ∫⁻ ω, Sp.indicator (fun ω => ‖ξ ω - mm‖ₑ ^ 2) ω ∂P
            + ∫⁻ ω, Spᶜ.indicator (fun _ => ‖mm‖ₑ ^ 2) ω ∂P := by
          have hmeaspow : Measurable fun ω : Ω => ‖ξ ω - mm‖ₑ ^ 2 :=
            (measurable_enorm.comp (hξ.sub measurable_const)).pow_const 2
          exact lintegral_add_left (hmeaspow.indicator hSp) (Spᶜ.indicator (fun _ => ‖mm‖ₑ ^ 2))
      _ = ∫⁻ ω in Sp, ‖ξ ω - mm‖ₑ ^ 2 ∂P + ‖mm‖ₑ ^ 2 * P Spᶜ := by
          rw [lintegral_indicator hSp _, lintegral_indicator_const hSp.compl (‖mm‖ₑ ^ 2)]
  -- assemble
  change (∫⁻ x in {x : JumpVector E | ‖x.val‖ ≤ 1}, ‖x.val - mm‖ₑ ^ 2 ∂κ)
      + (1 - κ {x : JumpVector E | ‖x.val‖ ≤ 1}) * ‖mm‖ₑ ^ 2 + κ B
    = unitTruncVariance ξ P + P Sl
  rw [hI, hκA, hκB, hunit, hSpcP', hSpcP]
  rw [mul_comm (P S0 + P Sl) (‖mm‖ₑ ^ 2)]

/-- Check of `Measure.siteMean` and `Measure.siteSpread`: for a process with one jump `ξ`, possibly
`0`, at a fixed time `s > 0`, they are the truncated mean `E (ξ ; |ξ| ≤ 1)` and the number
`Var (ξ ; |ξ| ≤ 1) + P(|ξ| > 1)`. -/
theorem siteMean_and_siteSpread_bind_jumpMeasure {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} {s : ℝ≥0} (hs : 0 < s)
    {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : Measurable ξ) :
    (P.bind (jumpMeasure fun t ω ↦ (Set.Ici s).indicator (fun _ ↦ ξ ω) t)).siteMean s = truncMeanOf ξ P 1 ∧
      (P.bind (jumpMeasure fun t ω ↦ (Set.Ici s).indicator (fun _ ↦ ξ ω) t)).siteSpread s =
        unitTruncVariance ξ P + P {ω | 1 < ‖ξ ω‖} :=
  siteMean_and_siteSpread_of_law_off_zero hξ
    (marksOver_jumpMeasure_indicator_map hs hξ).symm

end Kallenberg.Internal.LevyProcesses
