/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.BrownianBridgeDecomposition
public import Kallenberg.Internal.BrownianCalculus.ImproperIntegralUniqueness
public import Kallenberg.Internal.BrownianCalculus.TailAverageIdentity
public import Kallenberg.StochasticCalculus.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.Internal.BrownianCalculus.StoppedProcess

/-! # Auxiliary results

The improper integral for a Brownian bridge is an integral for its martingale part.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Invariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.BrownianCalculus

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

section Preliminaries

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {V : ℝ≥0 → Ω → ℝ}

/-- The square energy of a strongly predictable process on `(0, 1]`. -/
private noncomputable def squareEnergy (V : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioc 0 1, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma measurable_squareEnergy (hV : IsStronglyPredictable 𝓕 V) :
    Measurable (squareEnergy V) := by
  have huncurry : Measurable (Function.uncurry V) :=
    ProbabilityTheory.IsStronglyProgressive.measurable_uncurry hV.isStronglyProgressive
  have hmeas : Measurable (fun p : Ω × ℝ≥0 ↦
      (Set.Ioc (0 : ℝ≥0) 1).indicator (fun s ↦ ‖V s p.1‖ₑ ^ 2) p.2) := by
    have hbase : Measurable (fun p : Ω × ℝ≥0 ↦ ‖V p.2 p.1‖ₑ ^ 2) :=
      ((huncurry.comp measurable_swap).enorm.pow_const 2)
    exact hbase.indicator (measurableSet_Ioc.preimage measurable_snd)
  have h := hmeas.lintegral_prod_right' (ν := lebesgueNNReal)
  change Measurable fun ω ↦ ∫⁻ s in Set.Ioc 0 1, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal
  simpa only [lintegral_indicator measurableSet_Ioc] using h

omit [𝓕.IsRightContinuous] in
private lemma ae_squareEnergy_lt_top (hV : IsStronglyPredictable 𝓕 V)
    (hV2 : ∀ᵐ ω ∂P, P⁻[squareEnergy V | 𝓕 0] ω < ∞) :
    ∀ᵐ ω ∂P, squareEnergy V ω < ∞ := by
  have hmeas : Measurable (squareEnergy V) := measurable_squareEnergy hV
  have hcondmeaseq : ∀ n : ℕ, MeasurableSet[𝓕 0]
      {ω | P⁻[squareEnergy V | 𝓕 0] ω ≤ (n : ℝ≥0∞)} := fun n =>
    measurableSet_le (measurable_condLExp (𝓕 0) P (squareEnergy V)) measurable_const
  have hsetfin : ∀ n : ℕ, ∀ᵐ ω ∂P,
      ω ∈ {ω | P⁻[squareEnergy V | 𝓕 0] ω ≤ (n : ℝ≥0∞)} → squareEnergy V ω < ∞ := by
    intro n
    let G : Set Ω := {ω | P⁻[squareEnergy V | 𝓕 0] ω ≤ (n : ℝ≥0∞)}
    have hG : MeasurableSet[𝓕 0] G := hcondmeaseq n
    have hG' : MeasurableSet G := (𝓕.le 0) G hG
    have hlint : ∫⁻ ω in G, squareEnergy V ω ∂P ≤ (n : ℝ≥0∞) * P G := by
      rw [← setLIntegral_condLExp (𝓕.le 0) P (squareEnergy V) hG]
      calc ∫⁻ ω in G, P⁻[squareEnergy V | 𝓕 0] ω ∂P
          ≤ ∫⁻ ω in G, (n : ℝ≥0∞) ∂P := setLIntegral_mono' hG' fun ω hω ↦ hω
        _ = (n : ℝ≥0∞) * P G := setLIntegral_const G (n : ℝ≥0∞)
    have hfin : ∫⁻ ω in G, squareEnergy V ω ∂P < ∞ :=
      lt_of_le_of_lt hlint (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top P G))
    have hstrict : ∀ᵐ ω ∂P.restrict G, squareEnergy V ω < ∞ :=
      ae_lt_top' hmeas.aemeasurable.restrict hfin.ne
    exact (ae_restrict_iff' hG').1 hstrict
  have hcount : ∀ᵐ ω ∂P, ∃ n : ℕ, P⁻[squareEnergy V | 𝓕 0] ω ≤ (n : ℝ≥0∞) := by
    filter_upwards [hV2] with ω hω
    obtain ⟨n, hn⟩ := exists_nat_ge (P⁻[squareEnergy V | 𝓕 0] ω).toReal
    refine ⟨n, ?_⟩
    rw [← ENNReal.ofReal_toReal hω.ne]
    calc ENNReal.ofReal (P⁻[squareEnergy V | 𝓕 0] ω).toReal ≤ ENNReal.ofReal (n : ℝ) :=
          ENNReal.ofReal_le_ofReal hn
      _ = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ,
      ω ∈ {ω | P⁻[squareEnergy V | 𝓕 0] ω ≤ (n : ℝ≥0∞)} → squareEnergy V ω < ∞ :=
    ae_all_iff.2 hsetfin
  filter_upwards [hcount, hall] with ω hcountω hallω
  obtain ⟨n, hn⟩ := hcountω
  exact hallω n hn

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma ae_memLp_V_of_squareEnergy_lt_top (hV : IsStronglyPredictable 𝓕 V)
    (hE : ∀ᵐ ω ∂P, squareEnergy V ω < ∞) :
    ∀ᵐ ω ∂P, MemLp (fun s ↦ V s ω) 2
      (lebesgueNNReal.restrict (Set.Ioc 0 1)) := by
  have hsec : ∀ ω, Measurable fun s : ℝ≥0 ↦ V s ω := fun ω =>
    (IsStronglyProgressive.measurable_uncurry hV.isStronglyProgressive).comp
      (measurable_id.prodMk measurable_const)
  filter_upwards [hE] with ω hω
  refine (memLp_two_iff_integrable_sq_norm (hsec ω).aestronglyMeasurable).2 ?_
  refine ⟨(hsec ω).norm.pow_const 2 |>.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hcongr : ∫⁻ x, ‖‖V x ω‖ ^ 2‖ₑ ∂(lebesgueNNReal.restrict (Set.Ioc 0 1)) =
      squareEnergy V ω := by
    rw [squareEnergy]
    refine setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    simp only [enorm_pow, Real.enorm_eq_ofReal_abs, Real.norm_eq_abs, abs_abs]
  rw [hcongr]
  exact hω

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma ae_ne_zero_lebesgueNNReal : ∀ᵐ r ∂lebesgueNNReal, r ≠ 0 := by
  rw [ae_iff]
  simpa using Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma integral_Iic_indicator_Iic_eq {V : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (x : Set.Iic t) (ω : Ω) :
    (∫ r : ℝ≥0, (if r ≤ t then (if r ≤ (x : ℝ≥0) then V r ω else 0) else 0) ∂lebesgueNNReal)
      = ∫ r in Set.Ioc 0 (x : ℝ≥0), V r ω ∂lebesgueNNReal := by
  have heq : (fun r : ℝ≥0 ↦ if r ≤ t then (if r ≤ (x : ℝ≥0) then V r ω else 0) else 0)
      =ᵐ[lebesgueNNReal] (Set.Ioc 0 (x : ℝ≥0)).indicator (fun r ↦ V r ω) := by
    filter_upwards [ae_ne_zero_lebesgueNNReal] with r hr
    by_cases hxt : r ≤ (x : ℝ≥0)
    · have hrt : r ≤ t := hxt.trans x.2
      have hrpos : 0 < r := lt_of_le_of_ne zero_le hr.symm
      simp only [hrt, hxt, Set.indicator_of_mem (show r ∈ Set.Ioc 0 (x : ℝ≥0) from ⟨hrpos, hxt⟩), ↓reduceIte]
    · simp only [hxt, Set.indicator_of_notMem (show r ∉ Set.Ioc 0 (x : ℝ≥0) from fun h => hxt h.2), ↓reduceIte]
      by_cases hrt : r ≤ t <;> simp [hrt]
  rw [integral_congr_ae heq, integral_indicator measurableSet_Ioc]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The primitive `s ↦ ∫_{(0, s]} V` of a predictable process is strongly progressive. -/
private lemma stronglyMeasurable_primitiveV (hV : IsStronglyPredictable 𝓕 V) (t : ℝ≥0) :
    StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓕 t)]
      (fun p : Set.Iic t × Ω ↦ ∫ r in Set.Ioc 0 (p.1 : ℝ≥0), V r p.2 ∂lebesgueNNReal) := by
  classical
  let _ : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (𝓕 t)
  let S : Set ((Set.Iic t × Ω) × ℝ≥0) := {q | q.2 ≤ t}
  let T : Set ((Set.Iic t × Ω) × ℝ≥0) := {q | q.2 ≤ (q.1.1 : ℝ≥0)}
  have hS : MeasurableSet S := by
    exact measurableSet_le (measurable_snd (α := Set.Iic t × Ω) (β := ℝ≥0)) measurable_const
  have hT : MeasurableSet T := by
    have h2 : Measurable fun q : (Set.Iic t × Ω) × ℝ≥0 ↦ q.2 :=
      measurable_snd (α := Set.Iic t × Ω) (β := ℝ≥0)
    have h1 : Measurable fun q : (Set.Iic t × Ω) × ℝ≥0 ↦ (q.1.1 : ℝ≥0) :=
      measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
    exact measurableSet_le h2 h1
  have hprog : StronglyMeasurable (fun p : Set.Iic t × Ω ↦ V p.1 p.2) :=
    hV.isStronglyProgressive t
  have hmap : Measurable fun q : (Set.Iic t × Ω) × ℝ≥0 ↦
      ((⟨min q.2 t, min_le_right _ _⟩ : Set.Iic t), q.1.2) := by
    refine Measurable.prodMk ?_ (measurable_snd.comp measurable_fst)
    exact (measurable_snd (α := Set.Iic t × Ω) (β := ℝ≥0)).min measurable_const |>.subtype_mk
      (h := fun q => min_le_right _ _)
  have hcomp : StronglyMeasurable fun q : (Set.Iic t × Ω) × ℝ≥0 ↦
      V (⟨min q.2 t, min_le_right _ _⟩ : Set.Iic t) q.1.2 :=
    hprog.comp_measurable hmap
  let F : (Set.Iic t × Ω) × ℝ≥0 → ℝ :=
    T.indicator (S.indicator fun q : (Set.Iic t × Ω) × ℝ≥0 ↦
      V (⟨min q.2 t, min_le_right _ _⟩ : Set.Iic t) q.1.2)
  have hF : StronglyMeasurable F := (hcomp.indicator hS).indicator hT
  have hint := hF.integral_prod_right' (ν := lebesgueNNReal)
  have hfun : (fun x : Set.Iic t × Ω ↦ ∫ r : ℝ≥0, F (x, r) ∂lebesgueNNReal)
      = fun x : Set.Iic t × Ω ↦ ∫ r in Set.Ioc 0 (x.1 : ℝ≥0), V r x.2 ∂lebesgueNNReal := by
    funext x
    have h1 : (fun r : ℝ≥0 ↦ F (x, r)) =
        fun r : ℝ≥0 ↦ if r ≤ t then (if r ≤ (x.1 : ℝ≥0) then V r x.2 else 0) else 0 := by
      funext r
      by_cases hxt : r ≤ (x.1 : ℝ≥0)
      · have hrt : r ≤ t := hxt.trans x.1.2
        simp [F, S, T, hxt, hrt]
      · simp [F, S, T, hxt]
    rw [h1]
    exact integral_Iic_indicator_Iic_eq x.1 x.2
  simpa only [hfun] using hint

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma isStronglyProgressive_tailAverage_version (hV : IsStronglyPredictable 𝓕 V)
    {m' : Ω → ℝ} (hm' : StronglyMeasurable[𝓕 0] m') :
    IsStronglyProgressive 𝓕 (fun s ω ↦
      if s < 1 then (1 - (s : ℝ))⁻¹ *
        (m' ω - ∫ r in Set.Ioc 0 s, V r ω ∂lebesgueNNReal) else 0) := by
  classical
  intro t
  let _ : MeasurableSpace (Set.Iic t × Ω) := Subtype.instMeasurableSpace.prod (𝓕 t)
  have htime : Measurable fun p : Set.Iic t × Ω ↦ (p.1 : ℝ) :=
    NNReal.continuous_coe.measurable.comp (measurable_subtype_coe.comp measurable_fst)
  have hinv : StronglyMeasurable fun p : Set.Iic t × Ω ↦ (1 - (p.1 : ℝ))⁻¹ := by
    exact ((measurable_const.sub htime).inv).stronglyMeasurable
  have hm'' : StronglyMeasurable fun p : Set.Iic t × Ω ↦ m' p.2 :=
    (hm'.mono (𝓕.mono zero_le)).comp_measurable measurable_snd
  have hprim := stronglyMeasurable_primitiveV (𝓕 := 𝓕) (V := V) hV t
  have hmain : StronglyMeasurable fun p : Set.Iic t × Ω ↦
      (1 - (p.1 : ℝ))⁻¹ * (m' p.2 - ∫ r in Set.Ioc 0 (p.1 : ℝ≥0), V r p.2 ∂lebesgueNNReal) :=
    hinv.mul (hm''.sub hprim)
  have hset : MeasurableSet {p : Set.Iic t × Ω | (p.1 : ℝ≥0) < 1} := by
    exact measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const
  let U : Set.Iic t × Ω → ℝ := fun p ↦ (1 - (p.1 : ℝ))⁻¹ *
    (m' p.2 - ∫ r in Set.Ioc 0 (p.1 : ℝ≥0), V r p.2 ∂lebesgueNNReal)
  have h : StronglyMeasurable ({p : Set.Iic t × Ω | (p.1 : ℝ≥0) < 1}.indicator U) :=
    hmain.indicator hset
  have hfun : (fun p : Set.Iic t × Ω => if (p.1 : ℝ≥0) < 1 then U p else 0) =
      {p : Set.Iic t × Ω | (p.1 : ℝ≥0) < 1}.indicator U := by
    funext p
    rw [Set.indicator_apply]
    by_cases hp : (p.1 : ℝ≥0) < 1 <;> simp [hp]
  change StronglyMeasurable (fun p : Set.Iic t × Ω => if (p.1 : ℝ≥0) < 1 then U p else 0)
  rw [hfun]
  exact h

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma tailAverage_eq_version_of_integrable {v : ℝ≥0 → ℝ} {m : ℝ}
    (h : IntegrableOn v (Set.Ioc 0 1) lebesgueNNReal)
    (hm : m = ∫ s in Set.Ioc 0 1, v s ∂lebesgueNNReal) (s : ℝ≥0) :
    tailAverage v s =
      if s < 1 then (1 - (s : ℝ))⁻¹ *
        (m - ∫ r in Set.Ioc 0 s, v r ∂lebesgueNNReal) else 0 := by
  by_cases hs : s < 1
  · rw [ite_eq_left hs]
    unfold tailAverage
    rw [hm]
    have hsplit : Set.Ioc (0 : ℝ≥0) 1 = Set.Ioc 0 s ∪ Set.Ioc s 1 := by
      ext x
      simp only [Set.mem_Ioc, Set.mem_union]
      constructor
      · rintro ⟨h0, h1⟩
        rcases le_total x s with hxs | hsx
        · exact Or.inl ⟨h0, hxs⟩
        · rcases eq_or_lt_of_le hsx with hEq | hlt
          · exact Or.inl ⟨h0, hEq.symm.le⟩
          · exact Or.inr ⟨hlt, h1⟩
      · rintro (⟨h0, hx⟩ | ⟨hx, h1⟩)
        · exact ⟨h0, hx.trans hs.le⟩
        · exact ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ s) hx, h1⟩
    have hsub1 : Set.Ioc 0 s ⊆ Set.Ioc 0 1 := fun x hx => ⟨hx.1, hx.2.trans hs.le⟩
    have hsub2 : Set.Ioc s 1 ⊆ Set.Ioc 0 1 := fun x hx =>
      ⟨lt_of_le_of_lt zero_le hx.1, hx.2⟩
    have hdisj : Disjoint (Set.Ioc 0 s) (Set.Ioc s 1) := by
      refine Set.disjoint_left.mpr ?_
      intro x hx1 hx2
      exact (not_lt_of_ge hx1.2) hx2.1
    have hsum := setIntegral_union (f := v) hdisj measurableSet_Ioc (h.mono_set hsub1) (h.mono_set hsub2)
    have hIoc1 : ∫ x in Set.Ioc (0 : ℝ≥0) 1, v x ∂lebesgueNNReal =
        ∫ x in Set.Ioc 0 s, v x ∂lebesgueNNReal + ∫ x in Set.Ioc s 1, v x ∂lebesgueNNReal := by
      rw [← hsum, hsplit]
    rw [hIoc1]
    ring
  · rw [ite_eq_right hs]
    unfold tailAverage
    rw [Set.Ioc_eq_empty_of_le (le_of_not_gt hs)]
    simp

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma tailAverage_version_eq_tailAverage_of_ae
    (hV : IsStronglyPredictable 𝓕 V) {m' : Ω → ℝ}
    (hm' : ∀ᵐ ω ∂P, m' ω = ∫ s in Set.Ioc 0 1, V s ω ∂lebesgueNNReal)
    (hE : ∀ᵐ ω ∂P, squareEnergy V ω < ∞) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      tailAverage (fun r ↦ V r ω) s =
        if s < 1 then (1 - (s : ℝ))⁻¹ *
          (m' ω - ∫ r in Set.Ioc 0 s, V r ω ∂lebesgueNNReal) else 0 := by
  have hmem := ae_memLp_V_of_squareEnergy_lt_top (P := P) (𝓕 := 𝓕) hV hE
  filter_upwards [hm', hmem] with ω hmω hmemω
  have : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc 0 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc 0 1]
    simp
  have hint : IntegrableOn (fun r ↦ V r ω) (Set.Ioc 0 1) lebesgueNNReal :=
    hmemω.integrable (by norm_num)
  intro s
  exact tailAverage_eq_version_of_integrable hint hmω s

section PathDensity

private lemma lintegral_sq_Ioc_lt_top_of_memLp_two {f : ℝ≥0 → ℝ}
    (hf : MemLp f 2 (lebesgueNNReal.restrict (Set.Ioc 0 1))) :
    ∫⁻ s in Set.Ioc 0 1, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := by
  have hint : Integrable (fun x ↦ ‖f x‖ ^ 2) (lebesgueNNReal.restrict (Set.Ioc 0 1)) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hfin := hint.2
  rw [hasFiniteIntegral_iff_enorm] at hfin
  have hcongr : (∫⁻ x in Set.Ioc 0 1, ‖‖f x‖ ^ 2‖ₑ ∂lebesgueNNReal) =
      ∫⁻ s in Set.Ioc 0 1, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    simp only [enorm_pow, Real.enorm_eq_ofReal_abs, Real.norm_eq_abs, abs_abs]
  rwa [hcongr] at hfin

private noncomputable def tailAverageVersion (V : ℝ≥0 → Ω → ℝ) (m' : Ω → ℝ)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  if s < 1 then (1 - (s : ℝ))⁻¹ *
    (m' ω - ∫ r in Set.Ioc 0 s, V r ω ∂lebesgueNNReal) else 0

omit [𝓕.IsRightContinuous] in
private lemma isStronglyProgressive_tailAverageVersion (hV : IsStronglyPredictable 𝓕 V)
    {m' : Ω → ℝ} (hm' : StronglyMeasurable[𝓕 0] m') :
    IsStronglyProgressive 𝓕 (tailAverageVersion (Ω := Ω) V m') :=
  isStronglyProgressive_tailAverage_version (V := V) hV hm'

private lemma increasingIntegral_min_one (f : ℝ≥0 → Ω → ℝ≥0∞) (t : ℝ≥0) (ω : Ω) :
    increasingIntegral f (fun s _ ↦ ((min s 1 : ℝ≥0) : ℝ)) t ω =
      ∫⁻ s in Set.Ioc 0 (min t 1), f s ω ∂lebesgueNNReal := by
  unfold increasingIntegral
  rw [pathMeasure_min_one]
  have hres : (lebesgueNNReal.restrict (Set.Iic 1)).restrict (Set.Ioc 0 t) =
      lebesgueNNReal.restrict (Set.Ioc 0 (min t 1)) := by
    rw [Measure.restrict_restrict (μ := lebesgueNNReal) measurableSet_Ioc]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
    constructor
    · rintro ⟨⟨h0, hxt⟩, hx1⟩
      exact ⟨h0, le_min hxt hx1⟩
    · rintro ⟨h0, hxmin⟩
      exact ⟨⟨h0, hxmin.trans (min_le_left _ _)⟩, hxmin.trans (min_le_right _ _)⟩
  change ∫⁻ s, f s ω ∂((lebesgueNNReal.restrict (Set.Iic 1)).restrict (Set.Ioc 0 t)) = _
  rw [hres]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma ae_memLp_sub_tailAverage (hV : IsStronglyPredictable 𝓕 V)
    (hE : ∀ᵐ ω ∂P, squareEnergy V ω < ∞) :
    ∀ᵐ ω ∂P, MemLp (fun s ↦ V s ω - tailAverage (fun r ↦ V r ω) s) 2
      (lebesgueNNReal.restrict (Set.Ioc 0 1)) := by
  have hmem := ae_memLp_V_of_squareEnergy_lt_top (P := P) (𝓕 := 𝓕) hV hE
  filter_upwards [hmem] with ω hω
  exact hω.sub (integral_sub_tailAverage_mul hω hω).1

private lemma isMartingaleIntegrand_of_ae_memLp (h𝓕 : 𝓕.IsCompleteFor P)
    {B W : ℝ≥0 → Ω → ℝ} (hB : IsContinuousLocalMartingale 𝓕 P B)
    (hBB : IsCovariation 𝓕 P B B fun t _ ↦ ((min t 1 : ℝ≥0) : ℝ))
    (hW : IsStronglyProgressive 𝓕 W)
    (hLp : ∀ᵐ ω ∂P, MemLp (fun s ↦ W s ω) 2 (lebesgueNNReal.restrict (Set.Ioc 0 1))) :
    IsMartingaleIntegrand 𝓕 P B W := by
  refine ((Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_iff_and_stepProcess h𝓕 hB hBB).1 W).2 ⟨hW, ?_⟩
  filter_upwards [hLp] with ω hω t
  rw [increasingIntegral_min_one (fun s ω ↦ ‖W s ω‖ₑ ^ 2) t ω]
  refine lt_of_le_of_lt (lintegral_mono_set ?_) (lintegral_sq_Ioc_lt_top_of_memLp_two hω)
  intro s hs
  exact ⟨hs.1, hs.2.trans (min_le_right _ _)⟩

omit [𝓕.IsRightContinuous] in
private lemma finiteVariationIntegral_zero_left (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    finiteVariationIntegral W (fun _ _ ↦ (0 : ℝ)) t ω = 0 :=
  Kallenberg.Internal.StochasticCalculus.finiteVariationIntegral_zero_right W t ω

private lemma exists_isSemimartingaleIntegral_tailAverageDiff (h𝓕 : 𝓕.IsCompleteFor P)
    (hV : IsStronglyPredictable 𝓕 V) {m' : Ω → ℝ} (hm'₂ : ∀ᵐ ω ∂P, m' ω = ∫ s in Set.Ioc 0 1, V s ω ∂lebesgueNNReal)
    (hm'_strong : StronglyMeasurable[𝓕 0] m')
    (hV2 : ∀ᵐ ω ∂P, P⁻[squareEnergy V | 𝓕 0] ω < ∞)
    {B : ℝ≥0 → Ω → ℝ} (hB : IsContinuousLocalMartingale 𝓕 P B)
    (hBB : IsCovariation 𝓕 P B B fun t _ ↦ ((min t 1 : ℝ≥0) : ℝ)) :
    ∃ J : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleIntegral 𝓕 P B (fun s ω ↦ V s ω - tailAverage (fun r ↦ V r ω) s) J ∧
        IsSemimartingaleIntegral 𝓕 P B (fun s ω ↦ V s ω - tailAverageVersion V m' s ω) J ∧
          IsMartingaleIntegrand 𝓕 P B (fun s ω ↦ V s ω - tailAverageVersion V m' s ω) := by
  let U : ℝ≥0 → Ω → ℝ := tailAverageVersion V m'
  let W' : ℝ≥0 → Ω → ℝ := fun s ω ↦ V s ω - U s ω
  let W : ℝ≥0 → Ω → ℝ := fun s ω ↦ V s ω - tailAverage (fun r ↦ V r ω) s
  have hE : ∀ᵐ ω ∂P, squareEnergy V ω < ∞ := ae_squareEnergy_lt_top (P := P) (𝓕 := 𝓕) hV hV2
  have hU : IsStronglyProgressive 𝓕 U := isStronglyProgressive_tailAverageVersion (V := V) hV hm'_strong
  have hW'prog : IsStronglyProgressive 𝓕 W' := hV.isStronglyProgressive.sub hU
  have hTailEq : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, tailAverage (fun r ↦ V r ω) s = U s ω :=
    tailAverage_version_eq_tailAverage_of_ae (P := P) (𝓕 := 𝓕) (V := V) hV hm'₂ hE
  have hW_Lp : ∀ᵐ ω ∂P, MemLp (fun s ↦ W s ω) 2 (lebesgueNNReal.restrict (Set.Ioc 0 1)) :=
    ae_memLp_sub_tailAverage (P := P) (𝓕 := 𝓕) (V := V) hV hE
  have hW'_Lp : ∀ᵐ ω ∂P, MemLp (fun s ↦ W' s ω) 2 (lebesgueNNReal.restrict (Set.Ioc 0 1)) := by
    filter_upwards [hW_Lp, hTailEq] with ω hω hEq
    exact (memLp_congr_ae (ae_of_all _ fun s => by simp only [W, W', U]; rw [hEq s])).1 hω
  have hMI : IsMartingaleIntegrand 𝓕 P B W' :=
    isMartingaleIntegrand_of_ae_memLp h𝓕 hB hBB hW'prog hW'_Lp
  obtain ⟨J, hJstoch, -⟩ :=
    Kallenberg.Internal.StochasticCalculus.exists_isStochasticIntegral h𝓕 hB hMI
  have hdecB : IsContinuousSemimartingaleDecomposition 𝓕 P B B (fun _ _ ↦ (0 : ℝ)) := by
    refine
      { adapted := hB.stronglyAdapted.adapted
        isContinuousLocalMartingale := hB
        adapted_variation := fun t => measurable_const
        continuous_variation := .of_forall fun _ => continuous_const
        zero_variation := .of_forall fun _ => rfl
        hasLocallyFiniteVariation := Kallenberg.Internal.StochasticCalculus.hasLocallyFiniteVariation_zero
        indistinguishable := .of_forall fun _ _ => (add_zero _).symm }
  have hAV0 : IsVariationIntegrand 𝓕 P (fun _ _ ↦ (0 : ℝ)) W' := by
    refine ⟨hW'prog, ?_⟩
    filter_upwards with ω t
    rw [Kallenberg.Internal.StochasticCalculus.pathVariationMeasure_const 0]
    simp
  have hI' : IsSemimartingaleIntegral 𝓕 P B W' J := by
    refine ⟨B, fun _ _ ↦ (0 : ℝ), W', J, hdecB, hJstoch, hAV0, ?_, ?_⟩
    · filter_upwards with ω
      exact ae_of_all _ fun _ => rfl
    · refine .of_forall fun t ω => ?_
      simp [finiteVariationIntegral_zero_left]
  have hcongr : ∀ᵐ ω ∂P,
      ∀ᵐ s ∂integratorMeasure 𝓕 P B (fun _ _ ↦ (0 : ℝ)) ω, W' s ω = W s ω := by
    filter_upwards [hTailEq] with ω hEq
    exact ae_of_all _ fun s => by simp only [W, W', U]; rw [hEq s]
  have hI : IsSemimartingaleIntegral 𝓕 P B W J :=
    Kallenberg.Internal.StochasticCalculus.IsSemimartingaleIntegral.congr_ae h𝓕 hdecB hI' hcongr
  exact ⟨J, hI, hI', hMI⟩

omit [𝓕.IsRightContinuous] in
private lemma integral_sq_bridge_of_le_one {X : ℝ≥0 → Ω → ℝ} (hX : IsFiltrationBrownianBridge 𝓕 P X)
    {t : ℝ≥0} (ht : t ≤ 1) :
    ∫ ω, (X t ω) ^ 2 ∂P = (t : ℝ) * (1 - (t : ℝ)) := by
  let s : I := ⟨(t : ℝ), t.coe_nonneg, ht⟩
  let β : I → Ω → ℝ := bridgeFuture X 0
  have hβ : IsBrownianBridgeReal β P := hX.isBrownianBridgeReal 0 (by norm_num)
  have hβeq : β s =ᵐ[P] X t := by
    filter_upwards [hX.zero] with ω h0
    have hcoe : unitInterval.toNNReal s = t := NNReal.coe_injective (by
      rw [unitInterval.coe_toNNReal])
    simp [β, s, bridgeFuture, hcoe, h0]
  have hmem : MemLp (β s) 2 P := (hβ.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hcovsub := covariance_eq_sub hmem hmem
  have hmean := hβ.integral_eval s
  have hcov : cov[β s, β s; P] = ∫ ω, (β s ω) ^ 2 ∂P := by
    rw [hcovsub, hmean, mul_zero, sub_zero]
    congr 1
    funext ω
    simp [Pi.mul_apply, sq]
  have hsqβ : ∫ ω, (β s ω) ^ 2 ∂P = (t : ℝ) * (1 - (t : ℝ)) := by
    rw [← hcov, hβ.covariance_eval s s]
    simp only [s]
    norm_num [min_self]
    ring
  rw [← hsqβ]
  exact integral_congr_ae (by
    filter_upwards [hβeq] with ω hω
    rw [← hω])

private lemma isFiniteMeasure_lebesgueNNReal_Ioc (a b : ℝ≥0) :
    IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc a b)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc a b]
  exact lt_of_le_of_lt tsub_le_self ENNReal.coe_lt_top

private lemma tailAverage_sq_le {v : ℝ≥0 → ℝ} {t : ℝ≥0} (ht : t < 1)
    (hv : MemLp v 2 (lebesgueNNReal.restrict (Set.Ioc 0 1))) :
    (tailAverage v t) ^ 2 ≤
      (1 - (t : ℝ))⁻¹ * ∫ s in Set.Ioc t 1, v s ^ 2 ∂lebesgueNNReal := by
  have hfin : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc t 1)) :=
    isFiniteMeasure_lebesgueNNReal_Ioc t 1
  have hsub : Set.Ioc t 1 ⊆ Set.Ioc (0 : ℝ≥0) 1 := fun x hx =>
    ⟨lt_of_le_of_lt zero_le hx.1, hx.2⟩
  have hv' : MemLp v 2 (lebesgueNNReal.restrict (Set.Ioc t 1)) :=
    hv.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hv'' : MemLp v (ENNReal.ofReal (2 : ℝ)) (lebesgueNNReal.restrict (Set.Ioc t 1)) := by
    simpa using hv'
  have h1 : MemLp (fun _ : ℝ≥0 ↦ (1 : ℝ)) (ENNReal.ofReal (2 : ℝ))
      (lebesgueNNReal.restrict (Set.Ioc t 1)) := by
    have h := memLp_const (1 : ℝ) (p := ENNReal.ofReal (2 : ℝ))
      (μ := lebesgueNNReal.restrict (Set.Ioc t 1))
    simpa using h
  have hCS := integral_mul_norm_le_Lp_mul_Lq
    (μ := lebesgueNNReal.restrict (Set.Ioc t 1))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hv'' h1
  have hA : (∫ x in Set.Ioc t 1, ‖v x‖ ^ (2 : ℝ) ∂lebesgueNNReal) =
      ∫ x in Set.Ioc t 1, v x ^ 2 ∂lebesgueNNReal := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have hB : (∫ _x in Set.Ioc t 1, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂lebesgueNNReal) = 1 - (t : ℝ) := by
    have hBt : ((1 : ℝ≥0∞) - (t : ℝ≥0∞)).toReal = 1 - (t : ℝ) := by
      rw [ENNReal.toReal_sub_of_le (by exact_mod_cast ht.le) (by simp)]
      simp
    have h1' : ((↑(1 : ℝ≥0) : ℝ≥0∞) - (t : ℝ≥0∞)) = (1 : ℝ≥0∞) - (t : ℝ≥0∞) := by
      norm_num
    rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
      Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc t 1, h1', hBt]
    norm_num
  have hle : ∫ x in Set.Ioc t 1, ‖v x‖ ∂lebesgueNNReal ≤
      √(∫ x in Set.Ioc t 1, v x ^ 2 ∂lebesgueNNReal) * √(1 - (t : ℝ)) := by
    have h := hCS
    rw [hA, hB] at h
    simpa [Real.sqrt_eq_rpow] using h
  have hInt : |∫ x in Set.Ioc t 1, v x ∂lebesgueNNReal| ≤
      √(∫ x in Set.Ioc t 1, v x ^ 2 ∂lebesgueNNReal) * √(1 - (t : ℝ)) := by
    calc
      |∫ x in Set.Ioc t 1, v x ∂lebesgueNNReal|
          ≤ ∫ x in Set.Ioc t 1, ‖v x‖ ∂lebesgueNNReal := by
            calc
              |∫ x in Set.Ioc t 1, v x ∂lebesgueNNReal|
                  = ‖∫ x in Set.Ioc t 1, v x ∂lebesgueNNReal‖ := by rw [Real.norm_eq_abs]
              _ ≤ ∫ x in Set.Ioc t 1, ‖v x‖ ∂lebesgueNNReal := norm_integral_le_integral_norm _
      _ ≤ _ := hle
  have hden : 0 < 1 - (t : ℝ) := sub_pos.mpr (by exact_mod_cast ht)
  unfold tailAverage
  rw [← sq_abs]
  have hnonneg : 0 ≤ ∫ x in Set.Ioc t 1, v x ^ 2 ∂lebesgueNNReal :=
    integral_nonneg fun x => sq_nonneg (v x)
  have hsq : |∫ x in Set.Ioc t 1, v x ∂lebesgueNNReal| ^ 2 ≤
      (√(∫ x in Set.Ioc t 1, v x ^ 2 ∂lebesgueNNReal) * √(1 - (t : ℝ))) ^ 2 := by
    nlinarith [abs_nonneg (∫ x in Set.Ioc t 1, v x ∂lebesgueNNReal),
      Real.sqrt_nonneg (∫ x in Set.Ioc t 1, v x ^ 2 ∂lebesgueNNReal),
      Real.sqrt_nonneg (1 - (t : ℝ)), hInt]
  have habs : |(1 - (t : ℝ))⁻¹ * ∫ x in Set.Ioc t 1, v x ∂lebesgueNNReal| =
      (1 - (t : ℝ))⁻¹ * |∫ x in Set.Ioc t 1, v x ∂lebesgueNNReal| := by
    rw [abs_mul, abs_inv, abs_of_pos hden]
  rw [habs]
  calc
    ((1 - (t : ℝ))⁻¹ * |∫ x in Set.Ioc t 1, v x ∂lebesgueNNReal|) ^ 2
        = ((1 - (t : ℝ))⁻¹) ^ 2 *
            |∫ x in Set.Ioc t 1, v x ∂lebesgueNNReal| ^ 2 := by ring
    _ ≤ ((1 - (t : ℝ))⁻¹) ^ 2 *
          (√(∫ x in Set.Ioc t 1, v x ^ 2 ∂lebesgueNNReal) * √(1 - (t : ℝ))) ^ 2 := by
        gcongr
    _ = ((1 - (t : ℝ))⁻¹) ^ 2 *
          (∫ x in Set.Ioc t 1, v x ^ 2 ∂lebesgueNNReal) * (1 - (t : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt hnonneg, Real.sq_sqrt hden.le]
        ring
    _ = (1 - (t : ℝ))⁻¹ * ∫ x in Set.Ioc t 1, v x ^ 2 ∂lebesgueNNReal := by
        field_simp [ne_of_gt hden]

end PathDensity
end Preliminaries

section Drift

/-! ### The primitive of the drift, before a time `T < 1` -/

private lemma intervalIntegrable_toNNReal {g : ℝ≥0 → ℝ} {b : ℝ≥0}
    (hg : IntegrableOn g (Set.Ioc 0 b) lebesgueNNReal) :
    IntervalIntegrable (fun x : ℝ ↦ g x.toNNReal) volume 0 b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le b.coe_nonneg, IntegrableOn, ← NNReal.coe_zero,
    ← map_lebesgueNNReal_restrict_Ioc, (show MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) from MeasurableEmbedding.subtype_coe measurableSet_Ici).integrable_map_iff]
  refine hg.congr (ae_of_all _ fun s ↦ ?_)
  simp

/-- The average `u s = (c - ∫_0^s v) / (1 - s)` is on `[0, 1)` a primitive of `(u - v) / (1 - s)`.
-/
private lemma average_sub_eq_integral {v : ℝ≥0 → ℝ} {c : ℝ} {t : ℝ≥0} (ht : t < 1)
    (hv : IntegrableOn v (Set.Ioc 0 t) lebesgueNNReal) :
    (1 - (t : ℝ))⁻¹ * (c - ∫ r in Set.Ioc 0 t, v r ∂lebesgueNNReal) - c =
      ∫ s in Set.Ioc 0 t, (1 - (s : ℝ))⁻¹ *
        ((1 - (s : ℝ))⁻¹ * (c - ∫ r in Set.Ioc 0 s, v r ∂lebesgueNNReal) - v s) ∂lebesgueNNReal := by
  have ht' : (t : ℝ) < 1 := by exact_mod_cast ht
  let f : ℝ → ℝ := fun x ↦ v x.toNNReal
  let F : ℝ → ℝ := fun x ↦ c - ∫ y in (0 : ℝ)..x, f y
  let g : ℝ → ℝ := fun x ↦ (1 - x)⁻¹
  have hfi : IntervalIntegrable f volume 0 t := intervalIntegrable_toNNReal hv
  have hF : AbsolutelyContinuousOnInterval F 0 t := by
    have h1 : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) 0 t :=
      ContDiffOn.absolutelyContinuousOnInterval contDiffOn_const
    exact h1.sub (hfi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hne : ∀ x ∈ Set.uIcc (0 : ℝ) t, 1 - x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le t.coe_nonneg] at hx
    exact sub_ne_zero.mpr (hx.2.trans_lt ht').ne'
  have hg : AbsolutelyContinuousOnInterval g 0 t :=
    ContDiffOn.absolutelyContinuousOnInterval ((contDiffOn_const.sub contDiffOn_id).inv hne)
  have hparts := hF.integral_deriv_mul_eq_sub hg
  have hgd : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt g ((1 - x)⁻¹ ^ 2) x := by
    intro x hx
    have hd := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).fun_inv (hne x hx)
    refine hd.congr_deriv ?_
    simp [inv_pow]
  have hFd : ∀ᵐ x : ℝ, x ∈ Set.uIcc (0 : ℝ) t → HasDerivAt F (-f x) x := by
    filter_upwards [hfi.ae_hasDerivAt_integral] with x hx hxI
    exact ((hasDerivAt_const x c).sub (hx hxI 0 (by simp))).congr_deriv (zero_sub _)
  have hcongr : ∫ x in (0 : ℝ)..t, deriv F x * g x + F x * deriv g x =
      ∫ x in (0 : ℝ)..t, (1 - (x.toNNReal : ℝ))⁻¹ * ((1 - (x.toNNReal : ℝ))⁻¹ *
        (c - ∫ r in Set.Ioc 0 x.toNNReal, v r ∂lebesgueNNReal) - v x.toNNReal) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hFd] with x hx hxI
    have hxI' := Set.uIoc_subset_uIcc hxI
    have hx0 : 0 ≤ x := by
      rw [Set.uIcc_of_le t.coe_nonneg] at hxI'
      exact hxI'.1
    rw [(hx hxI').deriv, (hgd x hxI').deriv, integral_Ioc_lebesgueNNReal, Real.coe_toNNReal x hx0]
    simp only [F, g, f]
    ring
  rw [integral_Ioc_lebesgueNNReal (b := t) (g := fun s ↦ (1 - (s : ℝ))⁻¹ *
        ((1 - (s : ℝ))⁻¹ * (c - ∫ r in Set.Ioc 0 s, v r ∂lebesgueNNReal) - v s)), ← hcongr, hparts,
    integral_Ioc_lebesgueNNReal]
  simp only [F, g, f, intervalIntegral.integral_same]
  ring

/-- The weight `1 / (1 - s)`, set to `0` after the time `T`. -/
private noncomputable def cutWeight (T s : ℝ≥0) : ℝ := if s ≤ T then (1 - (s : ℝ))⁻¹ else 0

private lemma measurable_cutWeight (T : ℝ≥0) : Measurable (cutWeight T) :=
  Measurable.ite measurableSet_Iic (measurable_const.sub NNReal.continuous_coe.measurable).inv measurable_const

private lemma abs_cutWeight_le {T : ℝ≥0} (hT : T < 1) (s : ℝ≥0) : |cutWeight T s| ≤ (1 - (T : ℝ))⁻¹ := by
  have hT' : (0 : ℝ) < 1 - T := sub_pos.mpr (by exact_mod_cast hT)
  unfold cutWeight
  split_ifs with h
  · have hs : (s : ℝ) ≤ T := by exact_mod_cast h
    rw [abs_of_nonneg (inv_nonneg.2 (by linarith))]
    exact inv_anti₀ hT' (by linarith)
  · rw [abs_zero]
    exact inv_nonneg.2 hT'.le

private lemma integrableOn_cutWeight_mul {T : ℝ≥0} (hT : T < 1) {f : ℝ≥0 → ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 1) lebesgueNNReal) (t : ℝ≥0) :
    IntegrableOn (fun s ↦ cutWeight T s * f s) (Set.Ioc 0 t) lebesgueNNReal := by
  have h1 : IntegrableOn (fun s ↦ cutWeight T s * f s) (Set.Ioc 0 1) lebesgueNNReal :=
    hf.bdd_mul (measurable_cutWeight T).aestronglyMeasurable
      (ae_of_all _ fun s ↦ by rw [Real.norm_eq_abs]; exact abs_cutWeight_le hT s)
  have h2 : IntegrableOn (fun s ↦ cutWeight T s * f s) (Set.Ioc 1 t) lebesgueNNReal := by
    have h0 : IntegrableOn (fun _ : ℝ≥0 ↦ (0 : ℝ)) (Set.Ioc 1 t) lebesgueNNReal := integrableOn_zero
    refine h0.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    have : ¬ s ≤ T := not_le.2 (hT.trans hs.1)
    simp [cutWeight, this]
  refine (h1.union h2).mono_set fun s hs ↦ ?_
  rcases le_or_gt s 1 with h | h
  · exact Or.inl ⟨hs.1, h⟩
  · exact Or.inr ⟨h, hs.2⟩

private lemma integral_cutWeight_mul (T : ℝ≥0) (f : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, cutWeight T s * f s ∂lebesgueNNReal =
      ∫ s in Set.Ioc 0 (min t T), (1 - (s : ℝ))⁻¹ * f s ∂lebesgueNNReal := by
  have h : (fun s ↦ cutWeight T s * f s) = (Set.Iic T).indicator fun s ↦ (1 - (s : ℝ))⁻¹ * f s := by
    funext s
    by_cases hs : s ≤ T <;> simp [cutWeight, hs]
  rw [h, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic]

/-- The properties of a path with a locally integrable density: continuity, locally finite
variation, integrability and integrals. -/
private lemma primitive_spec {a x : ℝ≥0 → ℝ} (ha : ∀ t, IntegrableOn a (Set.Ioc 0 t) lebesgueNNReal)
    (hx : ∀ t, x t = ∫ r in Set.Ioc 0 t, a r ∂lebesgueNNReal) :
    Continuous x ∧ LocallyBoundedVariationOn x Set.univ ∧
      ∀ (u : ℝ≥0 → ℝ) (t : ℝ≥0), IntegrableOn (fun s ↦ u s * a s) (Set.Ioc 0 t) lebesgueNNReal →
        ∫⁻ s in Set.Ioc 0 t, ‖u s‖ₑ ∂pathVariationMeasure x < ∞ ∧
          pathIntegral u x t = ∫ s in Set.Ioc 0 t, u s * a s ∂lebesgueNNReal := by
  have hx' : x = pathIntegral a (fun s : ℝ≥0 ↦ (s : ℝ)) :=
    funext fun s ↦ (hx s).trans (pathIntegral_coe_eq a s).symm
  have ha' : ∀ t, IntegrableOn a (Set.Ioc 0 t) (pathVariationMeasure (fun s : ℝ≥0 ↦ (s : ℝ))) := by
    simpa only [pathVariationMeasure_coe] using ha
  refine ⟨?_, ?_, fun u t hu ↦ ⟨?_, ?_⟩⟩
  · rw [hx']
    exact Kallenberg.Internal.StochasticCalculus.continuous_pathIntegral locallyBoundedVariationOn_coe
      NNReal.continuous_coe ha'
  · rw [hx']
    exact Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_pathIntegral locallyBoundedVariationOn_coe
      NNReal.continuous_coe.isRightContinuous ha'
  · rw [hx']
    have h := (Kallenberg.Internal.StochasticCalculus.integrableOn_pathVariationMeasure_pathIntegral_iff
      locallyBoundedVariationOn_coe NNReal.continuous_coe.isRightContinuous ha' u t).2
      (by simpa only [pathVariationMeasure_coe] using hu)
    exact h.2
  · rw [show x = fun s ↦ ∫ r in Set.Ioc 0 s, a r ∂lebesgueNNReal from funext hx]
    exact pathIntegral_density ha hu

end Drift

section Endpoint

/-! ### The endpoint estimate -/

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} {V X : ℝ≥0 → Ω → ℝ}

/-- The tails `∫_t^1 v²` tend to `0` as `t` increases to `1`. -/
private lemma tendsto_integral_sq_tail {v : ℝ≥0 → ℝ}
    (hv : MemLp v 2 (lebesgueNNReal.restrict (Set.Ioc 0 1))) :
    Tendsto (fun t ↦ ∫ s in Set.Ioc t 1, v s ^ 2 ∂lebesgueNNReal) (𝓝[<] 1) (𝓝 0) := by
  have hint : IntegrableOn (fun s ↦ v s ^ 2) (Set.Ioc 0 1) lebesgueNNReal := hv.integrable_sq
  have hfun : (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc t 1, v s ^ 2 ∂lebesgueNNReal) =
      fun t ↦ ∫ s in Set.Ioc 0 1, (Set.Ioi t).indicator (fun s ↦ v s ^ 2) s ∂lebesgueNNReal := by
    funext t
    rw [setIntegral_indicator measurableSet_Ioi]
    congr 2
    ext x
    simp only [Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Ioi]
    exact ⟨fun h ↦ ⟨⟨zero_le.trans_lt h.1, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, h.1.2⟩⟩
  rw [hfun, ← integral_zero ℝ≥0 ℝ (μ := lebesgueNNReal.restrict (Set.Ioc 0 1))]
  refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖v s ^ 2‖)
    (Eventually.of_forall fun t ↦ hint.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun s ↦ norm_indicator_le_norm_self _ s) hint.norm ?_
  have hne : ∀ᵐ s ∂(lebesgueNNReal.restrict (Set.Ioc 0 1)), s ≠ 1 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simpa using Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 1
  filter_upwards [hne, ae_restrict_mem measurableSet_Ioc] with s hs1 hs
  have hlt : s < 1 := lt_of_le_of_ne hs.2 hs1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hlt] with t ht
  rw [Set.indicator_of_notMem]
  exact not_lt.2 ht.1.le

/-- For the bridge `X` and `|U_t|² ≤ (1 - t)⁻¹ ∫_t^1 V²`, the product `X_t U_t` tends to `0` in
probability as `t` increases to `1`. Indeed `X_t² / (1 - t)` has expectation `t`, and `∫_t^1 V²`
tends to `0`. -/
private lemma tendstoInMeasure_bridge_mul (hX : IsFiltrationBrownianBridge 𝓕 P X)
    (hV : IsStronglyPredictable 𝓕 V) {U : ℝ≥0 → Ω → ℝ}
    (hLp : ∀ᵐ ω ∂P, MemLp (fun s ↦ V s ω) 2 (lebesgueNNReal.restrict (Set.Ioc 0 1)))
    (hU : ∀ᵐ ω ∂P, ∀ t < 1, U t ω ^ 2 ≤ (1 - (t : ℝ))⁻¹ * ∫ s in Set.Ioc t 1, V s ω ^ 2 ∂lebesgueNNReal) :
    TendstoInMeasure P (fun t ω ↦ X t ω * U t ω) (𝓝[<] 1) (fun _ ↦ 0) := by
  let S : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ s in Set.Ioc t 1, V s ω ^ 2 ∂lebesgueNNReal
  have huncurry : Measurable (Function.uncurry V) :=
    ProbabilityTheory.IsStronglyProgressive.measurable_uncurry hV.isStronglyProgressive
  have hSm : ∀ t, AEStronglyMeasurable (S t) P := fun t ↦
    (((huncurry.comp measurable_swap).pow_const 2).stronglyMeasurable.integral_prod_right'
      (ν := lebesgueNNReal.restrict (Set.Ioc t 1))).aestronglyMeasurable
  have hS : TendstoInMeasure P S (𝓝[<] 1) (fun _ ↦ 0) := by
    refine tendstoInMeasure_of_tendsto_ae_filter hSm ?_
    filter_upwards [hLp] with ω hω
    exact tendsto_integral_sq_tail hω
  rw [tendstoInMeasure_iff_measureReal_norm] at hS ⊢
  intro ε hε
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hM : (0 : ℝ) < 2 / δ := by positivity
  have hε' : 0 < ε ^ 2 / (2 / δ) := by positivity
  filter_upwards [(Metric.tendsto_nhds.1 (hS _ hε')) (δ / 2) (by positivity),
    Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ≥0) < 1)] with t htS ht
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht.1
  have ht1 : (0 : ℝ) < 1 - t := sub_pos.2 (by exact_mod_cast ht.2)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at htS ⊢
  -- the first factor
  have hsq : ∫ ω, X t ω ^ 2 ∂P = t * (1 - t) := integral_sq_bridge_of_le_one hX ht.2.le
  have hsqi : Integrable (fun ω ↦ X t ω ^ 2) P :=
    Integrable.of_integral_ne_zero (by rw [hsq]; positivity)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω ↦ (1 - (t : ℝ))⁻¹ * X t ω ^ 2)
    (ae_of_all _ fun ω ↦ mul_nonneg (inv_nonneg.2 ht1.le) (sq_nonneg _)) (hsqi.const_mul _) (2 / δ)
  rw [integral_const_mul, hsq] at hmarkov
  have hfirst : P.real {ω | 2 / δ ≤ (1 - (t : ℝ))⁻¹ * X t ω ^ 2} < δ / 2 := by
    have h1 : (1 - (t : ℝ))⁻¹ * (t * (1 - t)) = t := by field_simp
    have h2 : (t : ℝ) < 1 := by linarith
    rw [h1] at hmarkov
    have h3 : 2 / δ * P.real {ω | 2 / δ ≤ (1 - (t : ℝ))⁻¹ * X t ω ^ 2} < 2 / δ * (δ / 2) := by
      rw [show 2 / δ * (δ / 2) = 1 by field_simp]
      linarith
    exact lt_of_mul_lt_mul_left h3 hM.le
  -- the inclusion of the events
  have hincl : P.real {ω | ε ≤ ‖X t ω * U t ω - 0‖} ≤
      P.real ({ω | 2 / δ ≤ (1 - (t : ℝ))⁻¹ * X t ω ^ 2} ∪ {ω | ε ^ 2 / (2 / δ) ≤ ‖S t ω - 0‖}) := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hU] with ω hω hmem
    have hUω := hω t ht.2
    change ε ≤ ‖X t ω * U t ω - 0‖ at hmem
    change 2 / δ ≤ (1 - (t : ℝ))⁻¹ * X t ω ^ 2 ∨ ε ^ 2 / (2 / δ) ≤ ‖S t ω - 0‖
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hSnn : 0 ≤ S t ω := integral_nonneg fun s ↦ sq_nonneg _
    rw [sub_zero, Real.norm_eq_abs] at hmem h2
    rw [abs_of_nonneg hSnn, lt_div_iff₀ hM] at h2
    have h3 : ε ^ 2 ≤ (X t ω * U t ω) ^ 2 := by
      rw [← sq_abs (X t ω * U t ω)]
      exact pow_le_pow_left₀ hε.le hmem 2
    have h4 : (X t ω * U t ω) ^ 2 ≤ ((1 - (t : ℝ))⁻¹ * X t ω ^ 2) * S t ω := by
      calc (X t ω * U t ω) ^ 2 = X t ω ^ 2 * U t ω ^ 2 := by ring
        _ ≤ X t ω ^ 2 * ((1 - (t : ℝ))⁻¹ * S t ω) := mul_le_mul_of_nonneg_left hUω (sq_nonneg _)
        _ = _ := by ring
    have h5 := mul_le_mul_of_nonneg_right h1.le hSnn
    linarith
  have hunion := measureReal_union_le (μ := P) {ω | 2 / δ ≤ (1 - (t : ℝ))⁻¹ * X t ω ^ 2}
    {ω | ε ^ 2 / (2 / δ) ≤ ‖S t ω - 0‖}
  linarith

/-- Adding a process that tends to `0` in probability does not change the limit in probability. -/
private lemma tendstoInMeasure_add_of_tendsto_zero {ι : Type*} {l : Filter ι} {f g : ι → Ω → ℝ} {ξ : Ω → ℝ}
    (hf : TendstoInMeasure P f l ξ) (hg : TendstoInMeasure P g l (fun _ ↦ 0)) :
    TendstoInMeasure P (fun i ω ↦ f i ω + g i ω) l ξ := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hf hg ⊢
  intro ε hε
  have hsum := (hf (ε / 2) (by positivity)).add (hg (ε / 2) (by positivity))
  rw [add_zero] at hsum
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_) hsum
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω hω
  change ε ≤ ‖f i ω + g i ω - ξ ω‖ at hω
  change ε / 2 ≤ ‖f i ω - ξ ω‖ ∨ ε / 2 ≤ ‖g i ω - 0‖
  by_contra hcon
  push Not at hcon
  have h := norm_add_le (f i ω - ξ ω) (g i ω - 0)
  rw [show f i ω - ξ ω + (g i ω - 0) = f i ω + g i ω - ξ ω by ring] at h
  linarith [hcon.1, hcon.2]

end Endpoint

section Identity

/-! ### The integral before the time `1` -/

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [𝓕.IsRightContinuous] in
/-- An adapted process whose paths have almost surely a locally integrable density is its own
canonical decomposition. -/
private lemma decomposition_of_primitive {D a : ℝ≥0 → Ω → ℝ} (hD : Adapted 𝓕 D)
    (ha : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 t) lebesgueNNReal)
    (hDa : ∀ᵐ ω ∂P, ∀ t, D t ω = ∫ s in Set.Ioc 0 t, a s ω ∂lebesgueNNReal) :
    IsContinuousSemimartingaleDecomposition 𝓕 P D (fun _ _ ↦ 0) D where
  adapted := hD
  isContinuousLocalMartingale :=
    (Kallenberg.Internal.StochasticCalculus.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ 0) measurable_const).1
  adapted_variation := hD
  continuous_variation := by
    filter_upwards [ha, hDa] with ω h1 h2 using (primitive_spec h1 h2).1
  zero_variation := by
    filter_upwards [hDa] with ω h
    simp [h 0]
  hasLocallyFiniteVariation := by
    filter_upwards [ha, hDa] with ω h1 h2 using (primitive_spec h1 h2).2.1
  indistinguishable := .of_forall fun _ _ ↦ (zero_add _).symm

/-- The identity `∫_0^t V dX = J_t + X_t V̄_t` for `t ≤ T`, where `T < 1` and `J = ∫ (V - V̄) dB`.
It follows from the integration by parts of `X V̄` and the formulas `dA = -X / (1 - s) ds` and
`dV̄ = (V̄ - V) / (1 - s) ds`. -/
private lemma isSemimartingaleIntegral_stopped (h𝓕 : 𝓕.IsCompleteFor P) {X B A V J : ℝ≥0 → Ω → ℝ} {m' : Ω → ℝ}
    (hdec : IsContinuousSemimartingaleDecomposition 𝓕 P X B A) (hXc : ∀ ω, Continuous fun t ↦ X t ω)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hA : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, A t ω = -∫ s in Set.Ioc 0 (min t 1), X s ω / (1 - (s : ℝ)) ∂lebesgueNNReal)
    (hV : IsStronglyPredictable 𝓕 V) (hm' : StronglyMeasurable[𝓕 0] m')
    (hLp : ∀ᵐ ω ∂P, MemLp (fun s ↦ V s ω) 2 (lebesgueNNReal.restrict (Set.Ioc 0 1)))
    (hLpW : ∀ᵐ ω ∂P, MemLp (fun s ↦ V s ω - tailAverageVersion V m' s ω) 2
      (lebesgueNNReal.restrict (Set.Ioc 0 1)))
    (hWB : IsMartingaleIntegrand 𝓕 P B (fun s ω ↦ V s ω - tailAverageVersion V m' s ω))
    (hJ : IsSemimartingaleIntegral 𝓕 P B (fun s ω ↦ V s ω - tailAverageVersion V m' s ω) J)
    {T : ℝ≥0} (hT : T < 1) :
    IsSemimartingaleIntegral 𝓕 P (stoppedProcess X (fun _ ↦ (T : WithTop ℝ≥0))) V
      (stoppedProcess (fun t ω ↦ J t ω + X t ω * tailAverageVersion V m' t ω) (fun _ ↦ (T : WithTop ℝ≥0))) := by
  let U : ℝ≥0 → Ω → ℝ := tailAverageVersion V m'
  let W : ℝ≥0 → Ω → ℝ := fun s ω ↦ V s ω - U s ω
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ (T : WithTop ℝ≥0)
  let X' : ℝ≥0 → Ω → ℝ := stoppedProcess X τ
  let B' : ℝ≥0 → Ω → ℝ := stoppedProcess B τ
  let A' : ℝ≥0 → Ω → ℝ := stoppedProcess A τ
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ U (min t T) ω - m' ω
  have hfin : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)) :=
    isFiniteMeasure_lebesgueNNReal_Ioc 0 1
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_const 𝓕 T
  have hU : IsStronglyProgressive 𝓕 U := isStronglyProgressive_tailAverageVersion (V := V) hV hm'
  have hW : IsStronglyProgressive 𝓕 W := hWB.isStronglyProgressive
  have hdec' : IsContinuousSemimartingaleDecomposition 𝓕 P X' B' A' :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hdec hτ
  have hB' : IsContinuousLocalMartingale 𝓕 P B' := hdec'.isContinuousLocalMartingale
  have hX'c : ∀ ω, Continuous fun t ↦ X' t ω := fun ω ↦
    Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess (hXc ω) τ
  have hX'prog : IsStronglyProgressive 𝓕 X' :=
    Kallenberg.Internal.StochasticCalculus.isStronglyProgressive_of_isRightContinuous hdec'.adapted.stronglyAdapted
      fun ω ↦ (hX'c ω).isRightContinuous
  -- integrability of the paths on `(0, 1]`
  have hWi : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ W s ω) (Set.Ioc 0 1) lebesgueNNReal := by
    filter_upwards [hLpW] with ω hω using hω.integrable (by norm_num)
  have hVi : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 1) lebesgueNNReal := by
    filter_upwards [hLp] with ω hω using hω.integrable (by norm_num)
  have hXi : ∀ ω, IntegrableOn (fun s ↦ X s ω) (Set.Ioc 0 1) lebesgueNNReal := by
    intro ω
    obtain ⟨C, hC⟩ := Kallenberg.Internal.StochasticCalculus.exists_abs_le_of_continuous (hXc ω) 1
    refine Integrable.of_bound (hXc ω).aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hC s hs.2
  have hXWi : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ X s ω * W s ω) (Set.Ioc 0 1) lebesgueNNReal := by
    filter_upwards [hWi] with ω hω
    obtain ⟨C, hC⟩ := Kallenberg.Internal.StochasticCalculus.exists_abs_le_of_continuous (hXc ω) 1
    refine Integrable.bdd_mul (c := C) hω (hXc ω).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hC s hs.2
  -- the densities of `A'` and `D`
  have hA'd : ∀ᵐ ω ∂P, ∀ t, A' t ω = ∫ s in Set.Ioc 0 t, cutWeight T s * -X s ω ∂lebesgueNNReal := by
    filter_upwards [hA] with ω hω t
    rw [integral_cutWeight_mul, show A' t ω = A (min t T) ω from stoppedProcess_const_apply A T t ω, hω,
      min_eq_left ((min_le_right t T).trans hT.le), ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [div_eq_mul_inv]
    ring
  have hA'i : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ cutWeight T s * -X s ω) (Set.Ioc 0 t) lebesgueNNReal :=
    ae_of_all _ fun ω ↦ integrableOn_cutWeight_mul hT (hXi ω).neg
  have hDd : ∀ᵐ ω ∂P, ∀ t, D t ω = ∫ s in Set.Ioc 0 t, cutWeight T s * -W s ω ∂lebesgueNNReal := by
    filter_upwards [hVi] with ω hω t
    have hlt : min t T < 1 := (min_le_right t T).trans_lt hT
    have h := average_sub_eq_integral (c := m' ω) hlt (hω.mono_set (Set.Ioc_subset_Ioc_right hlt.le))
    rw [integral_cutWeight_mul]
    have hUval : ∀ s : ℝ≥0, s < 1 → U s ω =
        (1 - (s : ℝ))⁻¹ * (m' ω - ∫ r in Set.Ioc 0 s, V r ω ∂lebesgueNNReal) := fun s hs ↦ by
      simp only [U, tailAverageVersion, hs, ite_true]
    change U (min t T) ω - m' ω = _
    rw [hUval _ hlt, h]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    simp only [W]
    rw [hUval s (hs.2.trans_lt hlt)]
    ring
  have hDi : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ cutWeight T s * -W s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hWi] with ω hω using integrableOn_cutWeight_mul hT hω.neg
  have hX's : ∀ (s : ℝ≥0) (ω : Ω), X' s ω * (cutWeight T s * -W s ω) = cutWeight T s * -(X s ω * W s ω) := by
    intro s ω
    by_cases hs : s ≤ T
    · rw [show X' s ω = X (min s T) ω from stoppedProcess_const_apply X T s ω, min_eq_left hs]
      ring
    · simp [cutWeight, hs]
  have hWA'i : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ W s ω * (cutWeight T s * -X s ω)) (Set.Ioc 0 t)
      lebesgueNNReal := by
    filter_upwards [hXWi] with ω hω t
    refine (integrableOn_cutWeight_mul hT hω.neg t).congr (ae_of_all _ fun s ↦ ?_)
    simp only [Pi.neg_apply]
    ring
  have hXDi : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ X' s ω * (cutWeight T s * -W s ω)) (Set.Ioc 0 t)
      lebesgueNNReal := by
    filter_upwards [hXWi] with ω hω t
    refine (integrableOn_cutWeight_mul hT hω.neg t).congr (ae_of_all _ fun s ↦ ?_)
    simp only [Pi.neg_apply]
    rw [hX's]
  -- the decomposition of `D`
  have hDad : Adapted 𝓕 D := fun t ↦
    ((hU.stronglyAdapted (min t T)).measurable.mono (𝓕.mono (min_le_left t T)) le_rfl).sub
      (hm'.measurable.mono (𝓕.mono zero_le) le_rfl)
  have hDdec : IsContinuousSemimartingaleDecomposition 𝓕 P D (fun _ _ ↦ 0) D :=
    decomposition_of_primitive hDad hDi hDd
  -- the integral of `V - V̄`
  have hWA' : IsVariationIntegrand 𝓕 P A' W := by
    refine ⟨hW, ?_⟩
    filter_upwards [hA'd, hA'i, hWA'i] with ω h1 h2 h3 t
    exact ((primitive_spec h2 h1).2.2 _ t (h3 t)).1
  have hWsm : IsSemimartingaleIntegrand 𝓕 P B W := by
    refine ⟨B, _, isContinuousSemimartingaleDecomposition_self hdec.isContinuousLocalMartingale, hWB, hW, ae_of_all _ fun ω t ↦ ?_⟩
    change ∫⁻ s in Set.Ioc 0 t, ‖W s ω‖ₑ ∂pathVariationMeasure (fun _ ↦ (0 : ℝ)) < ∞
    rw [Kallenberg.Internal.StochasticCalculus.pathVariationMeasure_const]
    simp
  have hstop := (Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_stoppedProcess h𝓕 hWsm hJ hτ).1
  have hWB' : IsMartingaleIntegrand 𝓕 P B' W :=
    ((Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegrand_iff h𝓕 (isContinuousSemimartingaleDecomposition_self hB')
      (Kallenberg.Internal.StochasticCalculus.isCovariation_covariation h𝓕 hB' hB').1 hW).1.1 hstop.1).1
  have hJ' : IsStochasticIntegral 𝓕 P B' W (stoppedProcess J τ) :=
    ((Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_special_cases h𝓕).1 B' hB' hWB').1 hstop.2
  have hI₁ : IsSemimartingaleIntegral 𝓕 P X' W
      (fun t ω ↦ stoppedProcess J τ t ω + finiteVariationIntegral W A' t ω) :=
    (Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_iff h𝓕 hdec' hJ' hWA').1
  -- integration by parts
  have hX'D : IsVariationIntegrand 𝓕 P D X' := by
    refine ⟨hX'prog, ?_⟩
    filter_upwards [hDd, hDi, hXDi] with ω h1 h2 h3 t
    exact ((primitive_spec h2 h1).2.2 _ t (h3 t)).1
  have hI₂ : IsSemimartingaleIntegral 𝓕 P D X' (finiteVariationIntegral X' D) :=
    ((Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_special_cases h𝓕).2 D hDdec hX'D).2
      (Indistinguishable.refl P _)
  obtain ⟨R, hR⟩ := (Kallenberg.Internal.StochasticCalculus.exists_isSemimartingaleIntegral_of_continuous h𝓕
    ⟨B', A', hdec'⟩ hDad).2 hDdec.continuous_variation
  have hcov : IsSemimartingaleCovariation 𝓕 P X' D (fun _ _ ↦ 0) := by
    refine ⟨B', A', fun _ _ ↦ 0, D, hdec', hDdec, ae_of_all _ fun _ ↦ continuous_const, ae_of_all _ fun _ ↦ rfl,
      Kallenberg.Internal.StochasticCalculus.hasLocallyFiniteVariation_zero, ?_⟩
    simpa using hDdec.isContinuousLocalMartingale.toIsLocalMartingale
  have hparts := (Kallenberg.Internal.StochasticCalculus.integration_by_parts h𝓕 hI₂ hR hcov).1
  -- the integral of the initial value of `V̄`
  let S : StepProcess 𝓕 :=
    { length := 1
      time := fun k _ ↦ if k = 0 then ((0 : ℝ≥0) : WithTop ℝ≥0) else ⊤
      coeff := fun _ ↦ m'
      isStoppingTime := fun k ↦ by
        by_cases hk : k = 0
        · simpa only [hk, ite_true] using isStoppingTime_const 𝓕 (0 : ℝ≥0)
        · intro t
          simp [hk]
      mono := fun ω k l hkl ↦ by
        by_cases hl : l = 0
        · have hk : k = 0 := le_antisymm (hl ▸ hkl) (Fin.zero_le k)
          simp [hk, hl]
        · simp [hl]
      measurable_coeff := fun k ↦ by
        have hk : k = 0 := Subsingleton.elim _ _
        subst hk
        have h := Kallenberg.Internal.StochasticCalculus.ambientSpace_isStoppingTime_const (𝓕 := 𝓕) (0 : ℝ≥0)
        exact (h ▸ hm'.measurable : Measurable[(isStoppingTime_const 𝓕 (0 : ℝ≥0)).ambientSpace] m') }
  have hI₃ : IsSemimartingaleIntegral 𝓕 P X' S.toProcess (S.integral X') :=
    (Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_stepProcess h𝓕 ⟨B', A', hdec'⟩ S).2
  have hSproc : ∀ (s : ℝ≥0) (ω : Ω), 0 < s → S.toProcess s ω = m' ω := by
    intro s ω hs
    have h : ((0 : ℝ≥0) : WithTop ℝ≥0) < (s : WithTop ℝ≥0) := WithTop.coe_lt_coe.2 hs
    simp only [StepProcess.toProcess]
    refine (Fin.sum_univ_one _).trans (Set.indicator_of_mem ?_ _)
    exact ⟨h, le_top⟩
  have hSint : ∀ (t : ℝ≥0) (ω : Ω), S.integral X' t ω = m' ω * (X' t ω - X' 0 ω) := by
    intro t ω
    have h1 : stoppedProcess X' (fun _ ↦ (⊤ : WithTop ℝ≥0)) t ω = X' t ω := by
      simp only [stoppedProcess, Kallenberg.Internal.StochasticCalculus.untopA_min_top]
    have h2 : stoppedProcess X' (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) t ω = X' 0 ω := by
      rw [stoppedProcess_const_apply, min_eq_right zero_le]
    rw [← h1, ← h2]
    simp only [StepProcess.integral]
    exact Fin.sum_univ_one _
  -- the sum
  have hsum := Kallenberg.Internal.StochasticCalculus.IsSemimartingaleIntegral.linear_integrand h𝓕
    (Kallenberg.Internal.StochasticCalculus.IsSemimartingaleIntegral.linear_integrand h𝓕 hI₁ hR 1 1) hI₃ 1 1
  have hsupp := Kallenberg.Internal.StochasticCalculus.ae_mem_Ioc_of_integratorMeasure_stoppedProcess h𝓕
    hdec.isContinuousLocalMartingale hdec.continuous_variation hdec.hasLocallyFiniteVariation hτ
  have hsumV : IsSemimartingaleIntegral 𝓕 P X' V _ :=
    Kallenberg.Internal.StochasticCalculus.IsSemimartingaleIntegral.congr_ae h𝓕 hdec' hsum (by
      filter_upwards [hsupp] with ω hω
      filter_upwards [hω] with s hs
      have hsT : s ≤ T := WithTop.coe_le_coe.1 hs.2
      rw [hSproc s ω hs.1]
      simp only [W, D, min_eq_left hsT]
      ring)
  refine Kallenberg.Internal.StochasticCalculus.IsSemimartingaleIntegral.congr h𝓕 hsumV (Indistinguishable.refl P _) ?_
  filter_upwards [hparts, hX0, hA'd, hA'i, hWA'i, hDd, hDi, hXDi] with ω hp h0 h1 h2 h3 h4 h5 h6 t
  have hX'0 : X' 0 ω = 0 := by
    rw [show X' 0 ω = X (min 0 T) ω from stoppedProcess_const_apply X T 0 ω, min_eq_left zero_le, h0]
  have hcancel : finiteVariationIntegral W A' t ω = finiteVariationIntegral X' D t ω := by
    unfold finiteVariationIntegral
    rw [((primitive_spec h2 h1).2.2 _ t (h3 t)).2, ((primitive_spec h5 h4).2.2 _ t (h6 t)).2]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [hX's]
    ring
  have hpt := hp t
  rw [hX'0, zero_mul, zero_add, add_zero] at hpt
  rw [hSint, hX'0, sub_zero, hcancel,
    show stoppedProcess J τ t ω = J (min t T) ω from stoppedProcess_const_apply J T t ω, stoppedProcess_const_apply]
  have hXt : X' t ω = X (min t T) ω := stoppedProcess_const_apply X T t ω
  rw [← hXt]
  have hDt : D t ω = U (min t T) ω - m' ω := rfl
  change _ = J (min t T) ω + X' t ω * U (min t T) ω
  rw [hDt] at hpt
  linear_combination -hpt

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The times `1 - 1 / (n + 2)` announce the time `1`. -/
private lemma isAnnouncedBy_one : IsAnnouncedBy 𝓕 P (fun _ : Ω ↦ ((1 : ℝ≥0) : WithTop ℝ≥0))
    (fun n _ ↦ ((1 - ((n : ℝ≥0) + 2)⁻¹ : ℝ≥0) : WithTop ℝ≥0)) where
  isStoppingTime n := isStoppingTime_const 𝓕 _
  mono := ae_of_all _ fun _ n k hnk ↦ by
    refine WithTop.coe_le_coe.2 (tsub_le_tsub_left ?_ 1)
    exact inv_anti₀ (by positivity) (by gcongr)
  tendsto := ae_of_all _ fun _ ↦ by
    have h : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) + 2)⁻¹) atTop (𝓝 0) := by
      rw [← NNReal.tendsto_coe]
      have h0 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
      refine h0.congr fun n ↦ ?_
      simp only [Function.comp_apply]
      push_cast
      rfl
    have hc : Tendsto (fun _ : ℕ ↦ (1 : ℝ≥0)) atTop (𝓝 1) := tendsto_const_nhds
    have h' : Tendsto (fun n : ℕ ↦ (1 : ℝ≥0) - ((n : ℝ≥0) + 2)⁻¹) atTop (𝓝 1) := by
      have h1 := hc.sub h
      rwa [tsub_zero] at h1
    exact (WithTop.continuous_coe.tendsto 1).comp h'
  lt := ae_of_all _ fun _ _ n ↦
    WithTop.coe_lt_coe.2 (tsub_lt_self zero_lt_one (by positivity))

/-- [kallenberg2021], Lemma 19.10 (i): let `X` be an `𝓕`-Brownian bridge with martingale component
`B`, and `V` a predictable process such that `E (∫_0^1 V² | 𝓕 0) < ∞` almost surely and `∫_0^1 V` is
`𝓕 0`-measurable, up to a null set. Then the integral of `V - V̄` with respect to `B` exists, and
its value at time `1` is the improper integral `∫_0^1 V dX`. -/
theorem exists_isImproperIntegral_of_isFiltrationBrownianBridge (h𝓕 : 𝓕.IsCompleteFor P) {X B A V : ℝ≥0 → Ω → ℝ}
    (hX : IsFiltrationBrownianBridge 𝓕 P X) (hdec : IsContinuousSemimartingaleDecomposition 𝓕 P X B A)
    (hV : IsStronglyPredictable 𝓕 V)
    (hV2 : ∀ᵐ ω ∂P, P⁻[fun ω ↦ ∫⁻ s in Set.Ioc 0 1, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal | 𝓕 0] ω < ∞)
    (hV0 : AEStronglyMeasurable[𝓕 0] (fun ω ↦ ∫ s in Set.Ioc 0 1, V s ω ∂lebesgueNNReal) P) :
    ∃ J : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P B (fun s ω ↦ V s ω - tailAverage (fun r ↦ V r ω) s) J ∧
      IsImproperIntegral 𝓕 P 1 X V (J 1) := by
  obtain ⟨m', hm', hm'eq⟩ := hV0
  have hm'ae : ∀ᵐ ω ∂P, m' ω = ∫ s in Set.Ioc 0 1, V s ω ∂lebesgueNNReal := hm'eq.symm
  have hE : ∀ᵐ ω ∂P, squareEnergy V ω < ∞ := ae_squareEnergy_lt_top hV hV2
  have hLp := ae_memLp_V_of_squareEnergy_lt_top hV hE
  have hver := tailAverage_version_eq_tailAverage_of_ae hV hm'ae hE
  -- the canonical decomposition of the bridge
  obtain ⟨B₀, A₀, hdec₀, hA₀, hBB₀, -, -⟩ :=
    exists_isContinuousSemimartingaleDecomposition_of_isFiltrationBrownianBridge h𝓕 hX
  obtain ⟨hBind, hAind⟩ :=
    Kallenberg.Internal.StochasticCalculus.isContinuousSemimartingaleDecomposition_unique h𝓕 hdec₀ hdec
  have hBB : IsCovariation 𝓕 P B B (fun t _ ↦ ((min t 1 : ℝ≥0) : ℝ)) :=
    Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hBB₀ hBind hBind (Indistinguishable.refl P _)
  -- a version of `X` with continuous paths
  obtain ⟨Z, -, hZc, hXZ⟩ := Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable h𝓕
    hdec.adapted.stronglyAdapted
    (Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingaleDecomposition.continuous hdec)
  have hdecZ : IsContinuousSemimartingaleDecomposition 𝓕 P Z B A :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingaleDecomposition.congr h𝓕 hdec hXZ
      (Indistinguishable.refl P _) (Indistinguishable.refl P _)
  have hZ0 : ∀ᵐ ω ∂P, Z 0 ω = 0 := by
    filter_upwards [hXZ, hX.zero] with ω h1 h2
    rw [← h1, h2]
  have hAZ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      A t ω = -∫ s in Set.Ioc 0 (min t 1), Z s ω / (1 - (s : ℝ)) ∂lebesgueNNReal := by
    filter_upwards [hA₀, hAind, hXZ] with ω h1 h2 h3 t
    rw [← h2 t, h1.2 t]
    simp only [h3]
  have hLpW : ∀ᵐ ω ∂P, MemLp (fun s ↦ V s ω - tailAverageVersion V m' s ω) 2
      (lebesgueNNReal.restrict (Set.Ioc 0 1)) := by
    filter_upwards [ae_memLp_sub_tailAverage hV hE, hver] with ω h1 h2
    refine (memLp_congr_ae (ae_of_all _ fun s ↦ ?_)).1 h1
    simp only [h2, tailAverageVersion]
  obtain ⟨J, hJ, hJ', hWB⟩ := exists_isSemimartingaleIntegral_tailAverageDiff h𝓕 hV hm'ae hm' hV2
    hdec.isContinuousLocalMartingale hBB
  refine ⟨J, hJ, fun t ω ↦ J t ω + X t ω * tailAverageVersion V m' t ω, ⟨_, isAnnouncedBy_one, fun n ↦ ?_⟩, ?_⟩
  · have hT : (1 : ℝ≥0) - ((n : ℝ≥0) + 2)⁻¹ < 1 := tsub_lt_self zero_lt_one (by positivity)
    refine Kallenberg.Internal.StochasticCalculus.IsSemimartingaleIntegral.congr h𝓕
      (isSemimartingaleIntegral_stopped h𝓕 hdecZ hZc hZ0 hAZ hV hm' hLp hLpW hWB hJ' hT)
      (Kallenberg.Internal.StochasticCalculus.indistinguishable_stoppedProcess hXZ.symm _)
      (Kallenberg.Internal.StochasticCalculus.indistinguishable_stoppedProcess ?_ _)
    filter_upwards [hXZ] with ω h t
    rw [h t]
  · obtain ⟨M, C, hJdec⟩ :=
      (Kallenberg.Internal.StochasticCalculus.IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hJ).2
    refine tendstoInMeasure_add_of_tendsto_zero
      (tendstoInMeasure_nhdsLT_of_continuous
        (fun t ↦ ((hJdec.adapted t).mono (𝓕.le t) le_rfl).aestronglyMeasurable)
        (Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingaleDecomposition.continuous hJdec))
      (tendstoInMeasure_bridge_mul hX hV hLp ?_)
    filter_upwards [hLp, hver] with ω h1 h2 t ht
    have h := tailAverage_sq_le ht h1
    rwa [h2 t] at h

/-- [kallenberg2021], Lemma 19.10 (i), when `V` is moreover integrable with respect to `X` on
`[0, 1]`: then `∫_0^1 V dX = ∫_0^1 (V - V̄) dB` almost surely, for the ordinary integrals. -/
theorem ae_eq_of_isSemimartingaleIntegral_of_isFiltrationBrownianBridge (h𝓕 : 𝓕.IsCompleteFor P) {X B A V Y J : ℝ≥0 → Ω → ℝ}
    (hX : IsFiltrationBrownianBridge 𝓕 P X) (hdec : IsContinuousSemimartingaleDecomposition 𝓕 P X B A)
    (hV : IsStronglyPredictable 𝓕 V)
    (hV2 : ∀ᵐ ω ∂P, P⁻[fun ω ↦ ∫⁻ s in Set.Ioc 0 1, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal | 𝓕 0] ω < ∞)
    (hV0 : AEStronglyMeasurable[𝓕 0] (fun ω ↦ ∫ s in Set.Ioc 0 1, V s ω ∂lebesgueNNReal) P)
    (hY : IsSemimartingaleIntegral 𝓕 P X V Y)
    (hJ : IsSemimartingaleIntegral 𝓕 P B (fun s ω ↦ V s ω - tailAverage (fun r ↦ V r ω) s) J) : Y 1 =ᵐ[P] J 1 := by
  obtain ⟨J', hJ', himp⟩ := exists_isImproperIntegral_of_isFiltrationBrownianBridge h𝓕 hX hdec hV hV2 hV0
  obtain ⟨huniq, hordinary⟩ := (isTerminalIntegral_unique_and_isImproperIntegral_unique h𝓕).2 1 X V zero_lt_one
  exact (huniq _ _ (hordinary Y hY) himp).trans
    ((Kallenberg.Internal.StochasticCalculus.isSemimartingaleIntegral_unique h𝓕 hJ' hJ).ae_eq_eval 1)

end Identity

end Kallenberg.Internal.BrownianCalculus
