/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.RegularAdditiveVersions
public import Kallenberg.Internal.LocalTime.PathMeasureCalculus
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Mathlib.Order.Interval.Set.Union

/-! # Auxiliary results: The Revuz measure as an integral, for a translation family

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.RevuzMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- Two indistinguishable additive functionals have the same Revuz measure. -/
theorem revuzMeasure_congr {E Ω : Type*} [MeasurableSpace E] [MeasurableSpace Ω]
    {μ : Measure E} {Q : Kernel E Ω} {X : ℝ≥0 → Ω → E} {A B : ℝ≥0 → Ω → ℝ}
    (h : ∀ x, Indistinguishable (Q x) A B) :
    revuzMeasure μ Q X A = revuzMeasure μ Q X B := by
  simp only [revuzMeasure]
  congr 1
  funext x
  refine Measure.bind_congr_right ?_
  filter_upwards [h x] with ω hω
  simp only [hω]

/-- For a measurable monotone process, the restricted path measure mapped to the state space by
evaluating the path is measurable in the path variable. -/
private theorem measurable_restrict_map_pathMeasure_eval {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {R : ℝ≥0 → ContinuousPath E → ℝ}
    (hRmeas : ∀ t, Measurable (R t))
    (hRmono : ∀ ω, Monotone fun t ↦ R t ω) :
    Measurable fun ω : ContinuousPath E ↦
      ((pathMeasure fun t ↦ R t ω).restrict (Set.Iic 1)).map (fun t : ℝ≥0 ↦ ω.1 t) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have heval : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ p.2.1 p.1 :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω : ContinuousPath E ↦ ω.2) measurable_continuousPath_eval
  have hφ : Measurable fun p : ℝ≥0 × ContinuousPath E ↦
      B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.1 p.1) :=
    (measurable_const.indicator hB).comp heval
  have hset : MeasurableSet {p : ℝ≥0 × ContinuousPath E | p.1 ∈ Set.Iic (1 : ℝ≥0)} :=
    measurableSet_Iic.preimage measurable_fst
  have hcoeff : Measurable fun p : ℝ≥0 × ContinuousPath E ↦
      (Set.Iic (1 : ℝ≥0)).indicator
        (fun t : ℝ≥0 ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.2.1 t)) p.1 := by
    classical
    convert hφ.indicator hset using 1
    ext p
    simp [Set.indicator, Set.mem_Iic]
  have hmeas : Measurable fun ω : ContinuousPath E ↦
      ∫⁻ t : ℝ≥0, (Set.Iic (1 : ℝ≥0)).indicator
        (fun t : ℝ≥0 ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t)) t
        ∂pathMeasure (fun t ↦ R t ω) :=
    measurable_lintegral_pathMeasure hRmono hRmeas hcoeff
  have hEq (ω : ContinuousPath E) :
      (((pathMeasure fun t ↦ R t ω).restrict (Set.Iic 1)).map (fun t : ℝ≥0 ↦ ω.1 t)) B =
        ∫⁻ t : ℝ≥0, (Set.Iic (1 : ℝ≥0)).indicator
          (fun t : ℝ≥0 ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t)) t
          ∂pathMeasure (fun t ↦ R t ω) := by
    have hpre : MeasurableSet ((fun t : ℝ≥0 ↦ ω.1 t) ⁻¹' B) := ω.2.measurable hB
    rw [Measure.map_apply ω.2.measurable hB, Measure.restrict_apply hpre]
    rw [← lintegral_indicator_one (hpre.inter measurableSet_Iic)]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Iic (1 : ℝ≥0) <;>
      by_cases hb : ω.1 t ∈ B <;> simp [Set.indicator, ht, hb]
  convert hmeas using 1
  funext ω
  exact hEq ω

/-- For a measurable monotone process, the integral against the path measure restricted to a
measurable set of times is measurable in the path variable. -/
private theorem measurable_lintegral_pathMeasure_restrict_eval {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {R : ℝ≥0 → ContinuousPath E → ℝ}
    (hRmeas : ∀ t, Measurable (R t))
    (hRmono : ∀ ω, Monotone fun t ↦ R t ω)
    {g : E → ℝ≥0∞} (hg : Measurable g) {S : Set ℝ≥0} (hS : MeasurableSet S) :
    Measurable fun ω : ContinuousPath E ↦
      ∫⁻ t in S, g (ω.1 t) ∂pathMeasure (fun t ↦ R t ω) := by
  classical
  have heval : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ p.2.1 p.1 :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω : ContinuousPath E ↦ ω.2) measurable_continuousPath_eval
  have hφ : Measurable fun p : ℝ≥0 × ContinuousPath E ↦ g (p.2.1 p.1) :=
    hg.comp heval
  have hset : MeasurableSet {p : ℝ≥0 × ContinuousPath E | p.1 ∈ S} :=
    hS.preimage measurable_fst
  have hcoeff : Measurable fun p : ℝ≥0 × ContinuousPath E ↦
      S.indicator (fun t : ℝ≥0 ↦ g (p.2.1 t)) p.1 := by
    convert hφ.indicator hset using 1
    ext p
    simp [Set.indicator]
  have hmeas : Measurable fun ω : ContinuousPath E ↦
      ∫⁻ t : ℝ≥0, S.indicator (fun t : ℝ≥0 ↦ g (ω.1 t)) t
        ∂pathMeasure (fun t ↦ R t ω) :=
    measurable_lintegral_pathMeasure hRmono hRmeas hcoeff
  have hEq : (fun ω : ContinuousPath E ↦
        ∫⁻ t in S, g (ω.1 t) ∂pathMeasure (fun t ↦ R t ω)) =
      fun ω ↦ ∫⁻ t : ℝ≥0, S.indicator (fun t : ℝ≥0 ↦ g (ω.1 t)) t
        ∂pathMeasure (fun t ↦ R t ω) := by
    funext ω
    exact (lintegral_indicator hS (fun t : ℝ≥0 ↦ g (ω.1 t))).symm
  rwa [hEq]

/-- The interval `(0, 1]` is the union of the `n` consecutive intervals `(k / n, (k + 1) / n]`. -/
private theorem ioc_one_eq_biUnion_ioc_div (n : ℕ) (hn : 1 ≤ n) :
    (Set.Ioc (0 : ℝ≥0) 1) =
      ⋃ k ∈ Finset.range n,
        Set.Ioc ((k : ℝ≥0) / (n : ℝ≥0)) (((k : ℝ≥0) + 1) / (n : ℝ≥0)) := by
  have hnpos : (0 : ℝ≥0) < (n : ℝ≥0) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hsub := Ioc_subset_biUnion_Ioc n (fun k : ℕ ↦ (k : ℝ≥0) / (n : ℝ≥0))
  have hsub' : Set.Ioc (0 : ℝ≥0) 1 ⊆
      ⋃ k ∈ Finset.range n,
        Set.Ioc ((k : ℝ≥0) / (n : ℝ≥0)) (((k : ℝ≥0) + 1) / (n : ℝ≥0)) := by
    simpa [div_self hnpos.ne'] using hsub
  refine Set.Subset.antisymm hsub' ?_
  intro t ht
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_Ioc] at ht ⊢
  rcases ht with ⟨k, hk, hlow, hup⟩
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg k) zero_le) hlow
  · have hcast : ((k : ℝ≥0) + 1) = ((k + 1 : ℕ) : ℝ≥0) := by simp
    rw [hcast] at hup
    have hle : ((k + 1 : ℕ) : ℝ≥0) / (n : ℝ≥0) ≤ 1 := by
      rw [div_le_one₀ hnpos]
      exact_mod_cast Nat.succ_le_of_lt hk
    exact hup.trans hle

/-- The intervals `(k / n, (k + 1) / n]` for `k < n` are pairwise disjoint. -/
private theorem pairwiseDisjoint_ioc_div (n : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range n))
      (fun k : ℕ ↦ Set.Ioc ((k : ℝ≥0) / (n : ℝ≥0)) (((k : ℝ≥0) + 1) / (n : ℝ≥0))) := by
  intro k1 hk1 k2 hk2 hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · change Disjoint _ _
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rw [Set.mem_Ioc] at ht1 ht2
    have hle : ((k1 : ℝ≥0) + 1) / (n : ℝ≥0) ≤ (k2 : ℝ≥0) / (n : ℝ≥0) := by
      apply div_le_div_of_nonneg_right ?_ zero_le
      exact_mod_cast Nat.succ_le_of_lt hlt
    exact lt_irrefl _ (ht2.1.trans_le (ht1.2.trans hle))
  · change Disjoint _ _
    rw [Set.disjoint_left]
    intro t ht1 ht2
    rw [Set.mem_Ioc] at ht1 ht2
    have hle : ((k2 : ℝ≥0) + 1) / (n : ℝ≥0) ≤ (k1 : ℝ≥0) / (n : ℝ≥0) := by
      apply div_le_div_of_nonneg_right ?_ zero_le
      exact_mod_cast Nat.succ_le_of_lt hgt
    exact lt_irrefl _ (ht1.1.trans_le (ht2.2.trans hle))

/-- A measurable regular version of a continuous additive functional of a family of laws on path
space. -/
private theorem exists_regular_version_of_continuousPathAdditiveFunctional {E : Type*}
    [TopologicalSpace E] [MeasurableSpace E]
    {Q : Kernel E (ContinuousPath E)} {A : ℝ≥0 → ContinuousPath E → ℝ}
    (hA : IsContinuousPathAdditiveFunctional Q A) :
    ∃ R : ℝ≥0 → ContinuousPath E → ℝ,
      (∀ t, Measurable (R t)) ∧
      (∀ ω, R 0 ω = 0 ∧ Monotone (fun t ↦ R t ω) ∧ Continuous fun t ↦ R t ω) ∧
      (∀ ω, A 0 ω = 0 → Monotone (fun t ↦ A t ω) → Continuous (fun t ↦ A t ω) →
        ∀ t, R t ω = A t ω) ∧
      (∀ x, Indistinguishable (Q x) A R) := by
  have hAmeas : ∀ t : ℝ≥0, Measurable (A t) := by
    intro t
    exact (hA.adapted t).mono ((Filtration.pathRightCont Continuous).le t) le_rfl
  obtain ⟨R, hRmeas, hRreg, hRA⟩ := exists_measurable_regular_version hAmeas
  refine ⟨R, hRmeas, hRreg, hRA, fun x => ?_⟩
  filter_upwards [hA.ae_zero x, hA.ae_monotone x, hA.ae_continuous x] with ω h0 hm hc
  intro t
  exact (hRA ω h0 hm hc t).symm

/-- The integral of the Revuz measure of a measurable monotone process is the double integral of the
occupation measure over `(0, 1]`. -/
private theorem lintegral_revuzMeasure_of_regular {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Q : Kernel E (ContinuousPath E)} {μ : Measure E}
    {R : ℝ≥0 → ContinuousPath E → ℝ}
    (hRmeas : ∀ t, Measurable (R t))
    (hRmono : ∀ ω, Monotone fun t ↦ R t ω)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂revuzMeasure μ Q (fun t ω ↦ ω.1 t) R =
      ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t)
        ∂pathMeasure (fun t ↦ R t ω) ∂Q x ∂μ := by
  have hK : Measurable fun ω : ContinuousPath E ↦
      ((pathMeasure fun t ↦ R t ω).restrict (Set.Iic 1)).map (fun t : ℝ≥0 ↦ ω.1 t) :=
    measurable_restrict_map_pathMeasure_eval hRmeas hRmono
  have hbind : Measurable fun x : E ↦
      (Q x).bind (fun ω : ContinuousPath E ↦
        ((pathMeasure fun t ↦ R t ω).restrict (Set.Iic 1)).map (fun t : ℝ≥0 ↦ ω.1 t)) :=
    (Measure.measurable_bind' hK).comp Q.measurable
  rw [revuzMeasure]
  change ∫⁻ y, g y ∂(μ.bind fun x : E ↦
      (Q x).bind (fun ω : ContinuousPath E ↦
        ((pathMeasure fun t ↦ R t ω).restrict (Set.Iic 1)).map (fun t : ℝ≥0 ↦ ω.1 t))) = _
  rw [Measure.lintegral_bind hbind.aemeasurable hg.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [Measure.lintegral_bind hK.aemeasurable hg.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  rw [lintegral_map hg ω.2.measurable]

/-- For a translation family of laws on continuous paths, the integral of a measurable nonnegative
function against the Revuz measure equals the double integral against the occupation measure on
`(0, 1]`. -/
theorem lintegral_revuzMeasure_of_isTranslationFamily {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Q : Kernel E (ContinuousPath E)} (hQ : IsTranslationFamily Q) {μ : Measure E}
    {A : ℝ≥0 → ContinuousPath E → ℝ} (hA : IsContinuousPathAdditiveFunctional Q A)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂revuzMeasure μ Q (fun t ω ↦ ω.1 t) A =
      ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t)
        ∂pathMeasure (fun t ↦ A t ω) ∂Q x ∂μ := by
  have _ : IsMarkovKernel Q := hQ.isMarkovKernel
  obtain ⟨R, hRmeas, hRreg, _, hAR⟩ :=
    exists_regular_version_of_continuousPathAdditiveFunctional hA
  have hRmono : ∀ ω, Monotone fun t ↦ R t ω := fun ω ↦ (hRreg ω).2.1
  calc
    ∫⁻ y, g y ∂revuzMeasure μ Q (fun t ω ↦ ω.1 t) A
        = ∫⁻ y, g y ∂revuzMeasure μ Q (fun t ω ↦ ω.1 t) R := by
            rw [revuzMeasure_congr hAR]
    _ = ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t)
          ∂pathMeasure (fun t ↦ R t ω) ∂Q x ∂μ :=
            lintegral_revuzMeasure_of_regular hRmeas hRmono hg
    _ = ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t)
          ∂pathMeasure (fun t ↦ A t ω) ∂Q x ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          refine lintegral_congr_ae ?_
          filter_upwards [hAR x] with ω hω
          have hpath : (fun t : ℝ≥0 ↦ R t ω) = fun t ↦ A t ω :=
            funext fun t ↦ (hω t).symm
          rw [hpath]

/-- The local time integral of a continuous additive functional is measurable in the starting state.
-/
theorem measurable_lintegral_kernel_pathMeasure {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Q : Kernel E (ContinuousPath E)}
    {A : ℝ≥0 → ContinuousPath E → ℝ} (hA : IsContinuousPathAdditiveFunctional Q A)
    {g : E → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun x : E ↦
      ∫⁻ ω : ContinuousPath E, ∫⁻ t in Set.Iic 1, g (ω.1 t)
        ∂pathMeasure (fun t ↦ A t ω) ∂Q x := by
  obtain ⟨R, hRmeas, hRreg, _, hAR⟩ :=
    exists_regular_version_of_continuousPathAdditiveFunctional hA
  have hRmono : ∀ ω, Monotone fun t ↦ R t ω := fun ω ↦ (hRreg ω).2.1
  have hFR : Measurable fun ω : ContinuousPath E ↦
      ∫⁻ t in Set.Iic 1, g (ω.1 t) ∂pathMeasure (fun t ↦ R t ω) :=
    measurable_lintegral_pathMeasure_restrict_eval hRmeas hRmono hg measurableSet_Iic
  have hmeasR : Measurable fun x : E ↦
      ∫⁻ ω : ContinuousPath E, ∫⁻ t in Set.Iic 1, g (ω.1 t)
        ∂pathMeasure (fun t ↦ R t ω) ∂Q x :=
    hFR.lintegral_kernel
  have heq : (fun x : E ↦
        ∫⁻ ω : ContinuousPath E, ∫⁻ t in Set.Iic 1, g (ω.1 t)
          ∂pathMeasure (fun t ↦ A t ω) ∂Q x) =
      fun x : E ↦
        ∫⁻ ω : ContinuousPath E, ∫⁻ t in Set.Iic 1, g (ω.1 t)
          ∂pathMeasure (fun t ↦ R t ω) ∂Q x := by
    funext x
    refine lintegral_congr_ae ?_
    filter_upwards [hAR x] with ω hω
    have hpath : (fun t : ℝ≥0 ↦ A t ω) = fun t ↦ R t ω := funext hω
    rw [hpath]
  rw [heq]
  exact hmeasR

/-- Scaling formula for the Revuz measure: cutting `(0, 1]` into `n` equal pieces and using
translation invariance of `μ`, the integral is `n` times the integral over `(0, 1 / n]`. -/
theorem lintegral_scaled {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Q : Kernel E (ContinuousPath E)} (hQ : IsTranslationFamily Q) {μ : Measure E}
    {A : ℝ≥0 → ContinuousPath E → ℝ} (hA : IsContinuousPathAdditiveFunctional Q A)
    {g : E → ℝ≥0∞} (hg : Measurable g)
    (hμfin : SFinite μ) (hμinv : μ.IsAddRightInvariant)
    (n : ℕ) (hn : 1 ≤ n) :
    ∫⁻ y, g y ∂revuzMeasure μ Q (fun t ω ↦ ω.1 t) A =
      (n : ℝ≥0∞) * ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Ioc 0 (1 / (n : ℝ≥0)), g (ω.1 t)
        ∂pathMeasure (fun t ↦ A t ω) ∂Q x ∂μ := by
  have hμfin' : SFinite μ := hμfin
  have hμinv' : μ.IsAddRightInvariant := hμinv
  obtain ⟨R, hRmeas, hRreg, hRpt, hAR⟩ :=
    exists_regular_version_of_continuousPathAdditiveFunctional hA
  have hRmono : ∀ ω, Monotone fun t ↦ R t ω := fun ω ↦ (hRreg ω).2.1
  have hRcont : ∀ ω, Continuous fun t ↦ R t ω := fun ω ↦ (hRreg ω).2.2
  rw [lintegral_revuzMeasure_of_isTranslationFamily hQ hA hg]
  have hIic_AR : (∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t)
        ∂pathMeasure (fun t ↦ A t ω) ∂Q x ∂μ) =
      ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t)
        ∂pathMeasure (fun t ↦ R t ω) ∂Q x ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    refine lintegral_congr_ae ?_
    filter_upwards [hAR x] with ω hω
    have hpath : (fun t : ℝ≥0 ↦ A t ω) = fun t ↦ R t ω := funext hω
    rw [hpath]
  have hIoc_AR : (∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Ioc 0 (1 / (n : ℝ≥0)), g (ω.1 t)
        ∂pathMeasure (fun t ↦ A t ω) ∂Q x ∂μ) =
      ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Ioc 0 (1 / (n : ℝ≥0)), g (ω.1 t)
        ∂pathMeasure (fun t ↦ R t ω) ∂Q x ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    refine lintegral_congr_ae ?_
    filter_upwards [hAR x] with ω hω
    have hpath : (fun t : ℝ≥0 ↦ A t ω) = fun t ↦ R t ω := funext hω
    rw [hpath]
  rw [hIic_AR, hIoc_AR]
  let piece : ℕ → ContinuousPath E → ℝ≥0∞ := fun k ω ↦
    ∫⁻ t in Set.Ioc ((k : ℝ≥0) / (n : ℝ≥0)) (((k : ℝ≥0) + 1) / (n : ℝ≥0)),
      g (ω.1 t) ∂pathMeasure (fun t ↦ R t ω)
  let ξR : ContinuousPath E → ℝ≥0∞ := fun ω ↦
    ∫⁻ t in Set.Ioc (0 : ℝ≥0) (1 / (n : ℝ≥0)), g (ω.1 t)
      ∂pathMeasure (fun t ↦ R t ω)
  have hpiece_meas : ∀ k : ℕ, Measurable (piece k) := fun k ↦
    measurable_lintegral_pathMeasure_restrict_eval hRmeas hRmono hg measurableSet_Ioc
  have hξR : Measurable ξR :=
    measurable_lintegral_pathMeasure_restrict_eval hRmeas hRmono hg measurableSet_Ioc
  have hpath_zero : ∀ ω : ContinuousPath E,
      pathMeasure (fun t ↦ R t ω) {0} = 0 := fun ω ↦
    Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero (hRmono ω)
      (hRcont ω).isRightContinuous
  have hIic_to_Ioc : ∀ ω : ContinuousPath E,
      ∫⁻ t in Set.Iic 1, g (ω.1 t) ∂pathMeasure (fun t ↦ R t ω) =
        ∫⁻ t in Set.Ioc 0 1, g (ω.1 t) ∂pathMeasure (fun t ↦ R t ω) := by
    intro ω
    have hIic_eq : Set.Iic (1 : ℝ≥0) = Set.Ioc 0 1 ∪ {0} := by
      ext t
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc, Set.mem_singleton_iff]
      constructor
      · intro ht
        by_cases h : t = 0
        · exact Or.inr h
        · exact Or.inl ⟨lt_of_le_of_ne zero_le (Ne.symm h), ht⟩
      · rintro (⟨_, ht⟩ | rfl)
        · exact ht
        · simp
    have hnot : (0 : ℝ≥0) ∉ Set.Ioc 0 1 := by
      rintro ⟨h, _⟩
      exact (lt_irrefl (0 : ℝ≥0)) h
    rw [hIic_eq, lintegral_union (measurableSet_singleton (0 : ℝ≥0))
      (Set.disjoint_singleton_right.mpr hnot)]
    rw [lintegral_singleton, hpath_zero ω, mul_zero, add_zero]
  have hsplit : ∀ ω : ContinuousPath E,
      ∫⁻ t in Set.Ioc 0 1, g (ω.1 t) ∂pathMeasure (fun t ↦ R t ω) =
        ∑ k ∈ Finset.range n, piece k ω := by
    intro ω
    rw [ioc_one_eq_biUnion_ioc_div n hn]
    exact lintegral_biUnion_finset (pairwiseDisjoint_ioc_div n)
      (fun k hk ↦ measurableSet_Ioc) (fun t ↦ g (ω.1 t))
  have hpiece_shift : ∀ k : ℕ,
      ∫⁻ x, ∫⁻ ω, piece k ω ∂Q x ∂μ =
        ∫⁻ x, ∫⁻ ω, ξR (ω.shift ((k : ℝ≥0) / (n : ℝ≥0))) ∂Q x ∂μ := by
    intro k
    let s : ℝ≥0 := (k : ℝ≥0) / (n : ℝ≥0)
    refine lintegral_congr fun x ↦ ?_
    refine lintegral_congr_ae ?_
    filter_upwards [hA.ae_zero x, hA.ae_monotone x, hA.ae_continuous x,
      hAR x, regular_shift hA x s] with ω h0 hm hc hωAR hshift
    have hslt : (s : WithTop ℝ≥0) < ⊤ := WithTop.coe_lt_top s
    have hsreg := (hshift hslt).1
    have hsadd := (hshift hslt).2
    have hRω : ∀ t : ℝ≥0, R t ω = A t ω := fun t ↦ (hωAR t).symm
    have hRshift : ∀ u : ℝ≥0, R (s + u) ω - R s ω = R u (ω.shift s) := by
      intro u
      rw [hRω (s + u), hRω s, ← hsadd u]
      exact (hRpt (ω.shift s) hsreg.1 hsreg.2.1 hsreg.2.2 u).symm
    have hweight : ∀ u : ℝ≥0, g (ω.1 (s + u)) = g ((ω.shift s).1 u) := by
      intro u
      congr 1
      change ω.1 (s + u) = ω.1 (u + s)
      rw [add_comm]
    have hs_add : s + 1 / (n : ℝ≥0) = ((k : ℝ≥0) + 1) / (n : ℝ≥0) := by
      dsimp only [s]
      rw [add_div]
    dsimp only [piece, ξR]
    change (∫⁻ t in Set.Ioc s (((k : ℝ≥0) + 1) / (n : ℝ≥0)), g (ω.1 t)
        ∂pathMeasure (fun t ↦ R t ω)) =
      ∫⁻ t in Set.Ioc 0 (1 / (n : ℝ≥0)), g ((ω.shift s).1 t)
        ∂pathMeasure (fun t ↦ R t (ω.shift s))
    rw [← hs_add]
    trans ∫⁻ u in Set.Ioc 0 (1 / (n : ℝ≥0)), g (ω.1 (s + u))
        ∂pathMeasure (fun u ↦ R (s + u) ω - R s ω)
    · exact (lintegral_pathMeasure_shift_Ioc (hRmono ω) (hRcont ω) s (1 / (n : ℝ≥0))
        (hg.comp ω.2.measurable)).symm
    · have hpath : (fun u : ℝ≥0 ↦ R (s + u) ω - R s ω) = fun u ↦ R u (ω.shift s) :=
        funext hRshift
      rw [hpath]
      refine lintegral_congr fun u ↦ ?_
      rw [hweight u]
  have hIic_R_eq_sum :
      ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t)
          ∂pathMeasure (fun t ↦ R t ω) ∂Q x ∂μ =
        ∫⁻ x, ∫⁻ ω, (∑ k ∈ Finset.range n, piece k ω) ∂Q x ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    refine lintegral_congr fun ω ↦ ?_
    exact (hIic_to_Ioc ω).trans (hsplit ω)
  have hsum_eq :
      ∫⁻ x, ∫⁻ ω, (∑ k ∈ Finset.range n, piece k ω) ∂Q x ∂μ =
        ∑ k ∈ Finset.range n, ∫⁻ x, ∫⁻ ω, piece k ω ∂Q x ∂μ := by
    have hinner : ∀ x : E,
        ∫⁻ ω, (∑ k ∈ Finset.range n, piece k ω) ∂Q x =
          ∑ k ∈ Finset.range n, ∫⁻ ω, piece k ω ∂Q x := by
      intro x
      exact lintegral_finsetSum _ (fun k hk ↦ hpiece_meas k)
    calc
      ∫⁻ x, ∫⁻ ω, (∑ k ∈ Finset.range n, piece k ω) ∂Q x ∂μ
          = ∫⁻ x, (∑ k ∈ Finset.range n, ∫⁻ ω, piece k ω ∂Q x) ∂μ := by
              exact lintegral_congr hinner
      _ = ∑ k ∈ Finset.range n, ∫⁻ x, ∫⁻ ω, piece k ω ∂Q x ∂μ := by
              exact lintegral_finsetSum _ (fun k hk ↦ (hpiece_meas k).lintegral_kernel)
  have hsum_common :
      (∑ k ∈ Finset.range n, ∫⁻ x, ∫⁻ ω, piece k ω ∂Q x ∂μ) =
        ∑ k ∈ Finset.range n, ∫⁻ x, ∫⁻ ω, ξR ω ∂Q x ∂μ := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hpiece_shift k]
    exact hQ.lintegral_lintegral_shift μ ((k : ℝ≥0) / (n : ℝ≥0)) hξR
  have hsum_const :
      (∑ k ∈ Finset.range n, ∫⁻ x, ∫⁻ ω, ξR ω ∂Q x ∂μ) =
        (n : ℝ≥0∞) * ∫⁻ x, ∫⁻ ω, ξR ω ∂Q x ∂μ := by
    rw [Finset.sum_const, Finset.card_range]
    simp [nsmul_eq_mul]
  calc
    ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t)
        ∂pathMeasure (fun t ↦ R t ω) ∂Q x ∂μ
        = ∫⁻ x, ∫⁻ ω, (∑ k ∈ Finset.range n, piece k ω) ∂Q x ∂μ := hIic_R_eq_sum
    _ = ∑ k ∈ Finset.range n, ∫⁻ x, ∫⁻ ω, piece k ω ∂Q x ∂μ := hsum_eq
    _ = ∑ k ∈ Finset.range n, ∫⁻ x, ∫⁻ ω, ξR ω ∂Q x ∂μ := hsum_common
    _ = (n : ℝ≥0∞) * ∫⁻ x, ∫⁻ ω, ξR ω ∂Q x ∂μ := hsum_const

/-- [kallenberg2021], before Lemma 29.20: the Revuz measure as an integral, for a translation family
of Brownian motion. -/
theorem lintegral_revuzMeasure {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hA : IsContinuousPathAdditiveFunctional Q A)
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, g y ∂revuzMeasure volume Q (fun t ω ↦ ω.1 t) A =
      ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t) ∂pathMeasure (fun t ↦ A t ω) ∂Q x := by
  exact lintegral_revuzMeasure_of_isTranslationFamily (isTranslationFamily_of_isBrownianFamily hQ) hA hg

end Kallenberg.Internal.LocalTime
