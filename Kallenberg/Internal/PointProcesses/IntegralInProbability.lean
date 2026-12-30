/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.PoissonIntegral
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.ProbabilityIntegralChecks

/-! # IntegralInProbability

Basic facts about integration in probability for Poisson integrals: elementary approximations,
almost sure integrability, tightness of elementary integral laws, and truncation in a localized
sequence. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Complex

namespace Kallenberg.Internal.PointProcesses

private lemma ae_lintegral_lt_top_iff_lintegral_min_lt_top {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} {ξ : Ω → Measure S}
    {μ : Measure S} (hξ : IsPoissonProcess ξ μ P) {F : S → ℝ≥0} (hF : Measurable F) :
    (∀ᵐ ω ∂P, ∫⁻ s, F s ∂ξ ω < ∞) ↔
      ∫⁻ s, ENNReal.ofReal (min (F s : ℝ) 1) ∂μ < ∞ := by
  simpa only [ENNReal.ofReal_min, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_one] using
    ae_lintegral_lt_top_iff_of_isPoissonProcess hξ hF.coe_nnreal_ennreal fun s ↦ ENNReal.coe_ne_top

/-- If `u` is an elementary approximation of an integrable function `f`, then the integrals of `u n`
tend to the integral of `f`. -/
lemma tendsto_integral_of_isElementaryApprox_of_integrable {S : Type*}
    [MeasurableSpace S] [Bornology S] {ν : Measure S} {f : S → ℝ} {u : ℕ → S → ℝ}
    (hf : Integrable f ν) (hu : IsElementaryApprox f u) :
    Tendsto (fun n ↦ ∫ s, u n s ∂ν) atTop (𝓝 (∫ s, f s ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (fun s ↦ |f s|)
  · exact fun n ↦ (hu.isElementaryAbsLE n).measurable.aestronglyMeasurable
  · simpa only [Real.norm_eq_abs] using hf.norm
  · exact fun n ↦ Filter.Eventually.of_forall fun s ↦ by
      simpa only [Real.norm_eq_abs] using (hu.isElementaryAbsLE n).abs_le_abs s
  · exact Filter.Eventually.of_forall hu.tendsto

/-- A measurable function that is almost surely integrable with respect to a Poisson process has its
elementary integrals converging in probability to its integral. -/
lemma hasIntegralInProbability_of_ae_integrable {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω}
    {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    (hξ : IsPoissonProcess ξ μ P) {f : S → ℝ} (hf : Measurable f)
    (hint : ∀ᵐ ω ∂P, Integrable f (ξ ω)) :
    HasIntegralInProbability ξ (fun _ ↦ 0) f (fun ω ↦ ∫ s, f s ∂ξ ω) P := by
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_of_isPoissonProcess hξ
  have hξb := ae_isBoundedlyFinite_of_isPoissonProcess hξ
  have h0b : ∀ᵐ ω ∂P, ((0 : Measure S)).IsBoundedlyFinite := by
    filter_upwards [] with ω
    exact ⟨fun B _ ↦ by simp⟩
  obtain ⟨u, hu, -⟩ := exists_isElementaryApprox hf (isElementaryAbsLE_zero f)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ elementaryIntegral ξ (fun _ ↦ 0) (u n) ω)
      atTop (𝓝 (∫ s, f s ∂ξ ω)) := by
    filter_upwards [hint] with ω hω
    simpa [elementaryIntegral] using tendsto_integral_of_isElementaryApprox_of_integrable hω hu
  refine ⟨hf, aemeasurable_of_tendsto_metrizable_ae atTop (fun n ↦
    (aemeasurable_elementaryIntegral hξ.measurable measurable_const hξb h0b
      (hu.isElementaryAbsLE n)).1) hlim, fun v hv ↦ ?_⟩
  apply tendstoInMeasure_of_tendsto_ae (fun n ↦
    (aemeasurable_elementaryIntegral hξ.measurable measurable_const hξb h0b
      (hv.isElementaryAbsLE n)).1.aestronglyMeasurable)
  filter_upwards [hint] with ω hω
  simpa [elementaryIntegral] using tendsto_integral_of_isElementaryApprox_of_integrable hω hv

/-- A measurable real function whose absolute value has finite integral of its nonnegative part is
integrable. -/
lemma integrable_of_lintegral_toNNReal_abs_lt_top {S : Type*} [MeasurableSpace S]
    {ν : Measure S} {f : S → ℝ} (hf : Measurable f)
    (h : ∫⁻ s, (Real.toNNReal |f s| : ℝ≥0∞) ∂ν < ∞) : Integrable f ν := by
  refine ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_norm f).2 ?_⟩
  simpa only [Real.norm_eq_abs, ENNReal.ofReal] using h

/-- A measurable function is almost surely integrable with respect to a Poisson process if and only
if the intensity integral of `min |f| 1` is finite. -/
lemma ae_integrable_iff_lintegral_min_abs_lt_top {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S}
    (hξ : IsPoissonProcess ξ μ P) {f : S → ℝ} (hf : Measurable f) :
    (∀ᵐ ω ∂P, Integrable f (ξ ω)) ↔ ∫⁻ s, ENNReal.ofReal (min |f s| 1) ∂μ < ∞ := by
  have hfa : Measurable (fun s ↦ |f s|) := by simpa only [Real.norm_eq_abs] using hf.norm
  have hF : Measurable (fun s ↦ Real.toNNReal |f s|) := hfa.real_toNNReal
  have hcrit := ae_lintegral_lt_top_iff_lintegral_min_lt_top hξ hF
  simp only [Real.coe_toNNReal _ (abs_nonneg _)] at hcrit
  rw [← hcrit]
  apply Filter.eventually_congr
  filter_upwards [] with ω
  constructor
  · intro h
    have hn := (hasFiniteIntegral_iff_norm f).1 h.hasFiniteIntegral
    simpa only [Real.norm_eq_abs, ENNReal.ofReal] using hn
  · exact integrable_of_lintegral_toNNReal_abs_lt_top hf

/-- For an almost everywhere measurable real random variable and any positive `ε`, there is `M` such
that `P {|X| > M} ≤ ε`. -/
lemma exists_abs_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ M : ℝ, P {ω | M < |X ω|} ≤ ε := by
  have ht : IsTightMeasureSet {P.map X} := isTightMeasureSet_singleton
  obtain ⟨K, hK, htail⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht) ε hε
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨M, ?_⟩
  calc
    P {ω | M < |X ω|} ≤ P (X ⁻¹' Kᶜ) := by
      apply measure_mono
      intro ω hω hKω
      have hle := hM hKω
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hle
      exact (not_le_of_gt hω) hle
    _ = (P.map X) Kᶜ := (Measure.map_apply_of_aemeasurable hX hK.isClosed.measurableSet.compl).symm
    _ ≤ ε := htail _ (by simp)

private lemma abs_integral_le_of_bound_of_support_subset {S : Type*} [MeasurableSpace S]
    [Bornology S] {ν : Measure S} (hν : ν.IsBoundedlyFinite) {g : S → ℝ}
    (_hg : Measurable g) {C : ℝ} (hC : ∀ s, |g s| ≤ C) {B : Set S}
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hsupp : Function.support g ⊆ B) :
    |∫ s, g s ∂ν| ≤ C * ν.real B := by
  have hfin : ν B ≠ ∞ := (hν.measure_lt_top_of_isBounded hBb).ne
  let _ : IsFiniteMeasure (ν.restrict B) := isFiniteMeasure_restrict.2 hfin
  have heq : (∫ s, g s ∂ν) = ∫ s, g s ∂ν.restrict B := by
    rw [← integral_indicator hB, Set.indicator_eq_self.2 hsupp]
  rw [heq, ← Real.norm_eq_abs]
  calc
    ‖∫ s, g s ∂ν.restrict B‖ ≤ C * (ν.restrict B).real Set.univ := by
      apply norm_integral_le_of_norm_le_const
      exact Filter.Eventually.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hC s
    _ = C * ν.real B := by simp [measureReal_def]

/-- The truncation set of `f` at level `n`, namely `LocalizedSpace.seq S n` intersected with
`{|f| ≤ n}`. -/
noncomputable def truncSet {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    (f : S → ℝ) (n : ℕ) : Set S :=
  LocalizedSpace.seq S n ∩ {s | |f s| ≤ (n : ℝ)}

private noncomputable def truncReplace {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    (f : S → ℝ) (v : ℕ → S → ℝ) (n : ℕ) (g : S → ℝ) : S → ℝ :=
  g + (truncSet f n).indicator (v n - g)

/-- The truncation set of a measurable function is measurable. -/
lemma measurableSet_truncSet {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {f : S → ℝ} (hf : Measurable f) (n : ℕ) : MeasurableSet (truncSet f n) := by
  have hfa : Measurable (fun s ↦ |f s|) := by simpa only [Real.norm_eq_abs] using hf.norm
  exact (LocalizedSpace.measurableSet_seq n).inter (measurableSet_le hfa measurable_const)

private lemma truncReplace_eq_of_mem {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {f g : S → ℝ} {v : ℕ → S → ℝ} {n : ℕ} {s : S} (hs : s ∈ truncSet f n) :
    truncReplace f v n g s = v n s := by
  simp only [truncReplace, Set.indicator_of_mem hs, Pi.add_apply, Pi.sub_apply]
  abel

private lemma truncReplace_eq_of_notMem {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {f g : S → ℝ} {v : ℕ → S → ℝ} {n : ℕ} {s : S} (hs : s ∉ truncSet f n) :
    truncReplace f v n g s = g s := by
  simp [truncReplace, Set.indicator_of_notMem hs]

private lemma isElementaryAbsLE_truncReplace {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {f g : S → ℝ} {v : ℕ → S → ℝ} {n : ℕ} (hf : Measurable f)
    (hg : IsElementaryAbsLE f g) (hv : IsElementaryAbsLE f (v n)) :
    IsElementaryAbsLE f (truncReplace f v n g) := by
  obtain ⟨Cg, hCg⟩ := hg.exists_abs_le
  obtain ⟨Cv, hCv⟩ := hv.exists_abs_le
  have hA : MeasurableSet (truncSet f n) := measurableSet_truncSet hf n
  have hD (s : S) : |(truncSet f n).indicator (v n - g) s| ≤ max Cv 0 + (n : ℝ) := by
    by_cases hs : s ∈ truncSet f n
    · rw [Set.indicator_of_mem hs]
      calc
        |v n s - g s| ≤ |v n s| + |g s| := abs_sub _ _
        _ ≤ max Cv 0 + (n : ℝ) := by
          have hvn := (hCv s).trans (le_max_left _ 0)
          have hgs := (hg.abs_le_abs s).trans hs.2
          linarith
    · simp only [Set.indicator_of_notMem hs, abs_zero]
      positivity
  refine ⟨hg.measurable.add ((hv.measurable.sub hg.measurable).indicator hA),
    ⟨|Cg| + (max Cv 0 + (n : ℝ)), fun s ↦ ?_⟩, ?_, ?_⟩
  · calc
      |truncReplace f v n g s| ≤ |g s| + |(truncSet f n).indicator (v n - g) s| :=
        abs_add_le _ _
      _ ≤ |Cg| + (max Cv 0 + (n : ℝ)) := by
        have hgs := (hCg s).trans (le_abs_self Cg)
        linarith [hD s]
  · apply (hg.isBounded_support.union hv.isBounded_support).subset
    intro s hs
    by_contra hsn
    have hgs : g s = 0 := by
      by_contra hg0
      exact hsn (Or.inl hg0)
    have hvs : v n s = 0 := by
      by_contra hv0
      exact hsn (Or.inr hv0)
    apply hs
    simp [truncReplace, hgs, hvs]
  · intro s
    by_cases hs : s ∈ truncSet f n
    · rw [truncReplace_eq_of_mem hs]
      exact hv.abs_le_abs s
    · rw [truncReplace_eq_of_notMem hs]
      exact hg.abs_le_abs s

private lemma tendsto_truncReplace {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {f : S → ℝ} {g : ℕ → S → ℝ} {v : ℕ → S → ℝ}
    (hv : IsElementaryApprox f v) (s : S) :
    Tendsto (fun n ↦ truncReplace f v n (g n) s) atTop (𝓝 (f s)) := by
  have hs : s ∈ ⋃ n, LocalizedSpace.seq S n := by
    rw [LocalizedSpace.iUnion_seq]
    exact Set.mem_univ s
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hs
  obtain ⟨m, hm⟩ := exists_nat_ge |f s|
  have hevent : ∀ᶠ k in atTop, s ∈ truncSet f k := by
    filter_upwards [eventually_ge_atTop (max n m)] with k hk
    exact ⟨LocalizedSpace.monotone_seq (le_trans (le_max_left _ _) hk) hn,
      hm.trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hk))⟩
  apply (hv.tendsto s).congr'
  filter_upwards [hevent] with k hk
  exact (truncReplace_eq_of_mem (v := v) (g := g k) hk).symm

private lemma exists_correction_tail {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ ζ : Ω → Measure S} (hξ : Measurable ξ) (hζ : Measurable ζ)
    (hξb : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite) (hζb : ∀ᵐ ω ∂P, (ζ ω).IsBoundedlyFinite)
    {f : S → ℝ} (hf : Measurable f) {v : ℕ → S → ℝ} (hv : IsElementaryApprox f v)
    {ε : ℝ≥0∞} (hε : 0 < ε) (n : ℕ) :
    ∃ M : ℝ, ∀ g : S → ℝ, IsElementaryAbsLE f g →
      P {ω | M < |elementaryIntegral ξ ζ ((truncSet f n).indicator (v n - g)) ω|} ≤ ε := by
  let B : Set S := LocalizedSpace.seq S n
  let R : Ω → ℝ := fun ω ↦ (max (Classical.choose (hv.isElementaryAbsLE n).exists_abs_le) 0 + n) *
      (ξ ω).real B +
    (max (Classical.choose (hv.isElementaryAbsLE n).exists_abs_le) 0 + n) * (ζ ω).real B
  have hB : MeasurableSet B := LocalizedSpace.measurableSet_seq n
  have hrealξ : Measurable (fun ω ↦ (ξ ω).real B) :=
    ((Measure.measurable_coe hB).comp hξ).ennreal_toReal
  have hrealζ : Measurable (fun ω ↦ (ζ ω).real B) :=
    ((Measure.measurable_coe hB).comp hζ).ennreal_toReal
  have hR : Measurable R := (measurable_const.mul hrealξ).add (measurable_const.mul hrealζ)
  obtain ⟨M, hM⟩ := exists_abs_tail_le (P := P) (X := R) hR.aemeasurable hε
  refine ⟨M, fun g hg ↦ ?_⟩
  let C : ℝ := max (Classical.choose (hv.isElementaryAbsLE n).exists_abs_le) 0 + n
  let D : S → ℝ := (truncSet f n).indicator (v n - g)
  have hDm : Measurable D := ((hv.isElementaryAbsLE n).measurable.sub hg.measurable).indicator
    (measurableSet_truncSet hf n)
  have hDs : Function.support D ⊆ B := by
    intro s hs
    by_contra hsB
    apply hs
    have hsA : s ∉ truncSet f n := fun hsA ↦ hsB hsA.1
    simp [D, Set.indicator_of_notMem hsA]
  have hDC (s : S) : |D s| ≤ C := by
    change |(truncSet f n).indicator (v n - g) s| ≤ C
    have hCv := Classical.choose_spec (hv.isElementaryAbsLE n).exists_abs_le
    by_cases hs : s ∈ truncSet f n
    · rw [Set.indicator_of_mem hs]
      calc
        |v n s - g s| ≤ |v n s| + |g s| := abs_sub _ _
        _ ≤ C := by
          have hvn := (hCv s).trans (le_max_left _ 0)
          have hgs := (hg.abs_le_abs s).trans hs.2
          dsimp [C]
          linarith
    · simp only [Set.indicator_of_notMem hs, abs_zero]
      dsimp [C]
      positivity
  have hbound : ∀ᵐ ω ∂P, |elementaryIntegral ξ ζ D ω| ≤ R ω := by
    filter_upwards [hξb, hζb] with ω hξω hζω
    have hξ' := abs_integral_le_of_bound_of_support_subset hξω hDm hDC hB
      (LocalizedSpace.isBounded_seq n) hDs
    have hζ' := abs_integral_le_of_bound_of_support_subset hζω hDm hDC hB
      (LocalizedSpace.isBounded_seq n) hDs
    calc
      |elementaryIntegral ξ ζ D ω| ≤ |(∫ s, D s ∂ξ ω)| + |(∫ s, D s ∂ζ ω)| := abs_sub _ _
      _ ≤ C * (ξ ω).real B + C * (ζ ω).real B := add_le_add hξ' hζ'
      _ = R ω := rfl
  calc
    P {ω | M < |elementaryIntegral ξ ζ D ω|} ≤ P {ω | M < |R ω|} := by
      apply measure_mono_ae
      filter_upwards [hbound] with ω hω hMω
      have hlt := hMω.trans_le hω
      have hR0 : 0 ≤ R ω := by
        dsimp [R, C]
        positivity
      simpa [abs_of_nonneg hR0] using hlt
    _ ≤ ε := hM

/-- Existence of an integral in probability implies tightness of the whole family of elementary
integral laws, for arbitrary almost surely boundedly finite random measures. -/
theorem isTightMeasureSet_of_hasIntegralInProbability {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ ζ : Ω → Measure S} (hξ : Measurable ξ) (hζ : Measurable ζ)
    (hξb : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite) (hζb : ∀ᵐ ω ∂P, (ζ ω).IsBoundedlyFinite)
    {f : S → ℝ} {Z : Ω → ℝ} (hZ : HasIntegralInProbability ξ ζ f Z P) :
    IsTightMeasureSet (elementaryIntegralLaws ξ ζ f P) := by
  rw [isTightMeasureSet_elementaryIntegralLaws_iff hξ hζ hξb hζb]
  intro ε hε
  by_cases hεtop : ε = ∞
  · subst ε
    exact ⟨0, fun g _ ↦ by simp⟩
  by_contra hn
  push Not at hn
  have hf := hZ.measurable_integrand
  obtain ⟨v, hv, -⟩ := exists_isElementaryApprox hf (isElementaryAbsLE_zero f)
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hc := exists_correction_tail hξ hζ hξb hζb hf hv hε2
  choose M hM using hc
  have hb (n : ℕ) := hn ((n : ℝ) + M n)
  choose g hg hgbad using hb
  let u : ℕ → S → ℝ := fun n ↦ truncReplace f v n (g n)
  let D : ℕ → S → ℝ := fun n ↦ (truncSet f n).indicator (v n - g n)
  have hu : IsElementaryApprox f u := by
    refine ⟨fun n ↦ isElementaryAbsLE_truncReplace hf (hg n) (hv.isElementaryAbsLE n),
      fun s ↦ by simpa only [u] using tendsto_truncReplace (g := g) hv s⟩
  have hId : ∀ n, ∀ᵐ ω ∂P, elementaryIntegral ξ ζ (u n) ω =
      elementaryIntegral ξ ζ (g n) ω + elementaryIntegral ξ ζ (D n) ω := by
    intro n
    have hiu := (aemeasurable_elementaryIntegral hξ hζ hξb hζb
      (hu.isElementaryAbsLE n)).2
    have hig := (aemeasurable_elementaryIntegral hξ hζ hξb hζb (hg n)).2
    filter_upwards [hiu, hig] with ω huω hgω
    have hDfun : D n = u n - g n := by
      funext s
      simp only [D, u, truncReplace, Pi.sub_apply, Pi.add_apply]
      abel
    have hDξ : (∫ s, D n s ∂ξ ω) = (∫ s, u n s ∂ξ ω) - ∫ s, g n s ∂ξ ω := by
      rw [hDfun]
      simp only [Pi.sub_apply]
      exact integral_sub huω.1 hgω.1
    have hDζ : (∫ s, D n s ∂ζ ω) = (∫ s, u n s ∂ζ ω) - ∫ s, g n s ∂ζ ω := by
      rw [hDfun]
      simp only [Pi.sub_apply]
      exact integral_sub huω.2 hgω.2
    simp only [elementaryIntegral]
    rw [hDξ, hDζ]
    ring
  have hbadu (n : ℕ) : ε / 2 < P {ω | (n : ℝ) < |elementaryIntegral ξ ζ (u n) ω|} := by
    have hsub : ∀ᵐ ω ∂P, (n : ℝ) + M n < |elementaryIntegral ξ ζ (g n) ω| →
        ω ∈ {ω | M n < |elementaryIntegral ξ ζ (D n) ω|} ∪
          {ω | (n : ℝ) < |elementaryIntegral ξ ζ (u n) ω|} := by
      filter_upwards [hId n] with ω hid hω
      by_cases hDω : M n < |elementaryIntegral ξ ζ (D n) ω|
      · exact Or.inl hDω
      · apply Or.inr
        by_contra huω
        change ¬(n : ℝ) < |elementaryIntegral ξ ζ (u n) ω| at huω
        have hDle := le_of_not_gt hDω
        have hule := le_of_not_gt huω
        have htri : |elementaryIntegral ξ ζ (g n) ω| ≤
            |elementaryIntegral ξ ζ (u n) ω| + |elementaryIntegral ξ ζ (D n) ω| := by
          calc
            |elementaryIntegral ξ ζ (g n) ω| =
                |elementaryIntegral ξ ζ (u n) ω - elementaryIntegral ξ ζ (D n) ω| := by
              rw [hid]
              congr 1
              abel
            _ ≤ _ := abs_sub _ _
        linarith
    have hle : P {ω | (n : ℝ) + M n < |elementaryIntegral ξ ζ (g n) ω|} ≤
        ε / 2 + P {ω | (n : ℝ) < |elementaryIntegral ξ ζ (u n) ω|} :=
      (measure_mono_ae hsub).trans ((measure_union_le _ _).trans
        (add_le_add (hM n (g n) (hg n)) le_rfl))
    have hlt := (hgbad n).trans_le hle
    have hlt' : ε / 2 + ε / 2 < ε / 2 +
        P {ω | (n : ℝ) < |elementaryIntegral ξ ζ (u n) ω|} := by
      rwa [ENNReal.add_halves]
    exact (ENNReal.add_lt_add_iff_left (ENNReal.div_ne_top hεtop (by norm_num))).1 hlt'
  have hε4 : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
  obtain ⟨K, hK⟩ := exists_abs_tail_le (P := P) hZ.aemeasurable hε4
  have hdiff (n : ℕ) (hn : K + 1 < (n : ℝ)) : ε / 4 <
      P {ω | 1 ≤ |elementaryIntegral ξ ζ (u n) ω - Z ω|} := by
    have hsub : {ω | (n : ℝ) < |elementaryIntegral ξ ζ (u n) ω|} ⊆
        {ω | K < |Z ω|} ∪ {ω | 1 ≤ |elementaryIntegral ξ ζ (u n) ω - Z ω|} := by
      intro ω hω
      change (n : ℝ) < |elementaryIntegral ξ ζ (u n) ω| at hω
      by_cases hZω : K < |Z ω|
      · exact Or.inl hZω
      · apply Or.inr
        by_contra hdω
        change ¬1 ≤ |elementaryIntegral ξ ζ (u n) ω - Z ω| at hdω
        have hZle := le_of_not_gt hZω
        have hdle := lt_of_not_ge hdω
        have htri : |elementaryIntegral ξ ζ (u n) ω| ≤
            |elementaryIntegral ξ ζ (u n) ω - Z ω| + |Z ω| := by
          simpa using abs_add_le (elementaryIntegral ξ ζ (u n) ω - Z ω) (Z ω)
        linarith
    have hle : P {ω | (n : ℝ) < |elementaryIntegral ξ ζ (u n) ω|} ≤
        ε / 4 + P {ω | 1 ≤ |elementaryIntegral ξ ζ (u n) ω - Z ω|} :=
      (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add hK le_rfl))
    have hlt := (hbadu n).trans_le hle
    have hhalf : ε / 4 + ε / 4 = ε / 2 := by
      rw [ENNReal.div_add_div_same, ← two_mul]
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
      exact ENNReal.mul_div_mul_left ε 2 (by norm_num) (by norm_num)
    have hlt' : ε / 4 + ε / 4 < ε / 4 +
        P {ω | 1 ≤ |elementaryIntegral ξ ζ (u n) ω - Z ω|} := hhalf.trans_lt hlt
    exact (ENNReal.add_lt_add_iff_left (ENNReal.div_ne_top hεtop (by norm_num))).1 hlt'
  have hconv := (tendstoInMeasure_iff_norm.1 (hZ.tendstoInMeasure u hu)) 1 zero_lt_one
  simp only [Real.norm_eq_abs] at hconv
  have hev : ∀ᶠ n in atTop, P {ω | 1 ≤ |elementaryIntegral ξ ζ (u n) ω - Z ω|} < ε / 4 :=
    (tendsto_order.1 hconv).2 _ hε4
  have hevK : ∀ᶠ n : ℕ in atTop, K + 1 < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (K + 1))
  obtain ⟨n, hn, hnK⟩ := (hev.and hevK).exists
  exact (lt_irrefl _ ((hdiff n hnK).trans hn))

end Kallenberg.Internal.PointProcesses
