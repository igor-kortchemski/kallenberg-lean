/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.PoissonTotalVariation

/-! # Auxiliary results: Cox processes: local convergence in total variation

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.StrongCoxContinuity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg.Internal.VagueConvergence

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]

/-- The second marginal of a conditional law is the law of the second variable composed with
the kernel. -/
private lemma map_eq_comp_of_hasCondDistrib {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} [SFinite P] {Xf : Ω → X} {Yf : Ω → Y}
    {κ : Kernel X Y} [IsSFiniteKernel κ] (h : HasCondDistrib Yf Xf κ P) :
    P.map Yf = κ ∘ₘ (P.map Xf) := by
  have hmap := h.map_eq
  have h1 : (P.map fun ω ↦ (Xf ω, Yf ω)).snd = P.map Yf :=
    Measure.snd_map_prodMk₀ h.aemeasurable_fst h.aemeasurable_snd
  rw [hmap, Measure.snd_compProd] at h1
  exact h1.symm

omit [StandardBorelSpace S] in
/-- For a boundedly finite intensity `μ`, the image under restriction to a measurable set `B` of the
Poisson law with intensity `μ` is the Poisson law with intensity `μ.restrict B`. -/
private lemma map_restrict_poissonKernel_eq {B : Set S} (hB : MeasurableSet B) {μ : Measure S}
    (hμ : μ.IsBoundedlyFinite) :
    (poissonKernel S μ).map (fun ν : Measure S ↦ ν.restrict B) = poissonKernel S (μ.restrict B) := by
  have hμB : (μ.restrict B).IsBoundedlyFinite :=
    ⟨fun A hA ↦ (Measure.restrict_le_self A).trans_lt (hμ.measure_lt_top_of_isBounded hA)⟩
  have hκ := (isPoissonKernel_poissonKernel (S := S)).1
  have : IsMarkovKernel (poissonKernel S) := hκ.isMarkovKernel
  have h1 : IsPoissonProcess (fun ν : Measure S ↦ ν.restrict B) (μ.restrict B)
      (poissonKernel S μ) :=
    Kallenberg.Internal.PointProcesses.isPoissonProcess_restrict (hκ.isPoissonProcess μ hμ) hB
  have h2 : IsPoissonProcess (fun ν : Measure S ↦ ν) (μ.restrict B)
      (poissonKernel S (μ.restrict B)) :=
    hκ.isPoissonProcess (μ.restrict B) hμB
  have hid := identDistrib_of_isPoissonProcess h1 h2
  simpa using hid.map_eq

omit [StandardBorelSpace S] in
/-- For finite intensities, the difference of the Poisson laws on a measurable set is bounded by
half the total variation distance of the intensities and by `1`. -/
private lemma two_mul_ofReal_sub_poissonKernel_le {B : Set S}
    (hBb : Bornology.IsBounded B) {μ ν : Measure S} (hμ : μ.IsBoundedlyFinite)
    (hν : ν.IsBoundedlyFinite) {A : Set (Measure S)} (hA : MeasurableSet A) :
    2 * ENNReal.ofReal |(poissonKernel S (μ.restrict B)).real A -
        (poissonKernel S (ν.restrict B)).real A| ≤
      min 2 (2 * etvDist (μ.restrict B) (ν.restrict B)) := by
  have : μ.IsBoundedlyFinite := hμ
  have : ν.IsBoundedlyFinite := hν
  have : IsFiniteMeasure (μ.restrict B) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt (hμ.measure_lt_top_of_isBounded hBb))
  have : IsFiniteMeasure (ν.restrict B) :=
    isFiniteMeasure_restrict.mpr (ne_of_lt (hν.measure_lt_top_of_isBounded hBb))
  have hκ := (isPoissonKernel_poissonKernel (S := S)).1
  have hmarkov : IsMarkovKernel (poissonKernel S) := hκ.isMarkovKernel
  have : IsProbabilityMeasure (poissonKernel S (μ.restrict B)) :=
    hmarkov.isProbabilityMeasure (μ.restrict B)
  have : IsProbabilityMeasure (poissonKernel S (ν.restrict B)) :=
    hmarkov.isProbabilityMeasure (ν.restrict B)
  have hle1 : 2 * ENNReal.ofReal |(poissonKernel S (μ.restrict B)).real A -
        (poissonKernel S (ν.restrict B)).real A| ≤
      etvDist (poissonKernel S (μ.restrict B)) (poissonKernel S (ν.restrict B)) := by
    rw [Kallenberg.Internal.Markov.etvDist_eq_two_mul_iSup]
    gcongr
    exact le_iSup₂ (f := fun C (_ : MeasurableSet C) ↦
      ENNReal.ofReal |(poissonKernel S (μ.restrict B)).real C -
        (poissonKernel S (ν.restrict B)).real C|) A hA
  have hle2 : 2 * ENNReal.ofReal |(poissonKernel S (μ.restrict B)).real A -
        (poissonKernel S (ν.restrict B)).real A| ≤ 2 := by
    have h1 : (poissonKernel S (μ.restrict B)).real A ≤ 1 :=
      (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
    have h2 : (poissonKernel S (ν.restrict B)).real A ≤ 1 :=
      (measureReal_mono (Set.subset_univ A)).trans_eq probReal_univ
    have h3 : 0 ≤ (poissonKernel S (μ.restrict B)).real A := measureReal_nonneg
    have h4 : 0 ≤ (poissonKernel S (ν.restrict B)).real A := measureReal_nonneg
    have habs : |(poissonKernel S (μ.restrict B)).real A -
        (poissonKernel S (ν.restrict B)).real A| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    calc 2 * ENNReal.ofReal |(poissonKernel S (μ.restrict B)).real A -
          (poissonKernel S (ν.restrict B)).real A|
        ≤ 2 * ENNReal.ofReal 1 := by gcongr
      _ = 2 := by simp
  have hle3 : etvDist (poissonKernel S (μ.restrict B)) (poissonKernel S (ν.restrict B)) ≤
      2 * etvDist (μ.restrict B) (ν.restrict B) :=
    etvDist_poissonKernel_le (μ.restrict B) (ν.restrict B)
  exact le_min hle2 (hle1.trans hle3)

omit [StandardBorelSpace S] in
/-- A pointwise comparison of the laws of two Cox processes, integrated against the total variation
distance of their random intensities restricted to a bounded measurable set. -/
private lemma two_mul_ofReal_measureReal_sub_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ η ζ θ : Ω → Measure S}
    (hξ : IsCoxProcess ξ η P) (hζ : IsCoxProcess ζ θ P)
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    {A : Set (Measure S)} (hA : MeasurableSet A) :
    2 * ENNReal.ofReal |(P.map fun ω ↦ (ξ ω).restrict B).real A -
        (P.map fun ω ↦ (ζ ω).restrict B).real A| ≤
      ∫⁻ ω, min 2 (2 * etvDist ((η ω).restrict B) ((θ ω).restrict B)) ∂P := by
  let R : Measure S → Measure S := fun μ ↦ μ.restrict B
  have hR : Measurable R := Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB
  have hRA : MeasurableSet (R ⁻¹' A) := hR hA
  let κ := poissonKernel S
  have hκ : IsMarkovKernel κ := (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  let fξ : Ω → ℝ≥0∞ := fun ω ↦ κ (η ω) (R ⁻¹' A)
  let fζ : Ω → ℝ≥0∞ := fun ω ↦ κ (θ ω) (R ⁻¹' A)
  have hfξ_meas : Measurable fξ :=
    ((Measure.measurable_coe hRA).comp (Kernel.measurable κ)).comp hξ.directing.measurable
  have hfζ_meas : Measurable fζ :=
    ((Measure.measurable_coe hRA).comp (Kernel.measurable κ)).comp hζ.directing.measurable
  have hlawξ : P.map (fun ω ↦ (ξ ω).restrict B) = (κ.map R) ∘ₘ (P.map η) := by
    have hmapξ : P.map ξ = κ ∘ₘ (P.map η) := map_eq_comp_of_hasCondDistrib hξ.hasCondDistrib
    calc P.map (fun ω ↦ (ξ ω).restrict B) = (P.map ξ).map R :=
          (Measure.map_map hR hξ.measurable).symm
      _ = (κ ∘ₘ (P.map η)).map R := by rw [hmapξ]
      _ = (κ.map R) ∘ₘ (P.map η) := Measure.map_comp (P.map η) κ hR
  have hlawζ : P.map (fun ω ↦ (ζ ω).restrict B) = (κ.map R) ∘ₘ (P.map θ) := by
    have hmapζ : P.map ζ = κ ∘ₘ (P.map θ) := map_eq_comp_of_hasCondDistrib hζ.hasCondDistrib
    calc P.map (fun ω ↦ (ζ ω).restrict B) = (P.map ζ).map R :=
          (Measure.map_map hR hζ.measurable).symm
      _ = (κ ∘ₘ (P.map θ)).map R := by rw [hmapζ]
      _ = (κ.map R) ∘ₘ (P.map θ) := Measure.map_comp (P.map θ) κ hR
  have hapξ : P.map (fun ω ↦ (ξ ω).restrict B) A = ∫⁻ ω, fξ ω ∂P := by
    rw [hlawξ, Measure.bind_apply hA (Kernel.aemeasurable _)]
    simp_rw [Kernel.map_apply' κ hR _ hA]
    exact lintegral_map (f := fun μ ↦ κ μ (R ⁻¹' A))
      ((Measure.measurable_coe hRA).comp (Kernel.measurable κ))
      hξ.directing.measurable
  have hapζ : P.map (fun ω ↦ (ζ ω).restrict B) A = ∫⁻ ω, fζ ω ∂P := by
    rw [hlawζ, Measure.bind_apply hA (Kernel.aemeasurable _)]
    simp_rw [Kernel.map_apply' κ hR _ hA]
    exact lintegral_map (f := fun μ ↦ κ μ (R ⁻¹' A))
      ((Measure.measurable_coe hRA).comp (Kernel.measurable κ))
      hζ.directing.measurable
  have hfξ_le_one : ∀ ω, fξ ω ≤ 1 := by
    intro ω
    calc κ (η ω) (R ⁻¹' A) ≤ κ (η ω) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := by
          have : IsProbabilityMeasure (κ (η ω)) := hκ.isProbabilityMeasure (η ω)
          exact measure_univ
  have hfζ_le_one : ∀ ω, fζ ω ≤ 1 := by
    intro ω
    calc κ (θ ω) (R ⁻¹' A) ≤ κ (θ ω) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := by
          have : IsProbabilityMeasure (κ (θ ω)) := hκ.isProbabilityMeasure (θ ω)
          exact measure_univ
  have hlintξ : ∫⁻ ω, fξ ω ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∫⁻ ω, fξ ω ∂P ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := lintegral_mono hfξ_le_one
      _ = 1 := by simp
  have hlintζ : ∫⁻ ω, fζ ω ∂P ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∫⁻ ω, fζ ω ∂P ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := lintegral_mono hfζ_le_one
      _ = 1 := by simp
  let aξ : Ω → ℝ := fun ω ↦ (fξ ω).toReal
  let aζ : Ω → ℝ := fun ω ↦ (fζ ω).toReal
  have hintξ : Integrable aξ P :=
    integrable_toReal_of_lintegral_ne_top hfξ_meas.aemeasurable hlintξ
  have hintζ : Integrable aζ P :=
    integrable_toReal_of_lintegral_ne_top hfζ_meas.aemeasurable hlintζ
  have hrealξ : (P.map fun ω ↦ (ξ ω).restrict B).real A = ∫ ω, aξ ω ∂P := by
    rw [Measure.real, hapξ]
    exact (integral_toReal hfξ_meas.aemeasurable
      (ae_of_all P fun ω ↦ lt_of_le_of_lt (hfξ_le_one ω) ENNReal.one_lt_top)).symm
  have hrealζ : (P.map fun ω ↦ (ζ ω).restrict B).real A = ∫ ω, aζ ω ∂P := by
    rw [Measure.real, hapζ]
    exact (integral_toReal hfζ_meas.aemeasurable
      (ae_of_all P fun ω ↦ lt_of_le_of_lt (hfζ_le_one ω) ENNReal.one_lt_top)).symm
  have hdiff : |(P.map fun ω ↦ (ξ ω).restrict B).real A -
        (P.map fun ω ↦ (ζ ω).restrict B).real A| ≤ ∫ ω, |aξ ω - aζ ω| ∂P := by
    rw [hrealξ, hrealζ, ← integral_sub hintξ hintζ]
    exact abs_integral_le_integral_abs (f := fun ω ↦ aξ ω - aζ ω)
  have hintabs : Integrable (fun ω ↦ |aξ ω - aζ ω|) P := (hintξ.sub hintζ).abs
  have hofReal : ENNReal.ofReal |(P.map fun ω ↦ (ξ ω).restrict B).real A -
        (P.map fun ω ↦ (ζ ω).restrict B).real A| ≤
      ∫⁻ ω, ENNReal.ofReal |aξ ω - aζ ω| ∂P := by
    calc ENNReal.ofReal |(P.map fun ω ↦ (ξ ω).restrict B).real A -
          (P.map fun ω ↦ (ζ ω).restrict B).real A|
        ≤ ENNReal.ofReal (∫ ω, |aξ ω - aζ ω| ∂P) := ENNReal.ofReal_le_ofReal hdiff
      _ = ∫⁻ ω, ENNReal.ofReal |aξ ω - aζ ω| ∂P :=
          ofReal_integral_eq_lintegral_ofReal hintabs (ae_of_all P fun ω ↦ abs_nonneg _)
  have hmeas_abs : Measurable (fun ω ↦ ENNReal.ofReal |aξ ω - aζ ω|) := by
    have haξ : Measurable aξ := hfξ_meas.ennreal_toReal
    have haζ : Measurable aζ := hfζ_meas.ennreal_toReal
    exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (haξ.sub haζ))
  have hmul : 2 * ENNReal.ofReal |(P.map fun ω ↦ (ξ ω).restrict B).real A -
        (P.map fun ω ↦ (ζ ω).restrict B).real A| ≤
      ∫⁻ ω, 2 * ENNReal.ofReal |aξ ω - aζ ω| ∂P := by
    calc 2 * ENNReal.ofReal |(P.map fun ω ↦ (ξ ω).restrict B).real A -
          (P.map fun ω ↦ (ζ ω).restrict B).real A|
        ≤ 2 * ∫⁻ ω, ENNReal.ofReal |aξ ω - aζ ω| ∂P := by gcongr
      _ = ∫⁻ ω, 2 * ENNReal.ofReal |aξ ω - aζ ω| ∂P :=
          (lintegral_const_mul 2 hmeas_abs).symm
  have hae : ∀ᵐ ω ∂P, 2 * ENNReal.ofReal |aξ ω - aζ ω| ≤
      min 2 (2 * etvDist ((η ω).restrict B) ((θ ω).restrict B)) := by
    filter_upwards [hξ.directing.ae_isBoundedlyFinite, hζ.directing.ae_isBoundedlyFinite] with ω hηω hθω
    have hfξ_eq : fξ ω = poissonKernel S ((η ω).restrict B) A := by
      calc fξ ω = κ (η ω) (R ⁻¹' A) := rfl
        _ = (poissonKernel S (η ω)).map R A := (Measure.map_apply hR hA).symm
        _ = poissonKernel S ((η ω).restrict B) A := by
            rw [map_restrict_poissonKernel_eq hB hηω]
    have hfζ_eq : fζ ω = poissonKernel S ((θ ω).restrict B) A := by
      calc fζ ω = κ (θ ω) (R ⁻¹' A) := rfl
        _ = (poissonKernel S (θ ω)).map R A := (Measure.map_apply hR hA).symm
        _ = poissonKernel S ((θ ω).restrict B) A := by
            rw [map_restrict_poissonKernel_eq hB hθω]
    have haξ_eq : aξ ω = (poissonKernel S ((η ω).restrict B)).real A := by
      show (fξ ω).toReal = _
      rw [hfξ_eq, Measure.real]
    have haζ_eq : aζ ω = (poissonKernel S ((θ ω).restrict B)).real A := by
      show (fζ ω).toReal = _
      rw [hfζ_eq, Measure.real]
    rw [haξ_eq, haζ_eq]
    exact two_mul_ofReal_sub_poissonKernel_le hBb hηω hθω hA
  exact hmul.trans (lintegral_mono_ae hae)

omit [StandardBorelSpace S] in
/-- The total variation distance of the restricted laws of two Cox processes is bounded by the
integral of twice the total variation distance of the restricted intensities, truncated at `2`. -/
private lemma etvDist_map_restrict_le_integral {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ η ζ θ : Ω → Measure S}
    (hξ : IsCoxProcess ξ η P) (hζ : IsCoxProcess ζ θ P)
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    etvDist (P.map fun ω ↦ (ξ ω).restrict B) (P.map fun ω ↦ (ζ ω).restrict B) ≤
      ∫⁻ ω, min 2 (2 * etvDist ((η ω).restrict B) ((θ ω).restrict B)) ∂P := by
  rw [Kallenberg.Internal.Markov.etvDist_eq_two_mul_iSup, ENNReal.mul_iSup]
  simp_rw [ENNReal.mul_iSup]
  exact iSup₂_le fun A hA ↦ two_mul_ofReal_measureReal_sub_le hξ hζ hB hBb hA

/-- The truncated total variation distance of two random intensities is bounded by `2 * ε` plus
twice the probability that the distance is at least `ε`. -/
private lemma lintegral_min_two_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (D : Ω → ℝ≥0∞) (ε : ℝ≥0∞) :
    ∫⁻ ω, min 2 (2 * D ω) ∂P ≤ 2 * ε + 2 * P {ω | ε ≤ D ω} := by
  have hpoint : ∀ ω, min 2 (2 * D ω) ≤
      2 * ε + ({ω | ε ≤ D ω}.indicator (fun _ ↦ (2 : ℝ≥0∞))) ω := by
    intro ω
    by_cases h : ε ≤ D ω
    · have hmem : ω ∈ {ω | ε ≤ D ω} := h
      rw [Set.indicator_of_mem hmem]
      exact (min_le_left _ _).trans (le_add_left le_rfl)
    · have hmem : ω ∉ {ω | ε ≤ D ω} := h
      rw [Set.indicator_of_notMem hmem, add_zero]
      have hle : D ω ≤ ε := le_of_lt (lt_of_not_ge h)
      exact (min_le_right _ _).trans (by gcongr)
  calc ∫⁻ ω, min 2 (2 * D ω) ∂P
      ≤ ∫⁻ ω, (2 * ε + ({ω | ε ≤ D ω}.indicator (fun _ ↦ (2 : ℝ≥0∞))) ω) ∂P :=
        lintegral_mono hpoint
    _ = ∫⁻ _, (2 * ε : ℝ≥0∞) ∂P +
          ∫⁻ ω, ({ω | ε ≤ D ω}.indicator (fun _ ↦ (2 : ℝ≥0∞))) ω ∂P :=
        lintegral_add_left measurable_const _
    _ = 2 * ε + ∫⁻ ω, ({ω | ε ≤ D ω}.indicator (fun _ ↦ (2 : ℝ≥0∞))) ω ∂P := by
        rw [lintegral_const, measure_univ, mul_one]
    _ ≤ 2 * ε + 2 * P {ω | ε ≤ D ω} := by
        gcongr
        exact lintegral_indicator_const_le _ _

/-- [kallenberg2021], Theorem 23.22, first part: let `ζ, ξ_1, ξ_2, …` be Cox processes directed by
the random measures `θ, η_1, η_2, …`. If `‖η_n - θ‖_B → 0` in probability for every bounded
measurable set `B`, then for every such `B` the law of the restriction of `ξ_n` to `B` converges in
total variation to that of `ζ`. The space is any localized Borel space. -/
theorem tendstoInLawLocalTotalVariation_of_isCoxProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ η : ℕ → Ω → Measure S} {ζ θ : Ω → Measure S} (hξ : ∀ n, IsCoxProcess (ξ n) (η n) P) (hζ : IsCoxProcess ζ θ P)
    (h : TendstoInMeasureLocalTotalVariation η atTop θ P) : TendstoInLawLocalTotalVariation ξ atTop ζ (fun _ ↦ P) P := by
  let _ : StandardBorelSpace S := inferInstance
  intro B hB hBb
  change Tendsto (fun n ↦ etvDist (P.map fun ω ↦ (ξ n ω).restrict B)
    (P.map fun ω ↦ (ζ ω).restrict B)) atTop (𝓝 0)
  have hbd : ∀ n, etvDist (P.map fun ω ↦ (ξ n ω).restrict B)
      (P.map fun ω ↦ (ζ ω).restrict B) ≤
      ∫⁻ ω, min 2 (2 * etvDist ((η n ω).restrict B) ((θ ω).restrict B)) ∂P :=
    fun n ↦ etvDist_map_restrict_le_integral (hξ n) hζ hB hBb
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  by_cases hδtop : δ = ∞
  · subst hδtop
    exact Eventually.of_forall fun n ↦ le_top
  have hδreal : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
  let ε : ℝ≥0∞ := ENNReal.ofReal (δ.toReal / 4)
  have hεpos : 0 < ε := ENNReal.ofReal_pos.mpr (by positivity)
  have hlim := h B hB hBb ε hεpos
  have hev : ∀ᶠ n in atTop,
      P {ω | ε ≤ etvDist ((η n ω).restrict B) ((θ ω).restrict B)} ≤ ε :=
    ENNReal.tendsto_nhds_zero.1 hlim ε hεpos
  have h4ε : 2 * ε + 2 * ε ≤ δ := by
    have hδeq : ENNReal.ofReal δ.toReal = δ := ENNReal.ofReal_toReal hδtop
    have h2ε : 2 * ε = ENNReal.ofReal (δ.toReal / 2) := by
      change (2 : ℝ≥0∞) * ENNReal.ofReal (δ.toReal / 4) = ENNReal.ofReal (δ.toReal / 2)
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have hsum : ENNReal.ofReal (δ.toReal / 2) + ENNReal.ofReal (δ.toReal / 2) =
        ENNReal.ofReal δ.toReal := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have h4eq : 2 * ε + 2 * ε = δ := by
      rw [h2ε, hsum, hδeq]
    exact le_of_eq h4eq
  filter_upwards [hev] with n hn
  calc etvDist (P.map fun ω ↦ (ξ n ω).restrict B) (P.map fun ω ↦ (ζ ω).restrict B)
      ≤ ∫⁻ ω, min 2 (2 * etvDist ((η n ω).restrict B) ((θ ω).restrict B)) ∂P := hbd n
    _ ≤ 2 * ε + 2 * P {ω | ε ≤ etvDist ((η n ω).restrict B) ((θ ω).restrict B)} :=
        lintegral_min_two_le _ ε
    _ ≤ 2 * ε + 2 * ε := by gcongr
    _ ≤ δ := h4ε

end Kallenberg.Internal.VagueConvergence
