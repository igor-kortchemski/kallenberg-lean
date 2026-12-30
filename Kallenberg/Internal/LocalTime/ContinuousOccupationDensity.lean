/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.Internal.LocalTime.UniformLocalTimeLevels
public import Kallenberg.Internal.ErgodicTheory.FlowErgodicAverages
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Auxiliary results: The canonical occupation density of a continuous path

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.LocalTimeMixtures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- The occupation measure of a continuous path `ω` on `[0, t]`: the pushforward of Lebesgue
measure on `[0, t]` by the path. -/
noncomputable def occ (ω : ContinuousPath ℝ) (t : ℝ≥0) : Measure ℝ :=
  (lebesgueNNReal.restrict (Set.Iic t)).map ω.1

/-- The upper dyadic spatial density of the occupation measure of a continuous path `ω` at level
`y` up to time `t`. -/
noncomputable def occDensity (y : ℝ) (t : ℝ≥0) (ω : ContinuousPath ℝ) : ℝ :=
  (limsup (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ n *
    occ ω t (Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n))) atTop).toReal

/-- A continuous path has a continuous occupation density: its occupation measure at every time is
absolutely continuous with respect to Lebesgue measure, with a jointly continuous nonnegative
density. -/
def IsOccGood (ω : ContinuousPath ℝ) : Prop :=
  ∃ ℓ : ℝ → ℝ≥0 → ℝ,
    Continuous (fun p : ℝ × ℝ≥0 ↦ ℓ p.1 p.2) ∧
      (∀ y t, 0 ≤ ℓ y t) ∧
      ∀ t, occ ω t = volume.withDensity (fun y ↦ ENNReal.ofReal (ℓ y t))

/-- The mixture of the occupation densities of a continuous path against a measure `ν` on the
line. -/
noncomputable def mixFunctional (ν : Measure ℝ) (t : ℝ≥0) (ω : ContinuousPath ℝ) : ℝ :=
  ∫ y, occDensity y t ω ∂ν

/-! ### Identification of the upper dyadic density -/

/-- The mean of a continuous real function over `[y, y + 2⁻ⁿ)` multiplied by `2ⁿ` tends to its
value at `y`. -/
private lemma tendsto_mul_setIntegral_Ico {g : ℝ → ℝ} (hg : Continuous g) (y : ℝ) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n *
      ∫ x in Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n), g x) atTop (𝓝 (g y)) := by
  have hpow : Tendsto (fun n : ℕ ↦ ((2 : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpow_pos (n : ℕ) : 0 < ((2 : ℝ)⁻¹) ^ n := by positivity
  have hmul_inv (n : ℕ) : (2 : ℝ) ^ n * ((2 : ℝ)⁻¹) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  have hg_int (n : ℕ) : IntegrableOn g (Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n)) volume :=
    (hg.integrableOn_Icc (a := y) (b := y + ((2 : ℝ)⁻¹) ^ n)).mono_set Set.Ico_subset_Icc_self
  have hconst_int (n : ℕ) :
      IntegrableOn (fun _ : ℝ ↦ g y) (Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n)) volume :=
    (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)).mono_set le_rfl
  have hsub_int (n : ℕ) :
      (∫ x in Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n), (g x - g y)) =
        (∫ x in Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n), g x) -
          ((2 : ℝ)⁻¹) ^ n * g y := by
    rw [integral_sub (hg_int n) (hconst_int n), setIntegral_const]
    have hwidth : volume.real (Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n)) = ((2 : ℝ)⁻¹) ^ n := by
      rw [Real.volume_real_Ico_of_le (by linarith [hpow_pos n])]
      ring
    rw [smul_eq_mul, hwidth]
  have hrewrite (n : ℕ) :
      ((2 : ℝ) ^ n * (∫ x in Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n), g x)) - g y =
        (2 : ℝ) ^ n *
          (∫ x in Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n), (g x - g y)) := by
    rw [hsub_int n]
    calc
      ((2 : ℝ) ^ n * (∫ x in Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n), g x)) - g y =
          (2 : ℝ) ^ n * (∫ x in Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n), g x) -
            (((2 : ℝ) ^ n * ((2 : ℝ)⁻¹) ^ n) * g y) := by
        rw [hmul_inv n, one_mul]
      _ = (2 : ℝ) ^ n * (∫ x in Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n), g x) -
            (2 : ℝ) ^ n * (((2 : ℝ)⁻¹) ^ n * g y) := by rw [mul_assoc]
      _ = (2 : ℝ) ^ n * ((∫ x in Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n), g x) -
            ((2 : ℝ)⁻¹) ^ n * g y) := by ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := y)) (ε / 2) (half_pos hε)
  have hev : ∀ᶠ n : ℕ in atTop, ((2 : ℝ)⁻¹) ^ n < δ :=
    hpow.eventually (gt_mem_nhds hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hbound : ∀ x ∈ Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n), ‖g x - g y‖ ≤ ε / 2 := by
    intro x hx
    have hdist : dist x y < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have hxlt : x - y < ((2 : ℝ)⁻¹) ^ n := by linarith [hx.2]
      exact hxlt.trans (hN n hn)
    exact (hcont hdist).le
  have hint_norm :
      ‖∫ x in Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n), (g x - g y)‖ ≤
        (ε / 2) * volume.real (Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n)) := by
    have hvol : volume (Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n)) < ∞ := by
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_lt_top
    simpa [measureReal_def] using
      (norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n))
        (f := fun x ↦ g x - g y) hvol (by simpa using hbound))
  have hwidth : volume.real (Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n)) = ((2 : ℝ)⁻¹) ^ n := by
    rw [Real.volume_real_Ico_of_le (by linarith [hpow_pos n])]
    ring
  have hle : ‖(2 : ℝ) ^ n * (∫ x in Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n), (g x - g y))‖ ≤ ε / 2 := by
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    have h2 : 0 ≤ (2 : ℝ) ^ n := by positivity
    calc
      (2 : ℝ) ^ n *
          ‖∫ x in Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n), (g x - g y)‖
          ≤ (2 : ℝ) ^ n * ((ε / 2) * volume.real (Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n))) :=
            mul_le_mul_of_nonneg_left hint_norm h2
      _ = (2 : ℝ) ^ n * ((ε / 2) * ((2 : ℝ)⁻¹) ^ n) := by rw [hwidth]
      _ = ε / 2 := by
        calc
          (2 : ℝ) ^ n * ((ε / 2) * ((2 : ℝ)⁻¹) ^ n) =
              (ε / 2) * ((2 : ℝ) ^ n * ((2 : ℝ)⁻¹) ^ n) := by ring
          _ = ε / 2 := by rw [hmul_inv n, mul_one]
  rw [dist_eq_norm, hrewrite n]
  exact hle.trans_lt (half_lt_self hε)

/-- For a jointly continuous nonnegative density whose measure with density `occ ω t` equals the
occupation measure, the upper dyadic density of the occupation measure is the given density. -/
theorem occDensity_eq_of_isOccGood {ω : ContinuousPath ℝ} {ℓ : ℝ → ℝ≥0 → ℝ}
    (hℓcont : Continuous fun p : ℝ × ℝ≥0 ↦ ℓ p.1 p.2) (hℓnonneg : ∀ y t, 0 ≤ ℓ y t)
    (hocc : ∀ t, occ ω t = volume.withDensity fun y ↦ ENNReal.ofReal (ℓ y t)) :
    ∀ y t, occDensity y t ω = ℓ y t := by
  intro y t
  let g : ℝ → ℝ := fun x ↦ ℓ x t
  have hgcont : Continuous g :=
    hℓcont.comp (continuous_id.prodMk continuous_const)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ hℓnonneg x t
  have hset (a b : ℝ) : volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) (Set.Ico a b) =
      ENNReal.ofReal (∫ x in Set.Ico a b, g x) := by
    rw [withDensity_apply _ measurableSet_Ico]
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · exact (hgcont.integrableOn_Icc (a := a) (b := b)).mono_set Set.Ico_subset_Icc_self
    · exact Eventually.of_forall hg_nonneg
  have hocc_n (n : ℕ) :
      occ ω t (Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n)) =
        ENNReal.ofReal (∫ x in Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n), g x) := by
    rw [hocc t]
    exact hset y _
  let a : ℕ → ℝ≥0∞ := fun n ↦
    (2 : ℝ≥0∞) ^ n * occ ω t (Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n))
  have ha_eq : a = fun n ↦ ENNReal.ofReal ((2 : ℝ) ^ n *
      ∫ x in Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n), g x) := by
    funext n
    dsimp only [a]
    rw [hocc_n n]
    have h2 : (2 : ℝ≥0∞) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ih, pow_succ, ENNReal.ofReal_mul (by positivity)]
        simp
    rw [h2, ← ENNReal.ofReal_mul (by positivity)]
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 : ℝ) ^ n *
      ∫ x in Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n), g x)) atTop (𝓝 (ENNReal.ofReal (g y))) :=
    (ENNReal.continuous_ofReal.tendsto (g y)).comp (tendsto_mul_setIntegral_Ico hgcont y)
  have hlimsup : limsup (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ n *
      occ ω t (Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n))) atTop = ENNReal.ofReal (g y) := by
    change limsup a atTop = ENNReal.ofReal (g y)
    rw [ha_eq]
    exact hlim.limsup_eq
  unfold occDensity
  rw [hlimsup, ENNReal.toReal_ofReal (hg_nonneg y)]

/-- The occupation density is nonnegative for every path, level and time. -/
theorem occDensity_nonneg (y : ℝ) (t : ℝ≥0) (ω : ContinuousPath ℝ) : 0 ≤ occDensity y t ω :=
  ENNReal.toReal_nonneg

/-- For a path with a continuous nonnegative occupation density, the upper dyadic density is a
jointly continuous nonnegative density of all occupation measures. Conversely, such a density
defines `IsOccGood`. -/
theorem isOccGood_iff (ω : ContinuousPath ℝ) :
    IsOccGood ω ↔
      Continuous (fun p : ℝ × ℝ≥0 ↦ occDensity p.1 p.2 ω) ∧
        (∀ y t, 0 ≤ occDensity y t ω) ∧
        ∀ t, occ ω t =
          volume.withDensity (fun y ↦ ENNReal.ofReal (occDensity y t ω)) := by
  constructor
  · rintro ⟨ℓ, hℓcont, hℓnonneg, hℓocc⟩
    have heq : ∀ y t, occDensity y t ω = ℓ y t :=
      occDensity_eq_of_isOccGood hℓcont hℓnonneg hℓocc
    refine ⟨?_, fun y t ↦ by rw [heq y t]; exact hℓnonneg y t, fun t ↦ ?_⟩
    · convert hℓcont using 1
      funext p
      exact heq p.1 p.2
    · rw [hℓocc t]
      congr 1
      funext y
      rw [heq y t]
  · rintro ⟨hcont, hnonneg, hocc⟩
    exact ⟨fun y t ↦ occDensity y t ω, hcont, hnonneg, hocc⟩

/-- A continuous density of the occupation measures is unique. -/
theorem eq_of_isOccGood {ω : ContinuousPath ℝ} {ℓ ℓ' : ℝ → ℝ≥0 → ℝ}
    (hℓcont : Continuous fun p : ℝ × ℝ≥0 ↦ ℓ p.1 p.2) (hℓnonneg : ∀ y t, 0 ≤ ℓ y t)
    (hℓocc : ∀ t, occ ω t = volume.withDensity fun y ↦ ENNReal.ofReal (ℓ y t))
    (hℓ'cont : Continuous fun p : ℝ × ℝ≥0 ↦ ℓ' p.1 p.2) (hℓ'nonneg : ∀ y t, 0 ≤ ℓ' y t)
    (hℓ'occ : ∀ t, occ ω t = volume.withDensity fun y ↦ ENNReal.ofReal (ℓ' y t)) :
    ℓ = ℓ' := by
  funext y t
  rw [← occDensity_eq_of_isOccGood hℓcont hℓnonneg hℓocc y t,
    ← occDensity_eq_of_isOccGood hℓ'cont hℓ'nonneg hℓ'occ y t]

/-- The total mass of an occupation measure is finite. -/
private lemma occ_apply_lt_top (ω : ContinuousPath ℝ) (t : ℝ≥0) (B : Set ℝ) :
    occ ω t B < ∞ := by
  have hle : occ ω t B ≤ occ ω t Set.univ := measure_mono (Set.subset_univ B)
  have huniv : occ ω t Set.univ = (t : ℝ≥0∞) := by
    rw [occ, Measure.map_apply ω.2.measurable MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
    exact Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic t
  rw [huniv] at hle
  exact hle.trans_lt ENNReal.coe_lt_top

/-- The mass of a measurable spatial set under an occupation measure is the Lebesgue integral of
the indicator of its preimage along the path. -/
private lemma occ_apply_eq_lintegral (ω : ContinuousPath ℝ) (t : ℝ≥0)
    {A : Set ℝ} (hA : MeasurableSet A) :
    occ ω t A =
      ∫⁻ u in Set.Iic t, (A.indicator (1 : ℝ → ℝ≥0∞)) (ω.1 u) ∂lebesgueNNReal := by
  let pre : Set ℝ≥0 := ω.1 ⁻¹' A
  have hpre : MeasurableSet pre := ω.2.measurable hA
  have h1 : occ ω t A = lebesgueNNReal (pre ∩ Set.Iic t) := by
    rw [occ, Measure.map_apply ω.2.measurable hA, Measure.restrict_apply hpre]
  have h2 : lebesgueNNReal (pre ∩ Set.Iic t) =
      ∫⁻ u in pre ∩ Set.Iic t, (1 : ℝ≥0∞) ∂lebesgueNNReal :=
    (setLIntegral_one _).symm
  have h3 : (∫⁻ u in pre ∩ Set.Iic t, (1 : ℝ≥0∞) ∂lebesgueNNReal) =
      ∫⁻ u in Set.Iic t, (A.indicator (1 : ℝ → ℝ≥0∞)) (ω.1 u) ∂lebesgueNNReal := by
    rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator (hpre.inter measurableSet_Iic)]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Set.Iic t
    · by_cases hmem : ω.1 u ∈ A <;> simp [pre, hu, hmem]
    · simp [hu]
  exact h1.trans (h2.trans h3)

/-- Lebesgue measure on `(0, t]` and on `[0, t]` agree. -/
private lemma restrict_Ioc_zero_eq_restrict_Iic (t : ℝ≥0) :
    lebesgueNNReal.restrict (Set.Ioc 0 t) = lebesgueNNReal.restrict (Set.Iic t) := by
  apply Measure.restrict_congr_set
  have hDnull : lebesgueNNReal (Set.Iic t \ Set.Ioc 0 t) = 0 := by
    refine measure_mono_null (t := ({0} : Set ℝ≥0)) ?_
      (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)
    intro a ha
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, Set.mem_singleton_iff] at ha ⊢
    by_contra ha0
    exact ha.2 ⟨pos_iff_ne_zero.2 ha0, ha.1⟩
  rw [Filter.EventuallyEqSet]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hDnull] with a ha
  refine propext ⟨fun h ↦ h.2, fun hia ↦ ?_⟩
  by_contra hnot
  exact ha ⟨hia, hnot⟩

/-- The occupation measures add under a deterministic time shift. -/
theorem occ_add (ω : ContinuousPath ℝ) (s t : ℝ≥0) :
    occ ω (s + t) = occ ω s + occ (ω.shift s) t := by
  refine Measure.ext fun A hA ↦ ?_
  rw [Measure.add_apply]
  rw [occ_apply_eq_lintegral ω (s + t) hA, occ_apply_eq_lintegral ω s hA,
    occ_apply_eq_lintegral (ω.shift s) t hA]
  let F : ℝ≥0 → ℝ≥0∞ := fun u ↦ (A.indicator (1 : ℝ → ℝ≥0∞)) (ω.1 u)
  have hsplit : (∫⁻ u in Set.Iic (s + t), F u ∂lebesgueNNReal) =
      (∫⁻ u in Set.Iic s, F u ∂lebesgueNNReal) +
        (∫⁻ u in Set.Ioc s (s + t), F u ∂lebesgueNNReal) := by
    have hdisj : Disjoint (Set.Iic s) (Set.Ioc s (s + t)) := by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      exact (not_lt_of_ge hu1) hu2.1
    have hunion : Set.Iic s ∪ Set.Ioc s (s + t) = Set.Iic (s + t) := by
      ext u
      constructor
      · rintro (hu | hu)
        · have hst : s ≤ s + t := by
            simp
          exact hu.trans hst
        · exact hu.2
      · intro hu
        by_cases hus : u ≤ s
        · exact Or.inl hus
        · exact Or.inr ⟨lt_of_not_ge hus, hu⟩
    have hlebesgue : Set.Iic s ∪ Set.Ioc s (s + t) =
        Set.Iic (s + t) := hunion
    rw [← hlebesgue, lintegral_union measurableSet_Ioc hdisj]
  rw [hsplit]
  congr 1
  calc
    (∫⁻ u in Set.Ioc s (s + t), F u ∂lebesgueNNReal) =
        ∫⁻ u in Set.Ioc 0 t, F (u + s) ∂lebesgueNNReal :=
      Kallenberg.Internal.ErgodicTheory.setLIntegral_Ioc_add_eq F s t
    _ = ∫⁻ u in Set.Iic t, F (u + s) ∂lebesgueNNReal := by
      rw [restrict_Ioc_zero_eq_restrict_Iic t]
    _ = ∫⁻ u in Set.Iic t, (A.indicator (1 : ℝ → ℝ≥0∞)) ((ω.shift s).1 u) ∂lebesgueNNReal := by
      exact setLIntegral_congr_fun measurableSet_Iic fun _ _ ↦ rfl

/-- The density formula for a shifted path with a continuous occupation density. -/
private lemma isOccGood_shift_aux {ω : ContinuousPath ℝ} {ℓ : ℝ → ℝ≥0 → ℝ}
    (hℓcont : Continuous fun p : ℝ × ℝ≥0 ↦ ℓ p.1 p.2) (hℓnonneg : ∀ y t, 0 ≤ ℓ y t)
    (hℓocc : ∀ t, occ ω t = volume.withDensity fun y ↦ ENNReal.ofReal (ℓ y t)) (s : ℝ≥0) :
    Continuous (fun p : ℝ × ℝ≥0 ↦ ℓ p.1 (s + p.2) - ℓ p.1 s) ∧
      (∀ y t, 0 ≤ ℓ y (s + t) - ℓ y s) ∧
      ∀ t, occ (ω.shift s) t =
        volume.withDensity (fun y ↦ ENNReal.ofReal (ℓ y (s + t) - ℓ y s)) := by
  let ℓ' : ℝ → ℝ≥0 → ℝ := fun y t ↦ ℓ y (s + t) - ℓ y s
  have hℓ_s : Continuous fun y ↦ ℓ y s :=
    hℓcont.comp (continuous_id.prodMk continuous_const)
  have hℓ_st : Continuous fun p : ℝ × ℝ≥0 ↦ ℓ p.1 (s + p.2) :=
    hℓcont.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))
  have hℓ'_cont : Continuous fun p : ℝ × ℝ≥0 ↦ ℓ' p.1 p.2 :=
    Continuous.sub hℓ_st (hℓ_s.comp continuous_fst)
  have hf_meas : Measurable fun y : ℝ ↦ ENNReal.ofReal (ℓ y s) :=
    ENNReal.continuous_ofReal.measurable.comp hℓ_s.measurable
  have hℓ_le_all : ∀ (y : ℝ) (t : ℝ≥0), ℓ y s ≤ ℓ y (s + t) := by
    intro y t
    have hocc_le : occ ω s ≤ occ ω (s + t) := by
      rw [occ_add ω s t]
      exact le_add_of_nonneg_right bot_le
    have hg_meas : Measurable fun y : ℝ ↦ ENNReal.ofReal (ℓ y (s + t)) :=
      ENNReal.continuous_ofReal.measurable.comp
        ((hℓ_st.comp (continuous_id.prodMk continuous_const)).measurable)
    have hae_le : (fun y : ℝ ↦ ENNReal.ofReal (ℓ y s)) ≤ᵐ[volume]
        fun y : ℝ ↦ ENNReal.ofReal (ℓ y (s + t)) := by
      refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf_meas ?_
      intro B hB _
      rw [← withDensity_apply _ hB, ← withDensity_apply _ hB,
        ← hℓocc s, ← hℓocc (s + t)]
      exact hocc_le B
    have hae_ell : (fun y : ℝ ↦ ℓ y s) ≤ᵐ[volume] fun y : ℝ ↦ ℓ y (s + t) := by
      filter_upwards [hae_le] with y hy
      exact (ENNReal.ofReal_le_ofReal_iff (hℓnonneg y (s + t))).1 hy
    have hcont_st_fixed : Continuous fun y : ℝ ↦ ℓ y (s + t) :=
      hℓ_st.comp (continuous_id.prodMk continuous_const)
    have hclosed : IsClosed {y : ℝ | ℓ y s ≤ ℓ y (s + t)} :=
      isClosed_le hℓ_s hcont_st_fixed
    have hdense : Dense {y : ℝ | ℓ y s ≤ ℓ y (s + t)} :=
      MeasureTheory.Measure.dense_of_ae hae_ell
    have huniv : {y : ℝ | ℓ y s ≤ ℓ y (s + t)} = Set.univ := by
      rw [← hclosed.closure_eq, hdense.closure_eq]
    have hy : y ∈ ({y : ℝ | ℓ y s ≤ ℓ y (s + t)} : Set ℝ) := by
      rw [huniv]
      trivial
    exact hy
  have hℓ'_nonneg : ∀ y t, 0 ≤ ℓ' y t := by
    intro y t
    dsimp only [ℓ']
    linarith [hℓ_le_all y t]
  have hℓ'_occ : ∀ t, occ (ω.shift s) t =
      volume.withDensity fun y ↦ ENNReal.ofReal (ℓ' y t) := by
    intro t
    let f : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (ℓ y (s + t))
    let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (ℓ y s)
    let f' : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (ℓ' y t)
    have hfg : ∀ y, f y = g y + f' y := by
      intro y
      have hgf : g y ≤ f y := ENNReal.ofReal_le_ofReal (hℓ_le_all y t)
      have hsub : f' y = f y - g y := by
        dsimp only [f', f, g, ℓ']
        exact ENNReal.ofReal_sub _ (hℓnonneg y s)
      rw [hsub]
      exact (add_tsub_cancel_of_le hgf).symm
    refine Measure.ext fun B hB ↦ ?_
    have hocc_add := congrArg (fun μ : Measure ℝ ↦ μ B) (occ_add ω s t)
    rw [Measure.add_apply] at hocc_add
    have hint_f : (∫⁻ y in B, f y ∂volume) =
        (∫⁻ y in B, g y ∂volume) + ∫⁻ y in B, f' y ∂volume := by
      calc
        (∫⁻ y in B, f y ∂volume) = ∫⁻ y in B, (g y + f' y) ∂volume :=
          setLIntegral_congr_fun hB fun y _ ↦ hfg y
        _ = (∫⁻ y in B, g y ∂volume) + ∫⁻ y in B, f' y ∂volume :=
          lintegral_add_left hf_meas _
    calc
      occ (ω.shift s) t B = occ ω (s + t) B - occ ω s B := by
        rw [hocc_add]
        exact (ENNReal.add_sub_cancel_left (ne_of_lt (occ_apply_lt_top ω s B))).symm
      _ = (volume.withDensity f) B - (volume.withDensity g) B := by
        rw [hℓocc (s + t), hℓocc s]
      _ = (∫⁻ y in B, f y ∂volume) - (∫⁻ y in B, g y ∂volume) := by
        rw [withDensity_apply _ hB, withDensity_apply _ hB]
      _ = ∫⁻ y in B, f' y ∂volume := by
        have hgB_lt : (∫⁻ y in B, g y ∂volume) < ∞ := by
          rw [← withDensity_apply _ hB, ← hℓocc s]
          exact occ_apply_lt_top ω s B
        have hgB_ne : (∫⁻ y in B, g y ∂volume) ≠ ∞ := ne_of_lt hgB_lt
        rw [hint_f, ENNReal.add_sub_cancel_left hgB_ne]
      _ = (volume.withDensity f') B := by
        rw [withDensity_apply _ hB]
  exact ⟨hℓ'_cont, hℓ'_nonneg, hℓ'_occ⟩

/-- The shifted path of a path with a continuous occupation density has a continuous occupation
density, obtained by subtracting the density at the initial time. -/
theorem isOccGood_shift {ω : ContinuousPath ℝ} (hω : IsOccGood ω) (s : ℝ≥0) :
    IsOccGood (ω.shift s) := by
  obtain ⟨ℓ, hℓcont, hℓnonneg, hℓocc⟩ := hω
  exact ⟨fun y t ↦ ℓ y (s + t) - ℓ y s, isOccGood_shift_aux hℓcont hℓnonneg hℓocc s⟩

/-- The occupation density adds under a deterministic time shift for a path with a continuous
occupation density. -/
theorem occDensity_add {ω : ContinuousPath ℝ} (hω : IsOccGood ω) (y : ℝ) (s t : ℝ≥0) :
    occDensity y (s + t) ω = occDensity y s ω + occDensity y t (ω.shift s) := by
  obtain ⟨ℓ, hℓcont, hℓnonneg, hℓocc⟩ := hω
  have haux := isOccGood_shift_aux hℓcont hℓnonneg hℓocc s
  rw [occDensity_eq_of_isOccGood hℓcont hℓnonneg hℓocc y (s + t),
    occDensity_eq_of_isOccGood hℓcont hℓnonneg hℓocc y s,
    occDensity_eq_of_isOccGood haux.1 haux.2.1 haux.2.2 y t]
  ring

/-! ### Continuity, support and bounds of the occupation density -/

/-- The occupation measure at time `0` is zero. -/
theorem occ_zero (ω : ContinuousPath ℝ) : occ ω 0 = 0 := by
  have hIic : Set.Iic (0 : ℝ≥0) = {0} := by
    ext u
    simp
  have h0 : lebesgueNNReal (Set.Iic (0 : ℝ≥0)) = 0 := by
    rw [hIic]
    exact Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0
  rw [occ, Measure.restrict_eq_zero.mpr h0, Measure.map_zero]

/-- The occupation density vanishes at time `0`, for every path. -/
theorem occDensity_zero_time (y : ℝ) (ω : ContinuousPath ℝ) :
    occDensity y 0 ω = 0 := by
  unfold occDensity
  simp [occ_zero]

/-- For a good path, the occupation density is jointly continuous in the level and the time. -/
theorem continuous_occDensity_uncurry {ω : ContinuousPath ℝ} (hω : IsOccGood ω) :
    Continuous fun p : ℝ × ℝ≥0 ↦ occDensity p.1 p.2 ω :=
  ((isOccGood_iff ω).1 hω).1

/-- For a good path and fixed time, the occupation density is continuous in the level. -/
theorem continuous_occDensity_spatial {ω : ContinuousPath ℝ} (hω : IsOccGood ω) (t : ℝ≥0) :
    Continuous fun y : ℝ ↦ occDensity y t ω := by
  have hmap : Continuous fun y : ℝ ↦ (y, t) := by fun_prop
  exact Continuous.comp' (f := fun y : ℝ ↦ (y, t))
    (g := fun p : ℝ × ℝ≥0 ↦ occDensity p.1 p.2 ω)
    (continuous_occDensity_uncurry hω) hmap

/-- For a good path and fixed level, the occupation density is continuous in time. -/
theorem continuous_occDensity_time {ω : ContinuousPath ℝ} (hω : IsOccGood ω) (y : ℝ) :
    Continuous fun t : ℝ≥0 ↦ occDensity y t ω := by
  have hmap : Continuous fun t : ℝ≥0 ↦ (y, t) := by fun_prop
  exact Continuous.comp' (f := fun t : ℝ≥0 ↦ (y, t))
    (g := fun p : ℝ × ℝ≥0 ↦ occDensity p.1 p.2 ω)
    (continuous_occDensity_uncurry hω) hmap

/-- The occupation density of a good path vanishes outside the compact range of the path up to
the given time. -/
theorem occDensity_eq_zero_of_not_mem_image {ω : ContinuousPath ℝ} (hω : IsOccGood ω)
    {y : ℝ} {t : ℝ≥0} (hy : y ∉ ω.1 '' Set.Iic t) : occDensity y t ω = 0 := by
  obtain ⟨ℓ, hℓcont, hℓnonneg, hℓocc⟩ := hω
  let K : Set ℝ := ω.1 '' Set.Iic t
  have hKcompact : IsCompact K := by
    dsimp only [K]
    have hIic : Set.Icc (0 : ℝ≥0) t = Set.Iic t := by
      ext u
      simp
    rw [← hIic]
    exact isCompact_Icc.image ω.2
  have hKclosed : IsClosed K := hKcompact.isClosed
  have hℓ_t : Continuous fun x : ℝ ↦ ℓ x t := by
    exact hℓcont.comp (continuous_id.prodMk continuous_const)
  have hKc_meas : MeasurableSet Kᶜ := hKclosed.measurableSet.compl
  have hoccK : occ ω t Kᶜ = 0 := by
    rw [occ, Measure.map_apply ω.2.measurable hKc_meas, Measure.restrict_apply (ω.2.measurable hKc_meas)]
    have hempty : ω.1 ⁻¹' Kᶜ ∩ Set.Iic t = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hu hmem
      exact hu ⟨u, hmem, rfl⟩
    rw [hempty, measure_empty]
  have hint0 : ∫⁻ x in Kᶜ, ENNReal.ofReal (ℓ x t) ∂volume = 0 := by
    rw [← withDensity_apply _ hKc_meas, ← hℓocc t]
    exact hoccK
  have hof_meas : AEMeasurable (fun x : ℝ ↦ ENNReal.ofReal (ℓ x t)) volume :=
    (ENNReal.continuous_ofReal.measurable.comp hℓ_t.measurable).aemeasurable
  have hae_of : (fun x : ℝ ↦ ENNReal.ofReal (ℓ x t)) =ᵐ[volume.restrict Kᶜ] 0 :=
    (lintegral_eq_zero_iff' hof_meas.restrict).1 hint0
  have hae_real : (fun x : ℝ ↦ ℓ x t) =ᵐ[volume.restrict Kᶜ] 0 := by
    filter_upwards [hae_of] with x hx
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 hx) (hℓnonneg x t)
  have hzeroOn : Set.EqOn (fun x : ℝ ↦ ℓ x t) 0 Kᶜ :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hae_real hKclosed.isOpen_compl
      hℓ_t.continuousOn continuousOn_const
  have hℓy : ℓ y t = 0 := hzeroOn hy
  rw [occDensity_eq_of_isOccGood hℓcont hℓnonneg hℓocc y t, hℓy]

/-- For a good path, the occupation density in the spatial variable has compact support. -/
theorem hasCompactSupport_occDensity {ω : ContinuousPath ℝ} (hω : IsOccGood ω) (t : ℝ≥0) :
    HasCompactSupport fun y : ℝ ↦ occDensity y t ω := by
  have hIic : Set.Icc (0 : ℝ≥0) t = Set.Iic t := by
    ext u
    simp
  have hKcompact : IsCompact (ω.1 '' Set.Iic t) := by
    rw [← hIic]
    exact isCompact_Icc.image ω.2
  have hsupp : Function.support (fun y : ℝ ↦ occDensity y t ω) ⊆ ω.1 '' Set.Iic t := by
    intro y hy
    by_contra hyK
    exact hy (occDensity_eq_zero_of_not_mem_image hω hyK)
  exact HasCompactSupport.of_support_subset_isCompact hKcompact hsupp

/-- For a good path, the occupation density is nondecreasing in time. -/
theorem occDensity_mono {ω : ContinuousPath ℝ} (hω : IsOccGood ω) (y : ℝ) {s t : ℝ≥0}
    (hst : s ≤ t) : occDensity y s ω ≤ occDensity y t ω := by
  have h := occDensity_add hω y s (t - s)
  rw [add_tsub_cancel_of_le hst] at h
  rw [h]
  exact le_add_of_nonneg_right (occDensity_nonneg y (t - s) (ω.shift s))

/-- On a bounded time interval, the occupation density of a good path is uniformly bounded in the
level and the time. -/
theorem exists_bound_occDensity {ω : ContinuousPath ℝ} (hω : IsOccGood ω) (t : ℝ≥0) :
    ∃ M : ℝ, ∀ y : ℝ, ∀ s : ℝ≥0, s ≤ t → occDensity y s ω ≤ M := by
  obtain ⟨C, hC⟩ := (continuous_occDensity_spatial hω t).bounded_above_of_compact_support
    (hasCompactSupport_occDensity hω t)
  refine ⟨C, fun y s hs ↦ ?_⟩
  have hle := occDensity_mono hω y hs
  have hCy : ‖occDensity y t ω‖ ≤ C := hC y
  rw [Real.norm_of_nonneg (occDensity_nonneg y t ω)] at hCy
  exact hle.trans hCy

/-! ### The time measure of the occupation density is carried by the level set -/

/-- For a good path, the measure `d(occDensity y · ω)` is carried by the times at which the path
visits the level `y`. -/
theorem pathMeasure_occDensity_compl_eq_zero_of_isOccGood {ω : ContinuousPath ℝ}
    (hω : IsOccGood ω) (y : ℝ) :
    pathMeasure (fun t : ℝ≥0 ↦ occDensity y t ω) {t : ℝ≥0 | ω.1 t = y}ᶜ = 0 := by
  refine pathMeasure_compl_eq_zero_of_forall_eq ω.2 (fun s t hst ↦ occDensity_mono hω y hst)
    (continuous_occDensity_time hω y) ?_
  intro p r hpr hne
  have hshift : IsOccGood (ω.shift p) := isOccGood_shift hω p
  have hy : y ∉ (ω.shift p).1 '' Set.Iic (r - p) := by
    rintro ⟨u, hu, hyu⟩
    have hpu : p ≤ u + p := by
      simp [add_comm]
    have hup : u + p ≤ r := by
      have h1 : u + p ≤ (r - p) + p := add_le_add_left hu p
      have h2 : (r - p) + p = r := by
        rw [add_comm, add_tsub_cancel_of_le hpr]
      simpa [h2] using h1
    have hval : ω.1 (u + p) = y := by
      simpa only [ContinuousPath.shift, shiftPath] using hyu
    exact hne (u + p) ⟨hpu, hup⟩ hval
  have hzero : occDensity y (r - p) (ω.shift p) = 0 :=
    occDensity_eq_zero_of_not_mem_image hshift hy
  have hadd := occDensity_add hω y p (r - p)
  rw [add_tsub_cancel_of_le hpr] at hadd
  rw [hadd, hzero, add_zero]

/-! ### Translation invariance -/

/-- Translating a continuous path by `z` pushes its occupation measure forward by translation by
`z`. -/
private lemma occ_translatePath_apply (ω : ContinuousPath ℝ) (z : ℝ) (t : ℝ≥0)
    {A : Set ℝ} (hA : MeasurableSet A) :
    occ (translatePath z ω) t A = occ ω t ((fun x : ℝ ↦ z + x) ⁻¹' A) := by
  rw [occ, occ]
  have hfun : (translatePath z ω).1 = (fun x : ℝ ↦ z + x) ∘ ω.1 := rfl
  rw [hfun, ← Measure.map_map (measurable_const_add z) ω.2.measurable,
    Measure.map_apply (measurable_const_add z) hA]

/-- The preimage under translation by `z` of `[y, y + h)` is `[y - z, y - z + h)`. -/
private lemma preimage_add_Ico (z y h : ℝ) :
    (fun x : ℝ ↦ z + x) ⁻¹' Set.Ico y (y + h) = Set.Ico (y - z) (y - z + h) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- The occupation density is translation invariant, for every continuous path. -/
theorem occDensity_translatePath (y : ℝ) (t : ℝ≥0) (z : ℝ) (ω : ContinuousPath ℝ) :
    occDensity y t (translatePath z ω) = occDensity (y - z) t ω := by
  unfold occDensity
  have hfun : (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ n *
      occ (translatePath z ω) t (Set.Ico y (y + ((2 : ℝ)⁻¹) ^ n))) =
      fun n : ℕ ↦ (2 : ℝ≥0∞) ^ n *
        occ ω t (Set.Ico (y - z) (y - z + ((2 : ℝ)⁻¹) ^ n)) := by
    funext n
    rw [occ_translatePath_apply ω z t measurableSet_Ico,
      preimage_add_Ico z y (((2 : ℝ)⁻¹) ^ n)]
  rw [hfun]

/-- Translation of a continuous path preserves the existence of a continuous occupation
density. -/
theorem isOccGood_translatePath {ω : ContinuousPath ℝ} (hω : IsOccGood ω) (z : ℝ) :
    IsOccGood (translatePath z ω) := by
  obtain ⟨ℓ, hℓcont, hℓnonneg, hℓocc⟩ := hω
  let ℓ' : ℝ → ℝ≥0 → ℝ := fun y t ↦ ℓ (y - z) t
  have hℓ'_cont : Continuous fun p : ℝ × ℝ≥0 ↦ ℓ' p.1 p.2 := by
    have hmap : Continuous fun p : ℝ × ℝ≥0 ↦ (p.1 - z, p.2) := by fun_prop
    exact Continuous.comp' (f := fun p : ℝ × ℝ≥0 ↦ (p.1 - z, p.2))
      (g := fun q : ℝ × ℝ≥0 ↦ ℓ q.1 q.2) hℓcont hmap
  have hℓ'_nonneg : ∀ y t, 0 ≤ ℓ' y t := fun y t ↦ hℓnonneg (y - z) t
  have hℓ'_occ : ∀ t, occ (translatePath z ω) t =
      volume.withDensity fun y ↦ ENNReal.ofReal (ℓ' y t) := by
    intro t
    let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (ℓ x t)
    let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (ℓ' y t)
    refine Measure.ext fun B hB ↦ ?_
    have hpre : MeasurableSet ((fun x : ℝ ↦ z + x) ⁻¹' B) :=
      measurableSet_preimage (measurable_const_add z) hB
    have hL : occ (translatePath z ω) t B =
        ∫⁻ x, (B.indicator g) (z + x) ∂volume := by
      calc
        occ (translatePath z ω) t B = occ ω t ((fun x : ℝ ↦ z + x) ⁻¹' B) :=
          occ_translatePath_apply ω z t hB
        _ = (volume.withDensity f) ((fun x : ℝ ↦ z + x) ⁻¹' B) := by rw [hℓocc t]
        _ = ∫⁻ x in (fun x : ℝ ↦ z + x) ⁻¹' B, f x ∂volume :=
          withDensity_apply f hpre
        _ = ∫⁻ x, ((fun x : ℝ ↦ z + x) ⁻¹' B).indicator f x ∂volume :=
          (lintegral_indicator hpre f).symm
        _ = ∫⁻ x, (B.indicator g) (z + x) ∂volume := by
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : z + x ∈ B
          · have hxpre : x ∈ (fun x : ℝ ↦ z + x) ⁻¹' B := hx
            simp only [Set.indicator_of_mem hxpre, Set.indicator_of_mem hx, f, g, ℓ']
            congr 2
            ring
          · have hxpre : x ∉ (fun x : ℝ ↦ z + x) ⁻¹' B := hx
            simp only [Set.indicator_of_notMem hxpre, Set.indicator_of_notMem hx]
    have hR : (volume.withDensity g) B = ∫⁻ x, (B.indicator g) (z + x) ∂volume := by
      rw [withDensity_apply g hB, ← lintegral_indicator hB g]
      exact (lintegral_add_left_eq_self (B.indicator g) z).symm
    rw [hL, hR]
  exact ⟨ℓ', hℓ'_cont, hℓ'_nonneg, hℓ'_occ⟩

/-- Translation of a continuous path preserves and reflects the existence of a continuous
occupation density. -/
theorem isOccGood_translatePath_iff (z : ℝ) (ω : ContinuousPath ℝ) :
    IsOccGood (translatePath z ω) ↔ IsOccGood ω := by
  constructor
  · intro h
    have h' := isOccGood_translatePath h (-z)
    have hpath : translatePath (-z) (translatePath z ω) = ω := by
      rw [translatePath_translatePath, neg_add_cancel, translatePath_zero]
      rfl
    rwa [hpath] at h'
  · exact fun h ↦ isOccGood_translatePath h z

/-! ### Measurability of the occupation density -/

set_option linter.style.haveILetI false in
/-- For fixed time `t`, the mass of an interval `[y, y + h)` under the occupation measure is
measurable in `(y, ω)` for the product of the Borel σ-field in `y` and `𝓕_t` in `ω`. -/
private lemma measurable_occ_Ico (t : ℝ≥0) (h : ℝ) :
    Measurable[(inferInstance : MeasurableSpace ℝ).prod
      (Filtration.pathRightCont (S := ℝ) Continuous t)]
      (fun p : ℝ × ContinuousPath ℝ ↦ occ p.2 t (Set.Ico p.1 (p.1 + h))) := by
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath ℝ)) :=
    Filtration.pathRightCont (S := ℝ) Continuous
  let mP : MeasurableSpace (ℝ × ContinuousPath ℝ) :=
    (inferInstance : MeasurableSpace ℝ).prod (𝓕 t)
  let mTP : MeasurableSpace (ℝ≥0 × (ℝ × ContinuousPath ℝ)) :=
    (inferInstance : MeasurableSpace ℝ≥0).prod mP
  letI : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let u : ℝ≥0 → ℝ × ContinuousPath ℝ → ℝ := fun s p ↦ p.2.1 (min s t)
  have hu_cont : ∀ p : ℝ × ContinuousPath ℝ, Continuous fun s : ℝ≥0 ↦ u s p := by
    intro p
    have hmin : Continuous fun s : ℝ≥0 ↦ min s t := continuous_id.min continuous_const
    exact p.2.2.comp hmin
  have hsndP : @Measurable (ℝ × ContinuousPath ℝ) (ContinuousPath ℝ) mP (𝓕 t) Prod.snd :=
    @measurable_snd ℝ (ContinuousPath ℝ) (inferInstance : MeasurableSpace ℝ) (𝓕 t)
  have hu_meas : ∀ s : ℝ≥0,
      @Measurable (ℝ × ContinuousPath ℝ) ℝ mP (inferInstance : MeasurableSpace ℝ) (u s) := by
    intro s
    have hadapt : Measurable[𝓕 (min s t)] fun ω : ContinuousPath ℝ ↦ ω.1 (min s t) :=
      adapted_pathRightCont (min s t)
    have hle : 𝓕 (min s t) ≤ 𝓕 t := 𝓕.mono (min_le_right s t)
    have hmono : Measurable[𝓕 t] fun ω : ContinuousPath ℝ ↦ ω.1 (min s t) :=
      Measurable.mono hadapt hle le_rfl
    have hcomp : @Measurable (ℝ × ContinuousPath ℝ) ℝ mP
        (inferInstance : MeasurableSpace ℝ) (fun p : ℝ × ContinuousPath ℝ ↦ p.2.1 (min s t)) := by
      have h := @Measurable.comp (ℝ × ContinuousPath ℝ) (ContinuousPath ℝ) ℝ
        mP (𝓕 t) (inferInstance : MeasurableSpace ℝ)
        (fun ω : ContinuousPath ℝ ↦ ω.1 (min s t)) Prod.snd hmono hsndP
      convert h using 1
      funext p
      rfl
    exact hcomp
  have huncurry : @Measurable (ℝ≥0 × (ℝ × ContinuousPath ℝ)) ℝ mTP
      (inferInstance : MeasurableSpace ℝ) (Function.uncurry u) :=
    measurable_uncurry_of_continuous_of_measurable (m := mP) (u := u) hu_cont hu_meas
  let I : ℝ × ℝ → ℝ≥0∞ := fun r ↦
    (Set.Ico r.1 (r.1 + h)).indicator (1 : ℝ → ℝ≥0∞) r.2
  have hI : Measurable I := by
    have hset : MeasurableSet {r : ℝ × ℝ | r.2 ∈ Set.Ico r.1 (r.1 + h)} := by
      have h1 : MeasurableSet {r : ℝ × ℝ | r.1 ≤ r.2} :=
        measurableSet_le measurable_fst measurable_snd
      have h2 : MeasurableSet {r : ℝ × ℝ | r.2 < r.1 + h} :=
        measurableSet_lt measurable_snd (measurable_fst.add measurable_const)
      convert h1.inter h2 using 1
      ext r
      simp [Set.mem_Ico]
    have hind : Measurable fun r : ℝ × ℝ ↦
        ({r : ℝ × ℝ | r.2 ∈ Set.Ico r.1 (r.1 + h)}).indicator
          (1 : ℝ × ℝ → ℝ≥0∞) r :=
      measurable_const.indicator hset
    convert hind using 1
    funext r
    by_cases hr : r.2 ∈ Set.Ico r.1 (r.1 + h)
    · have hrmem : r ∈ {r : ℝ × ℝ | r.2 ∈ Set.Ico r.1 (r.1 + h)} := hr
      rw [Set.indicator_of_mem hrmem]
      simp only [I]
      rw [Set.indicator_of_mem hr]
      simp
    · have hrmem : r ∉ {r : ℝ × ℝ | r.2 ∈ Set.Ico r.1 (r.1 + h)} := hr
      rw [Set.indicator_of_notMem hrmem]
      simp only [I]
      rw [Set.indicator_of_notMem hr]
  have hq2 : @Measurable (ℝ≥0 × (ℝ × ContinuousPath ℝ)) (ℝ × ContinuousPath ℝ)
      mTP mP Prod.snd :=
    @measurable_snd ℝ≥0 (ℝ × ContinuousPath ℝ) (inferInstance : MeasurableSpace ℝ≥0) mP
  have hfstP : @Measurable (ℝ × ContinuousPath ℝ) ℝ mP
      (inferInstance : MeasurableSpace ℝ) Prod.fst :=
    @measurable_fst ℝ (ContinuousPath ℝ) (inferInstance : MeasurableSpace ℝ) (𝓕 t)
  have hq21 : @Measurable (ℝ≥0 × (ℝ × ContinuousPath ℝ)) ℝ mTP
      (inferInstance : MeasurableSpace ℝ) (fun q : ℝ≥0 × (ℝ × ContinuousPath ℝ) ↦ q.2.1) := by
    have h := @Measurable.comp (ℝ≥0 × (ℝ × ContinuousPath ℝ)) (ℝ × ContinuousPath ℝ) ℝ
      mTP mP (inferInstance : MeasurableSpace ℝ) Prod.fst Prod.snd hfstP hq2
    convert h using 1
    funext q
    rfl
  have hpair : @Measurable (ℝ≥0 × (ℝ × ContinuousPath ℝ)) (ℝ × ℝ) mTP
      ((inferInstance : MeasurableSpace ℝ).prod (inferInstance : MeasurableSpace ℝ))
      (fun q : ℝ≥0 × (ℝ × ContinuousPath ℝ) ↦
        ((q.2).1, q.2.2.1 (min q.1 t))) :=
    @Measurable.prodMk (ℝ≥0 × (ℝ × ContinuousPath ℝ)) mTP ℝ ℝ
      (inferInstance : MeasurableSpace ℝ) (inferInstance : MeasurableSpace ℝ)
      (fun q : ℝ≥0 × (ℝ × ContinuousPath ℝ) ↦ q.2.1)
      (fun q : ℝ≥0 × (ℝ × ContinuousPath ℝ) ↦ q.2.2.1 (min q.1 t)) hq21 huncurry
  have hIcomp : @Measurable (ℝ≥0 × (ℝ × ContinuousPath ℝ)) ℝ≥0∞ mTP
      (inferInstance : MeasurableSpace ℝ≥0∞)
      (fun q : ℝ≥0 × (ℝ × ContinuousPath ℝ) ↦ I ((q.2).1, q.2.2.1 (min q.1 t))) :=
    @Measurable.comp (ℝ≥0 × (ℝ × ContinuousPath ℝ)) (ℝ × ℝ) ℝ≥0∞ mTP
      ((inferInstance : MeasurableSpace ℝ).prod (inferInstance : MeasurableSpace ℝ))
      (inferInstance : MeasurableSpace ℝ≥0∞)
      I (fun q : ℝ≥0 × (ℝ × ContinuousPath ℝ) ↦
        ((q.2).1, q.2.2.1 (min q.1 t))) hI hpair
  let J : ℝ≥0 × (ℝ × ContinuousPath ℝ) → ℝ≥0∞ := fun q ↦
    I ((q.2).1, q.2.2.1 (min q.1 t))
  have hJ : @Measurable (ℝ≥0 × (ℝ × ContinuousPath ℝ)) ℝ≥0∞ mTP
      (inferInstance : MeasurableSpace ℝ≥0∞) J := by
    simpa only [J] using hIcomp
  let S : Set (ℝ≥0 × (ℝ × ContinuousPath ℝ)) := {q | q.1 ∈ Set.Iic t}
  have hfstT : @Measurable (ℝ≥0 × (ℝ × ContinuousPath ℝ)) ℝ≥0 mTP
      (inferInstance : MeasurableSpace ℝ≥0) Prod.fst :=
    @measurable_fst ℝ≥0 (ℝ × ContinuousPath ℝ) (inferInstance : MeasurableSpace ℝ≥0) mP
  have hS : @MeasurableSet (ℝ≥0 × (ℝ × ContinuousPath ℝ)) mTP S := by
    exact @measurableSet_preimage (ℝ≥0 × (ℝ × ContinuousPath ℝ)) ℝ≥0
      Prod.fst mTP (inferInstance : MeasurableSpace ℝ≥0) (Set.Iic t) hfstT measurableSet_Iic
  have hJind : @Measurable (ℝ≥0 × (ℝ × ContinuousPath ℝ)) ℝ≥0∞ mTP
      (inferInstance : MeasurableSpace ℝ≥0∞) (S.indicator J) :=
    @Measurable.indicator (ℝ≥0 × (ℝ × ContinuousPath ℝ)) ℝ≥0∞ S J mTP
      (inferInstance : MeasurableSpace ℝ≥0∞) (inferInstance : Zero ℝ≥0∞) hJ hS
  have hIntMeas : @Measurable (ℝ × ContinuousPath ℝ) ℝ≥0∞ mP
      (inferInstance : MeasurableSpace ℝ≥0∞)
      (fun p : ℝ × ContinuousPath ℝ ↦
        ∫⁻ s : ℝ≥0, (S.indicator J) (s, p) ∂lebesgueNNReal) :=
    @Measurable.lintegral_prod_left' ℝ≥0 (ℝ × ContinuousPath ℝ)
      (inferInstance : MeasurableSpace ℝ≥0) mP lebesgueNNReal
      (inferInstance : SFinite lebesgueNNReal) (S.indicator J) hJind
  have hIntEq (p : ℝ × ContinuousPath ℝ) :
      (∫⁻ s : ℝ≥0, (S.indicator J) (s, p) ∂lebesgueNNReal) =
        occ p.2 t (Set.Ico p.1 (p.1 + h)) := by
    have h1 : (fun s : ℝ≥0 ↦ (S.indicator J) (s, p)) =
        (Set.Iic t).indicator (fun s : ℝ≥0 ↦
          (Set.Ico p.1 (p.1 + h)).indicator (1 : ℝ → ℝ≥0∞) (p.2.1 s)) := by
      funext s
      by_cases hs : s ∈ Set.Iic t
      · have hmem : (s, p) ∈ S := hs
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hs]
        dsimp only [J, I]
        have hs' : s ≤ t := hs
        have hmin : min s t = s := min_eq_left hs'
        rw [hmin]
      · have hmem : (s, p) ∉ S := by simpa [S] using hs
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hs]
    rw [h1, lintegral_indicator measurableSet_Iic (fun s : ℝ≥0 ↦
      (Set.Ico p.1 (p.1 + h)).indicator (1 : ℝ → ℝ≥0∞) (p.2.1 s))]
    exact (occ_apply_eq_lintegral p.2 t measurableSet_Ico).symm
  have hEqFun : (fun p : ℝ × ContinuousPath ℝ ↦
      ∫⁻ s : ℝ≥0, (S.indicator J) (s, p) ∂lebesgueNNReal) =
        fun p : ℝ × ContinuousPath ℝ ↦ occ p.2 t (Set.Ico p.1 (p.1 + h)) :=
    funext hIntEq
  rw [← hEqFun]
  exact hIntMeas

/-- For fixed time `t`, the occupation density is measurable in `(y, ω)` for the product of the
Borel σ-field in the level and the σ-field `𝓕_t` of the continuous-path filtration. -/
theorem measurable_occDensity_prod (t : ℝ≥0) :
    Measurable[(inferInstance : MeasurableSpace ℝ).prod
      (Filtration.pathRightCont (S := ℝ) Continuous t)]
      (fun p : ℝ × ContinuousPath ℝ ↦ occDensity p.1 t p.2) := by
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath ℝ)) :=
    Filtration.pathRightCont (S := ℝ) Continuous
  let mP : MeasurableSpace (ℝ × ContinuousPath ℝ) :=
    (inferInstance : MeasurableSpace ℝ).prod (𝓕 t)
  have hG (n : ℕ) : @Measurable (ℝ × ContinuousPath ℝ) ℝ≥0∞ mP
      (inferInstance : MeasurableSpace ℝ≥0∞)
      (fun p : ℝ × ContinuousPath ℝ ↦
        (2 : ℝ≥0∞) ^ n * occ p.2 t (Set.Ico p.1 (p.1 + ((2 : ℝ)⁻¹) ^ n))) := by
    have hbase : @Measurable (ℝ × ContinuousPath ℝ) ℝ≥0∞ mP
        (inferInstance : MeasurableSpace ℝ≥0∞)
        (fun p : ℝ × ContinuousPath ℝ ↦
          occ p.2 t (Set.Ico p.1 (p.1 + ((2 : ℝ)⁻¹) ^ n))) :=
      measurable_occ_Ico t (((2 : ℝ)⁻¹) ^ n)
    exact hbase.const_mul ((2 : ℝ≥0∞) ^ n)
  have hlim : @Measurable (ℝ × ContinuousPath ℝ) ℝ≥0∞ mP
      (inferInstance : MeasurableSpace ℝ≥0∞)
      (fun p : ℝ × ContinuousPath ℝ ↦
        limsup (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ n *
          occ p.2 t (Set.Ico p.1 (p.1 + ((2 : ℝ)⁻¹) ^ n))) atTop) :=
    Measurable.limsup hG
  have hto : @Measurable (ℝ × ContinuousPath ℝ) ℝ mP
      (inferInstance : MeasurableSpace ℝ)
      (fun p : ℝ × ContinuousPath ℝ ↦
        ENNReal.toReal (limsup (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ n *
          occ p.2 t (Set.Ico p.1 (p.1 + ((2 : ℝ)⁻¹) ^ n))) atTop)) :=
    @Measurable.comp (ℝ × ContinuousPath ℝ) ℝ≥0∞ ℝ mP
      (inferInstance : MeasurableSpace ℝ≥0∞) (inferInstance : MeasurableSpace ℝ)
      ENNReal.toReal
      (fun p : ℝ × ContinuousPath ℝ ↦
        limsup (fun n : ℕ ↦ (2 : ℝ≥0∞) ^ n *
          occ p.2 t (Set.Ico p.1 (p.1 + ((2 : ℝ)⁻¹) ^ n))) atTop)
      ENNReal.measurable_toReal hlim
  convert hto using 1
  funext p
  rfl

/-- For fixed time `t`, the occupation density is measurable in `(y, ω)` for the full product
σ-field. -/
theorem measurable_occDensity_prod_univ (t : ℝ≥0) :
    Measurable fun p : ℝ × ContinuousPath ℝ ↦ occDensity p.1 t p.2 := by
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath ℝ)) :=
    Filtration.pathRightCont (S := ℝ) Continuous
  have hle : (inferInstance : MeasurableSpace ℝ).prod (𝓕 t) ≤
      (inferInstance : MeasurableSpace ℝ).prod
        (inferInstance : MeasurableSpace (ContinuousPath ℝ)) := by
    unfold MeasurableSpace.prod
    exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (𝓕.le t))
  exact Measurable.mono (measurable_occDensity_prod t) hle le_rfl

/-- For fixed level `y`, the process `(t, ω) ↦ occDensity y t ω` is adapted to the continuous-path
filtration. -/
theorem adapted_occDensity (y : ℝ) :
    Adapted (Filtration.pathRightCont (S := ℝ) Continuous)
      (fun (t : ℝ≥0) (ω : ContinuousPath ℝ) ↦ occDensity y t ω) := by
  intro t
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath ℝ)) :=
    Filtration.pathRightCont (S := ℝ) Continuous
  let mP : MeasurableSpace (ℝ × ContinuousPath ℝ) :=
    (inferInstance : MeasurableSpace ℝ).prod (𝓕 t)
  have hprod : @Measurable (ℝ × ContinuousPath ℝ) ℝ mP
      (inferInstance : MeasurableSpace ℝ)
      (fun p : ℝ × ContinuousPath ℝ ↦ occDensity p.1 t p.2) :=
    measurable_occDensity_prod t
  have hmk : @Measurable (ContinuousPath ℝ) (ℝ × ContinuousPath ℝ) (𝓕 t) mP
      (fun ω : ContinuousPath ℝ ↦ (y, ω)) :=
    @Measurable.prodMk (ContinuousPath ℝ) (𝓕 t) ℝ (ContinuousPath ℝ)
      (inferInstance : MeasurableSpace ℝ) (𝓕 t)
      (fun _ : ContinuousPath ℝ ↦ y) id measurable_const measurable_id
  have hcomp : @Measurable (ContinuousPath ℝ) ℝ (𝓕 t)
      (inferInstance : MeasurableSpace ℝ) (fun ω : ContinuousPath ℝ ↦ occDensity y t ω) := by
    have h := @Measurable.comp (ContinuousPath ℝ) (ℝ × ContinuousPath ℝ) ℝ
      (𝓕 t) mP (inferInstance : MeasurableSpace ℝ)
      (fun p : ℝ × ContinuousPath ℝ ↦ occDensity p.1 t p.2)
      (fun ω : ContinuousPath ℝ ↦ (y, ω)) hprod hmk
    convert h using 1
    funext ω
    rfl
  exact hcomp
