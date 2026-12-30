/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.BackwardEquation
public import Mathlib.Probability.Independence.InfinitePi

/-! # Auxiliary results ([kallenberg2021], 13.16 (i) and (ii))

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.BinarySplitting`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.JumpProcess

/-! ### Existence of the critical binary splitting variables -/

/-- The Bernoulli law on `Bool` giving probability `1/2` to each value. -/
private noncomputable def bernoulliHalf : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance isProbabilityMeasure_bernoulliHalf : IsProbabilityMeasure bernoulliHalf where
  measure_univ := by
    simp [bernoulliHalf, one_div]
    rw [← ENNReal.coe_inv_two, ← ENNReal.coe_add, ENNReal.coe_eq_one]
    norm_num

private lemma bernoulliHalf_true : bernoulliHalf {true} = 1 / 2 := by
  simp [bernoulliHalf]

private instance isProbabilityMeasure_expMeasure_two : IsProbabilityMeasure (expMeasure (2 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

/-- Product law of the life lengths of the individuals of the splitting tree. -/
private noncomputable def splittingLifeMeasure : Measure (List Bool → ℝ) :=
  Measure.infinitePi fun _ : List Bool => expMeasure (2 : ℝ)

private instance isProbabilityMeasure_splittingLifeMeasure :
    IsProbabilityMeasure splittingLifeMeasure where
  measure_univ := by
    unfold splittingLifeMeasure
    exact measure_univ

/-- Product law of the splitting indicators of the individuals of the splitting tree. -/
private noncomputable def splittingSplitMeasure : Measure (List Bool → Bool) :=
  Measure.infinitePi fun _ : List Bool => bernoulliHalf

private instance isProbabilityMeasure_splittingSplitMeasure :
    IsProbabilityMeasure splittingSplitMeasure where
  measure_univ := by
    unfold splittingSplitMeasure
    exact measure_univ

/-- Independence of a family on the first factor of a product probability space. -/
private lemma iIndepFun_fst_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {X : ∀ i, Ω₁ → β i}
    (hX : iIndepFun X μ₁) (hmeas : ∀ i, Measurable (X i)) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) => X i ω.1) (μ₁.prod μ₂) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
  have h1 : (μ₁.prod μ₂).map (fun ω : Ω₁ × Ω₂ => fun i => X i ω.1) =
      μ₁.map (fun x i => X i x) := by
    rw [show (fun ω : Ω₁ × Ω₂ => fun i => X i ω.1) =
      (fun x i => X i x) ∘ Prod.fst from rfl]
    rw [← Measure.map_map (measurable_pi_iff.2 hmeas) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
  rw [h1, (iIndepFun_iff_map_fun_eq_infinitePi_map hmeas).1 hX]
  congr 1
  funext i
  rw [show (fun ω : Ω₁ × Ω₂ => X i ω.1) = X i ∘ Prod.fst from rfl]
  rw [← Measure.map_map (hmeas i) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

/-- Independence of a family on the second factor of a product probability space. -/
private lemma iIndepFun_snd_prod {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {ι : Type*} {β : ι → Type*} [∀ i, MeasurableSpace (β i)] {X : ∀ i, Ω₂ → β i}
    (hX : iIndepFun X μ₂) (hmeas : ∀ i, Measurable (X i)) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) => X i ω.2) (μ₁.prod μ₂) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
  have h1 : (μ₁.prod μ₂).map (fun ω : Ω₁ × Ω₂ => fun i => X i ω.2) =
      μ₂.map (fun x i => X i x) := by
    rw [show (fun ω : Ω₁ × Ω₂ => fun i => X i ω.2) =
      (fun x i => X i x) ∘ Prod.snd from rfl]
    rw [← Measure.map_map (measurable_pi_iff.2 hmeas) measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul]
  rw [h1, (iIndepFun_iff_map_fun_eq_infinitePi_map hmeas).1 hX]
  congr 1
  funext i
  rw [show (fun ω : Ω₁ × Ω₂ => X i ω.2) = X i ∘ Prod.snd from rfl]
  rw [← Measure.map_map (hmeas i) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

/-- The variables of a critical, unit rate binary splitting process exist. -/
theorem exists_isCriticalSplitting :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (L : List Bool → Ω → ℝ)
      (D : List Bool → Ω → Bool), IsProbabilityMeasure P ∧ IsCriticalSplitting L D P := by
  refine ⟨(List Bool → ℝ) × (List Bool → Bool), inferInstance,
    splittingLifeMeasure.prod splittingSplitMeasure,
    fun u ω => ω.1 u, fun u ω => ω.2 u, inferInstance, ?_⟩
  refine
    { measurable_life := fun u => (measurable_pi_apply u).comp measurable_fst
      measurable_split := fun u => (measurable_pi_apply u).comp measurable_snd
      hasLaw_life := fun u => ?_
      measure_split := fun u => ?_
      iIndepFun_life := ?_
      iIndepFun_split := ?_
      indepFun := ?_ }
  · refine ⟨((measurable_pi_apply u).comp measurable_fst).aemeasurable, ?_⟩
    change (splittingLifeMeasure.prod splittingSplitMeasure).map
      ((fun x : List Bool → ℝ => x u) ∘ Prod.fst) = expMeasure (2 : ℝ)
    rw [← Measure.map_map (measurable_pi_apply u) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
    exact Measure.infinitePi_map_eval _ u
  · have hmeas : Measurable (fun ω : (List Bool → ℝ) × (List Bool → Bool) => ω.2 u) :=
      (measurable_pi_apply u).comp measurable_snd
    have hmap : (splittingLifeMeasure.prod splittingSplitMeasure).map
        (fun ω : (List Bool → ℝ) × (List Bool → Bool) => ω.2 u) = bernoulliHalf := by
      change (splittingLifeMeasure.prod splittingSplitMeasure).map
        ((fun x : List Bool → Bool => x u) ∘ Prod.snd) = bernoulliHalf
      rw [← Measure.map_map (measurable_pi_apply u) measurable_snd,
        Measure.map_snd_prod, measure_univ, one_smul]
      exact Measure.infinitePi_map_eval _ u
    rw [show {ω : (List Bool → ℝ) × (List Bool → Bool) | ω.2 u = true} =
      (fun ω : (List Bool → ℝ) × (List Bool → Bool) => ω.2 u) ⁻¹' {true} from rfl,
      ← Measure.map_apply hmeas (measurableSet_singleton true), hmap, bernoulliHalf_true]
  · have h : iIndepFun (fun (i : List Bool) (x : List Bool → ℝ) => x i) splittingLifeMeasure :=
      iIndepFun_infinitePi (P := fun _ : List Bool => expMeasure (2 : ℝ))
        (X := fun _ : List Bool => (id : ℝ → ℝ)) (fun _ => measurable_id)
    exact iIndepFun_fst_prod (μ₂ := splittingSplitMeasure) h (fun i => measurable_pi_apply i)
  · have h : iIndepFun (fun (i : List Bool) (x : List Bool → Bool) => x i)
        splittingSplitMeasure :=
      iIndepFun_infinitePi (P := fun _ : List Bool => bernoulliHalf)
        (X := fun _ : List Bool => (id : Bool → Bool)) (fun _ => measurable_id)
    exact iIndepFun_snd_prod (μ₁ := splittingLifeMeasure) h (fun i => measurable_pi_apply i)
  · have h := indepFun_prod (μ := splittingLifeMeasure) (ν := splittingSplitMeasure)
      (X := id) (Y := id) measurable_id measurable_id
    exact h.comp
      (φ := fun (x : List Bool → ℝ) => fun u => x u)
      (ψ := fun (x : List Bool → Bool) => fun u => x u)
      (measurable_pi_iff.2 fun _ => measurable_pi_apply _)
      (measurable_pi_iff.2 fun _ => measurable_pi_apply _)

/-! ### The explicit generating function of the critical splitting process -/

/-- The rational generating function
`G(s,t) = 1 - (1 - s)/(1 + t(1 - s)) = (s + t - s t)/(1 + t - s t)`. -/
private noncomputable def pgfKern (s t : ℝ) : ℝ :=
  1 - (1 - s) / (1 + t * (1 - s))

private lemma pgfKern_apply_zero (s : ℝ) : pgfKern s 0 = s := by
  unfold pgfKern
  field_simp
  ring

private lemma pgfKern_zero_left {t : ℝ} (ht : 0 ≤ t) : pgfKern 0 t = t / (1 + t) := by
  unfold pgfKern
  have h : (1 : ℝ) + t ≠ 0 := by linarith
  field_simp
  ring

private lemma one_sub_pgfKern (s t : ℝ) :
    1 - pgfKern s t = (1 - s) / (1 + t * (1 - s)) := by
  unfold pgfKern
  ring

private lemma pgfKern_mem_Icc {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) :
    pgfKern s t ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < 1 + t * (1 - s) := by nlinarith
  have hnum0 : 0 ≤ 1 - s := by linarith
  have hquot0 : 0 ≤ (1 - s) / (1 + t * (1 - s)) := div_nonneg hnum0 hden.le
  have hquot1 : (1 - s) / (1 + t * (1 - s)) ≤ 1 := (div_le_one hden).2 (by nlinarith)
  unfold pgfKern
  constructor <;> linarith

private lemma continuousOn_pgfKern {s : ℝ} (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ContinuousOn (fun t => pgfKern s t) (Set.Ici 0) := by
  unfold pgfKern
  have hden : ContinuousOn (fun t : ℝ => 1 + t * (1 - s)) (Set.Ici 0) := by
    exact continuousOn_const.add (continuousOn_id.mul continuousOn_const)
  have hne : ∀ t ∈ Set.Ici (0 : ℝ), 1 + t * (1 - s) ≠ 0 := by
    intro t ht
    have : 0 ≤ t * (1 - s) := mul_nonneg ht (by linarith)
    linarith
  exact continuousOn_const.sub (continuousOn_const.div hden hne)

private lemma hasDerivAt_pgfKern (s t : ℝ) (hden : 1 + t * (1 - s) ≠ 0) :
    HasDerivAt (fun u => pgfKern s u) ((1 - pgfKern s t) ^ 2) t := by
  have hlin : HasDerivAt (fun u : ℝ => 1 + u * (1 - s)) (1 - s) t := by
    have h2 : HasDerivAt (fun u : ℝ => u * (1 - s)) (1 - s) t := by
      simpa using (hasDerivAt_id t).mul_const (1 - s)
    simpa using h2.const_add (1 : ℝ)
  have hdiv : HasDerivAt (fun u : ℝ => (1 - s) / (1 + u * (1 - s)))
      (-(1 - s) * (1 - s) / (1 + t * (1 - s)) ^ 2) t := by
    have h := (hasDerivAt_const t (1 - s)).div hlin hden
    refine h.congr_deriv ?_
    field_simp
    ring
  have h := (hasDerivAt_const t (1 : ℝ)).sub hdiv
  refine h.congr_deriv ?_
  rw [one_sub_pgfKern s t]
  field_simp
  ring

/-- The splitting rate at `n`, evaluated on an arbitrary function. -/
private lemma integral_splittingRate_one_one (g : ℕ → ℝ) (x : ℕ) :
    ∫ y, g y ∂(splittingRate 1 1 x) = (x : ℝ) * (g (x + 1) + g (x - 1)) := by
  have h : splittingRate 1 1 x =
      (x : ℝ≥0∞) • Measure.dirac (x + 1) + (x : ℝ≥0∞) • Measure.dirac (x - 1) := by
    simp [splittingRate]
  rw [h]
  have hint1 : Integrable g ((x : ℝ≥0∞) • Measure.dirac (x + 1)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hint2 : Integrable g ((x : ℝ≥0∞) • Measure.dirac (x - 1)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [smul_eq_mul, mul_add]

/-- A solution of the critical backward equation solves its integral equation. -/
private lemma ode_integral_eq {w : ℝ → ℕ → ℝ}
    (hwcont : ∀ x, Continuous fun t => w t x)
    (hwode : ∀ t x, HasDerivAt (fun r => w r x)
      ((x : ℝ) * (w t (x + 1) + w t (x - 1) - 2 * w t x)) t)
    {t : ℝ} (ht : 0 ≤ t) (x : ℕ) :
    w t x - w 0 x = ∫ s in (0 : ℝ)..t,
      (x : ℝ) * (w s (x + 1) + w s (x - 1) - 2 * w s x) := by
  have hcont : ContinuousOn (fun r => w r x) (Set.Icc 0 t) := (hwcont x).continuousOn
  have hderiv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun r => w r x)
      ((x : ℝ) * (w s (x + 1) + w s (x - 1) - 2 * w s x)) s := fun s _ => hwode s x
  have hint : IntervalIntegrable (fun s => (x : ℝ) *
      (w s (x + 1) + w s (x - 1) - 2 * w s x)) MeasureTheory.volume 0 t := by
    refine Continuous.intervalIntegrable ?_ 0 t
    exact continuous_const.mul (((hwcont _).add (hwcont _)).sub (continuous_const.mul (hwcont x)))
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv hint).symm

/-! ### A maximum principle for the backward equation -/

/-- The generator of the splitting rate `splittingRate 1 b` applied to a real function on `ℕ`. -/
private def splitGen (b : ℝ) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  (x : ℝ) * (f (x + 1) - f x) + b * (x : ℝ) * (f (x - 1) - f x)

private lemma splitGen_neg (b : ℝ) (f : ℕ → ℝ) (x : ℕ) :
    splitGen b (fun y => -f y) x = -splitGen b f x := by
  unfold splitGen
  ring

private lemma nonpos_of_bounded_solution {b C : ℝ} (hb : 0 ≤ b)
    {w : ℝ → ℕ → ℝ}
    (hbdd : ∀ t x, 0 ≤ t → |w t x| ≤ C)
    (hw0 : ∀ x, w 0 x = 0)
    (hwcont : ∀ x, ContinuousOn (fun t => w t x) (Set.Ici 0))
    (hwode : ∀ t x, 0 < t → HasDerivAt (fun s => w s x) (splitGen b (w t) x) t) :
    ∀ t x, 0 ≤ t → w t x ≤ 0 := by
  have hC : 0 ≤ C := by
    have h := hbdd 0 0 le_rfl
    simpa [hw0 0] using h
  let W : ℝ → ℕ → ℝ := fun t x => Real.exp (-t) * w t x
  have hWcont : ∀ x, ContinuousOn (fun t => W t x) (Set.Ici 0) := by
    intro x
    exact (Real.continuous_exp.comp continuous_neg).continuousOn.mul (hwcont x)
  have hWleC : ∀ t x, 0 ≤ t → W t x ≤ C := by
    intro t x ht
    have h1 : w t x ≤ C := (abs_le.1 (hbdd t x ht)).2
    have hexp0 : 0 ≤ Real.exp (-t) := Real.exp_nonneg _
    have hexp1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc W t x = Real.exp (-t) * w t x := rfl
      _ ≤ Real.exp (-t) * C := mul_le_mul_of_nonneg_left h1 hexp0
      _ ≤ 1 * C := mul_le_mul_of_nonneg_right hexp1 hC
      _ = C := one_mul C
  have hWineq : ∀ ε > 0, ∀ T > 0, ∀ t, 0 ≤ t → t ≤ T → ∀ x, W t x ≤ ε * (1 + (x : ℝ)) := by
    intro ε hε T hT
    by_contra hbad
    push Not at hbad
    obtain ⟨t₁, ht₁0, ht₁T, x₁, hx₁⟩ := hbad
    have hx₁lt : (x₁ : ℝ) < C / ε := by
      have hWle : W t₁ x₁ ≤ C := hWleC t₁ x₁ ht₁0
      have : ε * (1 + (x₁ : ℝ)) < C := lt_of_lt_of_le hx₁ hWle
      have : 1 + (x₁ : ℝ) < C / ε := (lt_div_iff₀ hε).2 (by nlinarith)
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
    have hx₁range : x₁ ∈ Finset.range (N + 1) := by
      rw [Finset.mem_range]
      have hx₁N : (x₁ : ℝ) < (N : ℝ) := lt_trans hx₁lt hN
      have hx₁Nnat : x₁ < N := by exact_mod_cast hx₁N
      exact Nat.lt_succ_of_lt hx₁Nnat
    have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (div_nonneg hC hε.le) hN
    have hNgt : C < ε * (N : ℝ) := by simpa [mul_comm] using (div_lt_iff₀ hε).1 hN
    let h : ℝ → ℕ → ℝ := fun t x => W t x - ε * (1 + (x : ℝ))
    have hhc : ∀ x, ContinuousOn (fun t => h t x) (Set.Icc 0 T) := by
      intro x
      exact (hWcont x).mono (fun t ht => ht.1) |>.sub continuousOn_const
    have hex : ∀ x ∈ Finset.range (N + 1), ∃ t ∈ Set.Icc (0 : ℝ) T,
        IsMaxOn (fun s => h s x) (Set.Icc 0 T) t := by
      intro x _
      exact (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMaxOn ⟨0, le_rfl, hT.le⟩ (hhc x)
    let tmax : ℕ → ℝ := fun x =>
      if hx : x ∈ Finset.range (N + 1) then Classical.choose (hex x hx) else 0
    have htmax_mem : ∀ x ∈ Finset.range (N + 1), tmax x ∈ Set.Icc (0 : ℝ) T := by
      intro x hx
      have heq : tmax x = Classical.choose (hex x hx) := by
        dsimp only [tmax]
        exact dite_eq_left hx
      rw [heq]
      exact (Classical.choose_spec (hex x hx)).1
    have htmax_max : ∀ x ∈ Finset.range (N + 1),
        IsMaxOn (fun s => h s x) (Set.Icc 0 T) (tmax x) := by
      intro x hx
      have heq : tmax x = Classical.choose (hex x hx) := by
        dsimp only [tmax]
        exact dite_eq_left hx
      rw [heq]
      exact (Classical.choose_spec (hex x hx)).2
    obtain ⟨x₀, hx₀mem, hx₀max⟩ :=
      Finset.exists_max_image (Finset.range (N + 1)) (fun x => h (tmax x) x)
        ⟨0, by simp⟩
    let t₀ : ℝ := tmax x₀
    have ht₀mem : t₀ ∈ Set.Icc (0 : ℝ) T := htmax_mem x₀ hx₀mem
    have ht₀max : IsMaxOn (fun s => h s x₀) (Set.Icc 0 T) t₀ := htmax_max x₀ hx₀mem
    have hMpos : 0 < h t₀ x₀ := by
      have h1 : h t₁ x₁ ≤ h (tmax x₁) x₁ := by
        apply htmax_max x₁ hx₁range
        exact ⟨ht₁0, ht₁T⟩
      have h2 : h (tmax x₁) x₁ ≤ h t₀ x₀ := hx₀max x₁ hx₁range
      have h3 : 0 < h t₁ x₁ := by
        unfold h
        linarith
      linarith
    have hglobal : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, h t x ≤ h t₀ x₀ := by
      intro t ht x
      by_cases hx : x ∈ Finset.range (N + 1)
      · have h1 : h t x ≤ h (tmax x) x := htmax_max x hx ht
        have h2 : h (tmax x) x ≤ h t₀ x₀ := hx₀max x hx
        linarith
      · have hxN : N ≤ x := by
          rw [Finset.mem_range, not_lt] at hx
          omega
        have hxR : (N : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxN
        have hWle := hWleC t x ht.1
        have hWlt : W t x - ε * (1 + (x : ℝ)) < 0 := by
          have : ε * (1 + (x : ℝ)) ≥ ε * (N : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ hε.le
            linarith
          linarith
        have : h t x < 0 := hWlt
        linarith
    have ht₀pos : 0 < t₀ := by
      refine lt_of_le_of_ne ht₀mem.1 ?_
      intro h0
      have hzero : h 0 x₀ < 0 := by
        unfold h W
        rw [hw0 x₀]
        have : 0 < ε * (1 + (x₀ : ℝ)) := by positivity
        linarith
      have hM0 : h t₀ x₀ = h 0 x₀ := by rw [← h0]
      linarith
    have ht₀T : t₀ ≤ T := ht₀mem.2
    have hwderiv := hwode t₀ x₀ ht₀pos
    have hexpderiv : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t₀)) t₀ := by
      have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t₀ := hasDerivAt_neg t₀
      have hexp := hneg.exp
      refine hexp.congr_deriv ?_
      ring
    have hWderiv0 := hexpderiv.mul hwderiv
    have hWderiv : HasDerivAt (fun s => W s x₀)
        (splitGen b (W t₀) x₀ - W t₀ x₀) t₀ := by
      refine hWderiv0.congr_deriv ?_
      unfold W splitGen
      ring
    have hhderiv : HasDerivAt (fun s => h s x₀)
        (splitGen b (W t₀) x₀ - W t₀ x₀) t₀ := by
      simpa [h] using hWderiv.sub_const (ε * (1 + (x₀ : ℝ)))
    have hat : max (0 : ℝ) (t₀ - 1) < t₀ := by
      have : t₀ - 1 < t₀ := by linarith
      exact max_lt ht₀pos this
    have hslope_nonneg : ∀ᶠ t in 𝓝[<] t₀,
        0 ≤ slope (fun s => h s x₀) t₀ t := by
      filter_upwards [Ioo_mem_nhdsLT hat] with t ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) T := by
        refine ⟨?_, ?_⟩
        · exact le_trans (le_max_left (0 : ℝ) (t₀ - 1)) ht.1.le
        · exact le_trans ht.2.le ht₀T
      have hle : h t x₀ ≤ h t₀ x₀ := hglobal t htIcc x₀
      have hnum : h t x₀ - h t₀ x₀ ≤ 0 := sub_nonpos.2 hle
      have hden : t - t₀ < 0 := sub_neg.2 ht.2
      have hinv : (t - t₀)⁻¹ < 0 := inv_lt_zero'.2 hden
      rw [slope_def_module, smul_eq_mul]
      exact mul_nonneg_of_nonpos_of_nonpos hinv.le hnum
    have hderiv_nonneg : 0 ≤ splitGen b (W t₀) x₀ - W t₀ x₀ := by
      have hslope_tendsto : Tendsto (slope (fun s => h s x₀) t₀) (𝓝[<] t₀)
          (𝓝 (splitGen b (W t₀) x₀ - W t₀ x₀)) :=
        hhderiv.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t₀)
      exact ge_of_tendsto hslope_tendsto hslope_nonneg
    have hWpos : ε * (1 + (x₀ : ℝ)) < W t₀ x₀ := by
      have := hMpos
      unfold h at this
      linarith
    have hhmax : ∀ x, h t₀ x ≤ h t₀ x₀ := fun x => hglobal t₀ ht₀mem x
    have hWmax : ∀ x, W t₀ x ≤ W t₀ x₀ + ε * ((x : ℝ) - (x₀ : ℝ)) := by
      intro x
      have := hhmax x
      unfold h at this
      linarith
    have hcontra : splitGen b (W t₀) x₀ - W t₀ x₀ < 0 := by
      rcases Nat.eq_zero_or_pos x₀ with hx₀ | hx₀pos
      · subst x₀
        have hg0 : splitGen b (W t₀) 0 = 0 := by simp [splitGen]
        have hW0pos : 0 < W t₀ 0 := by
          have hWpos' : ε < W t₀ 0 := by simpa using hWpos
          linarith
        rw [hg0]
        linarith
      · have h1 : W t₀ (x₀ + 1) - W t₀ x₀ ≤ ε := by
          have := hWmax (x₀ + 1)
          push_cast at this
          linarith
        have h2 : W t₀ (x₀ - 1) - W t₀ x₀ ≤ -ε := by
          have := hWmax (x₀ - 1)
          have hcast : ((x₀ - 1 : ℕ) : ℝ) = (x₀ : ℝ) - 1 := by
            rw [Nat.cast_sub hx₀pos]
            norm_num
          rw [hcast] at this
          linarith
        have hx₀R : (0 : ℝ) ≤ (x₀ : ℝ) := Nat.cast_nonneg x₀
        have h1m : (x₀ : ℝ) * (W t₀ (x₀ + 1) - W t₀ x₀) ≤ (x₀ : ℝ) * ε :=
          mul_le_mul_of_nonneg_left h1 hx₀R
        have h2m : b * (x₀ : ℝ) * (W t₀ (x₀ - 1) - W t₀ x₀) ≤ b * (x₀ : ℝ) * (-ε) := by
          exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hb hx₀R)
        have hbe : b * (x₀ : ℝ) * (-ε) ≤ 0 := by
          have hbx : 0 ≤ b * (x₀ : ℝ) := mul_nonneg hb hx₀R
          nlinarith [hε]
        have hgen_le : splitGen b (W t₀) x₀ ≤ (x₀ : ℝ) * ε := by
          unfold splitGen
          nlinarith
        have hWpos' : ε * (1 + (x₀ : ℝ)) < W t₀ x₀ := hWpos
        nlinarith [hε]
    exact (not_lt_of_ge hderiv_nonneg hcontra).elim
  have hWnonpos : ∀ t x, 0 ≤ t → W t x ≤ 0 := by
    intro t x ht
    have hforall : ∀ ε > 0, W t x ≤ ε * (1 + (x : ℝ)) := by
      intro ε hε
      exact hWineq ε hε (t + 1) (by positivity) t ht (by linarith) x
    by_contra hnot
    push Not at hnot
    have hxpos : 0 < 1 + (x : ℝ) := by positivity
    have hεpos : 0 < W t x / (2 * (1 + (x : ℝ))) := by positivity
    have hle := hforall _ hεpos
    have hcalc : (W t x / (2 * (1 + (x : ℝ)))) * (1 + (x : ℝ)) = W t x / 2 := by
      field_simp [ne_of_gt hxpos]
    nlinarith
  intro t x ht
  have hW := hWnonpos t x ht
  have hexp : 0 < Real.exp (-t) := Real.exp_pos _
  change Real.exp (-t) * w t x ≤ 0 at hW
  exact nonpos_of_mul_nonpos_right hW hexp

private lemma eq_zero_of_bounded_solution {b C : ℝ} (hb : 0 ≤ b)
    {w : ℝ → ℕ → ℝ}
    (hbdd : ∀ t x, 0 ≤ t → |w t x| ≤ C)
    (hw0 : ∀ x, w 0 x = 0)
    (hwcont : ∀ x, ContinuousOn (fun t => w t x) (Set.Ici 0))
    (hwode : ∀ t x, 0 < t → HasDerivAt (fun s => w s x) (splitGen b (w t) x) t) :
    ∀ t x, 0 ≤ t → w t x = 0 := by
  have hle := nonpos_of_bounded_solution hb hbdd hw0 hwcont hwode
  have hge : ∀ t x, 0 ≤ t → -w t x ≤ 0 := by
    refine nonpos_of_bounded_solution (C := C) hb ?_ ?_ ?_ ?_
    · intro t x ht
      simpa using hbdd t x ht
    · intro x
      simp [hw0 x]
    · intro x
      exact (hwcont x).neg
    · intro t x ht
      have h := (hwode t x ht).neg
      refine h.congr_deriv ?_
      simpa using (splitGen_neg b (w t) x).symm
  intro t x ht
  have h1 := hle t x ht
  have h2 := hge t x ht
  linarith

/-- The splitting rate `splittingRate 1 0` at `n` integrated against a function on `ℕ`. -/
private lemma integral_splittingRate_one_zero (g : ℕ → ℝ) (x : ℕ) :
    ∫ y, g y ∂(splittingRate 1 0 x) = (x : ℝ) * g (x + 1) := by
  have h : splittingRate 1 0 x = (x : ℝ≥0∞) • Measure.dirac (x + 1) := by
    simp [splittingRate]
  rw [h]
  have hint : Integrable g ((x : ℝ≥0∞) • Measure.dirac (x + 1)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [integral_smul_measure, integral_dirac]
  simp [smul_eq_mul]

/-- The generator integral for `splittingRate 1 1`. -/
private lemma integral_splittingRate_one_one_sub (g : ℕ → ℝ) (x : ℕ) :
    ∫ y, (g y - g x) ∂(splittingRate 1 1 x) =
      (x : ℝ) * (g (x + 1) - g x) + (x : ℝ) * (g (x - 1) - g x) := by
  rw [integral_splittingRate_one_one (fun y => g y - g x) x]
  ring

/-- The generator integral for `splittingRate 1 0`. -/
private lemma integral_splittingRate_one_zero_sub (g : ℕ → ℝ) (x : ℕ) :
    ∫ y, (g y - g x) ∂(splittingRate 1 0 x) = (x : ℝ) * (g (x + 1) - g x) := by
  rw [integral_splittingRate_one_zero (fun y => g y - g x) x]

/-- The generating function of the Yule process of rate `1`: `s e^{-t} / (1 - (1 - e^{-t}) s)`. -/
private noncomputable def yuleKern (s t : ℝ) : ℝ :=
  s * Real.exp (-t) / (1 - (1 - Real.exp (-t)) * s)

private lemma yuleKern_apply_zero (s : ℝ) : yuleKern s 0 = s := by
  unfold yuleKern
  simp

private lemma yuleKern_den_pos {s t : ℝ} (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) :
    0 < 1 - (1 - Real.exp (-t)) * s := by
  have hE : 0 < Real.exp (-t) := Real.exp_pos _
  have hE1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  nlinarith

private lemma yuleKern_den_ne_zero {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) :
    1 - (1 - Real.exp (-t)) * s ≠ 0 :=
  ne_of_gt (yuleKern_den_pos hs0 hs1 ht)

private lemma yuleKern_mem_Icc {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht : 0 ≤ t) :
    yuleKern s t ∈ Set.Icc (0 : ℝ) 1 := by
  have hden : 0 < 1 - (1 - Real.exp (-t)) * s := yuleKern_den_pos hs0 hs1 ht
  have hnum0 : 0 ≤ s * Real.exp (-t) := mul_nonneg hs0 (Real.exp_nonneg _)
  have hnumle : s * Real.exp (-t) ≤ 1 - (1 - Real.exp (-t)) * s := by
    nlinarith [Real.exp_pos (-t)]
  unfold yuleKern
  constructor
  · exact div_nonneg hnum0 hden.le
  · exact (div_le_one hden).2 hnumle

private lemma hasDerivAt_yuleKern (s t : ℝ) (hden : 1 - (1 - Real.exp (-t)) * s ≠ 0) :
    HasDerivAt (fun u => yuleKern s u) ((yuleKern s t) ^ 2 - yuleKern s t) t := by
  have hneg : HasDerivAt (fun u : ℝ => -u) (-1) t := hasDerivAt_neg t
  have hE0 := hneg.exp
  have hE : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-t)) t := by
    refine hE0.congr_deriv ?_
    ring
  have hnum : HasDerivAt (fun u : ℝ => s * Real.exp (-u)) (s * (-Real.exp (-t))) t :=
    hE.const_mul s
  have hsub : HasDerivAt (fun u : ℝ => 1 - Real.exp (-u)) (Real.exp (-t)) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub hE
    refine h.congr_deriv ?_
    ring
  have hmul : HasDerivAt (fun u : ℝ => (1 - Real.exp (-u)) * s) (Real.exp (-t) * s) t :=
    hsub.mul_const s
  have hdenu : HasDerivAt (fun u : ℝ => 1 - (1 - Real.exp (-u)) * s) (-(Real.exp (-t) * s)) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub hmul
    refine h.congr_deriv ?_
    ring
  have hquot := hnum.div hdenu hden
  refine hquot.congr_deriv ?_
  unfold yuleKern
  field_simp [hden]
  ring

private lemma continuousOn_yuleKern {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ContinuousOn (fun t => yuleKern s t) (Set.Ici 0) := by
  unfold yuleKern
  have hE : ContinuousOn (fun t : ℝ => Real.exp (-t)) (Set.Ici 0) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn
  have hnum : ContinuousOn (fun t : ℝ => s * Real.exp (-t)) (Set.Ici 0) :=
    continuousOn_const.mul hE
  have hden : ContinuousOn (fun t : ℝ => 1 - (1 - Real.exp (-t)) * s) (Set.Ici 0) := by
    exact continuousOn_const.sub ((continuousOn_const.sub hE).mul continuousOn_const)
  have hne : ∀ t ∈ Set.Ici (0 : ℝ), 1 - (1 - Real.exp (-t)) * s ≠ 0 := by
    intro t ht
    exact yuleKern_den_ne_zero hs0 hs1 ht
  exact hnum.div hden hne

private lemma deriv_pow_gen (b z : ℝ) (n : ℕ) :
    (n : ℝ) * z ^ (n - 1) * (z ^ 2 - (1 + b) * z + b) =
      splitGen b (fun k => z ^ k) n := by
  cases n with
  | zero => simp [splitGen]
  | succ m =>
    have h1 : z ^ (m + 1) = z ^ m * z := pow_succ z m
    have h2 : z ^ (m + 2) = z ^ m * z ^ 2 := by
      rw [show m + 2 = m + 1 + 1 by omega, pow_succ, pow_succ]
      ring
    simp only [Nat.add_sub_cancel]
    unfold splitGen
    simp only []
    rw [show m + 1 + 1 = m + 2 by omega, h2, h1]
    push_cast
    ring

private lemma integral_pow_eq_of_solution
    {μ : ℝ≥0 → Kernel ℕ ℕ} {α : Kernel ℕ ℕ} (hμ : HasRateKernel μ α)
    {b : ℝ} (hb : 0 ≤ b)
    (hα : ∀ (f : ℕ → ℝ) (n : ℕ),
      ∫ y, f y ∂α n = (n : ℝ) * (f (n + 1) + b * f (n - 1)))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    {g : ℝ → ℝ} (hg0 : g 0 = x)
    (hg_mem : ∀ r, 0 ≤ r → g r ∈ Set.Icc (0 : ℝ) 1)
    (hg_cont : ContinuousOn g (Set.Ici 0))
    (hg_ode : ∀ r, 0 < r → HasDerivAt g (g r ^ 2 - (1 + b) * g r + b) r) :
    ∀ (t : ℝ≥0) (k : ℕ), ∫ n, x ^ n ∂μ t k = g (t : ℝ) ^ k := by
  have hμkeep := hμ
  obtain ⟨Q, hQ, -⟩ := hμ
  have hmarkov : ∀ s, IsMarkovKernel (μ s) := fun s => hQ.isTransitionSemigroup.isMarkovKernel s
  have hzero : μ 0 = Kernel.id := hQ.isTransitionSemigroup.zero
  have hxpow_abs : ∀ y : ℕ, |x ^ y| ≤ 1 := by
    intro y
    rw [abs_pow, abs_of_nonneg hx.1]
    exact pow_le_one₀ hx.1 hx.2
  have hf_meas : Measurable fun y : ℕ => x ^ y := measurable_of_countable _
  have hf_bdd : ∃ C, ∀ y, |x ^ y| ≤ C := ⟨1, hxpow_abs⟩
  have hsem := hasDerivWithinAt_semigroup hμkeep hf_meas hf_bdd
  let T : ℝ → ℕ → ℝ := fun r n => ∫ y, x ^ y ∂μ r.toNNReal n
  let U : ℝ → ℕ → ℝ := fun r n => g r ^ n
  let w : ℝ → ℕ → ℝ := fun r n => T r n - U r n
  have hT_abs : ∀ r n, 0 ≤ r → |T r n| ≤ 1 := by
    intro r n hr
    have : IsProbabilityMeasure (μ r.toNNReal n) := (hmarkov r.toNNReal).isProbabilityMeasure n
    have hint : Integrable (fun y : ℕ => x ^ y) (μ r.toNNReal n) := by
      refine (integrable_const (1 : ℝ)).mono' hf_meas.aestronglyMeasurable
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_eq_abs]
      exact hxpow_abs y
    have hint_abs : Integrable (fun y : ℕ => |x ^ y|) (μ r.toNNReal n) := hint.abs
    calc |T r n| = |∫ y, x ^ y ∂μ r.toNNReal n| := rfl
      _ ≤ ∫ y, |x ^ y| ∂μ r.toNNReal n := abs_integral_le_integral_abs
      _ ≤ ∫ y, (1 : ℝ) ∂μ r.toNNReal n := by
        refine integral_mono hint_abs (integrable_const _) fun y => hxpow_abs y
      _ = 1 := by simp
  have hU_abs : ∀ r n, 0 ≤ r → |U r n| ≤ 1 := by
    intro r n hr
    dsimp [U]
    rw [abs_pow, abs_of_nonneg (hg_mem r hr).1]
    exact pow_le_one₀ (hg_mem r hr).1 (hg_mem r hr).2
  have hTcont : ∀ n, ContinuousOn (fun r : ℝ => T r n) (Set.Ici 0) := by
    intro n
    have hdiff : DifferentiableOn ℝ (fun r : ℝ => T r n) (Set.Ici 0) := by
      intro r hr
      have hr' : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr
      have h := ((hsem n).1 r.toNNReal).differentiableWithinAt
      simpa [T, hr'] using h
    exact hdiff.continuousOn
  have hUcont : ∀ n, ContinuousOn (fun r : ℝ => U r n) (Set.Ici 0) := by
    intro n
    exact hg_cont.pow n
  have hw0 : ∀ n, w 0 n = 0 := by
    intro n
    have hT0 : T 0 n = x ^ n := by
      dsimp [T]
      rw [show (0 : ℝ).toNNReal = 0 by norm_num, hzero, Kernel.id_apply]
      exact integral_dirac' _ n hf_meas.stronglyMeasurable
    have hU0 : U 0 n = x ^ n := by
      dsimp [U]
      rw [hg0]
    dsimp [w]
    rw [hT0, hU0, sub_self]
  have hbdd : ∀ r n, 0 ≤ r → |w r n| ≤ 2 := by
    intro r n hr
    dsimp [w]
    calc |T r n - U r n| ≤ |T r n| + |U r n| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hT_abs r n hr) (hU_abs r n hr)
      _ = 2 := by norm_num
  have hwcont : ∀ n, ContinuousOn (fun r => w r n) (Set.Ici 0) := by
    intro n
    exact (hTcont n).sub (hUcont n)
  have hwode : ∀ r n, 0 < r → HasDerivAt (fun s => w s n) (splitGen b (w r) n) r := by
    intro r n hr
    have hr' : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr.le
    have hmemIci : Set.Ici (0 : ℝ) ∈ 𝓝 r :=
      mem_of_superset (isOpen_Ioi.mem_nhds hr) Set.Ioi_subset_Ici_self
    have hTr_within : HasDerivWithinAt (fun s : ℝ => T s n)
        (∫ y, (T r y - T r n) ∂α n) (Set.Ici 0) r := by
      have h := (hsem n).1 r.toNNReal
      simpa [T, hr'] using h
    have hTr : HasDerivAt (fun s : ℝ => T s n)
        (∫ y, (T r y - T r n) ∂α n) r := hTr_within.hasDerivAt hmemIci
    have hTr_deriv : HasDerivAt (fun s : ℝ => T s n) (splitGen b (T r) n) r := by
      refine hTr.congr_deriv ?_
      rw [hα (fun y => T r y - T r n) n]
      unfold splitGen
      ring
    have hUr_deriv : HasDerivAt (fun s : ℝ => U s n) (splitGen b (U r) n) r := by
      have hpow := (hg_ode r hr).pow n
      refine hpow.congr_deriv ?_
      simpa [U] using deriv_pow_gen b (g r) n
    have hsub := hTr_deriv.sub hUr_deriv
    refine hsub.congr_deriv ?_
    dsimp [w]
    unfold splitGen
    ring
  have hz := eq_zero_of_bounded_solution (C := 2) hb hbdd hw0 hwcont hwode
  intro t k
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2
  have hz0 := hz (t : ℝ) k ht0
  have hTt : T (t : ℝ) k = ∫ n, x ^ n ∂μ t k := by
    dsimp [T]
    rw [Real.toNNReal_coe]
  have hUt : U (t : ℝ) k = g (t : ℝ) ^ k := rfl
  dsimp [w] at hz0
  rw [hTt, hUt] at hz0
  linarith

/-- The generating function of the critical, unit rate binary splitting process `splittingRate 1 1`.
-/
theorem integral_pow_splittingRate_one_one {μ : ℝ≥0 → Kernel ℕ ℕ} (hμ : HasRateKernel μ (splittingRate 1 1))
    (t : ℝ≥0) (k : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ n, x ^ n ∂μ t k = (1 - (1 - x) / (1 + t * (1 - x))) ^ k := by
  have hα : ∀ (f : ℕ → ℝ) (n : ℕ),
      ∫ y, f y ∂(splittingRate 1 1) n = (n : ℝ) * (f (n + 1) + (1 : ℝ) * f (n - 1)) := by
    intro f n
    rw [integral_splittingRate_one_one f n]
    ring
  have hmem : ∀ r : ℝ, 0 ≤ r → pgfKern x r ∈ Set.Icc (0 : ℝ) 1 :=
    fun r hr => pgfKern_mem_Icc hx.1 hx.2 hr
  have hcont : ContinuousOn (fun r => pgfKern x r) (Set.Ici 0) :=
    continuousOn_pgfKern hx.1 hx.2
  have hode : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun u => pgfKern x u) (pgfKern x r ^ 2 - (1 + 1) * pgfKern x r + 1) r := by
    intro r hr
    have hden : 1 + r * (1 - x) ≠ 0 := by
      have : 0 ≤ r * (1 - x) := mul_nonneg hr.le (by linarith [hx.2])
      linarith
    refine (hasDerivAt_pgfKern x r hden).congr_deriv ?_
    ring
  have hres := integral_pow_eq_of_solution hμ (b := 1) (by norm_num) hα hx
    (pgfKern_apply_zero x) hmem hcont hode
  simpa [pgfKern] using hres t k

/-- The generating function of the unit rate Yule process `splittingRate 1 0`. -/
theorem integral_pow_splittingRate_one_zero {η : ℝ≥0 → Kernel ℕ ℕ} (hη : HasRateKernel η (splittingRate 1 0))
    (t : ℝ≥0) (k : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ n, x ^ n ∂η t k = (x * Real.exp (-t) / (1 - (1 - Real.exp (-t)) * x)) ^ k := by
  have hα : ∀ (f : ℕ → ℝ) (n : ℕ),
      ∫ y, f y ∂(splittingRate 1 0) n = (n : ℝ) * (f (n + 1) + (0 : ℝ) * f (n - 1)) := by
    intro f n
    rw [integral_splittingRate_one_zero f n]
    ring
  have hmem : ∀ r : ℝ, 0 ≤ r → yuleKern x r ∈ Set.Icc (0 : ℝ) 1 :=
    fun r hr => yuleKern_mem_Icc hx.1 hx.2 hr
  have hcont : ContinuousOn (fun r => yuleKern x r) (Set.Ici 0) :=
    continuousOn_yuleKern hx.1 hx.2
  have hode : ∀ r : ℝ, 0 < r →
      HasDerivAt (fun u => yuleKern x u) (yuleKern x r ^ 2 - (1 + 0) * yuleKern x r + 0) r := by
    intro r hr
    have hden : 1 - (1 - Real.exp (-r)) * x ≠ 0 :=
      yuleKern_den_ne_zero hx.1 hx.2 hr.le
    refine (hasDerivAt_yuleKern x r hden).congr_deriv ?_
    ring
  have hres := integral_pow_eq_of_solution hη (b := 0) le_rfl hα hx
    (yuleKern_apply_zero x) hmem hcont hode
  simpa [yuleKern] using hres t k

/-- The generating function of a probability measure on `ℕ` as a power series. -/
private lemma hasSum_integral_pow {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℕ => ν.real {n} * x ^ n) (∫ n, x ^ n ∂ν) := by
  have hmeas : Measurable (fun n : ℕ => x ^ n) := measurable_of_countable _
  have hint : Integrable (fun n : ℕ => x ^ n) ν := by
    refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun n => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
    exact pow_le_one₀ hx.1 hx.2
  have h1 := hasSum_integral_iUnion (μ := ν) (f := fun n : ℕ => x ^ n)
    (s := fun k : ℕ => {k}) (fun k => measurableSet_singleton k)
    (fun i j hij => Set.disjoint_singleton.2 hij) hint.integrableOn
  rw [Set.iUnion_of_singleton, Measure.restrict_univ] at h1
  refine h1.congr_fun fun k => ?_
  rw [integral_singleton, smul_eq_mul]

/-- One step of coefficient extraction: if all previous coefficients vanish, then the `n`-th
coefficient is bounded by `x` times the tail of the `ℓ¹` norm. -/
private lemma abs_coeff_le_of_hasSum_zero {c : ℕ → ℝ} {n : ℕ}
    (hcabs : Summable fun m => |c m|) (ih : ∀ m < n, c m = 0)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hfsum : HasSum (fun m => c m * x ^ m) 0) :
    |c n| ≤ x * ∑' k, |c (n + 1 + k)| := by
  have hSsum : Summable fun k => |c (n + 1 + k)| := by
    have h := (summable_nat_add_iff (n + 1)).2 hcabs
    simpa [add_comm, add_left_comm, add_assoc] using h
  have htail_abs : Summable fun k => |c (n + k)| := by
    have h := (summable_nat_add_iff n).2 hcabs
    simpa [add_comm, add_left_comm, add_assoc] using h
  have hfsumm := hfsum.summable
  have hrange : ∑ i ∈ Finset.range n, c i * x ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [ih i (Finset.mem_range.1 hi), zero_mul]
  have htotal : ∑' m, c m * x ^ m = 0 := hfsum.tsum_eq
  have hsplit := hfsumm.sum_add_tsum_nat_add n
  have hshift : ∑' i, c (i + n) * x ^ (i + n) = 0 := by
    have h := hsplit
    rw [hrange, htotal, zero_add] at h
    simpa only using h
  have hfactor : (∑' k, c (k + n) * x ^ (k + n)) =
      x ^ n * (∑' k, c (n + k) * x ^ k) := by
    calc ∑' k, c (k + n) * x ^ (k + n) = ∑' k, x ^ n * (c (n + k) * x ^ k) := by
          refine tsum_congr fun k => ?_
          rw [add_comm k n, pow_add]
          ring
      _ = x ^ n * (∑' k, c (n + k) * x ^ k) := tsum_mul_left
  have htail_zero : ∑' k, c (n + k) * x ^ k = 0 := by
    rw [hfactor] at hshift
    exact (mul_eq_zero.1 hshift).resolve_left (pow_ne_zero n (ne_of_gt hx0))
  have hg_sum : Summable fun k => c (n + k) * x ^ k := by
    refine Summable.of_norm_bounded htail_abs fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx0.le]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0.le hx1.le)
  have hzero_add := hg_sum.tsum_eq_zero_add
  let g : ℕ → ℝ := fun k => c (n + k) * x ^ k
  have hg0 : g 0 = c n := by dsimp [g]; simp
  have hgtail : (∑' k, g (k + 1)) = x * (∑' k, c (n + 1 + k) * x ^ k) := by
    calc ∑' k, g (k + 1) = ∑' k, x * (c (n + 1 + k) * x ^ k) := by
          refine tsum_congr fun k => ?_
          dsimp [g]
          have hidx : n + (k + 1) = n + 1 + k := by omega
          rw [hidx, pow_succ]
          ring
      _ = x * (∑' k, c (n + 1 + k) * x ^ k) := tsum_mul_left
  have hsplit2 : c n + x * (∑' k, c (n + 1 + k) * x ^ k) = 0 := by
    have h := hzero_add
    change ∑' k, g k = g 0 + ∑' k, g (k + 1) at h
    rw [htail_zero, hg0, hgtail] at h
    linarith
  have htail2_abs : Summable fun k => |c (n + 1 + k) * x ^ k| := by
    refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) hSsum
    rw [abs_mul, abs_pow, abs_of_nonneg hx0.le]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0.le hx1.le)
  have hT_bound : |∑' k, c (n + 1 + k) * x ^ k| ≤ ∑' k, |c (n + 1 + k)| := by
    have hnorm : Summable fun k => ‖c (n + 1 + k) * x ^ k‖ := by
      simpa only [Real.norm_eq_abs] using htail2_abs
    have h1 : ‖∑' k, c (n + 1 + k) * x ^ k‖ ≤ ∑' k, ‖c (n + 1 + k) * x ^ k‖ :=
      norm_tsum_le_tsum_norm hnorm
    have h2 : (∑' k, ‖c (n + 1 + k) * x ^ k‖) ≤ ∑' k, |c (n + 1 + k)| := by
      refine Summable.tsum_le_tsum (f := fun k => ‖c (n + 1 + k) * x ^ k‖)
        (g := fun k => |c (n + 1 + k)|) (fun k => ?_) hnorm hSsum
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx0.le]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx0.le hx1.le)
    calc |∑' k, c (n + 1 + k) * x ^ k|
        = ‖∑' k, c (n + 1 + k) * x ^ k‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∑' k, ‖c (n + 1 + k) * x ^ k‖ := h1
      _ ≤ ∑' k, |c (n + 1 + k)| := h2
  have hcn_abs : |c n| = x * |∑' k, c (n + 1 + k) * x ^ k| := by
    have hcn : c n = -(x * (∑' k, c (n + 1 + k) * x ^ k)) := by linarith
    rw [hcn, abs_neg, abs_mul, abs_of_pos hx0]
  rw [hcn_abs]
  exact mul_le_mul_of_nonneg_left hT_bound hx0.le

/-- If an absolutely summable sequence on `ℕ` has zero generating function on `(0, 1)`, all its
terms vanish. -/
private lemma eq_zero_of_hasSum_pow_zero {c : ℕ → ℝ} (hcabs : Summable fun n => |c n|)
    (hx : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasSum (fun n => c n * x ^ n) 0) :
    ∀ n, c n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hSsum : Summable fun k => |c (n + 1 + k)| := by
      have h := (summable_nat_add_iff (n + 1)).2 hcabs
      simpa [add_comm, add_left_comm, add_assoc] using h
    let S : ℝ := ∑' k, |c (n + 1 + k)|
    have hS_nonneg : 0 ≤ S := tsum_nonneg fun k => abs_nonneg _
    have hbound : ∀ x ∈ Set.Ioo (0 : ℝ) 1, |c n| ≤ x * S := by
      intro x hxIoo
      exact abs_coeff_le_of_hasSum_zero hcabs ih hxIoo.1 hxIoo.2 (hx x hxIoo)
    by_contra hne
    have hpos : 0 < |c n| := abs_pos.mpr hne
    let ε : ℝ := |c n| / (2 * (S + 1))
    have hεpos : 0 < ε := by dsimp [ε]; positivity
    let x : ℝ := min (1 / 2) ε
    have hx0 : 0 < x := lt_min (by norm_num) hεpos
    have hx1 : x < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hb := hbound x ⟨hx0, hx1⟩
    have hxle : x ≤ ε := min_le_right _ _
    have hcalc : ε * S ≤ |c n| / 2 := by
      have hS1 : 0 < S + 1 := by linarith
      have hfrac : S / (S + 1) ≤ 1 := (div_le_one hS1).2 (by linarith)
      have heq : ε * S = (|c n| / 2) * (S / (S + 1)) := by
        dsimp [ε]
        field_simp [ne_of_gt hS1]
      rw [heq]
      have h2 : 0 ≤ |c n| / 2 := by positivity
      nlinarith
    have hle_half : |c n| ≤ |c n| / 2 := by
      calc |c n| ≤ x * S := hb
        _ ≤ ε * S := mul_le_mul_of_nonneg_right hxle hS_nonneg
        _ ≤ |c n| / 2 := hcalc
    linarith

/-- A probability measure on `ℕ` is determined by the coefficients of its generating function. -/
private lemma measureReal_singleton_eq_of_hasSum
    {ν : Measure ℕ} [IsProbabilityMeasure ν] {b : ℕ → ℝ}
    (hb_nonneg : ∀ n, 0 ≤ b n) (hb_sum : HasSum b 1)
    (hpgf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ n, x ^ n ∂ν = ∑' n, b n * x ^ n) :
    ∀ n, ν.real {n} = b n := by
  have hν1 := hasSum_integral_pow (ν := ν) (x := 1) ⟨zero_le_one, le_rfl⟩
  have hν1int : (∫ n : ℕ, (1 : ℝ) ^ n ∂ν) = 1 := by simp
  have ha_sum : HasSum (fun n => ν.real {n}) 1 := by
    have := hν1
    rw [hν1int] at this
    simpa using this
  have hsum_a : Summable fun n => ν.real {n} := ha_sum.summable
  have hsum_b : Summable b := hb_sum.summable
  let c : ℕ → ℝ := fun n => ν.real {n} - b n
  have hcabs : Summable fun n => |c n| := by
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) (hsum_a.add hsum_b)
    change |ν.real {n} - b n| ≤ ν.real {n} + b n
    calc |ν.real {n} - b n| ≤ |ν.real {n}| + |b n| := abs_sub _ _
      _ = ν.real {n} + b n := by
        rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (hb_nonneg n)]
  have hhas_c : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasSum (fun n => c n * x ^ n) 0 := by
    intro x hx
    have ha_x := hasSum_integral_pow (ν := ν) hx
    have hbx_sum : Summable fun n => b n * x ^ n := by
      refine Summable.of_norm_bounded hsum_b.abs fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
    have hb_x : HasSum (fun n => b n * x ^ n) (∫ n, x ^ n ∂ν) := by
      have hsum := hbx_sum.hasSum
      rw [← hpgf x hx] at hsum
      exact hsum
    have hsub := ha_x.sub hb_x
    have hzero : (∫ n : ℕ, x ^ n ∂ν) - (∫ n : ℕ, x ^ n ∂ν) = 0 := sub_self _
    rw [hzero] at hsub
    refine hsub.congr_fun fun n => ?_
    dsimp [c]
    ring
  have hc_zero : ∀ n, c n = 0 :=
    eq_zero_of_hasSum_pow_zero hcabs fun x hxIoo =>
      hhas_c x ⟨hxIoo.1.le, hxIoo.2.le⟩
  intro n
  have h := hc_zero n
  dsimp [c] at h
  linarith

/-- The point probabilities of the critical binary splitting process started from one. -/
private lemma critical_splitting_coeff {μ : ℝ≥0 → Kernel ℕ ℕ}
    (hμ : HasRateKernel μ (splittingRate 1 1)) (t : ℝ≥0) :
    ∀ n : ℕ, (μ t 1).real {n} =
      if n = 0 then 1 - (1 + (t : ℝ))⁻¹
      else ((1 + (t : ℝ))⁻¹) ^ 2 * (1 - (1 + (t : ℝ))⁻¹) ^ (n - 1) := by
  have hμkeep := hμ
  obtain ⟨Q, hQ, -⟩ := hμ
  have : IsProbabilityMeasure (μ t 1) :=
    (hQ.isTransitionSemigroup.isMarkovKernel t).isProbabilityMeasure 1
  let p : ℝ := (1 + (t : ℝ))⁻¹
  let q : ℝ := 1 - p
  have ht0 : 0 ≤ (t : ℝ) := t.2
  have hden : 0 < 1 + (t : ℝ) := by linarith
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hp_le_one : p ≤ 1 := by
    dsimp [p]
    exact inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ 1 + (t : ℝ))
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  let b : ℕ → ℝ := fun n => if n = 0 then q else p ^ 2 * q ^ (n - 1)
  have hb_nonneg : ∀ n, 0 ≤ b n := by
    intro n
    dsimp [b]
    split_ifs
    · exact hq0
    · exact mul_nonneg (sq_nonneg p) (pow_nonneg hq0 _)
  have hgeom : HasSum (fun n : ℕ => q ^ n) (1 - q)⁻¹ :=
    hasSum_geometric_of_lt_one hq0 hq1
  have htail_summable : Summable fun n : ℕ => b (n + 1) := by
    have heq : (fun n : ℕ => b (n + 1)) = fun n : ℕ => p ^ 2 * q ^ n := by
      funext n
      dsimp [b]
    rw [heq]
    exact hgeom.summable.mul_left (p ^ 2)
  have hbsum : Summable b := (summable_nat_add_iff 1).1 htail_summable
  have htail_tsum : (∑' n : ℕ, b (n + 1)) = p := by
    have heq : (fun n : ℕ => b (n + 1)) = fun n : ℕ => p ^ 2 * q ^ n := by
      funext n
      dsimp [b]
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    have h1q : 1 - q = p := by dsimp [q]; ring
    rw [h1q]
    field_simp [ne_of_gt hp_pos]
  have hb_tsum : (∑' n : ℕ, b n) = 1 := by
    rw [hbsum.tsum_eq_zero_add]
    have hb0 : b 0 = q := by simp [b]
    rw [hb0, htail_tsum]
    dsimp [q]
    ring
  have hb_sum : HasSum b 1 := by
    rw [← hb_tsum]
    exact hbsum.hasSum
  have hpgf : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∫ n, x ^ n ∂μ t 1 = ∑' n, b n * x ^ n := by
    intro x hx
    have hint := integral_pow_splittingRate_one_one hμkeep t 1 x hx
    rw [hint]
    have hbx_sum : Summable fun n : ℕ => b n * x ^ n := by
      refine Summable.of_norm_bounded hbsum.abs fun n => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
    have htail_eq : (fun n : ℕ => b (n + 1) * x ^ (n + 1)) =
        fun n : ℕ => (p ^ 2 * x) * (q * x) ^ n := by
      funext n
      dsimp [b]
      rw [pow_succ, mul_pow]
      ring
    have hqx_abs : |q * x| < 1 := by
      rw [abs_of_nonneg (mul_nonneg hq0 hx.1)]
      nlinarith [hx.2, hq0, hq1]
    have htsum_x : (∑' n : ℕ, b n * x ^ n) = q + (p ^ 2 * x) * (1 - q * x)⁻¹ := by
      rw [hbx_sum.tsum_eq_zero_add]
      have hb0 : b 0 * x ^ 0 = q := by dsimp [b]; simp
      have htail_tsum_x : (∑' n : ℕ, b (n + 1) * x ^ (n + 1)) =
          (p ^ 2 * x) * (1 - q * x)⁻¹ := by
        rw [htail_eq, tsum_mul_left, tsum_geometric_of_abs_lt_one hqx_abs]
      rw [hb0, htail_tsum_x]
    have hden1 : (1 : ℝ) - x * (t : ℝ) + (t : ℝ) ≠ 0 := by
      have hpos : 0 < 1 + (t : ℝ) * (1 - x) := by
        have : 0 ≤ (t : ℝ) * (1 - x) := mul_nonneg ht0 (by linarith [hx.2])
        linarith
      have heq : (1 : ℝ) - x * (t : ℝ) + (t : ℝ) = 1 + (t : ℝ) * (1 - x) := by ring
      rw [heq]
      exact ne_of_gt hpos
    have hden_t : 1 + (t : ℝ) ≠ 0 := by linarith
    have hden1' : (1 : ℝ) + (t : ℝ) - (t : ℝ) * x ≠ 0 := by
      have heq : (1 : ℝ) + (t : ℝ) - (t : ℝ) * x = 1 - x * (t : ℝ) + (t : ℝ) := by ring
      rw [heq]
      exact hden1
    have hD_eq : 1 + (t : ℝ) * (1 - x) = 1 - x * (t : ℝ) + (t : ℝ) := by ring
    have h1den : 1 - q * x = (1 + (t : ℝ) * (1 - x)) / (1 + (t : ℝ)) := by
      dsimp [p, q]
      field_simp [hden_t]
      ring
    have h2inv : (1 - q * x)⁻¹ = (1 + (t : ℝ)) / (1 - x * (t : ℝ) + (t : ℝ)) := by
      rw [h1den, inv_div, hD_eq]
    have hterm : p ^ 2 * x * ((1 + (t : ℝ)) / (1 - x * (t : ℝ) + (t : ℝ))) =
        x / ((1 + (t : ℝ)) * (1 - x * (t : ℝ) + (t : ℝ))) := by
      dsimp [p]
      field_simp [hden_t, hden1]
    have hrest : q + x / ((1 + (t : ℝ)) * (1 - x * (t : ℝ) + (t : ℝ))) =
        1 - (1 - x) / (1 - x * (t : ℝ) + (t : ℝ)) := by
      dsimp [p, q]
      have hD2 : (1 : ℝ) - x * (t : ℝ) + (t : ℝ) = 1 + (t : ℝ) - (t : ℝ) * x := by ring
      rw [hD2]
      field_simp [hden_t, hden1']
      ring
    rw [htsum_x, h2inv, hterm, hrest, hD_eq, pow_one]
  exact measureReal_singleton_eq_of_hasSum hb_nonneg hb_sum hpgf

/-- [kallenberg2021], Theorem 13.16 (i): the survival probability of the critical, unit rate binary
splitting process started from one. -/
theorem survival_probability {μ : ℝ≥0 → Kernel ℕ ℕ} (hμ : HasRateKernel μ (splittingRate 1 1)) (t : ℝ≥0) :
    μ t 1 {n | 0 < n} = ENNReal.ofReal (1 + t)⁻¹ := by
  have hμkeep := hμ
  obtain ⟨Q, hQ, -⟩ := hμ
  have : IsProbabilityMeasure (μ t 1) :=
    (hQ.isTransitionSemigroup.isMarkovKernel t).isProbabilityMeasure 1
  have h0 := critical_splitting_coeff hμkeep t 0
  simp only [↓reduceIte] at h0
  have hset : ({n : ℕ | 0 < n} : Set ℕ) = ({0} : Set ℕ)ᶜ := by
    ext n
    simp [Nat.pos_iff_ne_zero]
  have hreal : (μ t 1).real {n : ℕ | 0 < n} = (1 + (t : ℝ))⁻¹ := by
    rw [hset, probReal_compl_eq_one_sub (measurableSet_singleton 0), h0]
    ring
  rw [← ofReal_measureReal]
  rw [hreal]

/-- [kallenberg2021], Theorem 13.16 (ii): the size, conditioned on survival, of the critical, unit
rate binary splitting process started from one. -/
theorem conditional_size {μ : ℝ≥0 → Kernel ℕ ℕ} (hμ : HasRateKernel μ (splittingRate 1 1)) (t : ℝ≥0)
    {n : ℕ} (hn : 1 ≤ n) :
    (μ t 1)[{n} | {k | 0 < k}] =
      ENNReal.ofReal ((1 + (t : ℝ))⁻¹ * (1 - (1 + (t : ℝ))⁻¹) ^ (n - 1)) := by
  have hμkeep := hμ
  obtain ⟨Q, hQ, -⟩ := hμ
  have : IsProbabilityMeasure (μ t 1) :=
    (hQ.isTransitionSemigroup.isMarkovKernel t).isProbabilityMeasure 1
  let p : ℝ := (1 + (t : ℝ))⁻¹
  let q : ℝ := 1 - p
  have hp_pos : 0 < p := by dsimp [p]; positivity
  have hn0 : n ≠ 0 := by omega
  have hcoeff_n : (μ t 1).real {n} = p ^ 2 * q ^ (n - 1) := by
    have h := critical_splitting_coeff hμkeep t n
    simp only [hn0, ↓reduceIte] at h
    simpa [p, q] using h
  have hmeas_n : μ t 1 {n} = ENNReal.ofReal (p ^ 2 * q ^ (n - 1)) := by
    rw [← ofReal_measureReal]
    rw [hcoeff_n]
  have hsurv_p : μ t 1 {k : ℕ | 0 < k} = ENNReal.ofReal p := by
    have h := survival_probability hμkeep t
    simpa [p] using h
  have hmeas_s : MeasurableSet ({k : ℕ | 0 < k}) :=
    Set.Countable.measurableSet (Set.to_countable _)
  have hset_inter : ({k : ℕ | 0 < k} ∩ {n}) = ({n} : Set ℕ) := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h; exact h.2
    · intro hk
      rw [hk]
      exact ⟨hn, rfl⟩
  rw [cond_apply hmeas_s, hset_inter, hmeas_n, hsurv_p]
  rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_mul (inv_nonneg.2 hp_pos.le)]
  congr 1
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2
  have hden : (1 : ℝ) + (t : ℝ) ≠ 0 := by linarith
  dsimp [p, q]
  field_simp [hden]

end Kallenberg.Internal.JumpProcess