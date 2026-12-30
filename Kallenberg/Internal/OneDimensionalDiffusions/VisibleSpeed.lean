/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.EdgeBehavior
public import Kallenberg.Internal.OneDimensionalDiffusions.ExitOccupation
-- `import all` for the private `continuous_green`, `green_ne_zero`
import all Kallenberg.Internal.OneDimensionalDiffusions.RowComparison
-- `import all` for the private `measurable_occupation`
import all Kallenberg.Internal.OneDimensionalDiffusions.ExitOccupation
import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
import Kallenberg.Internal.OneDimensionalDiffusions.NoHolding
import Kallenberg.Internal.OneDimensionalDiffusions.SpeedSupport
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Basic.ENNReal.Inv

/-! # Auxiliary results: Uniqueness off absorbing endpoints

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Speed`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- The measure-theoretic assumptions of a time-change measure as `SpeedSupport.Base`. -/
private lemma base_of_isTimeChangeMeasure (hp : IsRegularDiffusion I P) {ν : Measure ℝ}
    (hν : IsTimeChangeMeasure I P ν) : SpeedSupport.Base I ν :=
  ⟨hp.ordConnected, hp.nonempty_interior, hν.measure_compl_closure, hν.measure_Icc⟩

/-- Two time-change measures agree on every measurable subset of an open interval with endpoints in
the interior. -/
private lemma measure_eq_on_Ioo (hP : IsRegularDiffusion I P) {ν ν' : Measure ℝ}
    (hν : IsTimeChangeMeasure I P ν) (hν' : IsTimeChangeMeasure I P ν')
    {a b : ℝ} (ha : a ∈ interior I) (hb : b ∈ interior I) (hab : a < b)
    {S : Set ℝ} (hS : MeasurableSet S) (hSub : S ⊆ Set.Ioo a b) :
    ν S = ν' S := by
  classical
  let x : ℝ := (a + b) / 2
  have hx_ab : x ∈ Set.Ioo a b := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hx_int : x ∈ interior I := by
    refine isOpen_Ioo.subset_interior_iff.2 ?_ hx_ab
    exact Set.Ioo_subset_Icc_self.trans
      (hP.ordConnected.out (interior_subset ha) (interior_subset hb))
  have hx_cl : x ∈ closure I := subset_closure (interior_subset hx_int)
  have ha_cl : (a : EReal) ∈ closure ((↑) '' I : Set EReal) :=
    subset_closure ⟨a, interior_subset ha, rfl⟩
  have hb_cl : (b : EReal) ∈ closure ((↑) '' I : Set EReal) :=
    subset_closure ⟨b, interior_subset hb, rfl⟩
  have hg : Measurable (fun y : ℝ ↦ intervalGreenFunction (a : EReal) (b : EReal) x y) :=
    (RowComparison.continuous_green a b x).measurable
  let f : ℝ → ℝ≥0∞ := fun y ↦
    if y ∈ S then (intervalGreenFunction (a : EReal) (b : EReal) x y)⁻¹ else 0
  have hf : Measurable f := by
    refine Measurable.ite hS hg.inv measurable_const
  have hprod : ∀ y : ℝ, intervalGreenFunction (a : EReal) (b : EReal) x y * f y =
      S.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) y := by
    intro y
    by_cases hy : y ∈ S
    · have hy_ab : y ∈ Set.Ioo a b := hSub hy
      have hg0 : intervalGreenFunction (a : EReal) (b : EReal) x y ≠ 0 :=
        RowComparison.green_ne_zero hx_ab hy_ab
      have hgt : intervalGreenFunction (a : EReal) (b : EReal) x y ≠ ∞ := by
        simp [intervalGreenFunction]
      simp only [f, hy, ↓reduceIte, Set.indicator_of_mem hy]
      exact ENNReal.mul_inv_cancel hg0 hgt
    · simp only [f, hy, ↓reduceIte, Set.indicator_of_notMem hy, mul_zero]
  have hocc := lintegral_lintegral_firstHitTimePair_eq hP hν (f := f) hf
    (Or.inl ⟨ha_cl, hb_cl⟩) hx_cl (EReal.coe_le_coe_iff.2 hx_ab.1.le) (EReal.coe_le_coe_iff.2 hx_ab.2.le)
  have hocc' := lintegral_lintegral_firstHitTimePair_eq hP hν' (f := f) hf
    (Or.inl ⟨ha_cl, hb_cl⟩) hx_cl (EReal.coe_le_coe_iff.2 hx_ab.1.le) (EReal.coe_le_coe_iff.2 hx_ab.2.le)
  have hright : (∫⁻ y, intervalGreenFunction (a : EReal) (b : EReal) x y * f y ∂ν) =
      (∫⁻ y, intervalGreenFunction (a : EReal) (b : EReal) x y * f y ∂ν') := hocc.symm.trans hocc'
  calc ν S = ∫⁻ y, S.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) y ∂ν := by
        rw [lintegral_indicator hS (fun _ : ℝ ↦ (1 : ℝ≥0∞)), setLIntegral_one]
    _ = ∫⁻ y, intervalGreenFunction (a : EReal) (b : EReal) x y * f y ∂ν := by
        refine lintegral_congr fun y ↦ (hprod y).symm
    _ = ∫⁻ y, intervalGreenFunction (a : EReal) (b : EReal) x y * f y ∂ν' := hright
    _ = ∫⁻ y, S.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) y ∂ν' := by
        refine lintegral_congr fun y ↦ hprod y
    _ = ν' S := by
        rw [lintegral_indicator hS (fun _ : ℝ ↦ (1 : ℝ≥0∞)), setLIntegral_one]

/-- Two time-change measures agree, on measurable sets, on all of the interior. -/
private lemma measure_eq_on_interior (hP : IsRegularDiffusion I P) {ν ν' : Measure ℝ}
    (hν : IsTimeChangeMeasure I P ν) (hν' : IsTimeChangeMeasure I P ν')
    {S : Set ℝ} (hS : MeasurableSet S) :
    ν (S ∩ interior I) = ν' (S ∩ interior I) := by
  obtain ⟨a, b, hab, hex⟩ := IntervalEnds.exhaust hP.ordConnected hP.nonempty_interior
  let T : ℕ → Set ℝ := fun n ↦ S ∩ Set.Ioo (a n) (b n)
  have hTmeas : ∀ n, MeasurableSet (T n) := fun n => hS.inter isOpen_Ioo.measurableSet
  have hTeq : ∀ n, ν (T n) = ν' (T n) := fun n =>
    measure_eq_on_Ioo hP hν hν' (hab n).1 (hab n).2.1 (hab n).2.2.1 (hTmeas n) Set.inter_subset_right
  have hanti : Antitone a := antitone_nat_of_succ_le fun n => le_of_lt (hab n).2.2.2.1
  have hmono_b : Monotone b := monotone_nat_of_le_succ fun n => le_of_lt (hab n).2.2.2.2
  have hTmono : Monotone T := by
    intro m n hmn y hy
    refine ⟨hy.1, ?_, ?_⟩
    · exact lt_of_le_of_lt (hanti hmn) hy.2.1
    · exact lt_of_lt_of_le hy.2.2 (hmono_b hmn)
  have hInter : S ∩ interior I = ⋃ n, T n := by
    rw [hex]
    ext y
    simp [T]
  calc ν (S ∩ interior I) = ν (⋃ n, T n) := by rw [hInter]
    _ = ⨆ n, ν (T n) := hTmono.measure_iUnion
    _ = ⨆ n, ν' (T n) := by simp only [hTeq]
    _ = ν' (⋃ n, T n) := (hTmono.measure_iUnion (μ := ν')).symm
    _ = ν' (S ∩ interior I) := by rw [hInter]

/-- Two time-change measures give the same mass to a reflecting endpoint of `I`. -/
private lemma measure_singleton_eq_of_isReflectingPoint (hP : IsRegularDiffusion I P) {ν ν' : Measure ℝ}
    (hν : IsTimeChangeMeasure I P ν) (hν' : IsTimeChangeMeasure I P ν')
    {e : ℝ} (he : e ∈ closure I \ interior I) (href : IsReflectingPoint P (e : EReal)) :
    ν {e} = ν' {e} := by
  classical
  obtain ⟨lo, hi, hlt, hcl, hint, hclI, hends⟩ :=
    IntervalEnds.ends hP.ordConnected hP.nonempty_interior
  have he_Icc : (e : EReal) ∈ Set.Icc lo hi := by
    have h := he.1
    rwa [hclI] at h
  have he_not_int : (e : EReal) ∉ Set.Ioo lo hi := by
    intro hmem
    have hmem' : (e : EReal) ∈ ((↑) '' interior I : Set EReal) := by rwa [hint]
    obtain ⟨z, hz, hze⟩ := hmem'
    have hze' : z = e := EReal.coe_injective hze
    rw [hze'] at hz
    exact he.2 hz
  have hcases : (e : EReal) = lo ∨ (e : EReal) = hi := by
    rcases eq_or_lt_of_le he_Icc.1 with hlo | hlo
    · exact Or.inl hlo.symm
    · exact Or.inr (le_antisymm he_Icc.2 (le_of_not_gt fun h => he_not_int ⟨hlo, h⟩))
  obtain ⟨c, hc_int⟩ := hP.nonempty_interior
  have hc_Ioo : (c : EReal) ∈ Set.Ioo lo hi := by
    have hmem : (c : EReal) ∈ ((↑) '' interior I : Set EReal) := ⟨c, hc_int, rfl⟩
    rwa [hint] at hmem
  have hbase := base_of_isTimeChangeMeasure hP hν
  have hbase' := base_of_isTimeChangeMeasure hP hν'
  have hnotabs : ¬ IsAbsorbingPoint P (e : EReal) :=
    (isReflectingPoint_iff_not_isAbsorbingPoint hP (e : EReal)).1.mp href
  have he_not_sing : e ∉ ν.singularitySet := fun h =>
    hnotabs ((EdgeBehavior.behavior hP hν he).1.mpr h)
  have he_not_sing' : e ∉ ν'.singularitySet := fun h =>
    hnotabs ((EdgeBehavior.behavior hP hν' he).1.mpr h)
  let f : ℝ → ℝ≥0∞ := fun y ↦ if y = e then 1 else 0
  have hf : Measurable f :=
    (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ≥0∞)).indicator (measurableSet_singleton e)
  obtain ⟨W, hw⟩ := Kallenberg.Internal.LocalTime.exists_isRealBrownianFamily
  rcases hcases with heq | heq
  · -- left endpoint
    have he_lt_c : (e : EReal) < (c : EReal) := by
      rw [heq]
      exact hc_Ioo.1
    have hec : e < c := EReal.coe_lt_coe_iff.1 he_lt_c
    have hc_no_sing : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo (⊥ : EReal) (c : EReal) := by
      intro y hy hmem
      rw [Set.mem_Ioo] at hmem
      have hy_cl : y ∈ closure I := (SpeedSupport.facts hbase).2.2.2.1 hy
      have hy_Icc : (y : EReal) ∈ Set.Icc lo hi := by
        have h := hy_cl
        rwa [hclI] at h
      have he_le_y : (e : EReal) ≤ (y : EReal) := by
        rw [heq]
        exact hy_Icc.1
      have hy_eq_e : y = e := by
        rcases lt_or_eq_of_le he_le_y with hylt | hyeq
        · have hy_int : y ∈ interior I := by
            have hmemI : (y : EReal) ∈ ((↑) '' interior I : Set EReal) := by
              rw [hint]
              have h1 : lo < (y : EReal) := by
                rw [← heq]
                exact hylt
              exact Set.mem_Ioo.mpr ⟨h1, lt_of_lt_of_le hmem.2 hc_Ioo.2.le⟩
            obtain ⟨z, hz, hzy⟩ := hmemI
            have hzy' : z = y := EReal.coe_injective hzy
            rwa [hzy'] at hz
          exact absurd hy ((Set.disjoint_left.1 (SpeedSupport.facts hbase).2.2.1) hy_int)
        · exact (EReal.coe_injective hyeq).symm
      rw [hy_eq_e] at hy
      exact he_not_sing hy
    have hc_no_sing' : ∀ y ∈ ν'.singularitySet, (y : EReal) ∉ Set.Ioo (⊥ : EReal) (c : EReal) := by
      intro y hy hmem
      rw [Set.mem_Ioo] at hmem
      have hy_cl : y ∈ closure I := (SpeedSupport.facts hbase').2.2.2.1 hy
      have hy_Icc : (y : EReal) ∈ Set.Icc lo hi := by
        have h := hy_cl
        rwa [hclI] at h
      have he_le_y : (e : EReal) ≤ (y : EReal) := by
        rw [heq]
        exact hy_Icc.1
      have hy_eq_e : y = e := by
        rcases lt_or_eq_of_le he_le_y with hylt | hyeq
        · have hy_int : y ∈ interior I := by
            have hmemI : (y : EReal) ∈ ((↑) '' interior I : Set EReal) := by
              rw [hint]
              have h1 : lo < (y : EReal) := by
                rw [← heq]
                exact hylt
              exact Set.mem_Ioo.mpr ⟨h1, lt_of_lt_of_le hmem.2 hc_Ioo.2.le⟩
            obtain ⟨z, hz, hzy⟩ := hmemI
            have hzy' : z = y := EReal.coe_injective hzy
            rwa [hzy'] at hz
          exact absurd hy ((Set.disjoint_left.1 (SpeedSupport.facts hbase').2.2.1) hy_int)
        · exact (EReal.coe_injective hyeq).symm
      rw [hy_eq_e] at hy
      exact he_not_sing' hy
    have hd : ∀ y : ℝ, (y : EReal) = (⊥ : EReal) ∨ (y : EReal) = (c : EReal) → y ∈ closure I := by
      intro y hy
      rcases hy with h | h
      · exact absurd h (EReal.coe_ne_bot y)
      · rw [EReal.coe_injective h]
        exact subset_closure (interior_subset hc_int)
    have hgreen : intervalGreenFunction (⊥ : EReal) (c : EReal) e e = ENNReal.ofReal (2 * (c - e)) := by
      simp [intervalGreenFunction, EReal.toReal_coe]
    let F : ContinuousPath EReal → ℝ≥0∞ := fun ω ↦
      ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair (⊥ : EReal) (c : EReal) ω.1},
        f (ω.1 t).toReal ∂lebesgueNNReal
    have hF : Measurable F := measurable_occupation (⊥ : EReal) (c : EReal) hf
    have hlaw := NaturalClock.law hν hbase hw he.1
    have hlaw' := NaturalClock.law hν' hbase' hw he.1
    have hLν : (∫⁻ w, F (TraceContinuity.changed ν w) ∂W e) = ∫⁻ ω, F ω ∂P (e : EReal) := by
      rw [hlaw, lintegral_map hF (TraceContinuity.meas ν)]
    have hLν' : (∫⁻ w, F (TraceContinuity.changed ν' w) ∂W e) = ∫⁻ ω, F ω ∂P (e : EReal) := by
      rw [hlaw', lintegral_map hF (TraceContinuity.meas ν')]
    have hL_eq : (∫⁻ w, F (TraceContinuity.changed ν w) ∂W e) =
        (∫⁻ w, F (TraceContinuity.changed ν' w) ∂W e) := hLν.trans hLν'.symm
    have hpotν : (∫⁻ w, F (TraceContinuity.changed ν w) ∂W e) =
        ∫⁻ y, intervalGreenFunction (⊥ : EReal) (c : EReal) e y * f y ∂ν := by
      simpa only [F] using
        (ExitPotential.potential (I := I) (W := W) (ν := ν) (x := e) hbase hw
          (a := (⊥ : EReal)) (b := (c : EReal)) bot_le he_lt_c.le hc_no_sing hd hf)
    have hpotν' : (∫⁻ w, F (TraceContinuity.changed ν' w) ∂W e) =
        ∫⁻ y, intervalGreenFunction (⊥ : EReal) (c : EReal) e y * f y ∂ν' := by
      simpa only [F] using
        (ExitPotential.potential (I := I) (W := W) (ν := ν') (x := e) hbase' hw
          (a := (⊥ : EReal)) (b := (c : EReal)) bot_le he_lt_c.le hc_no_sing' hd hf)
    have hR (μ : Measure ℝ) :
        (∫⁻ y, intervalGreenFunction (⊥ : EReal) (c : EReal) e y * f y ∂μ) =
          ENNReal.ofReal (2 * (c - e)) * μ {e} := by
      have hcongr : (fun y : ℝ ↦ intervalGreenFunction (⊥ : EReal) (c : EReal) e y * f y) =
          Set.indicator ({e} : Set ℝ) (fun y : ℝ ↦ intervalGreenFunction (⊥ : EReal) (c : EReal) e y) := by
        funext y
        by_cases hy : y = e
        · subst hy; simp [f]
        · simp [f, hy]
      calc ∫⁻ y, intervalGreenFunction (⊥ : EReal) (c : EReal) e y * f y ∂μ
          = ∫⁻ y, Set.indicator ({e} : Set ℝ) (fun y : ℝ ↦ intervalGreenFunction (⊥ : EReal) (c : EReal) e y) y ∂μ := by
              rw [hcongr]
        _ = ∫⁻ y in {e}, intervalGreenFunction (⊥ : EReal) (c : EReal) e y ∂μ := by
              rw [lintegral_indicator (measurableSet_singleton e)]
        _ = intervalGreenFunction (⊥ : EReal) (c : EReal) e e * μ {e} := lintegral_singleton _ e
        _ = ENNReal.ofReal (2 * (c - e)) * μ {e} := by rw [hgreen]
    have hν_eq : ENNReal.ofReal (2 * (c - e)) * ν {e} =
        ENNReal.ofReal (2 * (c - e)) * ν' {e} := by
      calc ENNReal.ofReal (2 * (c - e)) * ν {e}
          = ∫⁻ y, intervalGreenFunction (⊥ : EReal) (c : EReal) e y * f y ∂ν := (hR ν).symm
        _ = ∫⁻ w, F (TraceContinuity.changed ν w) ∂W e := hpotν.symm
        _ = ∫⁻ w, F (TraceContinuity.changed ν' w) ∂W e := hL_eq
        _ = ∫⁻ y, intervalGreenFunction (⊥ : EReal) (c : EReal) e y * f y ∂ν' := hpotν'
        _ = ENNReal.ofReal (2 * (c - e)) * ν' {e} := hR ν'
    have h0 : ENNReal.ofReal (2 * (c - e)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have htop : ENNReal.ofReal (2 * (c - e)) ≠ ∞ := ENNReal.ofReal_ne_top
    calc ν {e}
        = (ENNReal.ofReal (2 * (c - e)))⁻¹ * (ENNReal.ofReal (2 * (c - e)) * ν {e}) :=
            (ENNReal.inv_mul_cancel_left (b := ν {e}) h0 htop).symm
      _ = (ENNReal.ofReal (2 * (c - e)))⁻¹ * (ENNReal.ofReal (2 * (c - e)) * ν' {e}) := by rw [hν_eq]
      _ = ν' {e} := ENNReal.inv_mul_cancel_left (b := ν' {e}) h0 htop
  · -- right endpoint
    have hc_lt_e : (c : EReal) < (e : EReal) := by
      rw [heq]
      exact hc_Ioo.2
    have hce : c < e := EReal.coe_lt_coe_iff.1 hc_lt_e
    have hc_no_sing : ∀ y ∈ ν.singularitySet, (y : EReal) ∉ Set.Ioo (c : EReal) ⊤ := by
      intro y hy hmem
      rw [Set.mem_Ioo] at hmem
      have hy_cl : y ∈ closure I := (SpeedSupport.facts hbase).2.2.2.1 hy
      have hy_Icc : (y : EReal) ∈ Set.Icc lo hi := by
        have h := hy_cl
        rwa [hclI] at h
      have hy_le_e : (y : EReal) ≤ (e : EReal) := by
        rw [heq]
        exact hy_Icc.2
      have hy_eq_e : y = e := by
        rcases lt_or_eq_of_le hy_le_e with hylt | hyeq
        · have hy_int : y ∈ interior I := by
            have hmemI : (y : EReal) ∈ ((↑) '' interior I : Set EReal) := by
              rw [hint]
              have h2 : (y : EReal) < hi := by
                rw [← heq]
                exact hylt
              exact Set.mem_Ioo.mpr ⟨lt_of_lt_of_le hc_Ioo.1 hmem.1.le, h2⟩
            obtain ⟨z, hz, hzy⟩ := hmemI
            have hzy' : z = y := EReal.coe_injective hzy
            rwa [hzy'] at hz
          exact absurd hy ((Set.disjoint_left.1 (SpeedSupport.facts hbase).2.2.1) hy_int)
        · exact EReal.coe_injective hyeq
      rw [hy_eq_e] at hy
      exact he_not_sing hy
    have hc_no_sing' : ∀ y ∈ ν'.singularitySet, (y : EReal) ∉ Set.Ioo (c : EReal) ⊤ := by
      intro y hy hmem
      rw [Set.mem_Ioo] at hmem
      have hy_cl : y ∈ closure I := (SpeedSupport.facts hbase').2.2.2.1 hy
      have hy_Icc : (y : EReal) ∈ Set.Icc lo hi := by
        have h := hy_cl
        rwa [hclI] at h
      have hy_le_e : (y : EReal) ≤ (e : EReal) := by
        rw [heq]
        exact hy_Icc.2
      have hy_eq_e : y = e := by
        rcases lt_or_eq_of_le hy_le_e with hylt | hyeq
        · have hy_int : y ∈ interior I := by
            have hmemI : (y : EReal) ∈ ((↑) '' interior I : Set EReal) := by
              rw [hint]
              have h2 : (y : EReal) < hi := by
                rw [← heq]
                exact hylt
              exact Set.mem_Ioo.mpr ⟨lt_of_lt_of_le hc_Ioo.1 hmem.1.le, h2⟩
            obtain ⟨z, hz, hzy⟩ := hmemI
            have hzy' : z = y := EReal.coe_injective hzy
            rwa [hzy'] at hz
          exact absurd hy ((Set.disjoint_left.1 (SpeedSupport.facts hbase').2.2.1) hy_int)
        · exact EReal.coe_injective hyeq
      rw [hy_eq_e] at hy
      exact he_not_sing' hy
    have hd : ∀ y : ℝ, (y : EReal) = (c : EReal) ∨ (y : EReal) = (⊤ : EReal) → y ∈ closure I := by
      intro y hy
      rcases hy with h | h
      · rw [EReal.coe_injective h]
        exact subset_closure (interior_subset hc_int)
      · exact absurd h (EReal.coe_ne_top y)
    have hgreen : intervalGreenFunction (c : EReal) ⊤ e e = ENNReal.ofReal (2 * (e - c)) := by
      simp [intervalGreenFunction, EReal.toReal_coe]
    let F : ContinuousPath EReal → ℝ≥0∞ := fun ω ↦
      ∫⁻ t in {t : ℝ≥0 | (t : WithTop ℝ≥0) < firstHitTimePair (c : EReal) (⊤ : EReal) ω.1},
        f (ω.1 t).toReal ∂lebesgueNNReal
    have hF : Measurable F := measurable_occupation (c : EReal) (⊤ : EReal) hf
    have hlaw := NaturalClock.law hν hbase hw he.1
    have hlaw' := NaturalClock.law hν' hbase' hw he.1
    have hLν : (∫⁻ w, F (TraceContinuity.changed ν w) ∂W e) = ∫⁻ ω, F ω ∂P (e : EReal) := by
      rw [hlaw, lintegral_map hF (TraceContinuity.meas ν)]
    have hLν' : (∫⁻ w, F (TraceContinuity.changed ν' w) ∂W e) = ∫⁻ ω, F ω ∂P (e : EReal) := by
      rw [hlaw', lintegral_map hF (TraceContinuity.meas ν')]
    have hL_eq : (∫⁻ w, F (TraceContinuity.changed ν w) ∂W e) =
        (∫⁻ w, F (TraceContinuity.changed ν' w) ∂W e) := hLν.trans hLν'.symm
    have hpotν : (∫⁻ w, F (TraceContinuity.changed ν w) ∂W e) =
        ∫⁻ y, intervalGreenFunction (c : EReal) ⊤ e y * f y ∂ν := by
      simpa only [F] using
        (ExitPotential.potential (I := I) (W := W) (ν := ν) (x := e) hbase hw
          (a := (c : EReal)) (b := (⊤ : EReal)) hc_lt_e.le le_top hc_no_sing hd hf)
    have hpotν' : (∫⁻ w, F (TraceContinuity.changed ν' w) ∂W e) =
        ∫⁻ y, intervalGreenFunction (c : EReal) ⊤ e y * f y ∂ν' := by
      simpa only [F] using
        (ExitPotential.potential (I := I) (W := W) (ν := ν') (x := e) hbase' hw
          (a := (c : EReal)) (b := (⊤ : EReal)) hc_lt_e.le le_top hc_no_sing' hd hf)
    have hR (μ : Measure ℝ) :
        (∫⁻ y, intervalGreenFunction (c : EReal) ⊤ e y * f y ∂μ) =
          ENNReal.ofReal (2 * (e - c)) * μ {e} := by
      have hcongr : (fun y : ℝ ↦ intervalGreenFunction (c : EReal) ⊤ e y * f y) =
          Set.indicator ({e} : Set ℝ) (fun y : ℝ ↦ intervalGreenFunction (c : EReal) ⊤ e y) := by
        funext y
        by_cases hy : y = e
        · subst hy; simp [f]
        · simp [f, hy]
      calc ∫⁻ y, intervalGreenFunction (c : EReal) ⊤ e y * f y ∂μ
          = ∫⁻ y, Set.indicator ({e} : Set ℝ) (fun y : ℝ ↦ intervalGreenFunction (c : EReal) ⊤ e y) y ∂μ := by
              rw [hcongr]
        _ = ∫⁻ y in {e}, intervalGreenFunction (c : EReal) ⊤ e y ∂μ := by
              rw [lintegral_indicator (measurableSet_singleton e)]
        _ = intervalGreenFunction (c : EReal) ⊤ e e * μ {e} := lintegral_singleton _ e
        _ = ENNReal.ofReal (2 * (e - c)) * μ {e} := by rw [hgreen]
    have hν_eq : ENNReal.ofReal (2 * (e - c)) * ν {e} =
        ENNReal.ofReal (2 * (e - c)) * ν' {e} := by
      calc ENNReal.ofReal (2 * (e - c)) * ν {e}
          = ∫⁻ y, intervalGreenFunction (c : EReal) ⊤ e y * f y ∂ν := (hR ν).symm
        _ = ∫⁻ w, F (TraceContinuity.changed ν w) ∂W e := hpotν.symm
        _ = ∫⁻ w, F (TraceContinuity.changed ν' w) ∂W e := hL_eq
        _ = ∫⁻ y, intervalGreenFunction (c : EReal) ⊤ e y * f y ∂ν' := hpotν'
        _ = ENNReal.ofReal (2 * (e - c)) * ν' {e} := hR ν'
    have h0 : ENNReal.ofReal (2 * (e - c)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by linarith)).ne'
    have htop : ENNReal.ofReal (2 * (e - c)) ≠ ∞ := ENNReal.ofReal_ne_top
    calc ν {e}
        = (ENNReal.ofReal (2 * (e - c)))⁻¹ * (ENNReal.ofReal (2 * (e - c)) * ν {e}) :=
            (ENNReal.inv_mul_cancel_left (b := ν {e}) h0 htop).symm
      _ = (ENNReal.ofReal (2 * (e - c)))⁻¹ * (ENNReal.ofReal (2 * (e - c)) * ν' {e}) := by rw [hν_eq]
      _ = ν' {e} := ENNReal.inv_mul_cancel_left (b := ν' {e}) h0 htop

/-- [kallenberg2021], Theorem 33.9 (i): two time-change measures for the same regular diffusion
agree on every set whose points of the closure of `I` lie in the interior of `I` or at reflecting
endpoints. -/
theorem measure_eq_of_isTimeChangeMeasure (hP : IsRegularDiffusion I P) {ν ν' : Measure ℝ}
    (hν : IsTimeChangeMeasure I P ν) (hν' : IsTimeChangeMeasure I P ν') {B : Set ℝ}
    (hB : ∀ e ∈ B, e ∈ closure I → e ∈ interior I ∨ IsReflectingPoint P (e : EReal)) :
    ν B = ν' B := by
  classical
  have hD_countable : (closure I \ interior I).Countable := by
    obtain ⟨lo, hi, hlt, hcl, hint, hclI, hends⟩ :=
      IntervalEnds.ends hP.ordConnected hP.nonempty_interior
    have hDsub : closure I \ interior I ⊆
        {x : ℝ | (x : EReal) = lo} ∪ {x : ℝ | (x : EReal) = hi} := by
      intro x hx
      have hx_Icc : (x : EReal) ∈ Set.Icc lo hi := by
        have h := hx.1
        rwa [hclI] at h
      have hx_not_Ioo : (x : EReal) ∉ Set.Ioo lo hi := by
        intro hmem
        have hmem' : (x : EReal) ∈ ((↑) '' interior I : Set EReal) := by rwa [hint]
        obtain ⟨z, hz, hzx⟩ := hmem'
        have hzx' : z = x := EReal.coe_injective hzx
        rw [hzx'] at hz
        exact hx.2 hz
      rcases eq_or_lt_of_le hx_Icc.1 with hlo | hlo
      · exact Or.inl hlo.symm
      · exact Or.inr (le_antisymm hx_Icc.2 (le_of_not_gt fun h => hx_not_Ioo ⟨hlo, h⟩))
    have hsub_left : ({x : ℝ | (x : EReal) = lo}).Subsingleton := by
      intro x hx y hy
      exact EReal.coe_injective (hx.trans hy.symm)
    have hsub_right : ({x : ℝ | (x : EReal) = hi}).Subsingleton := by
      intro x hx y hy
      exact EReal.coe_injective (hx.trans hy.symm)
    exact Set.Countable.mono hDsub
      (Set.Countable.union hsub_left.countable hsub_right.countable)
  let E : Set ℝ := {e : ℝ | e ∈ closure I \ interior I ∧ IsReflectingPoint P (e : EReal)}
  have hE_countable : E.Countable := hD_countable.mono fun e he => he.1
  have hE_meas : MeasurableSet E := hE_countable.measurableSet
  let C : Set ℝ := interior I ∪ E
  have hC_meas : MeasurableSet C := isOpen_interior.measurableSet.union hE_meas
  have hrestrict : ν.restrict C = ν'.restrict C := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.restrict_apply' (μ := ν) hC_meas, Measure.restrict_apply' (μ := ν') hC_meas]
    have hSC : S ∩ C = (S ∩ interior I) ∪ (S ∩ E) := by
      rw [show C = interior I ∪ E from rfl, Set.inter_union_distrib_left]
    have hdisj : Disjoint (S ∩ interior I) (S ∩ E) := by
      refine Set.disjoint_left.mpr fun y hyI hyE => ?_
      exact hyE.2.1.2 hyI.2
    have hTE : ν (S ∩ E) = ν' (S ∩ E) := by
      have hT_countable : (S ∩ E).Countable := hD_countable.mono fun e he => he.2.1
      have htsum (μ : Measure ℝ) :
          μ (S ∩ E) = ∑' x : (S ∩ E : Set ℝ), μ {x.1} := by
        have h := tsum_measure_preimage_singleton (μ := μ) (s := S ∩ E) hT_countable
          (f := id) (fun y _ => measurableSet_singleton y)
        simpa using h.symm
      rw [htsum ν, htsum ν']
      refine tsum_congr fun x => ?_
      exact measure_singleton_eq_of_isReflectingPoint hP hν hν' x.2.2.1 x.2.2.2
    calc ν (S ∩ C) = ν ((S ∩ interior I) ∪ (S ∩ E)) := by rw [hSC]
      _ = ν (S ∩ interior I) + ν (S ∩ E) := measure_union hdisj (hS.inter hE_meas)
      _ = ν' (S ∩ interior I) + ν' (S ∩ E) := by
            rw [measure_eq_on_interior hP hν hν' hS, hTE]
      _ = ν' ((S ∩ interior I) ∪ (S ∩ E)) := (measure_union hdisj (hS.inter hE_meas)).symm
      _ = ν' (S ∩ C) := by rw [hSC]
  have hBsub : B ⊆ C ∪ (closure I)ᶜ := by
    intro x hx
    by_cases hcl : x ∈ closure I
    · by_cases hxint : x ∈ interior I
      · exact Or.inl (Or.inl hxint)
      · rcases hB x hx hcl with h | h
        · exact absurd h hxint
        · exact Or.inl (Or.inr ⟨⟨hcl, hxint⟩, h⟩)
    · exact Or.inr hcl
  have hEq (μ : Measure ℝ) (hμ : μ (closure I)ᶜ = 0) : μ B = μ (B ∩ C) := by
    apply le_antisymm
    · have hsub : B ⊆ (B ∩ C) ∪ (closure I)ᶜ := by
        intro x hx
        rcases hBsub hx with hxC | hxN
        · exact Or.inl ⟨hx, hxC⟩
        · exact Or.inr hxN
      have hle : μ B ≤ μ ((B ∩ C) ∪ (closure I)ᶜ) := measure_mono hsub
      have hle2 : μ ((B ∩ C) ∪ (closure I)ᶜ) ≤ μ (B ∩ C) + μ (closure I)ᶜ :=
        measure_union_le _ _
      have hle3 : μ (B ∩ C) + μ (closure I)ᶜ = μ (B ∩ C) := by rw [hμ, add_zero]
      exact hle.trans (hle2.trans hle3.le)
    · exact measure_mono Set.inter_subset_left
  calc ν B = ν (B ∩ C) := hEq ν hν.measure_compl_closure
    _ = (ν.restrict C) B := (Measure.restrict_apply' (μ := ν) hC_meas).symm
    _ = (ν'.restrict C) B := by rw [hrestrict]
    _ = ν' (B ∩ C) := Measure.restrict_apply' (μ := ν') hC_meas
    _ = ν' B := (hEq ν' hν'.measure_compl_closure).symm
