/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.PredictableRandomSigns
public import Kallenberg.Internal.StochasticIntegrators.PredictableElementaryRounding
public import Kallenberg.Internal.StochasticIntegrators.UnitIntervalExtension

/-! # Stochastic integrators and predictable transformations helpers: `𝓕`-exchangeable processes are semi-martingales

The elementary integrals of an exchangeable process are bounded in probability, uniformly in the
integrands bounded by `1`, so the process is a semi-martingale. The two theorems at the end are used
in `Kallenberg.StochasticIntegrators.PredictableInvariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.StochasticIntegrators

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {T : ℝ≥0} {N : ℕ}

private lemma coord_sum_indicator {a : Fin N → Set Ω} (i : Fin d) (ω : Ω) :
    (∑ j : Fin N, (a j).indicator (fun ω ↦ gridIncrement X T N j ω) ω) i =
    ∑ j : Fin N, (a j).indicator (fun ω ↦ (gridIncrement X T N j ω) i) ω := by
  have h := map_sum (EuclideanSpace.projₗ (𝕜 := ℝ) i)
    (fun j : Fin N ↦ (a j).indicator (fun ω ↦ gridIncrement X T N j ω) ω) Finset.univ
  simp only [EuclideanSpace.projₗ, PiLp.projₗ_apply] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : ω ∈ a j <;> simp [Set.indicator, hj]

private lemma measure_lt_abs_sum_indicator_coord_gridIncrement_le
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P) {a : Fin N → Set Ω}
    (ha : ∀ j : Fin N, MeasurableSet[𝓕 (gridTime T N j)] (a j)) (i : Fin d) (r : ℝ) :
    P {ω | r < |∑ j : Fin N,
      (a j).indicator (fun ω ↦ (gridIncrement X T N j ω) i) ω|} ≤ initialTail X P T r := by
  refine (measure_mono ?_).trans (measure_lt_norm_sum_le_initialTail hX ha r)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [← coord_sum_indicator (X := X) (a := a) i ω] at hω
  have hnorm : |(∑ j : Fin N, (a j).indicator (gridIncrement X T N j) ω) i| ≤
      ‖∑ j : Fin N, (a j).indicator (gridIncrement X T N j) ω‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (∑ j : Fin N, (a j).indicator (gridIncrement X T N j) ω) i
  linarith

private lemma measure_lt_abs_sum_sign_mul_coord_le
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P) (i : Fin d) (e : Fin N → Bool) (r : ℝ) :
    P {ω | 2 * r < |∑ j : Fin N, signOfBool (e j) * (gridIncrement X T N j ω) i|} ≤
      2 * initialTail X P T r := by
  classical
  let A : Fin N → Set Ω := fun j ↦ if e j then Set.univ else ∅
  have hA : ∀ j : Fin N, MeasurableSet[𝓕 (gridTime T N j)] (A j) := by
    intro j
    by_cases he : e j <;> simp [A, he]
  have hAc : ∀ j : Fin N, MeasurableSet[𝓕 (gridTime T N j)] (A j)ᶜ := fun j ↦ (hA j).compl
  let D : Fin N → Ω → ℝ := fun j ω ↦ (gridIncrement X T N j ω) i
  let Splus : Ω → ℝ := fun ω ↦ ∑ j : Fin N, (A j).indicator (D j) ω
  let Sminus : Ω → ℝ := fun ω ↦ ∑ j : Fin N, (A j)ᶜ.indicator (D j) ω
  have hdecomp : ∀ ω, (∑ j : Fin N, signOfBool (e j) * D j ω) = Splus ω - Sminus ω := by
    intro ω
    simp only [Splus, Sminus, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases he : e j
    · simp [A, he, signOfBool, Set.indicator]
    · simp [A, he, signOfBool, Set.indicator]
  have hsub : {ω | 2 * r < |∑ j : Fin N, signOfBool (e j) * (gridIncrement X T N j ω) i|}
      ⊆ {ω | r < |Splus ω|} ∪ {ω | r < |Sminus ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hdecomp ω] at hω
    by_contra h
    have h1 : |Splus ω| ≤ r := le_of_not_gt (fun h1 ↦ h (Or.inl h1))
    have h2 : |Sminus ω| ≤ r := le_of_not_gt (fun h2 ↦ h (Or.inr h2))
    have h3 : |Splus ω - Sminus ω| ≤ |Splus ω| + |Sminus ω| := abs_sub _ _
    linarith
  calc
    P {ω | 2 * r < |∑ j : Fin N, signOfBool (e j) * (gridIncrement X T N j ω) i|}
        ≤ P ({ω | r < |Splus ω|} ∪ {ω | r < |Sminus ω|}) := measure_mono hsub
    _ ≤ P {ω | r < |Splus ω|} + P {ω | r < |Sminus ω|} := measure_union_le _ _
    _ ≤ initialTail X P T r + initialTail X P T r := by
          refine add_le_add ?_ ?_
          · exact measure_lt_abs_sum_indicator_coord_gridIncrement_le hX hA i r
          · exact measure_lt_abs_sum_indicator_coord_gridIncrement_le hX hAc i r
    _ = 2 * initialTail X P T r := by ring

omit [IsProbabilityMeasure P] in
private lemma measurable_coord_gridIncrement
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P) (i : Fin d) (j : Fin N) :
    Measurable (fun ω ↦ (gridIncrement X T N j ω) i) := by
  have hdiff : Measurable (fun ω ↦ gridIncrement X T N j ω) :=
    (hX.measurable (gridTime T N (j + 1))).sub (hX.measurable (gridTime T N j))
  exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp hdiff

private lemma measure_lt_sum_sq_coord_gridIncrement_le
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P) (i : Fin d) {r : ℝ} (hr : 0 < r) :
    P {ω | 8 * r ^ 2 < ∑ j : Fin N, ((gridIncrement X T N j ω) i) ^ 2} ≤
      24 * initialTail X P T r := by
  have hD : ∀ j : Fin N, Measurable (fun ω ↦ (gridIncrement X T N j ω) i) :=
    fun j ↦ measurable_coord_gridIncrement hX i j
  have hsign : ∀ e : Fin N → Bool,
      P {ω | 2 * r < |∑ j : Fin N, signOfBool (e j) * (gridIncrement X T N j ω) i|} ≤
        2 * initialTail X P T r := fun e ↦
    measure_lt_abs_sum_sign_mul_coord_le hX i e r
  exact measure_lt_sum_sq_le_of_sign_bounds hD hr hsign

private lemma measure_lt_abs_sum_mul_coord_gridIncrement_le
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    {H : Fin N → Ω → ℝ} (hH_meas : ∀ j : Fin N, Measurable[𝓕 (gridTime T N j)] (H j))
    (hH_bounds : ∀ j ω, 0 ≤ H j ω ∧ H j ω ≤ 1)
    (i : Fin d) {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    P {ω | 2 * r < |∑ j : Fin N, H j ω * (gridIncrement X T N j ω) i|} ≤
      initialTail X P T r +
        P {ω | q < ∑ j : Fin N, ((gridIncrement X T N j ω) i) ^ 2} +
        ENNReal.ofReal (q / (4 * r ^ 2)) := by
  classical
  let D : Fin N → Ω → ℝ := fun j ω ↦ (gridIncrement X T N j ω) i
  let S : Ω → ℝ := fun ω ↦ ∑ j, H j ω * D j ω
  let Q : Ω → ℝ := fun ω ↦ ∑ j, (D j ω) ^ 2
  let ν : Measure (Fin N → I) := Measure.pi fun _ : Fin N ↦ (volume : Measure I)
  have hD : ∀ j, Measurable (D j) := fun j ↦ measurable_coord_gridIncrement hX i j
  have hHm : ∀ j, Measurable (H j) := fun j ↦
    (hH_meas j).mono (𝓕.le (gridTime T N j)) le_rfl
  have hSm : Measurable S :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (hHm j).mul (hD j)
  have hQm : Measurable Q :=
    Finset.measurable_sum Finset.univ fun j _ ↦ (hD j).pow_const 2
  let Sbar : Ω × (Fin N → I) → ℝ := fun p ↦
    ∑ j, (if (p.2 j : ℝ) < H j p.1 then (1 : ℝ) else 0) * D j p.1
  have hSbar_m : Measurable Sbar := by
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    have hlt : MeasurableSet {p : Ω × (Fin N → I) | (p.2 j : ℝ) < H j p.1} := by
      have h1 : Measurable (fun p : Ω × (Fin N → I) ↦ (p.2 j : ℝ)) :=
        measurable_subtype_coe.comp ((measurable_pi_apply j).comp measurable_snd)
      have h2 : Measurable (fun p : Ω × (Fin N → I) ↦ H j p.1) :=
        (hHm j).comp measurable_fst
      exact measurableSet_lt h1 h2
    have hDcomp : Measurable (fun p : Ω × (Fin N → I) ↦ D j p.1) := (hD j).comp measurable_fst
    exact (Measurable.ite hlt measurable_const measurable_const).mul hDcomp
  have hSbar_diff_eq : ∀ (ω : Ω) (u : Fin N → I),
      Sbar (ω, u) - S ω = ∑ j, centeredIndicator (H j ω) (u j) * D j ω := by
    intro ω u
    dsimp only [Sbar, S]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    unfold centeredIndicator
    ring
  let F : (Fin N → I) → Set Ω := fun u ↦ {ω | r < |Sbar (ω, u)|}
  have hF_le : ∀ u : Fin N → I, P (F u) ≤ initialTail X P T r := by
    intro u
    let a : Fin N → Set Ω := fun j ↦ {ω | (u j : ℝ) < H j ω}
    have ha : ∀ j : Fin N, MeasurableSet[𝓕 (gridTime T N j)] (a j) := by
      intro j
      exact measurableSet_lt
        (measurable_const : Measurable[𝓕 (gridTime T N j)] (fun _ : Ω ↦ (u j : ℝ)))
        (hH_meas j)
    have heq : ∀ ω, Sbar (ω, u) = ∑ j, (a j).indicator (fun ω ↦ D j ω) ω := by
      intro ω
      simp only [Sbar, a, Set.indicator, Set.mem_ofPred_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : (u j : ℝ) < H j ω
      · simp [h]
      · simp [h]
    have hset : F u = {ω | r < |∑ j, (a j).indicator (fun ω ↦ D j ω) ω|} := by
      ext ω
      simp only [F, Set.mem_ofPred_eq, heq ω]
    rw [hset]
    exact measure_lt_abs_sum_indicator_coord_gridIncrement_le hX ha i r
  let A : Set Ω := {ω | 2 * r < |S ω|}
  let B : Set Ω := {ω | q < Q ω}
  let E : (Fin N → I) → Set Ω := fun u ↦ {ω | r < |Sbar (ω, u) - S ω| ∧ Q ω ≤ q}
  let fE : (Fin N → I) → Ω → ENNReal := fun u ω ↦
    if r < |Sbar (ω, u) - S ω| ∧ Q ω ≤ q then (1 : ENNReal) else 0
  have hcontain : ∀ u : Fin N → I, A ∩ Bᶜ ⊆ E u ∪ F u := by
    intro u ω ⟨hA, hBnot⟩
    have hQ : Q ω ≤ q := by
      by_contra h
      exact hBnot (by simpa [B] using not_le.mp h)
    by_cases hF : r < |Sbar (ω, u)|
    · exact Or.inr (by simpa [F] using hF)
    · left
      refine ⟨?_, hQ⟩
      have hFl : |Sbar (ω, u)| ≤ r := le_of_not_gt hF
      have hA' : 2 * r < |S ω| := by simpa [A] using hA
      have h1 : |S ω| ≤ |S ω - Sbar (ω, u)| + |Sbar (ω, u)| := by
        simpa [sub_add_cancel] using abs_add_le (S ω - Sbar (ω, u)) (Sbar (ω, u))
      have h2 : |S ω - Sbar (ω, u)| = |Sbar (ω, u) - S ω| := abs_sub_comm _ _
      linarith
  have hfE_m : Measurable (Function.uncurry fE) := by
    have hset : MeasurableSet {p : Ω × (Fin N → I) |
        r < |Sbar p - S p.1| ∧ Q p.1 ≤ q} := by
      have hdiff : Measurable (fun p : Ω × (Fin N → I) ↦ Sbar p - S p.1) :=
        hSbar_m.sub (hSm.comp measurable_fst)
      have h1 : MeasurableSet {p : Ω × (Fin N → I) | r < |Sbar p - S p.1|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp hdiff)
      have h2 : MeasurableSet {p : Ω × (Fin N → I) | Q p.1 ≤ q} :=
        measurableSet_le (hQm.comp measurable_fst) measurable_const
      exact h1.inter h2
    have hmeas : Measurable (fun p : Ω × (Fin N → I) ↦
        if r < |Sbar p - S p.1| ∧ Q p.1 ≤ q then (1 : ENNReal) else 0) :=
      Measurable.ite hset measurable_const measurable_const
    have hswap : Measurable (fun p : (Fin N → I) × Ω ↦
        if r < |Sbar (p.2, p.1) - S p.2| ∧ Q p.2 ≤ q then (1 : ENNReal) else 0) :=
      hmeas.comp measurable_swap
    change Measurable (fun p : (Fin N → I) × Ω ↦
      if r < |Sbar (p.2, p.1) - S p.2| ∧ Q p.2 ≤ q then (1 : ENNReal) else 0)
    exact hswap
  have hfE_u_meas : Measurable (fun u : Fin N → I ↦ ∫⁻ ω, fE u ω ∂P) :=
    hfE_m.lintegral_prod_right (ν := P)
  have hE_eq : ∀ u : Fin N → I, P (E u) = ∫⁻ ω, fE u ω ∂P := by
    intro u
    have hdiff_u : Measurable (fun ω : Ω ↦ Sbar (ω, u) - S ω) :=
      (hSbar_m.comp (measurable_id.prodMk measurable_const)).sub hSm
    have hset_u : MeasurableSet (E u) :=
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hdiff_u)).inter
        (measurableSet_le (hQm) measurable_const)
    have hfun : (fun ω : Ω ↦ fE u ω) = (E u).indicator (1 : Ω → ENNReal) := by
      funext ω
      by_cases h : r < |Sbar (ω, u) - S ω| ∧ Q ω ≤ q
      · have hmem : ω ∈ E u := h
        simp [fE, E, h, hmem]
      · have hmem : ω ∉ E u := fun hmem ↦ h hmem
        simp [fE, E, h, hmem]
    rw [hfun, lintegral_indicator_one hset_u]
  have hE_inner : ∀ ω : Ω, ∫⁻ u : Fin N → I, fE u ω ∂ν ≤ ENNReal.ofReal (q / (4 * r ^ 2)) := by
    intro ω
    by_cases hQ : Q ω ≤ q
    · have hslice : Measurable (fun u : Fin N → I ↦ Sbar (ω, u) - S ω) :=
        (hSbar_m.comp (measurable_const.prodMk measurable_id)).sub
          (measurable_const : Measurable fun _ : Fin N → I ↦ S ω)
      have hmark := measure_lt_abs_le_inv_sq_mul_lintegral (μ := ν) hslice hr
      have hfE_eq : (fun u : Fin N → I ↦ fE u ω) =
          {u : Fin N → I | r < |Sbar (ω, u) - S ω|}.indicator (1 : (Fin N → I) → ENNReal) := by
        funext u
        by_cases hu : r < |Sbar (ω, u) - S ω|
        · simp [fE, hQ, hu]
        · simp [fE, hQ, hu]
      have hset_u : MeasurableSet {u : Fin N → I | r < |Sbar (ω, u) - S ω|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp hslice)
      rw [hfE_eq, lintegral_indicator_one hset_u]
      have hvar : ∫⁻ u : Fin N → I, ENNReal.ofReal ((Sbar (ω, u) - S ω) ^ 2) ∂ν ≤
          ENNReal.ofReal (q / 4) := by
        have hcongr : (fun u : Fin N → I ↦ ENNReal.ofReal ((Sbar (ω, u) - S ω) ^ 2)) =
            fun u ↦ ENNReal.ofReal ((∑ j, centeredIndicator (H j ω) (u j) * D j ω) ^ 2) := by
          funext u
          rw [hSbar_diff_eq ω u]
        rw [hcongr, lintegral_ofReal_sq_sum_centeredIndicator (h := fun j ↦ H j ω) (d := fun j ↦ D j ω)
          (fun j ↦ (hH_bounds j ω).1) (fun j ↦ (hH_bounds j ω).2)]
        apply ENNReal.ofReal_le_ofReal
        have hHle : ∀ j, H j ω * (1 - H j ω) ≤ 1 / 4 := by
          intro j
          have := hH_bounds j ω
          nlinarith [sq_nonneg (H j ω - 1 / 2)]
        have hsum_le : ∑ j, (H j ω * (1 - H j ω)) * (D j ω) ^ 2 ≤ Q ω / 4 := by
          calc
            ∑ j, (H j ω * (1 - H j ω)) * (D j ω) ^ 2 ≤ ∑ j, (1 / 4) * (D j ω) ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              gcongr
              exact hHle j
            _ = (1 / 4) * ∑ j, (D j ω) ^ 2 := by rw [← Finset.mul_sum]
            _ = Q ω / 4 := by dsimp only [Q]; ring
        linarith [show Q ω / 4 ≤ q / 4 by linarith]
      calc
        ν {u : Fin N → I | r < |Sbar (ω, u) - S ω|}
            ≤ ENNReal.ofReal (1 / r ^ 2) *
              ∫⁻ u : Fin N → I, ENNReal.ofReal ((Sbar (ω, u) - S ω) ^ 2) ∂ν := hmark
        _ ≤ ENNReal.ofReal (1 / r ^ 2) * ENNReal.ofReal (q / 4) :=
          mul_le_mul_of_nonneg_left hvar (by positivity)
        _ = ENNReal.ofReal (q / (4 * r ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
    · have hzero : (fun u : Fin N → I ↦ fE u ω) = 0 := by
        funext u
        have hQgt : ¬ Q ω ≤ q := hQ
        simp [fE, hQgt]
      rw [hzero]
      change (∫⁻ _u : Fin N → I, (0 : ENNReal) ∂ν) ≤ ENNReal.ofReal (q / (4 * r ^ 2))
      rw [lintegral_zero]
      exact zero_le
  have hE_bound : ∫⁻ u : Fin N → I, (∫⁻ ω, fE u ω ∂P) ∂ν ≤ ENNReal.ofReal (q / (4 * r ^ 2)) := by
    calc
      ∫⁻ u : Fin N → I, ∫⁻ ω, fE u ω ∂P ∂ν
          = ∫⁻ ω, ∫⁻ u : Fin N → I, fE u ω ∂ν ∂P :=
            lintegral_lintegral_swap hfE_m.aemeasurable
      _ ≤ ∫⁻ _ω : Ω, ENNReal.ofReal (q / (4 * r ^ 2)) ∂P := lintegral_mono hE_inner
      _ = ENNReal.ofReal (q / (4 * r ^ 2)) * P Set.univ := lintegral_const _
      _ = ENNReal.ofReal (q / (4 * r ^ 2)) := by rw [measure_univ, mul_one]
  have hF_bound : ∫⁻ u : Fin N → I, P (F u) ∂ν ≤ initialTail X P T r := by
    calc
      ∫⁻ u : Fin N → I, P (F u) ∂ν ≤ ∫⁻ _u : Fin N → I, initialTail X P T r ∂ν :=
        lintegral_mono hF_le
      _ = initialTail X P T r * ν Set.univ := lintegral_const _
      _ = initialTail X P T r := by rw [measure_univ, mul_one]
  have hA_notB : P (A ∩ Bᶜ) ≤
      ENNReal.ofReal (q / (4 * r ^ 2)) + initialTail X P T r := by
    have h1 : ∀ u : Fin N → I, P (A ∩ Bᶜ) ≤ (∫⁻ ω, fE u ω ∂P) + P (F u) := by
      intro u
      rw [← hE_eq u]
      exact (measure_mono (hcontain u)).trans (measure_union_le _ _)
    have h2 : P (A ∩ Bᶜ) = ∫⁻ _u : Fin N → I, P (A ∩ Bᶜ) ∂ν := by
      rw [lintegral_const, measure_univ, mul_one]
    rw [h2]
    calc
      ∫⁻ _u : Fin N → I, P (A ∩ Bᶜ) ∂ν
          ≤ ∫⁻ u : Fin N → I, ((∫⁻ ω, fE u ω ∂P) + P (F u)) ∂ν :=
            lintegral_mono h1
      _ = (∫⁻ u : Fin N → I, (∫⁻ ω, fE u ω ∂P) ∂ν) +
            (∫⁻ u : Fin N → I, P (F u) ∂ν) :=
        lintegral_add_left hfE_u_meas _
      _ ≤ ENNReal.ofReal (q / (4 * r ^ 2)) + initialTail X P T r :=
        add_le_add hE_bound hF_bound
  have hA_le : P A ≤ initialTail X P T r +
      P B + ENNReal.ofReal (q / (4 * r ^ 2)) := by
    have hAB : P A = P (A ∩ B) + P (A ∩ Bᶜ) := by
      have hBm : MeasurableSet B := measurableSet_lt measurable_const hQm
      have h := (measure_inter_add_sdiff (μ := P) A hBm).symm
      rwa [show A \ B = A ∩ Bᶜ by ext x; simp] at h
    have hAB_le : P (A ∩ B) ≤ P B := measure_mono Set.inter_subset_right
    calc
      P A = P (A ∩ B) + P (A ∩ Bᶜ) := hAB
      _ ≤ P B + (ENNReal.ofReal (q / (4 * r ^ 2)) + initialTail X P T r) :=
        add_le_add hAB_le hA_notB
      _ = initialTail X P T r + P B + ENNReal.ofReal (q / (4 * r ^ 2)) := by ac_rfl
  simpa [A, B, Q, S, D] using hA_le

private lemma ennreal_two_mul_three_div_eight_le (δ : ENNReal) :
    2 * (δ / 8 + δ / 8 + δ / 8) ≤ δ := by
  rw [div_eq_mul_inv]
  have h6 : (6 : ENNReal) * 8⁻¹ ≤ 1 := by
    calc
      (6 : ENNReal) * 8⁻¹ ≤ 8 * 8⁻¹ := by gcongr; norm_num
      _ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
  calc
    2 * (δ * 8⁻¹ + δ * 8⁻¹ + δ * 8⁻¹) = δ * (6 * 8⁻¹) := by ring
    _ ≤ δ * 1 := by gcongr
    _ = δ := mul_one δ

private lemma exists_q_grid_sum_sq_le (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (i : Fin d)
    {η : ENNReal} (hη : 0 < η) :
    ∃ q : ℝ, 0 < q ∧ ∀ N : ℕ,
      P {ω | q < ∑ j : Fin N, ((gridIncrement X T N j ω) i) ^ 2} ≤ η := by
  have h0 : Tendsto (fun r : ℝ ↦ initialTail X P T r) atTop (𝓝 0) :=
    tendsto_initialTail_atTop (fun t ↦ hX.measurable t) hXc T
  have hη24 : 0 < η / 24 := ENNReal.div_pos hη.ne' (by simp)
  have hev0 : ∀ᶠ r : ℝ in atTop, initialTail X P T r ≤ η / 24 :=
    ENNReal.tendsto_nhds_zero.1 h0 (η / 24) hη24
  have h24 : (24 : ENNReal) * (η / 24) ≤ η := by
    rw [div_eq_mul_inv]
    rw [show (24 : ENNReal) * (η * 24⁻¹) = η by
      calc
        (24 : ENNReal) * (η * 24⁻¹) = η * (24 * 24⁻¹) := by ring
        _ = η * 1 := by rw [ENNReal.mul_inv_cancel (by simp) (by simp)]
        _ = η := mul_one η]
  have hev : ∀ᶠ r : ℝ in atTop, 24 * initialTail X P T r ≤ η := by
    filter_upwards [hev0] with r hr
    exact (show 24 * initialTail X P T r ≤ 24 * (η / 24) by gcongr).trans h24
  obtain ⟨R, hR⟩ := eventually_atTop.1 hev
  let r : ℝ := max R 0 + 1
  have hr : 0 < r := by positivity
  have hrR : R ≤ r := by
    have : R ≤ max R 0 := le_max_left _ _
    linarith
  refine ⟨8 * r ^ 2, by positivity, fun N ↦ ?_⟩
  have hbound := measure_lt_sum_sq_coord_gridIncrement_le (T := T) (N := N) hX i hr
  exact hbound.trans (hR r hrR)

private lemma measure_lt_abs_sum_scaled_coord_gridIncrement_le
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    {H : Fin N → Ω → ℝ} (hH_meas : ∀ j : Fin N, Measurable[𝓕 (gridTime T N j)] (H j))
    {c : ℝ} (hc : 0 < c) (hH_bounds : ∀ j : Fin N, ∀ ω, |H j ω| ≤ c)
    (i : Fin d) {R q : ℝ} (hR : 0 < R) (hq : 0 < q) :
    P {ω | 4 * c * R < |∑ j : Fin N, H j ω * (gridIncrement X T N j ω) i|} ≤
      2 * (initialTail X P T R +
        P {ω | q < ∑ j : Fin N, ((gridIncrement X T N j ω) i) ^ 2} +
        ENNReal.ofReal (q / (4 * R ^ 2))) := by
  classical
  let Hp : Fin N → Ω → ℝ := fun j ω ↦ max (H j ω / c) 0
  let Hm : Fin N → Ω → ℝ := fun j ω ↦ max (-(H j ω) / c) 0
  have hHp_meas : ∀ j : Fin N, Measurable[𝓕 (gridTime T N j)] (Hp j) := by
    intro j
    have hdiv : Measurable[𝓕 (gridTime T N j)] (fun ω ↦ H j ω / c) := by
      simpa [div_eq_mul_inv] using (hH_meas j).mul_const (1 / c)
    exact hdiv.max measurable_const
  have hHm_meas : ∀ j : Fin N, Measurable[𝓕 (gridTime T N j)] (Hm j) := by
    intro j
    have hdiv : Measurable[𝓕 (gridTime T N j)] (fun ω ↦ -(H j ω) / c) := by
      simpa [div_eq_mul_inv] using (hH_meas j).neg.mul_const (1 / c)
    exact hdiv.max measurable_const
  have hHp_bounds : ∀ j : Fin N, ∀ ω, 0 ≤ Hp j ω ∧ Hp j ω ≤ 1 := by
    intro j ω
    have hb : |H j ω| ≤ c := hH_bounds j ω
    have h1 : H j ω / c ≤ 1 := by
      rw [div_le_one hc]
      exact (abs_le.1 hb).2
    constructor
    · exact le_max_right _ _
    · exact max_le h1 zero_le_one
  have hHm_bounds : ∀ j : Fin N, ∀ ω, 0 ≤ Hm j ω ∧ Hm j ω ≤ 1 := by
    intro j ω
    have hb : |H j ω| ≤ c := hH_bounds j ω
    have h1 : -(H j ω) / c ≤ 1 := by
      rw [div_le_one hc]
      linarith [(abs_le.1 hb).1]
    constructor
    · exact le_max_right _ _
    · exact max_le h1 zero_le_one
  have hdecomp : ∀ j : Fin N, ∀ ω, H j ω = c * (Hp j ω - Hm j ω) := by
    intro j ω
    have hb : |H j ω| ≤ c := hH_bounds j ω
    have hcne : c ≠ 0 := ne_of_gt hc
    by_cases h0 : 0 ≤ H j ω
    · have hdiv : 0 ≤ H j ω / c := div_nonneg h0 hc.le
      have hp : Hp j ω = H j ω / c := max_eq_left hdiv
      have hm : Hm j ω = 0 := max_eq_right (by rw [neg_div]; exact neg_nonpos.2 hdiv)
      rw [hp, hm, sub_zero]
      field_simp [hcne]
    · have hlt : H j ω < 0 := lt_of_not_ge h0
      have hdiv : H j ω / c < 0 := div_neg_of_neg_of_pos hlt hc
      have hp : Hp j ω = 0 := max_eq_right (le_of_lt hdiv)
      have hnegdiv : 0 ≤ -(H j ω) / c := div_nonneg (by linarith) hc.le
      have hm : Hm j ω = -(H j ω) / c := max_eq_left hnegdiv
      rw [hp, hm, zero_sub]
      field_simp [hcne]
  let Sp : Ω → ℝ := fun ω ↦ ∑ j : Fin N, Hp j ω * ((gridIncrement X T N j ω) i)
  let Sm : Ω → ℝ := fun ω ↦ ∑ j : Fin N, Hm j ω * ((gridIncrement X T N j ω) i)
  let S : Ω → ℝ := fun ω ↦ ∑ j : Fin N, H j ω * ((gridIncrement X T N j ω) i)
  have hS_eq : ∀ ω, S ω = c * (Sp ω - Sm ω) := by
    intro ω
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    simp only [S, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hdecomp j ω]
    ring
  have hsub : {ω | 4 * c * R < |S ω|} ⊆
      {ω | 2 * R < |Sp ω|} ∪ {ω | 2 * R < |Sm ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hS_eq ω, abs_mul, abs_of_pos hc] at hω
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at h
    obtain ⟨hp, hm⟩ := h
    have hdiff : |Sp ω - Sm ω| ≤ 4 * R := by
      have := abs_sub (Sp ω) (Sm ω)
      linarith
    have hle : c * |Sp ω - Sm ω| ≤ c * (4 * R) :=
      mul_le_mul_of_nonneg_left hdiff hc.le
    linarith
  calc
    P {ω | 4 * c * R < |S ω|} ≤ P ({ω | 2 * R < |Sp ω|} ∪ {ω | 2 * R < |Sm ω|}) :=
      measure_mono hsub
    _ ≤ P {ω | 2 * R < |Sp ω|} + P {ω | 2 * R < |Sm ω|} := measure_union_le _ _
    _ ≤ (initialTail X P T R + P {ω | q < ∑ j : Fin N, ((gridIncrement X T N j ω) i) ^ 2} +
          ENNReal.ofReal (q / (4 * R ^ 2))) +
        (initialTail X P T R + P {ω | q < ∑ j : Fin N, ((gridIncrement X T N j ω) i) ^ 2} +
          ENNReal.ofReal (q / (4 * R ^ 2))) :=
      add_le_add
        (measure_lt_abs_sum_mul_coord_gridIncrement_le hX hHp_meas hHp_bounds i hR hq)
        (measure_lt_abs_sum_mul_coord_gridIncrement_le hX hHm_meas hHm_bounds i hR hq)
    _ = 2 * (initialTail X P T R +
        P {ω | q < ∑ j : Fin N, ((gridIncrement X T N j ω) i) ^ 2} +
        ENNReal.ofReal (q / (4 * R ^ 2))) := by ring

omit [IsProbabilityMeasure P] in
private lemma measure_lt_abs_le_of_tendsto_ae {Y : ℕ → Ω → ℝ} {Ylim : Ω → ℝ} {threshold : ℝ}
    (hY_meas : ∀ N, Measurable (Y N)) (hYlim_meas : Measurable Ylim)
    (hY : ∀ᵐ ω ∂P, Tendsto (fun N ↦ Y N ω) atTop (𝓝 (Ylim ω)))
    {B : ENNReal} (hbound : ∀ᶠ N in atTop, P {ω | threshold < |Y N ω|} ≤ B) :
    P {ω | threshold < |Ylim ω|} ≤ B := by
  let A : Set Ω := {ω | threshold < |Ylim ω|}
  have hA_meas : MeasurableSet A :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hYlim_meas)
  let f : ℕ → Ω → ENNReal := fun N ω ↦ if threshold < |Y N ω| then 1 else 0
  have hf_meas : ∀ N, Measurable (f N) := fun N ↦
    Measurable.ite (measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hY_meas N))) measurable_const measurable_const
  have hle_ae : A.indicator (1 : Ω → ENNReal) ≤ᵐ[P]
      fun ω ↦ Filter.liminf (fun N ↦ f N ω) atTop := by
    filter_upwards [hY] with ω hω
    by_cases hA : ω ∈ A
    · rw [Set.indicator_of_mem hA]
      have habs : Tendsto (fun N ↦ |Y N ω|) atTop (𝓝 |Ylim ω|) := hω.abs
      have hev : ∀ᶠ N in atTop, threshold < |Y N ω| :=
        habs.eventually (lt_mem_nhds hA)
      have heq : ∀ᶠ N in atTop, f N ω = (1 : ENNReal) := by
        filter_upwards [hev] with N hN
        simp [f, hN]
      rw [Filter.liminf_congr heq, Filter.liminf_const 1]
      simp
    · rw [Set.indicator_of_notMem hA]
      exact zero_le
  have hf_int : ∀ N, ∫⁻ ω, f N ω ∂P = P {ω | threshold < |Y N ω|} := by
    intro N
    have hset : MeasurableSet {ω | threshold < |Y N ω|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hY_meas N))
    have hfeq : f N = {ω | threshold < |Y N ω|}.indicator (1 : Ω → ENNReal) := by
      funext ω
      by_cases hω : threshold < |Y N ω| <;> simp [f, hω]
    rw [hfeq, lintegral_indicator_one hset]
  calc
    P A = ∫⁻ ω, A.indicator (1 : Ω → ENNReal) ω ∂P :=
      (lintegral_indicator_one hA_meas).symm
    _ ≤ ∫⁻ ω, Filter.liminf (fun N ↦ f N ω) atTop ∂P := lintegral_mono_ae hle_ae
    _ ≤ Filter.liminf (fun N ↦ ∫⁻ ω, f N ω ∂P) atTop :=
      lintegral_liminf_le' (u := atTop) (fun N ↦ (hf_meas N).aemeasurable)
    _ = Filter.liminf (fun N ↦ P {ω | threshold < |Y N ω|}) atTop := by
      congr
      funext N
      exact hf_int N
    _ ≤ B := Filter.liminf_le_of_frequently_le' hbound.frequently

private lemma measure_lt_abs_integral_le_of_bound
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    {t : ℝ≥0} (hT : 0 < T) (ht : t ≤ T)
    {V : StepProcess 𝓕} (hV : V.IsElementary)
    {c : ℝ} (hc : 0 < c) (hVbound : ∀ (s : ℝ≥0) (ω : Ω), |V.toProcess s ω| ≤ c)
    (i : Fin d) {R q : ℝ} (hR : 0 < R) (hq : 0 < q)
    {η : ENNReal}
    (hQ : ∀ N : ℕ, 1 ≤ N → P {ω | q < ∑ j : Fin N, ((gridIncrement X T N j ω) i) ^ 2} ≤ η) :
    P {ω | 4 * c * R < |(V.integral (fun s ω ↦ X s ω i) t ω)|} ≤
      2 * (initialTail X P T R + η + ENNReal.ofReal (q / (4 * R ^ 2))) := by
  let Y : ℕ → Ω → ℝ := fun N ↦ roundedIntegral V hV X T t N i
  let Ylim : Ω → ℝ := fun ω ↦ V.integral (fun s ω ↦ X s ω i) t ω
  have hY_meas : ∀ N, Measurable (Y N) := fun N ↦ measurable_roundedIntegral hX hV t i N
  have hYlim_meas : Measurable Ylim := measurable_elementaryIntegral_coord hX hV t i
  have hY_ae : ∀ᵐ ω ∂P, Tendsto (fun N ↦ Y N ω) atTop (𝓝 (Ylim ω)) := by
    filter_upwards [hXc] with ω hω
    have hx : ∀ s : ℝ≥0, ContinuousWithinAt (fun r : ℝ≥0 ↦ X r ω i) (Set.Ioi s) s := by
      intro s
      exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).continuousAt.comp_continuousWithinAt
        (hω.isRightContinuous s)
    exact tendsto_roundedIntegral hV hT ht i hx
  have hbound_ev : ∀ᶠ N in atTop,
      P {ω | 4 * c * R < |Y N ω|} ≤
        2 * (initialTail X P T R + η + ENNReal.ofReal (q / (4 * R ^ 2))) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : 0 < N := hN
    have hH_meas : ∀ j : Fin N, Measurable[𝓕 (gridTime T N j)] (roundedCoeff V hV T t N j) :=
      fun j ↦ measurable_roundedCoeff (t := t) hV j
    have hH_bounds : ∀ j : Fin N, ∀ ω, |roundedCoeff V hV T t N j ω| ≤ c :=
      fun j ω ↦ abs_roundedCoeff_le (T := T) (N := N) hV hVbound j ω
    have hbound := measure_lt_abs_sum_scaled_coord_gridIncrement_le (N := N) hX hH_meas hc hH_bounds i hR hq
    have hset : {ω | 4 * c * R < |Y N ω|} =
        {ω | 4 * c * R < |∑ j : Fin N,
          roundedCoeff V hV T t N j ω * ((gridIncrement X T N j ω) i)|} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      rw [show Y N ω = ∑ j : Fin N,
        roundedCoeff V hV T t N j ω * ((gridIncrement X T N j ω) i) from
          roundedIntegral_eq_grid_sum (X := X) hV hT hNpos i ω]
    rw [hset]
    refine hbound.trans ?_
    have hQN : P {ω | q < ∑ j : Fin N, ((gridIncrement X T N j ω) i) ^ 2} ≤ η := hQ N hN
    gcongr
  have hmain := measure_lt_abs_le_of_tendsto_ae hY_meas hYlim_meas hY_ae hbound_ev
  simpa [Ylim] using hmain

private lemma tendstoInMeasure_integral_of_essSup
    (hX : IsFiltrationExchangeableUpTo 𝓕 X T P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    {t : ℝ≥0} (hT : 0 < T) (ht : t ≤ T)
    (i : Fin d) (V : ℕ → StepProcess 𝓕) (hV : ∀ n, (V n).IsElementary)
    (hlim : Tendsto (fun n ↦ essSup (totalSup (V n).toProcess) P) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ↦ fun ω ↦ (V n).integral (fun s ω ↦ X s ω i) t ω)
      atTop (fun _ ↦ 0) := by
  classical
  have he_lt_top : ∀ n : ℕ, essSup (totalSup (V n).toProcess) P < ⊤ := by
    intro n
    obtain ⟨C, hC⟩ := (hV n).bounded
    have hle : essSup (totalSup (V n).toProcess) P ≤ ENNReal.ofReal |C| := by
      refine essSup_le_of_ae_le (ENNReal.ofReal |C|) (.of_forall fun ω ↦ ?_)
      rw [totalSup]
      refine iSup_le fun s ↦ ?_
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hC s ω).trans (le_abs_self C))
    exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top
  let c : ℕ → ℝ := fun n ↦
    (essSup (totalSup (V n).toProcess) P).toReal + 1 / ((n : ℝ) + 1)
  have hc_pos : ∀ n : ℕ, 0 < c n := by
    intro n
    have h1 : 0 ≤ (essSup (totalSup (V n).toProcess) P).toReal := ENNReal.toReal_nonneg
    have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [c]
    linarith
  have hE_tendsto : Tendsto (fun n : ℕ ↦ (essSup (totalSup (V n).toProcess) P).toReal)
      atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal (ENNReal.zero_ne_top)).comp hlim
  have hc_tendsto : Tendsto c atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [c] using hE_tendsto.add h1
  have hboundV : ∀ (n : ℕ) (s : ℝ≥0), ∀ᵐ ω ∂P, |(V n).toProcess s ω| ≤ c n := by
    intro n s
    have hae : ∀ᵐ ω ∂P, totalSup (V n).toProcess ω ≤ essSup (totalSup (V n).toProcess) P :=
      ENNReal.ae_le_essSup (μ := P) (totalSup (V n).toProcess)
    filter_upwards [hae] with ω hω
    have hle_enorm : ‖(V n).toProcess s ω‖ₑ ≤ essSup (totalSup (V n).toProcess) P :=
      le_trans (le_iSup (fun u : ℝ≥0 ↦ ‖(V n).toProcess u ω‖ₑ) s) hω
    have hto : |(V n).toProcess s ω| ≤ (essSup (totalSup (V n).toProcess) P).toReal := by
      have h1 := ENNReal.toReal_mono (ne_of_lt (he_lt_top n)) hle_enorm
      simpa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using h1
    have hcle : (essSup (totalSup (V n).toProcess) P).toReal ≤ c n := by
      simp only [c]
      linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
    exact hto.trans hcle
  choose W hW_elem hW_bound hW_eq using fun n : ℕ ↦
    exists_isElementary_clamped (V n) (hV n) (hc_pos n).le (hboundV n)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  simp_rw [sub_zero, Real.norm_eq_abs]
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  by_cases hδtop : δ = ⊤
  · subst hδtop
    exact Eventually.of_forall fun n ↦ le_top
  · let δ' : ENNReal := δ / 8
    have hδ'pos : 0 < δ' := ENNReal.div_pos hδ.ne' (by simp)
    have hδ'lt : δ' < ⊤ := ENNReal.div_lt_top hδtop (by simp)
    have hδ'toReal_pos : 0 < δ'.toReal := ENNReal.toReal_pos hδ'pos.ne' hδ'lt.ne
    obtain ⟨q, hqpos, hQ⟩ := exists_q_grid_sum_sq_le hX hXc i hδ'pos
    have h0 : Tendsto (fun r : ℝ ↦ initialTail X P T r) atTop (𝓝 0) :=
      tendsto_initialTail_atTop (fun s ↦ hX.measurable s) hXc T
    have hev_init : ∀ᶠ r : ℝ in atTop, initialTail X P T r ≤ δ' :=
      ENNReal.tendsto_nhds_zero.1 h0 δ' hδ'pos
    obtain ⟨M1, hM1⟩ := eventually_atTop.1 hev_init
    let M2 : ℝ := max 1 (Real.sqrt (q / (4 * δ'.toReal)) + 1)
    have hM2pos : 0 < M2 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hM2 : ∀ r : ℝ, M2 ≤ r → q / (4 * r ^ 2) ≤ δ'.toReal := by
      intro r hrM
      have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hrM
      have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr1
      have hsqrt_le : Real.sqrt (q / (4 * δ'.toReal)) ≤ r := by
        have h2 := le_trans (le_max_right 1 (Real.sqrt (q / (4 * δ'.toReal)) + 1)) hrM
        linarith
      have hqdiv_nonneg : 0 ≤ q / (4 * δ'.toReal) := by positivity
      have hsq : q / (4 * δ'.toReal) ≤ r ^ 2 := by
        calc
          q / (4 * δ'.toReal) = (Real.sqrt (q / (4 * δ'.toReal))) ^ 2 :=
            (Real.sq_sqrt hqdiv_nonneg).symm
          _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
      have h4pos : 0 < 4 * r ^ 2 := by positivity
      rw [div_le_iff₀ h4pos]
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * δ'.toReal)
      have hcancel : 4 * δ'.toReal * (q / (4 * δ'.toReal)) = q := by
        field_simp [ne_of_gt hδ'toReal_pos]
      rw [hcancel] at hmul
      nlinarith
    let M : ℝ := max M1 M2 + 1
    have hMpos : 0 < M := by
      have hM2_le : M2 ≤ max M1 M2 := le_max_right _ _
      have hM2_pos := hM2pos
      linarith
    have hcsmall : ∀ᶠ n : ℕ in atTop, c n < ε / (8 * M) :=
      (tendsto_order.1 hc_tendsto).2 (ε / (8 * M)) (by positivity)
    filter_upwards [hcsmall] with n hcn
    have hI_eq : P {ω | ε ≤ |(V n).integral (fun s ω ↦ X s ω i) t ω|} =
        P {ω | ε ≤ |(W n).integral (fun s ω ↦ X s ω i) t ω|} := by
      have hfun_eq : (fun ω ↦ (V n).integral (fun s ω ↦ X s ω i) t ω) =ᵐ[P]
          (fun ω ↦ (W n).integral (fun s ω ↦ X s ω i) t ω) := by
        filter_upwards [hW_eq n] with ω hω
        exact (hω.2 (fun s ω ↦ X s ω i) t).symm
      have hset : {ω | ε ≤ |(V n).integral (fun s ω ↦ X s ω i) t ω|} =ᵐ[P]
          {ω | ε ≤ |(W n).integral (fun s ω ↦ X s ω i) t ω|} := by
        filter_upwards [hfun_eq] with ω hω
        simp [hω]
      exact measure_congr hset
    have hRpos : 0 < ε / (8 * c n) := by
      have := hc_pos n
      positivity
    have hR_ge_M : M ≤ ε / (8 * c n) := by
      have h1 : 8 * M * c n < ε := by
        have hmul := mul_lt_mul_of_pos_left hcn (by positivity : (0 : ℝ) < 8 * M)
        have hcancel : 8 * M * (ε / (8 * M)) = ε := by field_simp [ne_of_gt hMpos]
        linarith
      have h2 : M * (8 * c n) < ε := by linarith
      rw [le_div_iff₀ (by positivity : 0 < 8 * c n)]
      linarith
    have hR_ge_M1 : M1 ≤ ε / (8 * c n) := by
      have : M1 ≤ max M1 M2 := le_max_left _ _
      have hM_le_max : M ≤ max M1 M2 + 1 := le_rfl
      linarith
    have hR_ge_M2 : M2 ≤ ε / (8 * c n) := by
      have : M2 ≤ max M1 M2 := le_max_right _ _
      linarith
    have hinit : initialTail X P T (ε / (8 * c n)) ≤ δ' := hM1 _ hR_ge_M1
    have hvar_real : q / (4 * (ε / (8 * c n)) ^ 2) ≤ δ'.toReal := hM2 _ hR_ge_M2
    have hvar : ENNReal.ofReal (q / (4 * (ε / (8 * c n)) ^ 2)) ≤ δ' :=
      (ENNReal.ofReal_le_iff_le_toReal hδ'lt.ne).2 hvar_real
    have hbound := measure_lt_abs_integral_le_of_bound (X := X) hX hXc hT ht (hW_elem n)
      (hc_pos n) (hW_bound n) i hRpos hqpos (fun N _ ↦ hQ N)
    have hRval : 4 * c n * (ε / (8 * c n)) = ε / 2 := by
      field_simp [ne_of_gt (hc_pos n)]
      ring
    have hbound_eps : P {ω | ε / 2 < |(W n).integral (fun s ω ↦ X s ω i) t ω|} ≤
        2 * (initialTail X P T (ε / (8 * c n)) + δ' +
          ENNReal.ofReal (q / (4 * (ε / (8 * c n)) ^ 2))) := by
      rw [← hRval]
      exact hbound
    have hsubset : {ω | ε ≤ |(W n).integral (fun s ω ↦ X s ω i) t ω|} ⊆
        {ω | ε / 2 < |(W n).integral (fun s ω ↦ X s ω i) t ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith
    have hW_le : P {ω | ε ≤ |(W n).integral (fun s ω ↦ X s ω i) t ω|} ≤
        2 * (δ' + δ' + δ') := by
      calc
        P {ω | ε ≤ |(W n).integral (fun s ω ↦ X s ω i) t ω|}
            ≤ P {ω | ε / 2 < |(W n).integral (fun s ω ↦ X s ω i) t ω|} :=
              measure_mono hsubset
        _ ≤ 2 * (initialTail X P T (ε / (8 * c n)) + δ' +
              ENNReal.ofReal (q / (4 * (ε / (8 * c n)) ^ 2))) := hbound_eps
        _ ≤ 2 * (δ' + δ' + δ') := by
          gcongr
    rw [hI_eq]
    calc
      P {ω | ε ≤ |(W n).integral (fun s ω ↦ X s ω i) t ω|} ≤ 2 * (δ' + δ' + δ') := hW_le
      _ ≤ δ := by
        simpa only [δ'] using ennreal_two_mul_three_div_eight_le δ

private lemma capOne_min_eq_of_one_le {t : ℝ≥0} (ht : 1 ≤ t) (a : WithTop ℝ≥0) :
    unitInterval.capOne (min (t : WithTop ℝ≥0) a).untopA =
      unitInterval.capOne (min (1 : WithTop ℝ≥0) a).untopA := by
  have hcoe_u : (((min (t : WithTop ℝ≥0) a).untopA : ℝ≥0) : WithTop ℝ≥0) =
      min (t : WithTop ℝ≥0) a := cappedTime_coe t a
  have hcoe_v : (((min (1 : WithTop ℝ≥0) a).untopA : ℝ≥0) : WithTop ℝ≥0) =
      min (1 : WithTop ℝ≥0) a := cappedTime_coe 1 a
  have hmin_top : min (min (t : WithTop ℝ≥0) a) (1 : WithTop ℝ≥0) =
      min (min (1 : WithTop ℝ≥0) a) (1 : WithTop ℝ≥0) := by
    rw [min_assoc]
    have h1 : min (t : WithTop ℝ≥0) (min a 1) = min a 1 :=
      min_eq_right (le_trans (min_le_right _ _) (by exact_mod_cast ht))
    rw [h1, min_comm (1 : WithTop ℝ≥0) a, min_eq_left (min_le_right _ _)]
  have hminNN : min (min (t : WithTop ℝ≥0) a).untopA 1 =
      min (min (1 : WithTop ℝ≥0) a).untopA 1 := by
    apply WithTop.coe_inj.1
    rw [WithTop.coe_min, WithTop.coe_min, hcoe_u, hcoe_v]
    exact hmin_top
  have hreal : ((min (min (t : WithTop ℝ≥0) a).untopA 1 : ℝ≥0) : ℝ) =
      ((min (min (1 : WithTop ℝ≥0) a).untopA 1 : ℝ≥0) : ℝ) :=
    congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) hminNN
  apply Subtype.ext
  simpa [unitInterval.capOne, NNReal.coe_min] using hreal

private lemma stoppedProcess_capOne_eq {Y : I → Ω → EuclideanSpace ℝ (Fin d)}
    {t : ℝ≥0} (ht : 1 ≤ t) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (i : Fin d) :
    stoppedProcess (fun s ω ↦ Y (unitInterval.capOne s) ω i) τ t ω =
      stoppedProcess (fun s ω ↦ Y (unitInterval.capOne s) ω i) τ 1 ω := by
  simp only [stoppedProcess]
  rw [capOne_min_eq_of_one_le ht (τ ω)]
  norm_num

private lemma integral_capOne_eq {Y : I → Ω → EuclideanSpace ℝ (Fin d)}
    {V : StepProcess 𝓕} {t : ℝ≥0} (ht : 1 ≤ t) (i : Fin d) (ω : Ω) :
    (V.integral (fun s ω ↦ Y (unitInterval.capOne s) ω i) t ω) =
      (V.integral (fun s ω ↦ Y (unitInterval.capOne s) ω i) 1 ω) := by
  simp only [StepProcess.integral]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [stoppedProcess_capOne_eq ht (V.time k.succ) ω i,
    stoppedProcess_capOne_eq ht (V.time k.castSucc) ω i]

/-- [kallenberg2021], before Theorem 27.16, implicit, for `I = ℝ₊`: an `𝓕`-exchangeable process with
regular paths is a semi-martingale, for the filtration `𝓕` itself. -/
theorem isVectorSemimartingale_of_isFiltrationExchangeableProcess
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsFiltrationExchangeableProcess 𝓕 X P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i := by
  intro i
  let x : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω i
  have hx_adapted : Adapted 𝓕 x := by
    intro t
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hX.adapted t)
  have hx_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ x t ω := by
    filter_upwards [hXc] with ω hω
    exact hω.isRightContinuous.continuous_comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
  rw [isSemimartingale_iff_forall_isElementary_tendstoInMeasure_integral h𝓕 hx_adapted hx_rc]
  intro V hV hlim t ht
  have hXt : IsFiltrationExchangeableUpTo 𝓕 X t P :=
    isFiltrationExchangeableUpTo_of_isFiltrationExchangeableProcess hX t
  exact tendstoInMeasure_integral_of_essSup (T := t) hXt hXc ht le_rfl i V hV hlim

/-- [kallenberg2021], before Theorem 27.16, implicit, for `I = [0, 1]`: an `𝓕`-exchangeable process
with regular paths is a semi-martingale on the closed interval `[0, 1]`: its extension, constant
from the time `1` on, is a semi-martingale for the extended filtration. -/
theorem isVectorSemimartingale_extend_of_isFiltrationExchangeableProcess
    {𝓕 : Filtration I m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {X : I → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsFiltrationExchangeableProcess 𝓕 X P)
    (hXc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    IsVectorSemimartingale 𝓕.extendUnitInterval P fun t ω i ↦ X (unitInterval.capOne t) ω i := by
  obtain ⟨hRC, hComp⟩ := isRightContinuous_and_isCompleteFor_extendUnitInterval (P := P) h𝓕
  have : 𝓕.extendUnitInterval.IsRightContinuous := hRC
  intro i
  let x : ℝ≥0 → Ω → ℝ := fun t ω ↦ X (unitInterval.capOne t) ω i
  have hx_adapted : Adapted 𝓕.extendUnitInterval x := by
    intro t
    exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
      ((isFiltrationExchangeableUpTo_extendUnitInterval hX).adapted t)
  have hx_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ x t ω := by
    filter_upwards [hXc] with ω hω
    exact (isCadlag_comp_capOne hω).isRightContinuous.continuous_comp
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
  rw [isSemimartingale_iff_forall_isElementary_tendstoInMeasure_integral hComp hx_adapted hx_rc]
  intro V hV hlim t ht
  have hXext_cad : ∀ᵐ ω ∂P, IsCadlag fun t : ℝ≥0 ↦ X (unitInterval.capOne t) ω :=
    hXc.mono fun ω hω ↦ isCadlag_comp_capOne hω
  by_cases h1 : t ≤ 1
  · exact tendstoInMeasure_integral_of_essSup (T := 1)
      (isFiltrationExchangeableUpTo_extendUnitInterval hX) hXext_cad
      zero_lt_one h1 i V hV hlim
  · have ht1 : 1 ≤ t := le_of_lt (lt_of_not_ge h1)
    have hconv1 : TendstoInMeasure P
        (fun n ↦ fun ω ↦ (V n).integral (fun s ω ↦ X (unitInterval.capOne s) ω i) 1 ω)
        atTop (fun _ ↦ 0) :=
      tendstoInMeasure_integral_of_essSup (T := 1)
        (isFiltrationExchangeableUpTo_extendUnitInterval hX) hXext_cad
        zero_lt_one le_rfl i V hV hlim
    have hseq : (fun n ↦ fun ω ↦ (V n).integral (fun s ω ↦ X (unitInterval.capOne s) ω i) t ω) =
        fun n ↦ fun ω ↦ (V n).integral (fun s ω ↦ X (unitInterval.capOne s) ω i) 1 ω := by
      funext n ω
      exact integral_capOne_eq (Y := X) ht1 i ω
    rwa [hseq]

end Kallenberg.Internal.StochasticIntegrators
