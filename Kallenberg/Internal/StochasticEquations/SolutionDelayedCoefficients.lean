/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticEquations.WeakMartingaleSolutions
public import Kallenberg.Internal.StochasticEquations.BoundedSolutionsAndExplosion
public import Kallenberg.StochasticCalculus.Inequalities

/-! # Stochastic equations with delayed coefficients

For `ε > 0` the coefficients of the delayed equation at the time `t` depend on the path stopped at
`(t - ε)⁺`. The delayed equation with bounded progressive coefficients is solved step by step on the
intervals `[n ε, (n + 1) ε]`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty BoundedContinuousFunction

universe u v

namespace Kallenberg.Internal.StochasticEquations

/-! ### Delayed functionals -/

/-- The delayed functional `g_ε(t, x) = g(t, x^{(t-ε)^+})`, with the path stopped rather than the
time. -/
def delayed {E F : Type*} [TopologicalSpace E] (g : ℝ≥0 → C(ℝ≥0, E) → F) (ε : ℝ≥0) :
    ℝ≥0 → C(ℝ≥0, E) → F :=
  fun t x => g t (stoppedPath (t - ε) x)

private lemma measurable_stoppedPath_delayed {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E] (t ε : ℝ≥0) :
    Measurable[Subtype.instMeasurableSpace.prod (evalFiltration E t), evalFiltration E t]
      (fun p : Set.Iic t × C(ℝ≥0, E) ↦ stoppedPath (p.1 - ε) p.2) := by
  let src : MeasurableSpace (Set.Iic t × C(ℝ≥0, E)) :=
    Subtype.instMeasurableSpace.prod (evalFiltration E t)
  refine measurable_iff_comap_le.2 ?_
  change (⨆ r ≤ t, MeasurableSpace.comap (fun x : C(ℝ≥0, E) ↦ x r) inferInstance).comap
      (fun p : Set.Iic t × C(ℝ≥0, E) ↦ stoppedPath (p.1 - ε) p.2) ≤ src
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup₂_le fun r hr ↦ ?_
  have h1 : Measurable[src] (fun p : Set.Iic t × C(ℝ≥0, E) ↦ (min r (p.1 - ε) : ℝ≥0)) :=
    ((continuous_const.min (continuous_id.sub continuous_const)).measurable).comp
      (measurable_subtype_coe.comp measurable_fst)
  have hφ : Measurable[src]
      (fun p : Set.Iic t × C(ℝ≥0, E) =>
        ((⟨min r (p.1 - ε), (min_le_left r (p.1 - ε)).trans hr⟩ : Set.Iic t), p.2)) := by
    refine Measurable.prodMk ?_ measurable_snd
    exact Measurable.subtype_mk (p := fun x : ℝ≥0 => x ≤ t) h1
      (h := fun p => (min_le_left r (p.1 - ε)).trans hr)
  have hev : Measurable[src]
      ((fun x : C(ℝ≥0, E) => x r) ∘ fun p : Set.Iic t × C(ℝ≥0, E) => stoppedPath (p.1 - ε) p.2) :=
    (measurable_eval_prod (E := E) (t := t)).comp hφ
  exact measurable_iff_comap_le.1 hev

/-- If `g` is progressive, then the delayed functional `g_ε` is progressive. -/
theorem isProgressiveFunctional_delayed {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
    [TopologicalSpace F] {g : ℝ≥0 → C(ℝ≥0, E) → F} (hg : IsProgressiveFunctional g) (ε : ℝ≥0) :
    IsProgressiveFunctional (delayed g ε) := by
  intro t
  have hΦ : Measurable[Subtype.instMeasurableSpace.prod (evalFiltration E t),
      Subtype.instMeasurableSpace.prod (evalFiltration E t)]
      (fun p : Set.Iic t × C(ℝ≥0, E) ↦ (p.1, stoppedPath (p.1 - ε) p.2)) :=
    measurable_fst.prodMk (measurable_stoppedPath_delayed t ε)
  exact (hg t).comp_measurable hΦ

/-- Delaying a functional preserves any uniform bound on its values. -/
theorem isBoundedCoefficients_delayed {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hbdd : IsBoundedCoefficients σ b) (ε : ℝ≥0) :
    IsBoundedCoefficients (delayed σ ε) (delayed b ε) := by
  obtain ⟨K, hK⟩ := hbdd
  refine ⟨K, fun t x ↦ ?_⟩
  exact hK t (stoppedPath (t - ε) x)

/-- Two versions of a stochastic integral whose integrands agree on `[0, T]` agree there. -/
private lemma stochasticIntegral_eq_on_Icc_of_eq_on_Icc {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M V V' I I' : ℝ≥0 → Ω → ℝ}
    (hQtime : IsCovariation 𝓕 P M M (fun t _ ↦ (t : ℝ)))
    (hI : IsStochasticIntegral 𝓕 P M V I) (hI' : IsStochasticIntegral 𝓕 P M V' I')
    {T : ℝ≥0} (hVV : ∀ᵐ ω ∂P, ∀ s ≤ T, V s ω = V' s ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, I t ω = I' t ω := by
  let W : ℝ≥0 → Ω → ℝ := fun t ω => V t ω - V' t ω
  let D : ℝ≥0 → Ω → ℝ := fun t ω => I t ω - I' t ω
  have hLin : IsStochasticIntegral 𝓕 P M W D := by
    have h := isStochasticIntegral_linear_integrand h𝓕 hI hI' 1 (-1)
    simpa only [one_mul, neg_one_mul, sub_eq_add_neg, W, D] using h
  have hD : IsContinuousLocalMartingale 𝓕 P D :=
    Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.sub h𝓕 hI.isContinuousLocalMartingale hI'.isContinuousLocalMartingale
  have hD0 : ∀ᵐ ω ∂P, D 0 ω = 0 := by
    filter_upwards [hI.zero, hI'.zero] with ω h1 h2
    simp [D, h1, h2]
  let QD : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun t ω => W t ω * W t ω) (fun t _ => (t : ℝ))
  have hQD : IsCovariation 𝓕 P D D QD :=
    isCovariation_isStochasticIntegral h𝓕 hLin hLin hQtime
  have hT : IsStoppingTime 𝓕 (fun _ : Ω => (T : WithTop ℝ≥0)) := isStoppingTime_const 𝓕 T
  have hStp := (isCovariation_stoppedProcess h𝓕 hD hD hQD hT).2
  have hlt : ∀ᵐ ω ∂P, terminalValue (stoppedProcess QD (fun _ : Ω => (T : WithTop ℝ≥0))) ω = 0 := by
    filter_upwards [hVV] with ω hω
    have hQzero : ∀ t ≤ T, QD t ω = 0 := by
      intro t ht
      rw [show QD t ω = ∫ s in Set.Ioc 0 t, W s ω * W s ω ∂lebesgueNNReal from
        Kallenberg.Internal.BrownianCalculus.finiteVariationIntegral_time_eq_integral t ω]
      have hcongr : ∀ s ∈ Set.Ioc 0 t, W s ω * W s ω = 0 := by
        intro s hs
        have hsT : s ≤ T := hs.2.trans ht
        simp only [W]; rw [hω s hsT, sub_self, mul_zero]
      rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
      simp
    have hzero : ∀ t : ℝ≥0, stoppedProcess QD (fun _ : Ω => (T : WithTop ℝ≥0)) t ω = 0 := by
      intro t
      simp only [stoppedProcess, Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
      exact hQzero (min t T) (min_le_right _ _)
    rw [terminalValue]
    simp only [hzero, ENNReal.ofReal_zero, iSup_const]
  obtain ⟨c, hc, hBDG⟩ := Kallenberg.exists_lintegral_totalSup_rpow_le (p := 2) two_pos
  have hDcont : IsContinuousLocalMartingale 𝓕 P (stoppedProcess D (fun _ : Ω => (T : WithTop ℝ≥0))) :=
    Kallenberg.Internal.StochasticCalculus.isContinuousLocalMartingale_stoppedProcess h𝓕 hD hT
  have hDM0 : ∀ᵐ ω ∂P, stoppedProcess D (fun _ : Ω => (T : WithTop ℝ≥0)) 0 ω = 0 := by
    filter_upwards [hD0] with ω hω
    rw [Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time, hω]
  have hbdg := (hBDG Ω m P 𝓕 h𝓕 _ _ hDcont hDM0 hStp).1
  have hIntZero : ∫⁻ ω, terminalValue (stoppedProcess QD (fun _ : Ω => (T : WithTop ℝ≥0))) ω ^ (2 / 2 : ℝ) ∂P = 0 := by
    have hEq : ∫⁻ ω, terminalValue (stoppedProcess QD (fun _ : Ω => (T : WithTop ℝ≥0))) ω ^ (2 / 2 : ℝ) ∂P =
        ∫⁻ _, (0 : ℝ≥0∞) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hlt] with ω hω
      rw [show (2 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one, hω]
    rw [hEq]
    simp
  have htotInt : ∫⁻ ω, totalSup (stoppedProcess D (fun _ : Ω => (T : WithTop ℝ≥0))) ω ^ (2 : ℝ) ∂P = 0 := by
    apply le_antisymm ?_ (by simp)
    calc
      ∫⁻ ω, totalSup (stoppedProcess D (fun _ : Ω => (T : WithTop ℝ≥0))) ω ^ (2 : ℝ) ∂P
          ≤ c * ∫⁻ ω, terminalValue (stoppedProcess QD (fun _ : Ω => (T : WithTop ℝ≥0))) ω ^ (2 / 2 : ℝ) ∂P := hbdg
      _ = 0 := by rw [hIntZero, mul_zero]
  have hmeas : AEMeasurable (fun ω => totalSup (stoppedProcess D (fun _ : Ω => (T : WithTop ℝ≥0))) ω ^ (2 : ℝ)) P :=
    (Kallenberg.Internal.StochasticCalculus.aemeasurable_totalSup _
      (fun t => ((hDcont.stronglyAdapted t).mono (𝓕.le t)).aemeasurable)
      (hDcont.continuous.mono fun ω h => h.isRightContinuous)).pow_const 2
  have htot_ae : ∀ᵐ ω ∂P, totalSup (stoppedProcess D (fun _ : Ω => (T : WithTop ℝ≥0))) ω = 0 := by
    have h := (lintegral_eq_zero_iff' hmeas).1 htotInt
    filter_upwards [h] with ω hω
    simpa [pow_two, mul_eq_zero] using hω
  filter_upwards [htot_ae] with ω hω t ht
  have hle : ‖D t ω‖ₑ ≤ totalSup (stoppedProcess D (fun _ : Ω => (T : WithTop ℝ≥0))) ω := by
    have hle' : ‖stoppedProcess D (fun _ : Ω => (T : WithTop ℝ≥0)) t ω‖ₑ ≤
        totalSup (stoppedProcess D (fun _ : Ω => (T : WithTop ℝ≥0))) ω :=
      le_iSup (fun s ↦ ‖stoppedProcess D (fun _ : Ω => (T : WithTop ℝ≥0)) s ω‖ₑ) t
    have heq : stoppedProcess D (fun _ : Ω => (T : WithTop ℝ≥0)) t ω = D t ω := by
      apply stoppedProcess_eq_of_le
      exact_mod_cast ht
    rwa [heq] at hle'
  rw [hω] at hle
  have h0 : ‖D t ω‖ₑ = 0 := le_antisymm hle (by simp)
  have hDzero : D t ω = 0 := enorm_eq_zero.mp h0
  exact sub_eq_zero.mp (by simpa [D] using hDzero)

/-- Two images under delayed coefficients agree on `[0, T]` if the input paths agree on
`[0, T - ε]`. -/
private lemma isSDEImage_delayed_eq_on_Icc {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d r : ℕ}
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (h𝓕 : 𝓕.IsCompleteFor P) (hB : IsFiltrationBrownianVec 𝓕 P fun t ω => B ω t)
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (ε T : ℝ≥0) {X Y S S' : Ω → C(ℝ≥0, Fin d → ℝ)}
    (hXad : Adapted 𝓕 fun t ω => X ω t) (hYad : Adapted 𝓕 fun t ω => Y ω t)
    (hS : IsSDEImage (delayed σ ε) (delayed b ε) 𝓕 P B X S)
    (hS' : IsSDEImage (delayed σ ε) (delayed b ε) 𝓕 P B Y S')
    (hXY : ∀ᵐ ω ∂P, ∀ t ≤ T - ε, X ω t = Y ω t) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, S ω t = S' ω t := by
  have hσε : IsProgressiveFunctional (delayed σ ε) := isProgressiveFunctional_delayed hσ ε
  have hbε : IsProgressiveFunctional (delayed b ε) := isProgressiveFunctional_delayed hb ε
  have hXpack := (isSDEImage_iff hσε hbε h𝓕 hB hXad).1 hS
  have hYpack := (isSDEImage_iff hσε hbε h𝓕 hB hYad).1 hS'
  obtain ⟨-, J, hJ, hSeq⟩ := hXpack
  obtain ⟨-, J', hJ', hYeq⟩ := hYpack
  have hagreeS (i : Fin d) (j : Fin r) : ∀ᵐ ω ∂P, ∀ s ≤ T,
      delayed σ ε s (X ω) i j = delayed σ ε s (Y ω) i j := by
    filter_upwards [hXY] with ω hω s hs
    have hsub : s - ε ≤ T - ε := tsub_le_tsub_right hs ε
    simp only [delayed]
    have hmat := eq_of_isProgressiveFunctional (x := stoppedPath (s - ε) (X ω)) (y := stoppedPath (s - ε) (Y ω)) hσ (t := s) (by
      intro u hu
      exact hω (min u (s - ε)) ((min_le_right _ _).trans hsub))
    exact congrFun (congrFun hmat i) j
  have hagreeb : ∀ᵐ ω ∂P, ∀ s ≤ T,
      delayed b ε s (X ω) = delayed b ε s (Y ω) := by
    filter_upwards [hXY] with ω hω s hs
    have hsub : s - ε ≤ T - ε := tsub_le_tsub_right hs ε
    simp only [delayed]
    have hvec := eq_of_isProgressiveFunctional (x := stoppedPath (s - ε) (X ω)) (y := stoppedPath (s - ε) (Y ω)) hb (t := s) (by
      intro u hu
      exact hω (min u (s - ε)) ((min_le_right _ _).trans hsub))
    exact hvec
  have hJeq : ∀ (i : Fin d × Fin r), ∀ᵐ ω ∂P, ∀ t ≤ T,
      J i.1 i.2 t ω = J' i.1 i.2 t ω := by
    intro i
    have hBcov := (Kallenberg.Internal.BrownianCalculus.isCovariation_coord_of_isFiltrationBrownianVec h𝓕 hB).2 i.2 i.2
    have hBcov' : IsCovariation 𝓕 P (fun t ω => (B ω) t i.2) (fun t ω => (B ω) t i.2) (fun t _ => (t : ℝ)) := by
      simpa using hBcov
    exact stochasticIntegral_eq_on_Icc_of_eq_on_Icc h𝓕 hBcov' (hJ i.1 i.2) (hJ' i.1 i.2)
      (hagreeS i.1 i.2)
  have hInitial : ∀ᵐ ω ∂P, ∀ i : Fin d, X ω 0 i = Y ω 0 i := by
    filter_upwards [hXY] with ω hω i
    exact congrFun (hω 0 (bot_le : (0 : ℝ≥0) ≤ T - ε)) i
  filter_upwards [hSeq, hYeq, hagreeb, ae_all_iff.2 hJeq, hInitial] with ω hSeqω hYeqω hbω hJω hInitω
  intro t ht
  funext i
  have hdrift : ∫ s in Set.Ioc 0 t, delayed b ε s (X ω) i ∂lebesgueNNReal =
      ∫ s in Set.Ioc 0 t, delayed b ε s (Y ω) i ∂lebesgueNNReal := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    exact congrFun (hbω s (hs.2.trans ht)) i
  have hsum : ∑ j, J i j t ω = ∑ j, J' i j t ω := by
    apply Finset.sum_congr rfl
    intro j _
    exact hJω (i, j) t ht
  calc
    S ω t i = X ω 0 i + ∑ j, J i j t ω + ∫ s in Set.Ioc 0 t, delayed b ε s (X ω) i ∂lebesgueNNReal := hSeqω t i
    _ = Y ω 0 i + ∑ j, J' i j t ω + ∫ s in Set.Ioc 0 t, delayed b ε s (Y ω) i ∂lebesgueNNReal := by
      rw [hdrift, hsum, hInitω i]
    _ = S' ω t i := (hYeqω t i).symm

/-- The glued index `⌈t/ε⌉₊ + 1` gives the same value as any grid index `n` with `t ≤ nε`. -/
private lemma glued_index_eq {E : Type*} [TopologicalSpace E] {ε : ℝ≥0} (hε : 0 < ε)
    (Z : ℕ → C(ℝ≥0, E))
    (hstab : ∀ n : ℕ, ∀ t : ℝ≥0, t ≤ (n : ℝ≥0) * ε → Z (n + 1) t = Z n t)
    (n : ℕ) (t : ℝ≥0) (ht : t ≤ (n : ℝ≥0) * ε) :
    Z (Nat.ceil ((t : ℝ) / (ε : ℝ)) + 1) t = Z n t := by
  have hεpos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  let k : ℝ≥0 → ℕ := fun t => Nat.ceil ((t : ℝ) / (ε : ℝ)) + 1
  have htk_le : ∀ t : ℝ≥0, t ≤ (k t : ℝ≥0) * ε := by
    intro t
    have hceil : (t : ℝ) / (ε : ℝ) ≤ (k t : ℝ) := by
      have := Nat.le_ceil ((t : ℝ) / (ε : ℝ))
      push_cast [k]
      linarith
    have hreal : (t : ℝ) ≤ (k t : ℝ) * (ε : ℝ) := by
      rwa [div_le_iff₀ hεpos] at hceil
    exact_mod_cast hreal
  have hk_le : k t ≤ n + 1 := by
    have hreal : (t : ℝ) / (ε : ℝ) ≤ (n : ℝ) := by
      rw [div_le_iff₀ hεpos]
      exact_mod_cast ht
    have hc : Nat.ceil ((t : ℝ) / (ε : ℝ)) ≤ n := Nat.ceil_le.mpr hreal
    dsimp [k]
    omega
  have hmono : ∀ a b : ℕ, a ≤ b → t ≤ (a : ℝ≥0) * ε → Z b t = Z a t := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; rfl
    | succ j hj ih =>
        intro ht'
        have haj : (a : ℝ≥0) ≤ j := by exact_mod_cast hj
        have htj : t ≤ (j : ℝ≥0) * ε :=
          ht'.trans (mul_le_mul_of_nonneg_right haj (show (0 : ℝ≥0) ≤ ε from bot_le))
        rw [hstab j t htj, ih ht']
  have h1 : t ≤ (k t : ℝ≥0) * ε := htk_le t
  have h2 := hmono (k t) (n + 1) hk_le h1
  have h3 : Z (n + 1) t = Z n t := hstab n t ht
  exact h2.symm.trans h3

/-- The path glued from a sequence that stabilizes on the grid `nε` is continuous. -/
private lemma continuous_glued_path {E : Type*} [TopologicalSpace E] {ε : ℝ≥0} (hε : 0 < ε)
    (Z : ℕ → C(ℝ≥0, E))
    (hstab : ∀ n : ℕ, ∀ t : ℝ≥0, t ≤ (n : ℝ≥0) * ε → Z (n + 1) t = Z n t) :
    Continuous fun t : ℝ≥0 => Z (Nat.ceil ((t : ℝ) / (ε : ℝ)) + 1) t := by
  have hεpos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  let k : ℝ≥0 → ℕ := fun t => Nat.ceil ((t : ℝ) / (ε : ℝ)) + 1
  have htk_le : ∀ t : ℝ≥0, t ≤ (k t : ℝ≥0) * ε := by
    intro t
    have hceil : (t : ℝ) / (ε : ℝ) ≤ (k t : ℝ) := by
      have := Nat.le_ceil ((t : ℝ) / (ε : ℝ))
      push_cast [k]
      linarith
    have hreal : (t : ℝ) ≤ (k t : ℝ) * (ε : ℝ) := by
      rwa [div_le_iff₀ hεpos] at hceil
    exact_mod_cast hreal
  have htk_lt : ∀ t : ℝ≥0, t < (k t : ℝ≥0) * ε := by
    intro t
    have hceil : (t : ℝ) / (ε : ℝ) < (k t : ℝ) := by
      have := Nat.le_ceil ((t : ℝ) / (ε : ℝ))
      have hk : (k t : ℝ) = (Nat.ceil ((t : ℝ) / (ε : ℝ)) : ℝ) + 1 := by
        push_cast [k]; ring
      rw [hk]
      linarith
    have hreal : (t : ℝ) < (k t : ℝ) * (ε : ℝ) := by
      rwa [div_lt_iff₀ hεpos] at hceil
    exact_mod_cast hreal
  refine continuous_iff_continuousAt.2 fun t => ?_
  let M := k t
  have htM : t < (M : ℝ≥0) * ε := htk_lt t
  have htIic : t ∈ Set.Iic ((M : ℝ≥0) * ε) := le_of_lt htM
  have hEqOn : Set.EqOn (fun s : ℝ≥0 => Z (k s) s) (fun s : ℝ≥0 => Z M s) (Set.Iic ((M : ℝ≥0) * ε)) := by
    intro s hs
    exact glued_index_eq hε Z hstab M s (Set.mem_Iic.mp hs)
  have hContOn : ContinuousOn (fun s : ℝ≥0 => Z (k s) s) (Set.Iic ((M : ℝ≥0) * ε)) :=
    (Z M).continuous.continuousOn.congr hEqOn
  have hWithin : ContinuousWithinAt (fun s : ℝ≥0 => Z (k s) s) (Set.Iic ((M : ℝ≥0) * ε)) t :=
    hContOn t htIic
  have hmem : Set.Iic ((M : ℝ≥0) * ε) ∈ 𝓝 t :=
    Filter.mem_of_superset (isOpen_Iio.mem_nhds htM) (fun x hx => show x ≤ (M : ℝ≥0) * ε from le_of_lt hx)
  exact hWithin.continuousAt hmem

/-- An image of a path at time `0` equals the path at time `0`. -/
private lemma isSDEImage_apply_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {d r : ℕ}
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (h𝓕 : 𝓕.IsCompleteFor P) (hB : IsFiltrationBrownianVec 𝓕 P fun t ω => B ω t)
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    {X S : Ω → C(ℝ≥0, Fin d → ℝ)} (hX : Adapted 𝓕 fun t ω => X ω t)
    (hS : IsSDEImage σ b 𝓕 P B X S) :
    ∀ᵐ ω ∂P, S ω 0 = X ω 0 := by
  obtain ⟨-, J, hJ, hEq⟩ := (isSDEImage_iff hσ hb h𝓕 hB hX).1 hS
  filter_upwards [hEq, ae_all_iff.2 fun p : Fin d × Fin r => (hJ p.1 p.2).zero] with ω hω hJ0
  funext i
  rw [hω 0 i]
  have hsum : ∑ j : Fin r, J i j 0 ω = 0 := by
    refine Finset.sum_eq_zero fun j _ => hJ0 (i, j)
  simp [hsum]

/-- Bounded coefficients have finite combined Lebesgue integral on every finite time interval. -/
private lemma lintegral_coefficients_lt_top_of_bounded {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d r : ℕ}
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hbdd : IsBoundedCoefficients σ b) {X : Ω → C(ℝ≥0, Fin d → ℝ)} :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ∫⁻ s in Set.Ioc 0 t,
        (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ) ∂lebesgueNNReal < ∞ := by
  obtain ⟨K, hK⟩ := hbdd
  let K' : ℝ := max K 0
  let M : ℝ≥0∞ := ENNReal.ofReal K'
  let C : ℝ≥0∞ := ((d * r : ℕ) : ℝ≥0∞) * M ^ 2 + (d : ℝ≥0∞) * M
  have hC : C < ∞ := by
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    · exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top
  have hbound : ∀ (s : ℝ≥0) (ω : Ω),
      (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ) ≤ C := by
    intro s ω
    have h1 : ∀ i j, ‖σ s (X ω) i j‖ₑ ^ 2 ≤ M ^ 2 := by
      intro i j
      have hle : |σ s (X ω) i j| ≤ K' := ((hK s (X ω)).1 i j).trans (le_max_left K 0)
      calc ‖σ s (X ω) i j‖ₑ ^ 2 = (ENNReal.ofReal |σ s (X ω) i j|) ^ 2 := by
            rw [Real.enorm_eq_ofReal_abs]
        _ ≤ M ^ 2 := by
            gcongr
            exact ENNReal.ofReal_le_ofReal hle
    have h2 : ∀ i, ‖b s (X ω) i‖ₑ ≤ M := by
      intro i
      have hle : |b s (X ω) i| ≤ K' := ((hK s (X ω)).2 i).trans (le_max_left K 0)
      calc ‖b s (X ω) i‖ₑ = ENNReal.ofReal |b s (X ω) i| := Real.enorm_eq_ofReal_abs _
        _ ≤ M := ENNReal.ofReal_le_ofReal hle
    calc (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ)
        = (∑ i : Fin d, ∑ j : Fin r, ‖σ s (X ω) i j‖ₑ ^ 2) +
            ∑ i : Fin d, ‖b s (X ω) i‖ₑ := rfl
      _ ≤ (∑ i : Fin d, ∑ j : Fin r, M ^ 2) + ∑ i : Fin d, M := by
          refine add_le_add ?_ ?_
          · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
          · exact Finset.sum_le_sum fun i _ => h2 i
      _ = ((d * r : ℕ) : ℝ≥0∞) * M ^ 2 + (d : ℝ≥0∞) * M := by
          simp [Finset.sum_const, Finset.card_univ, Nat.cast_mul, mul_assoc]
      _ = C := rfl
  filter_upwards with ω
  intro t
  calc ∫⁻ s in Set.Ioc 0 t,
        (∑ i, ∑ j, ‖σ s (X ω) i j‖ₑ ^ 2 + ∑ i, ‖b s (X ω) i‖ₑ) ∂lebesgueNNReal
      ≤ ∫⁻ s in Set.Ioc 0 t, C ∂lebesgueNNReal :=
        setLIntegral_mono measurable_const (fun s _ => hbound s ω)
    _ = C * lebesgueNNReal (Set.Ioc 0 t) := setLIntegral_const _ _
    _ ≤ C * lebesgueNNReal (Set.Iic t) := by
        gcongr
        exact Set.Ioc_subset_Iic_self
    _ = C * (t : ℝ≥0∞) := by rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
    _ < ∞ := ENNReal.mul_lt_top hC ENNReal.coe_lt_top

/-- For bounded progressive coefficients and a basic triple, the delayed equation has a solution. -/
theorem exists_isSDESolution_delayed {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {d r : ℕ}
    {B : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin r))} {ξ : Ω → Fin d → ℝ}
    (hbasic : IsBasicTriple 𝓕 P B ξ)
    {σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    (hσ : IsProgressiveFunctional σ) (hb : IsProgressiveFunctional b)
    (hbdd : IsBoundedCoefficients σ b) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ X : Ω → C(ℝ≥0, Fin d → ℝ),
      IsSDESolution (delayed σ ε) (delayed b ε) 𝓕 P B X ∧ ∀ᵐ ω ∂P, X ω 0 = ξ ω := by
  classical
  have hRCinst : 𝓕.IsRightContinuous := hbasic.isRightContinuous
  have hσε : IsProgressiveFunctional (delayed σ ε) := isProgressiveFunctional_delayed hσ ε
  have hbε : IsProgressiveFunctional (delayed b ε) := isProgressiveFunctional_delayed hb ε
  have hbddε : IsBoundedCoefficients (delayed σ ε) (delayed b ε) := isBoundedCoefficients_delayed hbdd ε
  let basePath : Ω → C(ℝ≥0, Fin d → ℝ) := fun ω => ContinuousMap.const ℝ≥0 (ξ ω)
  have hbaseAd : Adapted 𝓕 fun t ω => basePath ω t := by
    intro t
    simpa [basePath] using (hbasic.measurable_initial.mono
      (𝓕.mono (show (0 : ℝ≥0) ≤ t from bot_le)) le_rfl)
  have hstep : ∀ (X : Ω → C(ℝ≥0, Fin d → ℝ)), Adapted 𝓕 (fun t ω => X ω t) →
      ∃ S : Ω → C(ℝ≥0, Fin d → ℝ), IsSDEImage (delayed σ ε) (delayed b ε) 𝓕 P B X S ∧
        Adapted 𝓕 (fun t ω => S ω t) :=
    fun X hX => exists_isSDEImage_adapted hbasic.isCompleteFor hbasic.isFiltrationBrownianVec hσε hbε hbddε hX
  let stepSub : {X : Ω → C(ℝ≥0, Fin d → ℝ) // Adapted 𝓕 fun t ω => X ω t} →
      {X : Ω → C(ℝ≥0, Fin d → ℝ) // Adapted 𝓕 fun t ω => X ω t} :=
    fun p => ⟨Classical.choose (hstep p.1 p.2), (Classical.choose_spec (hstep p.1 p.2)).2⟩
  let Pseq : ℕ → {X : Ω → C(ℝ≥0, Fin d → ℝ) // Adapted 𝓕 fun t ω => X ω t} :=
    fun n => Nat.rec (motive := fun _ => {X : Ω → C(ℝ≥0, Fin d → ℝ) // Adapted 𝓕 fun t ω => X ω t})
      ⟨basePath, hbaseAd⟩ (fun _ p => stepSub p) n
  let Xseq : ℕ → Ω → C(ℝ≥0, Fin d → ℝ) := fun n => (Pseq n).1
  have hXseqAd (n : ℕ) : Adapted 𝓕 fun t ω => Xseq n ω t := (Pseq n).2
  have hXseqImg (n : ℕ) : IsSDEImage (delayed σ ε) (delayed b ε) 𝓕 P B (Xseq n) (Xseq (n + 1)) := by
    change IsSDEImage (delayed σ ε) (delayed b ε) 𝓕 P B (Xseq n)
      (Classical.choose (hstep (Xseq n) (hXseqAd n)))
    exact (Classical.choose_spec (hstep (Xseq n) (hXseqAd n))).1
  have hstab0 : ∀ᵐ ω ∂P, ∀ t ≤ ((0 : ℕ) : ℝ≥0) * ε, Xseq 1 ω t = Xseq 0 ω t := by
    have hzero := isSDEImage_apply_zero hbasic.isCompleteFor hbasic.isFiltrationBrownianVec hσε hbε
      (hXseqAd 0) (hXseqImg 0)
    filter_upwards [hzero] with ω hω t ht
    have ht0 : t = 0 := by
      have hle : t ≤ 0 := by simpa using ht
      exact le_antisymm hle bot_le
    rw [ht0]
    exact hω
  have hstab : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ t ≤ (n : ℝ≥0) * ε, Xseq (n + 1) ω t = Xseq n ω t := by
    intro n
    induction n with
    | zero => simpa using hstab0
    | succ n ih =>
        have hTsub : ((n + 1 : ℕ) : ℝ≥0) * ε - ε = (n : ℝ≥0) * ε := by
          rw [Nat.cast_succ, add_mul, one_mul, add_tsub_cancel_right]
        have hXY : ∀ᵐ ω ∂P, ∀ t ≤ ((n + 1 : ℕ) : ℝ≥0) * ε - ε,
            Xseq (n + 1) ω t = Xseq n ω t := by
          filter_upwards [ih] with ω hω t ht
          exact hω t (by rwa [hTsub] at ht)
        exact isSDEImage_delayed_eq_on_Icc hbasic.isCompleteFor hbasic.isFiltrationBrownianVec
          hσ hb ε (((n + 1 : ℕ) : ℝ≥0) * ε) (hXseqAd (n + 1)) (hXseqAd n)
          (hXseqImg (n + 1)) (hXseqImg n) hXY
  let good : Ω → Prop := fun ω => ∀ n : ℕ,
    stoppedPath ((n : ℝ≥0) * ε) (Xseq (n + 1) ω) = stoppedPath ((n : ℝ≥0) * ε) (Xseq n ω)
  let G : Set Ω := {ω | good ω}
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := by
    filter_upwards [ae_all_iff.2 hstab] with ω hω
    show good ω
    intro n
    ext s i
    simp only [stoppedPath_apply]
    exact congrFun (hω n (min s ((n : ℝ≥0) * ε)) (min_le_right _ _)) i
  have hGcompl_null : P Gᶜ = 0 := ae_iff.mp hG_ae
  let gluedIndex : ℝ≥0 → ℕ := fun t => Nat.ceil ((t : ℝ) / (ε : ℝ)) + 1
  let Xeps : Ω → C(ℝ≥0, Fin d → ℝ) := fun ω =>
    if h : ω ∈ G then
      ⟨fun t => Xseq (gluedIndex t) ω t, by
        have hst : ∀ n : ℕ, ∀ t : ℝ≥0, t ≤ (n : ℝ≥0) * ε →
            (fun s => Xseq s ω) (n + 1) t = (fun s => Xseq s ω) n t := by
          intro n t ht
          have hG : stoppedPath ((n : ℝ≥0) * ε) (Xseq (n + 1) ω) =
              stoppedPath ((n : ℝ≥0) * ε) (Xseq n ω) := h n
          have hc := congrArg (fun y : C(ℝ≥0, Fin d → ℝ) => y t) hG
          simpa [stoppedPath_apply, min_eq_left ht] using hc
        exact continuous_glued_path hε (fun n => Xseq n ω) hst⟩
    else ContinuousMap.const ℝ≥0 (Xseq 0 ω 0)
  have hGstab (ω : Ω) (hω : ω ∈ G) :
      ∀ n : ℕ, ∀ t : ℝ≥0, t ≤ (n : ℝ≥0) * ε → Xseq (n + 1) ω t = Xseq n ω t := by
    intro n t ht
    have hG : stoppedPath ((n : ℝ≥0) * ε) (Xseq (n + 1) ω) =
        stoppedPath ((n : ℝ≥0) * ε) (Xseq n ω) := hω n
    have hc := congrArg (fun y : C(ℝ≥0, Fin d → ℝ) => y t) hG
    simpa [stoppedPath_apply, min_eq_left ht] using hc
  have hXeps_eq_glued (ω : Ω) (hω : ω ∈ G) (t : ℝ≥0) :
      Xeps ω t = Xseq (gluedIndex t) ω t := by
    simp [Xeps, hω]
  have hXeps_eq_Xseq (ω : Ω) (hω : ω ∈ G) (n : ℕ) (t : ℝ≥0) (ht : t ≤ (n : ℝ≥0) * ε) :
      Xeps ω t = Xseq n ω t := by
    rw [hXeps_eq_glued ω hω t]
    exact glued_index_eq hε (fun k => Xseq k ω) (hGstab ω hω) n t ht
  have hXepsAd : Adapted 𝓕 fun t ω => Xeps ω t := by
    intro t
    have hm : Measurable[𝓕 t] fun ω => Xseq (gluedIndex t) ω t := hXseqAd (gluedIndex t) t
    have h0 : Measurable[𝓕 t] fun ω => Xseq 0 ω 0 := by
      exact (hXseqAd 0 0).mono (𝓕.mono (show (0 : ℝ≥0) ≤ t from bot_le)) le_rfl
    have hGmeas_t : MeasurableSet[𝓕 t] G := by
      simpa using (hbasic.isCompleteFor.measurableSet_of_null t Gᶜ hGcompl_null).compl
    have hEq : (fun ω => Xeps ω t) =
        fun ω => if ω ∈ G then Xseq (gluedIndex t) ω t else Xseq 0 ω 0 := by
      funext ω
      by_cases hω : ω ∈ G
      · simp [Xeps, hω]
      · simp [Xeps, hω]
    change Measurable[𝓕 t] fun ω => Xeps ω t
    rw [hEq]
    exact Measurable.ite hGmeas_t hm h0
  obtain ⟨S, hSimg, hSadapt⟩ := exists_isSDEImage_adapted hbasic.isCompleteFor
    hbasic.isFiltrationBrownianVec hσε hbε hbddε hXepsAd
  have hS_eq_Xseq (n : ℕ) (hn : 1 ≤ n) :
      ∀ᵐ ω ∂P, ∀ t ≤ (n : ℝ≥0) * ε, S ω t = Xseq (n + 1) ω t := by
    have hTsub : (n : ℝ≥0) * ε - ε = ((n - 1 : ℕ) : ℝ≥0) * ε := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      rw [Nat.cast_succ, add_mul, one_mul, add_tsub_cancel_right]
    have hXY : ∀ᵐ ω ∂P, ∀ t ≤ (n : ℝ≥0) * ε - ε,
        Xeps ω t = Xseq n ω t := by
      filter_upwards [hG_ae] with ω hω t ht
      exact hXeps_eq_Xseq ω hω n t (ht.trans tsub_le_self)
    exact isSDEImage_delayed_eq_on_Icc hbasic.isCompleteFor hbasic.isFiltrationBrownianVec
      hσ hb ε ((n : ℝ≥0) * ε) hXepsAd (hXseqAd n) hSimg (hXseqImg n) hXY
  have hS_eq_Xeps : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, S ω t = Xeps ω t := by
    have hall := ae_all_iff.2 fun m : ℕ => hS_eq_Xseq (m + 1) (Nat.succ_pos m)
    filter_upwards [hG_ae, hall] with ω hωG hωS t
    let m : ℕ := Nat.ceil ((t : ℝ) / (ε : ℝ))
    have hn : gluedIndex t = m + 1 := rfl
    have ht : t ≤ (gluedIndex t : ℝ≥0) * ε := by
      rw [hn]
      have hεpos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      have hceil : (t : ℝ) / (ε : ℝ) ≤ (gluedIndex t : ℝ) := by
        rw [hn]
        have := Nat.le_ceil ((t : ℝ) / (ε : ℝ))
        push_cast
        linarith
      have hreal : (t : ℝ) ≤ (gluedIndex t : ℝ) * (ε : ℝ) := by
        rwa [div_le_iff₀ hεpos] at hceil
      exact_mod_cast hreal
    have hnS : S ω t = Xseq (gluedIndex t + 1) ω t := by
      simpa only [gluedIndex, hn] using hωS m t ht
    have hstabn := hGstab ω hωG (gluedIndex t) t ht
    rw [hnS, hstabn, hXeps_eq_glued ω hωG t]
  have hIntX := lintegral_coefficients_lt_top_of_bounded (P := P) hbddε (X := Xeps)
  obtain ⟨-, J, hJ, hSeqS⟩ := (isSDEImage_iff hσε hbε hbasic.isCompleteFor
    hbasic.isFiltrationBrownianVec hXepsAd).1 hSimg
  have hSeqXeps : ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (i : Fin d),
      Xeps ω t i = Xeps ω 0 i + ∑ j, J i j t ω +
        ∫ s in Set.Ioc 0 t, delayed b ε s (Xeps ω) i ∂lebesgueNNReal := by
    filter_upwards [hSeqS, hS_eq_Xeps] with ω hωS hωX
    intro t i
    have hX := congrFun (hωX t) i
    rw [← hX, hωS t i]
  have hSol : IsSDESolution (delayed σ ε) (delayed b ε) 𝓕 P B Xeps :=
    (isSDESolution_iff hσε hbε).2
      ⟨hbasic.isRightContinuous, hbasic.isCompleteFor, hbasic.isFiltrationBrownianVec,
        hXepsAd, hIntX, J, hJ, hSeqXeps⟩
  refine ⟨Xeps, hSol, ?_⟩
  filter_upwards [hG_ae] with ω hω
  have h1 := hXeps_eq_Xseq ω hω 1 0 (by simp)
  have h2 := hGstab ω hω 0 0 (by simp)
  change Xeps ω 0 = ξ ω
  rw [h1]
  exact h2.trans (by rfl)

end Kallenberg.Internal.StochasticEquations
