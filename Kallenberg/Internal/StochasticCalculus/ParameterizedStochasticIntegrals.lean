/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.ExponentialSmoothing
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralConvergence
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.CovariationIntegrability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results ([kallenberg2021], 18.25: stochastic integrals depending on a parameter)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Approximation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-! ### Progressive processes with a parameter -/

section ParamProgressive

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {𝓕 : Filtration ℝ≥0 m}

private lemma measurable_select {α : Type*} {mα : MeasurableSpace α} {f : ℕ → α → ℝ} (hf : ∀ n, Measurable (f n))
    {N : α → ℕ} (hN : Measurable N) : Measurable fun a ↦ f (N a) a :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × α ↦ f p.1 p.2) hf).comp (hN.prodMk measurable_id)

/-- The value at time `t` of a progressive process with a parameter is measurable for `𝓢 ⊗ 𝓕 t`. -/
theorem IsParamProgressive.measurable_apply {V : S → ℝ≥0 → Ω → ℝ} (hV : IsParamProgressive 𝓕 V) (t : ℝ≥0) :
    Measurable[(inferInstance : MeasurableSpace S).prod (𝓕 t)] fun p : S × Ω ↦ V p.1 t p.2 := by
  have he : Measurable[(inferInstance : MeasurableSpace S).prod (𝓕 t),
      (inferInstance : MeasurableSpace (S × Set.Iic t)).prod (𝓕 t)]
      fun p : S × Ω ↦ ((p.1, (⟨t, le_rfl⟩ : Set.Iic t)), p.2) := by
    refine Measurable.prodMk ?_ measurable_snd
    exact Measurable.prodMk measurable_fst measurable_const
  exact (hV t).comp he

private lemma prod_filtration_le (t : ℝ≥0) : (inferInstance : MeasurableSpace S).prod (𝓕 t) ≤
    (inferInstance : MeasurableSpace S).prod m := by
  rw [MeasurableSpace.prod, MeasurableSpace.prod]
  exact sup_le_sup_left (MeasurableSpace.comap_mono (𝓕.le t)) _

/-- For a fixed value of the parameter, a progressive process with a parameter is progressive. -/
theorem IsParamProgressive.isStronglyProgressive {V : S → ℝ≥0 → Ω → ℝ} (hV : IsParamProgressive 𝓕 V) (s : S) :
    IsStronglyProgressive 𝓕 (V s) := by
  intro t
  have he : Measurable[(Subtype.instMeasurableSpace : MeasurableSpace (Set.Iic t)).prod (𝓕 t),
      (inferInstance : MeasurableSpace (S × Set.Iic t)).prod (𝓕 t)]
      fun p : Set.Iic t × Ω ↦ ((s, p.1), p.2) := by
    refine Measurable.prodMk ?_ measurable_snd
    exact Measurable.prodMk measurable_const measurable_fst
  exact ((hV t).comp he).stronglyMeasurable

/-- A process with a parameter whose paths are continuous, and which is measurable for `𝓢 ⊗ 𝓕 t` at
every time `t`, is progressive. -/
theorem isParamProgressive_of_continuous {V : S → ℝ≥0 → Ω → ℝ} (hc : ∀ s ω, Continuous fun t ↦ V s t ω)
    (hV : ∀ t, Measurable[(inferInstance : MeasurableSpace S).prod (𝓕 t)] fun p : S × Ω ↦ V p.1 t p.2) :
    IsParamProgressive 𝓕 V := by
  intro t
  have h1 : Measurable[(Subtype.instMeasurableSpace : MeasurableSpace (Set.Iic t)).prod
      ((inferInstance : MeasurableSpace S).prod (𝓕 t))]
      (Function.uncurry fun (r : Set.Iic t) (p : S × Ω) ↦ V p.1 r p.2) := by
    refine @measurable_uncurry_of_continuous_of_measurable (S × Ω) ℝ (Set.Iic t) _ _ _ _ _ _ _ _ _
      ((inferInstance : MeasurableSpace S).prod (𝓕 t)) _
      (fun p ↦ (hc p.1 p.2).comp continuous_subtype_val) fun r ↦ ?_
    refine (hV r).mono ?_ le_rfl
    rw [MeasurableSpace.prod, MeasurableSpace.prod]
    exact sup_le_sup_left (MeasurableSpace.comap_mono (𝓕.mono r.2)) _
  have he : Measurable[(inferInstance : MeasurableSpace (S × Set.Iic t)).prod (𝓕 t),
      (Subtype.instMeasurableSpace : MeasurableSpace (Set.Iic t)).prod
        ((inferInstance : MeasurableSpace S).prod (𝓕 t))]
      fun p : (S × Set.Iic t) × Ω ↦ (p.1.2, (p.1.1, p.2)) := by
    refine Measurable.prodMk (measurable_snd.comp measurable_fst) ?_
    exact Measurable.prodMk (measurable_fst.comp measurable_fst) measurable_snd
  exact h1.comp he

end ParamProgressive

/-! ### Selection of a subsequence depending measurably on the parameter -/

section Selection

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}

private lemma tendsto_lintegral_min_one [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ≥0∞}
    (hZ : TendstoInMeasure P Z atTop (fun _ ↦ 0)) :
    Tendsto (fun n ↦ ∫⁻ ω, min 1 (Z n ω) ∂P) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  have hδ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 ((tendstoInMeasure_zero_iff Z).1 hZ (ε / 2) hδ)) (ε / 2) hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  calc ∫⁻ ω, min 1 (Z n ω) ∂P ≤ ∫⁻ ω, (ε / 2 + {ω | ε / 2 ≤ Z n ω}.indicator 1 ω) ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        by_cases h : ε / 2 ≤ Z n ω
        · have h' : ω ∈ {ω | ε / 2 ≤ Z n ω} := h
          rw [Set.indicator_of_mem h']
          exact (min_le_left _ _).trans le_add_self
        · exact ((min_le_right _ _).trans (not_le.1 h).le).trans le_self_add
    _ = ε / 2 + ∫⁻ ω, {ω | ε / 2 ≤ Z n ω}.indicator 1 ω ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ ε / 2 + ε / 2 := add_le_add le_rfl ((lintegral_indicator_one_le _).trans (hN n hn))
    _ = ε := ENNReal.add_halves ε

private lemma min_one_add_le (a b : ℝ≥0∞) : min 1 (a + b) ≤ min 1 a + min 1 b := by
  rcases le_total 1 a with h | h
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans le_self_add
  rcases le_total 1 b with h' | h'
  · rw [min_eq_left h']
    exact (min_le_left _ _).trans le_add_self
  · rw [min_eq_right h, min_eq_right h']
    exact min_le_right _ _

private lemma lintegral_min_one_runningSup_le {F G H : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (h : ∀ r ω, ‖F r ω‖ₑ ≤ ‖G r ω‖ₑ + ‖H r ω‖ₑ) (hG : AEMeasurable (fun ω ↦ runningSup G t ω) P) :
    ∫⁻ ω, min 1 (runningSup F t ω) ∂P ≤
      ∫⁻ ω, min 1 (runningSup G t ω) ∂P + ∫⁻ ω, min 1 (runningSup H t ω) ∂P := by
  rw [← lintegral_add_left' (aemeasurable_const.min hG)]
  refine lintegral_mono fun ω ↦ (min_le_min le_rfl ?_).trans (min_one_add_le _ _)
  refine iSup₂_le fun r hr ↦ (h r ω).trans (add_le_add ?_ ?_)
  · exact le_iSup₂_of_le (f := fun (u : ℝ≥0) (_ : u ≤ t) ↦ ‖G u ω‖ₑ) r hr le_rfl
  · exact le_iSup₂_of_le (f := fun (u : ℝ≥0) (_ : u ≤ t) ↦ ‖H u ω‖ₑ) r hr le_rfl

/-- The supremum of `|x|` over `t` and the rational times before `t`. -/
private noncomputable def ratSup (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  max ‖x t‖ₑ (⨆ q : ℚ≥0, ⨆ (_ : (q : ℝ≥0) ≤ t), ‖x q‖ₑ)

private lemma measurable_lintegral_ratSup [SFinite P] {Y Y' : S → ℝ≥0 → Ω → ℝ} (hY : IsParamProgressive 𝓕 Y)
    (hY' : IsParamProgressive 𝓕 Y') (t : ℝ≥0) :
    Measurable fun s ↦ ∫⁻ ω, min 1 (ratSup (fun r ↦ Y s r ω - Y' s r ω) t) ∂P := by
  have h (r : ℝ≥0) : Measurable fun p : S × Ω ↦ ‖Y p.1 r p.2 - Y' p.1 r p.2‖ₑ :=
    (((IsParamProgressive.measurable_apply hY r).mono (prod_filtration_le r) le_rfl).sub
      ((IsParamProgressive.measurable_apply hY' r).mono (prod_filtration_le r) le_rfl)).enorm
  refine Measurable.lintegral_prod_right'
    (f := fun p : S × Ω ↦ min 1 (ratSup (fun r ↦ Y p.1 r p.2 - Y' p.1 r p.2) t)) ?_
  exact measurable_const.min ((h t).max (Measurable.iSup fun q ↦ Measurable.iSup fun _ ↦ h q))

private lemma tendsto_zero_of_min_one {f : ℕ → ℝ≥0∞} (h : Tendsto (fun n ↦ min 1 (f n)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  refine h.congr' ?_
  filter_upwards [h.eventually (gt_mem_nhds one_pos)] with n hn
  rcases min_lt_iff.1 hn with h1 | h1
  · exact absurd h1 (lt_irrefl _)
  · exact min_eq_right h1.le

/-- Let the progressive processes `Y n` on `S × ℝ₊` converge for every `s`, uniformly on compacts in
probability, to a process `I s`. Then there is a progressive process `Z` on `S × ℝ₊` such that `Z s`
is a version of `I s` for every `s`. The process `I` is not assumed measurable in `s`: the
subsequence is chosen with the distances between the processes `Y n`. -/
theorem exists_isParamProgressive_of_tendsto [IsProbabilityMeasure P] {Y : ℕ → S → ℝ≥0 → Ω → ℝ} {I : S → ℝ≥0 → Ω → ℝ}
    (hY : ∀ n, IsParamProgressive 𝓕 (Y n)) (hYc : ∀ n s, ∀ᵐ ω ∂P, Continuous fun t ↦ Y n s t ω)
    (hI : ∀ s t, AEMeasurable (I s t) P) (hIc : ∀ s, ∀ᵐ ω ∂P, Continuous fun t ↦ I s t ω)
    (hlim : ∀ (s : S) (k : ℕ), TendstoInMeasure P (fun n ↦ runningSup (fun r ω ↦ Y n s r ω - I s r ω) k) atTop
      (fun _ ↦ 0)) :
    ∃ Z : S → ℝ≥0 → Ω → ℝ, IsParamProgressive 𝓕 Z ∧ ∀ s, Indistinguishable P (Z s) (I s) := by
  classical
  let D : ℕ → S → ℕ → ℕ → ℝ≥0∞ := fun k s n n' ↦
    ∫⁻ ω, min 1 (ratSup (fun r ↦ Y n s r ω - Y n' s r ω) k) ∂P
  let E : ℕ → S → ℕ → ℝ≥0∞ := fun k s n ↦ ∫⁻ ω, min 1 (runningSup (fun r ω ↦ Y n s r ω - I s r ω) k ω) ∂P
  have hYm (n : ℕ) (s : S) (t : ℝ≥0) : Measurable (Y n s t) :=
    ((IsParamProgressive.measurable_apply (hY n) t).mono (prod_filtration_le t) le_rfl).comp measurable_prodMk_left
  have hDeq (k : ℕ) (s : S) (n n' : ℕ) :
      D k s n n' = ∫⁻ ω, min 1 (runningSup (fun r ω ↦ Y n s r ω - Y n' s r ω) k ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hYc n s, hYc n' s] with ω h1 h2
    rw [runningSup_eq_iSup_rat _ ω (h1.sub h2).isRightContinuous]
    rfl
  have hRm (k : ℕ) (s : S) (n : ℕ) :
      AEMeasurable (fun ω ↦ runningSup (fun r ω ↦ Y n s r ω - I s r ω) k ω) P := by
    refine aemeasurable_runningSup _ (fun t ↦ (hYm n s t).aemeasurable.sub (hI s t)) ?_ _
    filter_upwards [hYc n s, hIc s] with ω h1 h2 using (h1.sub h2).isRightContinuous
  have hRm' (k : ℕ) (s : S) (n n' : ℕ) :
      AEMeasurable (fun ω ↦ runningSup (fun r ω ↦ Y n s r ω - Y n' s r ω) k ω) P := by
    refine aemeasurable_runningSup _ (fun t ↦ ((hYm n s t).sub (hYm n' s t)).aemeasurable) ?_ _
    filter_upwards [hYc n s, hYc n' s] with ω h1 h2 using (h1.sub h2).isRightContinuous
  have hE (k : ℕ) (s : S) : Tendsto (E k s) atTop (𝓝 0) := tendsto_lintegral_min_one (hlim s k)
  have hDE (k : ℕ) (s : S) (n n' : ℕ) : D k s n n' ≤ E k s n + E k s n' := by
    rw [hDeq]
    refine lintegral_min_one_runningSup_le (fun r ω ↦ ?_) (hRm k s n)
    rw [show Y n s r ω - Y n' s r ω = (Y n s r ω - I s r ω) - (Y n' s r ω - I s r ω) by ring]
    exact enorm_sub_le
  have hED (k : ℕ) (s : S) (n n' : ℕ) : E k s n ≤ D k s n n' + E k s n' := by
    rw [hDeq]
    refine lintegral_min_one_runningSup_le (fun r ω ↦ ?_) (hRm' k s n n')
    rw [show Y n s r ω - I s r ω = (Y n s r ω - Y n' s r ω) + (Y n' s r ω - I s r ω) by ring]
    exact enorm_add_le _ _
  let p : ℕ → S → ℕ → Prop := fun k s N ↦ ∀ n ≥ N, ∀ n' ≥ N, D k s n n' ≤ (2 : ℝ≥0∞)⁻¹ ^ k
  have hp (k : ℕ) (s : S) : ∃ N, p k s N := by
    have hpos : 0 < (2 : ℝ≥0∞)⁻¹ ^ k / 2 := ENNReal.half_pos (ENNReal.pow_pos (by simp) k).ne'
    obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.1 (hE k s)) _ hpos
    refine ⟨N, fun n hn n' hn' ↦ (hDE k s n n').trans ?_⟩
    exact (add_le_add (hN n hn) (hN n' hn')).trans (ENNReal.add_halves _).le
  have hpm (k N : ℕ) : MeasurableSet {s | p k s N} := by
    have h : {s | p k s N} = ⋂ n, ⋂ (_ : n ≥ N), ⋂ n', ⋂ (_ : n' ≥ N), {s | D k s n n' ≤ (2 : ℝ≥0∞)⁻¹ ^ k} := by
      ext s
      simp [p]
    rw [h]
    refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun n' ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le (measurable_lintegral_ratSup (hY n) (hY n') k) measurable_const
  let N : ℕ → S → ℕ := fun k s ↦ Nat.find (hp k s)
  have hN (k : ℕ) : Measurable (N k) := measurable_find (hp k) (hpm k)
  have hEN (k : ℕ) (s : S) : E k s (N k s) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    have h1 : Tendsto (fun n' ↦ (2 : ℝ≥0∞)⁻¹ ^ k + E k s n') atTop (𝓝 ((2 : ℝ≥0∞)⁻¹ ^ k + 0)) :=
      tendsto_const_nhds.add (hE k s)
    rw [add_zero] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [eventually_ge_atTop (N k s)] with n' hn'
    exact (hED k s (N k s) n').trans (add_le_add (Nat.find_spec (hp k s) _ le_rfl _ hn') le_rfl)
  refine ⟨fun s t ω ↦ limsup (fun k ↦ Y (N k s) s t ω) atTop, fun t ↦ ?_, fun s ↦ ?_⟩
  · refine Measurable.limsup fun k ↦ ?_
    refine measurable_select (f := fun n (q : (S × Set.Iic t) × Ω) ↦ Y n q.1.1 q.1.2 q.2) (fun n ↦ hY n t) ?_
    exact (hN k).comp (measurable_fst.comp measurable_fst)
  · have hsum : ∫⁻ ω, ∑' k : ℕ, min 1 (runningSup (fun r ω ↦ Y (N k s) s r ω - I s r ω) k ω) ∂P ≠ ∞ := by
      rw [lintegral_tsum fun k ↦ aemeasurable_const.min (hRm k s (N k s))]
      refine ne_top_of_le_ne_top (show (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n) ≠ ∞ by simp) ?_
      exact ENNReal.tsum_le_tsum fun k ↦ hEN k s
    have hae := ae_lt_top' (AEMeasurable.tsum fun k ↦ aemeasurable_const.min (hRm k s (N k s))) hsum
    filter_upwards [hae] with ω hω t
    have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
    have h1 : Tendsto (fun k ↦ ‖Y (N k s) s t ω - I s t ω‖ₑ) atTop (𝓝 0) := by
      refine tendsto_zero_of_min_one (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (.of_forall fun _ ↦ zero_le) ?_)
      filter_upwards [eventually_ge_atTop ⌈t⌉₊] with k hk
      have htk : t ≤ k := (Nat.le_ceil t).trans (by exact_mod_cast hk)
      exact min_le_min le_rfl (le_iSup₂_of_le (f := fun (u : ℝ≥0) (_ : u ≤ k) ↦ ‖Y (N k s) s u ω - I s u ω‖ₑ)
        t htk le_rfl)
    have h2 : Tendsto (fun k ↦ Y (N k s) s t ω) atTop (𝓝 (I s t ω)) := by
      rw [tendsto_iff_edist_tendsto_0]
      simpa only [edist_eq_enorm_sub] using h1
    exact h2.limsup_eq

end Selection

/-! ### Dyadic sampling of a continuous process with a parameter -/

section Sampling

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {𝓕 : Filtration ℝ≥0 m}

/-- The `j`-th time `j / 2^k` of the `k`-th dyadic sampling grid. -/
private noncomputable def gridTime (k j : ℕ) : ℝ≥0 :=
  (j : ℝ≥0) / 2 ^ k

private lemma gridTime_mono (k : ℕ) : Monotone (gridTime k) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)

private lemma gridTime_mul_pow (k : ℕ) : gridTime k (k * 2 ^ k) = k := by
  rw [gridTime, div_eq_iff (by positivity)]
  norm_cast

/-- The left-continuous dyadic sampling of a process, as a step process. -/
private noncomputable def sampledStep (W : ℝ≥0 → Ω → ℝ) (hW : Adapted 𝓕 W) (k : ℕ) : StepProcess 𝓕 where
  length := k * 2 ^ k
  time i _ := (gridTime k i : WithTop ℝ≥0)
  coeff j := W (gridTime k j)
  isStoppingTime i := isStoppingTime_const 𝓕 (gridTime k i)
  mono ω i j hij := by
    exact WithTop.coe_le_coe.2 (gridTime_mono k (show (i : ℕ) ≤ j from hij))
  measurable_coeff j := by
    change Measurable[(isStoppingTime_const 𝓕 (gridTime k j)).ambientSpace]
      (W (gridTime k j))
    rw [ambientSpace_isStoppingTime_const]
    exact hW _

private noncomputable def sampledIndex (k : ℕ) (t : ℝ≥0) : ℕ :=
  ⌈t * 2 ^ k⌉₊ - 1

private lemma sampledIndex_spec {k : ℕ} {t : ℝ≥0} (ht : 0 < t) :
    gridTime k (sampledIndex k t) < t ∧ t ≤ gridTime k (sampledIndex k t + 1) := by
  have hx : 0 < t * 2 ^ k := mul_pos ht (by positivity)
  have hceil : 0 < ⌈t * 2 ^ k⌉₊ := Nat.one_le_ceil_iff.mpr hx
  have hj : sampledIndex k t + 1 = ⌈t * 2 ^ k⌉₊ := by
    dsimp [sampledIndex]
    omega
  have hjcast : ((sampledIndex k t : ℕ) : ℝ≥0) + 1 = ⌈t * 2 ^ k⌉₊ := by exact_mod_cast hj
  constructor
  · rw [gridTime, div_lt_iff₀ (by positivity)]
    have h := Nat.ceil_lt_add_one (a := t * 2 ^ k) (by positivity)
    rw [← hjcast] at h
    exact add_lt_add_iff_right 1 |>.mp h
  · rw [gridTime, le_div_iff₀ (by positivity), Nat.cast_add, Nat.cast_one, hjcast]
    exact Nat.le_ceil _

private lemma sampledStep_toProcess_of_pos_of_le {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W)
    {k : ℕ} {t : ℝ≥0} (ht : 0 < t) (htk : t ≤ k) (ω : Ω) :
    (sampledStep W hW k).toProcess t ω = W (gridTime k (sampledIndex k t)) ω := by
  classical
  obtain ⟨hleft, hright⟩ := sampledIndex_spec (k := k) ht
  have hidx : sampledIndex k t < k * 2 ^ k := by
    by_contra hcon
    have h := gridTime_mono k (not_lt.1 hcon)
    rw [gridTime_mul_pow] at h
    exact absurd (htk.trans h) (not_le.2 hleft)
  let j : Fin (k * 2 ^ k) := ⟨sampledIndex k t, hidx⟩
  change (sampledStep W hW k).toProcess t ω = W (gridTime k j) ω
  rw [StepProcess.toProcess]
  simp only [sampledStep]
  rw [Finset.sum_eq_single j]
  · rw [Set.indicator_of_mem]
    exact ⟨WithTop.coe_lt_coe.2 hleft, WithTop.coe_le_coe.2 hright⟩
  · intro i _ hij
    apply Set.indicator_of_notMem
    rintro ⟨hli, hri⟩
    have hli' : gridTime k i < t := WithTop.coe_lt_coe.1 hli
    have hri' : t ≤ gridTime k (i + 1) := WithTop.coe_le_coe.1 hri
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact absurd (hri'.trans (gridTime_mono k (show (i : ℕ) + 1 ≤ sampledIndex k t from h))) (not_le.2 hleft)
    · exact absurd (hright.trans (gridTime_mono k (show sampledIndex k t + 1 ≤ (i : ℕ) from h))) (not_le.2 hli')
  · intro hjmem
    exact (hjmem (Finset.mem_univ j)).elim

private lemma sampledStep_toProcess_eq_zero {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W)
    {k : ℕ} {t : ℝ≥0} (ht : t = 0 ∨ k < t) (ω : Ω) :
    (sampledStep W hW k).toProcess t ω = 0 := by
  classical
  rw [StepProcess.toProcess]
  apply Finset.sum_eq_zero
  intro j _
  apply Set.indicator_of_notMem
  rintro ⟨hl, hr⟩
  have hl' : gridTime k j < t := WithTop.coe_lt_coe.1 hl
  have hr' : t ≤ gridTime k (j + 1) := WithTop.coe_le_coe.1 hr
  rcases ht with rfl | hkt
  · exact absurd hl' (not_lt.2 zero_le)
  · have hjlt : (j : ℕ) + 1 ≤ k * 2 ^ k := j.isLt
    have h := gridTime_mono k hjlt
    rw [gridTime_mul_pow] at h
    exact absurd (hr'.trans h) (not_le.2 hkt)

private lemma abs_sampledStep_toProcess_le {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W)
    {C : ℝ} (hbound : ∀ t ω, |W t ω| ≤ C) (k : ℕ) (t : ℝ≥0) (ω : Ω) :
    |(sampledStep W hW k).toProcess t ω| ≤ C := by
  have hC : 0 ≤ C := (abs_nonneg (W 0 ω)).trans (hbound _ _)
  by_cases ht0 : t = 0
  · rw [sampledStep_toProcess_eq_zero hW (Or.inl ht0), abs_zero]
    exact hC
  by_cases htk : t ≤ k
  · rw [sampledStep_toProcess_of_pos_of_le hW (pos_iff_ne_zero.2 ht0) htk]
    exact hbound _ _
  · rw [sampledStep_toProcess_eq_zero hW (Or.inr (lt_of_not_ge htk)), abs_zero]
    exact hC

private lemma tendsto_gridTime_sampledIndex {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun k ↦ gridTime k (sampledIndex k t)) atTop (𝓝 t) := by
  have hzero : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ≥0) ^ k) atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hleftlim : Tendsto (fun k : ℕ ↦ t - (2⁻¹ : ℝ≥0) ^ k) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.sub hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hleftlim tendsto_const_nhds (fun k ↦ ?_)
    fun k ↦ (sampledIndex_spec ht).1.le
  have h := (sampledIndex_spec (k := k) ht).2
  rw [gridTime, Nat.cast_add, Nat.cast_one, add_div, one_div, ← inv_pow] at h
  exact tsub_le_iff_right.2 h

/-- The dyadic samplings of a continuous process, `0` at time `0`, converge to it at every time. -/
private lemma tendsto_sampledStep {W : ℝ≥0 → Ω → ℝ} (hW : Adapted 𝓕 W) {ω : Ω}
    (hcont : Continuous fun t ↦ W t ω) (h0 : W 0 ω = 0) (t : ℝ≥0) :
    Tendsto (fun k ↦ (sampledStep W hW k).toProcess t ω) atTop (𝓝 (W t ω)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [sampledStep_toProcess_eq_zero hW (Or.inl rfl), h0]
    exact tendsto_const_nhds
  · have ht' : 0 < t := pos_iff_ne_zero.2 ht
    refine ((hcont.tendsto t).comp (tendsto_gridTime_sampledIndex ht')).congr' ?_
    filter_upwards [eventually_ge_atTop ⌈t⌉₊] with k hk
    have htk : t ≤ k := (Nat.le_ceil t).trans (by exact_mod_cast hk)
    exact (sampledStep_toProcess_of_pos_of_le hW ht' htk ω).symm

/-- The elementary integral of the dyadic sampling of a process with a parameter. -/
private noncomputable def sampledIntegral (U : S → ℝ≥0 → Ω → ℝ) (X : ℝ≥0 → Ω → ℝ) (k : ℕ) (s : S) (t : ℝ≥0) (ω : Ω) :
    ℝ :=
  ∑ j : Fin (k * 2 ^ k), U s (gridTime k j) ω * (X (min t (gridTime k (j + 1))) ω - X (min t (gridTime k j)) ω)

omit [MeasurableSpace S] in
private lemma sampledStep_integral {U : S → ℝ≥0 → Ω → ℝ} {s : S} (hU : Adapted 𝓕 (U s)) (X : ℝ≥0 → Ω → ℝ) (k : ℕ) :
    (sampledStep (U s) hU k).integral X = sampledIntegral U X k s := by
  have h (c t : ℝ≥0) (ω : Ω) : stoppedProcess X (fun _ ↦ (c : WithTop ℝ≥0)) t ω = X (min t c) ω := by
    simp only [stoppedProcess, untopA_min_coe]
  funext t ω
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact congrArg₂ (fun a b ↦ U s (gridTime k j) ω * (a - b)) (h _ t ω) (h _ t ω)

private lemma isParamProgressive_sampledIntegral {U : S → ℝ≥0 → Ω → ℝ} (hU : IsParamProgressive 𝓕 U)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hXc : ∀ ω, Continuous fun t ↦ X t ω) (k : ℕ) :
    IsParamProgressive 𝓕 (sampledIntegral U X k) := by
  have hle (r t : ℝ≥0) (h : r ≤ t) : (inferInstance : MeasurableSpace S).prod (𝓕 r) ≤
      (inferInstance : MeasurableSpace S).prod (𝓕 t) := by
    rw [MeasurableSpace.prod, MeasurableSpace.prod]
    exact sup_le_sup_left (MeasurableSpace.comap_mono (𝓕.mono h)) _
  refine isParamProgressive_of_continuous (fun s ω ↦ ?_) fun t ↦ ?_
  · refine continuous_finsetSum _ fun j _ ↦ continuous_const.mul (Continuous.sub ?_ ?_)
    · exact (hXc ω).comp (continuous_id.min continuous_const)
    · exact (hXc ω).comp (continuous_id.min continuous_const)
  · refine Finset.measurable_sum _ fun j _ ↦ ?_
    by_cases hj : gridTime k j ≤ t
    · have hXm (c : ℝ≥0) : Measurable[(inferInstance : MeasurableSpace S).prod (𝓕 t)]
          fun p : S × Ω ↦ X (min t c) p.2 :=
        ((hX (min t c)).mono (𝓕.mono (min_le_left _ _)) le_rfl).comp measurable_snd
      exact ((IsParamProgressive.measurable_apply hU (gridTime k j)).mono (hle _ _ hj) le_rfl).mul
        ((hXm _).sub (hXm _))
    · have h1 : t ≤ gridTime k j := (not_le.1 hj).le
      have h2 : t ≤ gridTime k (j + 1) := h1.trans (gridTime_mono k (Nat.le_succ _))
      simp only [min_eq_left h1, min_eq_left h2, sub_self, mul_zero]
      exact measurable_const

end Sampling

/-! ### Integrals of processes with a parameter -/

section Integral

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}

/-- There is a progressive version of the integrals `V s · X`. -/
private def HasParamIntegral (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (V : S → ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ Y : S → ℝ≥0 → Ω → ℝ, IsParamProgressive 𝓕 Y ∧ ∀ s, IsSemimartingaleIntegral 𝓕 P X (V s) (Y s)

private lemma adapted_and_continuous_of_integral (h𝓕 : 𝓕.IsCompleteFor P) {X V Y : ℝ≥0 → Ω → ℝ}
    (h : IsSemimartingaleIntegral 𝓕 P X V Y) : Adapted 𝓕 Y ∧ ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω := by
  obtain ⟨M, A, hd⟩ := (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 h).2
  refine ⟨hd.adapted, ?_⟩
  filter_upwards [hd.isContinuousLocalMartingale.continuous, hd.continuous_variation, hd.indistinguishable] with
    ω h1 h2 h3
  exact (h1.add h2).congr fun t ↦ (h3 t).symm

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- The existence of a progressive version of the integrals is preserved by the limits of integrands
for which the integrals converge, for every `s`, uniformly on compacts in probability. -/
private lemma HasParamIntegral.of_tendsto (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} {V : S → ℝ≥0 → Ω → ℝ}
    {U : ℕ → S → ℝ≥0 → Ω → ℝ} (hU : ∀ n, HasParamIntegral 𝓕 P X (U n))
    (hV : ∀ s, IsSemimartingaleIntegrand 𝓕 P X (V s))
    (h : ∀ (s : S) (Y : ℝ≥0 → Ω → ℝ) (Z : ℕ → ℝ≥0 → Ω → ℝ), IsSemimartingaleIntegral 𝓕 P X (V s) Y →
      (∀ n, IsSemimartingaleIntegral 𝓕 P X (U n s) (Z n)) →
        ∀ t : ℝ≥0, TendstoInMeasure P (fun n ↦ runningSup (fun r ω ↦ Z n r ω - Y r ω) t) atTop (fun _ ↦ 0)) :
    HasParamIntegral 𝓕 P X V := by
  choose Y hY hYI using hU
  choose I hI using fun s ↦ (exists_isSemimartingaleIntegral h𝓕).2 ((exists_isSemimartingaleIntegral h𝓕).1 (hV s))
  obtain ⟨Z, hZ, hZI⟩ := exists_isParamProgressive_of_tendsto (P := P) (I := I) hY
    (fun n s ↦ (adapted_and_continuous_of_integral h𝓕 (hYI n s)).2)
    (fun s t ↦ (((adapted_and_continuous_of_integral h𝓕 (hI s)).1 t).mono (𝓕.le t) le_rfl).aemeasurable)
    (fun s ↦ (adapted_and_continuous_of_integral h𝓕 (hI s)).2)
    (fun s k ↦ h s (I s) (fun n ↦ Y n s) (hI s) (fun n ↦ hYI n s) k)
  exact ⟨Z, hZ, fun s ↦ IsSemimartingaleIntegral.congr h𝓕 (hI s) (Indistinguishable.refl P X) (hZI s).symm⟩

/-- First step: bounded integrands with continuous paths, `0` at time `0`. -/
private lemma hasParamIntegral_of_continuous (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) {U : S → ℝ≥0 → Ω → ℝ} (hU : IsParamProgressive 𝓕 U)
    (hUc : ∀ s ω, Continuous fun t ↦ U s t ω) (hU0 : ∀ s ω, U s 0 ω = 0) {C : ℝ} (hC : ∀ s t ω, |U s t ω| ≤ C) :
    HasParamIntegral 𝓕 P X U := by
  obtain ⟨M, A, hXd⟩ := id hX
  have hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
    filter_upwards [hXd.isContinuousLocalMartingale.continuous, hXd.continuous_variation, hXd.indistinguishable] with
      ω h1 h2 h3
    exact (h1.add h2).congr fun t ↦ (h3 t).symm
  obtain ⟨X', hX'ad, hX'c, hXX'⟩ := exists_continuous_indistinguishable h𝓕 hXd.adapted.stronglyAdapted hXc
  have hX' : IsContinuousSemimartingale 𝓕 P X' := ⟨M, A, IsContinuousSemimartingaleDecomposition.congr h𝓕 hXd hXX'
    (Indistinguishable.refl P M) (Indistinguishable.refl P A)⟩
  have hUp (s : S) := IsParamProgressive.isStronglyProgressive hU s
  have hUad (s : S) : Adapted 𝓕 (U s) := fun t ↦
    (IsParamProgressive.measurable_apply hU t).comp measurable_prodMk_left
  have hCi : IsSemimartingaleIntegrand 𝓕 P X fun _ _ ↦ C :=
    isSemimartingaleIntegrand_of_bounded h𝓕 hX (isStronglyProgressive_const 𝓕 C)
      (.of_forall fun _ _ ↦ ⟨|C|, fun _ _ ↦ le_rfl⟩)
  have key (s : S) := tendstoInMeasure_runningSup_integral h𝓕 hCi (hUp s)
    (W := fun k ↦ (sampledStep (U s) (hUad s) k).toProcess)
    (fun k ↦ (stepProcess_isStronglyPredictable_and_zero _).1.isStronglyProgressive)
    (.of_forall fun ω t ↦ tendsto_sampledStep (hUad s) (hUc s ω) (hU0 s ω) t)
    (.of_forall fun ω k t ↦ abs_sampledStep_toProcess_le (hUad s) (hC s) k t ω)
  refine HasParamIntegral.of_tendsto h𝓕 (U := fun k s ↦ (sampledStep (U s) (hUad s) k).toProcess) (fun k ↦ ?_)
    (fun s ↦ (key s).1) fun s Y Z hY hZ t ↦ (key s).2.2 Y Z hY hZ t
  refine ⟨sampledIntegral U X' k, isParamProgressive_sampledIntegral hU hX'ad.adapted hX'c k, fun s ↦ ?_⟩
  rw [← sampledStep_integral (hUad s)]
  exact IsSemimartingaleIntegral.congr h𝓕 (isSemimartingaleIntegral_stepProcess h𝓕 hX' _).2 hXX'.symm
    (Indistinguishable.refl P _)

end Integral

/-! ### Exponential smoothing with a parameter -/

section Smoothing

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {𝓕 : Filtration ℝ≥0 m}

/-- The filtration `𝓢 ⊗ 𝓕 t` on `S × Ω`. -/
private def prodFiltration (S : Type*) [MeasurableSpace S] (𝓕 : Filtration ℝ≥0 m) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (S × Ω)) where
  seq t := (inferInstance : MeasurableSpace S).prod (𝓕 t)
  mono' r t h := by
    change (inferInstance : MeasurableSpace S).prod (𝓕 r) ≤ (inferInstance : MeasurableSpace S).prod (𝓕 t)
    rw [MeasurableSpace.prod, MeasurableSpace.prod]
    exact sup_le_sup_left (MeasurableSpace.comap_mono (𝓕.mono h)) _
  le' t := prod_filtration_le t

/-- Every filtration is complete for the counting measure: only the empty set is a null set. -/
private lemma isCompleteFor_count {α : Type*} {mα : MeasurableSpace α} (𝓖 : Filtration ℝ≥0 mα) :
    𝓖.IsCompleteFor (Measure.count : Measure α) := by
  refine ⟨⟨fun A hA ↦ ?_⟩, fun t A hA ↦ ?_⟩
  · rw [Measure.count_eq_zero_iff.1 hA]
    exact MeasurableSet.empty
  · rw [Measure.count_eq_zero_iff.1 hA]
    exact @MeasurableSet.empty α (𝓖 t)

/-- The exponential smoothing of a bounded progressive process with a parameter, along an adapted
continuous nondecreasing process, is measurable for `𝓢 ⊗ 𝓕 t` at every time `t`. The adaptedness of
Stieltjes integrals is used for the filtration `𝓢 ⊗ 𝓕 t` on `S × Ω`, with the counting measure, for
which this filtration is complete. -/
private lemma measurable_expSmoothing_param {B : ℝ≥0 → Ω → ℝ} (hB : Adapted 𝓕 B)
    (hBm : ∀ ω, Monotone fun t ↦ B t ω) (hBc : ∀ ω, Continuous fun t ↦ B t ω) {V : S → ℝ≥0 → Ω → ℝ}
    (hV : IsParamProgressive 𝓕 V) {C : ℝ} (hC : ∀ s t ω, |V s t ω| ≤ C) (n : ℝ) (t : ℝ≥0) :
    Measurable[(inferInstance : MeasurableSpace S).prod (𝓕 t)]
      fun p : S × Ω ↦ expSmoothing (fun r ↦ B r p.2) n (fun r ↦ V p.1 r p.2) t := by
  let 𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (S × Ω)) := prodFiltration S 𝓕
  have h𝓖 : 𝓖.IsCompleteFor Measure.count := isCompleteFor_count 𝓖
  let B' : ℝ≥0 → S × Ω → ℝ := fun r p ↦ B r p.2
  let V' : ℝ≥0 → S × Ω → ℝ := fun r p ↦ V p.1 r p.2
  have hB' : Adapted 𝓖 B' := fun r ↦ (hB r).comp measurable_snd
  have hB'p : IsStronglyProgressive 𝓖 B' :=
    hB'.stronglyAdapted.isStronglyProgressive_of_continuous fun p ↦ hBc p.2
  have hV' : IsStronglyProgressive 𝓖 V' := by
    intro r
    have he : Measurable[(Subtype.instMeasurableSpace : MeasurableSpace (Set.Iic r)).prod
        ((inferInstance : MeasurableSpace S).prod (𝓕 r)),
        (inferInstance : MeasurableSpace (S × Set.Iic r)).prod (𝓕 r)]
        fun q : Set.Iic r × (S × Ω) ↦ ((q.2.1, q.1), q.2.2) := by
      refine Measurable.prodMk (Measurable.prodMk ?_ measurable_fst) ?_
      · exact measurable_fst.comp measurable_snd
      · exact measurable_snd.comp measurable_snd
    exact ((hV r).comp he).stronglyMeasurable
  have hspec (p : S × Ω) := (pathIntegral_spec (locallyBoundedVariationOn_of_monotone (hBm p.2))
    (hBc p.2).isRightContinuous).2.2.2 (hBm p.2)
  have hI : IsVariationIntegrand 𝓖 Measure.count B' fun r p ↦ Real.exp (n * B' r p) * V' r p := by
    refine ⟨fun r ↦ (Real.continuous_exp.comp_stronglyMeasurable ((hB'p r).const_mul n)).mul (hV' r),
      .of_forall fun p r ↦ ?_⟩
    have hcont : Continuous fun u ↦ Real.exp (n * B u p.2) := by
      have := hBc p.2
      fun_prop
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := r)).exists_bound_of_continuousOn hcont.continuousOn
    calc ∫⁻ u in Set.Ioc 0 r, ‖Real.exp (n * B' u p) * V' u p‖ₑ ∂pathVariationMeasure (fun u ↦ B' u p)
        ≤ ∫⁻ _ in Set.Ioc 0 r, ENNReal.ofReal (K * C) ∂pathVariationMeasure (fun u ↦ B' u p) := by
          refine setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_
          rw [Real.enorm_eq_ofReal_abs, abs_mul]
          have h1 : |Real.exp (n * B' u p)| ≤ K := hK u ⟨zero_le, hu.2⟩
          exact ENNReal.ofReal_le_ofReal (mul_le_mul h1 (hC p.1 u p.2) (abs_nonneg _) ((abs_nonneg _).trans h1))
      _ < ∞ := by
          rw [setLIntegral_const, show pathVariationMeasure (fun u ↦ B' u p) = pathMeasure (fun u ↦ B u p.2) from
            (hspec p).1]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (pathMeasure_lt_top (hBm p.2) (hBc p.2).isRightContinuous r)
  have h1 : Measurable[(inferInstance : MeasurableSpace S).prod (𝓕 t)]
      (finiteVariationIntegral (fun r p ↦ Real.exp (n * B' r p) * V' r p) B' t) :=
    (finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation h𝓖 hB' (.of_forall fun p ↦ hBc p.2)
      (.of_forall fun p ↦ locallyBoundedVariationOn_of_monotone (hBm p.2)) hI).1 t
  have h2 : (fun p : S × Ω ↦ expSmoothing (fun r ↦ B r p.2) n (fun r ↦ V p.1 r p.2) t) =
      fun p ↦ n * Real.exp (-(n * B t p.2)) *
        finiteVariationIntegral (fun r p ↦ Real.exp (n * B' r p) * V' r p) B' t p := by
    funext p
    rw [expSmoothing, finiteVariationIntegral]
    exact congrArg _ ((hspec p).2 _ t).symm
  have h3 : Measurable fun x : ℝ ↦ n * Real.exp (-(n * x)) := by fun_prop
  have h4 : Measurable[(inferInstance : MeasurableSpace S).prod (𝓕 t)] fun p : S × Ω ↦ B t p.2 := hB' t
  rw [h2]
  exact (h3.comp h4).mul h1

end Smoothing

/-! ### Bounded integrands, and the general case -/

section Main

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}
  [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- Second step: bounded progressive integrands. They are smoothed along the clock
`[M]_t + |A|_t + t`. -/
private lemma hasParamIntegral_of_bounded (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) {V : S → ℝ≥0 → Ω → ℝ} (hV : IsParamProgressive 𝓕 V) {C : ℝ} (h0 : 0 ≤ C)
    (hC : ∀ s t ω, |V s t ω| ≤ C) : HasParamIntegral 𝓕 P X V := by
  obtain ⟨M, A, hXd⟩ := id hX
  have hM := hXd.isContinuousLocalMartingale
  obtain ⟨-, Q, hQ, hQi, hQc⟩ := isCovariation_self_monotone h𝓕 hM
  have hQQ : ∀ᵐ ω ∂P, ∀ t, covariation 𝓕 P M M t ω = Q t ω :=
    isCovariation_unique h𝓕 hM hM (isCovariation_covariation h𝓕 hM hM).1 hQ
  obtain ⟨A', hA'ad, hA'reg, hAA'⟩ := exists_continuous_indistinguishable_of_ae h𝓕 hXd.adapted_variation.stronglyAdapted
    hXd.continuous_variation (p := fun x ↦ LocallyBoundedVariationOn x Set.univ)
    (locallyBoundedVariationOn_of_monotone monotone_const) hXd.hasLocallyFiniteVariation
  let R : ℝ≥0 → Ω → ℝ := fun t ω ↦ pathVariation (fun s ↦ A' s ω) t
  have hRad : Adapted 𝓕 R := adapted_pathVariation hA'ad.adapted fun ω ↦ (hA'reg ω).1.isRightContinuous
  have hRm (ω : Ω) : Monotone fun t ↦ R t ω := monotone_pathVariation (hA'reg ω).2
  have hRc (ω : Ω) : Continuous fun t ↦ R t ω := continuous_pathVariation (hA'reg ω).2 (hA'reg ω).1
  let B : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q t ω + (R t ω + (t : ℝ))
  have hidm : Monotone fun t : ℝ≥0 ↦ (t : ℝ) := fun _ _ h ↦ h
  have hBs (ω : Ω) : StrictMono fun t ↦ B t ω := fun r t hrt ↦
    add_lt_add_of_le_of_lt (hQi.mono ω hrt.le) (add_lt_add_of_le_of_lt (hRm ω hrt.le) (NNReal.coe_lt_coe.2 hrt))
  have hRc' (ω : Ω) : Continuous fun t : ℝ≥0 ↦ R t ω + (t : ℝ) := (hRc ω).add NNReal.continuous_coe
  have hBc (ω : Ω) : Continuous fun t ↦ B t ω := (hQc ω).add (hRc' ω)
  have hBad : Adapted 𝓕 B := fun t ↦ (hQi.adapted t).add ((hRad t).add_const _)
  have hμ (ω : Ω) : pathMeasure (fun t ↦ B t ω) = (pathMeasure fun t ↦ Q t ω) +
      ((pathMeasure fun t ↦ R t ω) + pathMeasure fun t : ℝ≥0 ↦ (t : ℝ)) := by
    rw [← pathMeasure_add (hRm ω) (hRc ω).isRightContinuous hidm NNReal.continuous_coe.isRightContinuous]
    exact pathMeasure_add (hQi.mono ω) (hQc ω).isRightContinuous ((hRm ω).add hidm) (hRc' ω).isRightContinuous
  have hVp (s : S) := IsParamProgressive.isStronglyProgressive hV s
  have hVm (s : S) (ω : Ω) : Measurable fun t ↦ V s t ω :=
    (IsStronglyProgressive.measurable_uncurry (hVp s)).comp measurable_prodMk_right
  have hint (s : S) (ω : Ω) (t : ℝ≥0) : IntegrableOn (fun r ↦ V s r ω) (Set.Ioc 0 t) (pathMeasure fun r ↦ B r ω) :=
    IntegrableOn.of_bound (pathMeasure_lt_top (hBs ω).monotone (hBc ω).isRightContinuous t)
      (hVm s ω).aestronglyMeasurable C (.of_forall fun r ↦ hC s r ω)
  let U : ℕ → S → ℝ≥0 → Ω → ℝ := fun n s t ω ↦ expSmoothing (fun r ↦ B r ω) (n + 1) (fun r ↦ V s r ω) t
  have hUc (n : ℕ) (s : S) (ω : Ω) : Continuous fun t ↦ U n s t ω :=
    continuous_expSmoothing (hBs ω).monotone (hBc ω) _ (hint s ω)
  have hUp (n : ℕ) : IsParamProgressive 𝓕 (U n) := isParamProgressive_of_continuous (hUc n) fun t ↦
    measurable_expSmoothing_param hBad (fun ω ↦ (hBs ω).monotone) hBc hV hC _ t
  have hUb (n : ℕ) (s : S) (t : ℝ≥0) (ω : Ω) : |U n s t ω| ≤ C :=
    abs_expSmoothing_le (hBs ω).monotone (hBc ω) (by positivity) h0 fun r _ ↦ hC s r ω
  have hU0 (n : ℕ) (s : S) (ω : Ω) : U n s 0 ω = 0 := by simp [U, expSmoothing]
  have hUsp (n : ℕ) (s : S) := IsParamProgressive.isStronglyProgressive (hUp n) s
  have hVmem (s : S) : IsSemimartingaleIntegrand 𝓕 P X (V s) :=
    isSemimartingaleIntegrand_of_bounded h𝓕 hX (hVp s) (.of_forall fun ω _ ↦ ⟨C, fun r _ ↦ hC s r ω⟩)
  have hUmem (n : ℕ) (s : S) : IsSemimartingaleIntegrand 𝓕 P X (U n s) :=
    isSemimartingaleIntegrand_of_bounded h𝓕 hX (hUsp n s) (.of_forall fun ω _ ↦ ⟨C, fun r _ ↦ hUb n s r ω⟩)
  refine HasParamIntegral.of_tendsto h𝓕 (U := U)
    (fun n ↦ hasParamIntegral_of_continuous h𝓕 hX (hUp n) (hUc n) (hU0 n) (hUb n)) hVmem fun s Y Z hY hZ t ↦ ?_
  -- The errors for the clock tend to `0` for every `ω`, and they dominate the two errors for `X`.
  have hlim (c : ℝ≥0∞) (hc : c ≠ ∞) (ω : Ω) : Tendsto (fun n ↦ c *
      ∫⁻ r in Set.Ioc 0 t, ‖U n s r ω - V s r ω‖ₑ ∂pathMeasure fun r ↦ B r ω) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := c)
      (tendsto_lintegral_expSmoothing_sub (hBs ω) (hBc ω) (hint s ω t)) (Or.inr hc)
    rwa [mul_zero] at h
  have hQB (ω : Ω) : (pathMeasure fun t ↦ Q t ω) ≤ pathMeasure fun t ↦ B t ω := by
    rw [hμ ω]
    exact Measure.le_add_right le_rfl
  have hRB (ω : Ω) : (pathMeasure fun t ↦ R t ω) ≤ pathMeasure fun t ↦ B t ω := by
    rw [hμ ω]
    exact Measure.le_add_left (Measure.le_add_right le_rfl)
  have hD (n : ℕ) (r : ℝ≥0) (ω : Ω) :
      ‖U n s r ω - V s r ω‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * C) * ‖U n s r ω - V s r ω‖ₑ := by
    rw [sq]
    refine mul_le_mul_left ?_ _
    rw [Real.enorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal ((abs_sub _ _).trans ?_)
    linarith [hUb n s r ω, hC s r ω]
  have hdiff (n : ℕ) : IsStronglyProgressive 𝓕 fun r ω ↦ U n s r ω - V s r ω := fun i ↦ (hUsp n s i).sub (hVp s i)
  refine tendstoInMeasure_runningSup_integral_of_error h𝓕 hXd (hVmem s) (fun n ↦ hUmem n s) hY hZ t ?_ ?_
  · have hcongr : ∀ᵐ ω ∂P, ∀ n, increasingIntegral (fun r ω ↦ ‖U n s r ω - V s r ω‖ₑ ^ 2) Q t ω =
        increasingIntegral (fun r ω ↦ ‖U n s r ω - V s r ω‖ₑ ^ 2) (covariation 𝓕 P M M) t ω := by
      filter_upwards [hQQ] with ω hω n
      simp only [increasingIntegral, hω]
    refine tendstoInMeasure_zero_of_ae (fun n ↦ ?_) ?_
    · have h : Measurable[𝓕 t] fun ω ↦ increasingIntegral (fun r ω ↦ ‖U n s r ω - V s r ω‖ₑ ^ 2) Q t ω :=
        (adapted_increasingIntegral_and_continuous_of_lt_top h𝓕 hQi.adapted (.of_forall hQi.mono) (.of_forall hQc)
          (V := fun r ω ↦ ‖U n s r ω - V s r ω‖ₑ ^ 2)
          fun i ↦ ((measurable_enorm.pow_const 2).comp (hdiff n i).measurable).stronglyMeasurable).1 t
      refine (h.mono (𝓕.le t) le_rfl).aemeasurable.congr ?_
      filter_upwards [hcongr] with ω hω using hω n
    · filter_upwards [hcongr] with ω hω
      simp only [← hω]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hlim (ENNReal.ofReal (2 * C)) ENNReal.ofReal_ne_top ω) (fun _ ↦ zero_le) fun n ↦ ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono' (Measure.restrict_mono le_rfl (hQB ω)) fun r ↦ hD n r ω
  · have hcongr : ∀ᵐ ω ∂P, ∀ n, increasingIntegral (fun r ω ↦ ‖U n s r ω - V s r ω‖ₑ) R t ω =
        ∫⁻ r in Set.Ioc 0 t, ‖U n s r ω - V s r ω‖ₑ ∂pathVariationMeasure fun r ↦ A r ω := by
      filter_upwards [hAA'] with ω hω n
      simp only [hω]
      rfl
    refine tendstoInMeasure_zero_of_ae (fun n ↦ ?_) ?_
    · have h : Measurable[𝓕 t] fun ω ↦ increasingIntegral (fun r ω ↦ ‖U n s r ω - V s r ω‖ₑ) R t ω :=
        (adapted_increasingIntegral_and_continuous_of_lt_top h𝓕 hRad (.of_forall hRm) (.of_forall hRc)
          (V := fun r ω ↦ ‖U n s r ω - V s r ω‖ₑ)
          fun i ↦ (measurable_enorm.comp (hdiff n i).measurable).stronglyMeasurable).1 t
      refine (h.mono (𝓕.le t) le_rfl).aemeasurable.congr ?_
      filter_upwards [hcongr] with ω hω using hω n
    · filter_upwards [hcongr] with ω hω
      simp only [← hω]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim 1 ENNReal.one_ne_top ω)
        (fun _ ↦ zero_le) fun n ↦ ?_
      rw [one_mul]
      exact lintegral_mono' (Measure.restrict_mono le_rfl (hRB ω)) le_rfl

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma isSemimartingaleIntegrand_abs {X V : ℝ≥0 → Ω → ℝ} (h : IsSemimartingaleIntegrand 𝓕 P X V) :
    IsSemimartingaleIntegrand 𝓕 P X fun t ω ↦ |V t ω| := by
  obtain ⟨M, A, hX, hM, hA⟩ := h
  have hp : IsStronglyProgressive 𝓕 fun t ω ↦ |V t ω| := fun t ↦ (hM.isStronglyProgressive t).norm
  have he (x : ℝ) : ‖|x|‖ₑ = ‖x‖ₑ := by rw [Real.enorm_eq_ofReal_abs, abs_abs, ← Real.enorm_eq_ofReal_abs]
  refine ⟨M, A, hX, ⟨hp, ?_⟩, ⟨hp, ?_⟩⟩
  · simpa only [he] using hM.lt_top
  · simpa only [he] using hA.lt_top

/-- [kallenberg2021], Theorem 18.25 (Doléans, Stricker, Yor): let `S` be a measurable space, `X` a
continuous semi-martingale and `V` a progressive process on `S × ℝ₊` with `V s` in `L(X)` for every
`s`. Then there is a progressive process `Y` on `S × ℝ₊` such that, for every `s`, `Y s` is a
version of `V s · X`, continuous almost surely. The null sets may depend on `s`. -/
theorem exists_isParamProgressive_integral {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) {V : S → ℝ≥0 → Ω → ℝ} (hV : IsParamProgressive 𝓕 V)
    (hVX : ∀ s, IsSemimartingaleIntegrand 𝓕 P X (V s)) :
    ∃ Y : S → ℝ≥0 → Ω → ℝ, IsParamProgressive 𝓕 Y ∧
      ∀ s, (∀ᵐ ω ∂P, Continuous fun t ↦ Y s t ω) ∧ IsSemimartingaleIntegral 𝓕 P X (V s) (Y s) := by
  classical
  let U : ℕ → S → ℝ≥0 → Ω → ℝ := fun n s t ω ↦ if |V s t ω| ≤ n then V s t ω else 0
  have hU (n : ℕ) : IsParamProgressive 𝓕 (U n) := by
    intro t
    exact Measurable.ite (measurableSet_le (measurable_norm.comp (hV t)) measurable_const) (hV t) measurable_const
  have hUn (n : ℕ) (s : S) (t : ℝ≥0) (ω : Ω) : |U n s t ω| ≤ n := by
    simp only [U]
    split_ifs with h
    · exact h
    · simp
  have hUV (n : ℕ) (s : S) (t : ℝ≥0) (ω : Ω) : |U n s t ω| ≤ |V s t ω| := by
    simp only [U]
    split_ifs <;> simp
  have hlim (s : S) (t : ℝ≥0) (ω : Ω) : Tendsto (fun n ↦ U n s t ω) atTop (𝓝 (V s t ω)) := by
    obtain ⟨N, hN⟩ := exists_nat_ge |V s t ω|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : |V s t ω| ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
    simp only [U, ite_eq_left hle]
  have h : HasParamIntegral 𝓕 P X V := by
    refine HasParamIntegral.of_tendsto h𝓕 (U := U)
      (fun n ↦ hasParamIntegral_of_bounded h𝓕 hX (hU n) (Nat.cast_nonneg n) (hUn n)) hVX fun s Y Z hY hZ t ↦ ?_
    exact (tendstoInMeasure_runningSup_integral h𝓕 (isSemimartingaleIntegrand_abs (hVX s))
      (IsParamProgressive.isStronglyProgressive hV s) (fun n ↦ IsParamProgressive.isStronglyProgressive (hU n) s)
      (.of_forall fun ω t ↦ hlim s t ω) (.of_forall fun ω n t ↦ hUV n s t ω)).2.2 Y Z hY hZ t
  obtain ⟨Y, hY, hYI⟩ := h
  exact ⟨Y, hY, fun s ↦ ⟨(adapted_and_continuous_of_integral h𝓕 (hYI s)).2, hYI s⟩⟩

end Main

end Kallenberg.Internal.StochasticCalculus
