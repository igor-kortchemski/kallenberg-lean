/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Compensator.PredictableTimes
public import Mathlib.Probability.Distributions.Geometric
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.PathVariation

/-! # Two counterexamples to the lemma on accessible jumps

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.JumpDecomposition`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

/-! ### The first counterexample: an adaptedness failure -/

private noncomputable def uniformBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

/-- The measure on `Bool` giving mass `1/2` to each point is a probability measure. -/
private instance isProbabilityMeasure_uniformBool :
    IsProbabilityMeasure uniformBool := by
  constructor
  simpa [uniformBool] using ENNReal.inv_two_add_inv_two

private lemma uniformBool_eq_zero_iff (A : Set Bool) :
    uniformBool A = 0 ↔ A = ∅ := by
  constructor
  · intro h
    ext b
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hb
    have hle : uniformBool {b} ≤ uniformBool A :=
      measure_mono (Set.singleton_subset_iff.mpr hb)
    have hpos : uniformBool {b} ≠ 0 := by
      cases b <;> simp [uniformBool]
    rw [h] at hle
    exact hpos (le_antisymm hle zero_le)
  · rintro rfl
    simp

private lemma ae_uniformBool_iff {p : Bool → Prop} :
    (∀ᵐ ω ∂uniformBool, p ω) ↔ ∀ ω, p ω := by
  rw [ae_iff]
  constructor
  · intro h ω
    by_contra hω
    have hzero : uniformBool {ω : Bool | ¬p ω} = 0 := h
    have hempty := (uniformBool_eq_zero_iff _).mp hzero
    have : ω ∈ {ω : Bool | ¬p ω} := hω
    rw [hempty] at this
    exact this
  · intro h
    have : {ω : Bool | ¬p ω} = ∅ := by
      ext ω
      simp [h ω]
    rw [this]
    simp

private noncomputable def revealFiltration : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool) where
  seq t := if t < 2 then ⊥ else ⊤
  mono' := by
    intro s t hst
    dsimp
    by_cases hs : s < 2
    · by_cases ht : t < 2 <;> simp [hs, ht]
    · have ht : ¬ t < 2 := fun ht => hs (lt_of_le_of_lt hst ht)
      simp [hs, ht]
  le' := fun _ => le_top

private lemma revealFiltration_apply_of_lt {t : ℝ≥0} (ht : t < 2) :
    revealFiltration t = ⊥ := by
  dsimp [revealFiltration]
  rw [ite_eq_left ht]

private lemma revealFiltration_apply_of_le {t : ℝ≥0} (ht : 2 ≤ t) :
    revealFiltration t = ⊤ := by
  dsimp [revealFiltration]
  rw [ite_eq_right (not_lt.mpr ht)]

private lemma revealFiltration_isRightContinuous :
    revealFiltration.IsRightContinuous := by
  refine ⟨fun t => ?_⟩
  rw [Filtration.rightCont_eq]
  by_cases ht : t < 2
  · rw [revealFiltration_apply_of_lt ht]
    obtain ⟨u, htu, hu2⟩ := exists_between ht
    have hu : revealFiltration u = ⊥ := revealFiltration_apply_of_lt hu2
    calc (⨅ j, ⨅ (_ : j > t), revealFiltration j) ≤ revealFiltration u :=
          iInf_le_of_le u (iInf_le_of_le htu le_rfl)
      _ = ⊥ := hu
  · rw [revealFiltration_apply_of_le (not_lt.mp ht)]
    exact le_top

private lemma revealFiltration_isCompleteFor :
    revealFiltration.IsCompleteFor uniformBool := by
  refine ⟨?_, ?_⟩
  · exact Measure.isComplete_iff.mpr fun s _ => trivial
  · intro t A hA
    rw [uniformBool_eq_zero_iff] at hA
    rw [hA]
    exact @MeasurableSet.empty Bool (revealFiltration t)

private noncomputable def coinSign : Bool → ℝ := fun b => if b then 1 else -1

private noncomputable def jumpProc (t : ℝ≥0) (ω : Bool) : ℝ :=
  if (1 : ℝ≥0) ≤ t then coinSign ω else 0

private lemma leftLim_eq_of_eventuallyEq {α β : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [TopologicalSpace β] [T2Space β] {f g : α → β} {a : α}
    (hne : (𝓝[<] a).NeBot) (hfg : f =ᶠ[𝓝[<] a] g) {l : β}
    (hg : Tendsto g (𝓝[<] a) (𝓝 l)) :
    Function.leftLim f a = l := by
  have hf : Tendsto f (𝓝[<] a) (𝓝 l) := Tendsto.congr' hfg.symm hg
  exact leftLim_eq_of_tendsto (h := hne) hf

private lemma pathJump_step (c : ℝ) (s : ℝ≥0) :
    pathJump (fun t : ℝ≥0 => if (1 : ℝ≥0) ≤ t then c else 0) s =
      if s = 1 then c else 0 := by
  unfold pathJump
  change (if (1 : ℝ≥0) ≤ s then c else 0) - Function.leftLim (fun t : ℝ≥0 => if (1 : ℝ≥0) ≤ t then c else 0) s = if s = 1 then c else 0
  by_cases hs0 : s = 0
  · subst hs0
    have hleft : Function.leftLim (fun t : ℝ≥0 => if (1 : ℝ≥0) ≤ t then c else 0) 0 = 0 := by
      rw [leftLim_eq_of_isBot isBot_zero]
      simp
    simp [hleft]
  · have hs0' : 0 < s := lt_of_le_of_ne bot_le (Ne.symm hs0)
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0'⟩
    rcases lt_trichotomy s 1 with hs1 | hs1 | hs1
    · have hleft : Function.leftLim (fun t : ℝ≥0 => if (1 : ℝ≥0) ≤ t then c else 0) s = 0 := by
        refine leftLim_eq_of_eventuallyEq hne ?_ tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr1 : r < 1 := lt_trans hr hs1
        simp [not_le.mpr hr1]
      have hfs : (if (1 : ℝ≥0) ≤ s then c else 0) = 0 := by
        have hnot : ¬ (1 : ℝ≥0) ≤ s := not_le.mpr hs1
        simp [hnot]
      have hsnot : s ≠ 1 := ne_of_lt hs1
      rw [hfs, hleft, sub_zero, ite_eq_right hsnot]
    · subst hs1
      have hleft : Function.leftLim (fun t : ℝ≥0 => if (1 : ℝ≥0) ≤ t then c else 0) 1 = 0 := by
        refine leftLim_eq_of_eventuallyEq hne ?_ tendsto_const_nhds
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr1 : r < 1 := hr
        simp [not_le.mpr hr1]
      simp [hleft]
    · have hleft : Function.leftLim (fun t : ℝ≥0 => if (1 : ℝ≥0) ≤ t then c else 0) s = c := by
        refine leftLim_eq_of_eventuallyEq hne ?_ tendsto_const_nhds
        filter_upwards [Ioo_mem_nhdsLT hs1] with r hr
        have hr1 : (1 : ℝ≥0) ≤ r := le_of_lt hr.1
        simp [hr1]
      have hsnot : s ≠ 1 := ne_of_gt hs1
      have hfs : (if (1 : ℝ≥0) ≤ s then c else 0) = c := by
        have hle : (1 : ℝ≥0) ≤ s := le_of_lt hs1
        simp [hle]
      rw [hfs, hleft, sub_self, ite_eq_right hsnot]

private lemma sum_edist_step_le {c : ℝ} {t0 : ℝ≥0} (u : ℕ → ℝ≥0) (hu : Monotone u) (n : ℕ) :
    (∑ i ∈ Finset.range n, edist (if t0 ≤ u (i + 1) then c else 0) (if t0 ≤ u i then c else 0))
      ≤ edist c 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    by_cases h : t0 ≤ u n
    · have h' : t0 ≤ u (n + 1) := h.trans (hu (Nat.le_succ n))
      have hlast : edist (if t0 ≤ u (n + 1) then c else 0) (if t0 ≤ u n then c else 0) = 0 := by
        simp [h, h']
      rw [hlast, add_zero]
      exact ih
    · have hn : u n < t0 := lt_of_not_ge h
      by_cases h' : t0 ≤ u (n + 1)
      · have hprev : (∑ i ∈ Finset.range n,
            edist (if t0 ≤ u (i + 1) then c else 0) (if t0 ≤ u i then c else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hi' : i + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
          have hle : u (i + 1) ≤ u n := hu hi'
          have hlt : u (i + 1) < t0 := lt_of_le_of_lt hle hn
          have hlt' : u i < t0 := lt_of_le_of_lt (hu (Nat.le_succ i)) hlt
          simp [not_le.mpr hlt, not_le.mpr hlt']
        rw [hprev, zero_add]
        have hlast : edist (if t0 ≤ u (n + 1) then c else 0) (if t0 ≤ u n then c else 0) =
            edist c 0 := by
          simp [h, h']
        rw [hlast]
      · have h'' : u (n + 1) < t0 := lt_of_not_ge h'
        have hlast : edist (if t0 ≤ u (n + 1) then c else 0) (if t0 ≤ u n then c else 0) = 0 := by
          simp [h, not_le.mpr h'']
        rw [hlast, add_zero]
        exact ih

private lemma eVariationOn_step {c : ℝ} {t0 : ℝ≥0} (ht0 : 0 < t0) :
    eVariationOn (fun t : ℝ≥0 => if t0 ≤ t then c else 0) Set.univ = edist c 0 := by
  apply le_antisymm
  · unfold eVariationOn
    refine iSup_le ?_
    rintro ⟨n, u, hu, _⟩
    exact sum_edist_step_le u hu n
  · have hu : Monotone (fun i : ℕ => if i = 0 then (0 : ℝ≥0) else t0) := by
      intro i j hij
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact bot_le
      · have hj : j ≠ 0 := fun hj0 => hi (Nat.eq_zero_of_le_zero (hj0 ▸ hij))
        simp [hi, hj]
    have hus : ∀ i : ℕ, (if i = 0 then (0 : ℝ≥0) else t0) ∈ (Set.univ : Set ℝ≥0) := fun _ => trivial
    have h := eVariationOn.sum_le (f := fun t : ℝ≥0 => if t0 ≤ t then c else 0)
      (s := Set.univ) (n := 1) (u := fun i : ℕ => if i = 0 then (0 : ℝ≥0) else t0) hu hus
    have hnot : ¬ (t0 ≤ (0 : ℝ≥0)) := not_le.mpr ht0
    simpa [hnot] using h

private lemma tsum_pathJump_step (c : ℝ) (t : ℝ≥0) :
    (∑' s : Set.Iic t,
      pathJump (fun r : ℝ≥0 => if (1 : ℝ≥0) ≤ r then c else 0) (s : ℝ≥0)) =
      if (1 : ℝ≥0) ≤ t then c else 0 := by
  by_cases ht : (1 : ℝ≥0) ≤ t
  · rw [ite_eq_left ht]
    have hsingle : (∑' s : Set.Iic t,
        pathJump (fun r : ℝ≥0 => if (1 : ℝ≥0) ≤ r then c else 0) (s : ℝ≥0)) =
        pathJump (fun r : ℝ≥0 => if (1 : ℝ≥0) ≤ r then c else 0) 1 := by
      refine tsum_eq_single (⟨1, ht⟩ : Set.Iic t) ?_
      intro s hs
      have hne : (s : ℝ≥0) ≠ 1 := by
        intro hs1
        apply hs
        exact Subtype.ext hs1
      rw [pathJump_step]
      exact ite_eq_right hne
    rw [hsingle, pathJump_step]
    simp
  · rw [ite_eq_right ht]
    trans ∑' _ : Set.Iic t, (0 : ℝ)
    · refine tsum_congr fun s => ?_
      rw [pathJump_step]
      exact ite_eq_right fun (h : (s : ℝ≥0) = 1) => ht (h ▸ s.2)
    · simp

private lemma edist_sign_zero (b : Bool) : edist (coinSign b) 0 = 1 := by
  cases b <;> simp [coinSign]

private lemma eVariationOn_jumpProc (ω : Bool) :
    eVariationOn (fun t : ℝ≥0 => jumpProc t ω) Set.univ = 1 := by
  have h := eVariationOn_step (c := coinSign ω) (t0 := 1) (by norm_num)
  simpa [jumpProc, edist_sign_zero ω] using h

private lemma isCadlag_step (c : ℝ) :
    IsCadlag (fun t : ℝ≥0 => if (1 : ℝ≥0) ≤ t then c else 0) := by
  constructor
  · intro a
    rw [ContinuousWithinAt]
    by_cases ha : a < 1
    · have hmem : Set.Iio (1 : ℝ≥0) ∈ 𝓝[>] a :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds ha)
      have hfa : (if (1 : ℝ≥0) ≤ a then c else 0) = 0 := by
        simp [not_le.mpr ha]
      rw [hfa]
      exact tendsto_const_nhds.congr' (by
        filter_upwards [hmem] with r hr
        have hnot : ¬ (1 : ℝ≥0) ≤ r := not_le.mpr hr
        simp [hnot])
    · have hle : (1 : ℝ≥0) ≤ a := not_lt.mp ha
      have hfa : (if (1 : ℝ≥0) ≤ a then c else 0) = c := by simp [hle]
      rw [hfa]
      exact tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hle' : (1 : ℝ≥0) ≤ r := le_trans hle (le_of_lt hr)
        simp [hle'])
  · intro a
    by_cases ha0 : a = 0
    · subst ha0
      refine ⟨0, ?_⟩
      have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
        rw [nhdsLT_eq_bot_iff]
        exact Or.inl isBot_zero
      rw [hbot]
      exact tendsto_bot
    · have ha0' : 0 < a := lt_of_le_of_ne bot_le (Ne.symm ha0)
      by_cases ha1 : a ≤ 1
      · refine ⟨0, ?_⟩
        exact tendsto_const_nhds.congr' (by
          filter_upwards [self_mem_nhdsWithin] with r hr
          have hr1 : r < 1 := lt_of_lt_of_le hr ha1
          have hnot : ¬ (1 : ℝ≥0) ≤ r := not_le.mpr hr1
          simp [hnot])
      · have ha1' : 1 < a := not_le.mp ha1
        refine ⟨c, ?_⟩
        exact tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsLT ha1'] with r hr
          have hle : (1 : ℝ≥0) ≤ r := le_of_lt hr.1
          simp [hle])

private lemma revealFiltration_stoppingTime_eq_one
    {τ : Bool → WithTop ℝ≥0} (hτ : IsStoppingTime revealFiltration τ)
    {ω0 : Bool} (h0 : τ ω0 = 1) : ∀ ω, τ ω = 1 := by
  have hmeas1 : MeasurableSet[revealFiltration 1] {ω | τ ω ≤ (1 : WithTop ℝ≥0)} := hτ 1
  rw [revealFiltration_apply_of_lt (by norm_num : (1 : ℝ≥0) < 2)] at hmeas1
  have hmem1 : ω0 ∈ {ω | τ ω ≤ (1 : WithTop ℝ≥0)} := by simp [h0]
  have huniv1 : {ω | τ ω ≤ (1 : WithTop ℝ≥0)} = Set.univ := by
    rcases MeasurableSpace.measurableSet_bot_iff.mp hmeas1 with h | h
    · exact absurd hmem1 (by simp [h])
    · exact h
  have hle1 : ∀ ω, τ ω ≤ (1 : WithTop ℝ≥0) := fun ω => by
    have : ω ∈ {ω | τ ω ≤ (1 : WithTop ℝ≥0)} := by rw [huniv1]; trivial
    exact this
  intro ω
  rcases lt_trichotomy (τ ω) (1 : WithTop ℝ≥0) with hlt | heq | hgt
  · obtain ⟨r, hr_eq, hr_lt⟩ := WithTop.lt_iff_exists_coe.mp hlt
    have hr_lt' : r < 1 := WithTop.coe_lt_coe.mp hr_lt
    have hmeasr : MeasurableSet[revealFiltration r] {ω | τ ω ≤ (r : WithTop ℝ≥0)} := hτ r
    rw [revealFiltration_apply_of_lt (lt_trans hr_lt' (by norm_num : (1 : ℝ≥0) < 2))] at hmeasr
    have hmemr : ω ∈ {ω | τ ω ≤ (r : WithTop ℝ≥0)} := by
      simp only [Set.mem_ofPred_eq]
      rw [hr_eq]
    have hnotω0 : ω0 ∉ {ω | τ ω ≤ (r : WithTop ℝ≥0)} := by
      simp only [Set.mem_ofPred_eq, not_le]
      rw [h0]
      exact hr_lt
    rcases MeasurableSpace.measurableSet_bot_iff.mp hmeasr with h | h
    · rw [h] at hmemr
      exact absurd hmemr (by simp)
    · have : ω0 ∈ {ω | τ ω ≤ (r : WithTop ℝ≥0)} := by rw [h]; trivial
      exact absurd this hnotω0
  · exact heq
  · exact absurd hgt (not_lt.mpr (hle1 ω))

private lemma integral_coinSign :
    ∫ ω : Bool, coinSign ω ∂uniformBool = 0 := by
  rw [uniformBool, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [integral_add_measure]
  · simp [coinSign]
  · simp
  · simp

private lemma strictPast_one_revealFiltration :
    revealFiltration.strictPast (fun _ : Bool => ((1 : ℝ≥0) : WithTop ℝ≥0)) = ⊥ := by
  rw [Kallenberg.strictPast_const]
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [revealFiltration_apply_of_lt (by norm_num : (0 : ℝ≥0) < 2)]
    · refine iSup_le fun s => ?_
      refine iSup_le fun hs => ?_
      have hs' : s < 1 := WithTop.coe_lt_coe.mp hs
      rw [revealFiltration_apply_of_lt (lt_trans hs' (by norm_num : (1 : ℝ≥0) < 2))]
  · exact bot_le

/-- Lemma 20.18, counterexample to the literal reading: without adaptedness, the condition on the
jumps does not give a martingale. For example, let `ε` be a fair sign revealed at time `2`, and
`N_t = ε 1 {t ≥ 1}`. All other hypotheses hold, and `N_0 = 0`. -/
theorem exists_condExp_pathJump_eq_zero_not_martingale :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (N : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ (∀ t, Measurable (N t)) ∧ (∀ ω, N 0 ω = 0) ∧
        (∀ ω, IsCadlag fun t ↦ N t ω) ∧ ∫⁻ ω, eVariationOn (fun t ↦ N t ω) Set.univ ∂P < ∞ ∧
          (∀ t ω, N t ω = N 0 ω + finiteVariationJumpPart N t ω) ∧ HasAccessibleJumps 𝓕 P N ∧
            (∀ τ : Ω → ℝ≥0, IsPredictableTime 𝓕 P (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
              P[fun ω ↦ pathJump (fun s ↦ N s ω) (τ ω) | 𝓕.strictPast fun ω ↦ (τ ω : WithTop ℝ≥0)] =ᵐ[P] 0) ∧
              ¬ Martingale N 𝓕 P := by
  refine ⟨Bool, ⊤, uniformBool, revealFiltration, jumpProc, ?_⟩
  refine ⟨isProbabilityMeasure_uniformBool, revealFiltration_isRightContinuous,
    revealFiltration_isCompleteFor, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact measurable_from_top
  · intro ω
    simp [jumpProc]
  · intro ω
    simpa [jumpProc] using isCadlag_step (coinSign ω)
  · have hvar : (fun ω : Bool => eVariationOn (fun t : ℝ≥0 => jumpProc t ω) Set.univ) =
        fun _ => 1 := by
      funext ω
      exact eVariationOn_jumpProc ω
    rw [hvar]
    simp
  · intro t ω
    rw [show jumpProc 0 ω = 0 by simp [jumpProc], zero_add]
    unfold finiteVariationJumpPart
    have h := tsum_pathJump_step (c := coinSign ω) t
    simpa [jumpProc] using h.symm
  · intro τ hτ
    rw [ae_uniformBool_iff]
    intro ω t ht
    have hτstop : IsStoppingTime revealFiltration τ := hτ.isStoppingTime
    have hτne : τ ω ≠ (1 : WithTop ℝ≥0) := by
      intro h1
      have hconst : ∀ ω' : Bool, τ ω' = (1 : WithTop ℝ≥0) :=
        revealFiltration_stoppingTime_eq_one hτstop h1
      have hzero : uniformBool {ω' : Bool | (1 : WithTop ℝ≥0) = τ ω' ∧ τ ω' < ⊤} = 0 :=
        hτ.measure_eq_zero (fun _ : Bool => (1 : WithTop ℝ≥0))
          (Kallenberg.isPredictableTime_const revealFiltration uniformBool _)
      have hset : {ω' : Bool | (1 : WithTop ℝ≥0) = τ ω' ∧ τ ω' < ⊤} = Set.univ := by
        ext ω'
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨(hconst ω').symm, by rw [hconst ω']; exact WithTop.coe_lt_top _⟩
      rw [hset, measure_univ] at hzero
      exact one_ne_zero hzero
    have htne : t ≠ 1 := fun h1 => hτne (by simpa [h1] using ht)
    have hpath := pathJump_step (c := coinSign ω) t
    rw [ite_eq_right htne] at hpath
    simpa [jumpProc] using hpath
  · intro τ hτ
    have hτstop : IsStoppingTime revealFiltration (fun ω : Bool => (τ ω : WithTop ℝ≥0)) :=
      Kallenberg.isStoppingTime_of_isPredictableTime revealFiltration_isCompleteFor hτ
    by_cases hcase : ∃ ω : Bool, (τ ω : WithTop ℝ≥0) = 1
    · obtain ⟨ω0, hω0⟩ := hcase
      have hconst : ∀ ω : Bool, (τ ω : WithTop ℝ≥0) = (1 : WithTop ℝ≥0) :=
        revealFiltration_stoppingTime_eq_one hτstop hω0
      have hfun : (fun ω : Bool => pathJump (fun s : ℝ≥0 => jumpProc s ω) (τ ω)) = coinSign := by
        funext ω
        have hτ1 : τ ω = (1 : ℝ≥0) := by
          exact_mod_cast hconst ω
        simp [hτ1, jumpProc, pathJump_step, coinSign]
      have hpast : revealFiltration.strictPast (fun ω : Bool => (τ ω : WithTop ℝ≥0)) = ⊥ := by
        have hfuneq : (fun ω : Bool => (τ ω : WithTop ℝ≥0)) =
            fun _ => ((1 : ℝ≥0) : WithTop ℝ≥0) := by
          funext ω
          exact hconst ω
        rw [hfuneq, strictPast_one_revealFiltration]
      rw [hfun, hpast, condExp_bot, integral_coinSign]
      exact EventuallyEq.rfl
    · push Not at hcase
      have hfun : (fun ω : Bool => pathJump (fun s : ℝ≥0 => jumpProc s ω) (τ ω)) = 0 := by
        funext ω
        have htne : τ ω ≠ (1 : ℝ≥0) := fun h1 => hcase ω (by simp [h1])
        have hpath := pathJump_step (c := coinSign ω) (τ ω)
        rw [ite_eq_right htne] at hpath
        simpa [jumpProc] using hpath
      rw [hfun, condExp_zero]
  · intro hM
    have hmeas : StronglyMeasurable[revealFiltration 1] (jumpProc 1) := hM.1 1
    rw [revealFiltration_apply_of_lt (by norm_num : (1 : ℝ≥0) < 2)] at hmeas
    obtain ⟨c, hc⟩ := stronglyMeasurable_bot_iff.mp hmeas
    have htrue : c = 1 := by
      have h := congrFun hc true
      simp [jumpProc, coinSign] at h
      exact h.symm
    have hfalse : c = -1 := by
      have h := congrFun hc false
      simp [jumpProc, coinSign] at h
      exact h.symm
    rw [htrue] at hfalse
    norm_num at hfalse

/-! ### The second counterexample: failure of integrability of `N_0` -/

private noncomputable def half : unitInterval := ⟨(1 / 2 : ℝ), by norm_num⟩

private noncomputable def geomMeasure : Measure ℕ :=
  geometricMeasure half

/-- The geometric measure with parameter `1/2` is a probability measure. -/
private instance isProbabilityMeasure_geomMeasure : IsProbabilityMeasure geomMeasure := by
  unfold geomMeasure
  infer_instance

private noncomputable def topFiltration : Filtration ℝ≥0 (⊤ : MeasurableSpace ℕ) where
  seq _ := ⊤
  mono' _ _ _ := le_rfl
  le' _ := le_rfl

private noncomputable def geomPow : ℕ → ℝ := fun k => (2 : ℝ) ^ k

private noncomputable def constProc : ℝ≥0 → ℕ → ℝ := fun _ ω => geomPow ω

private lemma half_ne_zero : half ≠ 0 := by
  rw [← unitInterval.coe_ne_zero]
  simp [half]

private lemma not_integrable_geomPow : ¬ Integrable geomPow geomMeasure := by
  intro hint
  rw [geomMeasure] at hint
  have hsum : Summable (fun n : ℕ => ((1 - half : ℝ) ^ n * (half : ℝ) * ‖geomPow n‖)) :=
    (integrable_geometricMeasure_iff half_ne_zero).mp hint
  have hfun : (fun n : ℕ => ((1 - half : ℝ) ^ n * (half : ℝ) * ‖geomPow n‖)) =
      fun _ : ℕ => (1 / 2 : ℝ) := by
    funext n
    have hhalf : (1 - (half : ℝ)) = 1 / 2 := by
      norm_num [half]
    have hnode : (half : ℝ) = 1 / 2 := by
      norm_num [half]
    have hnorm : ‖geomPow n‖ = (2 : ℝ) ^ n := by
      rw [geomPow, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hhalf, hnode, hnorm]
    calc (1 / 2 : ℝ) ^ n * (1 / 2) * (2 : ℝ) ^ n
        = (1 / 2) * ((1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n) := by ring
      _ = (1 / 2) * 1 := by rw [← mul_pow]; norm_num
      _ = 1 / 2 := by ring
  rw [hfun] at hsum
  have hfinite : Finite ℕ := Finite.of_summable_const (by norm_num : (0 : ℝ) < 1 / 2) hsum
  exact (Set.infinite_univ (α := ℕ)) (Set.finite_univ_iff.mpr hfinite)

private lemma topFiltration_isRightContinuous :
    topFiltration.IsRightContinuous := by
  refine ⟨fun _ => ?_⟩
  exact le_top

private lemma topFiltration_isCompleteFor :
    topFiltration.IsCompleteFor geomMeasure := by
  refine ⟨?_, ?_⟩
  · exact Measure.isComplete_iff.mpr fun s _ => trivial
  · intro t A _
    trivial

private lemma adapted_constProc :
    Adapted topFiltration constProc := by
  intro t
  exact measurable_from_top

/-- In Lemma 20.18, adaptedness alone is not enough: `N_0` must be integrable. For example, let
`N_t = ξ` for all `t`, with `ξ` measurable for `𝓕 0` and not integrable. There is no jump, the total
variation is `0`, and `N` is not a martingale. -/
theorem exists_adapted_condExp_pathJump_eq_zero_not_martingale :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (N : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ Adapted 𝓕 N ∧ (∀ ω, IsCadlag fun t ↦ N t ω) ∧
        ∫⁻ ω, eVariationOn (fun t ↦ N t ω) Set.univ ∂P < ∞ ∧ (∀ t ω, N t ω = N 0 ω + finiteVariationJumpPart N t ω) ∧
          HasAccessibleJumps 𝓕 P N ∧
            (∀ τ : Ω → ℝ≥0, IsPredictableTime 𝓕 P (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
              P[fun ω ↦ pathJump (fun s ↦ N s ω) (τ ω) | 𝓕.strictPast fun ω ↦ (τ ω : WithTop ℝ≥0)] =ᵐ[P] 0) ∧
              ¬ Martingale N 𝓕 P := by
  refine ⟨ℕ, ⊤, geomMeasure, topFiltration, constProc, ?_⟩
  refine ⟨isProbabilityMeasure_geomMeasure, topFiltration_isRightContinuous,
    topFiltration_isCompleteFor, adapted_constProc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    have hconst : (fun t : ℝ≥0 => constProc t ω) = fun _ : ℝ≥0 => geomPow ω := rfl
    rw [hconst]
    exact IsCadlag.const
  · have hvar : (fun ω : ℕ => eVariationOn (fun t : ℝ≥0 => constProc t ω) Set.univ) = fun _ => 0 := by
      funext ω
      have hconst : (fun t : ℝ≥0 => constProc t ω) = fun _ : ℝ≥0 => geomPow ω := rfl
      rw [hconst]
      exact eVariationOn_const _ _
    rw [hvar]
    simp
  · intro t ω
    have hzero : finiteVariationJumpPart constProc t ω = 0 := by
      unfold finiteVariationJumpPart
      have hconst : (fun r : ℝ≥0 => constProc r ω) = fun _ : ℝ≥0 => geomPow ω := rfl
      rw [hconst]
      simp [pathJump_const]
    rw [hzero, add_zero]
    rfl
  · intro τ _
    apply Eventually.of_forall
    intro ω t _
    have hconst : (fun r : ℝ≥0 => constProc r ω) = fun _ : ℝ≥0 => geomPow ω := rfl
    rw [hconst]
    exact pathJump_const (geomPow ω) t
  · intro τ _
    have hfun : (fun ω : ℕ => pathJump (fun s : ℝ≥0 => constProc s ω) (τ ω)) = 0 := by
      funext ω
      have hconst : (fun r : ℝ≥0 => constProc r ω) = fun _ : ℝ≥0 => geomPow ω := rfl
      rw [hconst]
      exact pathJump_const (geomPow ω) (τ ω)
    rw [hfun, condExp_zero]
  · intro hM
    have hint : Integrable (constProc 0) geomMeasure := hM.integrable 0
    have h0 : constProc 0 = geomPow := rfl
    rw [h0] at hint
    exact not_integrable_geomPow hint

end Kallenberg.Internal.Semimartingales
