/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.TimeChangedFiltration
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.BoundedLocalMartingales
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity

/-! # Flatness and time changes of continuous martingales

Flatness of processes on the intervals of a finite time change, time changes of continuous
semimartingale decompositions, and time changes of bounded continuous martingales.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {τ : ℝ≥0 → Ω → ℝ≥0}

/-! ### Flatness on the intervals of a time change -/

/-- A process is flat on the intervals of a time change if, almost surely, it is constant on
`[0, τ 0]` and on every interval `[τ_{s-}, τ_s]`. -/
def IsTimeChangeFlat (P : Measure Ω) (τ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ s u, (∀ r < s, τ r ω ≤ u) → u ≤ τ s ω → Z u ω = Z (τ s ω) ω

/-- A process that is `τ`-continuous is flat on the intervals of `τ`. -/
lemma isTimeChangeFlat_of_isTimeChangeContinuous {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsTimeChangeContinuous P τ Z) : IsTimeChangeFlat P τ Z :=
  hZ.mono fun _ hω ↦ hω.2

/-- A continuous process that is flat on the intervals of a time change composes with the time
change to a continuous process. -/
theorem continuous_comp_timeChange_of_flat (hτ : IsFiniteTimeChange 𝓕 τ) {Z : ℝ≥0 → Ω → ℝ}
    (hZ : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) (hflat : IsTimeChangeFlat P τ Z) :
    ∀ᵐ ω ∂P, Continuous fun s ↦ Z (τ s ω) ω := by
  filter_upwards [hZ, hflat] with ω hZω hω
  have hrc : ∀ s, ContinuousWithinAt (fun s ↦ Z (τ s ω) ω) (Set.Ioi s) s :=
    (hτ.isRightContinuous ω).continuous_comp hZω
  refine continuous_iff_continuousAt.2 fun s ↦ ?_
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, hrc s⟩
  by_cases hs : s = 0
  · subst s
    have hIio : Set.Iio (0 : ℝ≥0) = ∅ := by
      ext x
      simp
    rw [ContinuousWithinAt, hIio, nhdsWithin_empty]
    exact tendsto_bot
  · have hpos : 0 < s := pos_iff_ne_zero.mpr hs
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
    have hmono : Monotone fun r ↦ τ r ω := hτ.mono ω
    have hbdd : BddAbove ((fun r ↦ τ r ω) '' Set.Iio s) :=
      ⟨τ s ω, by rintro _ ⟨r, hr, rfl⟩; exact hmono hr.le⟩
    let a : ℝ≥0 := sSup ((fun r ↦ τ r ω) '' Set.Iio s)
    have hlim : Tendsto (fun r ↦ τ r ω) (𝓝[<] s) (𝓝 a) := hmono.tendsto_nhdsLT s
    have ha_le : a ≤ τ s ω := csSup_le ⟨τ 0 ω, ⟨0, hpos, rfl⟩⟩ (by
      rintro _ ⟨r, hr, rfl⟩
      exact hmono hr.le)
    have hleft : ∀ r < s, τ r ω ≤ a := by
      intro r hr
      exact le_csSup hbdd ⟨r, hr, rfl⟩
    have hflat_eq : Z a ω = Z (τ s ω) ω := hω s a hleft ha_le
    have hZlim : Tendsto (fun r ↦ Z (τ r ω) ω) (𝓝[<] s) (𝓝 (Z (τ s ω) ω)) := by
      have h1 := (hZω.tendsto a).comp hlim
      rwa [hflat_eq] at h1
    exact hZlim

/-! ### Stopped processes and local finite variation -/

/-- The stopped process of a process of locally finite variation has locally finite variation. -/
theorem HasLocallyFiniteVariation.stoppedProcess {A : ℝ≥0 → Ω → ℝ} (hA : HasLocallyFiniteVariation P A)
    (ρ : Ω → WithTop ℝ≥0) : HasLocallyFiniteVariation P (stoppedProcess A ρ) := by
  filter_upwards [hA] with ω hω
  intro a b _ _
  let g : ℝ≥0 → ℝ≥0 := fun t ↦ (min (t : WithTop ℝ≥0) (ρ ω)).untopA
  have hg : Monotone g := by
    intro s t hst
    have hmin : min (s : WithTop ℝ≥0) (ρ ω) ≤ min (t : WithTop ℝ≥0) (ρ ω) :=
      min_le_min (WithTop.coe_le_coe.2 hst) le_rfl
    have hnt : min (t : WithTop ℝ≥0) (ρ ω) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
    exact WithTop.untopA_mono hnt hmin
  have hmaps : Set.MapsTo g (Set.Icc a b) (Set.Icc 0 b) := by
    intro t ht
    refine ⟨zero_le, ?_⟩
    have h1 : ((g t : ℝ≥0) : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (ρ ω) := coe_untopA_min t (ρ ω)
    exact WithTop.coe_le_coe.1 (h1.trans_le ((min_le_left _ _).trans (WithTop.coe_le_coe.2 ht.2)))
  have hbdd : BoundedVariationOn (fun t ↦ A t ω) (Set.Icc 0 b) :=
    by simpa only [Set.univ_inter] using hω 0 b (Set.mem_univ _) (Set.mem_univ _)
  have hcomp := eVariationOn.comp_le_of_monotoneOn (fun t ↦ A t ω) g (hg.monotoneOn _) hmaps
  rw [BoundedVariationOn, Set.univ_inter]
  exact ne_top_of_le_ne_top hbdd hcomp

/-- Local finite variation is preserved under changing the process on a null set of paths. -/
theorem hasLocallyFiniteVariation_congr {A B : ℝ≥0 → Ω → ℝ} (hA : HasLocallyFiniteVariation P A)
    (hAB : Indistinguishable P A B) : HasLocallyFiniteVariation P B := by
  filter_upwards [hA, hAB] with ω hω hABω
  rw [show (fun t ↦ B t ω) = fun t ↦ A t ω from funext fun t ↦ (hABω t).symm]
  exact hω

/-- Composing a process of locally finite variation with a monotone time change preserves local
finite variation. -/
theorem hasLocallyFiniteVariation_comp_timeChange (hτ : IsFiniteTimeChange 𝓕 τ) {A : ℝ≥0 → Ω → ℝ}
    (hA : HasLocallyFiniteVariation P A) :
    HasLocallyFiniteVariation P (fun s ω ↦ A (τ s ω) ω) := by
  filter_upwards [hA] with ω hω
  intro a b _ _
  have hmaps : Set.MapsTo (fun s : ℝ≥0 ↦ τ s ω) (Set.Icc a b) (Set.Icc 0 (τ b ω)) :=
    fun s hs ↦ ⟨zero_le, (hτ.mono ω hs.2)⟩
  have hbdd : BoundedVariationOn (fun t ↦ A t ω) (Set.Icc 0 (τ b ω)) :=
    by simpa only [Set.univ_inter] using hω 0 (τ b ω) (Set.mem_univ _) (Set.mem_univ _)
  have hcomp := eVariationOn.comp_le_of_monotoneOn (fun t ↦ A t ω) (fun s ↦ τ s ω)
    ((hτ.mono ω).monotoneOn _) hmaps
  rw [BoundedVariationOn, Set.univ_inter]
  exact ne_top_of_le_ne_top hbdd hcomp

/-! ### Stopped decompositions -/

/-- Stopping a continuous semi-martingale decomposition at an optional time yields a decomposition
of the stopped process. -/
theorem IsContinuousSemimartingaleDecomposition.stoppedProcess [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X M A : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) {ρ : Ω → WithTop ℝ≥0}
    (hρ : IsStoppingTime 𝓕 ρ) :
    IsContinuousSemimartingaleDecomposition 𝓕 P (stoppedProcess X ρ) (stoppedProcess M ρ)
      (stoppedProcess A ρ) where
  adapted := (stronglyAdapted_stoppedProcess_of_rc h𝓕 h.adapted.stronglyAdapted
    ((IsContinuousSemimartingaleDecomposition.continuous h).mono fun ω hω ↦ hω.isRightContinuous) hρ).adapted
  isContinuousLocalMartingale := by
    refine ⟨isLocalMartingale_stoppedProcess h𝓕 h.isContinuousLocalMartingale.toIsLocalMartingale
      (h.isContinuousLocalMartingale.continuous.mono fun ω hω ↦ hω.isRightContinuous) hρ, ?_⟩
    filter_upwards [h.isContinuousLocalMartingale.continuous] with ω hω
    exact continuous_stoppedProcess hω ρ
  adapted_variation := (stronglyAdapted_stoppedProcess_of_rc h𝓕 h.adapted_variation.stronglyAdapted
    (h.continuous_variation.mono fun ω hω ↦ hω.isRightContinuous) hρ).adapted
  continuous_variation := by
    filter_upwards [h.continuous_variation] with ω hω
    exact continuous_stoppedProcess hω ρ
  zero_variation := by
    filter_upwards [h.zero_variation] with ω hω
    simpa [stoppedProcess_zero_time] using hω
  hasLocallyFiniteVariation := HasLocallyFiniteVariation.stoppedProcess h.hasLocallyFiniteVariation ρ
  indistinguishable := by
    filter_upwards [h.indistinguishable] with ω hω t
    exact hω (min (t : WithTop ℝ≥0) (ρ ω)).untopA

/-- The difference of two continuous semi-martingale decompositions is a decomposition of the
difference. -/
theorem IsContinuousSemimartingaleDecomposition.sub [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X M A X' M' A' : ℝ≥0 → Ω → ℝ}
    (h : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (h' : IsContinuousSemimartingaleDecomposition 𝓕 P X' M' A') :
    IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X t ω - X' t ω)
      (fun t ω ↦ M t ω - M' t ω) (fun t ω ↦ A t ω - A' t ω) := by
  have hneg := IsContinuousSemimartingaleDecomposition.const_mul (-1) h'
  have hsum := IsContinuousSemimartingaleDecomposition.add h𝓕 h hneg
  refine IsContinuousSemimartingaleDecomposition.congr h𝓕 hsum ?_ ?_ ?_
  · filter_upwards [] with ω t; ring
  · filter_upwards [] with ω t; ring
  · filter_upwards [] with ω t; ring

/-! ### Flatness of the canonical components on the intervals where the semi-martingale is flat -/

/-- For a finite `WithTop` time, the coercion of its `untopA` is the time itself. -/
lemma coe_untopA_withTop {a : WithTop ℝ≥0} (ha : a ≠ ⊤) : (a.untopA : WithTop ℝ≥0) = a := by
  rw [WithTop.untopA_eq_untop ha, WithTop.coe_untop a ha]

/-- The `untopA` of a finite time `c : ℝ≥0` is `c`. -/
lemma WithTop.untopA_coe_nnreal (c : ℝ≥0) : (c : WithTop ℝ≥0).untopA = c := by
  rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]

attribute [local simp] WithTop.untopA_coe_nnreal

/-- On `Set.Iic t0 × Ω`, the exit set `{t | c ≤ t ∧ X t ≠ X c}` of a continuous strongly adapted
process `X` is measurable. -/
lemma measurableSet_timeChangeExit_Iic {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hXcont : ∀ ω, Continuous fun t ↦ X t ω) (c t0 : ℝ≥0) :
    MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t0)]
      {p : Set.Iic t0 × Ω | c ≤ (p.1 : ℝ≥0) ∧ X p.1 p.2 ≠ X c p.2} := by
  have hXprog : IsProgressive 𝓕 X := (hX.isStronglyProgressive_of_continuous hXcont).isProgressive
  have hX1 : Measurable[Subtype.instMeasurableSpace.prod (𝓕 t0)]
      (fun p : Set.Iic t0 × Ω ↦ X p.1 p.2) := hXprog t0
  by_cases hct : c ≤ t0
  · have hXc : Measurable[Subtype.instMeasurableSpace.prod (𝓕 t0)]
        (fun p : Set.Iic t0 × Ω ↦ X c p.2) :=
      ((hX c).measurable.mono (𝓕.mono hct) le_rfl).comp measurable_snd
    have hA1 : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t0)]
        {p : Set.Iic t0 × Ω | c ≤ (p.1 : ℝ≥0)} :=
      measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)
    have hA2 : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t0)]
        {p : Set.Iic t0 × Ω | X p.1 p.2 ≠ X c p.2} :=
      (measurableSet_eq_fun hX1 hXc).compl
    exact hA1.inter hA2
  · have hctlt : t0 < c := not_le.1 hct
    have hSempty : {p : Set.Iic t0 × Ω | c ≤ (p.1 : ℝ≥0) ∧ X p.1 p.2 ≠ X c p.2} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact (not_le.mpr (lt_of_le_of_lt p.1.2 hctlt)) h.1
    rw [hSempty]
    exact @MeasurableSet.empty _ (Subtype.instMeasurableSpace.prod (𝓕 t0))

/-- The indicator of the exit set `{t | c ≤ t ∧ X t ≠ X c}` of a continuous strongly adapted process
is progressive. -/
private lemma isProgressive_debut_indicator {X : ℝ≥0 → Ω → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hXcont : ∀ ω, Continuous fun t ↦ X t ω) (c : ℝ≥0) :
    IsProgressive 𝓕 fun t ω ↦
      ({p : ℝ≥0 × Ω | c ≤ p.1 ∧ X p.1 p.2 ≠ X c p.2}.indicator (fun _ ↦ (1 : ℝ)) (t, ω)) := by
  intro t0
  have hS := measurableSet_timeChangeExit_Iic hX hXcont c t0
  have hmeas : Measurable[Subtype.instMeasurableSpace.prod (𝓕 t0)]
      (fun p : Set.Iic t0 × Ω ↦
        if c ≤ (p.1 : ℝ≥0) ∧ X p.1 p.2 ≠ X c p.2 then (1 : ℝ) else 0) :=
    Measurable.ite hS measurable_const measurable_const
  convert hmeas using 1
  ext p
  by_cases hp : c ≤ (p.1 : ℝ≥0) ∧ X p.1 p.2 ≠ X c p.2 <;> simp [Set.indicator, hp]

/-- If `X` is a continuous canonical decomposition, then, for every `c ≥ 0`, its two canonical
components are almost surely constant on `[c, T_c]`, where `T_c` is the first time at or after `c`
when `X` differs from `X_c`. -/
theorem ae_flat_of_debut [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {X M A : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hXcont : ∀ ω, Continuous fun t ↦ X t ω) (c : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      c ≤ t → (t : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | c ≤ p.1 ∧ X p.1 p.2 ≠ X c p.2} ω →
        M t ω = M c ω ∧ A t ω = A c ω := by
  let S : Set (ℝ≥0 × Ω) := {p | c ≤ p.1 ∧ X p.1 p.2 ≠ X c p.2}
  let T : Ω → WithTop ℝ≥0 := debut S
  let cTime : Ω → WithTop ℝ≥0 := fun _ ↦ (c : WithTop ℝ≥0)
  have hprog : IsProgressive 𝓕 fun t ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (t, ω) :=
    isProgressive_debut_indicator hX.adapted.stronglyAdapted hXcont c
  have hT : IsStoppingTime 𝓕 T := isStoppingTime_debut h𝓕 hprog
  have hcStop : IsStoppingTime 𝓕 cTime := isStoppingTime_const 𝓕 c
  -- `T` is at least `c` and, when finite, does not belong to `S`.
  have hc_le_T : ∀ ω, (c : WithTop ℝ≥0) ≤ T ω := fun ω ↦
    le_sInf (by rintro _ ⟨t, ht, rfl⟩; exact WithTop.coe_le_coe.2 ht.1)
  have hT_nmem : ∀ ω, T ω ≠ ⊤ → (T ω).untopA ∉ {t : ℝ≥0 | (t, ω) ∈ S} := by
    intro ω hTne hmem
    let a : ℝ≥0 := (T ω).untopA
    have hTcoe : (a : WithTop ℝ≥0) = T ω := coe_untopA_withTop hTne
    have hca : c ≤ a := hmem.1
    have hne : X a ω ≠ X c ω := hmem.2
    have hca' : c < a := lt_of_le_of_ne hca (fun h ↦ hne (by rw [h]))
    have hopen : IsOpen {t : ℝ≥0 | X t ω ≠ X c ω} := isOpen_ne.preimage (hXcont ω)
    have hU : Set.Ioi c ∩ {t : ℝ≥0 | X t ω ≠ X c ω} ∈ 𝓝 a :=
      Filter.inter_mem (Ioi_mem_nhds hca') (hopen.mem_nhds hne)
    have hU_lt : Set.Ioi c ∩ {t : ℝ≥0 | X t ω ≠ X c ω} ∈ 𝓝[<] a :=
      mem_inf_of_left hU
    have hneBot : (𝓝[<] a).NeBot :=
      nhdsLT_neBot_of_exists_lt ⟨0, lt_of_le_of_lt zero_le hca'⟩
    obtain ⟨V, hV, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU_lt
    have hV_lt : V ∩ Set.Iio a ∈ 𝓝[<] a :=
      Filter.inter_mem (mem_inf_of_left hV) self_mem_nhdsWithin
    have hVne : (V ∩ Set.Iio a).Nonempty :=
      @Filter.nonempty_of_mem _ (𝓝[<] a) hneBot _ hV_lt
    obtain ⟨t, htV, hta⟩ := hVne
    have htU : t ∈ Set.Ioi c ∩ {t : ℝ≥0 | X t ω ≠ X c ω} := hVsub ⟨htV, hta⟩
    have htS : (t, ω) ∈ S := ⟨le_of_lt htU.1, htU.2⟩
    have hle : T ω ≤ (t : WithTop ℝ≥0) := sInf_le ⟨t, htS, rfl⟩
    have hlt : (t : WithTop ℝ≥0) < T ω := by
      rw [← hTcoe]
      exact WithTop.coe_lt_coe.2 hta
    exact not_lt_of_ge hle hlt
  -- On `[c, T]`, `X` is constant.
  have hXconst : ∀ ω, ∀ t : ℝ≥0, c ≤ t → (t : WithTop ℝ≥0) ≤ T ω → X t ω = X c ω := by
    intro ω t hct htT
    by_cases hlt : (t : WithTop ℝ≥0) < T ω
    · have hnotmem : (t, ω) ∉ S := by
        intro hmem
        have hle : T ω ≤ (t : WithTop ℝ≥0) := sInf_le ⟨t, hmem, rfl⟩
        exact not_lt_of_ge hle hlt
      by_contra hne
      exact hnotmem ⟨hct, hne⟩
    · have htTeq : (t : WithTop ℝ≥0) = T ω := le_antisymm htT (le_of_not_gt hlt)
      have hTne : T ω ≠ ⊤ := by
        rw [← htTeq]
        exact WithTop.coe_ne_top
      have hnotmem := hT_nmem ω hTne
      have ha_eq : (T ω).untopA = t := by
        apply WithTop.coe_injective
        rw [coe_untopA_withTop hTne, htTeq]
      by_contra hne
      exact hnotmem (show (T ω).untopA ∈ {t : ℝ≥0 | (t, ω) ∈ S} from by
        rw [ha_eq]
        exact ⟨hct, hne⟩)
  -- The stopped difference of `X` vanishes.
  have hstop : ∀ ω, ∀ t : ℝ≥0,
      stoppedProcess X T t ω - stoppedProcess X cTime t ω = 0 := by
    intro ω t
    have hcT := hc_le_T ω
    by_cases htc : (t : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)
    · have h3 : stoppedProcess X cTime t ω = X t ω := by
        show X (min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA ω = X t ω
        rw [min_eq_left htc, WithTop.untopA_coe_nnreal]
      rw [stoppedProcess_eq_of_le (ω := ω) (τ := T) (htc.trans hcT), h3, sub_self]
    · have hct_with : (c : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := le_of_lt (not_le.1 htc)
      have hct : c ≤ t := WithTop.coe_le_coe.1 hct_with
      by_cases htT : (t : WithTop ℝ≥0) ≤ T ω
      · have h3 : stoppedProcess X cTime t ω = X c ω := by
          show X (min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA ω = X c ω
          rw [min_eq_right (WithTop.coe_le_coe.2 hct), WithTop.untopA_coe_nnreal]
        rw [stoppedProcess_eq_of_le (ω := ω) (τ := T) htT, h3]
        exact sub_eq_zero.2 (hXconst ω t hct htT)
      · have hTt : T ω < (t : WithTop ℝ≥0) := lt_of_not_ge htT
        have hTne : T ω ≠ ⊤ := ne_top_of_lt hTt
        have hT_le_t : (T ω).untopA ≤ t := by
          rw [← WithTop.coe_le_coe, coe_untopA_withTop hTne]
          exact le_of_lt hTt
        have hc_le_Tu : c ≤ (T ω).untopA := WithTop.coe_le_coe.1 (by
          rw [coe_untopA_withTop hTne]
          exact hcT)
        have h3 : stoppedProcess X cTime t ω = X c ω := by
          show X (min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA ω = X c ω
          rw [min_eq_right (WithTop.coe_le_coe.2 hct), WithTop.untopA_coe_nnreal]
        rw [stoppedProcess_eq_of_ge (ω := ω) (τ := T) (le_of_lt hTt), h3]
        exact sub_eq_zero.2 (hXconst ω (T ω).untopA hc_le_Tu (by rw [coe_untopA_withTop hTne]))
  -- Uniqueness of the canonical decomposition.
  have hdec1 : IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun t ω ↦ stoppedProcess X T t ω - stoppedProcess X cTime t ω)
      (fun t ω ↦ stoppedProcess M T t ω - stoppedProcess M cTime t ω)
      (fun t ω ↦ stoppedProcess A T t ω - stoppedProcess A cTime t ω) :=
    IsContinuousSemimartingaleDecomposition.sub h𝓕
      (IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hX hT)
      (IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hX hcStop)
  have hzero : IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun t ω ↦ stoppedProcess X T t ω - stoppedProcess X cTime t ω)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
    have h0 := IsContinuousSemimartingaleDecomposition.const_mul 0 hdec1
    refine IsContinuousSemimartingaleDecomposition.congr h𝓕 h0 ?_ ?_ ?_
    · filter_upwards [] with ω t
      simp [hstop ω t]
    · filter_upwards [] with ω t
      simp
    · filter_upwards [] with ω t
      simp
  obtain ⟨hM0, hA0⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hdec1 hzero
  filter_upwards [hM0, hA0] with ω hMω hAω t hct htT
  constructor
  · have h1 := hMω t
    have h2 : stoppedProcess M T t ω = M t ω := stoppedProcess_eq_of_le htT
    have h3 : stoppedProcess M cTime t ω = M c ω := by
      show M (min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA ω = M c ω
      rw [min_eq_right (WithTop.coe_le_coe.2 hct), WithTop.untopA_coe_nnreal]
    rw [h2, h3] at h1
    exact sub_eq_zero.1 h1
  · have h1 := hAω t
    have h2 : stoppedProcess A T t ω = A t ω := stoppedProcess_eq_of_le htT
    have h3 : stoppedProcess A cTime t ω = A c ω := by
      show A (min (t : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA ω = A c ω
      rw [min_eq_right (WithTop.coe_le_coe.2 hct), WithTop.untopA_coe_nnreal]
    rw [h2, h3] at h1
    exact sub_eq_zero.1 h1

/-- If the canonical components are constant on `[c, T_c]` for every rational `c`, then they are
constant on every interval on which `X` is constant. -/
lemma const_of_debut_flat {X M A : ℝ≥0 → ℝ} {ω : Ω}
    (hMcont : Continuous M) (hAcont : Continuous A)
    (hflat : ∀ q : ℚ, ∀ t : ℝ≥0, Real.toNNReal q ≤ t →
      (t : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | Real.toNNReal q ≤ p.1 ∧ X p.1 ≠ X (Real.toNNReal q)} ω →
        M t = M (Real.toNNReal q) ∧ A t = A (Real.toNNReal q))
    {lo hi : ℝ≥0} (hc : ∀ u ∈ Set.Icc lo hi, X u = X hi) :
    ∀ u ∈ Set.Icc lo hi, M u = M hi ∧ A u = A hi := by
  have hmid : ∀ v : ℝ≥0, lo < v → v ≤ hi → M v = M hi ∧ A v = A hi := by
    intro v hlv hvhi
    obtain ⟨q, -, hqv_lo, hqv_v⟩ := (NNReal.lt_iff_exists_rat_btwn lo v).1 hlv
    let c : ℝ≥0 := Real.toNNReal q
    have hc_lo : lo < c := hqv_lo
    have hc_v : c < v := hqv_v
    have hc_hi : c < hi := lt_of_lt_of_le hc_v hvhi
    have hT : (hi : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | c ≤ p.1 ∧ X p.1 ≠ X c} ω := by
      refine le_sInf ?_
      rintro _ ⟨t, ht, rfl⟩
      by_contra hlt
      have ht_lt_hi : t < hi := WithTop.coe_lt_coe.1 (not_le.1 hlt)
      have h_t : t ∈ Set.Icc lo hi := ⟨le_trans (le_of_lt hc_lo) ht.1, le_of_lt ht_lt_hi⟩
      have h_c : c ∈ Set.Icc lo hi := ⟨le_of_lt hc_lo, le_of_lt hc_hi⟩
      exact ht.2 ((hc t h_t).trans (hc c h_c).symm)
    have hMv := (hflat q v (le_of_lt hc_v) (le_trans (WithTop.coe_le_coe.2 hvhi) hT)).1
    have hAv := (hflat q v (le_of_lt hc_v) (le_trans (WithTop.coe_le_coe.2 hvhi) hT)).2
    have hMhi := (hflat q hi (le_of_lt hc_hi) hT).1
    have hAhi := (hflat q hi (le_of_lt hc_hi) hT).2
    exact ⟨hMv.trans hMhi.symm, hAv.trans hAhi.symm⟩
  intro u hu
  by_cases huh : u = hi
  · subst huh
    exact ⟨rfl, rfl⟩
  · have hlt : u < hi := lt_of_le_of_ne hu.2 huh
    by_cases hlu : lo < u
    · exact hmid u hlu hu.2
    · have hulo : u = lo := le_antisymm (le_of_not_gt hlu) hu.1
      rw [hulo]
      have hlo_lt_hi : lo < hi := by
        rw [← hulo]
        exact hlt
      have h_event : ∀ᶠ v in 𝓝[>] lo, v ∈ Set.Ioc lo hi := by
        have hIoo : Set.Ioo lo hi ∈ 𝓝[>] lo := by
          have h1 : Set.Iio hi ∈ 𝓝 lo := Iio_mem_nhds hlo_lt_hi
          have h2 : Set.Ioi lo ∈ 𝓝[>] lo := self_mem_nhdsWithin
          have h3 : Set.Iio hi ∈ 𝓝[>] lo := mem_inf_of_left h1
          exact Filter.inter_mem h2 h3
        refine Filter.mem_of_superset hIoo ?_
        rintro v ⟨hv1, hv2⟩
        exact ⟨hv1, le_of_lt hv2⟩
      have hM1 : Tendsto M (𝓝[>] lo) (𝓝 (M lo)) :=
        (hMcont.tendsto lo).mono_left nhdsWithin_le_nhds
      have hM2 : Tendsto M (𝓝[>] lo) (𝓝 (M hi)) :=
        Filter.Tendsto.congr' (h_event.mono fun v hv => (hmid v hv.1 hv.2).1.symm) tendsto_const_nhds
      have hA1 : Tendsto A (𝓝[>] lo) (𝓝 (A lo)) :=
        (hAcont.tendsto lo).mono_left nhdsWithin_le_nhds
      have hA2 : Tendsto A (𝓝[>] lo) (𝓝 (A hi)) :=
        Filter.Tendsto.congr' (h_event.mono fun v hv => (hmid v hv.1 hv.2).2.symm) tendsto_const_nhds
      exact ⟨tendsto_nhds_unique hM1 hM2, tendsto_nhds_unique hA1 hA2⟩

/-- The canonical components of a `τ`-continuous continuous semi-martingale are flat on the
intervals of the time change `τ`. -/
theorem ae_flat_of_isTimeChangeContinuous [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) (hτ : IsFiniteTimeChange 𝓕 τ) {X M A : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) (hXτ : IsTimeChangeContinuous P τ X) :
    IsTimeChangeFlat P τ M ∧ IsTimeChangeFlat P τ A := by
  obtain ⟨M', hM'ad, hM'cont, hM'ind⟩ :=
    exists_continuous_indistinguishable h𝓕 hX.isContinuousLocalMartingale.stronglyAdapted
      hX.isContinuousLocalMartingale.continuous
  obtain ⟨A', hA'ad, hA'cont, hA'ind⟩ :=
    exists_continuous_indistinguishable h𝓕 hX.adapted_variation.stronglyAdapted
      hX.continuous_variation
  let X' : ℝ≥0 → Ω → ℝ := fun t ω ↦ M' t ω + A' t ω
  have hX'cont : ∀ ω, Continuous fun t ↦ X' t ω := fun ω ↦ (hM'cont ω).add (hA'cont ω)
  have hX'dec : IsContinuousSemimartingaleDecomposition 𝓕 P X' M' A' := by
    refine IsContinuousSemimartingaleDecomposition.congr h𝓕 hX ?_ hM'ind hA'ind
    filter_upwards [hX.indistinguishable, hM'ind, hA'ind] with ω hXω hMω hAω t
    rw [hXω t, hMω t, hAω t]
  have hX'τ : IsTimeChangeContinuous P τ X' := by
    filter_upwards [hXτ, hX.indistinguishable, hM'ind, hA'ind] with ω hω hXω hMω hAω
    have hpt : ∀ t, X' t ω = X t ω := fun t ↦ by
      rw [hXω t, hMω t, hAω t]
    refine ⟨?_, ?_⟩
    · rw [show (fun t ↦ X' t ω) = fun t ↦ X t ω from funext hpt]
      exact hω.1
    · intro s u hleft hu
      rw [hpt u, hpt (τ s ω)]
      exact hω.2 s u hleft hu
  have hrat : ∀ᵐ ω ∂P, ∀ q : ℚ, ∀ t : ℝ≥0, Real.toNNReal q ≤ t →
      (t : WithTop ℝ≥0) ≤ debut {p : ℝ≥0 × Ω | Real.toNNReal q ≤ p.1 ∧ X' p.1 p.2 ≠ X' (Real.toNNReal q) p.2} ω →
        M' t ω = M' (Real.toNNReal q) ω ∧ A' t ω = A' (Real.toNNReal q) ω := by
    rw [ae_all_iff]
    intro q
    exact ae_flat_of_debut h𝓕 hX'dec hX'cont (Real.toNNReal q)
  have hflat' : IsTimeChangeFlat P τ M' ∧ IsTimeChangeFlat P τ A' := by
    have hpair : ∀ᵐ ω ∂P, ∀ s u, (∀ r < s, τ r ω ≤ u) → u ≤ τ s ω →
        M' u ω = M' (τ s ω) ω ∧ A' u ω = A' (τ s ω) ω := by
      filter_upwards [hX'τ, hrat] with ω hXω hratω
      intro s u hleft hu
      have hconst : ∀ s u, (∀ r < s, τ r ω ≤ u) → u ≤ τ s ω →
          M' u ω = M' (τ s ω) ω ∧ A' u ω = A' (τ s ω) ω := by
        intro s u hleft hu
        by_cases hs : s = 0
        · subst s
          have hc : ∀ v ∈ Set.Icc (0 : ℝ≥0) (τ 0 ω), X' v ω = X' (τ 0 ω) ω := by
            intro v hv
            exact hXω.2 0 v (by intro r hr; exact False.elim ((not_lt_of_ge (zero_le : (0 : ℝ≥0) ≤ r)) hr)) hv.2
          have huI : u ∈ Set.Icc (0 : ℝ≥0) (τ 0 ω) := ⟨zero_le, hu⟩
          exact const_of_debut_flat (hM'cont ω) (hA'cont ω) hratω hc u huI
        · have hpos : 0 < s := pos_iff_ne_zero.mpr hs
          let lo : ℝ≥0 := sSup ((fun r ↦ τ r ω) '' Set.Iio s)
          have hbdd : BddAbove ((fun r ↦ τ r ω) '' Set.Iio s) :=
            ⟨τ s ω, by rintro _ ⟨r, hr, rfl⟩; exact hτ.mono ω hr.le⟩
          have hlo_le : lo ≤ τ s ω := csSup_le ⟨τ 0 ω, ⟨0, hpos, rfl⟩⟩ (by
            rintro _ ⟨r, hr, rfl⟩
            exact hτ.mono ω hr.le)
          have hleft_lo : ∀ r < s, τ r ω ≤ lo := by
            intro r hr
            exact le_csSup hbdd ⟨r, hr, rfl⟩
          have hc : ∀ v ∈ Set.Icc lo (τ s ω), X' v ω = X' (τ s ω) ω := by
            intro v hv
            exact hXω.2 s v (fun r hr ↦ (hleft_lo r hr).trans hv.1) hv.2
          have hu_ge_lo : lo ≤ u := csSup_le ⟨τ 0 ω, ⟨0, hpos, rfl⟩⟩ (by
            rintro _ ⟨r, hr, rfl⟩
            exact hleft r hr)
          have huI : u ∈ Set.Icc lo (τ s ω) := ⟨hu_ge_lo, hu⟩
          exact const_of_debut_flat (hM'cont ω) (hA'cont ω) hratω hc u huI
      exact hconst s u hleft hu
    refine ⟨?_, ?_⟩
    · filter_upwards [hpair] with ω hω
      exact fun s u h1 h2 ↦ (hω s u h1 h2).1
    · filter_upwards [hpair] with ω hω
      exact fun s u h1 h2 ↦ (hω s u h1 h2).2
  have hMflat' : IsTimeChangeFlat P τ M' := hflat'.1
  have hAflat' : IsTimeChangeFlat P τ A' := hflat'.2
  constructor
  · filter_upwards [hMflat', hM'ind] with ω hMω hM'ω s u hleft hu
    exact (hM'ω u).trans ((hMω s u hleft hu).trans (hM'ω (τ s ω)).symm)
  · filter_upwards [hAflat', hA'ind] with ω hAω hA'ω s u hleft hu
    exact (hA'ω u).trans ((hAω s u hleft hu).trans (hA'ω (τ s ω)).symm)

/-! ### Time change of bounded continuous martingales -/

/-- The σ-field of an optional time is contained in the ambient σ-field. -/
private lemma ambientSpace_le_of_isStoppingTime {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    hτ.ambientSpace ≤ m := fun _ hA ↦ hA.1

/-- The value of a process at a finite stopping time `σ` is its value at `σ`. -/
private lemma stoppedValue_coe_eq (L : ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0) :
    stoppedValue L (fun ω ↦ (σ ω : WithTop ℝ≥0)) = fun ω ↦ L (σ ω) ω := by
  ext ω
  change L ((σ ω : WithTop ℝ≥0).untopA) ω = L (σ ω) ω
  rw [WithTop.untopA_coe_nnreal]

/-- The value of a continuous strongly adapted process at a finite stopping time is measurable for
the σ-field of that stopping time. -/
private lemma measurable_stoppedValue_finite {L : ℝ≥0 → Ω → ℝ} (hL : StronglyAdapted 𝓕 L)
    (hLcont : ∀ ω, Continuous fun t ↦ L t ω) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ) :
    Measurable[hρ.ambientSpace] (stoppedValue L ρ) :=
  (measurable_stoppedValue (hL.isStronglyProgressive_of_continuous hLcont) hρ).mono
    (Kallenberg.Internal.Martingale.measurableSpace_le_ambientSpace hρ) le_rfl

/-- Composing a continuous strongly adapted process with a finite time change yields a strongly
adapted process for the time-changed filtration. -/
lemma stronglyAdapted_comp_timeChange (hτ : IsFiniteTimeChange 𝓕 τ) {L : ℝ≥0 → Ω → ℝ}
    (hL : StronglyAdapted 𝓕 L) (hLcont : ∀ ω, Continuous fun t ↦ L t ω) :
    StronglyAdapted hτ.filtration (fun s ω ↦ L (τ s ω) ω) := by
  intro s
  have hmeas := measurable_stoppedValue_finite hL hLcont (hτ.isStoppingTime s)
  have hmeas' : Measurable[hτ.filtration s] (stoppedValue L fun ω ↦ (τ s ω : WithTop ℝ≥0)) := by
    change Measurable[(hτ.isStoppingTime s).ambientSpace] _
    exact hmeas
  have heq := stoppedValue_coe_eq L (fun ω ↦ τ s ω)
  rw [heq] at hmeas'
  exact hmeas'.stronglyMeasurable

/-- The value of a bounded martingale at a stopping time is integrable. -/
private lemma integrable_stoppedValue_of_bound [IsProbabilityMeasure P] {L : ℝ≥0 → Ω → ℝ} (hL : StronglyAdapted 𝓕 L)
    (hLcont : ∀ ω, Continuous fun t ↦ L t ω) {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime 𝓕 ρ)
    {C : ℝ} (hb : ∀ᵐ ω ∂P, ∀ t, |L t ω| ≤ C) : Integrable (stoppedValue L ρ) P := by
  have hmeas : Measurable (stoppedValue L ρ) :=
    (measurable_stoppedValue_finite hL hLcont hρ).mono (ambientSpace_le_of_isStoppingTime hρ) le_rfl
  refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs]
  exact hω (ρ ω).untopA

/-- A bounded process stopped at `min σ k` converges to its value stopped at a finite `σ` as
`k → ∞`. -/
private lemma tendsto_stoppedValue_min_nat {L : ℝ≥0 → Ω → ℝ} {σ : Ω → WithTop ℝ≥0} {ω : Ω}
    (hσ : σ ω ≠ ⊤) :
    Tendsto (fun k : ℕ ↦ stoppedValue L (fun ω ↦ min (σ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) ω)
      atTop (𝓝 (stoppedValue L σ ω)) := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hσ
  obtain ⟨K, hK⟩ := exists_nat_ge r
  have hev : (fun _ : ℕ ↦ stoppedValue L σ ω) =ᶠ[atTop]
      fun k : ℕ ↦ stoppedValue L (fun ω ↦ min (σ ω) ((k : ℝ≥0) : WithTop ℝ≥0)) ω := by
    filter_upwards [eventually_ge_atTop K] with k hk
    have hk' : r ≤ (k : ℝ≥0) := hK.trans (Nat.cast_le.2 hk)
    have hmin : min (σ ω) ((k : ℝ≥0) : WithTop ℝ≥0) = σ ω := by
      rw [← hr]
      exact min_eq_left (WithTop.coe_le_coe.2 hk')
    simp only [stoppedValue, hmin]
  exact Filter.Tendsto.congr' hev tendsto_const_nhds

/-- A bounded continuous martingale is still a martingale after a finite time change. -/
theorem martingale_comp_timeChange_of_bounded_continuous [IsProbabilityMeasure P]
    [𝓕.IsRightContinuous] (hτ : IsFiniteTimeChange 𝓕 τ) {L : ℝ≥0 → Ω → ℝ}
    (hL : Martingale L 𝓕 P) (hLcont : ∀ ω, Continuous fun t ↦ L t ω) {C : ℝ}
    (hbound : ∀ᵐ ω ∂P, ∀ t, |L t ω| ≤ C) :
    Martingale (fun s ω ↦ L (τ s ω) ω) hτ.filtration P := by
  have hLprog : IsStronglyProgressive 𝓕 L :=
    hL.stronglyAdapted.isStronglyProgressive_of_continuous hLcont
  have hLrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ L t ω :=
    .of_forall fun ω ↦ (hLcont ω).isRightContinuous
  have hLneg_rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ -L t ω :=
    .of_forall fun ω ↦ (hLcont ω).isRightContinuous.continuous_comp continuous_neg
  have hLneg : Martingale (-L) 𝓕 P := hL.neg
  have hcomp_ad : StronglyAdapted hτ.filtration (fun s ω ↦ L (τ s ω) ω) :=
    stronglyAdapted_comp_timeChange hτ hL.stronglyAdapted hLcont
  refine ⟨hcomp_ad, fun s t hst ↦ ?_⟩
  let τs : Ω → WithTop ℝ≥0 := fun ω ↦ (τ s ω : WithTop ℝ≥0)
  let τt : Ω → WithTop ℝ≥0 := fun ω ↦ (τ t ω : WithTop ℝ≥0)
  have hτs : IsStoppingTime 𝓕 τs := hτ.isStoppingTime s
  have hτt : IsStoppingTime 𝓕 τt := hτ.isStoppingTime t
  -- Equality at each step `k`.
  have hstep : ∀ k : ℕ,
      stoppedValue L (fun ω ↦ min (τs ω) ((k : ℝ≥0) : WithTop ℝ≥0)) =ᵐ[P]
        P[stoppedValue L (fun ω ↦ min (τt ω) ((k : ℝ≥0) : WithTop ℝ≥0)) | hτs.ambientSpace] := by
    intro k
    let τtk : Ω → WithTop ℝ≥0 := fun ω ↦ min (τt ω) ((k : ℝ≥0) : WithTop ℝ≥0)
    have hτtk : IsStoppingTime 𝓕 τtk := hτt.min_const (k : ℝ≥0)
    have hbdd : IsAEBoundedTime P τtk :=
      ⟨(k : ℝ≥0), .of_forall fun ω ↦ min_le_right _ _⟩
    have hle0 := (Kallenberg.submartingale_stoppedValue_min_le_condExp hL.submartingale hLrc hτs
      hτtk hbdd).2
    have hmin_eq : (fun ω ↦ min (τs ω) (τtk ω)) =
        fun ω ↦ min (τs ω) ((k : ℝ≥0) : WithTop ℝ≥0) := by
      ext ω
      have hab : τs ω ≤ τt ω := WithTop.coe_le_coe.2 (hτ.mono ω hst)
      rw [show τtk ω = min (τt ω) ((k : ℝ≥0) : WithTop ℝ≥0) from rfl, ← min_assoc]
      exact congrArg (fun z => min z ((k : ℝ≥0) : WithTop ℝ≥0)) (min_eq_left hab)
    rw [hmin_eq] at hle0
    have hle : stoppedValue L (fun ω ↦ min (τs ω) ((k : ℝ≥0) : WithTop ℝ≥0)) ≤ᵐ[P]
        P[stoppedValue L τtk | hτs.ambientSpace] := hle0
    have hneg0 := (Kallenberg.submartingale_stoppedValue_min_le_condExp hLneg.submartingale
      hLneg_rc hτs hτtk hbdd).2
    rw [hmin_eq] at hneg0
    have hstopped_neg : ∀ (ρ : Ω → WithTop ℝ≥0),
        stoppedValue (-L) ρ = fun ω ↦ -stoppedValue L ρ ω := by
      intro ρ
      ext ω
      simp [stoppedValue]
    rw [hstopped_neg, hstopped_neg] at hneg0
    have hcond_neg : P[(fun ω ↦ -stoppedValue L τtk ω) | hτs.ambientSpace] =ᵐ[P]
        fun ω ↦ - (P[stoppedValue L τtk | hτs.ambientSpace]) ω := by
      simpa [Pi.neg_def] using condExp_neg (stoppedValue L τtk) (hτs.ambientSpace)
    have hge : P[stoppedValue L τtk | hτs.ambientSpace] ≤ᵐ[P]
        stoppedValue L (fun ω ↦ min (τs ω) ((k : ℝ≥0) : WithTop ℝ≥0)) := by
      filter_upwards [hneg0, hcond_neg] with ω h1 h2
      have h1' : - (stoppedValue L (fun ω ↦ min (τs ω) ((k : ℝ≥0) : WithTop ℝ≥0)) ω) ≤
          - (P[stoppedValue L τtk | hτs.ambientSpace]) ω := by
        simpa [h2] using h1
      exact neg_le_neg_iff.1 h1'
    filter_upwards [hle, hge] with ω h1 h2
    exact le_antisymm h1 h2
  -- Let `k → ∞`.
  let fs : ℕ → Ω → ℝ := fun k ↦ stoppedValue L (fun ω ↦ min (τs ω) ((k : ℝ≥0) : WithTop ℝ≥0))
  let gs : ℕ → Ω → ℝ := fun k ↦ stoppedValue L (fun ω ↦ min (τt ω) ((k : ℝ≥0) : WithTop ℝ≥0))
  let f : Ω → ℝ := stoppedValue L τs
  let g : Ω → ℝ := stoppedValue L τt
  have hfs_int : ∀ k, Integrable (fs k) P := fun k ↦
    integrable_stoppedValue_of_bound hL.stronglyAdapted hLcont ((hτs.min_const (k : ℝ≥0))) hbound
  have hgs_int : ∀ k, Integrable (gs k) P := fun k ↦
    integrable_stoppedValue_of_bound hL.stronglyAdapted hLcont ((hτt.min_const (k : ℝ≥0))) hbound
  have hfs_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ fs k ω) atTop (𝓝 (f ω)) :=
    .of_forall fun ω ↦ tendsto_stoppedValue_min_nat (L := L) (σ := τs) WithTop.coe_ne_top
  have hgs_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ gs k ω) atTop (𝓝 (g ω)) :=
    .of_forall fun ω ↦ tendsto_stoppedValue_min_nat (L := L) (σ := τt) WithTop.coe_ne_top
  have hbound_fs : ∀ k, ∀ᵐ ω ∂P, ‖fs k ω‖ ≤ C := fun k ↦ by
    filter_upwards [hbound] with ω hω
    rw [Real.norm_eq_abs]
    exact hω _
  have hbound_gs : ∀ k, ∀ᵐ ω ∂P, ‖gs k ω‖ ≤ C := fun k ↦ by
    filter_upwards [hbound] with ω hω
    rw [Real.norm_eq_abs]
    exact hω _
  have hcond_eq : P[f | hτs.ambientSpace] =ᵐ[P] P[g | hτs.ambientSpace] :=
    tendsto_condExp_unique fs gs f g hfs_int hgs_int hfs_lim hgs_lim (fun _ ↦ C) (integrable_const C)
      (fun _ ↦ C) (integrable_const C) hbound_fs hbound_gs (fun k ↦ ?_)
  swap
  · have hleft : P[fs k | hτs.ambientSpace] =ᵐ[P] fs k :=
      Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ambientSpace_le_of_isStoppingTime hτs)
        ((measurable_stoppedValue_finite hL.stronglyAdapted hLcont (hτs.min_const (k : ℝ≥0))).mono
          (Kallenberg.Internal.Martingale.ambientSpace_mono (hτs.min_const (k : ℝ≥0)) hτs
            (fun ω ↦ min_le_left _ _)) le_rfl).stronglyMeasurable
        (hfs_int k))
    exact hleft.trans (hstep k)
  have hf_self : P[f | hτs.ambientSpace] =ᵐ[P] f :=
    Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ambientSpace_le_of_isStoppingTime hτs)
      (measurable_stoppedValue_finite hL.stronglyAdapted hLcont hτs).stronglyMeasurable
      (integrable_stoppedValue_of_bound hL.stronglyAdapted hLcont hτs hbound))
  have hfg_eq : P[g | hτs.ambientSpace] =ᵐ[P] f := hcond_eq.symm.trans hf_self
  have hgeq : g = fun ω ↦ L (τ t ω) ω := stoppedValue_coe_eq L (fun ω ↦ τ t ω)
  have hfeq : f = fun ω ↦ L (τ s ω) ω := stoppedValue_coe_eq L (fun ω ↦ τ s ω)
  rw [hgeq, hfeq] at hfg_eq
  change P[(fun s ω ↦ L (τ s ω) ω) t | hτ.filtration s] =ᵐ[P] (fun s ω ↦ L (τ s ω) ω) s
  exact hfg_eq

end Kallenberg.Internal.StochasticCalculus
