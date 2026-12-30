/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.Internal.LocalTime.RegularAdditiveVersions
public import Kallenberg.Internal.LocalTime.PathMeasureCalculus
public import Kallenberg.Internal.LocalTime.RevuzMeasureIntegral
public import Kallenberg.Internal.Feller.OptionalProjection

/-! # Auxiliary results: Weighted functionals

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.RevuzMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-! ### Stopped inverse times -/

private lemma rightLim_stopped_of_ge {y : ℝ≥0 → ℝ} (hy : Monotone y) {t q : ℝ≥0} (hq : t ≤ q) :
    Function.rightLim (fun s ↦ y (min s t)) q = y t := by
  have hy' : Monotone fun s ↦ y (min s t) := fun a b hab ↦ hy (min_le_min hab le_rfl)
  rw [hy'.rightLim_eq_sInf]
  have hq1 : q < q + 1 := lt_add_of_pos_right q one_pos
  have hqt1 : t ≤ q + 1 := le_trans hq hq1.le
  have hset : (fun s ↦ y (min s t)) '' Set.Ioi q = {y t} := by
    ext z
    constructor
    · rintro ⟨s, hs, rfl⟩
      change y (min s t) = y t
      rw [min_eq_right (le_trans hq hs.le)]
    · intro hz
      refine ⟨q + 1, hq1, ?_⟩
      change y (min (q + 1) t) = z
      rw [min_eq_right hqt1]
      exact hz.symm
  rw [hset]
  simp

private lemma rightLim_stopped_of_lt {y : ℝ≥0 → ℝ} (hy : Monotone y) {t q : ℝ≥0} (hq : q < t) :
    Function.rightLim (fun s ↦ y (min s t)) q = Function.rightLim y q := by
  have hy' : Monotone fun s ↦ y (min s t) := fun a b hab ↦ hy (min_le_min hab le_rfl)
  rw [hy'.rightLim_eq_sInf, hy.rightLim_eq_sInf]
  have hne : (Set.Ioi q).Nonempty := ⟨t, hq⟩
  apply le_antisymm
  · refine le_csInf (Set.Nonempty.image _ hne) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hmin_gt : q < min r t := lt_min hr hq
    have hbd : BddBelow ((fun s ↦ y (min s t)) '' Set.Ioi q) := by
      refine ⟨y (min q t), ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact hy (min_le_min hs.le le_rfl)
    calc
      sInf ((fun s ↦ y (min s t)) '' Set.Ioi q)
          ≤ y (min (min r t) t) := by
            refine csInf_le hbd ?_
            exact ⟨min r t, hmin_gt, rfl⟩
      _ = y (min r t) := by rw [min_assoc, min_self]
      _ ≤ y r := hy (min_le_left r t)
  · refine le_csInf (Set.Nonempty.image _ hne) ?_
    rintro _ ⟨r, hr, rfl⟩
    have hmin_gt : q < min r t := lt_min hr hq
    have hbd : BddBelow (y '' Set.Ioi q) := by
      refine ⟨y q, ?_⟩
      rintro _ ⟨s, hs, rfl⟩
      exact hy hs.le
    have hmin_gt : q < min r t := lt_min hr hq
    calc
      sInf (y '' Set.Ioi q) ≤ y (min r t) := csInf_le hbd ⟨min r t, hmin_gt, rfl⟩

private lemma pathInverse_stopped_lt_iff {y : ℝ≥0 → ℝ} (hy : Monotone y) {t : ℝ≥0} (ht : 0 < t)
    {u : ℝ≥0} {a : WithTop ℝ≥0} (ha : a ≤ (t : WithTop ℝ≥0)) :
    Kallenberg.Internal.Feller.pathInverse (fun s ↦ y (min s t)) u < a ↔
      Kallenberg.Internal.Feller.pathInverse y u < a := by
  have hy' : Monotone fun s ↦ y (min s t) := fun a b hab ↦ hy (min_le_min hab le_rfl)
  have h0 : Function.rightLim (fun s ↦ y (min s t)) 0 = Function.rightLim y 0 :=
    rightLim_stopped_of_lt hy ht
  rw [Kallenberg.Internal.Feller.pathInverse_lt_iff hy' u a, Kallenberg.Internal.Feller.pathInverse_lt_iff hy u a]
  constructor
  · rintro ⟨n, hna, hval⟩
    refine ⟨n, hna, ?_⟩
    have hnt : TopologicalSpace.denseSeq ℝ≥0 n < t := by
      have hlt := lt_of_lt_of_le hna ha
      exact WithTop.coe_lt_coe.mp hlt
    rw [← rightLim_stopped_of_lt hy hnt, ← h0]
    exact hval
  · rintro ⟨n, hna, hval⟩
    refine ⟨n, hna, ?_⟩
    have hnt : TopologicalSpace.denseSeq ℝ≥0 n < t := by
      have hlt := lt_of_lt_of_le hna ha
      exact WithTop.coe_lt_coe.mp hlt
    rw [rightLim_stopped_of_lt hy hnt, h0]
    exact hval

private lemma exists_coe_between {x y : WithTop ℝ≥0} (hxy : x < y) (hy : y ≠ ⊤) :
    ∃ a : ℝ≥0, x < (a : WithTop ℝ≥0) ∧ (a : WithTop ℝ≥0) < y := by
  cases y with
  | top => exact absurd rfl hy
  | coe y0 =>
    cases x with
    | top => exact absurd hxy (not_lt_of_ge le_top)
    | coe x0 =>
      have hx0y0 : x0 < y0 := by exact_mod_cast hxy
      obtain ⟨a, ha1, ha2⟩ := exists_between hx0y0
      exact ⟨a, by exact_mod_cast ha1, by exact_mod_cast ha2⟩

private lemma pathInverse_stopped_eq_of_le {y : ℝ≥0 → ℝ} (hy : Monotone y) {t t' u : ℝ≥0}
    (htt : t < t') (hγ : Kallenberg.Internal.Feller.pathInverse y u ≤ (t : WithTop ℝ≥0)) :
    Kallenberg.Internal.Feller.pathInverse (fun s ↦ y (min s t')) u =
      Kallenberg.Internal.Feller.pathInverse y u := by
  have ht'pos : 0 < t' := lt_of_le_of_lt zero_le htt
  have htt' : (t : WithTop ℝ≥0) < (t' : WithTop ℝ≥0) := by exact_mod_cast htt
  have hy' : Monotone fun s ↦ y (min s t') := fun a b hab ↦ hy (min_le_min hab le_rfl)
  set γ := Kallenberg.Internal.Feller.pathInverse y u with hγdef
  set γ' := Kallenberg.Internal.Feller.pathInverse (fun s ↦ y (min s t')) u with hγ'def
  have hγ_lt_t' : γ < (t' : WithTop ℝ≥0) := lt_of_le_of_lt hγ htt'
  have hγ'_lt_t' : γ' < (t' : WithTop ℝ≥0) :=
    (pathInverse_stopped_lt_iff hy ht'pos (le_refl _)).mpr hγ_lt_t'
  have heq_lt : ∀ {a : WithTop ℝ≥0}, a ≤ (t' : WithTop ℝ≥0) → (γ' < a ↔ γ < a) :=
    fun ha ↦ pathInverse_stopped_lt_iff hy ht'pos ha
  apply le_antisymm
  · by_contra hle
    have hlt : γ < γ' := lt_of_not_ge hle
    obtain ⟨a, hγa, haγ'⟩ := exists_coe_between hlt (ne_top_of_lt hγ'_lt_t')
    have ha_t' : (a : WithTop ℝ≥0) ≤ (t' : WithTop ℝ≥0) := le_of_lt (lt_trans haγ' hγ'_lt_t')
    have hγ'a : γ' < (a : WithTop ℝ≥0) := (heq_lt ha_t').mpr hγa
    exact not_lt_of_ge hγ'a.le haγ'
  · by_contra hle
    have hlt : γ' < γ := lt_of_not_ge hle
    obtain ⟨a, hγ'a, haγ⟩ := exists_coe_between hlt (ne_top_of_lt hγ_lt_t')
    have ha_t' : (a : WithTop ℝ≥0) ≤ (t' : WithTop ℝ≥0) :=
      le_of_lt (haγ.trans (lt_of_le_of_lt hγ htt'))
    have hγa : γ < (a : WithTop ℝ≥0) := (heq_lt ha_t').mp hγ'a
    exact (lt_asymm hγa haγ)

private lemma pathInverse_stopped_gt_of_gt {y : ℝ≥0 → ℝ} (hy : Monotone y) {t t' u : ℝ≥0}
    (htt : t < t') (hγ : (t : WithTop ℝ≥0) < Kallenberg.Internal.Feller.pathInverse y u) :
    (t : WithTop ℝ≥0) < Kallenberg.Internal.Feller.pathInverse (fun s ↦ y (min s t')) u := by
  have ht'pos : 0 < t' := lt_of_le_of_lt zero_le htt
  have htt' : (t : WithTop ℝ≥0) < (t' : WithTop ℝ≥0) := by exact_mod_cast htt
  set γ := Kallenberg.Internal.Feller.pathInverse y u with hγdef
  set γ' := Kallenberg.Internal.Feller.pathInverse (fun s ↦ y (min s t')) u with hγ'def
  let m : WithTop ℝ≥0 := min γ (t' : WithTop ℝ≥0)
  have htm : (t : WithTop ℝ≥0) < m := lt_min hγ htt'
  have hm_ne_top : m ≠ ⊤ := ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_right _ _)
  obtain ⟨a, hta, ham⟩ := exists_coe_between htm hm_ne_top
  have ha_t' : (a : WithTop ℝ≥0) ≤ (t' : WithTop ℝ≥0) :=
    le_of_lt (lt_of_lt_of_le ham (min_le_right _ _))
  have haγ : (a : WithTop ℝ≥0) < γ := lt_of_lt_of_le ham (min_le_left _ _)
  have hnot : ¬ γ < (a : WithTop ℝ≥0) := not_lt_of_ge haγ.le
  have hnot' : ¬ γ' < (a : WithTop ℝ≥0) := by
    rwa [pathInverse_stopped_lt_iff hy ht'pos ha_t']
  exact lt_of_lt_of_le hta (le_of_not_gt hnot')

private lemma pathInverse_stopped_le_or_top {y : ℝ≥0 → ℝ} (hy : Monotone y) (t u : ℝ≥0) :
    Kallenberg.Internal.Feller.pathInverse (fun s ↦ y (min s t)) u = ⊤ ∨
      Kallenberg.Internal.Feller.pathInverse (fun s ↦ y (min s t)) u ≤ (t : WithTop ℝ≥0) := by
  have hy' : Monotone fun s ↦ y (min s t) := fun a b hab ↦ hy (min_le_min hab le_rfl)
  let S : Set ℝ≥0 := {q : ℝ≥0 | (u : ℝ) < Function.rightLim (fun s ↦ y (min s t)) q -
      Function.rightLim (fun s ↦ y (min s t)) 0}
  change sInf ((fun q : ℝ≥0 ↦ (q : WithTop ℝ≥0)) '' S) = ⊤ ∨
    sInf ((fun q : ℝ≥0 ↦ (q : WithTop ℝ≥0)) '' S) ≤ (t : WithTop ℝ≥0)
  by_cases hne : S.Nonempty
  · right
    obtain ⟨q, hq⟩ := hne
    have htS : t ∈ S := by
      have hle : Function.rightLim (fun s ↦ y (min s t)) q ≤
          Function.rightLim (fun s ↦ y (min s t)) t := by
        rcases le_total q t with hqt | hqt
        · exact hy'.rightLim hqt
        · rw [rightLim_stopped_of_ge hy hqt, rightLim_stopped_of_ge hy le_rfl]
      exact lt_of_lt_of_le hq (sub_le_sub_right hle _)
    exact sInf_le ⟨t, htS, rfl⟩
  · left
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, WithTop.sInf_empty]

/-! ### The weighted functional -/

section WeightedFunctional

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {Q : Kernel E (ContinuousPath E)} {A : ℝ≥0 → ContinuousPath E → ℝ}

private noncomputable def adaptedMonotoneVersion
    (hA : IsContinuousPathAdditiveFunctional Q A) (N : ℕ) :
    ℝ≥0 → ContinuousPath E → ℝ :=
  Classical.choose (exists_adapted_monotone_version hA.adapted N)

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma adaptedMonotoneVersion_adapted
    (hA : IsContinuousPathAdditiveFunctional Q A) (N : ℕ) :
    Adapted (Filtration.pathRightCont (S := E) Continuous) (adaptedMonotoneVersion hA N) :=
  (Classical.choose_spec (exists_adapted_monotone_version hA.adapted N)).1

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma adaptedMonotoneVersion_mono
    (hA : IsContinuousPathAdditiveFunctional Q A) (N : ℕ) (ω : ContinuousPath E) :
    Monotone fun t ↦ adaptedMonotoneVersion hA N t ω :=
  (Classical.choose_spec (exists_adapted_monotone_version hA.adapted N)).2.1 ω

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma adaptedMonotoneVersion_nonneg_le
    (hA : IsContinuousPathAdditiveFunctional Q A) (N : ℕ) (t : ℝ≥0) (ω : ContinuousPath E) :
    0 ≤ adaptedMonotoneVersion hA N t ω ∧ adaptedMonotoneVersion hA N t ω ≤ (N : ℝ) :=
  (Classical.choose_spec (exists_adapted_monotone_version hA.adapted N)).2.2.1 t ω

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma adaptedMonotoneVersion_eq_of_regular
    (hA : IsContinuousPathAdditiveFunctional Q A) (N : ℕ) (ω : ContinuousPath E)
    (h0 : A 0 ω = 0) (hm : Monotone fun t ↦ A t ω) (hc : Continuous fun t ↦ A t ω)
    (t : ℝ≥0) :
    adaptedMonotoneVersion hA N t ω = min (A t ω) (N : ℝ) :=
  (Classical.choose_spec (exists_adapted_monotone_version hA.adapted N)).2.2.2 ω h0 hm hc t

private noncomputable def truncatedWeightedOccup
    (hA : IsContinuousPathAdditiveFunctional Q A) (g : E → ℝ≥0) (N : ℕ) (t : ℝ≥0)
    (ω : ContinuousPath E) : ℝ≥0∞ :=
  ∫⁻ s in Set.Iic t, (g (ω.1 s) : ℝ≥0∞) ∂pathMeasure (fun u ↦ adaptedMonotoneVersion hA N u ω)

private noncomputable def weightedFunctional
    (hA : IsContinuousPathAdditiveFunctional Q A) (g : E → ℝ≥0) (t : ℝ≥0)
    (ω : ContinuousPath E) : ℝ :=
  (⨆ N : ℕ, truncatedWeightedOccup hA g N t ω).toReal

private noncomputable def weightedPath
    (g : E → ℝ≥0) (A : ℝ≥0 → ContinuousPath E → ℝ) (t : ℝ≥0)
    (ω : ContinuousPath E) : ℝ :=
  (∫⁻ s in Set.Ioc 0 t, (g (ω.1 s) : ℝ≥0∞) ∂pathMeasure (fun u ↦ A u ω)).toReal

omit [SecondCountableTopology E] in
private lemma measurable_weight_coeff {g : E → ℝ≥0} (hg : Measurable g) (ω : ContinuousPath E) :
    Measurable fun s : ℝ≥0 ↦ (g (ω.1 s) : ℝ≥0∞) :=
  measurable_coe_nnreal_ennreal.comp (hg.comp ω.2.measurable)

omit [SecondCountableTopology E] in
private lemma truncatedWeightedOccup_eq_lintegral_inverse
    (hA : IsContinuousPathAdditiveFunctional Q A) (g : E → ℝ≥0) (hg : Measurable g)
    (N : ℕ) (t : ℝ≥0) (ω : ContinuousPath E) :
    truncatedWeightedOccup hA g N t ω =
      ∫⁻ u : ℝ≥0, {u | Kallenberg.Internal.Feller.pathInverse
          (fun s ↦ adaptedMonotoneVersion hA N s ω) u ≤ (t : WithTop ℝ≥0)}.indicator
        (fun u ↦ (g (ω.1 ((Kallenberg.Internal.Feller.pathInverse
          (fun s ↦ adaptedMonotoneVersion hA N s ω) u).untopD 0)) : ℝ≥0∞)) u
        ∂lebesgueNNReal := by
  set y : ℝ≥0 → ℝ := fun s ↦ adaptedMonotoneVersion hA N s ω
  have hy : Monotone y := adaptedMonotoneVersion_mono hA N ω
  have hk : Measurable fun s : ℝ≥0 ↦ (g (ω.1 s) : ℝ≥0∞) := measurable_weight_coeff hg ω
  let h : ℝ≥0 → ℝ≥0∞ := (Set.Iic t).indicator fun s ↦ (g (ω.1 s) : ℝ≥0∞)
  have hh : Measurable h := hk.indicator measurableSet_Iic
  have h1 : truncatedWeightedOccup hA g N t ω = ∫⁻ s, h s ∂pathMeasure y := by
    rw [truncatedWeightedOccup, ← lintegral_indicator measurableSet_Iic]
  rw [h1, Kallenberg.Internal.Feller.lintegral_pathMeasure_eq hy hh]
  refine lintegral_congr fun u ↦ ?_
  by_cases hmem1 : u ∈ {s : ℝ≥0 | Kallenberg.Internal.Feller.pathInverse y s ≠ ⊤}
  · have hne : Kallenberg.Internal.Feller.pathInverse y u ≠ ⊤ := hmem1
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne
    have hu : WithTop.untopD 0 (Kallenberg.Internal.Feller.pathInverse y u) = r := by
      rw [← hr]
      rfl
    by_cases hrt : r ≤ t
    · have hmem2 : u ∈ {s : ℝ≥0 | Kallenberg.Internal.Feller.pathInverse y s ≤ (t : WithTop ℝ≥0)} := by
        show Kallenberg.Internal.Feller.pathInverse y u ≤ (t : WithTop ℝ≥0)
        rw [← hr]
        exact_mod_cast hrt
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
      simp [h, hu, hrt]
    · have hmem2 : u ∉ {s : ℝ≥0 | Kallenberg.Internal.Feller.pathInverse y s ≤ (t : WithTop ℝ≥0)} := by
        show ¬ Kallenberg.Internal.Feller.pathInverse y u ≤ (t : WithTop ℝ≥0)
        rw [← hr]
        intro hc
        exact hrt (WithTop.coe_le_coe.mp hc)
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hmem2]
      simp [h, hu, hrt]
  · have htop : Kallenberg.Internal.Feller.pathInverse y u = ⊤ := by
      by_contra hne
      exact hmem1 hne
    have hmem2 : u ∉ {s : ℝ≥0 | Kallenberg.Internal.Feller.pathInverse y s ≤ (t : WithTop ℝ≥0)} := by
      show ¬ Kallenberg.Internal.Feller.pathInverse y u ≤ (t : WithTop ℝ≥0)
      rw [htop]
      exact WithTop.not_top_le_coe t
    rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2]

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma lintegral_inverse_eq_stopped
    (hA : IsContinuousPathAdditiveFunctional Q A) (g : E → ℝ≥0)
    (N : ℕ) {t t' : ℝ≥0} (htt : t < t') (ω : ContinuousPath E) :
    ∫⁻ u : ℝ≥0, {u | Kallenberg.Internal.Feller.pathInverse
        (fun s ↦ adaptedMonotoneVersion hA N s ω) u ≤ (t : WithTop ℝ≥0)}.indicator
      (fun u ↦ (g (ω.1 ((Kallenberg.Internal.Feller.pathInverse
        (fun s ↦ adaptedMonotoneVersion hA N s ω) u).untopD 0)) : ℝ≥0∞)) u
      ∂lebesgueNNReal
      = ∫⁻ u : ℝ≥0, {u | Kallenberg.Internal.Feller.pathInverse
          (fun s ↦ adaptedMonotoneVersion hA N (min s t') ω) u ≤ (t : WithTop ℝ≥0)}.indicator
        (fun u ↦ (g (ω.1 ((Kallenberg.Internal.Feller.pathInverse
          (fun s ↦ adaptedMonotoneVersion hA N (min s t') ω) u).untopD 0)) : ℝ≥0∞)) u
        ∂lebesgueNNReal := by
  set y : ℝ≥0 → ℝ := fun s ↦ adaptedMonotoneVersion hA N s ω
  have hy : Monotone y := adaptedMonotoneVersion_mono hA N ω
  change ∫⁻ u : ℝ≥0, {u | Kallenberg.Internal.Feller.pathInverse y u ≤ (t : WithTop ℝ≥0)}.indicator
      (fun u ↦ (g (ω.1 ((Kallenberg.Internal.Feller.pathInverse y u).untopD 0)) : ℝ≥0∞)) u
      ∂lebesgueNNReal
      = ∫⁻ u : ℝ≥0, {u | Kallenberg.Internal.Feller.pathInverse (fun s ↦ y (min s t')) u ≤
          (t : WithTop ℝ≥0)}.indicator
        (fun u ↦ (g (ω.1 ((Kallenberg.Internal.Feller.pathInverse (fun s ↦ y (min s t')) u).untopD 0)) :
          ℝ≥0∞)) u ∂lebesgueNNReal
  refine lintegral_congr fun u ↦ ?_
  by_cases hle : Kallenberg.Internal.Feller.pathInverse y u ≤ (t : WithTop ℝ≥0)
  · have heq : Kallenberg.Internal.Feller.pathInverse (fun s ↦ y (min s t')) u =
        Kallenberg.Internal.Feller.pathInverse y u :=
      pathInverse_stopped_eq_of_le hy htt hle
    have hmem1 : u ∈ {s : ℝ≥0 | Kallenberg.Internal.Feller.pathInverse y s ≤ (t : WithTop ℝ≥0)} := hle
    have hmem2 : u ∈ {s : ℝ≥0 | Kallenberg.Internal.Feller.pathInverse (fun s ↦ y (min s t')) s ≤
        (t : WithTop ℝ≥0)} := by
      show Kallenberg.Internal.Feller.pathInverse (fun s ↦ y (min s t')) u ≤ (t : WithTop ℝ≥0)
      rw [heq]
      exact hle
    rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2]
    simp [heq]
  · have hgt : (t : WithTop ℝ≥0) < Kallenberg.Internal.Feller.pathInverse y u := lt_of_not_ge hle
    have hgt' : (t : WithTop ℝ≥0) <
        Kallenberg.Internal.Feller.pathInverse (fun s ↦ y (min s t')) u :=
      pathInverse_stopped_gt_of_gt hy htt hgt
    have hnot' : ¬ Kallenberg.Internal.Feller.pathInverse (fun s ↦ y (min s t')) u ≤
        (t : WithTop ℝ≥0) := not_le_of_gt hgt'
    have hmem1 : u ∉ {s : ℝ≥0 | Kallenberg.Internal.Feller.pathInverse y s ≤ (t : WithTop ℝ≥0)} := hle
    have hmem2 : u ∉ {s : ℝ≥0 | Kallenberg.Internal.Feller.pathInverse (fun s ↦ y (min s t')) s ≤
        (t : WithTop ℝ≥0)} := hnot'
    rw [Set.indicator_of_notMem hmem1, Set.indicator_of_notMem hmem2]

omit [SecondCountableTopology E] in
private lemma measurable_truncatedWeightedOccup_of_lt
    (hA : IsContinuousPathAdditiveFunctional Q A) (g : E → ℝ≥0) (hg : Measurable g)
    (N : ℕ) {t t' : ℝ≥0} (htt : t < t') :
    Measurable[Filtration.pathRightCont (S := E) Continuous t']
      (truncatedWeightedOccup hA g N t) := by
  let stoppedSpace : MeasurableSpace (ContinuousPath E) := Filtration.pathRightCont (S := E) Continuous t'
  let Y : ℝ≥0 → ContinuousPath E → ℝ := adaptedMonotoneVersion hA N
  have hYadapted : Adapted (Filtration.pathRightCont (S := E) Continuous) Y :=
    adaptedMonotoneVersion_adapted hA N
  have hYmono : ∀ ω, Monotone fun s ↦ Y s ω := adaptedMonotoneVersion_mono hA N
  let Y' : ℝ≥0 → ContinuousPath E → ℝ := fun s ω ↦ Y (min s t') ω
  have hY'mono : ∀ ω, Monotone fun s ↦ Y' s ω := by
    intro ω a b hab
    exact hYmono ω (min_le_min hab le_rfl)
  have hY'meas : ∀ s, Measurable (Y' s) := by
    intro s
    have h : Measurable[Filtration.pathRightCont (S := E) Continuous (min s t')] (Y (min s t')) :=
      hYadapted (min s t')
    exact h.mono ((Filtration.pathRightCont (S := E) Continuous).mono (min_le_right s t')) le_rfl
  let γ' : ℝ≥0 × ContinuousPath E → WithTop ℝ≥0 :=
    fun p ↦ Kallenberg.Internal.Feller.pathInverse (fun s ↦ Y' s p.2) p.1
  have hγ' : Measurable γ' :=
    Kallenberg.Internal.Feller.measurable_pathInverse (m := Filtration.pathRightCont (S := E) Continuous t')
      hY'mono hY'meas
  let ev : ℝ≥0 → ContinuousPath E → E := fun s ω ↦ ω.1 (min s t')
  have hev_cont : ∀ ω : ContinuousPath E, Continuous fun s : ℝ≥0 ↦ ev s ω := by
    intro ω
    exact ω.2.comp (continuous_id.min continuous_const)
  have hev_meas : ∀ s : ℝ≥0, Measurable (ev s) := by
    intro s
    have h : Measurable[Filtration.pathRightCont (S := E) Continuous (min s t')]
        (fun ω : ContinuousPath E ↦ ω.1 (min s t')) :=
      adapted_pathRightCont (min s t')
    exact h.mono ((Filtration.pathRightCont (S := E) Continuous).mono (min_le_right s t')) le_rfl
  have huncurry : Measurable (Function.uncurry ev) :=
    measurable_uncurry_of_continuous_of_measurable
      (m := Filtration.pathRightCont (S := E) Continuous t') hev_cont hev_meas
  have hmin_stopped : ∀ p : ℝ≥0 × ContinuousPath E,
      min ((γ' p).untopD 0) t' = (γ' p).untopD 0 := by
    intro p
    have h := pathInverse_stopped_le_or_top (y := fun s ↦ Y s p.2) (hYmono p.2) t' p.1
    change γ' p = ⊤ ∨ γ' p ≤ (t' : WithTop ℝ≥0) at h
    rcases h with htop | hle
    · rw [htop, WithTop.untopD_top]
      simp
    · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top (WithTop.coe_ne_top) hle)
      have hrle : r ≤ t' := by
        rw [← hr] at hle
        exact WithTop.coe_le_coe.mp hle
      rw [← hr]
      change min r t' = r
      exact min_eq_left hrle
  have he : Measurable (fun p : ℝ≥0 × ContinuousPath E ↦ p.2.1 ((γ' p).untopD 0)) := by
    have hγ'0 : Measurable (fun p : ℝ≥0 × ContinuousPath E ↦ (γ' p).untopD 0) := hγ'.untopD 0
    have hpair : Measurable (fun p : ℝ≥0 × ContinuousPath E ↦ ((γ' p).untopD 0, p.2)) :=
      hγ'0.prodMk measurable_snd
    have hcomp := huncurry.comp hpair
    convert hcomp using 1
    funext p
    simp only [Function.comp_apply, Function.uncurry, ev]
    rw [hmin_stopped p]
  let I : ℝ≥0 × ContinuousPath E → ℝ≥0∞ :=
    fun p ↦ {p | γ' p ≤ (t : WithTop ℝ≥0)}.indicator
      (fun p ↦ (g (p.2.1 ((γ' p).untopD 0)) : ℝ≥0∞)) p
  have hset : MeasurableSet {p : ℝ≥0 × ContinuousPath E | γ' p ≤ (t : WithTop ℝ≥0)} :=
    hγ' measurableSet_Iic
  have hI : Measurable I := by
    have hgE : Measurable (fun p : ℝ≥0 × ContinuousPath E ↦ (g (p.2.1 ((γ' p).untopD 0)) : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp (hg.comp he)
    exact hgE.indicator hset
  have hInt : Measurable (fun ω : ContinuousPath E ↦ ∫⁻ u : ℝ≥0, I (u, ω) ∂lebesgueNNReal) := by
    have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
    exact hI.lintegral_prod_left' (μ := lebesgueNNReal)
  have heq : (fun ω : ContinuousPath E ↦ truncatedWeightedOccup hA g N t ω) =
      fun ω : ContinuousPath E ↦ ∫⁻ u : ℝ≥0, I (u, ω) ∂lebesgueNNReal := by
    funext ω
    rw [truncatedWeightedOccup_eq_lintegral_inverse hA g hg N t ω,
      lintegral_inverse_eq_stopped hA g N htt ω]
    rfl
  change Measurable (fun ω : ContinuousPath E ↦ truncatedWeightedOccup hA g N t ω)
  rw [heq]
  exact hInt

omit [SecondCountableTopology E] in
private lemma measurable_truncatedWeightedOccup
    (hA : IsContinuousPathAdditiveFunctional Q A) (g : E → ℝ≥0) (hg : Measurable g)
    (N : ℕ) (t : ℝ≥0) :
    Measurable[Filtration.pathRightCont (S := E) Continuous t]
      (truncatedWeightedOccup hA g N t) := by
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath E)) :=
    Filtration.pathRightCont (S := E) Continuous
  have hright : 𝓕 t = ⨅ j : {j : ℝ≥0 // t < j}, 𝓕 j.1 := by
    have : 𝓕.IsRightContinuous := by
      unfold 𝓕 Filtration.pathRightCont
      infer_instance
    have hrc : 𝓕.rightCont = 𝓕 := Filtration.IsRightContinuous.eq
    calc
      𝓕 t = 𝓕.rightCont t := by rw [hrc]
      _ = ⨅ j : {j : ℝ≥0 // t < j}, 𝓕 j.1 := by
        rw [Filtration.rightCont_eq]
        simp [iInf_subtype]
  intro s hs
  rw [hright, MeasurableSpace.measurableSet_iInf]
  intro j
  exact measurable_truncatedWeightedOccup_of_lt hA g hg N j.2 hs

omit [SecondCountableTopology E] in
private lemma weightedFunctional_adapted
    (hA : IsContinuousPathAdditiveFunctional Q A) (g : E → ℝ≥0) (hg : Measurable g) :
    Adapted (Filtration.pathRightCont (S := E) Continuous) (weightedFunctional hA g) := by
  intro t
  have h1 : Measurable[Filtration.pathRightCont (S := E) Continuous t]
      (fun ω : ContinuousPath E ↦ ⨆ N : ℕ, truncatedWeightedOccup hA g N t ω) :=
    Measurable.iSup fun N ↦ measurable_truncatedWeightedOccup hA g hg N t
  exact ENNReal.measurable_toReal.comp h1

private lemma pathMeasure_const_zero : pathMeasure (fun _ : ℝ≥0 ↦ (0 : ℝ)) = 0 := by
  refine (pathMeasure_eq_of_Ioc (a := fun _ : ℝ≥0 ↦ (0 : ℝ)) (fun _ _ _ ↦ le_rfl) continuous_const
    (ν := 0) ?_ ?_)
  · simp
  · intro t
    simp

private lemma setLIntegral_Iic_eq_Ioc {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a)
    (t : ℝ≥0) (k : ℝ≥0 → ℝ≥0∞) :
    ∫⁻ s in Set.Iic t, k s ∂pathMeasure a = ∫⁻ s in Set.Ioc 0 t, k s ∂pathMeasure a := by
  have hsing : pathMeasure a {0} = 0 :=
    Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero ha hac.isRightContinuous
  have hae : Set.Iic t =ᵐ[pathMeasure a] Set.Ioc 0 t := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (by rw [hsing])
      intro s hs
      simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, Set.mem_singleton_iff] at hs ⊢
      have hs0 : ¬ 0 < s := fun h ↦ hs.2 ⟨h, hs.1⟩
      exact le_antisymm (le_of_not_gt hs0) zero_le
    · have hempty : Set.Ioc 0 t \ Set.Iic t = ∅ := by
        ext s
        simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, hst⟩, hnot⟩
        exact hnot hst
      rw [hempty, measure_empty]
  exact setLIntegral_congr hae

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma truncatedWeightedOccup_le_weightedOccup
    (hA : IsContinuousPathAdditiveFunctional Q A) (g : E → ℝ≥0) (N : ℕ)
    (ω : ContinuousPath E) (h0 : A 0 ω = 0) (hm : Monotone fun t ↦ A t ω)
    (hc : Continuous fun t ↦ A t ω) (t : ℝ≥0) :
    truncatedWeightedOccup hA g N t ω ≤
      ∫⁻ s in Set.Ioc 0 t, (g (ω.1 s) : ℝ≥0∞) ∂pathMeasure (fun u ↦ A u ω) := by
  by_cases hN0 : N = 0
  · subst N
    have hY : ∀ u, adaptedMonotoneVersion hA 0 u ω = 0 := by
      intro u
      have h : adaptedMonotoneVersion hA 0 u ω = min (A u ω) (0 : ℝ) := by
        simpa using adaptedMonotoneVersion_eq_of_regular hA 0 ω h0 hm hc u
      have hA_nonneg : 0 ≤ A u ω := by
        have := hm (show (0 : ℝ≥0) ≤ u from zero_le)
        simpa [h0] using this
      rw [h, min_eq_right hA_nonneg]
    have hpath : (fun u ↦ adaptedMonotoneVersion hA 0 u ω) = fun _ : ℝ≥0 ↦ (0 : ℝ) :=
      funext hY
    rw [truncatedWeightedOccup, hpath, pathMeasure_const_zero]
    simp
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
    have hY : (fun u ↦ adaptedMonotoneVersion hA N u ω) = fun u ↦ min (A u ω) (N : ℝ) := by
      funext u
      exact adaptedMonotoneVersion_eq_of_regular hA N ω h0 hm hc u
    have hpath : pathMeasure (fun u ↦ adaptedMonotoneVersion hA N u ω) =
        (pathMeasure (fun u ↦ A u ω)).restrict {u : ℝ≥0 | A u ω ≤ (N : ℝ)} := by
      rw [hY]
      exact pathMeasure_min hm hc h0 (by exact_mod_cast hNpos)
    rw [truncatedWeightedOccup, hpath]
    have hres : ∫⁻ s in Set.Iic t, (g (ω.1 s) : ℝ≥0∞)
          ∂((pathMeasure (fun u ↦ A u ω)).restrict {u : ℝ≥0 | A u ω ≤ (N : ℝ)}) =
        ∫⁻ s in (Set.Iic t ∩ {u : ℝ≥0 | A u ω ≤ (N : ℝ)}), (g (ω.1 s) : ℝ≥0∞)
          ∂pathMeasure (fun u ↦ A u ω) := by
      rw [← Measure.restrict_restrict (μ := pathMeasure (fun u ↦ A u ω)) (s := Set.Iic t)
        (t := {u : ℝ≥0 | A u ω ≤ (N : ℝ)}) measurableSet_Iic]
    rw [hres]
    calc
      ∫⁻ s in (Set.Iic t ∩ {u : ℝ≥0 | A u ω ≤ (N : ℝ)}), (g (ω.1 s) : ℝ≥0∞)
          ∂pathMeasure (fun u ↦ A u ω)
          ≤ ∫⁻ s in Set.Iic t, (g (ω.1 s) : ℝ≥0∞) ∂pathMeasure (fun u ↦ A u ω) :=
            lintegral_mono_set Set.inter_subset_left
      _ = ∫⁻ s in Set.Ioc 0 t, (g (ω.1 s) : ℝ≥0∞) ∂pathMeasure (fun u ↦ A u ω) :=
            setLIntegral_Iic_eq_Ioc hm hc t _

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma exists_truncatedWeightedOccup_eq_weightedOccup
    (hA : IsContinuousPathAdditiveFunctional Q A) (g : E → ℝ≥0)
    (ω : ContinuousPath E) (h0 : A 0 ω = 0) (hm : Monotone fun t ↦ A t ω)
    (hc : Continuous fun t ↦ A t ω) (t : ℝ≥0) :
    ∃ N : ℕ, truncatedWeightedOccup hA g N t ω =
      ∫⁻ s in Set.Ioc 0 t, (g (ω.1 s) : ℝ≥0∞) ∂pathMeasure (fun u ↦ A u ω) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (A t ω)
  refine ⟨max M 1, ?_⟩
  have hNpos : 0 < max M 1 := by omega
  have hNge : A t ω ≤ ((max M 1 : ℕ) : ℝ) := by
    have hle : (M : ℝ) ≤ ((max M 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left M 1
    exact hM.trans hle
  have hY : (fun u ↦ adaptedMonotoneVersion hA (max M 1) u ω) =
      fun u ↦ min (A u ω) (((max M 1 : ℕ)) : ℝ) := by
    funext u
    exact adaptedMonotoneVersion_eq_of_regular hA (max M 1) ω h0 hm hc u
  have hpath : pathMeasure (fun u ↦ adaptedMonotoneVersion hA (max M 1) u ω) =
      (pathMeasure (fun u ↦ A u ω)).restrict
        {u : ℝ≥0 | A u ω ≤ (((max M 1 : ℕ)) : ℝ)} := by
    rw [hY]
    exact pathMeasure_min hm hc h0 (by exact_mod_cast hNpos)
  rw [truncatedWeightedOccup, hpath]
  have hres : ∫⁻ s in Set.Iic t, (g (ω.1 s) : ℝ≥0∞)
        ∂((pathMeasure (fun u ↦ A u ω)).restrict
          {u : ℝ≥0 | A u ω ≤ (((max M 1 : ℕ)) : ℝ)}) =
      ∫⁻ s in (Set.Iic t ∩ {u : ℝ≥0 | A u ω ≤ (((max M 1 : ℕ)) : ℝ)}),
        (g (ω.1 s) : ℝ≥0∞) ∂pathMeasure (fun u ↦ A u ω) := by
    rw [← Measure.restrict_restrict (μ := pathMeasure (fun u ↦ A u ω)) (s := Set.Iic t)
      (t := {u : ℝ≥0 | A u ω ≤ (((max M 1 : ℕ)) : ℝ)}) measurableSet_Iic]
  rw [hres]
  have hinter : Set.Iic t ∩ {u : ℝ≥0 | A u ω ≤ (((max M 1 : ℕ)) : ℝ)} = Set.Iic t := by
    ext s
    constructor
    · intro h; exact h.1
    · intro hs
      refine ⟨hs, ?_⟩
      exact le_trans (hm hs) hNge
  rw [hinter, setLIntegral_Iic_eq_Ioc hm hc t]

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma weightedFunctional_eq_weightedPath_of_regular
    (hA : IsContinuousPathAdditiveFunctional Q A) (g : E → ℝ≥0)
    (ω : ContinuousPath E) (h0 : A 0 ω = 0) (hm : Monotone fun t ↦ A t ω)
    (hc : Continuous fun t ↦ A t ω) (t : ℝ≥0) :
    weightedFunctional hA g t ω = weightedPath g A t ω := by
  set L : ℝ≥0∞ := ∫⁻ s in Set.Ioc 0 t, (g (ω.1 s) : ℝ≥0∞) ∂pathMeasure (fun u ↦ A u ω)
  have hL : L = ∫⁻ s in Set.Ioc 0 t, (g (ω.1 s) : ℝ≥0∞) ∂pathMeasure (fun u ↦ A u ω) := rfl
  have hupper : ∀ N : ℕ, truncatedWeightedOccup hA g N t ω ≤ L :=
    fun N ↦ truncatedWeightedOccup_le_weightedOccup hA g N ω h0 hm hc t
  obtain ⟨N, hN⟩ := exists_truncatedWeightedOccup_eq_weightedOccup hA g ω h0 hm hc t
  have hsup : (⨆ N : ℕ, truncatedWeightedOccup hA g N t ω) = L := by
    apply le_antisymm
    · exact iSup_le hupper
    · rw [hL, ← hN]
      exact le_iSup (fun N : ℕ ↦ truncatedWeightedOccup hA g N t ω) N
  rw [weightedFunctional, weightedPath, hsup]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma weightedOccup_lt_top_of_bounded
    (g : E → ℝ≥0) (hb : ∃ C, ∀ y, g y ≤ C)
    (ω : ContinuousPath E) (h0 : A 0 ω = 0) (hm : Monotone fun t ↦ A t ω)
    (hc : Continuous fun t ↦ A t ω) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, (g (ω.1 s) : ℝ≥0∞) ∂pathMeasure (fun u ↦ A u ω) < ⊤ := by
  obtain ⟨C, hC⟩ := hb
  have hbound : ∀ s : ℝ≥0, (g (ω.1 s) : ℝ≥0∞) ≤ (C : ℝ≥0∞) := fun s ↦ by
    exact_mod_cast hC (ω.1 s)
  calc
    ∫⁻ s in Set.Ioc 0 t, (g (ω.1 s) : ℝ≥0∞) ∂pathMeasure (fun u ↦ A u ω)
        ≤ ∫⁻ s in Set.Ioc 0 t, (C : ℝ≥0∞) ∂pathMeasure (fun u ↦ A u ω) :=
          lintegral_mono fun s ↦ hbound s
    _ = (C : ℝ≥0∞) * (pathMeasure (fun u ↦ A u ω) (Set.Ioc 0 t)) := by
          rw [setLIntegral_const]
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (A t ω - A 0 ω) := by
          rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hm hc.isRightContinuous).1 0 t]
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (A t ω) := by rw [h0, sub_zero]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top

omit [SecondCountableTopology E] in
private lemma weightedPath_regular_properties
    (g : E → ℝ≥0) (hg : Measurable g) (hb : ∃ C, ∀ y, g y ≤ C)
    (ω : ContinuousPath E) (h0 : A 0 ω = 0) (hm : Monotone fun t ↦ A t ω)
    (hc : Continuous fun t ↦ A t ω) :
    Monotone (fun t ↦ weightedPath g A t ω) ∧
      Continuous (fun t ↦ weightedPath g A t ω) ∧
      weightedPath g A 0 ω = 0 ∧
      pathMeasure (fun t ↦ weightedPath g A t ω) =
        (pathMeasure (fun u ↦ A u ω)).withDensity (fun s ↦ (g (ω.1 s) : ℝ≥0∞)) := by
  have hk : Measurable fun s : ℝ≥0 ↦ (g (ω.1 s) : ℝ≥0∞) := measurable_weight_coeff hg ω
  have hfin : ∀ t, ∫⁻ s in Set.Ioc 0 t, (g (ω.1 s) : ℝ≥0∞)
      ∂pathMeasure (fun u ↦ A u ω) < ⊤ :=
    fun t ↦ weightedOccup_lt_top_of_bounded g hb ω h0 hm hc t
  have h := pathMeasure_setLIntegral hm hc hk hfin
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

omit [SecondCountableTopology E] in
private lemma weightedPath_add_of_shift
    (g : E → ℝ≥0) (hg : Measurable g) (hb : ∃ C, ∀ y, g y ≤ C)
    (s t : ℝ≥0) (ω : ContinuousPath E)
    (h0 : A 0 ω = 0) (hm : Monotone fun r ↦ A r ω) (hc : Continuous fun r ↦ A r ω)
    (h0s : A 0 (ω.shift s) = 0) (hms : Monotone fun r ↦ A r (ω.shift s))
    (hcs : Continuous fun r ↦ A r (ω.shift s))
    (hshift : ∀ r : ℝ≥0, A r (ω.shift s) = A (s + r) ω - A s ω) :
    weightedPath g A (s + t) ω = weightedPath g A s ω + weightedPath g A t (ω.shift s) := by
  let kω : ℝ≥0 → ℝ≥0∞ := fun u ↦ (g (ω.1 u) : ℝ≥0∞)
  let ks : ℝ≥0 → ℝ≥0∞ := fun u ↦ (g ((ω.shift s).1 u) : ℝ≥0∞)
  let μω : Measure ℝ≥0 := pathMeasure (fun u ↦ A u ω)
  let μs : Measure ℝ≥0 := pathMeasure (fun u ↦ A u (ω.shift s))
  have hkω : Measurable kω := measurable_weight_coeff hg ω
  have hsplit : Set.Ioc (0 : ℝ≥0) (s + t) = Set.Ioc 0 s ∪ Set.Ioc s (s + t) := by
    ext u
    simp only [Set.mem_Ioc, Set.mem_union]
    constructor
    · rintro ⟨h0u, hus⟩
      rcases lt_or_ge s u with hsu | husle
      · exact Or.inr ⟨hsu, hus⟩
      · exact Or.inl ⟨h0u, husle⟩
    · rintro (⟨h0u, hus⟩ | ⟨hsu, hut⟩)
      · exact ⟨h0u, le_trans hus (le_add_of_nonneg_right zero_le)⟩
      · exact ⟨lt_of_le_of_lt zero_le hsu, hut⟩
  have hdisj : Disjoint (Set.Ioc 0 s) (Set.Ioc s (s + t)) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    rw [Set.mem_Ioc] at hu1 hu2
    exact (not_lt_of_ge hu1.2) hu2.1
  have hshift_int :
      ∫⁻ u in Set.Ioc s (s + t), kω u ∂μω =
        ∫⁻ u in Set.Ioc 0 t, ks u ∂μs := by
    have h := Kallenberg.Internal.LocalTime.lintegral_pathMeasure_shift_Ioc hm hc s t (g := kω) hkω
    rw [← h]
    have hfun : (fun u : ℝ≥0 ↦ A (s + u) ω - A s ω) = fun u ↦ A u (ω.shift s) := by
      funext u
      exact (hshift u).symm
    rw [hfun]
    change ∫⁻ u in Set.Ioc 0 t, kω (s + u) ∂pathMeasure (fun u ↦ A u (ω.shift s)) =
      ∫⁻ u in Set.Ioc 0 t, ks u ∂pathMeasure (fun u ↦ A u (ω.shift s))
    refine lintegral_congr fun u ↦ ?_
    change (g (ω.1 (s + u)) : ℝ≥0∞) = (g ((ω.shift s).1 u) : ℝ≥0∞)
    congr 2
    change ω.1 (s + u) = ω.1 (u + s)
    rw [add_comm]
  have hIoc :
      ∫⁻ u in Set.Ioc 0 (s + t), kω u ∂μω =
        ∫⁻ u in Set.Ioc 0 s, kω u ∂μω + ∫⁻ u in Set.Ioc 0 t, ks u ∂μs := by
    rw [hsplit, lintegral_union measurableSet_Ioc hdisj, hshift_int]
  have hfin1 : ∫⁻ u in Set.Ioc 0 s, kω u ∂μω < ⊤ :=
    weightedOccup_lt_top_of_bounded g hb ω h0 hm hc s
  have hfin2 : ∫⁻ u in Set.Ioc 0 t, ks u ∂μs < ⊤ :=
    weightedOccup_lt_top_of_bounded g hb (ω.shift s) h0s hms hcs t
  have htoReal := ENNReal.toReal_add (ne_of_lt hfin1) (ne_of_lt hfin2)
  change (∫⁻ u in Set.Ioc 0 (s + t), kω u ∂μω).toReal =
    (∫⁻ u in Set.Ioc 0 s, kω u ∂μω).toReal + (∫⁻ u in Set.Ioc 0 t, ks u ∂μs).toReal
  rw [hIoc, htoReal]

omit [SecondCountableTopology E] in
private lemma weightedFunctional_ae_regular
    (hA : IsContinuousPathAdditiveFunctional Q A) (g : E → ℝ≥0)
    (hg : Measurable g) (hb : ∃ C, ∀ y, g y ≤ C) :
    (∀ x, ∀ᵐ ω ∂Q x, weightedFunctional hA g 0 ω = 0) ∧
    (∀ x, ∀ᵐ ω ∂Q x, Monotone fun t ↦ weightedFunctional hA g t ω) ∧
    (∀ x, ∀ᵐ ω ∂Q x, Continuous fun t ↦ weightedFunctional hA g t ω) ∧
    (∀ x, ∀ᵐ ω ∂Q x, pathMeasure (fun t ↦ weightedFunctional hA g t ω) =
      (pathMeasure fun t ↦ A t ω).withDensity fun t ↦ (g (ω.1 t) : ℝ≥0∞)) := by
  have hreg : ∀ x, ∀ᵐ ω ∂Q x,
      A 0 ω = 0 ∧ Monotone (fun t ↦ A t ω) ∧ Continuous (fun t ↦ A t ω) := by
    intro x
    filter_upwards [hA.ae_zero x, hA.ae_monotone x, hA.ae_continuous x] with ω h0 hm hc
    exact ⟨h0, hm, hc⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    filter_upwards [hreg x] with ω h
    rw [weightedFunctional_eq_weightedPath_of_regular hA g ω h.1 h.2.1 h.2.2 0]
    exact (weightedPath_regular_properties g hg hb ω h.1 h.2.1 h.2.2).2.2.1
  · intro x
    filter_upwards [hreg x] with ω h
    rw [show (fun t ↦ weightedFunctional hA g t ω) = fun t ↦ weightedPath g A t ω from
      funext fun t ↦ weightedFunctional_eq_weightedPath_of_regular hA g ω h.1 h.2.1 h.2.2 t]
    exact (weightedPath_regular_properties g hg hb ω h.1 h.2.1 h.2.2).1
  · intro x
    filter_upwards [hreg x] with ω h
    rw [show (fun t ↦ weightedFunctional hA g t ω) = fun t ↦ weightedPath g A t ω from
      funext fun t ↦ weightedFunctional_eq_weightedPath_of_regular hA g ω h.1 h.2.1 h.2.2 t]
    exact (weightedPath_regular_properties g hg hb ω h.1 h.2.1 h.2.2).2.1
  · intro x
    filter_upwards [hreg x] with ω h
    rw [show (fun t ↦ weightedFunctional hA g t ω) = fun t ↦ weightedPath g A t ω from
      funext fun t ↦ weightedFunctional_eq_weightedPath_of_regular hA g ω h.1 h.2.1 h.2.2 t]
    exact (weightedPath_regular_properties g hg hb ω h.1 h.2.1 h.2.2).2.2.2

omit [SecondCountableTopology E] in
private lemma weightedFunctional_ae_add
    (hA : IsContinuousPathAdditiveFunctional Q A) (g : E → ℝ≥0)
    (hg : Measurable g) (hb : ∃ C, ∀ y, g y ≤ C) (x : E) (s : ℝ≥0) :
    ∀ᵐ ω ∂Q x, ∀ t : ℝ≥0, (s : WithTop ℝ≥0) < ⊤ →
      weightedFunctional hA g (s + t) ω =
        weightedFunctional hA g s ω + weightedFunctional hA g t (ω.shift s) := by
  filter_upwards [hA.ae_zero x, hA.ae_monotone x, hA.ae_continuous x, regular_shift hA x s]
    with ω h0 hm hc hsh
  intro t _
  have hslt : (s : WithTop ℝ≥0) < (fun _ : ContinuousPath E ↦ (⊤ : WithTop ℝ≥0)) ω :=
    WithTop.coe_lt_top s
  rcases hsh hslt with ⟨⟨h0s, hms, hcs⟩, hshift⟩
  rw [weightedFunctional_eq_weightedPath_of_regular hA g ω h0 hm hc (s + t),
    weightedFunctional_eq_weightedPath_of_regular hA g ω h0 hm hc s,
    weightedFunctional_eq_weightedPath_of_regular hA g (ω.shift s) h0s hms hcs t]
  exact weightedPath_add_of_shift g hg hb s t ω h0 hm hc h0s hms hcs hshift

omit [SecondCountableTopology E] in
private lemma isContinuousPathAdditiveFunctional_weightedFunctional
    (hA : IsContinuousPathAdditiveFunctional Q A) (g : E → ℝ≥0)
    (hg : Measurable g) (hb : ∃ C, ∀ y, g y ≤ C) :
    IsContinuousPathAdditiveFunctional Q (weightedFunctional hA g) := by
  have hreg := weightedFunctional_ae_regular hA g hg hb
  exact {
    adapted := weightedFunctional_adapted hA g hg
    ae_zero := hreg.1
    ae_monotone := hreg.2.1
    ae_continuous := hreg.2.2.1
    ae_eq_of_lifetime_le := fun x ↦
      ae_of_all _ fun ω s t hs _ ↦ absurd hs (WithTop.not_top_le_coe s)
    ae_add := weightedFunctional_ae_add hA g hg hb
  }

private lemma revuzMeasure_weightedFunctional_eq_withDensity
    (hQ : IsTranslationFamily Q) (hA : IsContinuousPathAdditiveFunctional Q A)
    (g : E → ℝ≥0) (hg : Measurable g)
    (hB : IsContinuousPathAdditiveFunctional Q (weightedFunctional hA g))
    (hdensity : ∀ x, ∀ᵐ ω ∂Q x, pathMeasure (fun t ↦ weightedFunctional hA g t ω) =
      (pathMeasure fun t ↦ A t ω).withDensity fun t ↦ (g (ω.1 t) : ℝ≥0∞))
    (μ : Measure E) :
    revuzMeasure μ Q (fun t ω ↦ ω.1 t) (weightedFunctional hA g) =
      (revuzMeasure μ Q (fun t ω ↦ ω.1 t) A).withDensity fun y ↦ (g y : ℝ≥0∞) := by
  let X : ℝ≥0 → ContinuousPath E → E := fun t ω ↦ ω.1 t
  have hcoeg : Measurable fun y : E ↦ (g y : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp hg
  apply Measure.ext
  intro D hD
  let f1 : E → ℝ≥0∞ := D.indicator fun _ ↦ (1 : ℝ≥0∞)
  let f2 : E → ℝ≥0∞ := D.indicator fun y ↦ (g y : ℝ≥0∞)
  have hf1 : Measurable f1 := measurable_const.indicator hD
  have hf2 : Measurable f2 := hcoeg.indicator hD
  have hinner : ∀ x : E,
      ∫⁻ ω, ∫⁻ t in Set.Iic 1, f1 (ω.1 t)
          ∂pathMeasure (fun t ↦ weightedFunctional hA g t ω) ∂Q x =
        ∫⁻ ω, ∫⁻ t in Set.Iic 1, f2 (ω.1 t)
          ∂pathMeasure (fun t ↦ A t ω) ∂Q x := by
    intro x
    refine lintegral_congr_ae ?_
    filter_upwards [hdensity x] with ω hω
    have hk : Measurable fun t : ℝ≥0 ↦ (g (ω.1 t) : ℝ≥0∞) := measurable_weight_coeff hg ω
    have hf1w : Measurable fun t : ℝ≥0 ↦ f1 (ω.1 t) := hf1.comp ω.2.measurable
    rw [hω, setLIntegral_withDensity_eq_setLIntegral_mul (pathMeasure fun t ↦ A t ω)
      hk hf1w measurableSet_Iic]
    refine setLIntegral_congr_fun measurableSet_Iic fun t _ => ?_
    simp only [f1, f2, Pi.mul_apply]
    by_cases hmem : ω.1 t ∈ D <;> simp [hmem]
  calc
    revuzMeasure μ Q X (weightedFunctional hA g) D
        = ∫⁻ y, f1 y ∂revuzMeasure μ Q X (weightedFunctional hA g) := by
            rw [← lintegral_indicator_one hD]
            rfl
    _ = ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, f1 (ω.1 t)
          ∂pathMeasure (fun t ↦ weightedFunctional hA g t ω) ∂Q x ∂μ :=
            lintegral_revuzMeasure_of_isTranslationFamily hQ hB hf1
    _ = ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, f2 (ω.1 t)
          ∂pathMeasure (fun t ↦ A t ω) ∂Q x ∂μ := by
            rw [lintegral_congr hinner]
    _ = ∫⁻ y, f2 y ∂revuzMeasure μ Q X A :=
            (lintegral_revuzMeasure_of_isTranslationFamily hQ hA hf2).symm
    _ = ∫⁻ y in D, (g y : ℝ≥0∞) ∂revuzMeasure μ Q X A := by
            simp only [f2]
            rw [lintegral_indicator hD]
    _ = (revuzMeasure μ Q X A).withDensity (fun y : E ↦ (g y : ℝ≥0∞)) D := by
            rw [withDensity_apply _ hD]

/-- [kallenberg2021], before Lemma 29.20: for a translation family of laws on continuous paths, a
continuous additive functional `A`, and a bounded measurable `g : E → ℝ≥0`, there is a continuous
additive functional `B` whose path measure is the path measure of `A` weighted by `g` along the
path, and whose Revuz measure is the Revuz measure of `A` weighted by `g`. -/
theorem exists_weighted
    (hQ : IsTranslationFamily Q) (hA : IsContinuousPathAdditiveFunctional Q A)
    {g : E → ℝ≥0} (hg : Measurable g) (hb : ∃ C, ∀ y, g y ≤ C) :
    ∃ B : ℝ≥0 → ContinuousPath E → ℝ,
      IsContinuousPathAdditiveFunctional Q B ∧
      (∀ x, ∀ᵐ ω ∂Q x, pathMeasure (fun t ↦ B t ω) =
        (pathMeasure fun t ↦ A t ω).withDensity fun t ↦ (g (ω.1 t) : ℝ≥0∞)) ∧
      ∀ μ : Measure E, revuzMeasure μ Q (fun t ω ↦ ω.1 t) B =
        (revuzMeasure μ Q (fun t ω ↦ ω.1 t) A).withDensity fun y ↦ (g y : ℝ≥0∞) := by
  refine ⟨weightedFunctional hA g, ?_, ?_, ?_⟩
  · exact isContinuousPathAdditiveFunctional_weightedFunctional hA g hg hb
  · exact (weightedFunctional_ae_regular hA g hg hb).2.2.2
  · intro μ
    exact revuzMeasure_weightedFunctional_eq_withDensity hQ hA g hg
      (isContinuousPathAdditiveFunctional_weightedFunctional hA g hg hb)
      (weightedFunctional_ae_regular hA g hg hb).2.2.2 μ

omit [SecondCountableTopology E] in
private lemma weightedFunctional_ae_forall_add
    (hA : IsContinuousPathAdditiveFunctional Q A) (g : E → ℝ≥0)
    (hg : Measurable g) (hb : ∃ C, ∀ y, g y ≤ C)
    (hforall : ∀ x, ∀ᵐ ω ∂Q x, ∀ s t : ℝ≥0, (s : WithTop ℝ≥0) < ⊤ →
      A (s + t) ω = A s ω + A t (ω.shift s))
    (x : E) :
    ∀ᵐ ω ∂Q x, ∀ s t : ℝ≥0, (s : WithTop ℝ≥0) < ⊤ →
      weightedFunctional hA g (s + t) ω =
        weightedFunctional hA g s ω + weightedFunctional hA g t (ω.shift s) := by
  filter_upwards [hA.ae_zero x, hA.ae_monotone x, hA.ae_continuous x, hforall x]
    with ω h0 hm hc hadd
  intro s t _
  have hs_shift_zero : A 0 (ω.shift s) = 0 := by
    have h := hadd s 0 (WithTop.coe_lt_top s)
    simp only [add_zero] at h
    linarith
  have hs_shift_mono : Monotone fun u ↦ A u (ω.shift s) := by
    intro u v huv
    have h := hadd s v (WithTop.coe_lt_top s)
    have h' := hadd s u (WithTop.coe_lt_top s)
    have huv' : A (s + u) ω ≤ A (s + v) ω := hm (add_le_add_right huv s)
    linarith
  have hs_shift_cont : Continuous fun u ↦ A u (ω.shift s) := by
    have hcomp : Continuous fun u : ℝ≥0 ↦ A (s + u) ω :=
      hc.comp (continuous_const.add continuous_id)
    have hfun : (fun u ↦ A u (ω.shift s)) = fun u ↦ A (s + u) ω - A s ω := by
      funext u
      have h := hadd s u (WithTop.coe_lt_top s)
      linarith
    rw [hfun]
    exact hcomp.sub continuous_const
  have hshift : ∀ r : ℝ≥0, A r (ω.shift s) = A (s + r) ω - A s ω := by
    intro r
    have h := hadd s r (WithTop.coe_lt_top s)
    linarith
  rw [weightedFunctional_eq_weightedPath_of_regular hA g ω h0 hm hc (s + t),
    weightedFunctional_eq_weightedPath_of_regular hA g ω h0 hm hc s,
    weightedFunctional_eq_weightedPath_of_regular hA g (ω.shift s) hs_shift_zero
      hs_shift_mono hs_shift_cont t]
  exact weightedPath_add_of_shift g hg hb s t ω h0 hm hc hs_shift_zero
    hs_shift_mono hs_shift_cont hshift

/-- [kallenberg2021], before Lemma 29.20: if `A` is a perfect continuous additive functional of a
translation family of laws on continuous paths, then its weighted functional by a bounded measurable
`g` is perfect as well, and it has the path-measure density and Revuz measure of `exists_weighted`.
-/
theorem exists_weighted_isPerfectAdditiveFunctional
    (hQ : IsTranslationFamily Q)
    (hA : IsPerfectAdditiveFunctional Q (Filtration.pathRightCont Continuous) ContinuousPath.shift
      (fun _ ↦ ⊤) A)
    {g : E → ℝ≥0} (hg : Measurable g) (hb : ∃ C, ∀ y, g y ≤ C) :
    ∃ B : ℝ≥0 → ContinuousPath E → ℝ,
      IsPerfectAdditiveFunctional Q (Filtration.pathRightCont Continuous) ContinuousPath.shift
        (fun _ ↦ ⊤) B ∧
      (∀ x, ∀ᵐ ω ∂Q x, pathMeasure (fun t ↦ B t ω) =
        (pathMeasure fun t ↦ A t ω).withDensity fun t ↦ (g (ω.1 t) : ℝ≥0∞)) ∧
      ∀ μ : Measure E, revuzMeasure μ Q (fun t ω ↦ ω.1 t) B =
        (revuzMeasure μ Q (fun t ω ↦ ω.1 t) A).withDensity fun y ↦ (g y : ℝ≥0∞) := by
  have hAcaf : IsContinuousPathAdditiveFunctional Q A := hA.toIsContinuousAdditiveFunctional
  have hB := isContinuousPathAdditiveFunctional_weightedFunctional hAcaf g hg hb
  have hreg := weightedFunctional_ae_regular hAcaf g hg hb
  have hperf : IsPerfectAdditiveFunctional Q (Filtration.pathRightCont Continuous) ContinuousPath.shift
      (fun _ ↦ ⊤) (weightedFunctional hAcaf g) := {
    toIsContinuousAdditiveFunctional := hB
    ae_forall_add := weightedFunctional_ae_forall_add hAcaf g hg hb hA.ae_forall_add
  }
  refine ⟨weightedFunctional hAcaf g, hperf, hreg.2.2.2, fun μ ↦ ?_⟩
  exact revuzMeasure_weightedFunctional_eq_withDensity hQ hAcaf g hg hB hreg.2.2.2 μ

end WeightedFunctional

end Kallenberg.Internal.LocalTime
