/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.PathFunctionalMeasurability

/-! # Auxiliary results

Continuity of the time spent above zero and of the first time of the maximum.

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval symmDiff

/-- Continuity at a point for a named topology `t` on the source. -/
local notation "ContinuousAt[" t "]" => @ContinuousAt _ _ t _

namespace Kallenberg.Internal.FunctionalConvergence

private lemma measurable_apply (x : CadlagMap I ℝ) : Measurable x :=
  measurable_cadlagMap_eval_prod.comp (measurable_id.prodMk measurable_const)

private lemma abs_positiveTime_sub_le (x y : CadlagMap I ℝ) {δ : ℝ} (h : ∀ t, dist (y t) (x t) < δ) :
    |CadlagMap.positiveTime y - CadlagMap.positiveTime x| ≤
      volume.real {t : I | -δ < x t ∧ x t ≤ δ} := by
  have hmy : MeasurableSet {t : I | 0 < y t} := measurableSet_lt measurable_const (measurable_apply y)
  have hmx : MeasurableSet {t : I | 0 < x t} := measurableSet_lt measurable_const (measurable_apply x)
  change |volume.real {t : I | 0 < y t} - volume.real {t : I | 0 < x t}| ≤ _
  refine (abs_measureReal_sub_le_measureReal_symmDiff hmy.nullMeasurableSet hmx.nullMeasurableSet).trans (measureReal_mono ?_)
  intro t ht
  have ht' := h t
  rw [Real.dist_eq] at ht'
  have hyx : y t - x t < δ := (abs_lt.1 ht').2
  have hxy : x t - y t < δ := by
    have := (abs_lt.1 ht').1
    linarith
  simp only [Set.mem_symmDiff, Set.mem_ofPred_eq] at ht ⊢
  rcases ht with ⟨hy, hx⟩ | ⟨hx, hy⟩
  · push Not at hx
    constructor <;> linarith
  · push Not at hy
    constructor <;> linarith

private lemma tendsto_measure_zeroBand (x : CadlagMap I ℝ) :
    Tendsto (fun n : ℕ ↦ volume {t : I |
      -(1 / ((n : ℝ) + 1)) < x t ∧ x t ≤ 1 / ((n : ℝ) + 1)}) atTop
      (𝓝 (volume {t : I | x t = 0})) := by
  let B : ℕ → Set I := fun n ↦ {t : I |
    -(1 / ((n : ℝ) + 1)) < x t ∧ x t ≤ 1 / ((n : ℝ) + 1)}
  have hmeas (n : ℕ) : MeasurableSet (B n) :=
    (measurableSet_lt measurable_const (measurable_apply x)).inter
      (measurableSet_le (measurable_apply x) measurable_const)
  have hanti : Antitone B := by
    intro n m hnm t ht
    have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := Nat.one_div_le_one_div hnm
    exact ⟨(neg_le_neg hle).trans_lt ht.1, ht.2.trans hle⟩
  have hinter : (⋂ n, B n) = {t : I | x t = 0} := by
    ext t
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, B]
    constructor
    · intro h
      have hup : x t ≤ 0 := ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
        (Eventually.of_forall fun n ↦ (h n).2)
      have hneg : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
      have hlow : 0 ≤ x t := le_of_tendsto hneg (Eventually.of_forall fun n ↦ (h n).1.le)
      exact le_antisymm hup hlow
    · intro ht n
      have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      rw [ht]
      exact ⟨by linarith, hn.le⟩
  have h := tendsto_measure_iInter_atTop (μ := (volume : Measure I))
    (fun n ↦ (hmeas n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [← hinter]
  exact h

/-- [kallenberg2021], Lemma 22.12, first functional: the time spent in `(0, ∞)` is continuous at
`x`, for the uniform norm, iff the set of the zeros of `x` has Lebesgue measure `0`. -/
theorem continuousAt_positiveTime_iff (x : CadlagMap I ℝ) :
    ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] CadlagMap.positiveTime x ↔
      volume {t : I | x t = 0} = 0 := by
  constructor
  · intro hcont
    by_contra hzero
    have hzpos : 0 < volume.real {t : I | x t = 0} :=
      ENNReal.toReal_pos hzero (measure_ne_top _ _)
    obtain ⟨δ, hδ, hclose⟩ := continuousAt_locallyUniformTopology_iff.1 hcont (volume.real {t : I | x t = 0}) hzpos
    let y : CadlagMap I ℝ := ⟨fun t ↦ x t + δ / 2, x.isCadlag.add IsCadlag.const⟩
    have hydist : ∀ t, dist (y t) (x t) < δ := by
      intro t
      change dist (x t + δ / 2) (x t) < δ
      rw [Real.dist_eq]
      have : x t + δ / 2 - x t = δ / 2 := by ring
      rw [this, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have hsub : {t : I | 0 < x t} ∪ {t : I | x t = 0} ⊆ {t : I | 0 < y t} := by
      intro t ht
      rcases ht with ht | ht
      · change 0 < x t + δ / 2
        change 0 < x t at ht
        linarith
      · change 0 < x t + δ / 2
        change x t = 0 at ht
        linarith
    have hdisj : Disjoint {t : I | 0 < x t} {t : I | x t = 0} := by
      refine Set.disjoint_left.2 ?_
      intro t ht ht0
      change 0 < x t at ht
      change x t = 0 at ht0
      linarith
    have hmzero : MeasurableSet {t : I | x t = 0} := measurableSet_eq_fun (measurable_apply x) measurable_const
    have hunion : volume.real ({t : I | 0 < x t} ∪ {t : I | x t = 0}) =
        CadlagMap.positiveTime x + volume.real {t : I | x t = 0} :=
      measureReal_union hdisj hmzero
    have hmono := measureReal_mono hsub (measure_ne_top (volume : Measure I) _)
    change volume.real ({t : I | 0 < x t} ∪ {t : I | x t = 0}) ≤ CadlagMap.positiveTime y at hmono
    have hge : volume.real {t : I | x t = 0} ≤ CadlagMap.positiveTime y - CadlagMap.positiveTime x := by
      rw [hunion] at hmono
      linarith
    exact (not_lt_of_ge (hge.trans (le_abs_self _))) (hclose y hydist)
  · intro hzero
    rw [continuousAt_locallyUniformTopology_iff]
    intro ε hε
    have htend := tendsto_measure_zeroBand x
    rw [hzero] at htend
    have htendReal : Tendsto (fun n : ℕ ↦ volume.real {t : I |
        -(1 / ((n : ℝ) + 1)) < x t ∧ x t ≤ 1 / ((n : ℝ) + 1)}) atTop (𝓝 0) := by
      change Tendsto (ENNReal.toReal ∘ fun n : ℕ ↦ volume {t : I |
        -(1 / ((n : ℝ) + 1)) < x t ∧ x t ≤ 1 / ((n : ℝ) + 1)}) atTop (𝓝 0)
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend
    obtain ⟨n, hn⟩ := (htendReal.eventually (Iio_mem_nhds hε)).exists
    refine ⟨1 / ((n : ℝ) + 1), Nat.one_div_pos_of_nat, fun y hy ↦ ?_⟩
    exact (abs_positiveTime_sub_le x y hy).trans_lt hn

private lemma abs_iSup_sub_le (x y : CadlagMap I ℝ) {η : ℝ}
    (h : ∀ t, dist (y t) (x t) < η) : |(⨆ t, y t) - (⨆ t, x t)| ≤ η := by
  have hpoint (t : I) : |y t - x t| ≤ η := by
    simpa only [Real.dist_eq] using (h t).le
  apply abs_le.2
  constructor
  · have hle : (⨆ t, x t) ≤ (⨆ t, y t) + η := by
      refine ciSup_le fun t ↦ ?_
      have ht := (abs_le.1 (hpoint t)).1
      have hs := le_ciSup (isBounded_range_cadlagMap y).bddAbove t
      linarith
    linarith
  · have hle : (⨆ t, y t) ≤ (⨆ t, x t) + η := by
      refine ciSup_le fun t ↦ ?_
      have ht := (abs_le.1 (hpoint t)).2
      have hs := le_ciSup (isBounded_range_cadlagMap x).bddAbove t
      linarith
    linarith

private lemma leftLim_add_continuous (x : CadlagMap I ℝ) (φ : I → ℝ) (hφ : Continuous φ)
    (a : ℝ) (t : I) :
    Function.leftLim (fun s ↦ x s + a * φ s) t = Function.leftLim x t + a * φ t := by
  rcases eq_or_neBot (𝓝[<] t) with ht | ht
  · rw [leftLim_eq_of_eq_bot _ ht, leftLim_eq_of_eq_bot _ ht]
  · exact leftLim_eq_of_tendsto
      ((x.isCadlag.tendsto_nhdsLT_leftLim t).add
        (tendsto_const_nhds.mul hφ.continuousAt.continuousWithinAt))

private lemma abs_max_leftLim_sub_le (x y : CadlagMap I ℝ) {η : ℝ}
    (h : ∀ t, dist (y t) (x t) < η) (t : I) :
    |max (y t) (Function.leftLim y t) - max (x t) (Function.leftLim x t)| ≤ η := by
  have hpoint (s : I) : |y s - x s| ≤ η := by
    simpa only [Real.dist_eq] using (h s).le
  have hleft : |Function.leftLim y t - Function.leftLim x t| ≤ η := by
    rcases eq_or_neBot (𝓝[<] t) with ht | ht
    · rw [leftLim_eq_of_eq_bot _ ht, leftLim_eq_of_eq_bot _ ht]
      exact hpoint t
    · have htend : Tendsto (fun s ↦ |y s - x s|) (𝓝[<] t)
          (𝓝 |Function.leftLim y t - Function.leftLim x t|) := by
        simpa only [Real.norm_eq_abs] using
          ((y.isCadlag.tendsto_nhdsLT_leftLim t).sub (x.isCadlag.tendsto_nhdsLT_leftLim t)).norm
      exact le_of_tendsto htend (Eventually.of_forall hpoint)
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (hpoint t) hleft)

private lemma exists_sub_iSup_gap (x : CadlagMap I ℝ) (t₀ : I)
    (hunique : ∀ t : I, (∀ s : I, max (x s) (Function.leftLim x s) ≤
      max (x t) (Function.leftLim x t)) → t = t₀)
    {ε : ℝ} (_hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : I, ε ≤ dist t t₀ →
      max (x t) (Function.leftLim x t) ≤ (⨆ s, x s) - c := by
  let F : Set I := {t : I | ε ≤ dist t t₀}
  have hcompact : IsCompact F :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  by_cases hF : F.Nonempty
  · obtain ⟨u, huF, hu⟩ := UpperSemicontinuousOn.exists_isMaxOn hF hcompact
      ((upperSemicontinuous_max_leftLim x).upperSemicontinuousOn F)
    have hu_ne : max (x u) (Function.leftLim x u) ≠ ⨆ s, x s := by
      intro hgu
      have hut : u = t₀ := hunique u fun s ↦ (max_leftLim_le_iSup x s).trans_eq hgu.symm
      subst u
      change ε ≤ dist t₀ t₀ at huF
      exact (not_le_of_gt _hε) (by simpa using huF)
    have hlt : max (x u) (Function.leftLim x u) < ⨆ s, x s :=
      lt_of_le_of_ne (max_leftLim_le_iSup x u) hu_ne
    refine ⟨((⨆ s, x s) - max (x u) (Function.leftLim x u)) / 2,
      half_pos (sub_pos.2 hlt), fun t ht ↦ ?_⟩
    have hgt : max (x t) (Function.leftLim x t) ≤ max (x u) (Function.leftLim x u) := hu ht
    linarith
  · exact ⟨1, zero_lt_one, fun t ht ↦ (hF ⟨t, ht⟩).elim⟩

private lemma continuousAt_firstMaximumTime_of_unique (x : CadlagMap I ℝ) (t₀ : I)
    (hunique : ∀ t : I, (∀ s : I, max (x s) (Function.leftLim x s) ≤
      max (x t) (Function.leftLim x t)) → t = t₀) :
    ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] CadlagMap.firstMaximumTime x := by
  rw [continuousAt_locallyUniformTopology_iff]
  intro ε hε
  obtain ⟨c, hc, hgap⟩ := exists_sub_iSup_gap x t₀ hunique hε
  refine ⟨c / 3, by positivity, fun y hy ↦ ?_⟩
  have hmaxloc : ∀ t : I, max (y t) (Function.leftLim y t) = (⨆ s, y s) → dist t t₀ < ε := by
    intro t ht
    by_contra! hfar
    have henv := abs_max_leftLim_sub_le x y hy t
    have hsup := abs_iSup_sub_le x y hy
    have henv' := (abs_le.1 henv).2
    have hsup' := (abs_le.1 hsup).1
    have hgap' := hgap t hfar
    have hlt : max (y t) (Function.leftLim y t) < ⨆ s, y s := by
      linarith
    exact (ne_of_lt hlt) ht
  obtain ⟨t, ht, hte⟩ := firstMaximumTime_mem y
  obtain ⟨u, hu, hue⟩ := firstMaximumTime_mem x
  have hut : u = t₀ := hunique u fun s ↦ (max_leftLim_le_iSup x s).trans_eq hu.symm
  have hfx : x.firstMaximumTime = (t₀ : ℝ) := by rw [← hue, hut]
  rw [← hte, hfx, ← Real.dist_eq, ← Subtype.dist_eq]
  exact hmaxloc t ht

private lemma not_continuousAt_firstMaximumTime_of_lt (x : CadlagMap I ℝ) {t₁ t₂ : I}
    (ht₁ : max (x t₁) (Function.leftLim x t₁) = ⨆ s, x s)
    (ht₂ : max (x t₂) (Function.leftLim x t₂) = ⨆ s, x s) (h₁₂ : t₁ < t₂) :
    ¬ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] CadlagMap.firstMaximumTime x := by
  intro hcont
  let ρ : ℝ := ((t₂ : ℝ) - (t₁ : ℝ)) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [show (t₁ : ℝ) < t₂ from h₁₂]
  let u : I := ⟨(t₁ : ℝ) + ρ, add_nonneg t₁.2.1 hρ.le, by
    have h2 := t₂.2.2
    dsimp [ρ]
    linarith [show (t₁ : ℝ) < t₂ from h₁₂]⟩
  have hu₂ : u < t₂ := by
    change (t₁ : ℝ) + ρ < (t₂ : ℝ)
    dsimp [ρ]
    linarith [show (t₁ : ℝ) < t₂ from h₁₂]
  let φ : I → ℝ := fun t ↦ max 0 (1 - dist t t₂ / ρ)
  have hφ : Continuous φ := by fun_prop
  have hφ0 (t : I) : 0 ≤ φ t := le_max_left _ _
  have hφ1 (t : I) : φ t ≤ 1 := by
    have hd : 0 ≤ dist t t₂ / ρ := div_nonneg dist_nonneg hρ.le
    exact max_le zero_le_one (by linarith)
  have hφ2 : φ t₂ = 1 := by simp [φ]
  have hφzero {t : I} (ht : t ≤ u) : φ t = 0 := by
    have ht₂ : t < t₂ := ht.trans_lt hu₂
    have hdist : ρ ≤ dist t t₂ := by
      have htval₂ : (t : ℝ) ≤ (t₂ : ℝ) := ht₂.le
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htval₂)]
      have htval : (t : ℝ) ≤ (t₁ : ℝ) + ρ := ht
      dsimp [ρ] at htval ⊢
      linarith
    have hratio : 1 ≤ dist t t₂ / ρ := (le_div_iff₀ hρ).2 (by simpa using hdist)
    exact max_eq_left (by linarith)
  obtain ⟨d, hd, hclose⟩ := continuousAt_locallyUniformTopology_iff.1 hcont ρ hρ
  let y : CadlagMap I ℝ := ⟨fun t ↦ x t + (d / 2) * φ t,
    x.isCadlag.add ((continuous_const.mul hφ).isCadlag)⟩
  have hyclose : ∀ t, dist (y t) (x t) < d := by
    intro t
    change dist (x t + (d / 2) * φ t) (x t) < d
    rw [Real.dist_eq]
    have heq : x t + (d / 2) * φ t - x t = (d / 2) * φ t := by ring
    rw [heq, abs_of_nonneg (mul_nonneg (half_pos hd).le (hφ0 t))]
    have hmul := mul_le_mul_of_nonneg_left (hφ1 t) (half_pos hd).le
    have hlt := half_lt_self hd
    linarith
  have hyleft (t : I) : Function.leftLim y t = Function.leftLim x t + (d / 2) * φ t :=
    leftLim_add_continuous x φ hφ (d / 2) t
  have hgy2 : max (y t₂) (Function.leftLim y t₂) = (⨆ s, x s) + d / 2 := by
    rw [hyleft]
    change max (x t₂ + (d / 2) * φ t₂) (Function.leftLim x t₂ + (d / 2) * φ t₂) = _
    rw [hφ2, mul_one, max_add_add_right, ht₂]
  have hysup : (⨆ t, y t) = (⨆ s, x s) + d / 2 := by
    apply le_antisymm
    · refine ciSup_le fun t ↦ ?_
      have hxle := le_ciSup (isBounded_range_cadlagMap x).bddAbove t
      have hmul := mul_le_mul_of_nonneg_left (hφ1 t) (half_pos hd).le
      change x t + (d / 2) * φ t ≤ (⨆ s, x s) + d / 2
      linarith
    · rw [← hgy2]
      exact max_leftLim_le_iSup y t₂
  have hnotmax {t : I} (ht : t ≤ u) :
      max (y t) (Function.leftLim y t) ≠ (⨆ s, x s) + d / 2 := by
    rw [hyleft]
    change max (x t + (d / 2) * φ t) (Function.leftLim x t + (d / 2) * φ t) ≠ _
    rw [hφzero ht]
    simp only [mul_zero, add_zero]
    have hxle := max_leftLim_le_iSup x t
    have hd2 : 0 < d / 2 := half_pos hd
    linarith
  obtain ⟨v, hv, hve⟩ := firstMaximumTime_mem y
  have huv : u < v := by
    by_contra! hvu
    exact (hnotmax hvu) (hv.trans hysup)
  have hfx : x.firstMaximumTime ≤ (t₁ : ℝ) := firstMaximumTime_le x ht₁
  have hfy : (u : ℝ) ≤ y.firstMaximumTime := by rw [← hve]; exact huv.le
  have ht1u : (t₁ : ℝ) ≤ (u : ℝ) := by change (t₁ : ℝ) ≤ (t₁ : ℝ) + ρ; linarith
  have hdiff : ρ ≤ y.firstMaximumTime - x.firstMaximumTime := by
    have hρu : (u : ℝ) = (t₁ : ℝ) + ρ := rfl
    rw [hρu] at hfy
    linarith
  exact (not_lt_of_ge (hdiff.trans (le_abs_self _))) (hclose y hyclose)

/-- [kallenberg2021], Lemma 22.12, second functional: the first time of the maximum is continuous at
`x`, for the uniform norm, iff the function `x t ∨ x (t-)` attains its maximum at only one time. -/
theorem continuousAt_firstMaximumTime_iff (x : CadlagMap I ℝ) :
    ContinuousAt[CadlagMap.locallyUniformTopology I ℝ] CadlagMap.firstMaximumTime x ↔
      ∃! t : I, ∀ s : I, max (x s) (Function.leftLim x s) ≤
        max (x t) (Function.leftLim x t) := by
  constructor
  · intro hcont
    obtain ⟨t₁, ht₁, hte₁⟩ := firstMaximumTime_mem x
    have ht₁max : ∀ s : I, max (x s) (Function.leftLim x s) ≤
        max (x t₁) (Function.leftLim x t₁) := fun s ↦
      (max_leftLim_le_iSup x s).trans_eq ht₁.symm
    refine ⟨t₁, ht₁max, fun t₂ ht₂max ↦ ?_⟩
    by_contra hne
    have ht₂ : max (x t₂) (Function.leftLim x t₂) = ⨆ s, x s := by
      apply le_antisymm (max_leftLim_le_iSup x t₂)
      exact ciSup_le fun s ↦ (le_max_left _ _).trans (ht₂max s)
    have hle : t₁ ≤ t₂ := by
      have hf := firstMaximumTime_le x ht₂
      rw [← hte₁] at hf
      exact hf
    have hlt : t₁ < t₂ := lt_of_le_of_ne hle fun h ↦ hne h.symm
    exact not_continuousAt_firstMaximumTime_of_lt x ht₁ ht₂ hlt hcont
  · rintro ⟨t₀, -, hunique⟩
    exact continuousAt_firstMaximumTime_of_unique x t₀ hunique

end Kallenberg.Internal.FunctionalConvergence
