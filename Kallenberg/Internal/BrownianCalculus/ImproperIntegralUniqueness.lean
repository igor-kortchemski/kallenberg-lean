/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral

/-! # Auxiliary results: uniqueness of terminal and improper integrals

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

section ImproperIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

omit [𝓕.IsRightContinuous] in
/-- Convergence almost everywhere along a countably generated filter implies convergence in measure.
-/
theorem tendstoInMeasure_of_tendsto_ae_filter {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Ω → ℝ} {g : Ω → ℝ} (hf : ∀ i, AEStronglyMeasurable (f i) P)
    (hfg : ∀ᵐ ω ∂P, Tendsto (fun i ↦ f i ω) l (𝓝 (g ω))) :
    TendstoInMeasure P f l g := by
  intro ε hε
  rw [Filter.tendsto_iff_seq_tendsto]
  intro u hu
  have hfu : TendstoInMeasure P (fun n ↦ f (u n)) atTop g := by
    refine tendstoInMeasure_of_tendsto_ae (fun n ↦ hf (u n)) ?_
    filter_upwards [hfg] with ω hω
    exact hω.comp hu
  exact hfu ε hε

omit [𝓕.IsRightContinuous] in
/-- If the paths of a process are almost surely continuous and its time slices are almost everywhere
strongly measurable, then it converges to its value at `T` in probability as `t` increases to `T`.
-/
theorem tendstoInMeasure_nhdsLT_of_continuous {T : ℝ≥0} {Y : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, AEStronglyMeasurable (Y t) P)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) :
    TendstoInMeasure P Y (𝓝[<] T) (fun ω ↦ Y T ω) := by
  refine tendstoInMeasure_of_tendsto_ae_filter hmeas ?_
  filter_upwards [hcont] with ω hω
  exact (hω.tendsto T).mono_left nhdsWithin_le_nhds

/-- The terminal stochastic integral `∑_i (U i · M i)_∞` is almost surely unique. -/
private lemma isTerminalIntegral_unique (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type} [Fintype ι]
    {M U : ι → ℝ≥0 → Ω → ℝ} {ξ ξ' : Ω → ℝ}
    (hξ : IsTerminalIntegral 𝓕 P M U ξ) (hξ' : IsTerminalIntegral 𝓕 P M U ξ') :
    ξ =ᵐ[P] ξ' := by
  obtain ⟨J, hJ, hlim⟩ := hξ
  obtain ⟨J', hJ', hlim'⟩ := hξ'
  have hind : ∀ᵐ ω ∂P, ∀ i, ∀ t : ℝ≥0, J i t ω = J' i t ω := by
    rw [ae_all_iff]
    intro i
    exact Kallenberg.isStochasticIntegral_unique h𝓕 (hJ i) (hJ' i)
  filter_upwards [hlim, hlim', hind] with ω hω hω' hωind
  have hsum : (fun t : ℝ≥0 ↦ ∑ i, J i t ω) = fun t ↦ ∑ i, J' i t ω := by
    funext t
    exact Finset.sum_congr rfl fun i _ ↦ hωind i t
  have hω'' : Tendsto (fun t : ℝ≥0 ↦ ∑ i, J i t ω) atTop (𝓝 (ξ' ω)) := by
    rw [hsum]
    exact hω'
  exact tendsto_nhds_unique hω hω''

/-- The improper integral on `[0, T)` is almost surely unique. -/
private lemma isImproperIntegral_unique (h𝓕 : 𝓕.IsCompleteFor P) {T : ℝ≥0} {X V : ℝ≥0 → Ω → ℝ}
    (hT : 0 < T) {ξ ξ' : Ω → ℝ}
    (hξ : IsImproperIntegral 𝓕 P T X V ξ) (hξ' : IsImproperIntegral 𝓕 P T X V ξ') :
    ξ =ᵐ[P] ξ' := by
  obtain ⟨J, hJ, hJlim⟩ := hξ
  obtain ⟨J', hJ', hJ'lim⟩ := hξ'
  have hagree_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < T → J t ω = J' t ω := by
    have h := (Kallenberg.before_unique (ζ := fun _ : Ω ↦ (T : WithTop ℝ≥0)) (X := X)
      (Y := fun _ _ ↦ 0) (V := V) (C := fun _ _ ↦ 0) (C' := fun _ _ ↦ 0)
      (I := J) (I' := J') h𝓕).2 hJ hJ'
    simpa only [WithTop.coe_lt_coe] using h
  have hev : ∀ᶠ t : ℝ≥0 in 𝓝[<] T, J t =ᵐ[P] J' t := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Iio T)] with t ht
    filter_upwards [hagree_ae] with ω hω
    exact hω t ht
  have hleft : ∀ᶠ t : ℝ≥0 in 𝓝[<] T, J' t =ᵐ[P] J t := by
    filter_upwards [hev] with t ht using ht.symm
  have hJlim' : TendstoInMeasure P J (𝓝[<] T) ξ' :=
    TendstoInMeasure.congr' hleft EventuallyEq.rfl hJ'lim
  have : NeBot (𝓝[<] T) := nhdsLT_neBot_of_exists_lt ⟨0, hT⟩
  exact tendstoInMeasure_ae_unique hJlim hJlim'

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The times `T - T / (n + 2)` announce the constant time `T`. -/
private lemma isAnnouncedBy_const (T : ℝ≥0) (hT : 0 < T) :
    IsAnnouncedBy 𝓕 P (fun _ : Ω ↦ (T : WithTop ℝ≥0))
      (fun n _ ↦ ((T - T / ((n : ℝ≥0) + 2) : ℝ≥0) : WithTop ℝ≥0)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact isStoppingTime_const 𝓕 (T - T / ((n : ℝ≥0) + 2))
  · filter_upwards with ω
    intro n m hnm
    apply WithTop.coe_le_coe.mpr
    have hden : ((n : ℝ≥0) + 2) ≤ ((m : ℝ≥0) + 2) := by
      gcongr
    have hdiv : T / ((m : ℝ≥0) + 2) ≤ T / ((n : ℝ≥0) + 2) :=
      div_le_div_of_nonneg_left (zero_le : (0 : ℝ≥0) ≤ T) (by positivity) hden
    exact tsub_le_tsub_left hdiv T
  · filter_upwards with ω
    let x : ℕ → ℝ≥0 := fun n ↦ T - T / ((n : ℝ≥0) + 2)
    have hTend : Tendsto x atTop (𝓝 T) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (T : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
        have h := (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (T : ℝ)).comp
          (tendsto_add_atTop_nat 2)
        simpa [Function.comp_def, Nat.cast_add] using h
      have hTendReal : Tendsto (fun n : ℕ ↦ (T : ℝ) - (T : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (T : ℝ)) := by
        simpa using tendsto_const_nhds.sub hdiv
      have hx : Tendsto (fun n : ℕ ↦ (x n : ℝ)) atTop (𝓝 (T : ℝ)) := by
        refine hTendReal.congr (fun n ↦ ?_)
        have hone : (1 : ℝ≥0) ≤ (n : ℝ≥0) + 2 :=
          le_trans (by norm_num)
            (le_add_of_nonneg_left (zero_le : (0 : ℝ≥0) ≤ (n : ℝ≥0)))
        have hle : T / ((n : ℝ≥0) + 2) ≤ T := div_le_self (zero_le : (0 : ℝ≥0) ≤ T) hone
        dsimp only [x]
        rw [NNReal.coe_sub hle]
        simp [NNReal.coe_div, NNReal.coe_add]
      exact (NNReal.tendsto_coe (f := atTop) (m := x) (x := T)).mp hx
    exact (WithTop.continuous_coe.tendsto T).comp (by simpa only [x] using hTend)
  · filter_upwards with ω
    intro _ n
    apply WithTop.coe_lt_coe.mpr
    exact tsub_lt_self hT (div_pos hT (by positivity))

/-- If `Y` is a version of `V · X` on `[0, ∞)`, then `Y T` is a version of the improper integral up
to `T > 0`. -/
private lemma isImproperIntegral_of_isSemimartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {T : ℝ≥0}
    {X V Y : ℝ≥0 → Ω → ℝ} (hT : 0 < T) (hY : IsSemimartingaleIntegral 𝓕 P X V Y) :
    IsImproperIntegral 𝓕 P T X V (Y T) := by
  have hann := isAnnouncedBy_const (P := P) (𝓕 := 𝓕) T hT
  have hbefore : IsSemimartingaleIntegralBefore 𝓕 P (fun _ : Ω ↦ (T : WithTop ℝ≥0)) X V Y :=
    ⟨fun n _ ↦ ((T - T / ((n : ℝ≥0) + 2) : ℝ≥0) : WithTop ℝ≥0), hann,
      fun n ↦ Kallenberg.Internal.StochasticCalculus.IsSemimartingaleIntegral.stoppedProcess h𝓕 hY
        (hann.isStoppingTime n)⟩
  have hYcs : IsContinuousSemimartingale 𝓕 P Y :=
    (Kallenberg.Internal.StochasticCalculus.IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hY).2
  obtain ⟨M, A, hdec⟩ := hYcs
  have hmeas : ∀ t : ℝ≥0, AEStronglyMeasurable (Y t) P :=
    fun t ↦ (hdec.adapted.measurable (i := t)).aestronglyMeasurable
  have hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω := by
    filter_upwards [hdec.isContinuousLocalMartingale.continuous, hdec.continuous_variation,
      hdec.indistinguishable] with ω hM hA hYind
    exact (hM.add hA).congr fun t ↦ (hYind t).symm
  exact ⟨Y, hbefore, tendstoInMeasure_nhdsLT_of_continuous hmeas hcont⟩

/-- [kallenberg2021], Theorem 19.9 and Lemma 19.10: terminal stochastic integrals are almost surely
unique, the improper integral up to `T > 0` is almost surely unique, and every version `Y` of
`V · X` on `[0, ∞)` gives the improper integral `Y_T`. -/
theorem isTerminalIntegral_unique_and_isImproperIntegral_unique (h𝓕 : 𝓕.IsCompleteFor P) :
    (∀ (ι : Type) [Fintype ι] (M U : ι → ℝ≥0 → Ω → ℝ) (ξ ξ' : Ω → ℝ), IsTerminalIntegral 𝓕 P M U ξ →
      IsTerminalIntegral 𝓕 P M U ξ' → ξ =ᵐ[P] ξ') ∧
      ∀ (T : ℝ≥0) (X V : ℝ≥0 → Ω → ℝ), 0 < T →
        (∀ ξ ξ' : Ω → ℝ, IsImproperIntegral 𝓕 P T X V ξ → IsImproperIntegral 𝓕 P T X V ξ' → ξ =ᵐ[P] ξ') ∧
          ∀ Y : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X V Y → IsImproperIntegral 𝓕 P T X V (Y T) := by
  refine ⟨fun ι _ M U ξ ξ' hξ hξ' ↦ isTerminalIntegral_unique h𝓕 hξ hξ', ?_⟩
  intro T X V hT
  exact ⟨fun ξ ξ' hξ hξ' ↦ isImproperIntegral_unique h𝓕 hT hξ hξ',
    fun Y hY ↦ isImproperIntegral_of_isSemimartingaleIntegral h𝓕 hT hY⟩

end ImproperIntegral

end Kallenberg.Internal.BrownianCalculus
