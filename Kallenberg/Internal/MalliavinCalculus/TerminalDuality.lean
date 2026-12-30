/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.StepDensity
public import Kallenberg.Internal.MalliavinCalculus.ItoEstimate
public import Kallenberg.Internal.MalliavinCalculus.CoordinateGraph
public import Kallenberg.Internal.MalliavinCalculus.ComplementFactor
public import Kallenberg.Internal.MalliavinCalculus.ProcessRealization
public import Kallenberg.Internal.MalliavinCalculus.AdjointTests
public import Kallenberg.Internal.MalliavinCalculus.SmoothCore
import Kallenberg.Internal.MalliavinCalculus.TensorSections
public import Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral
public import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
import all Kallenberg.Internal.MalliavinCalculus.StepDensity -- private L² convergence helper
import all Kallenberg.Internal.MalliavinCalculus.TensorSections -- private process-version helpers
import all Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral -- private filtration-completeness helper
import all Kallenberg.Internal.BrownianCalculus.BrownianFiltration -- private completion and measurability helpers
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Auxiliary results: Step duality and completed terminal integrals

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.BrownianIntegration`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

open Kallenberg.Internal.StochasticCalculus

noncomputable section

private lemma indicatorConstLp_Ioc_sub {μ : Measure ℝ≥0}
    {a b : ℝ≥0} (hab : a ≤ b) (ha : μ (Set.Ioc 0 a) ≠ ∞) (hb : μ (Set.Ioc 0 b) ≠ ∞)
    (hc : μ (Set.Ioc a b) ≠ ∞) :
    indicatorConstLp 2 measurableSet_Ioc hc (1 : ℝ) =
      indicatorConstLp 2 measurableSet_Ioc hb (1 : ℝ) -
        indicatorConstLp 2 measurableSet_Ioc ha (1 : ℝ) := by
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.Ioc a b)
      (hs := measurableSet_Ioc) (hμs := hc) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.Ioc 0 b)
      (hs := measurableSet_Ioc) (hμs := hb) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.Ioc 0 a)
      (hs := measurableSet_Ioc) (hμs := ha) (c := (1 : ℝ)),
    Lp.coeFn_sub (indicatorConstLp 2 measurableSet_Ioc hb (1 : ℝ))
      (indicatorConstLp 2 measurableSet_Ioc ha (1 : ℝ))] with x hx hxb hxa hxsub
  rw [hx, hxsub, Pi.sub_apply, hxb, hxa]
  have hset : Set.Ioc a b = Set.Ioc 0 b \ Set.Ioc 0 a := by
    ext y
    simp only [Set.mem_Ioc, Set.mem_sdiff]
    constructor
    · rintro ⟨hay, hyb⟩
      exact ⟨⟨(show (0 : ℝ≥0) ≤ a from zero_le).trans_lt hay, hyb⟩, fun hya ↦ (not_le_of_gt hay) hya.2⟩
    · rintro ⟨⟨h0, hyb⟩, hya⟩
      exact ⟨lt_of_not_ge fun hay ↦ hya ⟨h0, hay⟩, hyb⟩
  have hsub : Set.Ioc 0 a ⊆ Set.Ioc 0 b := fun y hy ↦ ⟨hy.1, hy.2.trans hab⟩
  rw [hset]
  by_cases hxa' : x ∈ Set.Ioc 0 a
  · have hxb' : x ∈ Set.Ioc 0 b := hsub hxa'
    simp [hxa', hxb']
  · by_cases hxb' : x ∈ Set.Ioc 0 b <;> simp [hxa', hxb']

private abbrev rawPast {Ω : Type u} [MeasurableSpace Ω] (B : ℝ≥0 → Ω → ℝ)
    (a : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ (u : ℝ≥0) (_ : u ≤ a), MeasurableSpace.comap (B u) inferInstance

private lemma rawPast_le {Ω : Type u} {m : MeasurableSpace Ω} {B : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (a : ℝ≥0) : rawPast B a ≤ m :=
  iSup₂_le fun u _ ↦ (hBm u).comap_le

private lemma measure_Ioc_ne_top {μ : Measure ℝ≥0} (hμ : μ ≤ lebesgueNNReal)
    (a b : ℝ≥0) : μ (Set.Ioc a b) ≠ ∞ := by
  apply ne_top_of_le_ne_top (b := lebesgueNNReal (Set.Ioc a b)) _ (hμ _)
  rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  exact ENNReal.coe_ne_top

private lemma Ioc_min_left {a b r : ℝ≥0} (hab : a ≤ b) :
    Set.Ioc a (min b r) = Set.Ioc (min a r) (min b r) := by
  by_cases har : a ≤ r
  · rw [min_eq_left har]
  · have hra : r ≤ a := le_of_not_ge har
    have hrb : r ≤ b := hra.trans hab
    rw [min_eq_right hra, min_eq_right hrb]
    simp [Set.Ioc_eq_empty, not_lt_of_ge hra]

set_option linter.style.haveILetI false in
private lemma cell_duality {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ≥0} [SigmaFinite μ]
    (hμ : μ ≤ lebesgueNNReal) {ζ : Lp ℝ 2 μ → Ω → ℝ}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hBζ : ∀ t, ∃ ht : μ (Set.Ioc 0 t) ≠ ∞,
      B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    {𝓕 : Filtration ℝ≥0 m}
    (h𝓕 : ∀ a, 𝓕 a ≤ P.completionWithin (rawPast B a) (rawPast_le hBm a))
    {a b r : ℝ≥0} (hab : a ≤ b) {η : Ω → ℝ}
    (hη : Measurable[𝓕 a] η) (hηmem : MemLp η 2 P) :
    ∃ (Y : Ω → Lp ℝ 2 μ) (γ : Ω → ℝ),
      IsLpProcessVersion ζ P (fun t ω ↦
        (Set.Ioc a (min b r)).indicator (fun _ ↦ (1 : ℝ)) t * η ω) Y ∧
      HasDivergence ζ P Y γ ∧
      γ =ᵐ[P] fun ω ↦ η ω * (B (min b r) ω - B (min a r) ω) := by
  classical
  letI factTwoNeTop : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  letI isSeparableMeasure : IsSeparable μ := isSeparable_of_sigmaFinite μ
  let C : Set ℝ≥0 := Set.Ioc a (min b r)
  let hfin : ∀ t : ℝ≥0, μ (Set.Ioc 0 t) ≠ ∞ := fun t ↦ (hBζ t).choose
  let x : ℝ≥0 → Lp ℝ 2 μ := fun t ↦ indicatorConstLp 2 measurableSet_Ioc (hfin t) (1 : ℝ)
  have hBx (t : ℝ≥0) : B t =ᵐ[P] ζ (x t) := (hBζ t).choose_spec
  have hCμ : μ C ≠ ∞ := measure_Ioc_ne_top hμ _ _
  have hG_le : (complementaryGaussianMeasurableSpace μ ζ C) ≤ processMeasurableSpace ζ := complementaryGaussianMeasurableSpace_le
  have hGm : (complementaryGaussianMeasurableSpace μ ζ C) ≤ m := hG_le.trans (processMeasurableSpace_le hζm)
  have hRG : rawPast B a ≤ P.completionWithin (complementaryGaussianMeasurableSpace μ ζ C) hGm := by
    refine iSup₂_le fun u hu ↦ ?_
    have hxzero : x u =ᵐ[μ.restrict C] 0 := by
      apply (ae_restrict_iff' (μ := μ) (s := C) measurableSet_Ioc).2
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (s := Set.Ioc 0 u)
        (hs := measurableSet_Ioc) (hμs := hfin u) (c := (1 : ℝ))] with y hy hyC
      rw [hy]
      apply Set.indicator_of_notMem
      intro hyu
      exact (not_le_of_gt hyC.1) (hyu.2.trans hu)
    have hxG : MeasurableSpace.comap (ζ (x u)) inferInstance ≤ (complementaryGaussianMeasurableSpace μ ζ C) :=
      le_iSup₂ (f := fun (h : Lp ℝ 2 μ) (_ : h =ᵐ[μ.restrict C] 0) ↦
        MeasurableSpace.comap (ζ h) inferInstance) (x u) hxzero
    have hζG : Measurable[(complementaryGaussianMeasurableSpace μ ζ C)] (ζ (x u)) := measurable_iff_comap_le.mpr hxG
    have hBcomp : Measurable[P.completionWithin (complementaryGaussianMeasurableSpace μ ζ C) hGm] (B u) :=
      (Measure.measurable_completionWithin_iff (complementaryGaussianMeasurableSpace μ ζ C) hGm P (B u)).2 ⟨ζ (x u), hζG, hBx u⟩
    exact measurable_iff_comap_le.mp hBcomp
  have hrawComp : P.completionWithin (rawPast B a) (rawPast_le hBm a) ≤
      P.completionWithin (complementaryGaussianMeasurableSpace μ ζ C) hGm := by
    rw [Kallenberg.Internal.BrownianCalculus.completionWithin_eq_sup_generateFrom_null hGm] at hRG
    rw [Kallenberg.Internal.BrownianCalculus.completionWithin_eq_sup_generateFrom_null
      (rawPast_le hBm a),
      Kallenberg.Internal.BrownianCalculus.completionWithin_eq_sup_generateFrom_null hGm]
    exact sup_le hRG le_sup_right
  have hηcomp : Measurable[P.completionWithin (complementaryGaussianMeasurableSpace μ ζ C) hGm] η :=
    hη.mono ((h𝓕 a).trans hrawComp) le_rfl
  obtain ⟨g, hg, hηg⟩ :=
    (Measure.measurable_completionWithin_iff (complementaryGaussianMeasurableSpace μ ζ C) hGm P η).1 hηcomp
  have hgmem : MemGaussianLp ζ g 2 P := by
    refine ⟨hηmem.ae_eq hηg, ?_⟩
    exact hg.stronglyMeasurable.aestronglyMeasurable.mono hG_le
  let oneC : Lp ℝ 2 μ := indicatorConstLp 2 measurableSet_Ioc hCμ (1 : ℝ)
  let Y : Ω → Lp ℝ 2 μ := fun ω ↦ g ω • oneC
  let γ : Ω → ℝ := fun ω ↦ g ω * ζ oneC ω
  have hgAES : AEStronglyMeasurable[(complementaryGaussianMeasurableSpace μ ζ C)] g P :=
    @StronglyMeasurable.aestronglyMeasurable Ω ℝ _ (complementaryGaussianMeasurableSpace μ ζ C) m P g hg.stronglyMeasurable
  have hdiv : HasDivergence ζ P Y γ := by
    dsimp only [Y, γ]
    exact hasDivergence_indicator_mul_of_complementary_measurable
      (P := P) (ζ := ζ) (ξ := g) (A := C) hζ hζm hgmem
      measurableSet_Ioc hCμ hgAES
  have hset : C = Set.Ioc (min a r) (min b r) := Ioc_min_left hab
  have hsub : min a r ≤ min b r := min_le_min hab le_rfl
  have hone : oneC = x (min b r) - x (min a r) := by
    have hCμ' : μ (Set.Ioc (min a r) (min b r)) ≠ ∞ := by rwa [← hset]
    have hi := indicatorConstLp_Ioc_sub (μ := μ) hsub (hfin _) (hfin _) hCμ'
    simp only [← hset] at hi
    simpa only [oneC, x] using hi
  have hcoord : ζ oneC =ᵐ[P] fun ω ↦ B (min b r) ω - B (min a r) ω := by
    rw [hone]
    have hlin := (Kallenberg.ae_linear_and_integral_sq_eq_of_isIsonormal
      hζ 1 (-1) (x (min b r)) (x (min a r))).1
    filter_upwards [hlin, hBx (min b r), hBx (min a r)] with ω hlinω hbc hba
    simp only [one_smul, neg_smul, one_mul, neg_mul] at hlinω
    rw [sub_eq_add_neg, hlinω, ← hbc, ← hba]
    rfl
  refine ⟨Y, γ, ?_, hdiv, ?_⟩
  · have hvr := CoordinateGraph.rank (ζ := ζ) oneC hgmem
    apply isLpProcessVersion_congr_ae hvr
    have hcoe : (oneC : ℝ≥0 → ℝ) =ᵐ[μ] C.indicator (fun _ ↦ (1 : ℝ)) :=
      indicatorConstLp_coeFn (p := 2) (μ := μ) (s := C)
        (hs := measurableSet_Ioc) (hμs := hCμ) (c := (1 : ℝ))
    have hcoe' : ∀ᵐ z ∂(μ.prod P), (oneC : ℝ≥0 → ℝ) z.1 =
        C.indicator (fun _ ↦ (1 : ℝ)) z.1 :=
      (@Measure.quasiMeasurePreserving_fst ℝ≥0 Ω _ m μ P).ae_eq_comp hcoe
    have hηg' : ∀ᵐ z ∂(μ.prod P), η z.2 = g z.2 :=
      (@Measure.quasiMeasurePreserving_snd ℝ≥0 Ω _ m μ P).ae_eq_comp hηg
    filter_upwards [hcoe', hηg'] with z honeω hηω
    change (oneC : ℝ≥0 → ℝ) z.1 * g z.2 = C.indicator (fun _ ↦ (1 : ℝ)) z.1 * η z.2
    rw [honeω, hηω]
  · filter_upwards [hηg, hcoord] with ω hηω hcoordω
    change g ω * ζ oneC ω = η ω * (B (min b r) ω - B (min a r) ω)
    rw [hcoordω, hηω]

private lemma dyadicSampledStep_duality {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ≥0} [SigmaFinite μ]
    (hμ : μ ≤ lebesgueNNReal) {ζ : Lp ℝ 2 μ → Ω → ℝ}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hBζ : ∀ t, ∃ ht : μ (Set.Ioc 0 t) ≠ ∞,
      B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    {𝓕 : Filtration ℝ≥0 m}
    (h𝓕 : ∀ a, 𝓕 a ≤ P.completionWithin (rawPast B a) (rawPast_le hBm a))
    {Z : ℝ≥0 → Ω → ℝ} (ha : Adapted 𝓕 Z)
    (hbound : ∃ C : ℝ, ∀ t ω, |Z t ω| ≤ C) (k : ℕ) (r : ℝ≥0) :
    ∃ (Y : Ω → Lp ℝ 2 μ) (γ : Ω → ℝ),
      IsLpProcessVersion ζ P
        (fun t ω ↦ if t ≤ r then (dyadicSampledStep Z ha k).toProcess t ω else 0) Y ∧
      HasDivergence ζ P Y γ ∧ γ =ᵐ[P] (dyadicSampledStep Z ha k).integral B r := by
  classical
  let S : StepProcess 𝓕 := dyadicSampledStep Z ha k
  let a : Fin (k * 2 ^ k) → ℝ≥0 := fun j ↦ dyadicGridTime k j
  let b : Fin (k * 2 ^ k) → ℝ≥0 := fun j ↦ dyadicGridTime k (j + 1)
  obtain ⟨C, hC⟩ := hbound
  have hcell (j : Fin (k * 2 ^ k)) :
      ∃ (Y : Ω → Lp ℝ 2 μ) (γ : Ω → ℝ),
        IsLpProcessVersion ζ P (fun t ω ↦
          (Set.Ioc (a j) (min (b j) r)).indicator (fun _ ↦ (1 : ℝ)) t * Z (a j) ω) Y ∧
        HasDivergence ζ P Y γ ∧
        γ =ᵐ[P] fun ω ↦ Z (a j) ω * (B (min (b j) r) ω - B (min (a j) r) ω) := by
    have hab : a j ≤ b j := dyadicGridTime_mono k (Nat.le_succ _)
    have hηmem : MemLp (Z (a j)) 2 P :=
      MemLp.of_bound ((ha (a j)).mono (𝓕.le _) le_rfl).aestronglyMeasurable C
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hC (a j) ω)
    exact cell_duality hμ hζ hζm hBm hBζ h𝓕 hab (ha (a j)) hηmem
  choose Y γ hver hdiv hγ using hcell
  have hprocess :
      (fun t ω ↦ ∑ j ∈ Finset.univ,
        (Set.Ioc (a j) (min (b j) r)).indicator (fun _ ↦ (1 : ℝ)) t * Z (a j) ω) =
      (fun t ω ↦ if t ≤ r then S.toProcess t ω else 0) := by
    funext t ω
    simp only [S, StepProcess.toProcess, dyadicSampledStep, a, b,
      WithTop.coe_lt_coe, WithTop.coe_le_coe]
    by_cases htr : t ≤ r
    · simp only [htr, ↓reduceIte]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : dyadicGridTime k j < t ∧ t ≤ dyadicGridTime k (j + 1)
      · have hmin : t ≤ min (dyadicGridTime k (j + 1)) r := le_min hj.2 htr
        simp [Set.indicator_of_mem, hj, hmin]
      · have hnot : t ∉ Set.Ioc (dyadicGridTime k j) (min (dyadicGridTime k (j + 1)) r) := by
          intro hm
          exact hj ⟨hm.1, hm.2.trans (min_le_left _ _)⟩
        simp [Set.indicator_of_notMem, hj, hnot]
    · have hnot (j : Fin (k * 2 ^ k)) :
          t ∉ Set.Ioc (dyadicGridTime k j) (min (dyadicGridTime k (j + 1)) r) := by
        intro hm
        exact htr (hm.2.trans (min_le_right _ _))
      simp [htr, hnot, Set.indicator_of_notMem]
  have hγsum : (fun ω ↦ ∑ j ∈ Finset.univ, γ j ω) =ᵐ[P] S.integral B r := by
    filter_upwards [(Finset.eventually_all Finset.univ).2 fun j _ ↦ hγ j] with ω hω
    simp only [S, StepProcess.integral, dyadicSampledStep, stoppedProcess, untopA_min_coe]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [a, b, min_comm, Fin.val_succ, Fin.val_castSucc] using hω j (Finset.mem_univ j)
  refine ⟨fun ω ↦ ∑ j ∈ Finset.univ, Y j ω, S.integral B r, ?_, ?_, .of_forall fun _ ↦ rfl⟩
  · rw [← hprocess]
    exact isLpProcessVersion_finsetSum Finset.univ fun j _ ↦ hver j
  · exact hasDivergence_congr
      (SmoothDivergence.finsetSum Finset.univ fun j _ ↦ hdiv j) (EventuallyEq.refl _ _) hγsum

private def timeCut {Ω : Type u} (r : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω ↦ if t ≤ r then X t ω else 0

private lemma uncurry_timeCut {Ω : Type u} (r : ℝ≥0) (X : ℝ≥0 → Ω → ℝ) :
    Function.uncurry (timeCut r X) =
      (Set.Iic r ×ˢ Set.univ).indicator (Function.uncurry X) := by
  funext p
  rcases p with ⟨t, ω⟩
  simp [timeCut, Function.uncurry, Set.indicator_apply]

private lemma memLp_timeCut {Ω : Type u} {m : MeasurableSpace Ω}
    {ν : Measure Ω} (r : ℝ≥0) {X : ℝ≥0 → Ω → ℝ}
    (hX : MemLp (Function.uncurry X) 2 (lebesgueNNReal.prod ν)) :
    MemLp (Function.uncurry (timeCut r X)) 2 (lebesgueNNReal.prod ν) := by
  rw [uncurry_timeCut]
  exact hX.indicator (measurableSet_Iic.prod MeasurableSet.univ).nullMeasurableSet

private lemma tendsto_eLpNorm_timeCut_sub {Ω : Type u} {m : MeasurableSpace Ω}
    {ν : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : MemLp (Function.uncurry X) 2 (lebesgueNNReal.prod ν)) :
    Tendsto (fun n : ℕ ↦ eLpNorm (Function.uncurry (timeCut (n : ℝ≥0) X - X)) 2
      (lebesgueNNReal.prod ν)) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : AEMeasurable (Function.uncurry (timeCut (n : ℝ≥0) X - X))
      (lebesgueNNReal.prod ν) := ((memLp_timeCut (n : ℝ≥0) hX).sub hX).aemeasurable
  have hdom (n : ℕ) : ∀ᵐ p ∂(lebesgueNNReal.prod ν),
      ‖Function.uncurry (timeCut (n : ℝ≥0) X - X) p‖ₑ ^ 2 ≤
        ‖Function.uncurry X p‖ₑ ^ 2 := by
    filter_upwards with p
    rcases p with ⟨t, ω⟩
    by_cases ht : t ≤ (n : ℝ≥0) <;> simp [timeCut, Function.uncurry, ht]
  have hfin : ∫⁻ p, ‖Function.uncurry X p‖ₑ ^ 2 ∂(lebesgueNNReal.prod ν) ≠ ∞ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (μ := lebesgueNNReal.prod ν) (p := (2 : ℝ≥0∞)) (f := Function.uncurry X)
      (by norm_num) (by simp) hX
    simpa [ENNReal.rpow_natCast] using h.ne
  have hpoint : ∀ᵐ p ∂(lebesgueNNReal.prod ν),
      Tendsto (fun n : ℕ ↦ ‖Function.uncurry (timeCut (n : ℝ≥0) X - X) p‖ₑ ^ 2)
        atTop (𝓝 0) := by
    filter_upwards with p
    rcases p with ⟨t, ω⟩
    obtain ⟨N, hN⟩ := exists_nat_ge t
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have htn : t ≤ (n : ℝ≥0) := hN.trans (by exact_mod_cast hn)
    simp [timeCut, Function.uncurry, htn]
  have hlim := tendsto_lintegral_of_dominated_convergence'
    (μ := lebesgueNNReal.prod ν)
    (F := fun n p ↦ ‖Function.uncurry (timeCut (n : ℝ≥0) X - X) p‖ₑ ^ 2)
    (f := fun _ ↦ 0) (fun p ↦ ‖Function.uncurry X p‖ₑ ^ 2)
    (fun n ↦ (hmeas n).enorm.pow_const 2) hdom hfin hpoint
  apply StepDensity.tendsto_eLpNorm_two_of_lintegral_sq hmeas
  simpa using hlim

private lemma eLpNorm_timeCut_sub_le {Ω : Type u} {m : MeasurableSpace Ω}
    {ν : Measure Ω} (S X : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) :
    eLpNorm (Function.uncurry (timeCut r S - X)) 2 (lebesgueNNReal.prod ν) ≤
      eLpNorm (Function.uncurry (S - X)) 2 (lebesgueNNReal.prod ν) +
        eLpNorm (Function.uncurry (timeCut r X - X)) 2 (lebesgueNNReal.prod ν) := by
  have hfun : Function.uncurry (timeCut r S - X) =
      (Set.Iic r ×ˢ Set.univ).indicator (Function.uncurry (S - X)) +
        Function.uncurry (timeCut r X - X) := by
    funext p
    rcases p with ⟨t, ω⟩
    by_cases ht : t ≤ r <;>
      simp [timeCut, Function.uncurry, ht]
  rw [hfun]
  calc
    eLpNorm ((Set.Iic r ×ˢ Set.univ).indicator (Function.uncurry (S - X)) +
        Function.uncurry (timeCut r X - X)) 2 (lebesgueNNReal.prod ν) ≤
      eLpNorm ((Set.Iic r ×ˢ Set.univ).indicator (Function.uncurry (S - X))) 2
          (lebesgueNNReal.prod ν) +
        eLpNorm (Function.uncurry (timeCut r X - X)) 2 (lebesgueNNReal.prod ν) :=
      eLpNorm_add_le (by norm_num)
    _ ≤ eLpNorm (Function.uncurry (S - X)) 2 (lebesgueNNReal.prod ν) +
        eLpNorm (Function.uncurry (timeCut r X - X)) 2 (lebesgueNNReal.prod ν) :=
      add_le_add (eLpNorm_indicator_le _ (measurableSet_Iic.prod MeasurableSet.univ).nullMeasurableSet)
        le_rfl

private lemma uncurry_sub {T : Type w} {Ω : Type u} (X Y : T → Ω → ℝ) :
    Function.uncurry (X - Y) = Function.uncurry X - Function.uncurry Y := by
  funext p
  rfl

/-- Closedness of the divergence graph for stopped dyadic grids: if the stopped processes converge
in joint `L²` and their elementary integrals converge in `L²`, then the limiting process has a
version with the limiting divergence. -/
theorem TerminalDuality.gridLimit {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ≥0} [SigmaFinite μ]
    (hμ : μ ≤ lebesgueNNReal) {ζ : Lp ℝ 2 μ → Ω → ℝ}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hBζ : ∀ t, ∃ ht : μ (Set.Ioc 0 t) ≠ ∞,
      B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    {𝓕 : Filtration ℝ≥0 m}
    (h𝓕 : ∀ a, 𝓕 a ≤ P.completionWithin
      (⨆ (u : ℝ≥0) (_ : u ≤ a), MeasurableSpace.comap (B u) inferInstance)
      (iSup₂_le fun u _ ↦ (hBm u).comap_le))
    {k : ℕ → ℕ} {Z : ℕ → ℝ≥0 → Ω → ℝ} (ha : ∀ n, Adapted 𝓕 (Z n))
    (hbound : ∀ n, ∃ C : ℝ, ∀ t ω, |Z n t ω| ≤ C) (r : ℕ → ℝ≥0)
    {X : ℝ≥0 → Ω → ℝ} (hX : MemLp (Function.uncurry X) 2 (μ.prod P))
    {γ : Ω → ℝ}
    (hlimX : Tendsto (fun n ↦ eLpNorm (Function.uncurry
      ((fun t ω ↦ if t ≤ r n then (dyadicSampledStep (Z n) (ha n) (k n)).toProcess t ω else 0) - X))
        2 (μ.prod P)) atTop (𝓝 0))
    (hlimγ : Tendsto (fun n ↦ eLpNorm
      ((dyadicSampledStep (Z n) (ha n) (k n)).integral B (r n) - γ) 2 P) atTop (𝓝 0)) :
    ∃ Y : Ω → Lp ℝ 2 μ, IsLpProcessVersion ζ P X Y ∧ HasDivergence ζ P Y γ := by
  classical
  have hlimX' : Tendsto (fun n ↦ eLpNorm
      (Function.uncurry (fun t ω ↦ if t ≤ r n then
        (dyadicSampledStep (Z n) (ha n) (k n)).toProcess t ω else 0) - Function.uncurry X)
        2 (μ.prod P)) atTop (𝓝 0) := by
    simpa only [uncurry_sub] using hlimX
  have hstep (n : ℕ) := dyadicSampledStep_duality hμ hζ hζm hBm hBζ h𝓕
    (ha n) (hbound n) (k n) (r n)
  choose Y γs hver hdiv hγae using hstep
  have hdivIntegral (n : ℕ) : HasDivergence ζ P (Y n)
      ((dyadicSampledStep (Z n) (ha n) (k n)).integral B (r n)) :=
    hasDivergence_congr (hdiv n) (EventuallyEq.refl _ _) (hγae n)
  have hfield : (inferInstance : MeasurableSpace ℝ≥0).prod (processMeasurableSpace ζ) ≤
      (inferInstance : MeasurableSpace ℝ≥0).prod m := by
    rw [MeasurableSpace.prod, MeasurableSpace.prod]
    exact sup_le_sup_left (MeasurableSpace.comap_mono (processMeasurableSpace_le hζm)) _
  have hconv : Tendsto (fun n ↦ (hver n).1.toLp (Function.uncurry
      (fun t ω ↦ if t ≤ r n then (dyadicSampledStep (Z n) (ha n) (k n)).toProcess t ω else 0))) atTop
      (𝓝 (hX.toLp (Function.uncurry X))) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n ↦ (hver n).1) _ hX).2
    exact hlimX'
  have hmem : ∀ n, (hver n).1.toLp (Function.uncurry
      (fun t ω ↦ if t ≤ r n then (dyadicSampledStep (Z n) (ha n) (k n)).toProcess t ω else 0)) ∈
      {f : Lp ℝ 2 (μ.prod P) |
        AEStronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod (processMeasurableSpace ζ)]
          f (μ.prod P)} := by
    intro n
    exact (hver n).2.1.congr (hver n).1.coeFn_toLp.symm
  have hXmem : hX.toLp (Function.uncurry X) ∈
      {f : Lp ℝ 2 (μ.prod P) |
        AEStronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod (processMeasurableSpace ζ)]
          f (μ.prod P)} :=
    (isClosed_aestronglyMeasurable hfield).mem_of_tendsto hconv (.of_forall hmem)
  have hXmeas : AEStronglyMeasurable[(inferInstance : MeasurableSpace ℝ≥0).prod
      (processMeasurableSpace ζ)] (Function.uncurry X) (μ.prod P) :=
    hXmem.congr hX.coeFn_toLp
  obtain ⟨Y₀, hver₀⟩ := ProcessRealization.bundle hζm hX hXmeas
  have hYlim : Tendsto (fun n ↦ eLpNorm (Y n - Y₀) 2 P) atTop (𝓝 0) := by
    have heq (n : ℕ) : eLpNorm (Y n - Y₀) 2 P =
        eLpNorm (Function.uncurry (fun t ω ↦ if t ≤ r n then
          (dyadicSampledStep (Z n) (ha n) (k n)).toProcess t ω else 0) - Function.uncurry X)
          2 (μ.prod P) := (ProcessRealization.norm_sub (hver n) hver₀).symm
    rw [funext heq]
    exact hlimX'
  have hγG : MemGaussianLp ζ γ 2 P := SmoothCore.memLimit hζm (p := 2) (by norm_num) (by norm_num)
    (fun n ↦ (hdivIntegral n).2.1) hlimγ
  refine ⟨Y₀, hver₀, hver₀.2.2.1, hγG, fun ξ U hξU ↦ ?_⟩
  have hleft : Tendsto (fun n ↦ ∫ ω, inner ℝ (U ω) (Y n ω) ∂P) atTop
      (𝓝 (∫ ω, inner ℝ (U ω) (Y₀ ω) ∂P)) := by
    have h := AdjointTests.pairLimit (fun n ↦ (hdivIntegral n).1.1) hver₀.2.2.1.1
      hξU.2.1.1 hYlim
    simpa only [real_inner_comm] using h
  have hright : Tendsto (fun n ↦ ∫ ω, ξ ω *
      (dyadicSampledStep (Z n) (ha n) (k n)).integral B (r n) ω ∂P) atTop
      (𝓝 (∫ ω, ξ ω * γ ω ∂P)) := by
    have h := AdjointTests.pairLimit (E := ℝ) (fun n ↦ (hdivIntegral n).2.1.1) hγG.1
      hξU.1.1 hlimγ
    simpa only [Real.inner_apply, mul_comm] using h
  have hseq : (fun n ↦ ∫ ω, inner ℝ (U ω) (Y n ω) ∂P) =
      (fun n ↦ ∫ ω, ξ ω * (dyadicSampledStep (Z n) (ha n) (k n)).integral B (r n) ω ∂P) :=
    funext fun n ↦ (hdivIntegral n).2.2 ξ U hξU
  rw [hseq] at hleft
  exact tendsto_nhds_unique hleft hright

set_option linter.style.haveILetI false in
/-- [kallenberg2021], Theorem 21.28: the completed terminal Itô integral of a progressive
square-integrable process is its divergence for a suitable `L²`-valued version. -/
theorem exists_hasDivergence_isTerminalIntegral {Ω : Type u} {m : MeasurableSpace Ω}
    {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B X : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) (hB : IsBrownianReal B P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    (hX : MemLp (Function.uncurry X) 2 (lebesgueNNReal.prod P)) (hXprog : IsStronglyProgressive 𝓕 X) :
    ∃ (Y : Ω → Lp ℝ 2 lebesgueNNReal) (γ : Ω → ℝ), IsLpProcessVersion ζ P X Y ∧ HasDivergence ζ P Y γ ∧
      IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ X) γ := by
  classical
  letI sigmaFiniteLebesgueNNReal : SigmaFinite lebesgueNNReal :=
    Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hBm : ∀ t, Measurable (B t) :=
    Kallenberg.Internal.BrownianCalculus.measurable_of_isCompleteInducedFiltration h𝓕
  have hBζ' : ∀ t, ∃ ht : lebesgueNNReal (Set.Ioc 0 t) ≠ ∞,
      B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)) := fun t ↦
    ⟨measure_Ioc_ne_top le_rfl 0 t, hBζ t⟩
  have hfilter : ∀ a, 𝓕 a ≤ P.completionWithin
      (⨆ (u : ℝ≥0) (_ : u ≤ a), MeasurableSpace.comap (B u) inferInstance)
      (iSup₂_le fun u _ ↦ (hBm u).comap_le) := by
    intro a
    rw [h𝓕.eq_sup a, Kallenberg.Internal.BrownianCalculus.completionWithin_eq_sup_generateFrom_null
      (rawPast_le hBm a)]
  obtain ⟨k, Z, ha, hbound, hlimS⟩ := StepDensity.steps hX hXprog
  let S : ℕ → StepProcess 𝓕 := fun n ↦ dyadicSampledStep (Z n) (ha n) (k n)
  obtain ⟨hcomp, hrc, hfil⟩ :=
    Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianReal_of_isCompleteInducedFiltration hB h𝓕
  letI isRightContinuousFiltration : 𝓕.IsRightContinuous := hrc
  obtain ⟨hBclm, hBcov⟩ := isCovariation_brownian hB hfil.hasIndepFutureIncrements
  obtain ⟨J, γ, hJ, -, hγae, hγL2, hJbound, hStep⟩ :=
    ItoEstimate.integrate (F := 𝓕) hcomp NNReal.continuous_coe NNReal.coe_mono
      (by rw [Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal])
      hBclm hBcov hXprog hX
  have htail := tendsto_eLpNorm_timeCut_sub (X := X) hX
  have hcutBound (n : ℕ) :
      eLpNorm (Function.uncurry (timeCut (n : ℝ≥0) (S n).toProcess - X)) 2
          (lebesgueNNReal.prod P) ≤
        eLpNorm (Function.uncurry ((S n).toProcess - X)) 2 (lebesgueNNReal.prod P) +
          eLpNorm (Function.uncurry (timeCut (n : ℝ≥0) X - X)) 2
            (lebesgueNNReal.prod P) :=
    eLpNorm_timeCut_sub_le (S n).toProcess X (n : ℝ≥0)
  have hupper : Tendsto (fun n ↦
      eLpNorm (Function.uncurry ((S n).toProcess - X)) 2 (lebesgueNNReal.prod P) +
        eLpNorm (Function.uncurry (timeCut (n : ℝ≥0) X - X)) 2
          (lebesgueNNReal.prod P)) atTop (𝓝 0) := by
    have h := hlimS.add htail
    simpa only [S, add_zero] using h
  have hcutlim : Tendsto (fun n : ℕ ↦
      eLpNorm (Function.uncurry (timeCut (n : ℝ≥0) (S n).toProcess - X)) 2
        (lebesgueNNReal.prod P)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (.of_forall fun n ↦ zero_le) (.of_forall fun n ↦ hcutBound n)
  have hJL2 : Tendsto (fun n : ℕ ↦ eLpNorm (J (n : ℝ≥0) - γ) 2 P) atTop (𝓝 0) :=
    hγL2.comp tendsto_natCast_atTop_atTop
  have hintBound (n : ℕ) : eLpNorm ((S n).integral B (n : ℝ≥0) - γ) 2 P ≤
      eLpNorm (Function.uncurry ((S n).toProcess - X)) 2 (lebesgueNNReal.prod P) +
        eLpNorm (J (n : ℝ≥0) - γ) 2 P := by
    have hsplit : (S n).integral B (n : ℝ≥0) - γ =
        ((S n).integral B (n : ℝ≥0) - J (n : ℝ≥0)) + (J (n : ℝ≥0) - γ) := by
      funext ω
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    rw [hsplit]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (hStep (S n) (n : ℝ≥0)) le_rfl)
  have hintUpper : Tendsto (fun n ↦
      eLpNorm (Function.uncurry ((S n).toProcess - X)) 2 (lebesgueNNReal.prod P) +
        eLpNorm (J (n : ℝ≥0) - γ) 2 P) atTop (𝓝 0) := by
    have h := hlimS.add hJL2
    simpa only [S, add_zero] using h
  have hintlim : Tendsto (fun n : ℕ ↦ eLpNorm ((S n).integral B (n : ℝ≥0) - γ) 2 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hintUpper
      (.of_forall fun n ↦ zero_le) (.of_forall fun n ↦ hintBound n)
  have hcutgrid : Tendsto (fun n : ℕ ↦ eLpNorm (Function.uncurry
      ((fun t ω ↦ if t ≤ (n : ℝ≥0) then (S n).toProcess t ω else 0) - X)) 2
        (lebesgueNNReal.prod P)) atTop (𝓝 0) := by
    have h := hcutlim
    simp_rw [uncurry_sub] at h ⊢
    have hdef (n : ℕ) : timeCut (n : ℝ≥0) (S n).toProcess =
        (fun t ω ↦ if t ≤ (n : ℝ≥0) then (S n).toProcess t ω else 0) := rfl
    simp_rw [hdef] at h
    simpa only [S] using h
  obtain ⟨Y, hver, hdiv⟩ := TerminalDuality.gridLimit (μ := lebesgueNNReal) le_rfl hζ hζm hBm hBζ'
    hfilter ha hbound (fun n ↦ (n : ℝ≥0)) hX (by simpa only [S] using hcutgrid)
      (by simpa only [S] using hintlim)
  refine ⟨Y, γ, hver, hdiv, fun _ ↦ J, fun _ ↦ hJ, ?_⟩
  filter_upwards [hγae] with ω hω
  simpa using hω

set_option linter.style.haveILetI false in
/-- On the unit horizon, a progressive square-integrable process vanishing after time one has a
divergence equal to its time-one stochastic integral, with the Itô isometry bound. -/
theorem TerminalDuality.exists_hasDivergence_isStochasticIntegral_one
    {Ω : Type u} {m : MeasurableSpace Ω} {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B X : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) (hB : IsBrownianReal B P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    (hX : MemLp (Function.uncurry X) 2 (lebesgueNNReal.prod P))
    (hXprog : IsStronglyProgressive 𝓕 X)
    (hXzero : ∀ᵐ p ∂((lebesgueNNReal.restrict (Set.Ioi (1 : ℝ≥0))).prod P), X p.1 p.2 = 0) :
    ∃ (Y : Ω → Lp ℝ 2 lebesgueNNReal) (J : ℝ≥0 → Ω → ℝ),
      IsLpProcessVersion ζ P X Y ∧ HasDivergence ζ P Y (J 1) ∧
      IsStochasticIntegral 𝓕 P B X J ∧
      eLpNorm (J 1) 2 P ≤ eLpNorm (Function.uncurry X) 2 (lebesgueNNReal.prod P) := by
  classical
  letI sigmaFiniteLebesgueNNReal : SigmaFinite lebesgueNNReal :=
    Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hBm : ∀ t, Measurable (B t) :=
    Kallenberg.Internal.BrownianCalculus.measurable_of_isCompleteInducedFiltration h𝓕
  have hBζ' : ∀ t, ∃ ht : lebesgueNNReal (Set.Ioc 0 t) ≠ ∞,
      B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)) := fun t ↦
    ⟨measure_Ioc_ne_top le_rfl 0 t, hBζ t⟩
  have hfilter : ∀ a, 𝓕 a ≤ P.completionWithin
      (⨆ (u : ℝ≥0) (_ : u ≤ a), MeasurableSpace.comap (B u) inferInstance)
      (iSup₂_le fun u _ ↦ (hBm u).comap_le) := by
    intro a
    rw [h𝓕.eq_sup a, Kallenberg.Internal.BrownianCalculus.completionWithin_eq_sup_generateFrom_null
      (rawPast_le hBm a)]
  obtain ⟨k, Z, ha, hbound, hlimS⟩ := StepDensity.steps hX hXprog
  let S : ℕ → StepProcess 𝓕 := fun n ↦ dyadicSampledStep (Z n) (ha n) (k n)
  obtain ⟨hcomp, hrc, hfil⟩ :=
    Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianReal_of_isCompleteInducedFiltration hB h𝓕
  letI isRightContinuousFiltration : 𝓕.IsRightContinuous := hrc
  obtain ⟨hBclm, hBcov⟩ := isCovariation_brownian hB hfil.hasIndepFutureIncrements
  obtain ⟨J, γ, hJ, -, hγae, hγL2, hJbound, hStep⟩ :=
    ItoEstimate.integrate (F := 𝓕) hcomp NNReal.continuous_coe NNReal.coe_mono
      (by rw [Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal])
      hBclm hBcov hXprog hX
  have htailzero : eLpNorm (Function.uncurry (timeCut 1 X - X)) 2
      (lebesgueNNReal.prod P) = 0 := by
    rw [← eLpNorm_zero (p := (2 : ℝ≥0∞)) (μ := lebesgueNNReal.prod P) (ε := ℝ)]
    apply eLpNorm_congr_ae
    apply ae_of_ae_restrict_of_ae_restrict_compl (Set.Iic (1 : ℝ≥0) ×ˢ Set.univ)
    · filter_upwards [ae_restrict_mem (measurableSet_Iic.prod MeasurableSet.univ)] with p hp
      have ht : p.1 ≤ 1 := hp.1
      simp [timeCut, Function.uncurry, ht]
    · rw [show (Set.Iic (1 : ℝ≥0) ×ˢ Set.univ)ᶜ = Set.Ioi 1 ×ˢ Set.univ by
        ext p
        simp [Set.Iic, Set.Ioi], ← Measure.restrict_prod_eq_prod_univ]
      have hmem : ∀ᵐ p ∂((lebesgueNNReal.restrict (Set.Ioi (1 : ℝ≥0))).prod P),
          p ∈ Set.Ioi 1 ×ˢ Set.univ := by
        rw [Measure.restrict_prod_eq_prod_univ]
        exact ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)
      filter_upwards [hXzero, hmem] with p hp hpmem
      have ht : (1 : ℝ≥0) < p.1 := hpmem.1
      simp [timeCut, Function.uncurry, not_le_of_gt ht, hp]
  have hcutBound (n : ℕ) :
      eLpNorm (Function.uncurry (timeCut 1 (S n).toProcess - X)) 2
          (lebesgueNNReal.prod P) ≤
        eLpNorm (Function.uncurry ((S n).toProcess - X)) 2 (lebesgueNNReal.prod P) := by
    have h := eLpNorm_timeCut_sub_le (ν := P) (S n).toProcess X 1
    rwa [htailzero, add_zero] at h
  have hcutlim : Tendsto (fun n : ℕ ↦
      eLpNorm (Function.uncurry (timeCut 1 (S n).toProcess - X)) 2
        (lebesgueNNReal.prod P)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [S] using hlimS)
      (.of_forall fun n ↦ zero_le) (.of_forall fun n ↦ hcutBound n)
  have hintlim : Tendsto (fun n : ℕ ↦ eLpNorm ((S n).integral B 1 - J 1) 2 P) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [S] using hlimS)
    · exact .of_forall fun n ↦ zero_le
    · exact .of_forall fun n ↦ hStep (S n) 1
  have hcutgrid : Tendsto (fun n : ℕ ↦ eLpNorm (Function.uncurry
      ((fun t ω ↦ if t ≤ 1 then (S n).toProcess t ω else 0) - X)) 2
        (lebesgueNNReal.prod P)) atTop (𝓝 0) := by
    have h := hcutlim
    simp_rw [uncurry_sub] at h ⊢
    have hdef (n : ℕ) : timeCut 1 (S n).toProcess =
        (fun t ω ↦ if t ≤ 1 then (S n).toProcess t ω else 0) := rfl
    simp_rw [hdef] at h
    simpa only [S] using h
  obtain ⟨Y, hver, hdiv⟩ := TerminalDuality.gridLimit (μ := lebesgueNNReal) le_rfl hζ hζm hBm hBζ'
    hfilter ha hbound (fun _ ↦ 1) hX (by simpa only [S] using hcutgrid)
      (by simpa only [S] using hintlim)
  exact ⟨Y, J, hver, hdiv, hJ, hJbound 1⟩

end

end Kallenberg.Internal.MalliavinCalculus
