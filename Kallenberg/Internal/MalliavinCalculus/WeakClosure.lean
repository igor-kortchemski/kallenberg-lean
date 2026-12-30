/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.MalliavinCalculus.Closability
public import Kallenberg.Internal.MalliavinCalculus.ConvexTails
public import Kallenberg.Internal.MalliavinCalculus.ExponentTransfer
public import Kallenberg.Internal.MalliavinCalculus.GraphLimits
public import Kallenberg.Internal.MalliavinCalculus.NormingTests
public import Kallenberg.Internal.MalliavinCalculus.SmoothCore
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Auxiliary results: Energy criterion and full weak convergence

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`.

A closed convex set of pairs, with second components in `L^p` for `1 < p < ∞`, is closed under
strong convergence of the first component along a bounded sequence of second components: convex
combinations of the tails converge strongly. If moreover the first component determines the second
one, then the second components converge weakly. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

/-- Let `G` be a closed convex set of pairs whose second component is in `L^p`, `1 < p < ∞`. If
pairs of `G` have strongly convergent first components and bounded second components, then some pair
of `G` has the limit as first component, and its second component lies in every closed convex set
containing all the second components. -/
theorem WeakClosure.cluster {Ω : Type*} {H : Type*} {E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {G : Set (E × Lp H p P)} (hG : Convex ℝ G) (hGc : IsClosed G) {X : ℕ → E} {Y : ℕ → Lp H p P} {x₀ : E}
    (hXY : ∀ n, (X n, Y n) ∈ G) (hX : Tendsto X atTop (𝓝 x₀)) (hY : ∃ B : ℝ, ∀ n, ‖Y n‖ ≤ B) :
    ∃ y, (x₀, y) ∈ G ∧ ∀ C : Set (Lp H p P), Convex ℝ C → IsClosed C → (∀ n, Y n ∈ C) → y ∈ C := by
  obtain ⟨v, y, hv, hvy⟩ := ConvexTails.tails hp hp_top Y hY
  let Z : ℕ → E × Lp H p P := fun n ↦ (X n, Y n)
  have hlift (n : ℕ) : ∃ z ∈ convexHull ℝ (Z '' Set.Ici n), z.2 = v n := by
    have h : v n ∈ LinearMap.snd ℝ E (Lp H p P) '' convexHull ℝ (Z '' Set.Ici n) := by
      rw [LinearMap.image_convexHull, Set.image_image]
      exact hv n
    exact h
  choose z hz hzv using hlift
  have hz₁ : Tendsto (fun n ↦ (z n).1) atTop (𝓝 x₀) := by
    refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hX.eventually (Metric.closedBall_mem_nhds x₀ hε))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hsub : convexHull ℝ (Z '' Set.Ici n) ⊆
        LinearMap.fst ℝ E (Lp H p P) ⁻¹' Metric.closedBall x₀ ε := by
      refine convexHull_min ?_ ((convex_closedBall x₀ ε).linear_preimage _)
      rintro _ ⟨k, hk, rfl⟩
      exact hN k (hn.trans hk)
    exact hsub (hz n)
  have hz₂ : Tendsto (fun n ↦ (z n).2) atTop (𝓝 y) := by simpa only [hzv] using hvy
  refine ⟨y, hGc.mem_of_tendsto (hz₁.prodMk_nhds hz₂) (Eventually.of_forall fun n ↦ ?_), fun C hC hCc hYC ↦ ?_⟩
  · refine convexHull_min ?_ hG (hz n)
    rintro _ ⟨k, -, rfl⟩
    exact hXY k
  · refine hCc.mem_of_tendsto hvy (Eventually.of_forall fun n ↦ convexHull_min ?_ hC (hv n))
    rintro _ ⟨k, -, rfl⟩
    exact hYC k

/-- Let `G` be a closed convex set of pairs whose second component is in `L^p`, `1 < p < ∞`, and is
determined by the first one. If pairs of `G` have strongly convergent first components and bounded
second components, then the second components converge weakly, and the pair of the limits is in `G`.
-/
theorem WeakClosure.weakLimit {Ω : Type*} {H : Type*} {E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    {G : Set (E × Lp H p P)} (hG : Convex ℝ G) (hGc : IsClosed G)
    (hGu : ∀ x y y', (x, y) ∈ G → (x, y') ∈ G → y = y') {X : ℕ → E} {Y : ℕ → Lp H p P} {x₀ : E}
    (hXY : ∀ n, (X n, Y n) ∈ G) (hX : Tendsto X atTop (𝓝 x₀)) (hY : ∃ B : ℝ, ∀ n, ‖Y n‖ ≤ B) :
    ∃ y, (x₀, y) ∈ G ∧ ∀ L : Lp H p P →L[ℝ] ℝ, Tendsto (fun n ↦ L (Y n)) atTop (𝓝 (L y)) := by
  obtain ⟨y, hy, -⟩ := WeakClosure.cluster hp hp_top hG hGc hXY hX hY
  have key (L : Lp H p P →L[ℝ] ℝ) (a : ℝ) (ha : L y < a) : ∀ᶠ n in atTop, L (Y n) < a := by
    by_contra hcon
    have hfreq : ∃ᶠ n in atTop, a ≤ L (Y n) := by
      simpa only [Filter.not_eventually, not_lt] using hcon
    obtain ⟨φ, hφ, hφa⟩ := subseq_forall_of_frequently (x := id) (p := fun n ↦ a ≤ L (Y n)) tendsto_id hfreq
    obtain ⟨y', hy', hC⟩ := WeakClosure.cluster hp hp_top hG hGc (fun n ↦ hXY (φ n)) (hX.comp hφ)
      (hY.imp fun B hB n ↦ hB (φ n))
    have h := hC {w | a ≤ L w} (convex_halfSpace_ge L.toLinearMap.isLinear a)
      (isClosed_le continuous_const L.continuous) hφa
    rw [← hGu x₀ y y' hy hy'] at h
    exact absurd ha (not_lt.2 h)
  refine ⟨y, hy, fun L ↦ tendsto_order.2 ⟨fun a ha ↦ ?_, key L⟩⟩
  filter_upwards [key (-L) (-a) (neg_lt_neg ha)] with n hn
  exact neg_lt_neg_iff.1 hn

/-- [kallenberg2021], Lemma 21.6: weak closure of the derivative. Each approximant is in the domain
of the `L²` derivative, and the sequence of real variables converges strongly in `L^p`; nothing is
assumed on the `L^p` norms of the derivatives. The boundedness condition uses `ℝ≥0∞`, so it is
meaningful for every `p`. The weak limit in (i) is an `L^p` derivative of `ξ`. -/
theorem hasMalliavinDerivative_weak_closure {Ω : Type u} {H : Type v} {m : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] [CompleteSpace H] [SeparableSpace H]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞)
    {ξ : ℕ → Ω → ℝ} {U : ℕ → Ω → H} {ξ₀ : Ω → ℝ}
    (hξ₂ : ∀ n, HasMalliavinDerivative ζ P 2 (ξ n) (U n))
    (hξp : ∀ n, MemGaussianLp ζ (ξ n) p P) (hξ₀p : MemGaussianLp ζ ξ₀ p P)
    (hlim : Tendsto (fun n ↦ eLpNorm (fun ω ↦ ξ n ω - ξ₀ ω) p P) atTop (𝓝 0)) :
    (∃ U₀, HasMalliavinDerivative ζ P p ξ₀ U₀ ∧ TendstoWeaklyInGaussianLp ζ P p U U₀) ↔
      (⨆ n, eLpNorm (U n) p P) < ∞ := by
  refine ⟨fun ⟨U₀, _, hw⟩ ↦ NormingTests.bounded hζm hp hw, fun hb ↦ ?_⟩
  have : Fact (1 ≤ p) := ⟨hp.le⟩
  have hUp (n : ℕ) : MemGaussianLp ζ (U n) p P :=
    ⟨memLp_iff.2 ((le_iSup (fun n ↦ eLpNorm (U n) p P) n).trans_lt hb), (hξ₂ n).2.1.2⟩
  have hD (n : ℕ) : HasMalliavinDerivative ζ P p (ξ n) (U n) := by
    rcases le_total p 2 with h | h
    · exact ((hasMalliavinDerivative_iff_of_le hζ hζm hp.le h ENNReal.ofNat_ne_top).1 (hξ₂ n)).1
    · exact (hasMalliavinDerivative_iff_of_le hζ hζm one_le_two h hp_top).2 ⟨hξ₂ n, hξp n, hUp n⟩
  obtain ⟨huniq, -, -, hlin, -⟩ := hasMalliavinDerivative_ae_eq hζ hζm hp.le hp_top
  let G : Set (Lp ℝ p P × Lp H p P) := {z | HasMalliavinDerivative ζ P p z.1 z.2}
  have hG : Convex ℝ G := by
    intro z hz w hw a b _ _ _
    refine hasMalliavinDerivative_congr (hlin a b _ _ _ _ hz hw) ?_ ?_
    · filter_upwards [Lp.coeFn_add (a • z.1) (b • w.1), Lp.coeFn_smul a z.1, Lp.coeFn_smul b w.1]
        with ω h₁ h₂ h₃
      simp only [Prod.fst_add, Prod.smul_fst, h₁, h₂, h₃, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · filter_upwards [Lp.coeFn_add (a • z.2) (b • w.2), Lp.coeFn_smul a z.2, Lp.coeFn_smul b w.2]
        with ω h₁ h₂ h₃
      simp only [Prod.snd_add, Prod.smul_snd, h₁, h₂, h₃, Pi.add_apply, Pi.smul_apply]
  have hGc : IsClosed G := by
    refine IsSeqClosed.isClosed fun z w hz hzw ↦ ?_
    exact SmoothCore.closed hζm hp.le hp_top (fun n ↦ (z n).1) (fun n ↦ (z n).2) w.1 w.2 hz
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ((continuous_fst.tendsto w).comp hzw))
      ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 ((continuous_snd.tendsto w).comp hzw))
  have hGu (x : Lp ℝ p P) (y y' : Lp H p P) (hy : (x, y) ∈ G) (hy' : (x, y') ∈ G) : y = y' :=
    Lp.ext (huniq _ _ _ hy hy')
  have hbound : ∃ B : ℝ, ∀ n, ‖(hUp n).1.toLp (U n)‖ ≤ B := by
    refine ⟨(⨆ n, eLpNorm (U n) p P).toReal, fun n ↦ ?_⟩
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono hb.ne (le_iSup (fun n ↦ eLpNorm (U n) p P) n)
  obtain ⟨y, hy, hweak⟩ := WeakClosure.weakLimit hp hp_top hG hGc hGu
    (X := fun n ↦ (hξp n).1.toLp (ξ n)) (Y := fun n ↦ (hUp n).1.toLp (U n)) (x₀ := hξ₀p.1.toLp ξ₀)
    (fun n ↦ hasMalliavinDerivative_congr (hD n) (hξp n).1.coeFn_toLp.symm (hUp n).1.coeFn_toLp.symm)
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n ↦ (hξp n).1) _ hξ₀p.1).2 hlim) hbound
  have hy₀ : HasMalliavinDerivative ζ P p ξ₀ y :=
    hasMalliavinDerivative_congr hy hξ₀p.1.coeFn_toLp Filter.EventuallyEq.rfl
  refine ⟨y, hy₀, hp.le, hp_top, hUp, hy₀.2.1, fun q hpq V hV ↦ ?_⟩
  have : ENNReal.HolderConjugate p q := hpq
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let L : Lp H p P →L[ℝ] ℝ := ((innerSL ℝ).lpPairing P p q).flip (hV.1.toLp V)
  have hL (z : Lp H p P) {W : Ω → H} (hW : z =ᵐ[P] W) : L z = ∫ ω, inner ℝ (W ω) (V ω) ∂P := by
    change (innerSL ℝ).lpPairing P p q z (hV.1.toLp V) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hW, hV.1.coeFn_toLp] with ω h₁ h₂
    rw [h₁, h₂]
    exact innerSL_apply_apply ℝ _ _
  have h := hweak L
  rw [hL y Filter.EventuallyEq.rfl] at h
  exact h.congr fun n ↦ hL _ (hUp n).1.coeFn_toLp

end Kallenberg.Internal.MalliavinCalculus
