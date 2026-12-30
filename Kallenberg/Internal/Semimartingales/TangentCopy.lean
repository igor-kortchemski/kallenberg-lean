/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.Semimartingales.InitialEnlargement
public import Kallenberg.Internal.Semimartingales.IncrementLaw
-- `import all` for the private `pairwise_disjoint_Ioc_fin`
import all Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.Semimartingales.Representation
public import Kallenberg.Internal.Semimartingales.TripleVersions
public import Kallenberg.Internal.Semimartingales.GaussianPaths
public import Kallenberg.Internal.Semimartingales.SiteKernel
public import Kallenberg.Internal.Brownian.StrongMarkov
-- `import all` for the private `measurable_limUnder_atTop`
import all Kallenberg.Internal.Brownian.StrongMarkov
import Kallenberg.Internal.InfinitelyDivisible.LevyIto
import Kallenberg.Conditioning.Basic
import Kallenberg.Internal.RandomWalk.Walks
import Kallenberg.Internal.PointProcesses.IndependentMarkedIncrements
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.Internal.PointProcesses.PoissonLaw
import Kallenberg.Internal.LevyProcesses.JumpIntegrals
import Kallenberg.Internal.Semimartingales.AtomLevels
import Kallenberg.Internal.Semimartingales.JumpWindows
import Kallenberg.Internal.Semimartingales.MatrixRoot
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Auxiliary results: Conditional independence on the extension

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialConstruction`.

A semi-martingale whose local characteristics `χ` are known at time `0` is a measurable function of
`χ` and of its drivers: the continuous martingale part and the jump measure. The law of the drivers
given the initial σ-field is a kernel in `χ`, so the same holds for the path. This kernel gives the
uniqueness in law, the conditional independence of the initial σ-field given `χ`, and the
conditional independence of the increments. -/

@[expose] public section

attribute [local instance] Kallenberg.Internal.Semimartingales.GaussianPaths.gaussianPathsMarkov Kallenberg.Internal.Semimartingales.SiteKernel.siteKernelMarkov

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.Semimartingales

namespace TangentCopy

open Kallenberg.Internal.LevyProcesses

/-! ### Conditional laws given by a kernel -/

section Kernels

variable {Ω T S : Type*} {G 𝒢 m : MeasurableSpace Ω} [MeasurableSpace T] [MeasurableSpace S] {P : Measure Ω}
  [IsProbabilityMeasure P] {χ : Ω → T} {D : Ω → S} {K : Kernel T S} [IsMarkovKernel K]

/-- If the law of `D` on the events of `G` is the mixture of a kernel in the `G`-measurable variable
`χ`, then so is the joint law of `(χ, D)`. -/
private lemma map_prodMk_eq (hG : G ≤ m) (hχ : Measurable[G] χ) (hD : Measurable D)
    (h : ∀ E, MeasurableSet[G] E → (P.restrict E).map D = (P.restrict E).bind fun ω ↦ K (χ ω)) {E : Set Ω} (hE : MeasurableSet[G] E) :
    (P.restrict E).map (fun ω ↦ (χ ω, D ω)) = ((P.restrict E).map χ) ⊗ₘ K := by
  have hχm : Measurable χ := hχ.mono hG le_rfl
  have hKm : Measurable fun ω ↦ K (χ ω) := K.measurable.comp hχm
  refine Measure.ext_prod fun {s B} hs hB ↦ ?_
  have h1 := congrArg (fun μ : Measure S ↦ μ B) (h _ (@MeasurableSet.inter _ G _ _ (hχ hs) hE))
  simp only [Measure.map_apply hD hB, Measure.restrict_apply (hD hB)] at h1
  rw [Measure.bind_apply hB hKm.aemeasurable] at h1
  rw [Measure.map_apply (hχm.prodMk hD) (hs.prod hB), Measure.restrict_apply ((hχm.prodMk hD) (hs.prod hB)),
    Measure.compProd_apply_prod hs hB, setLIntegral_map hs (K.measurable_coe hB) hχm, Measure.restrict_restrict (hχm hs), ← h1]
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
  tauto

/-- If the law of `X` on the events of `G` is the mixture of a kernel in `χ`, the kernel gives the
conditional probabilities of the events of `X` for all the σ-fields between `σ(χ)` and `G`. -/
private lemma condExp_preimage_eq (hG : G ≤ m) {X : Ω → S} (hX : Measurable X)
    (h : ∀ E, MeasurableSet[G] E → (P.restrict E).map X = (P.restrict E).bind fun ω ↦ K (χ ω)) (h𝒢 : 𝒢 ≤ G)
    (hχ : Measurable[𝒢] χ) {B : Set S} (hB : MeasurableSet B) : P⟦X ⁻¹' B | 𝒢⟧ =ᵐ[P] fun ω ↦ (K (χ ω) B).toReal := by
  have hle : 𝒢 ≤ m := h𝒢.trans hG
  have hχm : Measurable χ := hχ.mono hle le_rfl
  have hg : Measurable[𝒢] fun ω ↦ (K (χ ω) B).toReal := ((K.measurable_coe hB).ennreal_toReal).comp hχ
  have hgi : Integrable (fun ω ↦ (K (χ ω) B).toReal) P := by
    refine Integrable.of_bound (hg.mono hle le_rfl).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle ((integrable_const (1 : ℝ)).indicator (hX hB)) (fun s _ _ ↦ hgi.integrableOn)
    (fun s hs _ ↦ ?_) hg.stronglyMeasurable.aestronglyMeasurable).symm
  have hKm : Measurable fun ω ↦ K (χ ω) := K.measurable.comp hχm
  have hKB : Measurable fun ω ↦ K (χ ω) B := (K.measurable_coe hB).comp hχm
  have h1 := congrArg (fun μ : Measure S ↦ μ B) (h s (h𝒢 s hs))
  simp only [Measure.map_apply hX hB] at h1
  rw [Measure.bind_apply hB hKm.aemeasurable] at h1
  rw [integral_toReal hKB.aemeasurable (ae_of_all _ fun ω ↦ measure_lt_top _ _), ← h1,
    integral_indicator (hX hB)]
  simp [Measure.real]

end Kernels

/-! ### The triples and the drivers -/

section Drivers

variable {d : ℕ}

local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄
local notation "𝐓" => Measure 𝐉 × (ℝ≥0 → Fin d → Fin d → ℝ) × (ℝ≥0 → 𝐄)
local notation "𝐒" => (ℝ≥0 → 𝐄) × Measure 𝐉

private lemma measurable_coePath : Measurable fun (w : C(ℝ≥0, 𝐄)) (t : ℝ≥0) ↦ w t :=
  measurable_pi_iff.2 fun t ↦ ContinuousMap.measurable_eval t

/-- The conditional law of the continuous martingale part, given the characteristics. -/
private noncomputable def pathLaw (d : ℕ) : Kernel
    (Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) × (ℝ≥0 → Fin d → Fin d → ℝ) × (ℝ≥0 → EuclideanSpace ℝ (Fin d)))
    (ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
  ((GaussianPaths.law d).comap (fun c ↦ c.2.1) (measurable_fst.comp measurable_snd)).map fun w t ↦ w t

private instance isMarkovKernel_pathLaw : IsMarkovKernel (pathLaw d) := Kernel.IsMarkovKernel.map _ measurable_coePath

/-- The conditional law of the continuous martingale part and of the jump measure, given the
characteristics. -/
private noncomputable def driverLaw (d : ℕ) : Kernel
    (Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) × (ℝ≥0 → Fin d → Fin d → ℝ) × (ℝ≥0 → EuclideanSpace ℝ (Fin d)))
    ((ℝ≥0 → EuclideanSpace ℝ (Fin d)) × Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) :=
  pathLaw d ×ₖ (SiteKernel.law d).comap (fun c ↦ c.1) measurable_fst

private instance isMarkovKernel_driverLaw : IsMarkovKernel (driverLaw d) := by
  unfold driverLaw
  infer_instance

private lemma driverLaw_apply (c : 𝐓) :
    driverLaw d c = ((GaussianPaths.law d c.2.1).map fun w t ↦ w t).prod (SiteKernel.law d c.1) := by
  rw [driverLaw, Kernel.prod_apply, pathLaw, Kernel.map_apply _ measurable_coePath, Kernel.comap_apply, Kernel.comap_apply]

/-- The approximation of the value at `t`, with the jumps larger than `r`, as a function of the
characteristics and of the drivers. -/
private noncomputable def approx (r : ℝ) (t : ℝ≥0) (z : 𝐓 × 𝐒) : 𝐄 :=
  z.2.1 t + z.1.2.2 t + compensatedJumpSum z.2.2 z.1.1 (jumpsAbove 𝐄 r) t

private lemma measurable_compensatedJumpSum_pair (r : ℝ) (t : ℝ≥0) :
    Measurable fun p : Measure 𝐉 × Measure 𝐉 ↦ compensatedJumpSum p.1 p.2 (jumpsAbove 𝐄 r) t := by
  have hS : MeasurableSet (jumpsAbove 𝐄 r ∩ smallJumps 𝐄 t) := (measurableSet_jumpsAbove 𝐄 r).inter (measurableSet_smallJumps 𝐄 t)
  have h1 := Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure (measurable_jump_val (E := 𝐄)) hS
  have h2 := Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure (measurable_jump_val (E := 𝐄)) (measurableSet_largeJumps 𝐄 t)
  exact ((h1.comp measurable_fst).sub (h1.comp measurable_snd)).add (h2.comp measurable_fst)

private lemma measurable_approx (r : ℝ) (t : ℝ≥0) : Measurable (approx (d := d) r t) := by
  have h1 : Measurable fun z : 𝐓 × 𝐒 ↦ z.2.1 t := (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
  have h2 : Measurable fun z : 𝐓 × 𝐒 ↦ z.1.2.2 t :=
    (measurable_pi_apply t).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have h3 : Measurable fun z : 𝐓 × 𝐒 ↦ (z.2.2, z.1.1) := (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_fst)
  exact (h1.add h2).add ((measurable_compensatedJumpSum_pair r t).comp h3)

/-- The set of the points with a time in `(s, t]`. -/
private def strip (d : ℕ) (s t : ℝ≥0) : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := Set.Ioc s t ×ˢ Set.univ

private lemma measurableSet_strip (s t : ℝ≥0) : MeasurableSet (strip d s t) := measurableSet_Ioc.prod MeasurableSet.univ

/-- The drivers of the increment from `s` to `t`. -/
private noncomputable def pieces (s t : ℝ≥0) (y : 𝐒) : 𝐄 × Measure 𝐉 := (y.1 t - y.1 s, y.2.restrict (strip d s t))

private lemma measurable_pieces (s t : ℝ≥0) : Measurable (pieces (d := d) s t) :=
  (((measurable_pi_apply t).comp measurable_fst).sub ((measurable_pi_apply s).comp measurable_fst)).prodMk
    ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_strip s t)).comp measurable_snd)

/-- The approximation of the increment from `s` to `t`, as a function of the characteristics and of
the drivers of this increment. -/
private noncomputable def approxIncrement (r : ℝ) (s t : ℝ≥0) (z : 𝐓 × (𝐄 × Measure 𝐉)) : 𝐄 :=
  z.2.1 + (z.1.2.2 t - z.1.2.2 s) + compensatedJumpSum z.2.2 (z.1.1.restrict (strip d s t)) (jumpsAbove 𝐄 r) t

private lemma measurable_approxIncrement (r : ℝ) (s t : ℝ≥0) : Measurable (approxIncrement (d := d) r s t) := by
  have h1 : Measurable fun z : 𝐓 × (𝐄 × Measure 𝐉) ↦ z.2.1 := measurable_fst.comp measurable_snd
  have h2 (u : ℝ≥0) : Measurable fun z : 𝐓 × (𝐄 × Measure 𝐉) ↦ z.1.2.2 u :=
    (measurable_pi_apply u).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have h3 : Measurable fun z : 𝐓 × (𝐄 × Measure 𝐉) ↦ (z.2.2, z.1.1.restrict (strip d s t)) :=
    (measurable_snd.comp measurable_snd).prodMk
      ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_strip s t)).comp (measurable_fst.comp measurable_fst))
  exact (h1.add ((h2 t).sub (h2 s))).add ((measurable_compensatedJumpSum_pair r t).comp h3)

/-- An integral for the restriction of a measure is the difference of two integrals. -/
private lemma integral_restrict_eq_sub {ρ : Measure 𝐉} {S₁ S₂ I : Set 𝐉} (h₂ : MeasurableSet S₂) (hI : MeasurableSet I)
    (h : S₂ = S₁ ∪ S₂ ∩ I) (hd : Disjoint S₁ (S₂ ∩ I)) (hint : IntegrableOn (fun p : 𝐉 ↦ p.2.val) S₂ ρ) :
    ∫ p in S₂, p.2.val ∂ρ.restrict I = (∫ p in S₂, p.2.val ∂ρ) - ∫ p in S₁, p.2.val ∂ρ := by
  have h1 : IntegrableOn (fun p : 𝐉 ↦ p.2.val) S₁ ρ := hint.mono_set (h ▸ Set.subset_union_left)
  have h2 := setIntegral_union hd (h₂.inter hI) h1 (hint.mono_set Set.inter_subset_left)
  rw [← h] at h2
  rw [setIntegral_restrict_measure h₂, h2, add_sub_cancel_left]

/-- The increment of the compensated sum of the jumps larger than `r` depends only on the
restrictions of the measures to the times between. -/
private lemma compensatedJumpSum_restrict {x μ : Measure 𝐉} (hx : x.IsPointMeasure) (hμ : μ.IsBoundedlyFinite) {r : ℝ} (hr : 0 < r) {s t : ℝ≥0}
    (hst : s ≤ t) : compensatedJumpSum (x.restrict (strip d s t)) (μ.restrict (strip d s t)) (jumpsAbove 𝐄 r) t =
      compensatedJumpSum x μ (jumpsAbove 𝐄 r) t - compensatedJumpSum x μ (jumpsAbove 𝐄 r) s := by
  have hxb := Kallenberg.Internal.PointProcesses.isBoundedlyFinite_of_isPointMeasure hx
  have hS : MeasurableSet (jumpsAbove 𝐄 r ∩ smallJumps 𝐄 t) := (measurableSet_jumpsAbove 𝐄 r).inter (measurableSet_smallJumps 𝐄 t)
  have key (A : Set (JumpVector 𝐄)) : (Set.Ioc 0 t ×ˢ A = Set.Ioc 0 s ×ˢ A ∪ Set.Ioc 0 t ×ˢ A ∩ strip d s t) ∧
      Disjoint (Set.Ioc 0 s ×ˢ A) (Set.Ioc 0 t ×ˢ A ∩ strip d s t) := by
    constructor
    · ext p
      simp only [strip, Set.mem_union, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true]
      constructor
      · rintro ⟨h1, h2⟩
        rcases le_or_gt p.1 s with h | h
        · exact Or.inl ⟨⟨h1.1, h⟩, h2⟩
        · exact Or.inr ⟨⟨h1, h2⟩, h, h1.2⟩
      · rintro (⟨h1, h2⟩ | h)
        · exact ⟨⟨h1.1, h1.2.trans hst⟩, h2⟩
        · exact h.1
    · rw [Set.disjoint_left]
      rintro p ⟨h1, -⟩ ⟨-, h2, -⟩
      exact absurd h1.2 (not_le.2 h2.1)
  have e1 (u : ℝ≥0) : jumpsAbove 𝐄 r ∩ smallJumps 𝐄 u = Set.Ioc 0 u ×ˢ {x | r < ‖x.val‖ ∧ ‖x.val‖ ≤ 1} := by
    ext p
    simp only [jumpsAbove, smallJumps, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod]
    tauto
  have i1 {ρ : Measure 𝐉} (hρ : ρ.IsBoundedlyFinite) : IntegrableOn (fun p : 𝐉 ↦ p.2.val) (jumpsAbove 𝐄 r ∩ smallJumps 𝐄 t) ρ := by
    rw [jumpsAbove_inter_smallJumps]
    exact integrableOn_jumpShell_of_isBoundedlyFinite hρ hr t
  have i2 : IntegrableOn (fun p : 𝐉 ↦ p.2.val) (largeJumps 𝐄 t) x :=
    integrableOn_jump_of_isPointMeasure hx (measurableSet_largeJumps 𝐄 t) (isBounded_largeJumps 𝐄 t)
  have h1 := key {x | r < ‖x.val‖ ∧ ‖x.val‖ ≤ 1}
  have h2 := key {x | 1 < ‖x.val‖}
  rw [← e1, ← e1] at h1
  rw [← largeJumps_eq_prod, ← largeJumps_eq_prod] at h2
  have hI := measurableSet_strip (d := d) s t
  rw [compensatedJumpSum, compensatedJumpSum, compensatedJumpSum, integral_restrict_eq_sub hS hI h1.1 h1.2 (i1 hxb),
    integral_restrict_eq_sub hS hI h1.1 h1.2 (i1 hμ), integral_restrict_eq_sub (measurableSet_largeJumps 𝐄 t) hI h2.1 h2.2 i2]
  abel

private lemma approx_sub_approx {z : 𝐓 × 𝐒} (hx : z.2.2.IsPointMeasure) (hμ : z.1.1.IsBoundedlyFinite) {r : ℝ} (hr : 0 < r) {s t : ℝ≥0}
    (hst : s ≤ t) : approxIncrement r s t (z.1, pieces s t z.2) = approx r t z - approx r s z := by
  simp only [approxIncrement, approx, pieces]
  rw [compensatedJumpSum_restrict hx hμ hr hst]
  abel

/-! ### The independence of the drivers of the increments -/

/-- The characteristics are regular: the matrix clock is continuous, `0` at time `0`, with positive
semidefinite increments, and the measure is the intensity of an extended Poisson process. -/
private structure Regular (c : 𝐓) : Prop where
  clock_zero : c.2.1 0 = 0
  clock_continuous : Continuous c.2.1
  clock_posSemidef : ∀ s t, s ≤ t → (Matrix.of (c.2.1 t) - Matrix.of (c.2.1 s)).PosSemidef
  isBoundedlyFinite : c.1.IsBoundedlyFinite
  measure_zero : c.1 ({0} ×ˢ Set.univ) = 0
  measure_le_one : ∀ s, c.1 ({s} ×ˢ Set.univ) ≤ 1

/-- For regular characteristics, the drivers of the successive increments are independent under the
law of the drivers. -/
private lemma iIndepFun_pieces {c : 𝐓} (hc : Regular c) {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t) :
    iIndepFun (fun (i : Fin n) (y : 𝐒) ↦ pieces (d := d) (t i.castSucc) (t i.succ) y) (driverLaw d c) := by
  have hw := measurable_coePath (d := d)
  have hP1 : IsProbabilityMeasure ((GaussianPaths.law d c.2.1).map fun (w : C(ℝ≥0, 𝐄)) (t : ℝ≥0) ↦ w t) :=
    (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).2 inferInstance
  have hxm (i : Fin n) : Measurable fun y : 𝐒 ↦ y.1 (t i.succ) - y.1 (t i.castSucc) :=
    ((measurable_pi_apply _).comp measurable_fst).sub ((measurable_pi_apply _).comp measurable_fst)
  have hym (i : Fin n) : Measurable fun y : 𝐒 ↦ y.2.restrict (strip d (t i.castSucc) (t i.succ)) :=
    (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_strip _ _)).comp measurable_snd
  rw [driverLaw_apply]
  refine Kallenberg.Internal.PointProcesses.iIndepFun_pair_of_indepFun hxm hym ?_ ?_ ?_
  · have h1 := (GaussianPaths.spec c.2.1 hc.clock_zero hc.clock_continuous hc.clock_posSemidef).1.hasIndepIncrements n t ht
    have hi : Measurable fun (x : ℝ≥0 → 𝐄) (i : Fin n) ↦ x (t i.succ) - x (t i.castSucc) :=
      measurable_pi_iff.2 fun i ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
    refine Kallenberg.Internal.RandomWalk.iIndepFun_of_identDistrib ?_ h1
    refine ⟨(hi.comp hw).aemeasurable, (hi.comp measurable_fst).aemeasurable, ?_⟩
    have e := Measure.map_map (μ := ((GaussianPaths.law d c.2.1).map fun (w : C(ℝ≥0, 𝐄)) (t : ℝ≥0) ↦ w t).prod (SiteKernel.law d c.1))
      hi measurable_fst
    rw [Measure.map_fst_prod, measure_univ, one_smul, Measure.map_map hi hw] at e
    exact e
  · have h0 := (SiteKernel.spec c.1 hc.isBoundedlyFinite hc.measure_zero hc.measure_le_one).1
    have hM := h0.isMarkedPointProcess
    have h1 := Kallenberg.Internal.PointProcesses.iIndepFun_restrict_of_hasIndepMarkedMasses hM.toIsPointProcess.toIsRandomMeasure
      ((hasIndepMarkedMasses_iff_isExtendedPoissonProcess hM).2 h0) (B := fun i : Fin n ↦ Set.Ioc (t i.castSucc) (t i.succ))
      (fun _ ↦ measurableSet_Ioc) (Kallenberg.Internal.JumpProcess.pairwise_disjoint_Ioc_fin ht)
    have hi : Measurable fun (a : Measure 𝐉) (i : Fin n) ↦ a.restrict (strip d (t i.castSucc) (t i.succ)) :=
      measurable_pi_iff.2 fun i ↦ Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_strip _ _)
    refine Kallenberg.Internal.RandomWalk.iIndepFun_of_identDistrib ?_ h1
    refine ⟨hi.aemeasurable, (hi.comp measurable_snd).aemeasurable, ?_⟩
    have e := Measure.map_map (μ := ((GaussianPaths.law d c.2.1).map fun (w : C(ℝ≥0, 𝐄)) (t : ℝ≥0) ↦ w t).prod (SiteKernel.law d c.1))
      hi measurable_snd
    rw [Measure.map_snd_prod, measure_univ, one_smul] at e
    exact e
  · exact indepFun_prod (X := fun (x : ℝ≥0 → 𝐄) (i : Fin n) ↦ x (t i.succ) - x (t i.castSucc))
      (Y := fun (a : Measure 𝐉) (i : Fin n) ↦ a.restrict (strip d (t i.castSucc) (t i.succ)))
      (measurable_pi_iff.2 fun i ↦ (measurable_pi_apply _).sub (measurable_pi_apply _))
      (measurable_pi_iff.2 fun i ↦ Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_strip _ _))

/-! ### The path as a function of the characteristics and of the drivers -/

/-- The path as a function of the characteristics and of the drivers: the value at `t` is the limit
of the approximations along the sequence `r t`. -/
private noncomputable def pathOf (r : ℝ≥0 → ℕ → ℝ) (z : 𝐓 × 𝐒) (t : ℝ≥0) : 𝐄 := limUnder atTop fun n ↦ approx (r t n) t z

private lemma measurable_pathOf (r : ℝ≥0 → ℕ → ℝ) : Measurable (pathOf (d := d) r) :=
  measurable_pi_iff.2 fun t ↦ Kallenberg.Internal.Brownian.measurable_limUnder_atTop fun n ↦ measurable_approx (r t n) t

/-- The conditional law of the path, given the characteristics. -/
private noncomputable def pathKernel (r : ℝ≥0 → ℕ → ℝ) : Kernel 𝐓 (ℝ≥0 → 𝐄) := (Kernel.id ×ₖ driverLaw d).map (pathOf r)

private instance isMarkovKernel_pathKernel (r : ℝ≥0 → ℕ → ℝ) : IsMarkovKernel (pathKernel (d := d) r) :=
  Kernel.IsMarkovKernel.map _ (measurable_pathOf r)

private lemma pathKernel_apply (r : ℝ≥0 → ℕ → ℝ) (c : 𝐓) : pathKernel r c = (driverLaw d c).map fun y ↦ pathOf r (c, y) := by
  rw [pathKernel, Kernel.map_apply _ (measurable_pathOf r), Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map (measurable_pathOf r) measurable_prodMk_left]
  rfl

/-- The process `X` is driven by `D`, given the characteristics `χ`, which are known in the initial
σ-field `G`. -/
private structure IsDriven {Ω : Type*} (G : MeasurableSpace Ω) {m : MeasurableSpace Ω} (P : Measure Ω) (χ : Ω → 𝐓) (D : Ω → 𝐒)
    (X : ℝ≥0 → Ω → 𝐄) : Prop where
  le : G ≤ m
  measurable_triple : Measurable[G] χ
  measurable_driver : Measurable D
  measurable_path : Measurable fun ω t ↦ X t ω
  law : ∀ E, MeasurableSet[G] E → (P.restrict E).map D = (P.restrict E).bind fun ω ↦ driverLaw d (χ ω)
  regular : ∀ᵐ ω ∂P, Regular (χ ω)
  isPointMeasure : ∀ᵐ ω ∂P, (D ω).2.IsPointMeasure
  tendsto : ∀ t, TendstoInMeasure P (fun r ω ↦ approx r t (χ ω, D ω)) (𝓝[>] 0) (X t)

section Driven

variable {Ω : Type*} {G m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {χ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) × (ℝ≥0 → Fin d → Fin d → ℝ) × (ℝ≥0 → EuclideanSpace ℝ (Fin d))}
  {D : Ω → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) × Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- The law of the path on the initial events is a mixture of the kernel. -/
private lemma IsDriven.map_path (h : IsDriven G P χ D X) {r : ℝ≥0 → ℕ → ℝ}
    (hr : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n ↦ approx (r t n) t (χ ω, D ω)) atTop (𝓝 (X t ω))) (E : Set Ω) (hE : MeasurableSet[G] E) :
    (P.restrict E).map (fun ω t ↦ X t ω) = (P.restrict E).bind fun ω ↦ pathKernel r (χ ω) := by
  have hχ : Measurable χ := h.measurable_triple.mono h.le le_rfl
  have hz : Measurable fun ω ↦ (χ ω, D ω) := hχ.prodMk h.measurable_driver
  have hΦ := measurable_pathOf (d := d) r
  have hp : Measurable fun ω ↦ pathOf r (χ ω, D ω) := hΦ.comp hz
  have h1 : (P.restrict E).map (fun ω t ↦ X t ω) = (P.restrict E).map fun ω ↦ pathOf r (χ ω, D ω) := by
    refine IsProjectiveLimit.unique (P := fun I ↦ ((P.restrict E).map fun ω ↦ pathOf r (χ ω, D ω)).map I.restrict) (fun I ↦ ?_) fun I ↦ rfl
    have hI : Measurable (I.restrict (π := fun _ : ℝ≥0 ↦ 𝐄)) := Finset.measurable_restrict I
    refine (Measure.map_map hI h.measurable_path).trans (Eq.trans ?_ (Measure.map_map hI hp).symm)
    refine Measure.map_congr (ae_restrict_of_ae ?_)
    filter_upwards [ae_all_iff.2 fun i : I ↦ hr i] with ω hω
    funext i
    exact (hω i).limUnder_eq.symm
  have h2 : (P.restrict E).map (fun ω ↦ pathOf r (χ ω, D ω)) = ((P.restrict E).map fun ω ↦ (χ ω, D ω)).map (pathOf r) :=
    (Measure.map_map hΦ hz).symm
  rw [h1, h2, map_prodMk_eq h.le h.measurable_triple h.measurable_driver h.law hE, Measure.compProd_eq_comp_prod, Measure.map_comp _ _ hΦ,
    Measure.bind_map hχ.aemeasurable (Kernel.aemeasurable _)]
  rfl

omit [IsProbabilityMeasure P] in
/-- An increment of the path is a measurable function of the characteristics and of the drivers of
this increment. -/
private lemma IsDriven.exists_increment (h : IsDriven G P χ D X) {s t : ℝ≥0} (hst : s ≤ t) :
    ∃ Ψ : 𝐓 × (𝐄 × Measure 𝐉) → 𝐄, Measurable Ψ ∧ ∀ᵐ ω ∂P, X t ω - X s ω = Ψ (χ ω, pieces s t (D ω)) := by
  obtain ⟨r, hr, h1⟩ := (h.tendsto s).exists_seq_tendsto_ae'
  obtain ⟨q, hq, h2⟩ := ((h.tendsto t).comp hr).exists_seq_tendsto_ae
  have hpos : ∀ᶠ n in atTop, 0 < r (q n) := (hr.comp hq.tendsto_atTop).eventually self_mem_nhdsWithin
  refine ⟨fun z ↦ limUnder atTop fun n ↦ approxIncrement (r (q n)) s t z,
    Kallenberg.Internal.Brownian.measurable_limUnder_atTop fun n ↦ measurable_approxIncrement _ s t, ?_⟩
  filter_upwards [h1, h2, h.regular, h.isPointMeasure] with ω h1 h2 h3 h4
  refine (Tendsto.limUnder_eq ((h2.sub (h1.comp hq.tendsto_atTop)).congr' ?_)).symm
  filter_upwards [hpos] with n hn
  exact (approx_sub_approx (z := (χ ω, D ω)) h4 h3.isBoundedlyFinite hn hst).symm

/-- The increments of the path are independent under the conditional law given the characteristics.
-/
private lemma IsDriven.ae_iIndepFun (h : IsDriven G P χ D X) {r : ℝ≥0 → ℕ → ℝ}
    (hr : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n ↦ approx (r t n) t (χ ω, D ω)) atTop (𝓝 (X t ω))) {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : Monotone t) :
    ∀ᵐ ω ∂P, iIndepFun (fun (i : Fin n) (x : ℝ≥0 → 𝐄) ↦ x (t i.succ) - x (t i.castSucc)) (pathKernel r (χ ω)) := by
  have hχ : Measurable χ := h.measurable_triple.mono h.le le_rfl
  have hz : Measurable fun ω ↦ (χ ω, D ω) := hχ.prodMk h.measurable_driver
  have hΦ := measurable_pathOf (d := d) r
  choose Ψ hΨ hΨe using fun i : Fin n ↦ h.exists_increment (ht (Fin.castSucc_le_succ i))
  have hinc (i : Fin n) : Measurable fun x : ℝ≥0 → 𝐄 ↦ x (t i.succ) - x (t i.castSucc) := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hR (i : Fin n) : Measurable fun z : 𝐓 × 𝐒 ↦ Ψ i (z.1, pieces (t i.castSucc) (t i.succ) z.2) :=
    (hΨ i).comp (measurable_fst.prodMk ((measurable_pieces _ _).comp measurable_snd))
  have hlaw := map_prodMk_eq h.le h.measurable_triple h.measurable_driver h.law (@MeasurableSet.univ _ G)
  rw [Measure.restrict_univ] at hlaw
  have h1 : ∀ᵐ z ∂(P.map χ) ⊗ₘ driverLaw d, ∀ i : Fin n,
      pathOf r z (t i.succ) - pathOf r z (t i.castSucc) = Ψ i (z.1, pieces (t i.castSucc) (t i.succ) z.2) := by
    rw [← hlaw, ae_all_iff]
    intro i
    refine (ae_map_iff hz.aemeasurable (measurableSet_eq_fun ((hinc i).comp hΦ) (hR i))).2 ?_
    filter_upwards [hr (t i.succ), hr (t i.castSucc), hΨe i] with ω h1 h2 h3
    rw [← h3]
    exact congrArg₂ (· - ·) h1.limUnder_eq h2.limUnder_eq
  filter_upwards [ae_of_ae_map hχ.aemeasurable (Measure.ae_ae_of_ae_compProd h1), h.regular] with ω h2 h3
  have h4 := (iIndepFun_pieces h3 ht).comp (fun i p ↦ Ψ i (χ ω, p)) fun i ↦ (hΨ i).comp measurable_prodMk_left
  refine Kallenberg.Internal.RandomWalk.iIndepFun_of_identDistrib ?_ h4
  have hm1 : Measurable fun (y : 𝐒) (i : Fin n) ↦ Ψ i (χ ω, pieces (t i.castSucc) (t i.succ) y) :=
    measurable_pi_iff.2 fun i ↦ (hR i).comp measurable_prodMk_left
  have hm2 : Measurable fun (x : ℝ≥0 → 𝐄) (i : Fin n) ↦ x (t i.succ) - x (t i.castSucc) := measurable_pi_iff.2 hinc
  refine ⟨hm1.aemeasurable, hm2.aemeasurable, ?_⟩
  have hm3 : Measurable fun y ↦ pathOf r (χ ω, y) := hΦ.comp measurable_prodMk_left
  rw [pathKernel_apply]
  refine Eq.trans ?_ (Measure.map_map hm2 hm3).symm
  refine Measure.map_congr ?_
  filter_upwards [h2] with y hy
  funext i
  exact (hy i).symm

/-- Two driven processes have the same kernel for their conditional laws given the characteristics.
Under this kernel the increments are independent. -/
private lemma exists_kernel {Ω' : Type*} {G' m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {χ' : Ω' → 𝐓} {D' : Ω' → 𝐒}
    {X' : ℝ≥0 → Ω' → 𝐄} (h : IsDriven G P χ D X) (h' : IsDriven G' P' χ' D' X') :
    ∃ κ : Kernel 𝐓 (ℝ≥0 → 𝐄), IsMarkovKernel κ ∧
      (∀ E, MeasurableSet[G] E → (P.restrict E).map (fun ω t ↦ X t ω) = (P.restrict E).bind fun ω ↦ κ (χ ω)) ∧
      (∀ E, MeasurableSet[G'] E → (P'.restrict E).map (fun ω t ↦ X' t ω) = (P'.restrict E).bind fun ω ↦ κ (χ' ω)) ∧
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t →
        ∀ᵐ ω ∂P, iIndepFun (fun (i : Fin n) (x : ℝ≥0 → 𝐄) ↦ x (t i.succ) - x (t i.castSucc)) (κ (χ ω)) := by
  have hs (t : ℝ≥0) : ∃ r : ℕ → ℝ, (∀ᵐ ω ∂P, Tendsto (fun n ↦ approx (r n) t (χ ω, D ω)) atTop (𝓝 (X t ω))) ∧
      ∀ᵐ ω ∂P', Tendsto (fun n ↦ approx (r n) t (χ' ω, D' ω)) atTop (𝓝 (X' t ω)) := by
    obtain ⟨r, hr, h1⟩ := (h.tendsto t).exists_seq_tendsto_ae'
    obtain ⟨q, hq, h2⟩ := ((h'.tendsto t).comp hr).exists_seq_tendsto_ae
    exact ⟨r ∘ q, h1.mono fun ω hω ↦ hω.comp hq.tendsto_atTop, h2⟩
  choose r hr hr' using hs
  exact ⟨pathKernel r, inferInstance, h.map_path hr, h'.map_path hr', fun n t ht ↦ h.ae_iIndepFun hr ht⟩

end Driven

end Drivers

/-! ### Semi-martingales with initial characteristics -/

section Semimartingale

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
variable {d : ℕ}
local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄
variable {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
  {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
private lemma measurable_value (hx : IsLocalCharacteristics 𝓕 P X ν C A) (t : ℝ≥0) : Measurable (X t) := by
  obtain ⟨M, hm, -⟩ := hx.exists_isContinuousMartingalePart
  have h : Measurable fun ω ↦ WithLp.ofLp (X t ω) := measurable_pi_iff.2 fun i ↦ by
    obtain ⟨N, B, hN⟩ := (hm i).isSemimartingale
    exact (hN.adapted t).mono (𝓕.le t) le_rfl
  exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp h

/-- A semi-martingale, `0` at time `0`, whose characteristics are known at time `0`, is driven by
its continuous martingale part and its jump measure. -/
private lemma exists_isDriven (hf : 𝓕.IsCompleteFor P) (hx : IsLocalCharacteristics 𝓕 P X ν C A) (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hi : Measurable[𝓕 0] (characteristicTriple ν C A)) :
    ∃ D : Ω → (ℝ≥0 → 𝐄) × Measure 𝐉, IsDriven (𝓕 0) P (characteristicTriple ν C A) D X := by
  obtain ⟨ξ, he, hc⟩ := hx.exists_isCompensatorMeasure
  obtain ⟨M, hm, hv⟩ := hx.exists_isContinuousMartingalePart
  have hM (i : Fin d) := (hm i).isContinuousLocalMartingale
  have hMp : Measurable fun ω t ↦ M t ω := measurable_pi_iff.2 fun t ↦ by
    have h : Measurable fun ω ↦ WithLp.ofLp (M t ω) :=
      measurable_pi_iff.2 fun i ↦ (((hM i).stronglyAdapted t).mono (𝓕.le t)).measurable
    exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp h
  have hp : IsMarkedPointProcess ξ P := JumpWindows.point (fun i ↦ (hm i).isSemimartingale) hc.source.measurable he
  refine ⟨fun ω ↦ (fun t ↦ M t ω, ξ ω), 𝓕.le 0, hi, hMp.prodMk hc.source.measurable, measurable_pi_iff.2 (measurable_value hx), fun E hE ↦ ?_,
    ?_, hp.ae_isPointMeasure, fun t ε hε ↦ ?_⟩
  · refine (IncrementLaw.joint hf hi he hc hm hv E hE).trans (congrArg _ (funext fun ω ↦ ?_))
    exact (driverLaw_apply (characteristicTriple ν C A ω)).symm
  · filter_upwards [MatrixRoot.ae_posSemidef_sub hf hM hv, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ (hv i j).continuous,
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ (hv i j).zero, (AtomLevels.times hf hc hp).2] with ω h1 h2 h3 h4
    exact ⟨funext fun i ↦ funext fun j ↦ h3 i j, continuous_pi fun i ↦ continuous_pi fun j ↦ h2 i j, h1,
      hc.isMarkedRandomMeasure.isBoundedlyFinite ω, hc.isMarkedRandomMeasure.measure_zero ω, h4⟩
  · refine (Representation.forPart hf hx hm t ε hε).congr fun r ↦ measure_congr ?_
    filter_upwards [he, h0] with ω h1 h2
    refine propext (iff_of_eq (congrArg (ε ≤ ·) ?_))
    have e1 : approx r t (characteristicTriple ν C A ω, (fun t ↦ M t ω, ξ ω)) =
        (M t ω + A t ω) + compensatedJumpSum (jumpMeasure X ω) (ν ω) (jumpsAbove 𝐄 r) t := by
      rw [← h1]
      rfl
    have e2 : X t ω = (M t ω + A t ω) + (X t ω - X 0 ω - M t ω - A t ω) := by
      rw [h2]
      abel
    rw [e1]
    conv_rhs => rw [e2]
    exact (edist_add_left _ _ _).symm

end Semimartingale

end TangentCopy

section Results

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
variable {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
  {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
variable {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {𝓖 : Filtration ℝ≥0 m'}
variable [𝓖.IsRightContinuous] {Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
  {ν' : Ω' → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} {C' : ℝ≥0 → Ω' → Fin d → Fin d → ℝ}
  {A' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}

/-- Uniqueness in law: two semi-martingales in `ℝᵈ`, `0` at time `0`, whose local characteristics
are known at time `0` and have the same law as triples, have the same law. The filtered probability
spaces may be different. -/
theorem TangentCopy.unique (hf : 𝓕.IsCompleteFor P) (hg : 𝓖.IsCompleteFor P') (hx : IsLocalCharacteristics 𝓕 P X ν C A)
    (hy : IsLocalCharacteristics 𝓖 P' Y ν' C' A') (h0 : ∀ᵐ ω ∂P, X 0 ω = 0) (h0' : ∀ᵐ ω ∂P', Y 0 ω = 0)
    (hi : Measurable[𝓕 0] (characteristicTriple ν C A)) (hi' : Measurable[𝓖 0] (characteristicTriple ν' C' A'))
    (he : IdentDistrib (characteristicTriple ν C A) (characteristicTriple ν' C' A') P P') :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P' := by
  obtain ⟨D, hD⟩ := TangentCopy.exists_isDriven hf hx h0 hi
  obtain ⟨D', hD'⟩ := TangentCopy.exists_isDriven hg hy h0' hi'
  obtain ⟨κ, -, h1, h2, -⟩ := TangentCopy.exists_kernel hD hD'
  have e1 := h1 _ (@MeasurableSet.univ _ (𝓕 0))
  have e2 := h2 _ (@MeasurableSet.univ _ (𝓖 0))
  rw [Measure.restrict_univ, ← Measure.bind_map he.aemeasurable_fst κ.aemeasurable] at e1
  rw [Measure.restrict_univ, ← Measure.bind_map he.aemeasurable_snd κ.aemeasurable] at e2
  exact ⟨hD.measurable_path.aemeasurable, hD'.measurable_path.aemeasurable, by rw [e1, e2, he.map_eq]⟩

end Results

/-- In [kallenberg2021], Theorem 16.20, let `X` be a semimartingale in `ℝᵈ` with local
characteristics `𝒴 = (ν, C, A)` for `𝓕`. On a standard extension `𝓖` with projection `π`, there is a
semimartingale `Y` that starts at `0` almost surely and shares the pulled-back characteristics of
`X` for `𝓖`. Given `𝒴` pulled back along `π`, `Y` is conditionally independent of the original
σ-field and has conditionally independent increments. There is also a complete, right-continuous
filtration `𝓗` containing `𝓖` in which the pulled-back `𝒴` is known at time `0` and is still a
version of the local characteristics of `Y`. -/
theorem exists_isLocalCharacteristics_hasCondIndepIncrements {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} {C : ℝ≥0 → Ω → Fin d → Fin d → ℝ} {A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsLocalCharacteristics 𝓕 P X ν C A) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : Measure Ω') (𝓖 𝓗 : Filtration ℝ≥0 m') (π : Ω' → Ω)
      (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧ IsStandardExtensionBy 𝓕 P 𝓖 P' π ∧
        IsLocalCharacteristics 𝓖 P' (fun t ω ↦ X t (π ω)) (fun ω ↦ ν (π ω)) (fun t ω ↦ C t (π ω)) (fun t ω ↦ A t (π ω)) ∧
        IsLocalCharacteristics 𝓖 P' Y (fun ω ↦ ν (π ω)) (fun t ω ↦ C t (π ω)) (fun t ω ↦ A t (π ω)) ∧
        (∀ᵐ ω ∂P', Y 0 ω = 0) ∧
        CondIndepField (MeasurableSpace.comap (fun ω ↦ characteristicTriple ν C A (π ω)) inferInstance)
          (MeasurableSpace.comap (fun ω t ↦ Y t ω) inferInstance) (MeasurableSpace.comap π m) P' ∧
        HasCondIndepIncrements (MeasurableSpace.comap (fun ω ↦ characteristicTriple ν C A (π ω)) inferInstance) Y P' ∧
        𝓗.IsRightContinuous ∧ 𝓗.IsCompleteFor P' ∧ (∀ t, 𝓖 t ≤ 𝓗 t) ∧
        MeasurableSpace.comap (fun ω ↦ characteristicTriple ν C A (π ω)) inferInstance ≤ 𝓗 0 ∧
        IsLocalCharacteristics 𝓗 P' Y (fun ω ↦ ν (π ω)) (fun t ω ↦ C t (π ω)) (fun t ω ↦ A t (π ω)) := by
  obtain ⟨Ω', m', P', 𝓖, 𝓗, π, Y, hP', e, hHr, hHc, hle, hπ, hx', hY0, hY⟩ := InitialEnlargement.copy h𝓕 hX
  have hYG := hY 𝓖 (Or.inl rfl)
  have hYH := hY 𝓗 (Or.inr rfl)
  have hχm : Measurable (characteristicTriple ν C A) := TripleVersions.measurable hX
  set χ := fun ω ↦ characteristicTriple ν C A (π ω) with hχ
  have hχπ : MeasurableSpace.comap χ inferInstance ≤ MeasurableSpace.comap π m := by
    rw [hχ, ← Function.comp_def, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hχm.comap_le
  have hχH : MeasurableSpace.comap χ inferInstance ≤ 𝓗 0 := hχπ.trans hπ
  have hi : Measurable[𝓗 0] (characteristicTriple (ν ∘ π) (fun t ↦ C t ∘ π) (fun t ↦ A t ∘ π)) := measurable_iff_comap_le.2 hχH
  obtain ⟨D, hD⟩ := TangentCopy.exists_isDriven hHc hYH hY0 hi
  obtain ⟨κ, hκ, h1, -, h2⟩ := TangentCopy.exists_kernel hD hD
  have hYm := hD.measurable_path
  have hχc : Measurable[MeasurableSpace.comap χ inferInstance] χ := comap_measurable χ
  have hπm : MeasurableSpace.comap π m ≤ m' := hπ.trans (𝓗.le 0)
  have hχm' : MeasurableSpace.comap χ inferInstance ≤ m' := hχπ.trans hπm
  refine ⟨Ω', m', P', 𝓖, 𝓗, π, Y, hP', e, hx', hYG, hY0, ?_, ⟨hχm', TangentCopy.measurable_value hYH, fun n t ht ↦ ?_⟩, hHr, hHc, hle, hχH, hYH⟩
  · refine Kallenberg.Internal.Conditioning.condIndepField_comm.1
      ((Kallenberg.condIndepField_iff_condExp_sup_ae_eq hπm hχm' hYm.comap_le).2 fun H hH ↦ ?_)
    obtain ⟨B, hB, rfl⟩ := hH
    have hs : MeasurableSpace.comap π m ⊔ MeasurableSpace.comap χ inferInstance ≤ 𝓗 0 := sup_le hπ hχH
    exact (TangentCopy.condExp_preimage_eq (𝓗.le 0) hYm h1 hs (hχc.mono le_sup_right le_rfl) hB).trans
      (TangentCopy.condExp_preimage_eq (𝓗.le 0) hYm h1 hχH hχc hB).symm
  · intro s F hF
    have hinc (i : Fin n) : Measurable fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ x (t i.succ) - x (t i.castSucc) :=
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    choose! B hB hBF using hF
    have hpre (i : Fin n) (hi : i ∈ s) :
        F i = (fun ω t ↦ Y t ω) ⁻¹' ((fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ x (t i.succ) - x (t i.castSucc)) ⁻¹' B i) := (hBF i hi).symm
    have hcap : ⋂ i ∈ s, F i = (fun ω t ↦ Y t ω) ⁻¹'
        ⋂ i ∈ s, (fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ x (t i.succ) - x (t i.castSucc)) ⁻¹' B i := by
      rw [Set.preimage_iInter₂]
      exact Set.iInter₂_congr hpre
    have hc := TangentCopy.condExp_preimage_eq (𝓗.le 0) hYm h1 hχH hχc (Finset.measurableSet_biInter s fun i hi ↦ hinc i (hB i hi))
    have hci : ∀ᵐ ω ∂P', ∀ i ∈ s, (P'⟦F i | MeasurableSpace.comap χ inferInstance⟧) ω =
        (κ (χ ω) ((fun x : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ x (t i.succ) - x (t i.castSucc)) ⁻¹' B i)).toReal := by
      refine (Finset.eventually_all s).2 fun i hi ↦ ?_
      rw [hpre i hi]
      exact TangentCopy.condExp_preimage_eq (𝓗.le 0) hYm h1 hχH hχc (hinc i (hB i hi))
    rw [hcap]
    filter_upwards [hc, hci, h2 n t ht] with ω h3 h4 h5
    rw [h3, Finset.prod_apply, Finset.prod_congr rfl h4, ← ENNReal.toReal_prod]
    exact congrArg ENNReal.toReal (h5.measure_inter_preimage_eq_mul s hB)

end Kallenberg.Internal.Semimartingales
