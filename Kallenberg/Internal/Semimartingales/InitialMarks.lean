/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.Semimartingales.SiteKernel
public import Kallenberg.Internal.Semimartingales.AtomLevels
public import Kallenberg.Internal.LevyProcesses.DeterministicPoissonCriterion
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.LevyProcesses.DeterministicPoissonCriterion
public import Kallenberg.Internal.LevyProcesses.InducedPoissonFiltration
-- `import all` for the private `isLocallyIntegrableMeasure_of_bind`
import all Kallenberg.Internal.LevyProcesses.LevySemimartingales
public import Kallenberg.Internal.VagueConvergence.MeasureVersion
public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.Internal.BrownianCalculus.MarkedCompensators
public import Kallenberg.PalmMeasures.CampbellMeasures
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Compensator.RandomMeasures
public import Kallenberg.PointProcesses.LaplaceTransforms
public import Kallenberg.PointProcesses.IndependentIncrements
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Auxiliary results: Conditional Laplace equation for marks

The law of a marked point process whose compensator is known at time `0`, on the initial events, see
`InitialMarks.law`.

For a function `f ≥ 0` with bounded support, the Laplace functional of `f` before the time `r`
solves a linear equation in `r`, both for the extended Poisson law with the intensity `ν ω` and for
the conditional law of the process given `ν`. The equation has one solution.

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialConstruction`. -/

@[expose] public section

attribute [local instance] Kallenberg.Internal.Semimartingales.SiteKernel.siteKernelMarkov

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales.InitialMarks

open Kallenberg.Internal.PointProcesses Kallenberg.Internal.LevyProcesses

variable {d : ℕ}
local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

/-! ### The linear equation for the site kernel -/

private lemma measurableSet_zero_fibre : MeasurableSet (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set (JumpVector 𝐄))) :=
  (measurableSet_singleton 0).prod MeasurableSet.univ

set_option linter.style.haveILetI false in
/-- The linear equation for the Laplace functional of the site kernel. -/
private lemma laplaceBefore_law_add {μ : Measure 𝐉} (hb : μ.IsBoundedlyFinite) (hz : μ ({0} ×ˢ Set.univ) = 0)
    (hfib : ∀ s, μ ({s} ×ˢ Set.univ) ≤ 1) {f : 𝐉 → ℝ≥0∞} (hf : Measurable f) (hfb : Bornology.IsBounded (Function.support f))
    (r : ℝ≥0) : laplaceBefore (SiteKernel.law d μ) id f Set.univ r +
      ∫⁻ t in Set.Iio r, laplaceBefore (SiteKernel.law d μ) id f Set.univ t ∂timeWeight μ f = 1 := by
  -- For the filtration induced by an extended Poisson process, the compensator is the intensity `μ`.
  classical
  obtain ⟨hE, hμ, -⟩ := SiteKernel.spec μ hb hz hfib
  have hEm := hE.isMarkedPointProcess
  set Q := SiteKernel.law d μ
  haveI : IsProbabilityMeasure Q := (SiteKernel.siteKernelMarkov d).isProbabilityMeasure μ
  -- A version of the identity which is a marked random measure everywhere.
  let V : Set (Measure 𝐉) := {a | a.IsBoundedlyFinite} ∩ {a | a ({0} ×ˢ Set.univ) = 0}
  have hV : MeasurableSet V := BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.inter
    (Measure.measurable_coe measurableSet_zero_fibre (measurableSet_singleton 0))
  let ζ : Measure 𝐉 → Measure 𝐉 := fun a ↦ if a ∈ V then a else 0
  have hζm : Measurable ζ := Measurable.ite hV measurable_id measurable_const
  have h0 : ∀ᵐ a ∂Q, a ({0} ×ˢ Set.univ) = 0 := by
    have h := hz
    rw [← hμ, Measure.bind_apply measurableSet_zero_fibre aemeasurable_id] at h
    exact (lintegral_eq_zero_iff (Measure.measurable_coe measurableSet_zero_fibre)).1 h
  have hζ : ∀ᵐ a ∂Q, ζ a = a := by
    filter_upwards [hEm.ae_isBoundedlyFinite, h0] with a h1 h2
    exact ite_eq_left ⟨h1, h2⟩
  have hmr : IsMarkedRandomMeasure ζ := by
    refine ⟨hζm, fun a ↦ ?_, fun a ↦ ?_⟩ <;> by_cases ha : a ∈ V <;> simp only [ζ, ha, ite_true, ite_false]
    · exact ha.2
    · simp
    · exact ha.1
    · infer_instance
  have hmp : IsMarkedPointProcess ζ Q :=
    { measurable := hζm
      ae_isBoundedlyFinite := ae_of_all _ hmr.isBoundedlyFinite
      ae_isPointMeasure := by
        filter_upwards [hζ, hEm.ae_isPointMeasure] with a h1 h2
        rw [h1]
        exact h2
      ae_le_one := by
        filter_upwards [hζ, hEm.ae_le_one] with a h1 h2
        rw [h1]
        exact h2 }
  have hext : IsExtendedPoissonProcess ζ Q := by
    refine (hasIndepMarkedMasses_iff_isExtendedPoissonProcess hmp).1 fun n B hB hBb hd ↦ ?_
    refine ((hasIndepMarkedMasses_iff_isExtendedPoissonProcess hEm).2 hE n B hB hBb hd).congr fun i ↦ ?_
    filter_upwards [hζ] with a ha
    rw [ha, id]
  have hbind : Q.bind ζ = μ := by
    rw [← hμ]
    exact Measure.bind_congr_right hζ
  -- The compensator for the induced filtration is `μ`.
  obtain ⟨⟨hrc, hcomp, had⟩, -⟩ := Kallenberg.isLeast_augmentation_ofRandomMeasure (P := Q) hmr
  have : IsProbabilityMeasure Q.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion Q
  have hζm' : Measurable fun a : NullMeasurableSpace (Measure 𝐉) Q ↦ ζ a := (hζm.nullMeasurable (μ := Q)).measurable'
  have hmr' : IsMarkedRandomMeasure fun a : NullMeasurableSpace (Measure 𝐉) Q ↦ ζ a :=
    ⟨hζm', hmr.measure_zero, hmr.isBoundedlyFinite⟩
  have hmp' : IsMarkedPointProcess (fun a : NullMeasurableSpace (Measure 𝐉) Q ↦ ζ a) Q.completion :=
    ⟨⟨⟨hζm', hmp.ae_isBoundedlyFinite⟩, hmp.ae_isPointMeasure⟩, hmp.ae_le_one⟩
  have hloc : IsLocallyIntegrableMeasure (Ω := NullMeasurableSpace (Measure 𝐉) Q)
      ((Filtration.ofRandomMeasure ζ hmr.measurable).augmentation Q) Q.completion ζ := by
    refine Kallenberg.Internal.LevyProcesses.isLocallyIntegrableMeasure_of_bind hmr' ?_
    rw [bind_completion_eq_bind hζm, hbind]
    exact hb
  obtain ⟨ξh, hξh, -⟩ := Kallenberg.exists_isCompensatorMeasure_and_unique hcomp hmr' had hloc
  have hae := (induced_compensator_ae_eq_iff_isExtendedPoissonProcess hmp hξh μ).2 ⟨hext, hbind⟩
  have hh : Measurable fun p ↦ ENNReal.oneSubExpNeg (f p) := measurable_oneSubExpNeg.comp hf
  have hpred := isPredictableOnMarks_const (Ω := NullMeasurableSpace (Measure 𝐉) Q)
    (𝓕 := (Filtration.ofRandomMeasure ζ hmr.measurable).augmentation Q) hh
  have key := laplaceBefore_add_setLIntegral_eq hcomp hmp' hξh hae hf hfb MeasurableSet.univ (by simpa using hpred) r
  have e (t : ℝ≥0) : laplaceBefore Q.completion (fun a : NullMeasurableSpace (Measure 𝐉) Q ↦ ζ a) f Set.univ t =
      laplaceBefore Q id f Set.univ t := by
    have hB : MeasurableSet {p : 𝐉 | p.1 < t} := measurable_fst measurableSet_Iio
    have hm : Measurable fun a : Measure 𝐉 ↦ expNegENN (∫⁻ p in {p | p.1 < t}, f p ∂ζ a) :=
      expNegENN_antitone.measurable.comp (measurable_setLIntegral_comp hζm hf hB)
    simp only [laplaceBefore, Measure.restrict_univ]
    refine (Kallenberg.Internal.BrownianCalculus.lintegral_completion_eq_of_measurable hm).trans (lintegral_congr_ae ?_)
    filter_upwards [hζ] with a ha
    rw [ha, id]
  simpa only [e, measure_univ] using key

/-! ### The linear equation for a conditional law -/

private lemma measurable_expNegENN_lt {f : 𝐉 → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun q : ℝ≥0 × BoundedlyFiniteMeasure 𝐉 ↦ expNegENN (∫⁻ p in {p | p.1 < q.1}, f p ∂(q.2 : Measure 𝐉)) := by
  let κ : Kernel (ℝ≥0 × BoundedlyFiniteMeasure 𝐉) 𝐉 :=
    ⟨fun q ↦ (q.2 : Measure 𝐉), BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp measurable_snd⟩
  have hκ : IsSFiniteKernel κ := Kernel.isSFiniteKernel_of_isBoundedlyFinite κ fun q ↦ q.2.2
  have hs : MeasurableSet {z : (ℝ≥0 × BoundedlyFiniteMeasure 𝐉) × 𝐉 | z.2.1 < z.1.1} :=
    measurableSet_lt (measurable_fst.comp measurable_snd) (measurable_fst.comp measurable_fst)
  have h := ((hf.comp measurable_snd).indicator hs).lintegral_kernel_prod_right' (κ := κ)
  refine expNegENN_antitone.measurable.comp ?_
  refine (congrArg Measurable (funext fun q ↦ ?_)).mp h
  exact lintegral_indicator (measurableSet_fst_lt q.1) f

private lemma measurable_setLIntegral_expNegENN {f : 𝐉 → ℝ≥0∞} (hf : Measurable f) (r : ℝ≥0) :
    Measurable fun q : BoundedlyFiniteMeasure 𝐉 × BoundedlyFiniteMeasure 𝐉 ↦ ∫⁻ p in {p | p.1 < r},
      expNegENN (∫⁻ z in {z | z.1 < p.1}, f z ∂(q.2 : Measure 𝐉)) * ENNReal.oneSubExpNeg (f p) ∂(q.1 : Measure 𝐉) := by
  let κ : Kernel (BoundedlyFiniteMeasure 𝐉 × BoundedlyFiniteMeasure 𝐉) 𝐉 :=
    ⟨fun q ↦ (q.1 : Measure 𝐉), BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp measurable_fst⟩
  have hκ : IsSFiniteKernel κ := Kernel.isSFiniteKernel_of_isBoundedlyFinite κ fun q ↦ q.1.2
  have hm : Measurable fun z : (BoundedlyFiniteMeasure 𝐉 × BoundedlyFiniteMeasure 𝐉) × 𝐉 ↦
      expNegENN (∫⁻ x in {x | x.1 < z.2.1}, f x ∂(z.1.2 : Measure 𝐉)) * ENNReal.oneSubExpNeg (f z.2) :=
    ((measurable_expNegENN_lt hf).comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))).mul
      ((measurable_oneSubExpNeg.comp hf).comp measurable_snd)
  have h := hm.lintegral_kernel_prod_right' (κ := κ.restrict (measurableSet_fst_lt r))
  simp only [Kernel.restrict_apply] at h
  exact h

/-- The linear equation for a conditional law, from its integrated form on the events of the
conditioning variable. -/
private lemma laplaceBefore_condDistrib_add {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    [StandardBorelSpace (BoundedlyFiniteMeasure 𝐉)] [Nonempty (BoundedlyFiniteMeasure 𝐉)]
    {X Y : Ω → BoundedlyFiniteMeasure 𝐉} (hX : Measurable X) (hY : Measurable Y) {f : 𝐉 → ℝ≥0∞} (hf : Measurable f) (r : ℝ≥0)
    (h : ∀ B, MeasurableSet B → ∫⁻ ω in X ⁻¹' B, (expNegENN (∫⁻ p in {p | p.1 < r}, f p ∂(Y ω : Measure 𝐉)) +
      ∫⁻ p in {p | p.1 < r}, expNegENN (∫⁻ z in {z | z.1 < p.1}, f z ∂(Y ω : Measure 𝐉)) * ENNReal.oneSubExpNeg (f p)
        ∂(X ω : Measure 𝐉)) ∂P = P (X ⁻¹' B)) :
    ∀ᵐ a ∂P.map X, laplaceBefore (condDistrib Y X P a) (fun ζ ↦ (ζ : Measure 𝐉)) f Set.univ r +
      ∫⁻ t in Set.Iio r, laplaceBefore (condDistrib Y X P a) (fun ζ ↦ (ζ : Measure 𝐉)) f Set.univ t
        ∂timeWeight (a : Measure 𝐉) f = 1 := by
  let N : ℝ≥0 → BoundedlyFiniteMeasure 𝐉 → ℝ≥0∞ := fun t ζ ↦ expNegENN (∫⁻ p in {p | p.1 < t}, f p ∂(ζ : Measure 𝐉))
  have hNj : Measurable fun q : ℝ≥0 × BoundedlyFiniteMeasure 𝐉 ↦ N q.1 q.2 := measurable_expNegENN_lt hf
  have hN (t : ℝ≥0) : Measurable (N t) := hNj.comp measurable_prodMk_left
  let g : BoundedlyFiniteMeasure 𝐉 × BoundedlyFiniteMeasure 𝐉 → ℝ≥0∞ := fun q ↦
    N r q.2 + ∫⁻ p in {p | p.1 < r}, N p.1 q.2 * ENNReal.oneSubExpNeg (f p) ∂(q.1 : Measure 𝐉)
  have hg : Measurable g := ((hN r).comp measurable_snd).add (measurable_setLIntegral_expNegENN hf r)
  have h1 : (fun a ↦ ∫⁻ ζ, g (a, ζ) ∂condDistrib Y X P a) =ᵐ[P.map X] fun _ ↦ 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hg.lintegral_kernel_prod_right' measurable_const fun B hB _ ↦ ?_
    have e := Measure.setLIntegral_compProd (μ := P.map X) (κ := condDistrib Y X P) hg hB MeasurableSet.univ
    simp only [Measure.restrict_univ] at e
    rw [← e, compProd_map_condDistrib hX.aemeasurable hY.aemeasurable,
      setLIntegral_map (hB.prod MeasurableSet.univ) hg (hX.prodMk hY), setLIntegral_one, Measure.map_apply hX hB, ← h B hB]
    congr 2
    ext ω
    simp
  filter_upwards [h1] with a ha
  have hab := a.2
  have hσ : SigmaFinite (a : Measure 𝐉) := Measure.sigmaFinite_of_isBoundedlyFinite _
  have hh : Measurable fun p ↦ ENNReal.oneSubExpNeg (f p) := measurable_oneSubExpNeg.comp hf
  have hsw := lintegral_lintegral_swap (μ := condDistrib Y X P a) (ν := (a : Measure 𝐉).restrict {p | p.1 < r})
    (f := fun ζ p ↦ N p.1 ζ * ENNReal.oneSubExpNeg (f p))
    ((hNj.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).mul (hh.comp measurable_snd)).aemeasurable
  rw [← ha, lintegral_add_left (hN r), setLIntegral_timeWeight hf (measurable_laplaceBefore f _)]
  simp only [laplaceBefore, Measure.restrict_univ]
  refine congrArg _ (Eq.trans ?_ hsw.symm)
  exact lintegral_congr fun p ↦ (lintegral_mul_const _ (hN p.1)).symm

private lemma tendsto_setLIntegral_lt {T : Type*} [MeasurableSpace T] (m : Measure T) {φ : T → ℝ≥0} (hφ : Measurable φ)
    (g : T → ℝ≥0∞) {u : ℕ → ℝ≥0} (hu : StrictMono u) {r : ℝ≥0} (hur : ∀ n, u n < r) (hlim : Tendsto u atTop (𝓝 r)) :
    Tendsto (fun n ↦ ∫⁻ x in {x | φ x < u n}, g x ∂m) atTop (𝓝 (∫⁻ x in {x | φ x < r}, g x ∂m)) := by
  have hU : {x | φ x < r} = ⋃ n, {x | φ x < u n} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun hx ↦ (hlim.eventually (lt_mem_nhds hx)).exists, fun ⟨n, hn⟩ ↦ hn.trans (hur n)⟩
  have e (s : ℝ≥0) : ∫⁻ x in {x | φ x < s}, g x ∂m = m.withDensity g {x | φ x < s} :=
    (withDensity_apply g (hφ measurableSet_Iio)).symm
  simp only [e]
  rw [hU]
  exact tendsto_measure_iUnion_atTop fun i j hij x hx ↦ lt_of_lt_of_le hx (hu.monotone hij)

/-- The linear equation extends from a dense set of times to all the times, by left continuity. -/
private lemma laplaceBefore_add_of_dense {W : Type*} [MeasurableSpace W] {Q : Measure W} [IsProbabilityMeasure Q]
    {η : W → Measure 𝐉} (hη : Measurable η) {f : 𝐉 → ℝ≥0∞} (hf : Measurable f) {a : Measure ℝ≥0} {s : Set ℝ≥0} (hs : Dense s)
    (h : ∀ r ∈ s, laplaceBefore Q η f Set.univ r + ∫⁻ t in Set.Iio r, laplaceBefore Q η f Set.univ t ∂a = 1) (r : ℝ≥0) :
    laplaceBefore Q η f Set.univ r + ∫⁻ t in Set.Iio r, laplaceBefore Q η f Set.univ t ∂a = 1 := by
  rcases eq_or_ne r 0 with rfl | hr
  · have e1 : {p : 𝐉 | p.1 < 0} = ∅ := by
      ext p
      simp
    have e2 : Set.Iio (0 : ℝ≥0) = ∅ := by
      ext p
      simp
    rw [e2, laplaceBefore, e1]
    simp [expNegENN_zero]
  · obtain ⟨u, hu, hus, hlim⟩ := hs.exists_seq_strictMono_tendsto_of_lt (pos_iff_ne_zero.2 hr)
    have hur (n : ℕ) : u n < r := (hus n).1.2
    have h1 : Tendsto (fun n ↦ laplaceBefore Q η f Set.univ (u n)) atTop (𝓝 (laplaceBefore Q η f Set.univ r)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦ ?_) (fun n ↦ ?_) (by simp) ?_
      · exact expNegENN_antitone.measurable.comp (measurable_setLIntegral_comp hη hf (measurableSet_fst_lt (u n)))
      · exact ae_of_all _ fun ω ↦ expNegENN_le_one _
      · exact ae_of_all _ fun ω ↦ (Kallenberg.Internal.BrownianCalculus.continuous_expNegENN.tendsto _).comp
          (tendsto_setLIntegral_lt (η ω) measurable_fst f hu hur hlim)
    have h2 := tendsto_setLIntegral_lt a measurable_id (laplaceBefore Q η f Set.univ) hu hur hlim
    refine tendsto_nhds_unique (h1.add h2) ?_
    exact tendsto_const_nhds.congr fun n ↦ (h _ (hus n).2).symm

/-! ### The equation on the initial events -/

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- The linear equation, integrated on an initial event, with the random compensator. -/
private lemma setLIntegral_initial_eq {ξ ν : Ω → Measure 𝐉} (hF : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν)
    (hp : IsMarkedPointProcess ξ P) {G : Set Ω} (hG : MeasurableSet[𝓕 0] G) {f : 𝐉 → ℝ≥0∞} (hf : Measurable f)
    (hfb : Bornology.IsBounded (Function.support f)) (r : ℝ≥0) :
    ∫⁻ ω in G, (expNegENN (∫⁻ p in {p | p.1 < r}, f p ∂ξ ω) + ∫⁻ p in {p | p.1 < r},
      expNegENN (∫⁻ z in {z | z.1 < p.1}, f z ∂ξ ω) * ENNReal.oneSubExpNeg (f p) ∂ν ω) ∂P = P G := by
  have hGm : MeasurableSet G := 𝓕.le 0 G hG
  have hh : Measurable fun p ↦ ENNReal.oneSubExpNeg (f p) := measurable_oneSubExpNeg.comp hf
  let N : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦ expNegENN (∫⁻ z in {z | z.1 < t}, f z ∂ξ ω)
  have hN : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ N p.1 p.2 := measurable_predictable_expNegENN hc hf
  have hNr : Measurable (N r) :=
    (hN.mono (Kallenberg.Internal.Compensator.node_predictable_le_product 𝓕) le_rfl).comp measurable_prodMk_left
  have hGp : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | p.2 ∈ G} := by
    have e : {p : ℝ≥0 × Ω | p.2 ∈ G} = {⊥} ×ˢ G ∪ Set.Ioi 0 ×ˢ G := by
      ext p
      rcases eq_or_ne p.1 0 with h | h <;> simp [h, pos_iff_ne_zero]
    rw [e]
    exact (measurableSet_predictable_singleton_bot_prod hG).union (measurableSet_predictable_Ioi_prod hG)
  have hpG : IsPredictableOnMarks 𝓕 fun t ω x ↦ G.indicator 1 ω * ENNReal.oneSubExpNeg (f (t, x)) := by
    have h2 : Measurable[𝓕.predictable] ({p : ℝ≥0 × Ω | p.2 ∈ G}.indicator fun _ ↦ (1 : ℝ≥0∞)) :=
      Measurable.indicator measurable_const hGp
    have h3 : Measurable[𝓕.predictable.prod inferInstance] fun p : (ℝ≥0 × Ω) × JumpVector 𝐄 ↦
        {p : ℝ≥0 × Ω | p.2 ∈ G}.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 := h2.comp (@measurable_fst _ _ 𝓕.predictable _)
    exact Measurable.mul h3 (isPredictableOnMarks_const (𝓕 := 𝓕) (Ω := Ω) hh)
  have hsw : ∫⁻ ω in G, ∫⁻ p in {p | p.1 < r}, N p.1 ω * ENNReal.oneSubExpNeg (f p) ∂ν ω ∂P =
      ∫⁻ ω in G, ∫⁻ p in {p | p.1 < r}, N p.1 ω * ENNReal.oneSubExpNeg (f p) ∂ξ ω ∂P := by
    rw [setLIntegral_eq_lintegral_markedLIntegral N _ hGm r, setLIntegral_eq_lintegral_markedLIntegral N _ hGm r]
    exact (Kallenberg.Internal.BrownianCalculus.lintegral_markedLIntegral_eq_of_isCompensatorMeasure hF hc
      (isPredictableOnMarks_cutIntegrand hN hpG r)).symm
  refine (lintegral_add_left hNr _).trans ?_
  rw [hsw, ← lintegral_add_left hNr, setLIntegral_congr_fun_ae hGm (g := fun _ ↦ 1), setLIntegral_one]
  filter_upwards [hp.ae_isPointMeasure, hp.ae_le_one] with ω h1 h2 _
  exact expNegENN_add_setLIntegral_eq_one (hc.source.isBoundedlyFinite ω) h1 h2 hf hfb r

/-! ### The law on an initial event -/

/-- The Laplace functionals on an initial event agree. -/
private lemma lintegral_expNegENN_eq {ξ ν : Ω → Measure 𝐉} (hF : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν)
    (hp : IsMarkedPointProcess ξ P) (h0 : Measurable[𝓕 0] ν) {D : Set Ω} (hD : MeasurableSet[𝓕 0] D) {f : 𝐉 → ℝ≥0∞}
    (hf : Measurable f) (hfb : Bornology.IsBounded (Function.support f)) :
    ∫⁻ ω in D, expNegENN (∫⁻ p, f p ∂ξ ω) ∂P =
      ∫⁻ ω in D, ∫⁻ ζ, expNegENN (∫⁻ p, f p ∂ζ) ∂SiteKernel.law d (ν ω) ∂P := by
  have hSB : StandardBorelSpace (BoundedlyFiniteMeasure 𝐉) := Kallenberg.standardBorelSpace_boundedlyFiniteMeasure
  have hNe : Nonempty (BoundedlyFiniteMeasure 𝐉) := ⟨(0 : Measure 𝐉).boundedlyFiniteVersion⟩
  have hν := hc.isMarkedRandomMeasure
  have hval : Measurable fun ζ : BoundedlyFiniteMeasure 𝐉 ↦ (ζ : Measure 𝐉) :=
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable
  let X : Ω → BoundedlyFiniteMeasure 𝐉 := fun ω ↦ (ν ω).boundedlyFiniteVersion
  let Y : Ω → BoundedlyFiniteMeasure 𝐉 := fun ω ↦ (ξ ω).boundedlyFiniteVersion
  have hXe (ω : Ω) : (X ω : Measure 𝐉) = ν ω :=
    Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite (hν.isBoundedlyFinite ω)
  have hYe (ω : Ω) : (Y ω : Measure 𝐉) = ξ ω :=
    Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite (hc.source.isBoundedlyFinite ω)
  have hX0 : Measurable[𝓕 0] X := Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp h0
  have hX : Measurable X := hX0.mono (𝓕.le 0) le_rfl
  have hY : Measurable Y := Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hc.source.measurable
  -- The equation for the conditional law given `ν` under the restriction of `P` to `D`, at the times of a countable dense set.
  obtain ⟨s, hsc, hsd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have h1 (r : ℝ≥0) := laplaceBefore_condDistrib_add (P := P.restrict D) hX hY hf r fun B hB ↦ by
    rw [Measure.restrict_restrict (hX hB), Measure.restrict_apply (hX hB)]
    simpa only [hXe, hYe] using setLIntegral_initial_eq hF hc hp ((hX0 hB).inter hD) hf hfb r
  have h2 := ae_of_ae_map hX.aemeasurable ((ae_ball_iff hsc).2 fun r _ ↦ h1 r)
  -- Uniqueness of the solution.
  obtain ⟨R, hR⟩ := exists_forall_setLIntegral_eq hfb
  have h3 : ∀ᵐ ω ∂P.restrict D, ∫⁻ ζ, expNegENN (∫⁻ p, f p ∂(ζ : Measure 𝐉)) ∂condDistrib Y X (P.restrict D) (X ω) =
      ∫⁻ ζ, expNegENN (∫⁻ p, f p ∂ζ) ∂SiteKernel.law d (ν ω) := by
    filter_upwards [h2, ae_restrict_of_ae (AtomLevels.times hF hc hp).2] with ω h h'
    have hfin := isFiniteMeasure_timeWeight (hν.isBoundedlyFinite ω) hf hfb
    have e := eq_of_add_setLIntegral_Iio_eq (a := timeWeight (ν ω) f) (timeWeight_zero (hν.measure_zero ω)) ENNReal.one_ne_top
      (laplaceBefore_add_of_dense hval hf hsd (by simpa only [hXe] using h))
      (laplaceBefore_law_add (hν.isBoundedlyFinite ω) (hν.measure_zero ω) h' hf hfb)
    simpa only [laplaceBefore, hR, Measure.restrict_univ, id] using congrFun e R
  -- Integration over `D`.
  have hm : Measurable fun ζ : BoundedlyFiniteMeasure 𝐉 ↦ expNegENN (∫⁻ p, f p ∂(ζ : Measure 𝐉)) :=
    expNegENN_antitone.measurable.comp ((Measure.measurable_lintegral hf).comp hval)
  have hm2 : Measurable fun q : BoundedlyFiniteMeasure 𝐉 × BoundedlyFiniteMeasure 𝐉 ↦
      expNegENN (∫⁻ p, f p ∂(q.2 : Measure 𝐉)) := hm.comp measurable_snd
  have e := lintegral_map (μ := P.restrict D) hm2 (hX.prodMk hY)
  rw [← compProd_map_condDistrib hX.aemeasurable hY.aemeasurable, Measure.lintegral_compProd hm2,
    lintegral_map hm.lintegral_kernel hX] at e
  rw [← lintegral_congr_ae h3, e]
  simp only [hYe]

/-- If the compensator `ν` of a marked point process `ξ` is known at time `0`, then on every initial
event `ξ` has the mixture of the laws of the extended Poisson processes with the intensities `ν ω`.
-/
theorem law {ξ ν : Ω → Measure 𝐉} (hf : 𝓕.IsCompleteFor P) (hc : IsCompensatorMeasure 𝓕 P ξ ν) (hp : IsMarkedPointProcess ξ P)
    (h0 : Measurable[𝓕 0] ν) (D : Set Ω) (hD : MeasurableSet[𝓕 0] D) :
    (P.restrict D).map ξ = (P.restrict D).bind (fun ω ↦ Kallenberg.Internal.Semimartingales.SiteKernel.law d (ν ω)) := by
  have hν := hc.isMarkedRandomMeasure
  have hL : Measurable fun ω ↦ SiteKernel.law d (ν ω) := (SiteKernel.law d).measurable.comp hν.measurable
  by_cases hD0 : P D = 0
  · rw [Measure.restrict_eq_zero.2 hD0, Measure.map_zero, Measure.bind_zero_left]
  have hQ : IsProbabilityMeasure (cond P D) := cond_isProbabilityMeasure hD0
  have hM : IsProbabilityMeasure ((cond P D).bind fun ω ↦ SiteKernel.law d (ν ω)) :=
    isProbabilityMeasure_bind hL.aemeasurable (ae_of_all _ fun ω ↦ (SiteKernel.siteKernelMarkov d).isProbabilityMeasure (ν ω))
  have hbf : ∀ᵐ ζ ∂(cond P D).bind (fun ω ↦ SiteKernel.law d (ν ω)), ζ.IsBoundedlyFinite := by
    have hs : MeasurableSet {ζ : Measure 𝐉 | ζ.IsBoundedlyFinite}ᶜ :=
      BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.compl
    refine (Measure.bind_apply hs hL.aemeasurable).trans ?_
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    have h1 : ∀ᵐ ω ∂cond P D, ∀ t : ℝ≥0, ν ω ({t} ×ˢ Set.univ) ≤ 1 :=
      cond_absolutelyContinuous.ae_le (AtomLevels.times hf hc hp).2
    filter_upwards [h1] with ω h
    exact (SiteKernel.spec _ (hν.isBoundedlyFinite ω) (hν.measure_zero ω) h).1.isMarkedPointProcess.ae_isBoundedlyFinite
  have hid := Kallenberg.identDistrib_of_integral_expNeg_eq (P := cond P D)
    (P' := (cond P D).bind fun ω ↦ SiteKernel.law d (ν ω)) (η := id)
    ⟨hc.source.measurable, ae_of_all _ hc.source.isBoundedlyFinite⟩ ⟨measurable_id, hbf⟩ fun f hf' hfb ↦ by
      have hfm : Measurable fun p ↦ (f p : ℝ≥0∞) := hf'.coe_nnreal_ennreal
      have hfb' : Bornology.IsBounded (Function.support fun p ↦ (f p : ℝ≥0∞)) := by simpa [Function.support] using hfb
      have hm := Measure.measurable_lintegral hfm
      have hm1 : Measurable fun ω ↦ ∫⁻ p, (f p : ℝ≥0∞) ∂ξ ω := hm.comp hc.source.measurable
      have hm2 : Measurable fun ζ : Measure 𝐉 ↦ expNegENN (∫⁻ p, (f p : ℝ≥0∞) ∂ζ) := expNegENN_antitone.measurable.comp hm
      simp only [id]
      rw [Kallenberg.Internal.BrownianCalculus.integral_expNeg_eq_toReal hm1, Kallenberg.Internal.BrownianCalculus.integral_expNeg_eq_toReal hm,
        Measure.lintegral_bind hL.aemeasurable hm2.aemeasurable,
        ProbabilityTheory.cond, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_expNegENN_eq hf hc hp h0 hD hfm hfb']
  have hmap := hid.map_eq
  rw [Measure.map_id] at hmap
  have e : P.restrict D = P D • cond P D := by
    rw [ProbabilityTheory.cond, smul_smul, ENNReal.mul_inv_cancel hD0 (measure_ne_top P D), one_smul]
  rw [e, Measure.map_smul _ hc.source.measurable.aemeasurable, Measure.bind_smul _ _ hL.aemeasurable, hmap]

end Kallenberg.Internal.Semimartingales.InitialMarks
