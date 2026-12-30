/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
import Kallenberg.Internal.Semimartingales.CoxCompensation
-- `import all` for the private `nonneg_of_monotone_zero`
import all Kallenberg.Internal.Semimartingales.BrownianClock
import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
import Kallenberg.Internal.StochasticEquations.SolutionSpaceTransfer
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.StochasticCalculus.Stopped
import Kallenberg.Compensator.PredictableTimes
import Kallenberg.Compensator.RandomMeasures
import Kallenberg.Internal.BrownianCalculus.MarkedCompensators
import Mathlib.Probability.HasLaw

/-! # Auxiliary results: Compensators in completed pair histories

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialConstruction`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales
namespace PairFiltration

/-! ### Basic tools -/

private lemma measurable_markProcess_timePast
    {Ω S : Type*} [MeasurableSpace S]
    {ξ : Ω → Measure (ℝ≥0 × S)} (t : ℝ≥0) {B : Set S} (hB : MeasurableSet B) :
    Measurable[timePast ξ t] (markProcess ξ B t) := by
  let R : Ω → Measure (ℝ≥0 × S) := fun ω => (ξ ω).restrict (Set.Iic t ×ˢ Set.univ)
  have hC : MeasurableSet (Set.Ioc 0 t ×ˢ B) := measurableSet_Ioc.prod hB
  have hmeas : Measurable fun ρ : Measure (ℝ≥0 × S) => (ρ (Set.Ioc 0 t ×ˢ B)).toReal :=
    (Measure.measurable_coe hC).ennreal_toReal
  have hcomp : Measurable[timePast ξ t] (fun ω => (R ω (Set.Ioc 0 t ×ˢ B)).toReal) := by
    change Measurable[MeasurableSpace.comap R inferInstance]
      (fun ω => (R ω (Set.Ioc 0 t ×ˢ B)).toReal)
    exact hmeas.comp (comap_measurable R)
  have heq : markProcess ξ B t = fun ω => (R ω (Set.Ioc 0 t ×ˢ B)).toReal := by
    funext ω
    unfold markProcess
    rw [Measure.restrict_apply hC]
    have hsub : Set.Ioc 0 t ×ˢ B ⊆ Set.Iic t ×ˢ (Set.univ : Set S) := by
      intro p hp
      exact ⟨hp.1.2, trivial⟩
    rw [Set.inter_eq_left.mpr hsub]
  rw [heq]
  exact hcomp

private lemma continuous_markProcess_of_no_atoms
    {S : Type*} [MeasurableSpace S] [Bornology S]
    {μ : Measure (ℝ≥0 × S)} (hfin : μ.IsBoundedlyFinite)
    (h0 : ∀ t : ℝ≥0, μ ({t} ×ˢ (Set.univ : Set S)) = 0)
    {B : Set S} (hb : Bornology.IsBounded B) :
    Continuous fun t : ℝ≥0 => (μ (Set.Ioc 0 t ×ˢ B)).toReal := by
  classical
  let β : Measure ℝ≥0 := (μ.restrict (Set.Ioi 0 ×ˢ B)).map Prod.fst
  have hβIic (t : ℝ≥0) : β (Set.Iic t) = μ (Set.Ioc 0 t ×ˢ B) := by
    change ((μ.restrict (Set.Ioi 0 ×ˢ B)).map Prod.fst) (Set.Iic t) = _
    rw [Measure.map_apply measurable_fst measurableSet_Iic]
    rw [Measure.restrict_apply (measurable_fst measurableSet_Iic)]
    congr 1
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Set.mem_Ioi,
      Set.mem_Ioc]
    constructor
    · rintro ⟨hp1, hp0, hpB⟩
      exact ⟨⟨hp0, hp1⟩, hpB⟩
    · rintro ⟨⟨hp0, hp1⟩, hpB⟩
      exact ⟨hp1, hp0, hpB⟩
  have hβfin (t : ℝ≥0) : β (Set.Iic t) < ∞ := by
    rw [hβIic]
    exact hfin.measure_lt_top_of_isBounded ((Metric.isBounded_Ioc (0 : ℝ≥0) t).prod hb)
  have hβatom (t : ℝ≥0) : β {t} = 0 := by
    change ((μ.restrict (Set.Ioi 0 ×ˢ B)).map Prod.fst) {t} = 0
    rw [Measure.map_apply measurable_fst (measurableSet_singleton t)]
    rw [Measure.restrict_apply (measurable_fst (measurableSet_singleton t))]
    refine measure_mono_null ?_ (h0 t)
    intro p hp
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_univ, and_true] at hp ⊢
    exact hp.1
  have hcontENN : Continuous fun t : ℝ≥0 => β (Set.Iic t) :=
    Kallenberg.Internal.BrownianCalculus.continuous_measure_Iic hβfin hβatom
  have hcontReal : Continuous fun t : ℝ≥0 => (β (Set.Iic t)).toReal := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (ENNReal.tendsto_toReal (ne_of_lt (hβfin t))).comp hcontENN.continuousAt
  convert hcontReal using 1
  funext t
  rw [hβIic]

private lemma exists_measurableSet_of_subset_sup_null
    {Ω : Type*} {_m : MeasurableSpace Ω} {P : Measure Ω}
    {F : MeasurableSpace Ω} {A : Set Ω}
    (hA : MeasurableSet[F ⊔ MeasurableSpace.generateFrom {B | P B = 0}] A) :
    ∃ C, MeasurableSet[F] C ∧ A =ᵐ[P] C := by
  classical
  let G : MeasurableSpace Ω :=
    { MeasurableSet' := fun A => ∃ C, F.MeasurableSet' C ∧ A =ᵐ[P] C
      measurableSet_empty := by
        exact ⟨∅, F.measurableSet_empty, EventuallyEq.rfl⟩
      measurableSet_compl := by
        change ∀ A, (∃ C, F.MeasurableSet' C ∧ A =ᵐ[P] C) → ∃ C, F.MeasurableSet' C ∧ Aᶜ =ᵐ[P] C
        rintro A ⟨C, hC, hAC⟩
        refine ⟨Cᶜ, F.measurableSet_compl C hC, ?_⟩
        rw [ae_eq_set_compl]
        simpa using hAC
      measurableSet_iUnion := by
        change ∀ A : ℕ → Set Ω, (∀ i, ∃ C, F.MeasurableSet' C ∧ A i =ᵐ[P] C) →
          ∃ C, F.MeasurableSet' C ∧ (⋃ i, A i) =ᵐ[P] C
        intro A hA
        choose C hC hAC using hA
        exact ⟨⋃ i, C i, F.measurableSet_iUnion C hC,
          Filter.EventuallyEqSet.countable_iUnion hAC⟩ }
  have hFG : F ≤ G := fun A hA => ⟨A, hA, EventuallyEq.rfl⟩
  have hNG : MeasurableSpace.generateFrom {B | P B = 0} ≤ G := by
    refine MeasurableSpace.generateFrom_le ?_
    intro B hB
    change ∃ C, F.MeasurableSet' C ∧ B =ᵐ[P] C
    exact ⟨∅, F.measurableSet_empty, by rw [ae_eq_empty]; exact hB⟩
  have hle : F ⊔ MeasurableSpace.generateFrom {B | P B = 0} ≤ G := sup_le hFG hNG
  exact hle A hA

private lemma martingale_sup_null
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}
    (hNle : MeasurableSpace.generateFrom {A | P A = 0} ≤ m)
    (hZ : Martingale Z 𝓕 P) :
    Martingale Z
      { seq := fun t => 𝓕 t ⊔ MeasurableSpace.generateFrom {A | P A = 0}
        mono' := fun _ _ hst => sup_le_sup_right (𝓕.mono hst) _
        le' := fun t => sup_le (𝓕.le t) hNle } P := by
  let 𝓕N : Filtration ℝ≥0 m :=
    { seq := fun t => 𝓕 t ⊔ MeasurableSpace.generateFrom {A | P A = 0}
      mono' := fun _ _ hst => sup_le_sup_right (𝓕.mono hst) _
      le' := fun t => sup_le (𝓕.le t) hNle }
  change Martingale Z 𝓕N P
  refine ⟨fun t => (hZ.stronglyAdapted t).mono le_sup_left, fun s t hst => ?_⟩
  have hIntF : Integrable (Z t) P := hZ.integrable t
  have hIntG : Integrable (Z s) P := hZ.integrable s
  have hMeasG : AEStronglyMeasurable[𝓕N s] (Z s) P :=
    ((hZ.stronglyAdapted s).mono (le_sup_left : 𝓕 s ≤ 𝓕N s)).aestronglyMeasurable
  have hCond : Z s =ᵐ[P] P[Z t | 𝓕N s] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (μ := P) (m := 𝓕N s)
      (𝓕N.le s) hIntF ?_ ?_ hMeasG
    · intro A _ _
      exact hIntG.integrableOn
    · intro A hA _
      obtain ⟨C, hC, hAC⟩ := exists_measurableSet_of_subset_sup_null (P := P) hA
      calc
        ∫ ω in A, Z s ω ∂P = ∫ ω in C, Z s ω ∂P := setIntegral_congr_set hAC
        _ = ∫ ω in C, Z t ω ∂P := hZ.setIntegral_eq hst hC
        _ = ∫ ω in A, Z t ω ∂P := (setIntegral_congr_set hAC).symm
  exact hCond.symm

private lemma isStoppingTime_debut_min
    {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {S : ℝ≥0 → Ω → ℝ} (hS_adapt : Adapted 𝓕 S)
    (hmono : ∀ ω, Monotone fun t => S t ω)
    (hrc : ∀ ω, IsRightContinuous fun t => S t ω)
    (c : ℝ) (T : ℝ≥0) :
    IsStoppingTime 𝓕
      (fun ω => min (debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} ω) (T : WithTop ℝ≥0)) := by
  intro t
  by_cases ht : t < T
  · have hTnot : ¬ (T : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
      not_le.2 (WithTop.coe_lt_coe.2 ht)
    have hset : {ω | min (debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} ω) (T : WithTop ℝ≥0) ≤
        (t : WithTop ℝ≥0)} = {ω | c ≤ S t ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      rw [min_le_iff, or_iff_left hTnot]
      exact debut_level_le_iff (hmono ω) (hrc ω) c t
    rw [hset]
    exact (hS_adapt t) measurableSet_Ici
  · have hTle : (T : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) :=
      WithTop.coe_le_coe.2 (le_of_not_gt ht)
    have hset : {ω | min (debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} ω) (T : WithTop ℝ≥0) ≤
        (t : WithTop ℝ≥0)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact min_le_of_right_le hTle
    rw [hset]
    exact MeasurableSet.univ

private lemma debut_min_untopA_le
    {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hmono : Monotone fun t => S t ω) (c : ℝ)
    (hcont : Continuous fun t => S t ω) (h0 : S 0 ω ≤ c)
    (T : ℝ≥0) :
    S (min (debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} ω) (T : WithTop ℝ≥0)).untopA ω ≤ c := by
  by_cases hσ : debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} ω ≤ (T : WithTop ℝ≥0)
  · have hfin : debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} ω ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top hσ
    rw [min_eq_left hσ]
    have hcoe : ((debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} ω).untopA : WithTop ℝ≥0) =
        debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} ω := by
      rw [WithTop.untopA_eq_untop hfin]
      exact WithTop.coe_untop _ hfin
    exact Kallenberg.Internal.StochasticCalculus.le_of_le_firstLevel hcont h0 (le_of_eq hcoe)
  · have hTlt : (T : WithTop ℝ≥0) < debut {p : ℝ≥0 × Ω | c ≤ S p.1 p.2} ω :=
      lt_of_not_ge hσ
    rw [min_eq_right hTlt.le]
    have hTuntop : ((T : WithTop ℝ≥0).untopA) = T := by
      rw [WithTop.untopA_eq_untop WithTop.coe_ne_top, WithTop.untop_coe]
    rw [hTuntop]
    have hrc : IsRightContinuous fun t => S t ω := hcont.isRightContinuous
    exact le_of_not_ge fun hle => hσ ((debut_level_le_iff hmono hrc c T).2 hle)

private lemma stoppedProcess_le_of_monotone_bound
    {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} (hmono : ∀ ω, Monotone fun t => S t ω)
    {τ : Ω → WithTop ℝ≥0} (hτfin : ∀ ω, τ ω ≠ ⊤)
    {c : ℝ} (hτ : ∀ ω, S (τ ω).untopA ω ≤ c) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess S τ t ω ≤ c := by
  have hminfinite : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  have hle : (min (t : WithTop ℝ≥0) (τ ω)).untopA ≤ (τ ω).untopA := by
    rw [← WithTop.coe_le_coe]
    have hcoemin : ((min (t : WithTop ℝ≥0) (τ ω)).untopA : WithTop ℝ≥0) =
        min (t : WithTop ℝ≥0) (τ ω) := by
      rw [WithTop.untopA_eq_untop hminfinite]
      exact WithTop.coe_untop _ hminfinite
    have hcoeτ : ((τ ω).untopA : WithTop ℝ≥0) = τ ω := by
      rw [WithTop.untopA_eq_untop (hτfin ω)]
      exact WithTop.coe_untop _ (hτfin ω)
    rw [hcoemin, hcoeτ]
    exact min_le_right _ _
  exact (hmono ω hle).trans (hτ ω)

private lemma stoppedProcess_mono_time
    {Ω : Type*} {S : ℝ≥0 → Ω → ℝ} (hmono : ∀ ω, Monotone fun t => S t ω)
    {σ τ : Ω → WithTop ℝ≥0} (hστ : σ ≤ τ)
    (t : ℝ≥0) (ω : Ω) :
    stoppedProcess S σ t ω ≤ stoppedProcess S τ t ω := by
  have hσfin : min (t : WithTop ℝ≥0) (σ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  have hτfin' : min (t : WithTop ℝ≥0) (τ ω) ≠ ⊤ :=
    ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  have hle_min : min (t : WithTop ℝ≥0) (σ ω) ≤ min (t : WithTop ℝ≥0) (τ ω) :=
    min_le_min le_rfl (hστ ω)
  have hle : (min (t : WithTop ℝ≥0) (σ ω)).untopA ≤ (min (t : WithTop ℝ≥0) (τ ω)).untopA := by
    rw [← WithTop.coe_le_coe]
    have h1 : ((min (t : WithTop ℝ≥0) (σ ω)).untopA : WithTop ℝ≥0) =
        min (t : WithTop ℝ≥0) (σ ω) := by
      rw [WithTop.untopA_eq_untop hσfin]
      exact WithTop.coe_untop _ hσfin
    have h2 : ((min (t : WithTop ℝ≥0) (τ ω)).untopA : WithTop ℝ≥0) =
        min (t : WithTop ℝ≥0) (τ ω) := by
      rw [WithTop.untopA_eq_untop hτfin']
      exact WithTop.coe_untop _ hτfin'
    rw [h1, h2]
    exact hle_min
  exact hmono ω hle

private lemma measurable_stoppedProcess_of_measurable_uncurry
    {Ω : Type*} {m : MeasurableSpace Ω} {U : ℝ≥0 → Ω → ℝ}
    (hU : Measurable (Function.uncurry U)) {σ : Ω → WithTop ℝ≥0} (hσ : Measurable σ) (t : ℝ≥0) :
    Measurable fun ω => stoppedProcess U σ t ω := by
  have hmin : Measurable fun ω => min (t : WithTop ℝ≥0) (σ ω) := measurable_const.min hσ
  have huntop : Measurable fun ω => (min (t : WithTop ℝ≥0) (σ ω)).untopA :=
    WithTop.measurable_untopA.comp hmin
  have hpair : Measurable fun ω => ((min (t : WithTop ℝ≥0) (σ ω)).untopA, ω) :=
    huntop.prodMk measurable_id
  change Measurable (Function.uncurry U ∘ fun ω => ((min (t : WithTop ℝ≥0) (σ ω)).untopA, ω))
  exact hU.comp hpair

private lemma tendsto_setIntegral_stoppedProcess_min
    {Ω : Type*} {_m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} {ρ : Ω → WithTop ℝ≥0} {τ : ℕ → Ω → WithTop ℝ≥0}
    (hτ : ∀ᵐ ω ∂P, Tendsto (fun k => τ k ω) atTop (𝓝 ⊤))
    (t : ℝ≥0) {A : Set Ω} {g : Ω → ℝ} (hg : Integrable g (P.restrict A))
    (hmeas : ∀ k, AEStronglyMeasurable
      (fun ω => stoppedProcess X (fun ω => min (ρ ω) (τ k ω)) t ω) (P.restrict A))
    (hbound : ∀ k, ∀ᵐ ω ∂(P.restrict A),
      ‖stoppedProcess X (fun ω => min (ρ ω) (τ k ω)) t ω‖ ≤ g ω) :
    Tendsto (fun k => ∫ ω in A, stoppedProcess X (fun ω => min (ρ ω) (τ k ω)) t ω ∂P) atTop
      (𝓝 (∫ ω in A, stoppedProcess X ρ t ω ∂P)) := by
  have hlim : ∀ᵐ ω ∂(P.restrict A), Tendsto
      (fun k => stoppedProcess X (fun ω => min (ρ ω) (τ k ω)) t ω) atTop
      (𝓝 (stoppedProcess X ρ t ω)) := by
    refine (ae_restrict_of_ae hτ).mono fun ω hω => ?_
    have hev : ∀ᶠ k in atTop, (t : WithTop ℝ≥0) < τ k ω :=
      (WithTop.tendsto_nhds_top_iff (fun k => τ k ω)).1 hω t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with k hk
    have hmin : min (t : WithTop ℝ≥0) (min (ρ ω) (τ k ω)) =
        min (t : WithTop ℝ≥0) (ρ ω) := by
      rw [← min_assoc, min_eq_left]
      exact le_of_lt (lt_of_le_of_lt (min_le_left _ _) hk)
    simp only [stoppedProcess, hmin]
  have hDCT := MeasureTheory.tendsto_integral_of_dominated_convergence
    (μ := P.restrict A) (G := ℝ)
    (F := fun k ω => stoppedProcess X (fun ω => min (ρ ω) (τ k ω)) t ω)
    (f := fun ω => stoppedProcess X ρ t ω) g hmeas hg hbound hlim
  exact hDCT

set_option linter.style.haveILetI false in
private lemma isCompensator_of_complete_of_le
    {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {𝓚 𝓗 : Filtration ℝ≥0 m}
    {ξ η : Ω → Measure (ℝ≥0 × S)}
    (hcomp : IsCompensatorMeasure 𝓚 P ξ η)
    (h𝓗 : 𝓗.IsCompleteFor P)
    (hpairU : ∀ t, timePast ξ t ≤ 𝓗 t)
    (hpairD : ∀ t, timePast η t ≤ 𝓗 t)
    (hloc : ∀ s t, s < t → 𝓗 s ≤ 𝓚 t ⊔ MeasurableSpace.generateFrom {A | P A = 0})
    (hη0 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, η ω ({t} ×ˢ (Set.univ : Set S)) = 0) :
    IsCompensatorMeasure 𝓗 P ξ η := by
  classical
  refine ⟨hcomp.source, hcomp.isMarkedRandomMeasure, fun B hB hb => ?_⟩
  let U : ℝ≥0 → Ω → ℝ := markProcess ξ B
  let D : ℝ≥0 → Ω → ℝ := markProcess η B
  have hc : IsCompensator 𝓚 P U D := hcomp.isCompensator B hB hb
  have hU_adapt_K : Adapted 𝓚 U :=
    (Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hcomp) B hB hb
  have hUinc_K : IsIncreasingProcess 𝓚 U :=
    Kallenberg.isIncreasingProcess_markProcess hcomp.source
      (Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hcomp) hB hb
  have hUadaptH : Adapted 𝓗 U := fun t =>
    (measurable_markProcess_timePast t hB).mono (hpairU t) le_rfl
  have hDadaptH : Adapted 𝓗 D := fun t =>
    (measurable_markProcess_timePast t hB).mono (hpairD t) le_rfl
  have hDadaptK : Adapted 𝓚 D := hc.isIncreasingProcess.adapted
  have hDmono : ∀ ω, Monotone fun t => D t ω := hc.isIncreasingProcess.mono
  have hDrc : ∀ ω, IsRightContinuous fun t => D t ω := hc.isIncreasingProcess.isRightContinuous
  have hD0 : ∀ ω, D 0 ω = 0 := hc.isIncreasingProcess.zero
  have hUmono : ∀ ω, Monotone fun t => U t ω := hUinc_K.mono
  have hUrc : ∀ ω, IsRightContinuous fun t => U t ω := hUinc_K.isRightContinuous
  have hU0 : ∀ ω, U 0 ω = 0 := hUinc_K.zero
  have hDcont_ae : ∀ᵐ ω ∂P, Continuous fun t => D t ω := by
    filter_upwards [hη0] with ω hω
    exact continuous_markProcess_of_no_atoms (hcomp.isMarkedRandomMeasure.isBoundedlyFinite ω) hω hb
  -- continuous version of `D`
  let E : Set Ω := {ω | ¬ Continuous fun t => D t ω}
  have hE_null : P E = 0 := by
    have h : ∀ᵐ ω ∂P, ¬ ω ∈ E := by
      filter_upwards [hDcont_ae] with ω hω hmem
      exact hmem hω
    exact measure_eq_zero_iff_ae_notMem.2 h
  have hE_H0 : MeasurableSet[𝓗 0] E := h𝓗.measurableSet_of_null 0 E hE_null
  let Dc : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ E then 0 else D t ω
  have hD_Dc : D ≡ᵐ[P] Dc := by
    have hE_ae : ∀ᵐ ω ∂P, ω ∉ E := measure_eq_zero_iff_ae_notMem.1 hE_null
    filter_upwards [hE_ae] with ω hω t
    simp only [Dc, hω, ite_false]
  have hDc_cont : ∀ ω, Continuous fun t => Dc t ω := by
    intro ω
    by_cases hω : ω ∈ E
    · simp only [Dc, hω, ite_true]
      exact continuous_const
    · have hcont : Continuous fun t => D t ω := by
        by_contra h
        exact hω h
      simpa only [Dc, hω, ite_false] using hcont
  have hDc_mono : ∀ ω, Monotone fun t => Dc t ω := by
    intro ω
    by_cases hω : ω ∈ E
    · simp only [Dc, hω, ite_true]
      exact monotone_const
    · simpa only [Dc, hω, ite_false] using hDmono ω
  have hDc0 : ∀ ω, Dc 0 ω = 0 := by
    intro ω
    by_cases hω : ω ∈ E <;> simp [Dc, hω, hD0 ω]
  have hDc_adaptH : Adapted 𝓗 Dc := by
    intro t
    have hEt : MeasurableSet[𝓗 t] E := (𝓗.mono (by simp : (0 : ℝ≥0) ≤ t)) E hE_H0
    exact Measurable.ite hEt measurable_const (hDadaptH t)
  have hDc_predH : IsStronglyPredictable 𝓗 Dc :=
    (Kallenberg.Internal.Compensator.isStronglyPredictable_iff_adapted_of_isLeftContinuous (𝓕 := 𝓗)
      (A := Dc) (fun ω => (hDc_cont ω).isLeftContinuous)).2 hDc_adaptH
  have hD_predH : IsStronglyPredictable 𝓗 D :=
    Kallenberg.Internal.Compensator.isStronglyPredictable_of_indistinguishable h𝓗 hDc_predH hD_Dc hDrc
  -- the upper right-continuous completion with null sets
  let Nset : Set (Set Ω) := {A | P A = 0}
  have hNle : MeasurableSpace.generateFrom Nset ≤ m :=
    MeasurableSpace.generateFrom_le fun A hA => h𝓗.isComplete.out A hA
  obtain ⟨𝓚N, h𝓚N_eq, h𝓚N_rc, h𝓚N_complete, -⟩ :=
    Kallenberg.Internal.StochasticEquations.exists_filtration_eq_rightCont_sup_null h𝓗.isComplete 𝓚
  haveI : 𝓚N.IsRightContinuous := h𝓚N_rc
  have h𝓚_le_N : ∀ t, 𝓚 t ≤ 𝓚N t := by
    intro t A hA
    rw [h𝓚N_eq t]
    exact (le_sup_left : 𝓚.rightCont t ≤ _) A ((𝓚.le_rightCont t) A hA)
  have h𝓚N_le_m : ∀ t, 𝓚N t ≤ m := fun t => 𝓚N.le t
  have hD_adapt_KN : Adapted 𝓚N D := fun t => (hDadaptK t).mono (h𝓚_le_N t) le_rfl
  have hU_adapt_KN : Adapted 𝓚N U := fun t => (hU_adapt_K t).mono (h𝓚_le_N t) le_rfl
  have hE_KN0 : MeasurableSet[𝓚N 0] E := by
    rw [h𝓚N_eq 0]
    exact (le_sup_right : MeasurableSpace.generateFrom Nset ≤ _) E
      (MeasurableSpace.measurableSet_generateFrom hE_null)
  have hDc_adaptKN : Adapted 𝓚N Dc := by
    intro t
    have hEt : MeasurableSet[𝓚N t] E := (𝓚N.mono (by simp : (0 : ℝ≥0) ≤ t)) E hE_KN0
    exact Measurable.ite hEt measurable_const (hD_adapt_KN t)
  -- localizing sequence of the old compensator
  let M : ℝ≥0 → Ω → ℝ := U - D
  have hM0 : ∀ ω, M 0 ω = 0 := by
    intro ω
    simp [M, hU0 ω, hD0 ω]
  have hM_rc : ∀ ω, IsRightContinuous fun t => M t ω := by
    intro ω
    refine fun a => ?_
    exact (hUrc ω a).sub (hDrc ω a)
  obtain ⟨τ, hτ, hMartτ⟩ := hc.isLocalMartingale.exists_localizing
  have hτ_stop_KN : ∀ k, IsStoppingTime 𝓚N (τ k) := fun k t =>
    (h𝓚_le_N t) _ (hτ.isStoppingTime k t)
  have hτ_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k => τ k ω) atTop (𝓝 ⊤) := hτ.tendsto_top
  have hMartτ' : ∀ k, Martingale (stoppedProcess M (τ k)) 𝓚 P := by
    intro k
    have hk := hMartτ k
    have hEq : (fun t ω => stoppedProcess (fun t ω => U t ω - D t ω) (τ k) t ω -
        (U 0 ω - D 0 ω)) = stoppedProcess M (τ k) := by
      funext t ω
      change stoppedProcess (U - D) (τ k) t ω - (U 0 ω - D 0 ω) =
        stoppedProcess (U - D) (τ k) t ω
      rw [hU0 ω, hD0 ω, sub_self, sub_zero]
    rwa [hEq] at hk
  have hMartRC : ∀ k, Martingale (stoppedProcess M (τ k)) 𝓚.rightCont P := by
    intro k
    exact BrownianClock.martingale_rightCont (hMartτ' k)
      (ae_of_all P fun ω => Kallenberg.Internal.StochasticCalculus.isRightContinuous_stoppedProcess
        (hM_rc ω) (τ k))
  let 𝓚RN : Filtration ℝ≥0 m :=
    { seq := fun t => 𝓚.rightCont t ⊔ MeasurableSpace.generateFrom Nset
      mono' := fun _ _ hst => sup_le_sup_right (𝓚.rightCont.mono hst) _
      le' := fun t => sup_le (𝓚.rightCont.le t) hNle }
  have h𝓚N_eq_filt : 𝓚N = 𝓚RN := Filtration.ext (funext fun t => h𝓚N_eq t)
  have hMartRN : ∀ k, Martingale (stoppedProcess M (τ k)) 𝓚RN P := by
    intro k
    exact martingale_sup_null hNle (hMartRC k)
  have hMartN : ∀ k, Martingale (stoppedProcess M (τ k)) 𝓚N P := by
    intro k
    rw [h𝓚N_eq_filt]
    exact hMartRN k
  -- level times of the continuous version `Dc`
  let c : ℕ → ℝ := fun n => (n : ℝ) + 1
  let T : ℕ → ℝ≥0 := fun n => (n : ℝ≥0) + 1
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n =>
    debut {p : ℝ≥0 × Ω | c n ≤ Dc p.1 p.2}
  let ρ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => min (σ n ω) (T n : WithTop ℝ≥0)
  have hρ_H : ∀ n, IsStoppingTime 𝓗 (ρ n) := fun n =>
    isStoppingTime_debut_min (𝓕 := 𝓗) (S := Dc) hDc_adaptH hDc_mono
      (fun ω => (hDc_cont ω).isRightContinuous) (c n) (T n)
  have hρ_KN : ∀ n, IsStoppingTime 𝓚N (ρ n) := fun n =>
    isStoppingTime_debut_min (𝓕 := 𝓚N) (S := Dc) hDc_adaptKN hDc_mono
      (fun ω => (hDc_cont ω).isRightContinuous) (c n) (T n)
  have hρfin : ∀ n ω, ρ n ω ≠ ⊤ := by
    intro n ω
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  have hDcρ_bound : ∀ n ω, Dc ((ρ n ω).untopA) ω ≤ c n := by
    intro n ω
    have h := debut_min_untopA_le (S := Dc) (ω := ω) (hDc_mono ω) (c n) (hDc_cont ω)
      (by rw [hDc0]; positivity) (T n)
    simpa [ρ, σ] using h
  have hρ_mono : ∀ᵐ ω ∂P, Monotone fun n => ρ n ω := by
    refine ae_of_all P fun ω => ?_
    intro n m hnm
    have hc_le : c n ≤ c m := by
      simp only [c]
      have : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      linarith
    have hT_le : T n ≤ T m := by
      simp only [T]
      gcongr
    have hσ_le : σ n ω ≤ σ m ω := by
      dsimp [σ, debut]
      refine sInf_le_sInf ?_
      refine Set.image_mono fun t ht => ?_
      exact le_trans hc_le ht
    exact min_le_min hσ_le (WithTop.coe_le_coe.2 hT_le)
  have hρ_tendsto_ω : ∀ ω, Tendsto (fun n => ρ n ω) atTop (𝓝 ⊤) := by
    intro ω
    refine (WithTop.tendsto_nhds_top_iff (fun n => ρ n ω)).2 fun t => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (max (Dc t ω) (t : ℝ))
    refine eventually_atTop.2 ⟨n, fun m hmn => ?_⟩
    have hm_gt : max (Dc t ω) (t : ℝ) < (m : ℝ) :=
      lt_of_lt_of_le hn (by exact_mod_cast hmn)
    have hDc_gt : Dc t ω < c m := by
      have hle : Dc t ω ≤ max (Dc t ω) (t : ℝ) := le_max_left _ _
      simp only [c]
      linarith
    have hTgt_real : (t : ℝ) < (T m : ℝ) := by
      have hle : (t : ℝ) ≤ max (Dc t ω) (t : ℝ) := le_max_right _ _
      simp only [T]
      push_cast
      linarith
    have hTgt : (t : WithTop ℝ≥0) < (T m : WithTop ℝ≥0) :=
      WithTop.coe_lt_coe.2 (by exact_mod_cast hTgt_real)
    have hσgt : (t : WithTop ℝ≥0) < σ m ω := by
      rw [lt_iff_not_ge]
      intro hσle
      have hc_le : c m ≤ Dc t ω := by
        simpa [σ, debut] using
          (debut_level_le_iff (hDc_mono ω) (hDc_cont ω).isRightContinuous (c m) t).1 hσle
      linarith
    exact lt_min hσgt hTgt
  have hρ_tendsto : ∀ᵐ ω ∂P, Tendsto (fun n => ρ n ω) atTop (𝓝 ⊤) :=
    ae_of_all P hρ_tendsto_ω
  have hρ_loc : IsLocalizingSequence 𝓗 ρ P :=
    { isStoppingTime := hρ_H
      tendsto_top := hρ_tendsto
      mono := hρ_mono }
  -- integrability of `U` stopped at `ρ n`, by Fatou
  have hU_meas_uncurry : Measurable (Function.uncurry U) := by
    have hprog : IsStronglyProgressive 𝓗 U :=
      Kallenberg.Internal.StochasticCalculus.isStronglyProgressive_of_isRightContinuous
        (fun t => (hUadaptH t).stronglyMeasurable) hUrc
    exact IsStronglyProgressive.measurable_uncurry hprog
  have hDc_meas_uncurry : Measurable (Function.uncurry Dc) := by
    have hDc_strong : StronglyAdapted 𝓗 Dc := fun t => (hDc_adaptH t).stronglyMeasurable
    have hprog : IsStronglyProgressive 𝓗 Dc :=
      Kallenberg.Internal.StochasticCalculus.isStronglyProgressive_of_isRightContinuous
        hDc_strong (fun ω => (hDc_cont ω).isRightContinuous)
    exact IsStronglyProgressive.measurable_uncurry hprog
  have hMc_meas_uncurry : Measurable (Function.uncurry (U - Dc)) := by
    have hsub : Function.uncurry (U - Dc) = fun p : ℝ≥0 × Ω => U p.1 p.2 - Dc p.1 p.2 := by
      funext p; rfl
    rw [hsub]
    exact hU_meas_uncurry.sub hDc_meas_uncurry
  have hU_integrable (n : ℕ) (t : ℝ≥0) :
      Integrable (fun ω => stoppedProcess U (ρ n) t ω) P := by
    let σk : ℕ → Ω → WithTop ℝ≥0 := fun k ω => min (ρ n ω) (τ k ω)
    have hσk_meas : ∀ k, Measurable (σk k) := fun k =>
      (hρ_H n).measurable'.min (hτ.isStoppingTime k).measurable'
    have hDck_meas : ∀ k, Measurable fun ω => stoppedProcess Dc (σk k) t ω := fun k =>
      measurable_stoppedProcess_of_measurable_uncurry hDc_meas_uncurry (hσk_meas k) t
    have hUck_meas : ∀ k, Measurable fun ω => stoppedProcess U (σk k) t ω := fun k =>
      measurable_stoppedProcess_of_measurable_uncurry hU_meas_uncurry (hσk_meas k) t
    have hMck_meas : ∀ k, Measurable fun ω => stoppedProcess (U - Dc) (σk k) t ω := fun k => by
      have h := measurable_stoppedProcess_of_measurable_uncurry hMc_meas_uncurry (hσk_meas k) t
      simpa only [Pi.sub_apply, stoppedProcess] using h
    have hMartNkρ : ∀ k, Martingale (stoppedProcess M (σk k)) 𝓚N P := by
      intro k
      have hstop := Kallenberg.Internal.StochasticCalculus.martingale_stoppedProcess_of_rc
        (𝓕 := 𝓚N) h𝓚N_complete (hMartN k)
        (ae_of_all P fun ω => Kallenberg.Internal.StochasticCalculus.isRightContinuous_stoppedProcess
          (hM_rc ω) (τ k)) (hρ_KN n)
      have heq : stoppedProcess (stoppedProcess M (τ k)) (ρ n) = stoppedProcess M (σk k) := by
        rw [stoppedProcess_stoppedProcess']
      rwa [heq] at hstop
    have hZ_zero : ∀ k, ∫ ω, stoppedProcess M (σk k) t ω ∂P = 0 := by
      intro k
      have hset := (hMartNkρ k).setIntegral_eq (show (0 : ℝ≥0) ≤ t from bot_le)
        (s := Set.univ) MeasurableSet.univ
      simp only [setIntegral_univ] at hset
      have h0 : ∫ ω, stoppedProcess M (σk k) 0 ω ∂P = 0 := by
        simp [stoppedProcess, hM0]
      rw [h0] at hset
      exact hset.symm
    have hMc_int_k : ∀ k, Integrable (fun ω => stoppedProcess (U - Dc) (σk k) t ω) P := by
      intro k
      refine (hMartNkρ k).integrable t |>.congr ?_
      filter_upwards [hD_Dc] with ω hω
      simp only [M, stoppedProcess, Pi.sub_apply]
      rw [show D ((min (t : WithTop ℝ≥0) (σk k ω)).untopA) ω =
          Dc ((min (t : WithTop ℝ≥0) (σk k ω)).untopA) ω from hω _]
    have hMc_zero_k : ∀ k, ∫ ω, stoppedProcess (U - Dc) (σk k) t ω ∂P = 0 := by
      intro k
      have hae : (fun ω => stoppedProcess M (σk k) t ω) =ᵐ[P]
          fun ω => stoppedProcess (U - Dc) (σk k) t ω := by
        filter_upwards [hD_Dc] with ω hω
        simp only [M, stoppedProcess, Pi.sub_apply]
        rw [show D ((min (t : WithTop ℝ≥0) (σk k ω)).untopA) ω =
            Dc ((min (t : WithTop ℝ≥0) (σk k ω)).untopA) ω from hω _]
      rw [← integral_congr_ae hae]
      exact hZ_zero k
    have hDc_int_k : ∀ k, Integrable (fun ω => stoppedProcess Dc (σk k) t ω) P := by
      intro k
      have hnonneg : ∀ ω, 0 ≤ stoppedProcess Dc (σk k) t ω := fun ω =>
        BrownianClock.nonneg_of_monotone_zero (S := Dc) hDc_mono hDc0
          (min (t : WithTop ℝ≥0) (σk k ω)).untopA ω
      have hle := fun ω => by
        have hle1 : stoppedProcess Dc (σk k) t ω ≤ stoppedProcess Dc (ρ n) t ω := by
          -- use monotonicity in the stopping time
          have hστ : σk k ≤ ρ n := fun ω => min_le_left _ _
          have h := stoppedProcess_mono_time (S := Dc) hDc_mono hστ t ω
          exact h
        have hle2 : stoppedProcess Dc (ρ n) t ω ≤ c n :=
          stoppedProcess_le_of_monotone_bound (S := Dc) hDc_mono (hρfin n) (hDcρ_bound n) t ω
        exact hle1.trans hle2
      have habs : ∀ ω, ‖stoppedProcess Dc (σk k) t ω‖ ≤ c n := by
        intro ω
        rw [Real.norm_eq_abs]
        have hc0 : (0 : ℝ) ≤ c n := by positivity
        exact abs_le.2 ⟨by linarith [hnonneg ω, hc0], hle ω⟩
      exact (integrable_const (c n)).mono' (hDck_meas k).aestronglyMeasurable
        (Eventually.of_forall habs)
    have hU_int_k : ∀ k, Integrable (fun ω => stoppedProcess U (σk k) t ω) P := by
      intro k
      have hsum := (hMc_int_k k).add (hDc_int_k k)
      refine hsum.congr ?_
      filter_upwards with ω
      simp only [Pi.add_apply, stoppedProcess, Pi.sub_apply]
      ring
    have hU_eq_k : ∀ k, ∫ ω, stoppedProcess U (σk k) t ω ∂P =
        ∫ ω, stoppedProcess Dc (σk k) t ω ∂P := by
      intro k
      have hsub_int : ∫ ω, (stoppedProcess U (σk k) t ω -
          stoppedProcess Dc (σk k) t ω) ∂P = 0 := by
        have hae : (fun ω => stoppedProcess (U - Dc) (σk k) t ω) =
            fun ω => stoppedProcess U (σk k) t ω - stoppedProcess Dc (σk k) t ω := by
          funext ω
          simp only [stoppedProcess, Pi.sub_apply]
        rw [← hae]
        exact hMc_zero_k k
      have hsp := integral_sub (hU_int_k k) (hDc_int_k k)
      rw [hsub_int] at hsp
      linarith
    have hDc_bound_int_k : ∀ k, ∫ ω, stoppedProcess Dc (σk k) t ω ∂P ≤ c n := by
      intro k
      have hle : ∀ ω, stoppedProcess Dc (σk k) t ω ≤ c n := by
        intro ω
        have hστ : σk k ≤ ρ n := fun ω => min_le_left _ _
        exact (stoppedProcess_mono_time (S := Dc) hDc_mono hστ t ω).trans
          (stoppedProcess_le_of_monotone_bound (S := Dc) hDc_mono (hρfin n) (hDcρ_bound n) t ω)
      have h := integral_mono_ae (hDc_int_k k)
        (integrable_const (c n) : Integrable (fun _ : Ω => c n) P) (Eventually.of_forall hle)
      simpa using h
    have hU_lintegral_k : ∀ k, ∫⁻ ω, ENNReal.ofReal (stoppedProcess U (σk k) t ω) ∂P ≤
        ENNReal.ofReal (c n) := by
      intro k
      have hnonneg : 0 ≤ᵐ[P] fun ω => stoppedProcess U (σk k) t ω :=
        Eventually.of_forall fun ω =>
          BrownianClock.nonneg_of_monotone_zero hUmono hU0 _ ω
      have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hU_int_k k) hnonneg
      rw [← hof]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        ∫ ω, stoppedProcess U (σk k) t ω ∂P =
            ∫ ω, stoppedProcess Dc (σk k) t ω ∂P := hU_eq_k k
        _ ≤ c n := hDc_bound_int_k k
    have hliminf : ∀ᵐ ω ∂P, liminf
        (fun k => ENNReal.ofReal (stoppedProcess U (σk k) t ω)) atTop =
        ENNReal.ofReal (stoppedProcess U (ρ n) t ω) := by
      filter_upwards [hτ_tendsto] with ω hω
      have hev : ∀ᶠ k in atTop, (t : WithTop ℝ≥0) < τ k ω :=
        (WithTop.tendsto_nhds_top_iff (fun k => τ k ω)).1 hω t
      have hlim : Tendsto (fun k => ENNReal.ofReal (stoppedProcess U (σk k) t ω)) atTop
          (𝓝 (ENNReal.ofReal (stoppedProcess U (ρ n) t ω))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with k hk
        have hmin : min (t : WithTop ℝ≥0) (σk k ω) = min (t : WithTop ℝ≥0) (ρ n ω) := by
          dsimp [σk]
          apply le_antisymm
          · exact min_le_min le_rfl (min_le_left _ _)
          · exact le_min (min_le_left _ _)
              (le_min (min_le_right _ _) (le_of_lt (lt_of_le_of_lt (min_le_left _ _) hk)))
        simp only [stoppedProcess, hmin]
      exact hlim.liminf_eq
    have hFatou := MeasureTheory.lintegral_liminf_le' (μ := P)
      (f := fun k ω => ENNReal.ofReal (stoppedProcess U (σk k) t ω)) (u := atTop)
      (fun k => (hUck_meas k).ennreal_ofReal.aemeasurable)
    have hbound_liminf : liminf
        (fun k => ∫⁻ ω, ENNReal.ofReal (stoppedProcess U (σk k) t ω) ∂P) atTop ≤
        ENNReal.ofReal (c n) := by
      refine Filter.liminf_le_of_frequently_le' ?_
      exact (Eventually.of_forall hU_lintegral_k).frequently
    have hlhs :
        ∫⁻ ω, ENNReal.ofReal (stoppedProcess U (ρ n) t ω) ∂P ≤ ENNReal.ofReal (c n) := by
      calc
        ∫⁻ ω, ENNReal.ofReal (stoppedProcess U (ρ n) t ω) ∂P
            = ∫⁻ ω, liminf (fun k => ENNReal.ofReal (stoppedProcess U (σk k) t ω)) atTop ∂P := by
              exact (lintegral_congr_ae hliminf).symm
        _ ≤ liminf (fun k => ∫⁻ ω, ENNReal.ofReal (stoppedProcess U (σk k) t ω) ∂P) atTop := hFatou
        _ ≤ ENNReal.ofReal (c n) := hbound_liminf
    have hρt_meas : Measurable fun ω => stoppedProcess U (ρ n) t ω :=
      measurable_stoppedProcess_of_measurable_uncurry hU_meas_uncurry (hρ_H n).measurable' t
    have hnonneg : 0 ≤ᵐ[P] fun ω => stoppedProcess U (ρ n) t ω :=
      Eventually.of_forall fun ω => BrownianClock.nonneg_of_monotone_zero hUmono hU0 _ ω
    have hfin : ∫⁻ ω, ENNReal.ofReal (stoppedProcess U (ρ n) t ω) ∂P ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlhs
    exact (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable
      hρt_meas.aestronglyMeasurable hnonneg).1 hfin
  have hDc_nonneg_stopped (n : ℕ) (t : ℝ≥0) (ω : Ω) :
      0 ≤ stoppedProcess Dc (ρ n) t ω :=
    BrownianClock.nonneg_of_monotone_zero (S := Dc) hDc_mono hDc0
      (min (t : WithTop ℝ≥0) (ρ n ω)).untopA ω
  have hDc_le_stopped (n : ℕ) (t : ℝ≥0) (ω : Ω) :
      stoppedProcess Dc (ρ n) t ω ≤ c n :=
    stoppedProcess_le_of_monotone_bound (S := Dc) hDc_mono (hρfin n) (hDcρ_bound n) t ω
  have hDc_int_rho (n : ℕ) (t : ℝ≥0) :
      Integrable (fun ω => stoppedProcess Dc (ρ n) t ω) P := by
    have hmeas : Measurable fun ω => stoppedProcess Dc (ρ n) t ω :=
      measurable_stoppedProcess_of_measurable_uncurry hDc_meas_uncurry (hρ_H n).measurable' t
    have habs : ∀ ω, ‖stoppedProcess Dc (ρ n) t ω‖ ≤ c n := by
      intro ω
      rw [Real.norm_eq_abs]
      have hc0 : (0 : ℝ) ≤ c n := by positivity
      exact abs_le.2 ⟨by linarith [hDc_nonneg_stopped n t ω, hc0],
        hDc_le_stopped n t ω⟩
    exact (integrable_const (c n)).mono' hmeas.aestronglyMeasurable (Eventually.of_forall habs)
  have hMc_int_rho (n : ℕ) (t : ℝ≥0) :
      Integrable (fun ω => stoppedProcess (U - Dc) (ρ n) t ω) P := by
    have h := (hU_integrable n t).sub (hDc_int_rho n t)
    refine h.congr ?_
    filter_upwards with ω
    simp only [stoppedProcess, Pi.sub_apply]
  have hU_strong_KN : StronglyAdapted 𝓚N U := fun t =>
    (hU_adapt_KN t).stronglyMeasurable
  have hDc_strong_KN : StronglyAdapted 𝓚N Dc := fun t =>
    (hDc_adaptKN t).stronglyMeasurable
  have hMc_strong_KN : StronglyAdapted 𝓚N (U - Dc) := hU_strong_KN.sub hDc_strong_KN
  have hMc_rc : ∀ ω, IsRightContinuous fun t => (U - Dc) t ω := by
    intro ω
    refine fun a => ?_
    exact (hUrc ω a).sub ((hDc_cont ω).isRightContinuous a)
  let ρτ : ℕ → ℕ → Ω → WithTop ℝ≥0 := fun n k ω => min (ρ n ω) (τ k ω)
  have hρτ_meas : ∀ n k, Measurable (ρτ n k) := fun n k =>
    (hρ_H n).measurable'.min (hτ.isStoppingTime k).measurable'
  have hMartZ_N : ∀ n k, Martingale (stoppedProcess M (ρτ n k)) 𝓚N P := by
    intro n k
    have hstop := Kallenberg.Internal.StochasticCalculus.martingale_stoppedProcess_of_rc
      (𝓕 := 𝓚N) h𝓚N_complete (hMartN k)
      (ae_of_all P fun ω => Kallenberg.Internal.StochasticCalculus.isRightContinuous_stoppedProcess
        (hM_rc ω) (τ k)) (hρ_KN n)
    have heq : stoppedProcess (stoppedProcess M (τ k)) (ρ n) = stoppedProcess M (ρτ n k) := by
      rw [stoppedProcess_stoppedProcess']
    rwa [heq] at hstop
  have hMartZc_N : ∀ n k, Martingale (stoppedProcess (U - Dc) (ρτ n k)) 𝓚N P := by
    intro n k
    refine Kallenberg.Internal.StochasticCalculus.Martingale.congr_ae h𝓚N_complete (hMartZ_N n k) ?_
    intro t
    filter_upwards [hD_Dc] with ω hω
    simp only [M, stoppedProcess, Pi.sub_apply]
    rw [show D ((min (t : WithTop ℝ≥0) (ρτ n k ω)).untopA) ω =
        Dc ((min (t : WithTop ℝ≥0) (ρτ n k ω)).untopA) ω from hω _]
  let G : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω => stoppedProcess U (ρ n) t ω + c n
  have hG_int (n : ℕ) (t : ℝ≥0) : Integrable (G n t) P := by
    exact (hU_integrable n t).add (integrable_const (c n))
  have hZ_bound (n k : ℕ) (u t : ℝ≥0) (hut : u ≤ t) (ω : Ω) :
      ‖stoppedProcess (U - Dc) (ρτ n k) u ω‖ ≤ G n t ω := by
    have hρτle : ρτ n k ≤ ρ n := fun _ => min_le_left _ _
    have hU1 : stoppedProcess U (ρτ n k) u ω ≤ stoppedProcess U (ρ n) u ω :=
      stoppedProcess_mono_time (S := U) hUmono hρτle u ω
    have hU2 : stoppedProcess U (ρ n) u ω ≤ stoppedProcess U (ρ n) t ω :=
      Kallenberg.Internal.StochasticCalculus.monotone_stoppedProcess (V := U) (hUmono ω) hut
    have hUle : stoppedProcess U (ρτ n k) u ω ≤ stoppedProcess U (ρ n) t ω := hU1.trans hU2
    have hUnn : 0 ≤ stoppedProcess U (ρτ n k) u ω :=
      BrownianClock.nonneg_of_monotone_zero (S := U) hUmono hU0 _ ω
    have hDnn : 0 ≤ stoppedProcess Dc (ρτ n k) u ω :=
      BrownianClock.nonneg_of_monotone_zero (S := Dc) hDc_mono hDc0 _ ω
    have hDle : stoppedProcess Dc (ρτ n k) u ω ≤ c n :=
      (stoppedProcess_mono_time (S := Dc) hDc_mono hρτle u ω).trans
        (stoppedProcess_le_of_monotone_bound (S := Dc) hDc_mono (hρfin n) (hDcρ_bound n) u ω)
    have hval : stoppedProcess (U - Dc) (ρτ n k) u ω =
        stoppedProcess U (ρτ n k) u ω - stoppedProcess Dc (ρτ n k) u ω := by
      simp only [stoppedProcess, Pi.sub_apply]
    have hUt_nn : 0 ≤ stoppedProcess U (ρ n) t ω :=
      BrownianClock.nonneg_of_monotone_zero (S := U) hUmono hU0 _ ω
    rw [hval, Real.norm_eq_abs]
    have hc0 : (0 : ℝ) ≤ c n := by positivity
    exact abs_le.2 ⟨by linarith [hDle, hUnn, hUt_nn, hc0],
      by linarith [hDnn, hUle]⟩
  have hYc_strong_N (n : ℕ) :
      StronglyAdapted 𝓚N (fun t ω => stoppedProcess (U - Dc) (ρ n) t ω) :=
    Kallenberg.Internal.StochasticCalculus.stronglyAdapted_stoppedProcess_of_rc h𝓚N_complete
      hMc_strong_KN (ae_of_all P hMc_rc) (hρ_KN n)
  have hYc_N (n : ℕ) :
      Martingale (fun t ω => stoppedProcess (U - Dc) (ρ n) t ω) 𝓚N P := by
    refine ⟨hYc_strong_N n, fun s t hst => ?_⟩
    have hIntT := hMc_int_rho n t
    have hIntS := hMc_int_rho n s
    have hMeasS : AEStronglyMeasurable[𝓚N s]
        (fun ω => stoppedProcess (U - Dc) (ρ n) s ω) P :=
      (hYc_strong_N n s).aestronglyMeasurable
    have hCond : (fun ω => stoppedProcess (U - Dc) (ρ n) s ω) =ᵐ[P]
        P[(fun ω => stoppedProcess (U - Dc) (ρ n) t ω) | 𝓚N s] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq (μ := P) (m := 𝓚N s) (𝓚N.le s)
        hIntT ?_ ?_ hMeasS
      · intro A _ _
        exact hIntS.integrableOn
      · intro A hA _
        have hlim_t : Tendsto (fun k => ∫ ω in A,
            stoppedProcess (U - Dc) (fun ω => min (ρ n ω) (τ k ω)) t ω ∂P) atTop
            (𝓝 (∫ ω in A, stoppedProcess (U - Dc) (ρ n) t ω ∂P)) := by
          refine tendsto_setIntegral_stoppedProcess_min (X := U - Dc) (ρ := ρ n) (τ := τ)
            hτ_tendsto t (hG_int n t).integrableOn ?_ ?_
          · intro k
            exact ((measurable_stoppedProcess_of_measurable_uncurry hMc_meas_uncurry
              (hρτ_meas n k) t).aestronglyMeasurable)
          · intro k
            exact Eventually.of_forall fun ω => by
              simpa [ρτ] using hZ_bound n k t t le_rfl ω
        have hlim_s : Tendsto (fun k => ∫ ω in A,
            stoppedProcess (U - Dc) (fun ω => min (ρ n ω) (τ k ω)) s ω ∂P) atTop
            (𝓝 (∫ ω in A, stoppedProcess (U - Dc) (ρ n) s ω ∂P)) := by
          refine tendsto_setIntegral_stoppedProcess_min (X := U - Dc) (ρ := ρ n) (τ := τ)
            hτ_tendsto s (hG_int n t).integrableOn ?_ ?_
          · intro k
            exact ((measurable_stoppedProcess_of_measurable_uncurry hMc_meas_uncurry
              (hρτ_meas n k) s).aestronglyMeasurable)
          · intro k
            exact Eventually.of_forall fun ω => by
              simpa [ρτ] using hZ_bound n k s t hst ω
        have hEqZ : ∀ k, ∫ ω in A,
            stoppedProcess (U - Dc) (fun ω => min (ρ n ω) (τ k ω)) s ω ∂P =
            ∫ ω in A, stoppedProcess (U - Dc) (fun ω => min (ρ n ω) (τ k ω)) t ω ∂P := by
          intro k
          exact (hMartZc_N n k).setIntegral_eq hst hA
        have hlim_s' : Tendsto (fun k => ∫ ω in A,
            stoppedProcess (U - Dc) (fun ω => min (ρ n ω) (τ k ω)) t ω ∂P) atTop
            (𝓝 (∫ ω in A, stoppedProcess (U - Dc) (ρ n) s ω ∂P)) :=
          hlim_s.congr' (Eventually.of_forall hEqZ)
        exact (tendsto_nhds_unique hlim_t hlim_s').symm
    exact hCond.symm
  have hU_strong_H : StronglyAdapted 𝓗 U := fun t => (hUadaptH t).stronglyMeasurable
  have hD_strong_H : StronglyAdapted 𝓗 D := fun t => (hDadaptH t).stronglyMeasurable
  have hDc_strong_H : StronglyAdapted 𝓗 Dc := fun t => (hDc_adaptH t).stronglyMeasurable
  have hMc_strong_H : StronglyAdapted 𝓗 (U - Dc) := hU_strong_H.sub hDc_strong_H
  have hYc_strong_H (n : ℕ) :
      StronglyAdapted 𝓗 (fun t ω => stoppedProcess (U - Dc) (ρ n) t ω) :=
    Kallenberg.Internal.StochasticCalculus.stronglyAdapted_stoppedProcess_of_rc h𝓗 hMc_strong_H
      (ae_of_all P hMc_rc) (hρ_H n)
  have hYc_H (n : ℕ) :
      Martingale (fun t ω => stoppedProcess (U - Dc) (ρ n) t ω) 𝓗 P := by
    refine ⟨hYc_strong_H n, fun s t hst => ?_⟩
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact Filter.EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable (𝓗.le s) (hYc_strong_H n s) (hMc_int_rho n s))
    · have hIntT := hMc_int_rho n t
      have hIntS := hMc_int_rho n s
      have hMeasS : AEStronglyMeasurable[𝓗 s]
          (fun ω => stoppedProcess (U - Dc) (ρ n) s ω) P :=
        (hYc_strong_H n s).aestronglyMeasurable
      have hCond : (fun ω => stoppedProcess (U - Dc) (ρ n) s ω) =ᵐ[P]
          P[(fun ω => stoppedProcess (U - Dc) (ρ n) t ω) | 𝓗 s] := by
        refine ae_eq_condExp_of_forall_setIntegral_eq (μ := P) (m := 𝓗 s) (𝓗.le s)
          hIntT ?_ ?_ hMeasS
        · intro A _ _
          exact hIntS.integrableOn
        · intro A hA _
          let u : ℕ → ℝ≥0 := fun k => s + (t - s) / ((k : ℝ≥0) + 1)
          have hpos : 0 < t - s := tsub_pos_of_lt hlt
          have hgt_u : ∀ k, s < u k := by
            intro k
            have hden : (0 : ℝ≥0) < (k : ℝ≥0) + 1 := by positivity
            exact lt_add_of_pos_right s (div_pos hpos hden)
          have hle_u : ∀ k, u k ≤ t := by
            intro k
            have hden : (1 : ℝ≥0) ≤ (k : ℝ≥0) + 1 := by simp
            have hdiv : (t - s) / ((k : ℝ≥0) + 1) ≤ t - s :=
              div_le_self (by positivity) hden
            calc
              u k = s + (t - s) / ((k : ℝ≥0) + 1) := rfl
              _ ≤ s + (t - s) := add_le_add_right hdiv s
              _ = t := add_tsub_cancel_of_le hst
          have hlim_u : Tendsto u atTop (𝓝 s) := by
            have hzero : Tendsto (fun k : ℕ => (1 : ℝ≥0) / ((k : ℝ≥0) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            have hdiv : Tendsto (fun k : ℕ => (t - s) / ((k : ℝ≥0) + 1)) atTop (𝓝 0) := by
              simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hzero
            have hs_tend : Tendsto (fun _ : ℕ => s) atTop (𝓝 s) := tendsto_const_nhds
            have h := hs_tend.add hdiv
            simpa [u] using h
          have hu_gt : Tendsto u atTop (𝓝[>] s) :=
            tendsto_nhdsWithin_iff.2 ⟨hlim_u, Eventually.of_forall hgt_u⟩
          have hEq_k : ∀ k, ∫ ω in A, stoppedProcess (U - Dc) (ρ n) (u k) ω ∂P =
              ∫ ω in A, stoppedProcess (U - Dc) (ρ n) t ω ∂P := by
            intro k
            have hA_loc : MeasurableSet[𝓚 (u k) ⊔
                MeasurableSpace.generateFrom {A | P A = 0}] A :=
              (hloc s (u k) (hgt_u k)) A hA
            obtain ⟨B, hB_K, hAB⟩ :=
              exists_measurableSet_of_subset_sup_null (P := P) hA_loc
            have hB_KN : MeasurableSet[𝓚N (u k)] B := (h𝓚_le_N (u k)) B hB_K
            calc
              ∫ ω in A, stoppedProcess (U - Dc) (ρ n) (u k) ω ∂P
                  = ∫ ω in B, stoppedProcess (U - Dc) (ρ n) (u k) ω ∂P :=
                    setIntegral_congr_set hAB
              _ = ∫ ω in B, stoppedProcess (U - Dc) (ρ n) t ω ∂P :=
                    (hYc_N n).setIntegral_eq (hle_u k) hB_KN
              _ = ∫ ω in A, stoppedProcess (U - Dc) (ρ n) t ω ∂P :=
                    (setIntegral_congr_set hAB).symm
          have hF_meas : ∀ k, AEStronglyMeasurable
              (fun ω => stoppedProcess (U - Dc) (ρ n) (u k) ω) (P.restrict A) := by
            intro k
            exact ((measurable_stoppedProcess_of_measurable_uncurry hMc_meas_uncurry
              (hρ_H n).measurable' (u k)).aestronglyMeasurable)
          have hF_bound : ∀ k, ∀ᵐ ω ∂(P.restrict A),
              ‖stoppedProcess (U - Dc) (ρ n) (u k) ω‖ ≤ G n t ω := by
            intro k
            refine Eventually.of_forall fun ω => ?_
            have hUnn : 0 ≤ stoppedProcess U (ρ n) (u k) ω :=
              BrownianClock.nonneg_of_monotone_zero (S := U) hUmono hU0 _ ω
            have hDnn : 0 ≤ stoppedProcess Dc (ρ n) (u k) ω :=
              BrownianClock.nonneg_of_monotone_zero (S := Dc) hDc_mono hDc0 _ ω
            have hUle : stoppedProcess U (ρ n) (u k) ω ≤ stoppedProcess U (ρ n) t ω :=
              Kallenberg.Internal.StochasticCalculus.monotone_stoppedProcess (V := U) (hUmono ω) (hle_u k)
            have hDle : stoppedProcess Dc (ρ n) (u k) ω ≤ c n :=
              stoppedProcess_le_of_monotone_bound (S := Dc) hDc_mono (hρfin n) (hDcρ_bound n)
                (u k) ω
            have hval : stoppedProcess (U - Dc) (ρ n) (u k) ω =
                stoppedProcess U (ρ n) (u k) ω - stoppedProcess Dc (ρ n) (u k) ω := by
              simp only [stoppedProcess, Pi.sub_apply]
            have hUt_nn : 0 ≤ stoppedProcess U (ρ n) t ω :=
              BrownianClock.nonneg_of_monotone_zero (S := U) hUmono hU0 _ ω
            rw [hval, Real.norm_eq_abs]
            have hc0 : (0 : ℝ) ≤ c n := by positivity
            exact abs_le.2 ⟨by linarith [hDle, hUnn, hUt_nn, hc0],
              by linarith [hDnn, hUle]⟩
          have hlim_meas : ∀ᵐ ω ∂(P.restrict A), Tendsto
              (fun k => stoppedProcess (U - Dc) (ρ n) (u k) ω) atTop
              (𝓝 (stoppedProcess (U - Dc) (ρ n) s ω)) := by
            refine Eventually.of_forall fun ω => ?_
            have hrc := Kallenberg.Internal.StochasticCalculus.isRightContinuous_stoppedProcess
              (hMc_rc ω) (ρ n)
            exact (hrc s).tendsto.comp hu_gt
          have hDCT := MeasureTheory.tendsto_integral_of_dominated_convergence
            (μ := P.restrict A) (G := ℝ)
            (F := fun k ω => stoppedProcess (U - Dc) (ρ n) (u k) ω)
            (f := fun ω => stoppedProcess (U - Dc) (ρ n) s ω)
            (G n t) hF_meas (hG_int n t).integrableOn hF_bound hlim_meas
          have hlim_const : Tendsto (fun k => ∫ ω in A,
              stoppedProcess (U - Dc) (ρ n) (u k) ω ∂P) atTop
              (𝓝 (∫ ω in A, stoppedProcess (U - Dc) (ρ n) t ω ∂P)) :=
            tendsto_const_nhds.congr' (Eventually.of_forall fun k => (hEq_k k).symm)
          exact (tendsto_nhds_unique hlim_const hDCT).symm
      exact hCond.symm
  have hUD_UDc : (U - D) ≡ᵐ[P] (U - Dc) := by
    filter_upwards [hD_Dc] with ω hω t
    simp only [Pi.sub_apply]
    rw [hω t]
  have hM_mart_stop_H (n : ℕ) : Martingale (stoppedProcess M (ρ n)) 𝓗 P := by
    have hind := Kallenberg.Internal.StochasticCalculus.indistinguishable_stoppedProcess hUD_UDc (ρ n)
    exact Kallenberg.Internal.StochasticCalculus.Martingale.congr_ae h𝓗 (hYc_H n)
      (fun t => (hind.symm).ae_eq_eval t)
  have hM_local_H : IsLocalMartingale 𝓗 P M := by
    refine ⟨hU_strong_H.sub hD_strong_H, ρ, hρ_loc, fun n => ?_⟩
    have heq : (fun t ω => stoppedProcess M (ρ n) t ω - M 0 ω) =
        stoppedProcess M (ρ n) := by
      funext t ω
      rw [hM0 ω, sub_zero]
    rw [heq]
    exact hM_mart_stop_H n
  have hD_locint_H : HasLocallyIntegrableLimit 𝓗 P D := by
    refine ⟨ρ, hρ_loc, fun n => ?_⟩
    change ∫⁻ ω, terminalValue (stoppedProcess D (ρ n)) ω ∂P < ∞
    have hterm_Dc : ∀ ω, terminalValue (stoppedProcess Dc (ρ n)) ω ≤ ENNReal.ofReal (c n) := by
      intro ω
      refine iSup_le fun t => ?_
      exact ENNReal.ofReal_le_ofReal (hDc_le_stopped n t ω)
    have hlin_Dc : ∫⁻ ω, terminalValue (stoppedProcess Dc (ρ n)) ω ∂P < ∞ := by
      calc
        ∫⁻ ω, terminalValue (stoppedProcess Dc (ρ n)) ω ∂P
            ≤ ∫⁻ _, ENNReal.ofReal (c n) ∂P := lintegral_mono hterm_Dc
        _ = ENNReal.ofReal (c n) * P Set.univ := by rw [lintegral_const]
        _ = ENNReal.ofReal (c n) := by simp [measure_univ]
        _ < ∞ := ENNReal.ofReal_lt_top
    have hterm_ae : terminalValue (stoppedProcess D (ρ n)) =ᵐ[P]
        terminalValue (stoppedProcess Dc (ρ n)) := by
      filter_upwards [Kallenberg.Internal.StochasticCalculus.indistinguishable_stoppedProcess hD_Dc (ρ n)]
        with ω hω
      simp only [terminalValue, hω]
    rw [lintegral_congr_ae hterm_ae]
    exact hlin_Dc
  exact
    { isIncreasingProcess :=
        { adapted := hDadaptH
          zero := hc.isIncreasingProcess.zero
          mono := hc.isIncreasingProcess.mono
          isRightContinuous := hc.isIncreasingProcess.isRightContinuous }
      hasLocallyIntegrableLimit := hD_locint_H
      isPredictable := hD_predH
      isLocalMartingale := hM_local_H
      isRightContinuous := hc.isRightContinuous }

end PairFiltration

set_option linter.style.haveILetI false in
/-- [kallenberg2021], Lemma 16.21 (iv): `η` is a compensator of `ξ` for the filtration generated by
`(ξ, η)`, and a compensator of `ζ` for the filtration generated by `(ζ, η)`. -/
theorem IsCoxBrownianConstruction_isCompensatorMeasure_generated
    {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 𝓖 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {M V B : ℝ≥0 → Ω → ℝ} {ξ η ζ : Ω → Measure (ℝ≥0 × S)}
    (h : IsCoxBrownianConstruction 𝓕 𝓖 P M V ξ η ζ B) {𝓗 : Filtration ℝ≥0 m}
    (h𝓗 : 𝓗.IsCompleteFor P) :
    ((∀ t, timePast ξ t ⊔ timePast η t ≤ 𝓗 t) →
      (∀ s t, s < t → 𝓗 s ≤ 𝓕 t ⊔ MeasurableSpace.generateFrom {D | P D = 0}) →
        IsCompensatorMeasure 𝓗 P ξ η) ∧
      ((∀ t, timePast ζ t ⊔ timePast η t ≤ 𝓗 t) →
      (∀ s t, s < t → 𝓗 s ≤ 𝓖 t ⊔ MeasurableSpace.generateFrom {D | P D = 0}) →
        IsCompensatorMeasure 𝓗 P ζ η) := by
  have hprob : HasLaw (B 0) (gaussianReal 0 0) P :=
    h.isBrownianReal.toIsPreBrownianReal.hasLaw_eval 0
  haveI : IsProbabilityMeasure P := hprob.isProbabilityMeasure
  constructor
  · intro hpair hloc
    exact PairFiltration.isCompensator_of_complete_of_le h.isCompensatorMeasure h𝓗
      (fun t => le_sup_left.trans (hpair t))
      (fun t => le_sup_right.trans (hpair t)) hloc h.measure_singleton_prod
  · intro hpair hloc
    exact PairFiltration.isCompensator_of_complete_of_le (CoxCompensation.both h).2 h𝓗
      (fun t => le_sup_left.trans (hpair t))
      (fun t => le_sup_right.trans (hpair t)) hloc h.measure_singleton_prod

end Kallenberg.Internal.Semimartingales
