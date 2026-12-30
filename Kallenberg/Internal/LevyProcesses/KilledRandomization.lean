/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.ExtendedSubordinatorCharacterization
public import Kallenberg.Internal.Conditioning.Extension
import all Kallenberg.Internal.LevyProcesses.ExtendedSubordinatorCharacterization

/-! # Same-space reconstruction of extended subordinators using a uniform randomization

Lemmas for the proof of [kallenberg2021], Lemma 16.13, with the uniform randomization supplied on
the given probability space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.LevyProcesses

/-- [kallenberg2021], Lemma 16.13. The killing rate may be zero, for an unkilled subordinator. The
conditional law of the increments is taken on survival, for strictly positive times. The right-hand
side gives the subordinator and its independent exponential killing time on the given space; the
variable `U`, uniform and independent of the process, is the randomization that the book assumes
whenever needed. -/
theorem condExp_indicator_sub_eq_iff_isExtendedSubordinator_of_indepFun
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ≥0∞} (hXm : ∀ t, Measurable (X t))
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    {U : Ω → unitInterval} (hU : MeasurePreserving U P volume)
    (hi : IndepFun (fun ω t ↦ X t ω) U P) :
    (∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P,
        X s ω < ∞ →
          (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω =
            P.real {ω' | X t ω' ∈ B}) ↔
      IsExtendedSubordinator X P := by
  constructor
  · intro hC
    obtain ⟨Ω₁, m₁, P₁, W, ζ, Z, q, hP₁, hWm, hζm, hZm, hZ, hlaw⟩ :=
      exists_killed_subordinator_model hXm hmono hright hzero hC
    have hZmono : ∀ᵐ ω ∂P₁, Monotone fun t ↦ Z t ω := by
      filter_upwards [hZ.ae_monotone, hZ.ae_eq] with ω h1 h2 s t hst
      change Z s ω ≤ Z t ω
      rcases lt_or_ge (t : ℝ≥0∞) (ζ ω) with ht | ht
      · rw [(h2 t).1 ht, (h2 s).1 ((ENNReal.coe_le_coe.2 hst).trans_lt ht)]
        exact ENNReal.ofReal_le_ofReal (h1 hst)
      · rw [(h2 t).2 ht]
        exact le_top
    have hZzero : ∀ᵐ ω ∂P₁, Z 0 ω = 0 := by
      have hpos : ∀ᵐ ω ∂P₁, ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω := by
        refine (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hζm)).2 ?_
        rw [hZ.measure_lt 0]
        simp
      filter_upwards [hZ.ae_eq, hpos, hZ.isSubordinator.zero] with ω h1 h2 h3
      rw [(h1 0).1 h2, h3, ENNReal.ofReal_zero]
    have hXgrid : ∀ (h : ℝ≥0), 0 < h → ∀ n : ℕ, P.map (gridPath X h (n + 1)) =
        (gridPairLaw n (P.map (gridPath X h n)) (P.map (X h))).map
          fun p k ↦ if k ≤ n then p.1 k else p.1 n + p.2 := fun h hh n ↦
      map_gridPath_succ hXm hmono hzero (fun s t hs ht B hB A hA ↦
        measure_inter_sub_mem_eq_mul_of_condExp hXm hC hs ht hB hA) hh n
    have hZgrid : ∀ (h : ℝ≥0), 0 < h → ∀ n : ℕ, P₁.map (gridPath Z h (n + 1)) =
        (gridPairLaw n (P₁.map (gridPath Z h n)) (P₁.map (Z h))).map
          fun p k ↦ if k ≤ n then p.1 k else p.1 n + p.2 := fun h hh n ↦
      map_gridPath_succ hZm hZmono hZzero (fun s t _ _ B hB A hA ↦
        measure_inter_sub_mem_of_isExtendedSubordinator hZm ⟨W, ζ, q, hZ⟩ hB hA) hh n
    have hlaw_rat : P.map (fun ω (r : ℚ≥0) ↦ X r ω) =
        P₁.map (fun ω (r : ℚ≥0) ↦ Z r ω) :=
      map_rat_eq_of_map_gridPath_succ hXm hZm hXgrid hZgrid hzero hZzero hlaw
    let Xr : Ω → (ℚ≥0 → ℝ≥0∞) := fun ω (r : ℚ≥0) ↦ X r ω
    let η : Ω₁ → (ℚ≥0 → ℝ) × ℝ≥0∞ := fun ω ↦ (fun r ↦ W r ω, ζ ω)
    let f : (ℚ≥0 → ℝ) × ℝ≥0∞ → ℚ≥0 → ℝ≥0∞ := fun p r ↦
      if ((r : ℝ≥0) : ℝ≥0∞) < p.2 then ENNReal.ofReal (p.1 r) else ∞
    have hXr : Measurable Xr := measurable_pi_iff.2 fun r ↦ hXm r
    have hWr : Measurable fun ω (r : ℚ≥0) ↦ W r ω := measurable_pi_iff.2 fun r ↦ hWm r
    have hη : Measurable η := hWr.prodMk hζm
    have hf : Measurable f := measurable_pi_iff.2 fun r ↦
      Measurable.ite (measurableSet_lt measurable_const measurable_snd)
        (ENNReal.measurable_ofReal.comp ((measurable_pi_apply r).comp measurable_fst)) measurable_const
    have hident : IdentDistrib Xr (f ∘ η) P P₁ := by
      refine ⟨hXr.aemeasurable, (hf.comp hη).aemeasurable, hlaw_rat.trans (Measure.map_congr ?_)⟩
      filter_upwards [hZ.ae_eq] with ω hω
      funext r
      by_cases hr : ((r : ℝ≥0) : ℝ≥0∞) < ζ ω
      · simp only [(hω r).1 hr, Function.comp_apply, f, η, ite_eq_left hr]
      · simp only [(hω r).2 (not_lt.1 hr), Function.comp_apply, f, η, ite_eq_right hr]
    obtain ⟨r, hr, hrμ, hrand⟩ :=
      Kallenberg.Internal.Conditioning.exists_randomization_eq_comp hXr hη hf hident
    let η' : Ω → (ℚ≥0 → ℝ) × ℝ≥0∞ := fun ω ↦ r (Xr ω, U ω)
    have hη' : Measurable η' := hr.comp (hXr.prodMk hU.measurable)
    have hrestrict : Measurable (fun (x : ℝ≥0 → ℝ≥0∞) (q : ℚ≥0) ↦ x q) :=
      measurable_pi_iff.2 fun q ↦ measurable_pi_apply (q : ℝ≥0)
    have hi_rat : IndepFun Xr U P := by
      simpa [Xr, Function.comp_def] using hi.comp hrestrict measurable_id
    have hU_law : HasLaw U volume P := ⟨hU.measurable.aemeasurable, hU.map_eq⟩
    have hcond : HasCondDistrib η' Xr (condDistrib η (f ∘ η) P₁) P :=
      Kallenberg.Internal.Conditioning.hasCondDistrib_comp_of_indep_uniform_fst hr hrμ hXr hU.measurable
        hU_law hi_rat.symm
    have hη_law : P.map η' = P₁.map η := by
      have hdis := compProd_map_condDistrib (μ := P₁) (X := f ∘ η) (Y := η)
        (hf.comp hη).aemeasurable hη.aemeasurable
      have hμcomp : (condDistrib η (f ∘ η) P₁) ∘ₘ (P.map Xr) = P₁.map η := by
        calc
          (condDistrib η (f ∘ η) P₁) ∘ₘ (P.map Xr)
              = (((P.map Xr) ⊗ₘ condDistrib η (f ∘ η) P₁)).snd := by
                  rw [Measure.snd_compProd]
          _ = (((P₁.map (f ∘ η)) ⊗ₘ condDistrib η (f ∘ η) P₁)).snd := by rw [hident.map_eq]
          _ = (P₁.map (fun ω ↦ (f (η ω), η ω))).snd := by
                rw [hdis]
                rfl
          _ = P₁.map η := Measure.snd_map_prodMk (hf.comp hη) hη
      have h1 : P.map η' = (P.map (fun ω ↦ (Xr ω, η' ω))).snd := by
        rw [Measure.snd_map_prodMk hXr hη']
      rw [h1, hcond.map_eq, Measure.snd_compProd]
      exact hμcomp
    have hη_ident : IdentDistrib η' η P P₁ := ⟨hη'.aemeasurable, hη.aemeasurable, hη_law⟩
    have hXη : ∀ᵐ ω ∂P, Xr ω = f (η' ω) := by
      let A : Set ((ℚ≥0 → ℝ≥0∞) × unitInterval) := {p | p.1 = f (r p)}
      have hA : MeasurableSet A :=
        measurableSet_diagonal.preimage (measurable_fst.prodMk (hf.comp hr))
      let G : Ω × unitInterval → (ℚ≥0 → ℝ≥0∞) × unitInterval := fun p ↦ (Xr p.1, p.2)
      have hG : Measurable G := (hXr.comp measurable_fst).prodMk measurable_snd
      have hB : MeasurableSet {p : Ω × unitInterval | G p ∈ A} := hG hA
      have hA_prod : ∀ᵐ p ∂(P.prod (volume : Measure unitInterval)), G p ∈ A :=
        (Measure.ae_prod_mem_iff_ae_ae_mem hB).2 (by
          filter_upwards [hrand] with ω hω
          filter_upwards [hω] with u hu
          simpa [A, G] using hu)
      have hA_map : ∀ᵐ q ∂((P.prod (volume : Measure unitInterval)).map G), q ∈ A :=
        (ae_map_iff hG.aemeasurable hA).2 hA_prod
      have hmap_G : (P.prod (volume : Measure unitInterval)).map G =
          (P.map Xr).prod (volume : Measure unitInterval) := by
        simpa [G, Prod.map_def, Function.comp_def] using
          (Measure.map_prod_map P (volume : Measure unitInterval) hXr measurable_id).symm
      have hmap_U : P.map (fun ω ↦ (Xr ω, U ω)) =
          (P.map Xr).prod (volume : Measure unitInterval) := by
        rw [(indepFun_iff_map_prod_eq_prod_map_map hXr.aemeasurable
          hU.measurable.aemeasurable).1 hi_rat, hU.map_eq]
      have hA_U : ∀ᵐ q ∂(P.map (fun ω ↦ (Xr ω, U ω))), q ∈ A := by
        rw [hmap_U, ← hmap_G]
        exact hA_map
      have hpair : Measurable (fun ω ↦ (Xr ω, U ω)) := hXr.prodMk hU.measurable
      have hgood := (ae_map_iff hpair.aemeasurable hA).1 hA_U
      filter_upwards [hgood] with ω hω
      simpa [η', A] using hω
    have hmonoη : ∀ᵐ ω ∂P, Monotone (η' ω).1 := by
      have hset : MeasurableSet {p : (ℚ≥0 → ℝ) × ℝ≥0∞ | Monotone p.1} := by
        simp only [Monotone, Set.ofPred_forall]
        refine .iInter fun a ↦ .iInter fun b ↦ .iInter fun _ ↦ measurableSet_le ?_ ?_
        · exact (measurable_pi_apply a).comp measurable_fst
        · exact (measurable_pi_apply b).comp measurable_fst
      refine hη_ident.symm.ae_snd (p := fun p ↦ Monotone p.1) hset ?_
      filter_upwards [hZ.ae_monotone] with ω hω a b hab
      exact hω (by exact_mod_cast hab)
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ ratRightInf (η' ω).1 t
    let ζ' : Ω → ℝ≥0∞ := fun ω ↦ (η' ω).2
    have hR : Measurable fun p : (ℚ≥0 → ℝ) × ℝ≥0∞ ↦ (p.2, ratRightInf p.1) :=
      measurable_snd.prodMk (measurable_ratRightInf.comp measurable_fst)
    have hYpath : Measurable fun ω t ↦ Y t ω :=
      measurable_ratRightInf.comp (measurable_fst.comp hη')
    have hYm (t : ℝ≥0) : Measurable (Y t) := (measurable_pi_apply t).comp hYpath
    have hζ' : Measurable ζ' := measurable_snd.comp hη'
    have hWpath : Measurable fun ω t ↦ W t ω := measurable_pi_iff.2 hWm
    have hjoint : IdentDistrib (fun ω ↦ ((η' ω).2, fun t ↦ Y t ω))
        (fun ω ↦ (ζ ω, fun t ↦ W t ω)) P P₁ := by
      refine (hη_ident.comp hR).trans (IdentDistrib.of_ae_eq (hR.comp hη).aemeasurable ?_)
      filter_upwards [hZ.ae_monotone, hZ.ae_isRightContinuous] with ω h1 h2
      simp only [Function.comp_apply, η, ratRightInf_restrict h1 h2]
    have hζid : IdentDistrib ζ' ζ P P₁ := hjoint.comp measurable_fst
    have hYid : IdentDistrib (fun ω t ↦ Y t ω) (fun ω t ↦ W t ω) P P₁ := hjoint.comp measurable_snd
    have hK : IsKilledSubordinator X Y ζ' q P := by
      refine ⟨isSubordinator_of_identDistrib hYm hWm hZ.isSubordinator hYid, ?_, ?_,
        hζ'.aemeasurable, fun t ↦ ?_, ?_, ?_⟩
      · filter_upwards [hmonoη] with ω hω using monotone_ratRightInf hω
      · filter_upwards [hmonoη] with ω hω using isRightContinuous_ratRightInf hω
      · rw [← hZ.measure_lt t]
        exact hζid.measure_mem_eq (measurableSet_Ioi (a := (t : ℝ≥0∞)))
      · rw [indepFun_iff_map_prod_eq_prod_map_map hζ'.aemeasurable hYpath.aemeasurable,
          hjoint.map_eq, hζid.map_eq, hYid.map_eq]
        exact (indepFun_iff_map_prod_eq_prod_map_map hζm.aemeasurable hWpath.aemeasurable).1 hZ.indepFun
      · filter_upwards [hmonoη, hXη, hright] with ω h1 h2 h3
        have h2r : ∀ r : ℚ≥0, X r ω =
            if ((r : ℝ≥0) : ℝ≥0∞) < ζ' ω then ENNReal.ofReal ((η' ω).1 r) else ∞ := by
          intro r
          simpa [f, η', ζ', Xr] using congrFun h2 r
        exact eq_killed_ratRightInf h1 h3 h2r
    exact Exists.intro Y (Exists.intro ζ' (Exists.intro q hK))
  · intro hX s t hs ht B hB
    exact condExp_indicator_sub_eq_of_isExtendedSubordinator hXm hX hB

end Kallenberg.Internal.LevyProcesses
