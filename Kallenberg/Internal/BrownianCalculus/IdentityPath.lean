/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral

/-! # The identity clock and its Stieltjes integrals -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Two measures on `ℝ≥0` without mass at `0` that agree on `(0, t]` are equal, provided the
first is finite there. -/
theorem measure_eq_of_Ioc_zero {μ ν : Measure ℝ≥0} (hμ0 : μ {0} = 0) (hν0 : ν {0} = 0)
    (hfin : ∀ t, μ (Set.Ioc 0 t) ≠ ∞) (h : ∀ t, μ (Set.Ioc 0 t) = ν (Set.Ioc 0 t)) : μ = ν := by
  have key (ρ : Measure ℝ≥0) (hρ : ρ {0} = 0) (t : ℝ≥0) : ρ (Set.Iic t) = ρ (Set.Ioc 0 t) := by
    refine le_antisymm ?_ (measure_mono fun s hs => hs.2)
    calc ρ (Set.Iic t) ≤ ρ ({0} ∪ Set.Ioc 0 t) := measure_mono fun s hs => by
          rcases eq_or_ne s 0 with rfl | h0
          · exact Or.inl rfl
          · exact Or.inr ⟨pos_iff_ne_zero.2 h0, hs⟩
      _ ≤ ρ {0} + ρ (Set.Ioc 0 t) := measure_union_le _ _
      _ = ρ (Set.Ioc 0 t) := by rw [hρ, zero_add]
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range Set.Iic) (fun n : ℕ => Set.Iic (n : ℝ≥0))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic _)) isPiSystem_Iic ?_
    (fun n => ⟨n, rfl⟩) (fun n => by rw [key μ hμ0]; exact hfin n) ?_
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  · rintro _ ⟨t, rfl⟩
    rw [key μ hμ0, key ν hν0, h]

/-- The measure of the path `t ↦ t` is Lebesgue measure. -/
theorem pathMeasure_coe_eq_lebesgueNNReal : pathMeasure (fun t : ℝ≥0 ↦ (t : ℝ)) = lebesgueNNReal := by
  have h := (pathMeasure_toReal_measure_Ioc (ν := lebesgueNNReal)
    (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)
    (fun t ↦ by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp)).2.2
  have e : (fun t : ℝ≥0 ↦ (lebesgueNNReal (Set.Ioc 0 t)).toReal) = fun t : ℝ≥0 ↦ (t : ℝ) := by
    funext t
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  rwa [e] at h

/-- The coercion from `ℝ≥0` to `ℝ` has locally bounded variation everywhere. -/
theorem locallyBoundedVariationOn_coe : LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ (t : ℝ)) Set.univ :=
  locallyBoundedVariationOn_of_monotone NNReal.coe_mono

/-- The variation measure of the coercion from `ℝ≥0` to `ℝ` is `lebesgueNNReal`. -/
theorem pathVariationMeasure_coe : pathVariationMeasure (fun t : ℝ≥0 ↦ (t : ℝ)) = lebesgueNNReal := by
  rw [((pathIntegral_spec locallyBoundedVariationOn_coe NNReal.continuous_coe.isRightContinuous).2.2.2
    NNReal.coe_mono).1, pathMeasure_coe_eq_lebesgueNNReal]

/-- The Stieltjes integral for the path `t ↦ t` is the Lebesgue integral. -/
theorem pathIntegral_coe_eq (v : ℝ≥0 → ℝ) (t : ℝ≥0) :
    pathIntegral v (fun t : ℝ≥0 ↦ (t : ℝ)) t = ∫ s in Set.Ioc 0 t, v s ∂lebesgueNNReal := by
  have hmono : Monotone fun t : ℝ≥0 ↦ (t : ℝ) := NNReal.coe_mono
  have h := ((pathIntegral_spec ((hmono.monotoneOn Set.univ).locallyBoundedVariationOn)
    NNReal.continuous_coe.isRightContinuous).2.2.2 hmono).2 v t
  rw [h, pathMeasure_coe_eq_lebesgueNNReal]

/-- Integration against `lebesgueNNReal` on `(0, t]` is path integration along the coercion to `ℝ`.
-/
theorem setIntegral_eq_pathIntegral (a : ℝ≥0 → ℝ) :
    (fun t ↦ ∫ s in Set.Ioc 0 t, a s ∂lebesgueNNReal) = pathIntegral a fun t : ℝ≥0 ↦ (t : ℝ) :=
  funext fun t ↦ (pathIntegral_coe_eq a t).symm

/-- Iterated path integration with an integrable density reduces to integration against that
density. -/
theorem pathIntegral_density {a u : ℝ≥0 → ℝ} (ha : ∀ t, IntegrableOn a (Set.Ioc 0 t) lebesgueNNReal) {t : ℝ≥0}
    (hu : IntegrableOn (fun s ↦ u s * a s) (Set.Ioc 0 t) lebesgueNNReal) :
    pathIntegral u (fun t ↦ ∫ s in Set.Ioc 0 t, a s ∂lebesgueNNReal) t =
      ∫ s in Set.Ioc 0 t, u s * a s ∂lebesgueNNReal := by
  rw [setIntegral_eq_pathIntegral, pathIntegral_pathIntegral locallyBoundedVariationOn_coe
    NNReal.continuous_coe.isRightContinuous (by simpa only [pathVariationMeasure_coe] using ha)
    (by simpa only [pathVariationMeasure_coe] using hu), pathIntegral_coe_eq]

/-- For the clock `t ↦ t`, the finite-variation integral is the Lebesgue integral over `(0, t]`. -/
theorem finiteVariationIntegral_time_eq_integral {Ω : Type*} {V : ℝ≥0 → Ω → ℝ}
    (t : ℝ≥0) (ω : Ω) :
    finiteVariationIntegral V (fun s _ => (s : ℝ)) t ω =
      ∫ s in Set.Ioc 0 t, V s ω ∂lebesgueNNReal := by
  unfold finiteVariationIntegral
  have hmono : Monotone fun s : ℝ≥0 => (s : ℝ) := fun _ _ h => h
  have hrc : IsRightContinuous fun s : ℝ≥0 => (s : ℝ) :=
    NNReal.continuous_coe.isRightContinuous
  have hspec := Kallenberg.Internal.StochasticCalculus.pathIntegral_spec
    (Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_monotone hmono) hrc
  rw [(hspec.2.2.2 hmono).2 (fun s => V s ω) t, pathMeasure_coe_eq_lebesgueNNReal]

/-- The path measure of `min t 1` is nonnegative Lebesgue measure restricted to `Set.Iic 1`. -/
theorem pathMeasure_min_one :
    pathMeasure (fun s : ℝ≥0 ↦ ((min s 1 : ℝ≥0) : ℝ)) = lebesgueNNReal.restrict (Set.Iic 1) := by
  have hmono : Monotone fun s : ℝ≥0 ↦ ((min s 1 : ℝ≥0) : ℝ) := by
    intro a b hab
    exact NNReal.coe_mono (min_le_min_right 1 hab)
  have hrc : IsRightContinuous fun s : ℝ≥0 ↦ ((min s 1 : ℝ≥0) : ℝ) := by
    have hc : Continuous fun s : ℝ≥0 ↦ ((min s 1 : ℝ≥0) : ℝ) := by fun_prop
    exact hc.isRightContinuous
  have hspec := Kallenberg.Internal.Compensator.pathMeasure_spec hmono hrc
  have hp0 : pathMeasure (fun s : ℝ≥0 ↦ ((min s 1 : ℝ≥0) : ℝ)) {0} = 0 := by
    rw [hspec.2.1 0, Kallenberg.pathJump_zero]
    simp
  have hl0 : (lebesgueNNReal.restrict (Set.Iic 1)) {0} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton (0 : ℝ≥0)),
      Set.singleton_inter_of_mem (show (0 : ℝ≥0) ∈ Set.Iic 1 by simp)]
    exact Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0
  refine measure_eq_of_Ioc_zero hp0 hl0 ?_ ?_
  · intro t
    rw [hspec.1 0 t]
    simp [NNReal.coe_min]
  · intro t
    rw [hspec.1 0 t, Measure.restrict_apply measurableSet_Ioc]
    have hset : Set.Ioc (0 : ℝ≥0) t ∩ Set.Iic 1 = Set.Ioc 0 (min t 1) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      constructor
      · rintro ⟨⟨h0, hxt⟩, hx1⟩
        exact ⟨h0, le_min hxt hx1⟩
      · rintro ⟨h0, hxmin⟩
        exact ⟨⟨h0, hxmin.trans (min_le_left _ _)⟩, hxmin.trans (min_le_right _ _)⟩
    rw [hset, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc 0 (min t 1)]
    simp [NNReal.coe_min, ENNReal.ofReal_coe_nnreal]

/-- The integrals over `(0, t]` of a nonnegative function increase to its integral. -/
theorem iSup_ofReal_setIntegral_Ioc_eq {f : ℝ≥0 → ℝ} (hf : Measurable f) (h0 : ∀ s, 0 ≤ f s)
    (hfin : ∫⁻ s, ENNReal.ofReal (f s) ∂lebesgueNNReal < ∞) :
    ⨆ t : ℝ≥0, ENNReal.ofReal (∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal) = ∫⁻ s, ENNReal.ofReal (f s) ∂lebesgueNNReal := by
  have hint : Integrable f lebesgueNNReal := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall h0)]
    exact hfin
  have e (t : ℝ≥0) : ENNReal.ofReal (∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal) =
      ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (f s) ∂lebesgueNNReal :=
    ofReal_integral_eq_lintegral_ofReal hint.integrableOn (.of_forall h0)
  simp_rw [e]
  refine le_antisymm (iSup_le fun t ↦ setLIntegral_le_lintegral _ _) ?_
  have hU : (⋃ n : ℕ, Set.Ioc (0 : ℝ≥0) n) =ᵐ[lebesgueNNReal] Set.univ := by
    refine ae_eq_univ.2 (measure_mono_null (t := {0}) (fun s hs ↦ ?_)
      (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0))
    by_contra h
    obtain ⟨n, hn⟩ := exists_nat_ge s
    exact hs (Set.mem_iUnion.2 ⟨n, pos_iff_ne_zero.2 h, hn⟩)
  have hd : Monotone fun n : ℕ ↦ Set.Ioc (0 : ℝ≥0) n := fun a b hab ↦
    Set.Ioc_subset_Ioc_right (by exact_mod_cast hab)
  calc ∫⁻ s, ENNReal.ofReal (f s) ∂lebesgueNNReal
      = ∫⁻ s in ⋃ n : ℕ, Set.Ioc (0 : ℝ≥0) n, ENNReal.ofReal (f s) ∂lebesgueNNReal := by
        rw [setLIntegral_congr hU, setLIntegral_univ]
    _ = ⨆ n : ℕ, ∫⁻ s in Set.Ioc (0 : ℝ≥0) n, ENNReal.ofReal (f s) ∂lebesgueNNReal :=
        setLIntegral_iUnion_of_directed _ hd.directed_le
    _ ≤ _ := iSup_le fun n ↦ le_iSup (fun t : ℝ≥0 ↦ ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (f s) ∂lebesgueNNReal) n

end Kallenberg.Internal.BrownianCalculus
