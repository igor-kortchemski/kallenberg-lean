/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
import Kallenberg.Internal.PotentialTheory.GreenPotentialExcessivity
-- `import all` for the private declarations of this module that are used here
import all Kallenberg.Internal.PotentialTheory.GreenPotentialExcessivity
import Kallenberg.PotentialTheory.KilledDensity
import Kallenberg.Internal.JumpProcess.Points

/-! # Auxiliary results: Equality of truncated occupations

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Sweeping`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ}
  {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

local instance shortOccupationSigmaFiniteLebesgueNNReal : SigmaFinite lebesgueNNReal :=
  Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- The short-time occupation density of a measure on `D`, integrated over `Ioc 0 t` and then
against the first space variable. -/
private noncomputable def shortOccupation
    (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioc 0 t,
    ∫⁻ y, ENNReal.ofReal (killedDensity Q D s x y) ∂ρ ∂lebesgueNNReal

/-- Swap a time integral over `Ioc 0 t` with a space integral. -/
private lemma lintegral_Ioc_lintegral_swap {t : ℝ≥0} {f : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : Measurable (Function.uncurry f)) :
    (∫⁻ s in Set.Ioc 0 t, ∫⁻ x, f s x ∂volume ∂lebesgueNNReal) =
      ∫⁻ x, ∫⁻ s in Set.Ioc 0 t, f s x ∂lebesgueNNReal ∂volume := by
  have hIoc : MeasurableSet (Set.Ioc (0 : ℝ≥0) t) := measurableSet_Ioc (a := (0 : ℝ≥0)) (b := t)
  have hF : Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      (Set.Ioc (0 : ℝ≥0) t).indicator (fun s => f s p.2) p.1 := by
    have h := hf.indicator (measurable_fst hIoc)
    convert h using 1
    funext p
    by_cases hp : p.1 ∈ Set.Ioc (0 : ℝ≥0) t <;> simp [Set.indicator, hp, Function.uncurry]
  calc
    (∫⁻ s in Set.Ioc 0 t, ∫⁻ x, f s x ∂volume ∂lebesgueNNReal)
        = ∫⁻ s, ∫⁻ x, (Set.Ioc (0 : ℝ≥0) t).indicator (fun s => f s x) s ∂volume ∂lebesgueNNReal := by
          rw [← lintegral_indicator hIoc]
          refine lintegral_congr fun s => ?_
          by_cases hs : s ∈ Set.Ioc (0 : ℝ≥0) t
          · simp [Set.indicator, hs]
          · simp [Set.indicator, hs]
    _ = ∫⁻ x, ∫⁻ s, (Set.Ioc (0 : ℝ≥0) t).indicator (fun s => f s x) s ∂lebesgueNNReal ∂volume := by
          exact lintegral_lintegral_swap (μ := lebesgueNNReal) (ν := volume) hF.aemeasurable
    _ = ∫⁻ x, ∫⁻ s in Set.Ioc 0 t, f s x ∂lebesgueNNReal ∂volume := by
          refine lintegral_congr fun x => ?_
          rw [lintegral_indicator hIoc]

/-- Swap a measure integral with a time integral over `Ioc 0 t`. -/
private lemma lintegral_Ioc_swap {t : ℝ≥0} {ρ : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite ρ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0 → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    (∫⁻ y, ∫⁻ s in Set.Ioc 0 t, f y s ∂lebesgueNNReal ∂ρ) =
      ∫⁻ s in Set.Ioc 0 t, ∫⁻ y, f y s ∂ρ ∂lebesgueNNReal := by
  have hIoc : MeasurableSet (Set.Ioc (0 : ℝ≥0) t) := measurableSet_Ioc (a := (0 : ℝ≥0)) (b := t)
  have hF : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ≥0 =>
      (Set.Ioc (0 : ℝ≥0) t).indicator (fun s => f p.1 s) p.2 := by
    have h := hf.indicator (measurable_snd hIoc)
    convert h using 1
    funext p
    by_cases hp : p.2 ∈ Set.Ioc (0 : ℝ≥0) t <;> simp [Set.indicator, hp, Function.uncurry]
  calc
    (∫⁻ y, ∫⁻ s in Set.Ioc 0 t, f y s ∂lebesgueNNReal ∂ρ)
        = ∫⁻ y, ∫⁻ s, (Set.Ioc (0 : ℝ≥0) t).indicator (fun s => f y s) s ∂lebesgueNNReal ∂ρ := by
          refine lintegral_congr fun y => ?_
          rw [lintegral_indicator hIoc]
    _ = ∫⁻ s, ∫⁻ y, (Set.Ioc (0 : ℝ≥0) t).indicator (fun s => f y s) s ∂ρ ∂lebesgueNNReal := by
          exact lintegral_lintegral_swap (μ := ρ) (ν := lebesgueNNReal) hF.aemeasurable
    _ = ∫⁻ s in Set.Ioc 0 t, ∫⁻ y, f y s ∂ρ ∂lebesgueNNReal := by
          rw [← lintegral_indicator hIoc]
          refine lintegral_congr fun s => ?_
          by_cases hs : s ∈ Set.Ioc (0 : ℝ≥0) t
          · simp [Set.indicator, hs]
          · simp [Set.indicator, hs]

/-- Joint measurability of the killed density with the time variable separated. -/
private lemma measurable_killedDensity_curry (hQ : IsBrownianFamily Q) (hD : IsOpen D) :
    Measurable fun q : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (killedDensity Q D q.1.1 q.1.2 q.2) := by
  have hk : Measurable fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (killedDensity Q D q.1 q.2.1 q.2.2) :=
    (measurable_killedDensity hQ hD).ennreal_ofReal
  have hfst1 : Measurable fun q : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
      q.1.1 := measurable_fst.comp measurable_fst
  have hsnd1 : Measurable fun q : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
      q.1.2 := measurable_snd.comp measurable_fst
  have hsnd2 : Measurable fun q : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
      q.2 := measurable_snd
  have hmap : Measurable fun q : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
      (q.1.1, (q.1.2, q.2)) := hfst1.prodMk (hsnd1.prodMk hsnd2)
  have hcomp : Measurable ((fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (killedDensity Q D q.1 q.2.1 q.2.2)) ∘
        fun q : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) =>
          (q.1.1, (q.1.2, q.2))) :=
    hk.comp hmap
  exact hcomp

/-- Joint measurability of the killed density integrated against a measure in the second space
variable. -/
private lemma measurable_lintegral_killedDensity_measure (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite ρ] :
    Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      ∫⁻ y, ENNReal.ofReal (killedDensity Q D p.1 p.2 y) ∂ρ :=
  (measurable_killedDensity_curry hQ hD).lintegral_prod_right (ν := ρ)

/-- Joint measurability of the killed transition operator against a measurable test function,
written with the density. -/
private lemma measurable_lintegral_killedDensity_mul (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf : Measurable f) :
    Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      ∫⁻ x, ENNReal.ofReal (killedDensity Q D p.1 p.2 x) * f x ∂volume :=
  ((measurable_killedDensity_curry hQ hD).mul (hf.comp measurable_snd)).lintegral_prod_right
    (ν := volume)

/-- Measurability of the killed density multiplied by `f` in the second space variable. -/
private lemma measurable_killedDensity_mul_snd (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (s : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf : Measurable f) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (killedDensity Q D s p.1 p.2) * f p.2 := by
  have hk : Measurable fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (killedDensity Q D q.1 q.2.1 q.2.2) :=
    (measurable_killedDensity hQ hD).ennreal_ofReal
  have hmap : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (s, (p.1, p.2)) :=
    (measurable_const (a := s)).prodMk (measurable_fst.prodMk measurable_snd)
  have hcomp : Measurable ((fun q : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (killedDensity Q D q.1 q.2.1 q.2.2)) ∘
        fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => (s, (p.1, p.2))) :=
    hk.comp hmap
  exact hcomp.mul (hf.comp measurable_snd)

/-- Split the Green potential into its short-time part on `Ioc 0 t` and its tail, for `x ∈ D`. -/
private lemma greenPotential_eq_short_add_tail (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite ρ] {t : ℝ≥0}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    greenPotential Q D ρ x =
      shortOccupation Q D t ρ x +
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
          (greenPotential Q D ρ) x := by
  rw [greenPotential_eq_lintegral_killedDensity hQ hD ρ x,
    killedTransitionENNReal_greenPotential_eq_setLIntegral hQ hD ρ t hx]
  unfold shortOccupation
  have hIoi : MeasurableSet (Set.Ioi (0 : ℝ≥0)) := measurableSet_Ioi
  have hunion : (Set.Ioc (0 : ℝ≥0) t ∪ Set.Ioi t : Set ℝ≥0) = Set.Ioi 0 :=
    Set.Ioc_union_Ioi_eq_Ioi (zero_le : (0 : ℝ≥0) ≤ t)
  have hdisj : Disjoint (Set.Ioc (0 : ℝ≥0) t) (Set.Ioi t) := Set.Ioc_disjoint_Ioi_same
  calc
    (∫⁻ s, ∫⁻ y, ENNReal.ofReal (killedDensity Q D s x y) ∂ρ ∂lebesgueNNReal)
        = ∫⁻ s in Set.Ioi (0 : ℝ≥0),
            ∫⁻ y, ENNReal.ofReal (killedDensity Q D s x y) ∂ρ ∂lebesgueNNReal := by
          rw [← lintegral_indicator hIoi]
          refine lintegral_congr_ae ?_
          filter_upwards [ae_Ioi_zero_lebesgueNNReal] with s hs
          simp [Set.indicator, hs]
    _ = ∫⁻ s in Set.Ioc (0 : ℝ≥0) t,
            ∫⁻ y, ENNReal.ofReal (killedDensity Q D s x y) ∂ρ ∂lebesgueNNReal +
          ∫⁻ s in Set.Ioi t,
            ∫⁻ y, ENNReal.ofReal (killedDensity Q D s x y) ∂ρ ∂lebesgueNNReal := by
          rw [← hunion, lintegral_union measurableSet_Ioi hdisj]

/-- The tail of the Green potential after time `t` agrees at every interior point when the
potentials agree almost everywhere on `D`. -/
private lemma killedTransitionENNReal_greenPotential_eq_of_ae_eq
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ] [SFinite ν]
    (he : greenPotential Q D μ =ᵐ[volume.restrict D] greenPotential Q D ν)
    {t : ℝ≥0} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t (greenPotential Q D μ) x =
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t (greenPotential Q D ν) x := by
  rw [killedTransitionENNReal_eq_lintegral hQ hD ht (measurable_greenPotential hQ hD μ) hx,
    killedTransitionENNReal_eq_lintegral hQ hD ht (measurable_greenPotential hQ hD ν) hx]
  refine lintegral_congr_ae ?_
  rw [← Measure.restrict_add_restrict_compl (μ := volume) hD.measurableSet, Filter.EventuallyEq, ae_add_measure_iff]
  constructor
  · filter_upwards [he] with z hz
    rw [hz]
  · filter_upwards [ae_restrict_mem hD.measurableSet.compl] with z hz
    rw [killedDensity_of_notMem_right x hz, ENNReal.ofReal_zero, zero_mul, zero_mul]

/-- Cancel the common finite tail at good interior points to get equality of the short-time
parts almost everywhere on `D`. -/
private lemma short_eq_of_ae_eq_greenPotential
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [SFinite μ] [SFinite ν]
    (he : greenPotential Q D μ =ᵐ[volume.restrict D] greenPotential Q D ν)
    (hf : ∀ᵐ x ∂volume.restrict D, greenPotential Q D μ x < ⊤)
    {t : ℝ≥0} (ht : 0 < t) :
    (fun x : EuclideanSpace ℝ (Fin d) => shortOccupation Q D t μ x)
      =ᵐ[volume.restrict D]
    (fun x : EuclideanSpace ℝ (Fin d) => shortOccupation Q D t ν x) := by
  filter_upwards [ae_restrict_mem hD.measurableSet, he, hf] with x hx hx_eq hx_fin
  have hsplit_mu := greenPotential_eq_short_add_tail hQ hD μ (t := t) hx
  have hsplit_nu := greenPotential_eq_short_add_tail hQ hD ν (t := t) hx
  have htail := killedTransitionENNReal_greenPotential_eq_of_ae_eq hQ hD he ht hx
  have htail_le : killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
      (greenPotential Q D μ) x ≤ greenPotential Q D μ x := by
    rw [hsplit_mu]
    exact le_add_self
  have htail_ne_top : killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
      (greenPotential Q D μ) x ≠ ⊤ :=
    ne_top_of_le_ne_top (ne_of_lt hx_fin) htail_le
  have hsum :
      shortOccupation Q D t μ x +
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
          (greenPotential Q D μ) x =
      shortOccupation Q D t ν x +
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t
          (greenPotential Q D μ) x := by
    rw [← hsplit_mu, hx_eq, hsplit_nu, ← htail]
  exact WithTop.add_right_cancel htail_ne_top hsum

/-- Outside `D`, the short-time integral of the killed density vanishes. -/
private lemma short_eq_of_notMem {t : ℝ≥0} {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ D) :
    shortOccupation Q D t μ x = shortOccupation Q D t ν x := by
  unfold shortOccupation
  have hzero (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
      (∫⁻ s in Set.Ioc 0 t,
        ∫⁻ y, ENNReal.ofReal (killedDensity Q D s x y) ∂ρ ∂lebesgueNNReal) = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun s => ?_)
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y => ?_)
    simp [killedDensity_of_notMem_left hx y]
  rw [hzero μ, hzero ν]

/-- For fixed positive time `s`, rewrite the density integral against `ρ` by the symmetrized
density and the test function `f`. -/
private lemma lintegral_G_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ρ]
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf : Measurable f)
    {t : ℝ≥0} {s : ℝ≥0} (hs : s ∈ Set.Ioc 0 t) :
    (∫⁻ y, (∫⁻ x, ENNReal.ofReal (killedDensity Q D s y x) * f x ∂volume) ∂ρ)
      = ∫⁻ x, (∫⁻ y, ENNReal.ofReal (killedDensity Q D s x y) ∂ρ) * f x ∂volume := by
  have hswap :
      (∫⁻ y, (∫⁻ x, ENNReal.ofReal (killedDensity Q D s y x) * f x ∂volume) ∂ρ)
        = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (killedDensity Q D s y x) * f x ∂ρ ∂volume := by
    exact lintegral_lintegral_swap (μ := ρ) (ν := volume)
      (measurable_killedDensity_mul_snd hQ hD s f hf).aemeasurable
  rw [hswap]
  have hf_meas : ∀ x : EuclideanSpace ℝ (Fin d),
      Measurable fun y : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal (killedDensity Q D s y x) :=
    fun x => (measurable_killedDensity_left hQ hD s x).ennreal_ofReal
  have h4 :
      (∫⁻ x, ∫⁻ y, ENNReal.ofReal (killedDensity Q D s y x) * f x ∂ρ ∂volume)
        = ∫⁻ x, (∫⁻ y, ENNReal.ofReal (killedDensity Q D s y x) ∂ρ) * f x ∂volume := by
    refine lintegral_congr fun x => ?_
    exact lintegral_mul_const (f x) (hf_meas x)
  rw [h4]
  refine lintegral_congr fun x => ?_
  congr 1
  refine lintegral_congr fun y => ?_
  rw [(Kallenberg.killedDensity_comm_and_continuousOn hQ hD hs.1).1 y x]

/-- Rewrite the occupation integral against `ρ` using the density expression for all times. -/
private lemma lintegral_transition_eq_G (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ρ] (hρ : ρ Dᶜ = 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf : Measurable f) {t : ℝ≥0} :
    (∫⁻ y, ∫⁻ s in Set.Ioc 0 t,
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y
        ∂lebesgueNNReal ∂ρ)
      = ∫⁻ s in Set.Ioc 0 t,
          ∫⁻ y, (∫⁻ x, ENNReal.ofReal (killedDensity Q D s y x) * f x ∂volume) ∂ρ
          ∂lebesgueNNReal := by
  have hIoc : MeasurableSet (Set.Ioc (0 : ℝ≥0) t) := measurableSet_Ioc (a := (0 : ℝ≥0)) (b := t)
  have hρ_ae : ∀ᵐ y ∂ρ, y ∈ D := by
    rw [ae_iff]
    change ρ Dᶜ = 0
    exact hρ
  let G : EuclideanSpace ℝ (Fin d) → ℝ≥0 → ℝ≥0∞ := fun y s =>
    ∫⁻ x, ENNReal.ofReal (killedDensity Q D s y x) * f x ∂volume
  have hbase : Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      ∫⁻ x, ENNReal.ofReal (killedDensity Q D p.1 p.2 x) * f x ∂volume :=
    measurable_lintegral_killedDensity_mul hQ hD f hf
  have hmap_swap : Measurable
      (Prod.swap : EuclideanSpace ℝ (Fin d) × ℝ≥0 → ℝ≥0 × EuclideanSpace ℝ (Fin d)) :=
    measurable_swap
  have hG_meas_comp : Measurable ((fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      ∫⁻ x, ENNReal.ofReal (killedDensity Q D p.1 p.2 x) * f x ∂volume) ∘
        fun q : EuclideanSpace ℝ (Fin d) × ℝ≥0 => (q.2, q.1)) :=
    hbase.comp hmap_swap
  have hG_meas : Measurable (Function.uncurry G) := hG_meas_comp
  have h1 :
      (∫⁻ y, ∫⁻ s in Set.Ioc 0 t,
          killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y
          ∂lebesgueNNReal ∂ρ)
        = ∫⁻ y, ∫⁻ s in Set.Ioc 0 t, G y s ∂lebesgueNNReal ∂ρ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hρ_ae] with y hy
    refine setLIntegral_congr_fun hIoc fun s hs => ?_
    exact killedTransitionENNReal_eq_lintegral hQ hD hs.1 hf hy
  rw [h1]
  exact lintegral_Ioc_swap (ρ := ρ) hG_meas

/-- Swap the time and space integrals in the short-time killed density expression. -/
private lemma lintegral_density_eq_shortOccupation (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ρ]
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf : Measurable f) {t : ℝ≥0} :
    (∫⁻ s in Set.Ioc 0 t,
        ∫⁻ x, (∫⁻ y, ENNReal.ofReal (killedDensity Q D s x y) ∂ρ) * f x ∂volume
        ∂lebesgueNNReal)
      = ∫⁻ x, shortOccupation Q D t ρ x * f x ∂volume := by
  have hmeas_sx : Measurable (Function.uncurry fun (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) =>
      (∫⁻ y, ENNReal.ofReal (killedDensity Q D s x y) ∂ρ) * f x) :=
    (measurable_lintegral_killedDensity_measure hQ hD ρ).mul (hf.comp measurable_snd)
  rw [lintegral_Ioc_lintegral_swap hmeas_sx]
  refine lintegral_congr fun x => ?_
  have hmeas_s : Measurable fun s : ℝ≥0 =>
      ∫⁻ y, ENNReal.ofReal (killedDensity Q D s x y) ∂ρ := by
    have hbase : Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
        ∫⁻ y, ENNReal.ofReal (killedDensity Q D p.1 p.2 y) ∂ρ :=
      measurable_lintegral_killedDensity_measure hQ hD ρ
    have hmap : Measurable fun s : ℝ≥0 => (s, x) :=
      measurable_id.prodMk (measurable_const (a := x))
    have hcomp : Measurable ((fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
        ∫⁻ y, ENNReal.ofReal (killedDensity Q D p.1 p.2 y) ∂ρ) ∘
          fun s : ℝ≥0 => (s, x)) :=
      hbase.comp hmap
    exact hcomp
  rw [lintegral_mul_const (f x) hmeas_s]
  rfl

/-- Rewrite the occupation integral against a measure on `D` as a space integral of the
short-time killed density against `f`. -/
private lemma lintegral_short_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ρ] (hρ : ρ Dᶜ = 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf : Measurable f) {t : ℝ≥0} :
    (∫⁻ y, ∫⁻ s in Set.Ioc 0 t,
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y
        ∂lebesgueNNReal ∂ρ) =
      ∫⁻ x, shortOccupation Q D t ρ x * f x ∂volume := by
  have hIoc : MeasurableSet (Set.Ioc (0 : ℝ≥0) t) := measurableSet_Ioc (a := (0 : ℝ≥0)) (b := t)
  rw [lintegral_transition_eq_G hQ hD ρ hρ f hf (t := t),
    ← lintegral_density_eq_shortOccupation hQ hD ρ f hf (t := t)]
  refine setLIntegral_congr_fun hIoc fun s hs => ?_
  exact lintegral_G_eq hQ hD ρ f hf hs

/-- The truncated occupation integrals of a measurable nonnegative function against two measures
supported on `D` agree when their Green potentials agree almost everywhere on `D` and are finite
there. -/
theorem ShortOccupation.equal (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [SigmaFinite μ] [SigmaFinite ν]
    (hm : μ Dᶜ = 0) (hn : ν Dᶜ = 0)
    (he : greenPotential Q D μ =ᵐ[volume.restrict D] greenPotential Q D ν)
    (hf : ∀ᵐ x ∂volume.restrict D, greenPotential Q D μ x < ⊤)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (hf' : Measurable f) {t : ℝ≥0} (ht : 0 < t) :
    (∫⁻ y, ∫⁻ s in Set.Ioc 0 t,
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y
        ∂lebesgueNNReal ∂μ) =
      ∫⁻ y, ∫⁻ s in Set.Ioc 0 t,
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s f y
        ∂lebesgueNNReal ∂ν := by
  have hshort_D :
      (fun x => shortOccupation Q D t μ x) =ᵐ[volume.restrict D]
        (fun x => shortOccupation Q D t ν x) :=
    short_eq_of_ae_eq_greenPotential hQ hD he hf ht
  have hshort_Dc : ∀ᵐ x ∂volume.restrict Dᶜ,
      shortOccupation Q D t μ x = shortOccupation Q D t ν x := by
    filter_upwards [ae_restrict_mem hD.measurableSet.compl] with x hx
    exact short_eq_of_notMem (D := D) (Q := Q) (t := t) (μ := μ) (ν := ν) hx
  have hshort_vol :
      (fun x => shortOccupation Q D t μ x) =ᵐ[volume] (fun x => shortOccupation Q D t ν x) := by
    have h := ae_add_measure_iff.2 ⟨hshort_D, hshort_Dc⟩
    rwa [Measure.restrict_add_restrict_compl (μ := volume) hD.measurableSet] at h
  rw [lintegral_short_eq hQ hD μ hm f hf' (t := t),
    lintegral_short_eq hQ hD ν hn f hf' (t := t)]
  refine lintegral_congr_ae ?_
  filter_upwards [hshort_vol] with x hx
  rw [hx]

end Kallenberg.Internal.PotentialTheory
