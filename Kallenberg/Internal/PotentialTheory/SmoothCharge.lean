/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.GreenPotentialExcessivity
-- `import all` for the private `greenPotential_eq_lintegral_killedDensity`, `killedTransitionENNReal_greenPotential_eq_setLIntegral`
import all Kallenberg.Internal.PotentialTheory.GreenPotentialExcessivity
import Kallenberg.Internal.PotentialTheory.KilledDensitySymmetry
import Kallenberg.PotentialTheory.KilledDensity
import Kallenberg.Internal.JumpProcess.Points
import Mathlib.Data.Set.Insert

/-! # Auxiliary results: Bounded continuous reference potentials

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.EquilibriumMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.SmoothCharge

variable {d : ℕ}
  {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D : Set (EuclideanSpace ℝ (Fin d))}

/-- For bounded measurable data, the killed transition operator at a positive time is continuous
on the open set, with values in `[0, ∞]`. -/
theorem strong (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) {M : ℝ≥0}
    (hb : ∀ x, f x ≤ M) :
    ContinuousOn (killedTransitionENNReal Q
      (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) (domainExitTime D) t f) D := by
  have hT := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  let _ : IsMarkovKernel Q := hT.isMarkovKernel
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (f x).toReal
  have hg : Measurable g := ENNReal.measurable_toReal.comp hf
  have hg0 : ∀ x, 0 ≤ g x := fun _ ↦ ENNReal.toReal_nonneg
  have hgb : ∃ C : ℝ, ∀ x, g x ≤ C :=
    ⟨(M : ℝ), fun x ↦ by
      have h := ENNReal.toReal_mono ENNReal.coe_ne_top (hb x)
      simpa using h⟩
  have hgba : ∃ C : ℝ, ∀ x, |g x| ≤ C :=
    ⟨(M : ℝ), fun x ↦ by
      rw [abs_of_nonneg (hg0 x)]
      have h := ENNReal.toReal_mono ENNReal.coe_ne_top (hb x)
      simpa using h⟩
  have hfg : (fun y ↦ ENNReal.ofReal (g y)) = f := by
    funext y
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (hb y))
  have hcont := continuousOn_killedTransition hQ hD ht hg hgba
  have hcont_enn : ContinuousOn (fun x ↦ ENNReal.ofReal
      (killedTransition Q (fun t ω ↦ ω.1 t) (domainExitTime D) t g x)) D :=
    ENNReal.continuous_ofReal.comp_continuousOn hcont
  refine hcont_enn.congr ?_
  intro x _
  rw [← hfg]
  exact (ofReal_killedTransition_eq Q (fun s ↦ Internal.LocalTime.measurable_continuousPath_eval s)
    (domainExitTime D) t hg hg0 hgb x).symm

namespace SmoothCharge

/-- For `t > 0`, the killed density has integral at most one against the restriction of volume to
any set. -/
private lemma lintegral_killedDensity_restrict_le_one (hQ : IsBrownianFamily Q)
    {A : Set (EuclideanSpace ℝ (Fin d))} {t : ℝ≥0} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, ENNReal.ofReal (killedDensity Q D t x y) ∂(volume.restrict A) ≤ 1 := by
  calc
    ∫⁻ y, ENNReal.ofReal (killedDensity Q D t x y) ∂(volume.restrict A)
        = ∫⁻ y in A, ENNReal.ofReal (killedDensity Q D t x y) ∂volume := rfl
    _ ≤ ∫⁻ y, ENNReal.ofReal (killedDensity Q D t x y) ∂volume :=
          setLIntegral_le_lintegral A _
    _ ≤ 1 := lintegral_killedDensity_le_one hQ ht x

/-- For `x ∈ D` and `s : ℝ≥0`, the killed transition operator at time `s` squeezes the Green
potential between `v x - s` and `v x`. -/
private lemma greenPotential_sandwich (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {A : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D)
    (s : ℝ≥0) :
    let v := greenPotential Q D (volume.restrict A)
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s v x ≤ v x ∧
      v x ≤ (s : ℝ≥0∞) + killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
        (domainExitTime D) s v x := by
  intro v
  let h : ℝ≥0 → ℝ≥0∞ := fun t ↦
    ∫⁻ y, ENNReal.ofReal (killedDensity Q D t x y) ∂(volume.restrict A)
  have hG : v x = ∫⁻ t, h t ∂lebesgueNNReal :=
    greenPotential_eq_lintegral_killedDensity hQ hD (volume.restrict A) x
  have hT : killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s v x =
      ∫⁻ t in Set.Ioi s, h t ∂lebesgueNNReal :=
    killedTransitionENNReal_greenPotential_eq_setLIntegral hQ hD (volume.restrict A) s hx
  have hle : killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s v x ≤ v x := by
    rw [hT, hG]
    exact setLIntegral_le_lintegral (Set.Ioi s) h
  refine ⟨hle, ?_⟩
  have hae : ∀ᵐ t ∂lebesgueNNReal, h t ≤ 1 := by
    rw [ae_iff]
    refine measure_mono_null ?_ (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)
    intro t ht
    by_contra ht0
    apply ht
    have htpos : (0 : ℝ≥0) < t := pos_iff_ne_zero.mpr ht0
    exact lintegral_killedDensity_restrict_le_one hQ htpos x
  have hdiscard : ∫⁻ t in Set.Iic s, h t ∂lebesgueNNReal ≤ (s : ℝ≥0∞) := by
    calc
      ∫⁻ t in Set.Iic s, h t ∂lebesgueNNReal
          ≤ ∫⁻ t in Set.Iic s, (1 : ℝ≥0∞) ∂lebesgueNNReal :=
            lintegral_mono_ae (ae_restrict_of_ae hae)
      _ = (s : ℝ≥0∞) := by
            rw [setLIntegral_const, one_mul, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
  rw [hG, hT]
  calc
    ∫⁻ t, h t ∂lebesgueNNReal
        = ∫⁻ t in Set.Iic s, h t ∂lebesgueNNReal +
            ∫⁻ t in Set.Ioi s, h t ∂lebesgueNNReal := by
          rw [← lintegral_add_compl h measurableSet_Iic, Set.compl_Iic]
    _ ≤ (s : ℝ≥0∞) + ∫⁻ t in Set.Ioi s, h t ∂lebesgueNNReal :=
          add_le_add hdiscard le_rfl

end SmoothCharge

/-- For a Greenian open set `D` and a bounded set `A`, the Green potential
`G^D 1_A` is continuous on `D`. Only the measure `volume.restrict A` and the boundedness
of `A` enter the proof. -/
theorem smooth (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D)
    {A : Set (EuclideanSpace ℝ (Fin d))} (hb : Bornology.IsBounded A) :
    ContinuousOn (greenPotential Q D (volume.restrict A)) D := by
  let v : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := greenPotential Q D (volume.restrict A)
  obtain ⟨C, hC⟩ := exists_greenPotential_restrict_le hQ hD hG hb
  have hv_meas : Measurable v := measurable_greenPotential hQ hD (volume.restrict A)
  have hv_ne_top : ∀ x, v x ≠ ⊤ := fun x ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hC x)
  let vr : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (v x).toReal
  have hvr_cont : ContinuousOn vr D := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    let s : ℝ≥0 := ⟨ε / 6, by positivity⟩
    have hs_pos : 0 < s := by
      rw [← NNReal.coe_pos]
      change (0 : ℝ) < ε / 6
      positivity
    have hs_lt : (s : ℝ) < ε / 3 := by
      change ε / 6 < ε / 3
      linarith
    have hT_cont : ContinuousOn (fun z ↦ killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
        (domainExitTime D) s v z) D :=
      strong hQ hD hs_pos hv_meas hC
    have hT_ne_top : ∀ z ∈ D, killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
        (domainExitTime D) s v z ≠ ⊤ := by
      intro z hz
      exact ne_top_of_le_ne_top (hv_ne_top z)
        (SmoothCharge.greenPotential_sandwich hQ hD hz s).1
    have hws_cont : ContinuousOn (fun z ↦
        (killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s v z).toReal) D :=
      ENNReal.continuousOn_toReal.comp hT_cont hT_ne_top
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.continuousWithinAt_iff.mp (hws_cont x hx) (ε / 3) (by linarith)
    refine ⟨δ, hδ, fun y hy hdist ↦ ?_⟩
    have hbound : ∀ z ∈ D, |vr z -
        (killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s v z).toReal| ≤ (s : ℝ) := by
      intro z hz
      obtain ⟨hle, hge⟩ := SmoothCharge.greenPotential_sandwich hQ hD hz s
      have hTz_ne_top : killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v z ≠ ⊤ :=
        ne_top_of_le_ne_top (hv_ne_top z) hle
      have hsum_ne_top : (s : ℝ≥0∞) + killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v z ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hTz_ne_top⟩
      have htoReal := ENNReal.toReal_mono hsum_ne_top hge
      rw [ENNReal.toReal_add ENNReal.coe_ne_top hTz_ne_top,
        ENNReal.coe_toReal] at htoReal
      have habs : vr z - (killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v z).toReal ≤ (s : ℝ) := by
        change (v z).toReal - _ ≤ (s : ℝ)
        linarith
      have hnonneg : 0 ≤ vr z - (killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v z).toReal := by
        have h := ENNReal.toReal_mono (hv_ne_top z) hle
        change (v z).toReal - _ ≥ 0
        change _ ≤ (v z).toReal at h
        linarith
      rw [abs_of_nonneg hnonneg]
      exact habs
    have hy_b := hbound y hy
    have hx_b := hbound x hx
    have htri : |vr y - vr x| ≤ |vr y - (killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v y).toReal| + |(killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v y).toReal - (killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v x).toReal| + |(killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v x).toReal - vr x| := by
      have heq : vr y - vr x = (vr y - (killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v y).toReal) + ((killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v y).toReal - (killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v x).toReal) + ((killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v x).toReal - vr x) := by ring
      rw [heq]
      have h1 := abs_add_le (vr y - (killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v y).toReal) ((killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v y).toReal - (killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v x).toReal)
      have h2 := abs_add_le ((vr y - (killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v y).toReal) + ((killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v y).toReal - (killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v x).toReal)) ((killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v x).toReal - vr x)
      linarith
    have hmid := hball hy hdist
    rw [Real.dist_eq] at hmid
    rw [Real.dist_eq]
    have hlt : |vr y - vr x| < ε := by
      have hx_b' : |(killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
          (domainExitTime D) s v x).toReal - vr x| ≤ (s : ℝ) := by
        rw [abs_sub_comm]
        exact hx_b
      calc
        |vr y - vr x| ≤ |vr y - (killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
              (domainExitTime D) s v y).toReal| + |(killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
              (domainExitTime D) s v y).toReal - (killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
              (domainExitTime D) s v x).toReal| + |(killedTransitionENNReal Q (fun t ω ↦ ω.1 t)
              (domainExitTime D) s v x).toReal - vr x| := htri
        _ < (s : ℝ) + ε / 3 + (s : ℝ) := by linarith [hy_b, hx_b', hmid]
        _ < ε := by linarith
    exact hlt
  have hv_ofReal : ∀ x, v x = ENNReal.ofReal (vr x) := fun x ↦
    (ENNReal.ofReal_toReal (hv_ne_top x)).symm
  refine (ENNReal.continuous_ofReal.comp_continuousOn hvr_cont).congr ?_
  intro x _
  exact hv_ofReal x

end Kallenberg.Internal.PotentialTheory.SmoothCharge
