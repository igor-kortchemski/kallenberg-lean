/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathCompactness
public import Kallenberg.Internal.FunctionalConvergence.ContinuousProcessDistribution
-- `import all` for the private `isTightMeasureSet_range_map_of_tendstoInDistribution`, `tendsto_iSup_of_tendsto_limsup_nhdsGT`
import all Kallenberg.Internal.FunctionalConvergence.ContinuousProcessDistribution
public import Kallenberg.Internal.FunctionalConvergence.GridSeparation
public import Kallenberg.Internal.FunctionalConvergence.TightPaths
public import Kallenberg.Internal.FunctionalConvergence.WeakTests
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Order.LiminfLimsup

/-! # Auxiliary results: Finite-dimensional and modulus criterion

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathTightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Uniformity

namespace Kallenberg.Internal.FunctionalConvergence

section ConvergenceInDistribution

variable {Ω' S : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] [MetricSpace S] [SecondCountableTopology S]
  [MeasurableSpace S] [BorelSpace S] {Z : Ω' → CadlagMap ℝ≥0 S}

/-- [kallenberg2021], Theorem 23.9 (i) (Skorohod): for càdlàg processes `X n` with values in a
separable, complete metric space `S`, and a càdlàg limit `Z` that is almost surely continuous at
every time in a dense set `A`, convergence in distribution for the Skorohod topology is equivalent
to convergence of the finite-dimensional distributions at the times in `A` together with the uniform
vanishing of the truncated modified moduli in the limit. -/
theorem tendstoInDistribution_cadlagMap_iff [CompleteSpace S] {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → CadlagMap ℝ≥0 S} {A : Set ℝ≥0} (hA : Dense A)
    (hAZ : ∀ t ∈ A, ∀ᵐ ω ∂P', ContinuousAt (Z ω) t) (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P') :
    TendstoInDistribution X atTop Z P P' ↔
      TendstoInFiniteDimDistribution (fun n t ω ↦ X n ω t) atTop (fun t ω ↦ Z ω t) A P P' ∧
        ∀ t : ℝ≥0, 0 < t →
          Tendsto (fun h ↦ limsup (fun n ↦ ∫⁻ ω, min (modifiedModulus (X n ω) t h) 1 ∂P n) atTop) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · intro hconv
    let : TopologicalSpace.UpgradedIsCompletelyMetrizableSpace (CadlagMap ℝ≥0 S) :=
      TopologicalSpace.upgradeIsCompletelyMetrizable _
    refine ⟨?_, ?_⟩
    · intro k t ht
      let g : CadlagMap ℝ≥0 S → (Fin k → S) := fun x j ↦ x (t j)
      have hm : Measurable g := by
        exact measurable_pi_iff.2 fun j ↦ measurable_cadlagMap_eval (t j)
      have hc : ∀ᵐ ω ∂P', ContinuousAt g (Z ω) := by
        have hcoord : ∀ᵐ ω ∂P', ∀ j : Fin k, ContinuousAt (fun x : CadlagMap ℝ≥0 S ↦ x (t j)) (Z ω) := by
          rw [Filter.eventually_all]
          intro j
          exact (hAZ (t j) (ht j)).mono fun ω hω ↦ ContinuousLimits.eval hω
        filter_upwards [hcoord] with ω hω
        exact continuousAt_pi.2 hω
      have hpush := WeakTests.push hconv hm hc
      simpa [Function.comp_def, g] using hpush
    · intro t ht
      have htight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)) :=
        isTightMeasureSet_range_map_of_tendstoInDistribution hconv
      have hsup : Tendsto (fun h ↦ ⨆ n, ∫⁻ ω, min (modifiedModulus (X n ω) t h) 1 ∂P n) (𝓝[>] 0) (𝓝 0) :=
        ((isTightMeasureSet_cadlagMap_iff hA hX).mp htight).2 t ht
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup
        (fun _ ↦ zero_le) (fun h ↦ limsup_le_iSup)
  · rintro ⟨hFD, hmod⟩
    have htight_eval : ∀ t ∈ A, IsTightMeasureSet (Set.range fun n ↦ (P n).map fun ω ↦ X n ω t) := by
      intro t ht
      let g : (Fin 1 → S) → S := fun y ↦ y 0
      have hg : Continuous g := continuous_apply 0
      have hvec := hFD 1 (fun _ : Fin 1 ↦ t) (fun _ ↦ ht)
      have hscalar := hvec.continuous_comp hg
      have hscalar' : TendstoInDistribution (fun n ω ↦ X n ω t) atTop (fun ω ↦ Z ω t) P P' := by
        simpa [Function.comp_def, g] using hscalar
      exact isTightMeasureSet_range_map_of_tendstoInDistribution hscalar'
    have hmod_sup : ∀ t : ℝ≥0, 0 < t →
        Tendsto (fun h ↦ ⨆ n, ∫⁻ ω, min (modifiedModulus (X n ω) t h) 1 ∂P n) (𝓝[>] 0) (𝓝 0) := by
      intro t ht
      refine tendsto_iSup_of_tendsto_limsup_nhdsGT ?_ ?_ (hmod t ht)
      · intro n h k hhk
        exact lintegral_mono fun ω ↦ min_le_min (PartitionTransport.modifiedModulus_mono (X n ω) le_rfl hhk) le_rfl
      · intro n
        have hmeas : ∀ᶠ h in 𝓝[>] (0 : ℝ),
            AEMeasurable (fun ω ↦ min (modifiedModulus (X n ω) t h) 1) (P n) := by
          refine Eventually.of_forall fun h ↦ ?_
          exact (((measurable_modifiedModulus_and_modulusOfContinuityOn t h).1).comp_aemeasurable (hX n)).min
            aemeasurable_const
        have hbound : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ ω ∂P n, min (modifiedModulus (X n ω) t h) 1 ≤ 1 := by
          refine Eventually.of_forall fun h ↦ ae_of_all _ fun _ ↦ min_le_right _ _
        have hfin : ∫⁻ _ : Ω n, (1 : ℝ≥0∞) ∂P n ≠ ∞ := by simp
        have hlim : ∀ᵐ ω ∂P n,
            Tendsto (fun h : ℝ ↦ min (modifiedModulus (X n ω) t h) 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          refine ae_of_all _ fun ω ↦ ?_
          have hmin : Tendsto (fun x : ℝ≥0∞ ↦ min x 1) (𝓝 0) (𝓝 (0 : ℝ≥0∞)) := by
            have hcont : Continuous (fun x : ℝ≥0∞ ↦ min x 1) :=
              (continuous_id : Continuous fun x : ℝ≥0∞ ↦ x).min continuous_const
            simpa using hcont.tendsto (0 : ℝ≥0∞)
          exact hmin.comp (tendsto_modifiedModulus (X n ω) t)
        have hDCT := tendsto_lintegral_filter_of_dominated_convergence'
          (μ := P n) (l := 𝓝[>] (0 : ℝ))
          (F := fun h ω ↦ min (modifiedModulus (X n ω) t h) 1)
          (f := fun _ ↦ 0) (bound := fun _ ↦ (1 : ℝ≥0∞)) hmeas hbound hfin hlim
        simpa using hDCT
    have htight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)) :=
      (isTightMeasureSet_cadlagMap_iff (S := S) hA hX).mpr ⟨htight_eval, hmod_sup⟩
    exact GridSeparation.tendstoInDistribution_of_isTightMeasureSet_of_tendstoInFiniteDimDistribution hA hX hZ hFD htight

end ConvergenceInDistribution

end Kallenberg.Internal.FunctionalConvergence
