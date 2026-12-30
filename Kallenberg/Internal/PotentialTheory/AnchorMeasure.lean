/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.WindowCharge
public import Kallenberg.Internal.PotentialTheory.SmoothCharge
public import Kallenberg.Internal.PotentialTheory.ComponentHeat
import Kallenberg.Internal.PotentialTheory.BoundedGreenPotentials
import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Kallenberg.Internal.PotentialTheory.LastVisits
import Kallenberg.Internal.PotentialTheory.RandomEvaluation
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Auxiliary results: One reference measure for all components

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.EquilibriumMeasures`.

For a compact subset `K` of a Greenian open set `D`, one finite measure on the boundary of `K`
represents the quitting laws of all the initial measures `volume.restrict A`, for bounded measurable
`A ⊆ D`. The set `D` need not be connected: the reference potential, that of a bounded open
neighborhood of `K` in `D`, is positive on all the components that meet `K`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.PotentialTheory.AnchorMeasure

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D K : Set (EuclideanSpace ℝ (Fin d))}

/-- The quitting law under a finite initial measure is finite. -/
private lemma isFiniteMeasure_bind (hQ : IsBrownianFamily Q) (D K : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ρ] : IsFiniteMeasure (ρ.bind (quittingKernel Q D K)) := by
  have hM : IsMarkovKernel Q := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hL : IsFiniteKernel (quittingKernel Q D K) := by
    unfold quittingKernel
    split_ifs <;> infer_instance
  infer_instance

/-- The quitting law is carried by the boundary of `K`. -/
private lemma bind_compl_frontier (hD : IsOpen D) (hK : IsClosed K) (hKD : K ⊆ D) (ρ : Measure (EuclideanSpace ℝ (Fin d))) :
    ρ.bind (quittingKernel Q D K) (frontier K)ᶜ = 0 := by
  have hm : MeasurableSet (frontier K)ᶜ := isClosed_frontier.measurableSet.compl
  rw [Measure.bind_apply hm (Kernel.aemeasurable _)]
  refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
  rw [quittingKernel_apply Q hD hK x hm]
  convert measure_empty (μ := Q x)
  refine Set.eq_empty_of_forall_notMem fun ω hω ↦ ?_
  exact hω.2.2 (lastExitTime_lt_domainExitTime_and_mem_frontier hD hK hKD hω.1 hω.2.1).2.1

/-- The integral of a function bounded by a finite constant for a finite measure is finite. -/
private lemma lintegral_ne_top_of_le {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν] {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hf : ∀ᵐ y ∂ν, f y ≤ c) : ∫⁻ y, f y ∂ν ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hf)
  rw [lintegral_const]
  exact ENNReal.mul_ne_top hc (measure_ne_top ν _)

/-- The limit of the terminal windows started from `volume.restrict A`, with the test function `b`
times the potential of `volume.restrict B`. -/
private lemma tendsto_window (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) (hK : IsCompact K) (hKD : K ⊆ D)
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) (hAD : A ⊆ D)
    (hB : Bornology.IsBounded B) (b : EuclideanSpace ℝ (Fin d) →ᵇ ℝ≥0) :
    Tendsto (fun e ↦ ∫⁻ y, greenPotential Q D (volume.restrict A) y *
        ((greenPotential Q D (volume.restrict B) y * b y) * WindowCharge.rate Q D K e y)) (𝓝[>] 0)
      (𝓝 (∫⁻ y, b y ∂((volume.restrict A).bind (quittingKernel Q D K)).withDensity (greenPotential Q D (volume.restrict B)))) := by
  have hfin : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hA.measure_lt_top.ne
  have hw := measurable_greenPotential hQ hD (volume.restrict B)
  have hbm : Measurable fun y ↦ (b y : ℝ≥0∞) := measurable_coe_nnreal_ennreal.comp b.continuous.measurable
  obtain ⟨C, hC⟩ := exists_greenPotential_restrict_le hQ hD hG hB
  have hA0 : volume.restrict A Dᶜ = 0 := by
    rw [Measure.restrict_apply hD.measurableSet.compl]
    convert measure_empty (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    exact Set.eq_empty_of_forall_notMem fun x hx ↦ hx.1 (hAD hx.2)
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hbm]
  refine WindowCharge.tendsto_lintegral_rate hQ hD hK hKD (volume.restrict A) hA0 (hw.mul hbm) (M := C * nndist b 0) (fun y ↦ ?_) fun y hy ↦ ?_
  · rw [ENNReal.coe_mul]
    exact mul_le_mul' (hC y) (ENNReal.coe_le_coe.2 (BoundedContinuousFunction.NNReal.upper_bound b y))
  · have hyD : y ∈ D := hKD (hK.isClosed.frontier_subset hy)
    have h1 : ContinuousAt (greenPotential Q D (volume.restrict B)) y :=
      (SmoothCharge.smooth hQ hD hG hB).continuousAt (hD.mem_nhds hyD)
    have h2 : ContinuousAt (fun y ↦ (b y : ℝ≥0∞)) y := (ENNReal.continuous_coe.comp b.continuous).continuousAt
    exact ENNReal.Tendsto.mul h1 (Or.inr ENNReal.coe_ne_top) h2 (Or.inr (ne_top_of_le_ne_top ENNReal.coe_ne_top (hC y)))

/-- Exchange identity: for two bounded subsets `A` and `B` of `D`, the quitting law started from
`volume.restrict A`, weighted by the potential of `volume.restrict B`, is symmetric in `A` and `B`.
-/
private lemma exchange (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) (hK : IsCompact K) (hKD : K ⊆ D)
    {A B : Set (EuclideanSpace ℝ (Fin d))} (hA : Bornology.IsBounded A) (hAD : A ⊆ D)
    (hB : Bornology.IsBounded B) (hBD : B ⊆ D) :
    ((volume.restrict A).bind (quittingKernel Q D K)).withDensity (greenPotential Q D (volume.restrict B)) =
      ((volume.restrict B).bind (quittingKernel Q D K)).withDensity (greenPotential Q D (volume.restrict A)) := by
  have hfin : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.2 hA.measure_lt_top.ne
  have hL := isFiniteMeasure_bind hQ D K (volume.restrict A)
  obtain ⟨C, hC⟩ := exists_greenPotential_restrict_le hQ hD hG hB
  have hf : IsFiniteMeasure (((volume.restrict A).bind (quittingKernel Q D K)).withDensity (greenPotential Q D (volume.restrict B))) :=
    isFiniteMeasure_withDensity (lintegral_ne_top_of_le ENNReal.coe_ne_top (ae_of_all _ hC))
  refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun b ↦ ?_
  refine tendsto_nhds_unique (tendsto_window hQ hD hG hK hKD hA hAD hB b)
    ((tendsto_window hQ hD hG hK hKD hB hBD hA b).congr fun e ↦ lintegral_congr fun y ↦ ?_)
  ring

/-- For an open subset `N` of `D`, the Green potential of `volume.restrict N` is positive on `N`. -/
private lemma greenPotential_pos (hQ : IsBrownianFamily Q) (hD : IsOpen D) {N : Set (EuclideanSpace ℝ (Fin d))} (hN : IsOpen N)
    (hND : N ⊆ D) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ N) : 0 < greenPotential Q D (volume.restrict N) y := by
  have hm : Measurable (greenFunction Q D y) := (measurable_greenFunction hQ hD).comp measurable_prodMk_left
  have hU : IsOpen (connectedComponentIn D y ∩ N) := hD.connectedComponentIn.inter hN
  have hpos : 0 < volume (connectedComponentIn D y ∩ N) := hU.measure_pos volume ⟨y, mem_connectedComponentIn (hND hy), hy⟩
  unfold greenPotential
  rw [lintegral_pos_iff_support hm]
  refine hpos.trans_le ?_
  rw [← Measure.restrict_apply hD.connectedComponentIn.measurableSet]
  exact measure_mono fun z hz ↦ ((ComponentHeat.greenFunction_pos_iff_mem_connectedComponentIn hQ hD (hND hy) z).2 hz).ne'

/-- For a compact subset `K` of a Greenian open set `D`, connected or not, there is a finite measure
`μ` on the boundary of `K` such that, for every bounded measurable `A ⊆ D`, the quitting law under
the initial measure `volume.restrict A` has the density `greenPotential Q D (volume.restrict A)`
with respect to `μ`. -/
theorem anchor (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hG : IsGreenian Q D) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ μ : Measure (EuclideanSpace ℝ (Fin d)), IsFiniteMeasure μ ∧ μ (frontier K)ᶜ = 0 ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A → Bornology.IsBounded A → A ⊆ D →
        (volume.restrict A).bind (quittingKernel Q D K) = μ.withDensity (greenPotential Q D (volume.restrict A)) := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  -- the reference set, its potential `w` and its quitting law `L`
  let N : Set (EuclideanSpace ℝ (Fin d)) := D ∩ Metric.ball 0 R
  have hNo : IsOpen N := hD.inter Metric.isOpen_ball
  have hNb : Bornology.IsBounded N := Metric.isBounded_ball.subset Set.inter_subset_right
  have hND : N ⊆ D := Set.inter_subset_left
  have hKN : K ⊆ N := Set.subset_inter hKD hR
  let w := greenPotential Q D (volume.restrict N)
  let L := (volume.restrict N).bind (quittingKernel Q D K)
  have hw : Measurable w := measurable_greenPotential hQ hD _
  obtain ⟨C, hC⟩ := exists_greenPotential_restrict_le hQ hD hG hNb
  have hfin : IsFiniteMeasure (volume.restrict N) := isFiniteMeasure_restrict.2 hNb.measure_lt_top.ne
  have hL : IsFiniteMeasure L := isFiniteMeasure_bind hQ D K _
  -- the quitting laws are carried by `K`
  have hcar : ∀ ρ : Measure (EuclideanSpace ℝ (Fin d)), ∀ᵐ y ∂ρ.bind (quittingKernel Q D K), y ∈ K := fun ρ ↦ by
    have h : ∀ᵐ y ∂ρ.bind (quittingKernel Q D K), y ∈ frontier K := bind_compl_frontier hD hK.isClosed hKD ρ
    exact h.mono fun y hy ↦ hK.isClosed.frontier_subset hy
  -- a positive lower bound of `w` on `K`
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ≥0∞, c ≠ 0 ∧ ∀ y ∈ K, c ≤ w y := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_ne_zero, fun y hy ↦ hy.elim⟩
    · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne ((SmoothCharge.smooth hQ hD hG hNb).mono hKD)
      exact ⟨w z, (greenPotential_pos hQ hD hNo hND (hKN hz)).ne', fun y hy ↦ hmin hy⟩
  refine ⟨L.withDensity w⁻¹, ?_, ?_, fun A _hAm hA hAD ↦ ?_⟩
  · refine isFiniteMeasure_withDensity (lintegral_ne_top_of_le (ENNReal.inv_ne_top.2 hc0) ?_)
    filter_upwards [hcar (volume.restrict N)] with y hy
    exact ENNReal.inv_le_inv.2 (hc y hy)
  · exact withDensity_absolutelyContinuous L _ (bind_compl_frontier hD hK.isClosed hKD _)
  · have hwA : Measurable (greenPotential Q D (volume.restrict A)) := measurable_greenPotential hQ hD _
    rw [← withDensity_mul _ hw.inv hwA, mul_comm, withDensity_mul _ hwA hw.inv,
      ← exchange hQ hD hG hK hKD hA hAD hNb hND]
    refine (withDensity_inv_same hw ?_ (ae_of_all _ fun y ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hC y))).symm
    filter_upwards [hcar (volume.restrict A)] with y hy
    exact (greenPotential_pos hQ hD hNo hND (hKN hy)).ne'

end Kallenberg.Internal.PotentialTheory.AnchorMeasure
