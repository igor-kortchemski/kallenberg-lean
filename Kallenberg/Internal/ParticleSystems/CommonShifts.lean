/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsScattering
public import Kallenberg.Internal.ParticleSystems.FlatCoordinates
public import Kallenberg.Internal.ParticleSystems.FlatShifts

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Bases

/-! # Auxiliary results: One event for all translations

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.FlatGeometry`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

section CommonShifts

variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]

omit [ProperSpace S] [BorelSpace S] in
/-- A boundedly finite measure on a metric space is locally finite. -/
private theorem isLocallyFiniteMeasure_of_isBoundedlyFinite {μ : Measure S}
    (hμ : μ.IsBoundedlyFinite) : IsLocallyFiniteMeasure μ :=
  ⟨fun x => ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x zero_lt_one,
    hμ.measure_lt_top_of_isBounded Metric.isBounded_closedBall⟩⟩

/-- A boundedly finite measure on a proper metric space is outer regular. -/
private theorem outerRegular_of_isBoundedlyFinite {μ : Measure S}
    (hμ : μ.IsBoundedlyFinite) : Measure.OuterRegular μ := by
  have : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_of_isBoundedlyFinite hμ
  have : Measure.Regular μ := inferInstance
  exact inferInstance

/-- The one-sided limit of a sequence of measure-preserving maps of a boundedly finite measure
is absolutely continuous with respect to that measure. -/
theorem CommonShifts.limit_map {μ : Measure S} (hμ : μ.IsBoundedlyFinite)
    {f : ℕ → S → S} {g : S → S} (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (he : ∀ n, μ.map (f n) = μ)
    (ht : ∀ᵐ s ∂μ, Tendsto (fun n ↦ f n s) atTop (𝓝 (g s))) : μ.map g ≤ μ := by
  have : Measure.OuterRegular μ := outerRegular_of_isBoundedlyFinite hμ
  have hopen : ∀ U : Set S, IsOpen U → μ.map g U ≤ μ U := by
    intro U hU
    let φ : S → ℝ≥0∞ := U.indicator fun _ => 1
    have hφ : Measurable φ :=
      (measurable_const : Measurable fun _ : S => (1 : ℝ≥0∞)).indicator hU.measurableSet
    have hlin : ∀ h : S → S, Measurable h → μ.map h U = ∫⁻ s, φ (h s) ∂μ := by
      intro h hh
      rw [← lintegral_map hφ hh]
      exact (lintegral_indicator_one hU.measurableSet).symm
    have hpt : ∀ᵐ s ∂μ, φ (g s) ≤ liminf (fun n => φ (f n s)) atTop := by
      filter_upwards [ht] with s hs
      by_cases hgs : g s ∈ U
      · have hev : ∀ᶠ n in atTop, f n s ∈ U := hs.eventually (hU.mem_nhds hgs)
        have hevφ : ∀ᶠ n in atTop, φ (f n s) = 1 := by
          filter_upwards [hev] with n hn
          simp [φ, Set.indicator_of_mem hn]
        have h1 : φ (g s) = 1 := by simp [φ, Set.indicator_of_mem hgs]
        rw [h1, liminf_congr hevφ, liminf_const]
      · have h0 : φ (g s) = 0 := by simp [φ, Set.indicator_of_notMem hgs]
        rw [h0]
        exact zero_le
    have hlim : liminf (fun n => ∫⁻ s, φ (f n s) ∂μ) atTop = μ U := by
      have heq : (fun n => ∫⁻ s, φ (f n s) ∂μ) = fun _ : ℕ => μ U := by
        funext n
        rw [← hlin (f n) (hf n), he n]
      rw [heq, liminf_const]
    calc μ.map g U
        = ∫⁻ s, φ (g s) ∂μ := hlin g hg
      _ ≤ ∫⁻ s, liminf (fun n => φ (f n s)) atTop ∂μ := lintegral_mono_ae hpt
      _ ≤ liminf (fun n => ∫⁻ s, φ (f n s) ∂μ) atTop :=
          lintegral_liminf_le fun n => hφ.comp (hf n)
      _ = μ U := hlim
  rw [Measure.le_iff']
  intro A
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨U, hAU, hUo, hU⟩ := A.exists_isOpen_lt_of_lt r hr
  exact ((measure_mono hAU).trans (hopen U hUo)).trans_lt hU

/-- Two almost surely boundedly finite random measures on a proper metric space that agree almost
surely on every bounded open set are almost surely equal. -/
theorem CommonShifts.ae_ext_open {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ ν : Ω → Measure S}
    (hμ : ∀ᵐ ω ∂P, (μ ω).IsBoundedlyFinite) (hν : ∀ᵐ ω ∂P, (ν ω).IsBoundedlyFinite)
    (h : ∀ U : Set S, IsOpen U → Bornology.IsBounded U → ∀ᵐ ω ∂P, μ ω U = ν ω U) :
    μ =ᵐ[P] ν := by
  classical
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis S
  let Ufun : Finset ℕ → Set S := fun t =>
    ⋃ n ∈ t, if Bornology.IsBounded (b n) then b n else ∅
  have hUfun_open : ∀ t : Finset ℕ, IsOpen (Ufun t) := by
    intro t
    exact isOpen_biUnion fun n _ => by
      split_ifs with hbnd
      · exact hb.isOpen ⟨n, rfl⟩
      · exact isOpen_empty
  have hUfun_bounded : ∀ t : Finset ℕ, Bornology.IsBounded (Ufun t) := by
    intro t
    rw [Bornology.isBounded_biUnion_finset]
    intro n _
    split_ifs with hbnd
    · exact hbnd
    · exact Bornology.isBounded_empty
  have heq_all : ∀ᵐ ω ∂P, ∀ t : Finset ℕ, μ ω (Ufun t) = ν ω (Ufun t) :=
    ae_all_iff.mpr fun t => h (Ufun t) (hUfun_open t) (hUfun_bounded t)
  filter_upwards [hμ, hν, heq_all] with ω hμω hνω hω
  have : Measure.OuterRegular (μ ω) := outerRegular_of_isBoundedlyFinite hμω
  have : Measure.OuterRegular (ν ω) := outerRegular_of_isBoundedlyFinite hνω
  apply Measure.OuterRegular.ext_isOpen
  intro U hU
  let s : ℕ → Set S := fun n =>
    if Bornology.IsBounded (b n) ∧ b n ⊆ U then b n else ∅
  have hs_sub : ∀ n, s n ⊆ U := by
    intro n
    by_cases hc : Bornology.IsBounded (b n) ∧ b n ⊆ U
    · simp [s, hc]
    · simp [s, hc]
  have hU_sub : U ⊆ ⋃ n, s n := by
    intro x hx
    have hOpen : IsOpen (U ∩ Metric.ball x 1) := hU.inter Metric.isOpen_ball
    have hxmem : x ∈ U ∩ Metric.ball x 1 := ⟨hx, Metric.mem_ball_self zero_lt_one⟩
    obtain ⟨V, hVrange, hxV, hVsub⟩ := (hb.isOpen_iff.mp hOpen) x hxmem
    obtain ⟨n, rfl⟩ := hVrange
    have hbn_sub : b n ⊆ U := hVsub.trans Set.inter_subset_left
    have hbn_bdd : Bornology.IsBounded (b n) :=
      Metric.isBounded_ball.subset (hVsub.trans Set.inter_subset_right)
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    simp [s, hbn_bdd, hbn_sub, hxV]
  have hs_union : ⋃ n, s n = U := Set.Subset.antisymm (Set.iUnion_subset hs_sub) hU_sub
  have hmem_s : ∀ (i : ℕ) (x : S),
      x ∈ s i ↔ (Bornology.IsBounded (b i) ∧ b i ⊆ U) ∧ x ∈ b i := by
    intro i x
    by_cases hc : Bornology.IsBounded (b i) ∧ b i ⊆ U
    · simp [s, hc]
    · simp [s, hc]
  have hmem_Ufun : ∀ (i : ℕ) (x : S),
      x ∈ (if Bornology.IsBounded (b i) then b i else ∅) ↔
        Bornology.IsBounded (b i) ∧ x ∈ b i := by
    intro i x
    by_cases hc : Bornology.IsBounded (b i)
    · simp [hc]
    · simp [hc]
  have hacc : ∀ n : ℕ,
      Set.accumulate s n =
        Ufun ((Finset.range (n + 1)).filter (fun i => Bornology.IsBounded (b i) ∧ b i ⊆ U)) := by
    intro n
    ext x
    rw [Set.accumulate_eq_biInter_lt]
    simp only [Set.mem_iUnion, Ufun, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      exists_prop]
    constructor
    · rintro ⟨i, hi_le, hi_mem⟩
      rw [hmem_s] at hi_mem
      exact ⟨i, ⟨hi_le, hi_mem.1⟩, (hmem_Ufun i x).mpr ⟨hi_mem.1.1, hi_mem.2⟩⟩
    · rintro ⟨i, ⟨hi_le, hiP⟩, hi_mem⟩
      exact ⟨i, hi_le, (hmem_s i x).mpr ⟨hiP, ((hmem_Ufun i x).mp hi_mem).2⟩⟩
  calc μ ω U
      = μ ω (⋃ n, s n) := by rw [hs_union]
    _ = ⨆ n, μ ω (Set.accumulate s n) := measure_iUnion_eq_iSup_accumulate
    _ = ⨆ n, ν ω (Set.accumulate s n) := by
        apply iSup_congr
        intro n
        rw [hacc n, hω]
    _ = ν ω (⋃ n, s n) := (measure_iUnion_eq_iSup_accumulate).symm
    _ = ν ω U := by rw [hs_union]

end CommonShifts

open AffineSubspace Submodule

section FlatTargets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

/-- If a boundedly finite measure on the space of flats is invariant under a dense sequence of
shifts, then its pushforward under any shift is bounded above by the measure. -/
private theorem map_vadd_le_of_dense {d : ℕ → E} (hd : DenseRange d)
    {μ : Measure (Flat E k)} (hμ : μ.IsBoundedlyFinite)
    (hinv : ∀ n, μ.map (d n +ᵥ ·) = μ) (z : E) : μ.map (z +ᵥ ·) ≤ μ := by
  have hproper : ProperSpace (Flat E k) :=
    (properSpace_and_standardBorelSpace_flat (E := E) (k := k)).1
  have hchoose : ∀ n : ℕ, ∃ m : ℕ, dist z (d m) < 1 / ((n : ℝ) + 1) := fun n =>
    hd.exists_dist_lt z (by positivity)
  let y : ℕ → E := fun n => d (Classical.choose (hchoose n))
  have hy_close : ∀ n, dist (y n) z < 1 / ((n : ℝ) + 1) := fun n => by
    simpa [y, dist_comm] using Classical.choose_spec (hchoose n)
  have hy_tendsto : Tendsto y atTop (𝓝 z) := by
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hy_close n).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hvadd_cont : ∀ w : E, Continuous (fun a : Flat E k => w +ᵥ a) := fun w =>
    (vadd_flat_spec (E := E) (k := k)).2.comp (continuous_const.prodMk continuous_id)
  have hf : ∀ n, Measurable (fun a : Flat E k => y n +ᵥ a) :=
    fun n => (hvadd_cont (y n)).measurable
  have hg : Measurable (fun a : Flat E k => z +ᵥ a) := (hvadd_cont z).measurable
  have he : ∀ n, μ.map (fun a : Flat E k => y n +ᵥ a) = μ := by
    intro n
    exact hinv (Classical.choose (hchoose n))
  have ht : ∀ᵐ a ∂μ, Tendsto (fun n : ℕ => y n +ᵥ a) atTop (𝓝 (z +ᵥ a)) := by
    refine Filter.Eventually.of_forall fun a => ?_
    have hpair : Tendsto (fun n : ℕ => (y n, a)) atTop (𝓝 (z, a)) := by
      simpa only [nhds_prod_eq] using hy_tendsto.prodMk tendsto_const_nhds
    exact ((vadd_flat_spec (E := E) (k := k)).2.tendsto (z, a)).comp hpair
  exact CommonShifts.limit_map hμ hf hg he ht

/-- [kallenberg2021], before Theorem 30.17: for a random measure on the space of flats, invariance
under each shift outside a null event that depends on the shift is the same as invariance under all
shifts outside one null event. Theorems 30.17 and 30.18 are stated in the second form. -/
theorem forall_ae_map_vadd_eq_iff_ae_forall {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {η : Ω → Measure (Flat E k)} (hη : IsRandomMeasure η P) :
    (∀ x : E, ∀ᵐ ω ∂P, (η ω).map (x +ᵥ ·) = η ω) ↔
      ∀ᵐ ω ∂P, ∀ x : E, (η ω).map (x +ᵥ ·) = η ω := by
  constructor
  · intro h
    have hd : DenseRange (TopologicalSpace.denseSeq E) := TopologicalSpace.denseRange_denseSeq E
    have hae_dense : ∀ᵐ ω ∂P,
        ∀ n : ℕ, (η ω).map ((TopologicalSpace.denseSeq E n) +ᵥ ·) = η ω :=
      ae_all_iff.mpr fun n => h (TopologicalSpace.denseSeq E n)
    filter_upwards [hη.ae_isBoundedlyFinite, hae_dense] with ω hω_bdd hω_dense
    intro x
    have hvadd_meas : ∀ w : E, Measurable (fun a : Flat E k => w +ᵥ a) := fun w =>
      (((vadd_flat_spec (E := E) (k := k)).2.comp
        (continuous_const.prodMk continuous_id))).measurable
    have hle_x : (η ω).map (x +ᵥ ·) ≤ η ω :=
      map_vadd_le_of_dense hd hω_bdd hω_dense x
    have hle_neg : (η ω).map ((-x) +ᵥ ·) ≤ η ω :=
      map_vadd_le_of_dense hd hω_bdd hω_dense (-x)
    have hpush : ((η ω).map ((-x) +ᵥ ·)).map (x +ᵥ ·) ≤ (η ω).map (x +ᵥ ·) :=
      Measure.map_mono hle_neg (hvadd_meas x)
    have hleft : ((η ω).map ((-x) +ᵥ ·)).map (x +ᵥ ·) = η ω := by
      rw [Measure.map_map (hvadd_meas x) (hvadd_meas (-x))]
      have hcomp : (fun a : Flat E k => x +ᵥ a) ∘ (fun a : Flat E k => (-x) +ᵥ a) = id := by
        funext a
        simp [← add_vadd]
      rw [hcomp, Measure.map_id]
    rw [hleft] at hpush
    exact le_antisymm hle_x hpush
  · intro h x
    filter_upwards [h] with ω hω
    exact hω x

end FlatTargets

end Kallenberg.Internal.ParticleSystems
