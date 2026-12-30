/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.Internal.ParticleSystems.SingleHits
public import Kallenberg.Internal.ParticleSystems.RowVariation
import Kallenberg.Internal.PointProcesses.FixedSiteLaw
import Kallenberg.Internal.PointProcesses.FinitePoissonModel
import Kallenberg.Internal.PointProcesses.PoissonLaw
import Kallenberg.Internal.VagueConvergence.PoissonTotalVariation
import Kallenberg.Internal.Measure.TotalVariation

/-! # Auxiliary results: Mean and multiplicity criterion on each window

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PoissonSuperpositions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

private lemma pointMeasure_apply_le_hit_add {S : Type*} [MeasurableSpace S] [Bornology S]
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) {μ : Measure S}
    (hμ : μ.IsPointMeasure) :
    μ B ≤ SingleHits.hit B μ Set.univ + (if 1 < μ B then μ B else 0) := by
  obtain ⟨n, hn⟩ := hμ B hB hBb
  by_cases h1 : μ B = 1
  · simp [SingleHits.hit, h1]
  · by_cases hgt : 1 < μ B
    · simp [SingleHits.hit, h1, hgt]
    · have h0 : μ B = 0 := by
        have hn1 : n ≠ 1 := by
          intro h
          apply h1
          rw [hn, h]
          simp
        have hngt : ¬ 1 < n := by
          intro h
          apply hgt
          rw [hn]
          exact_mod_cast h
        have hn0 : n = 0 := by omega
        rw [hn, hn0]
        simp
      simp [h0]

private lemma lintegral_apply_le_bind_hit_add {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    [Bornology S] {P : Measure Ω} {B : Set S} {X : Ω → Measure S}
    (hx : IsPointProcess X P) (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    ∫⁻ ω, X ω B ∂P ≤
      (P.bind (SingleHits.hit B ∘ X)) Set.univ +
        ∫⁻ ω in {ω | 1 < X ω B}, X ω B ∂P := by
  have hmeas_hit_univ : Measurable fun ω ↦ SingleHits.hit B (X ω) Set.univ :=
    (Measure.measurable_coe MeasurableSet.univ).comp
      ((SingleHits.measurable_hit hB).comp hx.measurable)
  have hmeas_set : MeasurableSet {ω | 1 < X ω B} :=
    ((Measure.measurable_coe hB).comp hx.measurable) (measurableSet_Ioi)
  have hpoint : ∀ᵐ ω ∂P, X ω B ≤
      SingleHits.hit B (X ω) Set.univ + {ω' | 1 < X ω' B}.indicator (fun ω' ↦ X ω' B) ω := by
    filter_upwards [hx.ae_isPointMeasure] with ω hω
    simpa [Set.indicator] using pointMeasure_apply_le_hit_add hB hBb hω
  calc ∫⁻ ω, X ω B ∂P
      ≤ ∫⁻ ω, (SingleHits.hit B (X ω) Set.univ +
          {ω' | 1 < X ω' B}.indicator (fun ω' ↦ X ω' B) ω) ∂P :=
        lintegral_mono_ae hpoint
    _ = ∫⁻ ω, SingleHits.hit B (X ω) Set.univ ∂P +
          ∫⁻ ω, {ω' | 1 < X ω' B}.indicator (fun ω' ↦ X ω' B) ω ∂P :=
        lintegral_add_left hmeas_hit_univ _
    _ = (P.bind (SingleHits.hit B ∘ X)) Set.univ +
          ∫⁻ ω in {ω | 1 < X ω B}, X ω B ∂P := by
        rw [lintegral_indicator hmeas_set]
        congr 1
        rw [Measure.bind_apply MeasurableSet.univ
          ((SingleHits.measurable_hit hB).comp hx.measurable).aemeasurable]
        rfl

private lemma sum_bind_hit_le {S Ω : Type*} [MeasurableSpace S] [Bornology S] [MeasurableSpace Ω]
    {P : Measure Ω} {B : Set S} (hB : MeasurableSet B) {J : Type*} {X : J → Ω → Measure S}
    (hX : ∀ j, IsPointProcess (X j) P) :
    (Measure.sum fun j ↦ P.bind (SingleHits.hit B ∘ X j)) ≤
      (Measure.sum fun j ↦ P.bind (X j)).restrict B := by
  rw [Measure.restrict_sum _ hB]
  refine Measure.le_iff.2 fun A hA ↦ ?_
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  refine ENNReal.tsum_le_tsum fun j ↦ ?_
  have hhitA : AEMeasurable (SingleHits.hit B ∘ X j) P :=
    ((SingleHits.measurable_hit hB).comp (hX j).measurable).aemeasurable
  have hXA : AEMeasurable (fun ω ↦ (X j ω).restrict B) P :=
    ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB).comp (hX j).measurable).aemeasurable
  have hrestrict : (P.bind (X j)).restrict B =
      P.bind fun ω ↦ (X j ω).restrict B :=
    Kallenberg.Internal.PointProcesses.restrict_bind_eq_bind_restrict (hX j).measurable hB
  rw [hrestrict]
  calc (P.bind (SingleHits.hit B ∘ X j)) A
      = ∫⁻ ω, (SingleHits.hit B ∘ X j) ω A ∂P := Measure.bind_apply hA hhitA
    _ ≤ ∫⁻ ω, (X j ω).restrict B A ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        change (if (X j ω) B = 1 then (X j ω).restrict B else 0) A ≤ ((X j ω).restrict B) A
        split_ifs with h
        · exact le_rfl
        · exact zero_le
    _ = (P.bind fun ω ↦ (X j ω).restrict B) A := (Measure.bind_apply hA hXA).symm

private lemma sum_bind_hit_univ_le {S Ω : Type*} [MeasurableSpace S] [Bornology S] [MeasurableSpace Ω]
    {P : Measure Ω} {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    {J : Type*} {X : J → Ω → Measure S} (hX : ∀ j, IsPointProcess (X j) P) :
    ((Measure.sum fun j ↦ P.bind (X j)).restrict B) Set.univ ≤
      (Measure.sum fun j ↦ P.bind (SingleHits.hit B ∘ X j)) Set.univ +
        ∑' j, ∫⁻ ω in {ω | 1 < X j ω B}, X j ω B ∂P := by
  rw [Measure.restrict_sum _ hB]
  have hH (j : J) : (P.bind (X j)).restrict B = P.bind fun ω ↦ (X j ω).restrict B :=
    Kallenberg.Internal.PointProcesses.restrict_bind_eq_bind_restrict (hX j).measurable hB
  simp_rw [hH]
  rw [Measure.sum_apply _ MeasurableSet.univ, Measure.sum_apply _ MeasurableSet.univ]
  calc ∑' j, (P.bind fun ω ↦ (X j ω).restrict B) Set.univ
      ≤ ∑' j, ((P.bind (SingleHits.hit B ∘ X j)) Set.univ +
          ∫⁻ ω in {ω | 1 < X j ω B}, X j ω B ∂P) := by
        refine ENNReal.tsum_le_tsum fun j ↦ ?_
        have hXA : AEMeasurable (fun ω ↦ (X j ω).restrict B) P :=
          ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB).comp
            (hX j).measurable).aemeasurable
        have hrestrict_univ :
            (P.bind fun ω ↦ (X j ω).restrict B) Set.univ =
              ∫⁻ ω, X j ω B ∂P := by
          rw [Measure.bind_apply MeasurableSet.univ hXA]
          refine lintegral_congr fun ω ↦ ?_
          rw [Measure.restrict_apply_univ]
        rw [hrestrict_univ]
        exact lintegral_apply_le_bind_hit_add (hX j) hB hBb
    _ = (∑' j, (P.bind (SingleHits.hit B ∘ X j)) Set.univ) +
          ∑' j, ∫⁻ ω in {ω | 1 < X j ω B}, X j ω B ∂P := ENNReal.tsum_add
    _ = _ := rfl

private lemma tsum_prob_lt_le {S Ω : Type*} [MeasurableSpace S] [Bornology S] [MeasurableSpace Ω]
    {P : Measure Ω} {B : Set S} (hB : MeasurableSet B) {J : Type*} {X : J → Ω → Measure S}
    (hX : ∀ j, IsPointProcess (X j) P) :
    (∑' j, P {ω | 1 < X j ω B}) ≤ ∑' j, ∫⁻ ω in {ω | 1 < X j ω B}, X j ω B ∂P := by
  refine ENNReal.tsum_le_tsum fun j ↦ ?_
  have hmeas_set : MeasurableSet {ω | 1 < X j ω B} :=
    ((Measure.measurable_coe hB).comp (hX j).measurable) (measurableSet_Ioi)
  have hmeas_X : Measurable fun ω ↦ X j ω B := (Measure.measurable_coe hB).comp (hX j).measurable
  calc P {ω | 1 < X j ω B}
      = ∫⁻ ω in {ω | 1 < X j ω B}, (1 : ℝ≥0∞) ∂P := by
        rw [← lintegral_indicator_one hmeas_set, lintegral_indicator hmeas_set]
        simp
    _ ≤ ∫⁻ ω in {ω | 1 < X j ω B}, X j ω B ∂P :=
        setLIntegral_mono hmeas_X fun ω hω ↦ le_of_lt hω

/-- Two Poisson processes with finite intensities have laws at total variation distance at most
twice the total variation distance of their intensities. No bornology is needed on the state space.
-/
theorem LocalMeans.etvDist_map_le_of_isPoissonProcess {S Ω Ω' : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {X : Ω → Measure S} {Y : Ω' → Measure S}
    {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hX : IsPoissonProcess X μ P) (hY : IsPoissonProcess Y ν P') :
    etvDist (P.map X) (P'.map Y) ≤ 2 * etvDist μ ν := by
  let bS : Bornology S := { cobounded := ⊥, le_cofinite := bot_le }
  have hbd (B : Set S) : @Bornology.IsBounded S bS B := by
    change Bᶜ ∈ (⊥ : Filter S)
    exact mem_bot
  let : Bornology S := bS
  let lS : LocalizedSpace S := ⟨fun _ ↦ Set.univ, monotone_const, fun _ ↦ MeasurableSet.univ,
    fun _ ↦ hbd _, fun _ _ ↦ ⟨0, Set.subset_univ _⟩⟩
  let : LocalizedSpace S := lS
  have : μ.IsBoundedlyFinite := ⟨fun B _ ↦ measure_lt_top μ B⟩
  have : ν.IsBoundedlyFinite := ⟨fun B _ ↦ measure_lt_top ν B⟩
  rw [Kallenberg.Internal.VagueConvergence.map_eq_poissonKernel_of_isPoissonProcess hX,
    Kallenberg.Internal.VagueConvergence.map_eq_poissonKernel_of_isPoissonProcess hY]
  exact Kallenberg.Internal.VagueConvergence.etvDist_poissonKernel_le μ ν

/-- [kallenberg2021], Theorem 30.3: local total-variation convergence in law of the row sums of a
null array of point processes to a Poisson process, under the mean convergence and multiplicity
conditions. -/
theorem tendstoInLawLocalTotalVariation_sum_of_isPoissonProcess {S Ω : Type*} [MeasurableSpace S] [Bornology S]
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : ℕ → Type*} [∀ n, Countable (ι n)] {ξ : (n : ℕ) → ι n → Ω → Measure S}
    (hnull : IsNullRandomMeasureArray ξ P)
    (hξ : ∀ n j, IsPointProcess (ξ n j) P) {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {lam : Measure S} {η : Ω' → Measure S} (hη : IsPoissonProcess η lam P')
    (hmean : Measure.TendstoLocallyInTotalVariation (fun n ↦ Measure.sum fun j ↦ P.bind (ξ n j)) atTop lam)
    (hmult : ∀ B, MeasurableSet B → Bornology.IsBounded B →
      Tendsto (fun n ↦ ∑' j, ∫⁻ ω in {ω | 1 < ξ n j ω B}, ξ n j ω B ∂P) atTop (𝓝 0)) :
    TendstoInLawLocalTotalVariation (fun n ω ↦ Measure.sum fun j ↦ ξ n j ω) atTop η (fun _ ↦ P) P' := by
  intro B hB hBb
  unfold TendstoInLawTotalVariation
  let H : ℕ → Measure S := fun n ↦ (Measure.sum fun j ↦ P.bind (ξ n j)).restrict B
  let L : ℕ → Measure S := fun n ↦ Measure.sum fun j ↦ P.bind (SingleHits.hit B ∘ ξ n j)
  let M : ℕ → ℝ≥0∞ := fun n ↦ ∑' j, ∫⁻ ω in {ω | 1 < ξ n j ω B}, ξ n j ω B ∂P
  let E : ℕ → ℝ≥0∞ := fun n ↦ ∑' j, P {ω | 1 < ξ n j ω B}
  let e : ℕ → ℝ≥0∞ := fun n ↦ ⨆ j, ∫⁻ ω, min (ξ n j ω B) 1 ∂P
  let lamB : Measure S := lam.restrict B
  have hmeanB : Tendsto (fun n ↦ etvDist (H n) lamB) atTop (𝓝 0) := hmean B hB hBb
  have hfin_ev : ∀ᶠ n in atTop, etvDist (H n) lamB < ∞ :=
    hmeanB.eventually (Iio_mem_nhds (by simp : (0 : ℝ≥0∞) < ∞))
  have hlamB_fin : IsFiniteMeasure lamB := by
    obtain ⟨n, hn⟩ := hfin_ev.exists
    exact (etvDist_lt_top_iff.mp hn).2
  have hH_fin_ev : ∀ᶠ n in atTop, IsFiniteMeasure (H n) :=
    hfin_ev.mono fun n hn ↦ (etvDist_lt_top_iff.mp hn).1
  have hdist_le_one : ∀ᶠ n in atTop, etvDist (H n) lamB ≤ 1 :=
    (hmeanB.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))).mono fun n hn ↦ le_of_lt hn
  have hH_bdd : ∀ᶠ n in atTop, H n Set.univ ≤ lamB Set.univ + 1 := by
    filter_upwards [hH_fin_ev, hdist_le_one] with n hHn hdist
    calc H n Set.univ ≤ lamB Set.univ + etvDist (H n) lamB :=
          Kallenberg.Internal.Measure.apply_le_add_etvDist MeasurableSet.univ
      _ ≤ lamB Set.univ + 1 := by gcongr
  have hL_le_H : ∀ n, L n ≤ H n := fun n ↦ sum_bind_hit_le hB (fun j ↦ hξ n j)
  have hL_fin_ev : ∀ᶠ n in atTop, IsFiniteMeasure (L n) :=
    hH_fin_ev.mono fun n hHn ↦
      ⟨((Measure.le_iff'.1 (hL_le_H n)) Set.univ).trans_lt hHn.measure_univ_lt_top⟩
  have hLH_dist_ev : ∀ᶠ n in atTop, etvDist (L n) (H n) ≤ M n := by
    filter_upwards [hL_fin_ev, hH_fin_ev] with n hLn hHn
    calc etvDist (L n) (H n) = H n Set.univ - L n Set.univ := etvDist_of_le (hL_le_H n)
      _ ≤ M n := tsub_le_iff_left.2 (sum_bind_hit_univ_le hB hBb (fun j ↦ hξ n j))
  have hE_le_M : ∀ n, E n ≤ M n := fun n ↦ tsum_prob_lt_le hB (fun j ↦ hξ n j)
  have hE_tendsto : Tendsto E atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hmult B hB hBb)
      (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall hE_le_M)
  have he_tendsto : Tendsto e atTop (𝓝 0) := hnull.tendsto_iSup_lintegral B hB hBb
  have hlamB_top : lamB Set.univ ≠ ∞ := (measure_lt_top lamB Set.univ).ne
  have he_mul_tendsto : Tendsto (fun n ↦ e n * (lamB Set.univ + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ e n * (lamB Set.univ + 1)) atTop
        (𝓝 (0 * (lamB Set.univ + 1))) :=
      ENNReal.Tendsto.mul_const he_tendsto (Or.inr (by simp [hlamB_top]))
    simpa using h1
  let g : ℕ → ℝ≥0∞ := fun n ↦
    2 * E n + 2 * (e n * (lamB Set.univ + 1)) + 2 * (M n + etvDist (H n) lamB)
  have hg_tendsto : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 2 * E n) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := 2) hE_tendsto (Or.inr ENNReal.ofNat_ne_top)
    have h2 : Tendsto (fun n ↦ 2 * (e n * (lamB Set.univ + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := 2) he_mul_tendsto (Or.inr ENNReal.ofNat_ne_top)
    have h3 : Tendsto (fun n ↦ 2 * (M n + etvDist (H n) lamB)) atTop (𝓝 0) := by
      have hadd : Tendsto (fun n ↦ M n + etvDist (H n) lamB) atTop (𝓝 (0 + 0)) :=
        (hmult B hB hBb).add hmeanB
      simpa using ENNReal.Tendsto.const_mul (a := 2) hadd (Or.inr ENNReal.ofNat_ne_top)
    simpa [g] using (h1.add h2).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg_tendsto
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hH_fin_ev, hL_fin_ev, hH_bdd, hLH_dist_ev] with n hHn hLn hHbdd hLH_dist
  have hP_finP : IsProbabilityMeasure (Kallenberg.Internal.PointProcesses.FiniteModel.finP (L n)) :=
    Kallenberg.Internal.PointProcesses.FiniteModel.isProbabilityMeasure_finP (L n)
  have hfin_pois : IsPoissonProcess (Kallenberg.Internal.PointProcesses.FiniteModel.finEta (S := S)) (L n)
      (Kallenberg.Internal.PointProcesses.FiniteModel.finP (L n)) :=
    Kallenberg.Internal.PointProcesses.FiniteModel.finite_isPoissonProcess (L n)
  have hwin := RowVariation.window (P := P) (Q := Kallenberg.Internal.PointProcesses.FiniteModel.finP (L n))
    (X := ξ n) (hx := fun j ↦ hξ n j) (hi := hnull.iIndepFun_row n) (hm := hB) (hb := hBb)
    (lam := L n) (he := rfl) (hy := hfin_pois) (e := e n)
    (he' := fun j ↦ (SingleHits.chance (hξ n j) hB).2.trans
      (le_iSup (fun j ↦ ∫⁻ ω, min (ξ n j ω B) 1 ∂P) j))
  have hwin' : etvDist (P.map fun ω ↦ (Measure.sum fun j ↦ ξ n j ω).restrict B)
      ((Kallenberg.Internal.PointProcesses.FiniteModel.finP (L n)).map Kallenberg.Internal.PointProcesses.FiniteModel.finEta) ≤
      2 * E n + 2 * (e n * (lamB Set.univ + 1)) := by
    refine hwin.trans ?_
    gcongr
    exact (Measure.le_iff'.1 (hL_le_H n) Set.univ).trans hHbdd
  have hcomp : etvDist ((Kallenberg.Internal.PointProcesses.FiniteModel.finP (L n)).map Kallenberg.Internal.PointProcesses.FiniteModel.finEta)
      (P'.map fun ω ↦ (η ω).restrict B) ≤ 2 * etvDist (L n) lamB :=
    LocalMeans.etvDist_map_le_of_isPoissonProcess hfin_pois
      (Kallenberg.Internal.PointProcesses.isPoissonProcess_restrict hη hB)
  have hcomp2 : etvDist (L n) lamB ≤ M n + etvDist (H n) lamB :=
    (etvDist_triangle (L n) (H n) lamB).trans (add_le_add_left hLH_dist _)
  calc etvDist (P.map fun ω ↦ (Measure.sum fun j ↦ ξ n j ω).restrict B)
          (P'.map fun ω ↦ (η ω).restrict B)
      ≤ etvDist (P.map fun ω ↦ (Measure.sum fun j ↦ ξ n j ω).restrict B)
          ((Kallenberg.Internal.PointProcesses.FiniteModel.finP (L n)).map Kallenberg.Internal.PointProcesses.FiniteModel.finEta) +
        etvDist ((Kallenberg.Internal.PointProcesses.FiniteModel.finP (L n)).map Kallenberg.Internal.PointProcesses.FiniteModel.finEta)
          (P'.map fun ω ↦ (η ω).restrict B) :=
        etvDist_triangle _ _ _
    _ ≤ (2 * E n + 2 * (e n * (lamB Set.univ + 1))) +
        (2 * etvDist (L n) lamB) := add_le_add hwin' hcomp
    _ ≤ (2 * E n + 2 * (e n * (lamB Set.univ + 1))) +
        (2 * (M n + etvDist (H n) lamB)) := by
        refine add_le_add_right ?_ _
        gcongr
    _ = g n := rfl

end Kallenberg.Internal.ParticleSystems
