/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsTangential
public import Kallenberg.Internal.InfinitelyDivisible.LevyIto
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Internal.LevyProcesses.JumpIntegrals
public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.Internal.LevyProcesses.DeterministicJumpsGaussian
-- `import all` for the private `isCadlag_euclidean_of_coordinates`
import all Kallenberg.Internal.LevyProcesses.DeterministicJumpsGaussian
public import Kallenberg.Internal.LevyProcesses.LevySemimartingales
-- `import all` for the private `measurable_of_ae_eq_of_isCompleteFor`
import all Kallenberg.Internal.LevyProcesses.LevySemimartingales
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus

/-! # Auxiliary results: Adapted jumps and large sums

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalCharacteristics`.

The jump measure of a semi-martingale in `ℝᵈ` has a version that is an adapted, locally integrable
random measure, and the sums of the jumps larger than a level `r > 0` are adapted processes of
locally finite variation, whose jumps are the jumps larger than `r`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales.JumpWindows

open Kallenberg.Internal.LevyProcesses

variable {d : ℕ}

local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

/-! ### Jump measures of paths -/

section Paths

/-- The integral of the jumps larger than `r` over the fibre at the time `s > 0` is the jump at `s`,
if it is larger than `r`. -/
private lemma integral_fibre {x : ℝ≥0 → 𝐄} (hx : IsCadlag x) {r : ℝ} (hr : 0 < r) {s : ℝ≥0} (hs : 0 < s) :
    ∫ p in jumpsAbove 𝐄 r ∩ {p | p.1 = s}, p.2.val ∂jumpPointMeasure x = if r < ‖pathJump x s‖ then pathJump x s else 0 := by
  have hS : MeasurableSet (jumpsAbove 𝐄 r ∩ {p : 𝐉 | p.1 = s}) :=
    (measurableSet_jumpsAbove _ r).inter (measurable_fst (measurableSet_singleton s))
  split_ifs with h
  · have hne : pathJump x s ≠ 0 := norm_pos_iff.1 (hr.trans h)
    let v : JumpVector 𝐄 := ⟨pathJump x s, hne⟩
    have hv : (s, v) ∈ jumpsAbove 𝐄 r ∩ {p : 𝐉 | p.1 = s} := ⟨h, rfl⟩
    have h1 : jumpPointMeasure x {(s, v)} = 1 := (jumpPointMeasure_singleton hx (s, v)).trans (ite_eq_left ⟨hs, rfl⟩)
    have hae : (jumpsAbove 𝐄 r ∩ {p : 𝐉 | p.1 = s} : Set 𝐉) =ᵐ[jumpPointMeasure x] ({(s, v)} : Set 𝐉) := by
      refine EventuallyLE.antisymm (ae_le_set.2 ?_) (Eventually.of_forall (Set.singleton_subset_iff.2 hv))
      by_contra h0
      obtain ⟨u, w, -, hw, hu, hne'⟩ := (jumpPointMeasure_ne_zero_iff hx (hS.diff (measurableSet_singleton _))).1 h0
      obtain rfl : u = s := hu.2
      exact hne' (Prod.ext rfl (Subtype.ext hw.symm))
    rw [setIntegral_congr_set hae, integral_singleton, measureReal_def, h1, ENNReal.toReal_one, one_smul]
    rfl
  · have h0 : jumpPointMeasure x (jumpsAbove 𝐄 r ∩ {p : 𝐉 | p.1 = s}) = 0 := by
      by_contra h0
      obtain ⟨u, w, -, hw, hu⟩ := (jumpPointMeasure_ne_zero_iff hx hS).1 h0
      obtain rfl : u = s := hu.2
      exact h (by rw [hw]; exact hu.1)
    rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure]

/-- For a point measure, the coordinates of the sums of the jumps larger than `r > 0` have locally
finite variation. -/
private lemma locallyBoundedVariationOn_integral {ρ : Measure 𝐉} (hρ : ρ.IsPointMeasure) {r : ℝ} (hr : 0 < r) (i : Fin d) :
    LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ (∫ p in jumpsAbove 𝐄 r ∩ {p | p.1 ∈ Set.Ioc 0 t}, p.2.val ∂ρ) i) Set.univ := by
  have hint := integrableOn_jumpsAbove_inter_Ioc hρ hr
  have hm (t : ℝ≥0) : MeasurableSet (jumpsAbove 𝐄 r ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 t}) :=
    (measurableSet_jumpsAbove _ r).inter (measurable_fst measurableSet_Ioc)
  refine Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_abs_sub_le
    (g := fun t ↦ ∫ p in jumpsAbove 𝐄 r ∩ {p | p.1 ∈ Set.Ioc 0 t}, ‖p.2.val‖ ∂ρ) fun s t hst ↦ ?_
  have hsub : jumpsAbove 𝐄 r ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 s} ⊆ jumpsAbove 𝐄 r ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 t} :=
    fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.trans hst⟩
  rw [← PiLp.sub_apply, ← setIntegral_sdiff (hm s) (hint t) hsub, ← setIntegral_sdiff (hm s) (hint t).norm hsub, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ i).trans (norm_integral_le_integral_norm _)

end Paths

/-! ### Counts of the marks -/

section Counts

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type*} [MeasurableSpace S] [Bornology S]

omit [Bornology S] in
/-- If the mass of `(0, s] × B` is less than `c` for all `s < u`, then the mass of `(0, u] × B` is
at most `c + 1`, for a measure with mass at most `1` at each time. -/
private lemma measure_le_add_one {ρ : Measure (ℝ≥0 × S)} (hle : ∀ s, ρ ({s} ×ˢ Set.univ) ≤ 1) {B : Set S} {c : ℝ≥0∞} {u : ℝ≥0}
    (h : ∀ s < u, ρ (Set.Ioc 0 s ×ˢ B) ≤ c) : ρ (Set.Ioc 0 u ×ˢ B) ≤ c + 1 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  obtain ⟨v, hv, hvu, hlim⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 hu)
  have hsub : Set.Ioc 0 u ×ˢ B ⊆ (⋃ n, Set.Ioc 0 (v n) ×ˢ B) ∪ {u} ×ˢ Set.univ := by
    rintro ⟨s, b⟩ ⟨hs, hb⟩
    rcases (show s ≤ u from hs.2).eq_or_lt with rfl | hlt
    · exact Or.inr ⟨rfl, trivial⟩
    · obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds hlt)).exists
      exact Or.inl (Set.mem_iUnion.2 ⟨n, ⟨hs.1, hn.le⟩, hb⟩)
  have hmono : Monotone fun n ↦ Set.Ioc 0 (v n) ×ˢ B := fun a b hab ↦
    Set.prod_mono (Set.Ioc_subset_Ioc_right (hv.monotone hab)) subset_rfl
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add ?_ (hle u)))
  rw [hmono.measure_iUnion]
  exact iSup_le fun n ↦ h _ (hvu n).2

/-- An adapted random measure with mass at most `1` at each time is locally integrable. -/
private lemma isLocallyIntegrableMeasure_of_le_one {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ)
    (had : IsAdaptedMeasure 𝓕 ξ) (hle : ∀ ω s, ξ ω ({s} ×ˢ Set.univ) ≤ 1) : IsLocallyIntegrableMeasure 𝓕 P ξ := by
  intro B hB hb
  have hA := Kallenberg.isIncreasingProcess_markProcess hξ had hB hb
  have hfin (ω : Ω) (t : ℝ≥0) : ξ ω (Set.Ioc 0 t ×ˢ B) ≠ ∞ :=
    ((hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded ((Metric.isBounded_Ioc (0 : ℝ≥0) t).prod hb)).ne
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ markProcess ξ B p.1 p.2}
  have hiff (n : ℕ) (ω : Ω) (t : ℝ≥0) : τ n ω ≤ t ↔ (n : ℝ) ≤ markProcess ξ B t ω :=
    debut_level_le_iff (hA.mono ω) (hA.isRightContinuous ω) n t
  refine ⟨τ, ⟨⟨fun n t ↦ ?_, .of_forall fun ω ↦ ?_⟩, .of_forall fun ω a b hab ↦ ?_⟩, fun n ↦ ?_⟩
  · simp only [hiff]
    exact hA.adapted t measurableSet_Ici
  · refine (WithTop.tendsto_nhds_top_iff _).2 fun t ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (markProcess ξ B t ω)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact not_le.1 fun h ↦ absurd ((hiff n ω t).1 h) (not_le.2 (hN.trans_le (Nat.cast_le.2 hn)))
  · refine sInf_le_sInf (Set.image_mono fun t ht ↦ ?_)
    exact (Nat.cast_le.2 hab).trans (show (b : ℝ) ≤ markProcess ξ B t ω from ht)
  · have hbound (ω : Ω) : terminalValue (stoppedProcess (markProcess ξ B) (τ n)) ω ≤ n + 1 := by
      refine iSup_le fun t ↦ ?_
      have hu := Kallenberg.Internal.StochasticCalculus.coe_untopA_min t (τ n ω)
      rw [stoppedProcess, markProcess, ENNReal.ofReal_toReal (hfin ω _)]
      refine measure_le_add_one (hle ω) fun s hs ↦ ?_
      have h1 : (s : WithTop ℝ≥0) < τ n ω := (WithTop.coe_lt_coe.2 hs).trans_le (hu.trans_le (min_le_right _ _))
      have h2 : markProcess ξ B s ω < n := not_le.1 fun h ↦ absurd ((hiff n ω s).2 h) (not_le.2 h1)
      rw [← ENNReal.ofReal_toReal (hfin ω s), ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal h2.le
    refine (lintegral_mono hbound).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]
    finiteness

end Counts

/-! ### The jumps of a semi-martingale -/

section Semimartingales

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The sum of the jumps of `X` of norm larger than `r`, at the times in `(0, t]`. It is meant for
`r > 0` and right-continuous paths with left limits, where the sum is finite. -/
noncomputable def jumpSum (X : ℝ≥0 → Ω → 𝐄) (r : ℝ) (t : ℝ≥0) (ω : Ω) : 𝐄 :=
  ∫ p in jumpsAbove 𝐄 r ∩ {p | p.1 ∈ Set.Ioc 0 t}, p.2.val ∂jumpMeasure X ω

/-- At the level `1`, the sum of the jumps larger than the level is the sum of the large jumps, for
every `ω`. -/
theorem jumpSum_one (X : ℝ≥0 → Ω → 𝐄) : jumpSum X 1 = largeJumpSum X := by
  have h (t : ℝ≥0) : jumpsAbove 𝐄 1 ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 t} = largeJumps 𝐄 t := Set.ext fun _ ↦ and_comm
  funext t ω
  rw [jumpSum, largeJumpSum, h]

/-- A semi-martingale in `ℝᵈ` is adapted, and its paths are almost surely right-continuous with left
limits. -/
private lemma adapted_and_isCadlag {X : ℝ≥0 → Ω → 𝐄} (hx : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i) :
    Adapted 𝓕 X ∧ ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := by
  choose M A h using hx
  constructor
  · intro t
    have h1 : Measurable[𝓕 t] fun ω ↦ WithLp.ofLp (X t ω) :=
      @Measurable.of_eval _ _ _ (𝓕 t) _ _ fun i ↦ (h i).adapted t
    exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp h1
  · filter_upwards [ae_all_iff.2 fun i ↦ (h i).isCadlag_martingale, ae_all_iff.2 fun i ↦ (h i).isCadlag_variation,
      ae_all_iff.2 fun i ↦ (h i).indistinguishable] with ω h1 h2 h3
    refine isCadlag_euclidean_of_coordinates fun i ↦ ?_
    rw [funext (h3 i)]
    exact (h1 i).fun_add (h2 i)

/-- A measurable function of the jumps at the times in `(0, t]` is `𝓕 t`-measurable. -/
private lemma measurable_comp_restrict (hf : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → 𝐄} (hX : Adapted 𝓕 X)
    (hc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) {G : Type*} [MeasurableSpace G] {Φ : Measure 𝐉 → G} (hΦ : Measurable Φ) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω ↦ Φ ((jumpMeasure X ω).restrict (Set.Ioc 0 t ×ˢ Set.univ)) := by
  obtain ⟨J, hJm, -, hJc, -⟩ := exists_measurable_jumpFunctional 𝐄
  have h1 : Measurable[𝓕 t] fun ω (u : ℝ≥0) ↦ X (min (max u 0) t) ω - X 0 ω :=
    @Measurable.of_eval _ _ _ (𝓕 t) _ _ fun u ↦
      ((hX _).mono (𝓕.mono (min_le_right _ _)) le_rfl).sub ((hX 0).mono (𝓕.mono zero_le) le_rfl)
  refine measurable_of_ae_eq_of_isCompleteFor hf ((hΦ.comp hJm).comp h1) ?_
  filter_upwards [hc] with ω hω
  rw [jumpMeasure, jumpPointMeasure_restrict_Ioc hω 0 t]
  exact congrArg Φ (hJc _ (isCadlag_clamp_sub hω 0 t)).symm

/-- The jumps of a semi-martingale `X` in `ℝᵈ`. The process is adapted with almost surely regular
paths, its jump measure has an adapted, locally integrable version, and the sums of the jumps larger
than `r > 0` are adapted, of locally finite variation, with almost surely regular paths, whose jumps
are the jumps of `X` larger than `r`. -/
theorem windows [IsProbabilityMeasure P] [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → 𝐄} (hf : 𝓕.IsCompleteFor P)
    (hx : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i) :
    Adapted 𝓕 X ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) ∧
      (∃ ξ, IsMarkedRandomMeasure ξ ∧ IsAdaptedMeasure 𝓕 ξ ∧ IsLocallyIntegrableMeasure 𝓕 P ξ ∧ ξ =ᵐ[P] jumpMeasure X) ∧
      ∀ r : ℝ, 0 < r → Adapted 𝓕 (jumpSum X r) ∧ (∀ i, HasLocallyFiniteVariation P fun t ω ↦ jumpSum X r t ω i) ∧
        ∀ᵐ ω ∂P, IsCadlag (fun t ↦ jumpSum X r t ω) ∧
          ∀ t, pathJump (fun s ↦ jumpSum X r s ω) t =
            if r < ‖pathJump (fun s ↦ X s ω) t‖ then pathJump (fun s ↦ X s ω) t else 0 := by
  obtain ⟨hX, hc⟩ := adapted_and_isCadlag hx
  refine ⟨hX, hc, ?_, fun r hr ↦ ⟨fun t ↦ ?_, fun i ↦ ?_, ?_⟩⟩
  · obtain ⟨J, hJm, -, hJc, hJ⟩ := exists_measurable_jumpFunctional 𝐄
    let ξ : Ω → Measure 𝐉 := fun ω ↦ J fun t ↦ X t ω
    have hξe : ξ =ᵐ[P] jumpMeasure X := by
      filter_upwards [hc] with ω hω using hJc _ hω
    have hξ : IsMarkedRandomMeasure ξ :=
      ⟨hJm.comp (Measurable.of_eval fun t ↦ (hX t).mono (𝓕.le t) le_rfl), fun ω ↦ (hJ _).2.2.1, fun ω ↦ (hJ _).2.1⟩
    have had : IsAdaptedMeasure 𝓕 ξ := fun B hB _ t ↦ by
      have hS : MeasurableSet (Set.Ioc 0 t ×ˢ B) := measurableSet_Ioc.prod hB
      refine measurable_of_ae_eq_of_isCompleteFor hf
        (measurable_comp_restrict hf hX hc (Measure.measurable_coe hS).ennreal_toReal t) ?_
      filter_upwards [hξe] with ω hω
      rw [markProcess, hω, Measure.restrict_apply hS,
        Set.inter_eq_left.2 (Set.prod_mono subset_rfl (Set.subset_univ B))]
    exact ⟨ξ, hξ, had, isLocallyIntegrableMeasure_of_le_one hξ had fun ω ↦ (hJ _).2.2.2, hξe⟩
  · have hS : MeasurableSet (jumpsAbove 𝐄 r ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 t}) :=
      (measurableSet_jumpsAbove _ r).inter (measurable_fst measurableSet_Ioc)
    have h := measurable_comp_restrict hf hX hc
      (Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure (measurable_jump_val (E := 𝐄)) hS) t
    have h2 : jumpsAbove 𝐄 r ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 t} ∩ Set.Ioc 0 t ×ˢ Set.univ =
        jumpsAbove 𝐄 r ∩ {p : 𝐉 | p.1 ∈ Set.Ioc 0 t} := Set.inter_eq_left.2 fun p hp ↦ ⟨hp.2, trivial⟩
    simp only [setIntegral_restrict_measure hS, h2] at h
    exact h
  · filter_upwards [hc] with ω hω
    exact locallyBoundedVariationOn_integral (isPointMeasure_jumpPointMeasure hω) hr i
  · filter_upwards [hc] with ω hω
    have hint := integrableOn_jumpsAbove_inter_Ioc (isPointMeasure_jumpPointMeasure hω) hr
    refine ⟨isCadlag_setIntegral (measurableSet_jumpsAbove _ r) hint, fun t ↦ ?_⟩
    rcases eq_or_ne t 0 with rfl | ht
    · rw [pathJump_zero_eq, pathJump_zero_eq, ite_self]
    · have ht := pos_iff_ne_zero.2 ht
      exact (pathJump_setIntegral_Ioc (measurableSet_jumpsAbove _ r) hint ht).trans (integral_fibre hω hr ht)

/-- Every measurable version of the jump measure of a semi-martingale in `ℝᵈ` is a marked point
process. -/
theorem point {X : ℝ≥0 → Ω → 𝐄} (hx : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {ξ : Ω → Measure 𝐉} (hm : Measurable ξ) (he : ξ =ᵐ[P] jumpMeasure X) : IsMarkedPointProcess ξ P := by
  have hc := (adapted_and_isCadlag hx).2
  refine { measurable := hm, ae_isBoundedlyFinite := ?_, ae_isPointMeasure := ?_, ae_le_one := ?_ }
  · filter_upwards [hc, he] with ω hω h
    rw [h]
    exact isBoundedlyFinite_jumpPointMeasure hω
  · filter_upwards [hc, he] with ω hω h
    rw [h]
    exact isPointMeasure_jumpPointMeasure hω
  · filter_upwards [hc, he] with ω hω h s
    rw [h]
    exact jumpPointMeasure_singleton_prod_le_one hω s

end Semimartingales

end Kallenberg.Internal.Semimartingales.JumpWindows
