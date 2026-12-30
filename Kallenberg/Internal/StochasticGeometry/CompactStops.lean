/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionCalculus
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Probability.Process.Indistinguishable
public import Mathlib.Topology.Bases

/-! # Auxiliary results: Compact exhaustion and stopping

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ConnectionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace Kallenberg.Internal.StochasticGeometry

namespace CompactStops

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

set_option linter.unusedSectionVars false in
/-- If two processes have indistinguishable stopped versions along a localizing sequence, they are
indistinguishable. -/
theorem glue {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsLocalizingSequence 𝓕 τ P)
    {Y Z : ℝ≥0 → Ω → ℝ}
    (h : ∀ n, Indistinguishable P (stoppedProcess Y (τ n)) (stoppedProcess Z (τ n))) :
    Indistinguishable P Y Z := by
  filter_upwards [hτ.tendsto_top, ae_all_iff.2 h] with ω htop heq t
  obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  have hn' : (t : WithTop ℝ≥0) ≤ τ n ω := le_of_lt hn
  rw [← stoppedProcess_eq_of_le hn' (u := Y), ← stoppedProcess_eq_of_le hn' (u := Z)]
  exact heq n t

section Exhaust

variable {S : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

/-- The first time in a dense set `D` where a path `x` is outside `K`, equal to `⊤` when there is
no such time. -/
private noncomputable def exitTime {S : Type*} [TopologicalSpace S] (x : ℝ≥0 → S) (K : Set S)
    (D : Set ℝ≥0) : WithTop ℝ≥0 :=
  sInf ((fun q : ℝ≥0 => (q : WithTop ℝ≥0)) '' {q : ℝ≥0 | q ∈ D ∧ x q ∉ K})

private lemma exitTime_lt_coe_iff {S : Type*} [TopologicalSpace S] (x : ℝ≥0 → S) (K : Set S)
    (D : Set ℝ≥0) (t : ℝ≥0) :
    exitTime x K D < (t : WithTop ℝ≥0) ↔ ∃ q ∈ D, q < t ∧ x q ∉ K := by
  unfold exitTime
  rw [sInf_lt_iff]
  constructor
  · rintro ⟨y, ⟨q, hq, rfl⟩, hy⟩
    exact ⟨q, hq.1, WithTop.coe_lt_coe.mp hy, hq.2⟩
  · rintro ⟨q, hqD, hqt, hqx⟩
    exact ⟨(q : WithTop ℝ≥0), ⟨q, ⟨hqD, hqx⟩, rfl⟩, WithTop.coe_lt_coe.mpr hqt⟩

private lemma path_mem_of_lt_exitTime {S : Type*} [TopologicalSpace S] {x : ℝ≥0 → S} {K : Set S}
    {D : Set ℝ≥0} (hx : Continuous x) (hK : IsClosed K) (hD : Dense D) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) < exitTime x K D) : x t ∈ K := by
  by_contra hxt
  have hKopen : IsOpen Kᶜ := hK.isOpen_compl
  have hUopen : IsOpen (x ⁻¹' Kᶜ) := hKopen.preimage hx
  have htU : t ∈ x ⁻¹' Kᶜ := hxt
  obtain ⟨u, htu, hu⟩ : ∃ u : ℝ≥0, t < u ∧ (u : WithTop ℝ≥0) ≤ exitTime x K D := by
    cases h : exitTime x K D with
    | top => exact ⟨t + 1, lt_add_one t, le_top⟩
    | coe c =>
      have htc : t < c := WithTop.coe_lt_coe.mp (h ▸ ht)
      exact ⟨c, htc, le_rfl⟩
  have hVne : (x ⁻¹' Kᶜ ∩ Set.Iio u).Nonempty := ⟨t, htU, htu⟩
  have hVopen : IsOpen (x ⁻¹' Kᶜ ∩ Set.Iio u) := hUopen.inter isOpen_Iio
  obtain ⟨q, hqD, hqV⟩ := hD.exists_mem_open hVopen hVne
  have hqbad : x q ∉ K := hqV.1
  have hqt : q < u := hqV.2
  have hlt : (q : WithTop ℝ≥0) < exitTime x K D := lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hqt) hu
  have hle : exitTime x K D ≤ (q : WithTop ℝ≥0) := sInf_le ⟨q, ⟨hqD, hqbad⟩, rfl⟩
  exact not_lt_of_ge hle hlt

private lemma path_mem_exitTime {S : Type*} [TopologicalSpace S] {x : ℝ≥0 → S} {K : Set S}
    {D : Set ℝ≥0} (hx : Continuous x) (hK : IsClosed K) (hD : Dense D) {c : ℝ≥0}
    (hc0 : 0 < c) (hcτ : exitTime x K D = (c : WithTop ℝ≥0)) : x c ∈ K := by
  have hmem_lt : ∀ s : ℝ≥0, s < c → x s ∈ K := fun s hs =>
    path_mem_of_lt_exitTime hx hK hD (by rw [hcτ]; exact WithTop.coe_lt_coe.mpr hs)
  have hnebot : (𝓝[<] c).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hc0⟩
  have htend : Tendsto x (𝓝[<] c) (𝓝 (x c)) := hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact hK.mem_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs => hmem_lt s hs)

private lemma exitTime_mem {S : Type*} [TopologicalSpace S] {x : ℝ≥0 → S}
    {K : Set S} {D : Set ℝ≥0} {τ : WithTop ℝ≥0} (hx : Continuous x) (hK : IsClosed K)
    (hD : Dense D) (hτ : τ = exitTime x K D) (hτ0 : τ ≠ 0) (t : ℝ≥0) :
    x ((min (t : WithTop ℝ≥0) τ).untopA) ∈ K := by
  let m : WithTop ℝ≥0 := min (t : WithTop ℝ≥0) τ
  have hm_ne_top : m ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)
  let s : ℝ≥0 := m.untopA
  have hs_coe : (s : WithTop ℝ≥0) = m := by
    dsimp only [s]
    rw [WithTop.untopA_eq_untop hm_ne_top]
    exact WithTop.coe_untop _ hm_ne_top
  change x s ∈ K
  by_cases hms : m < τ
  · exact path_mem_of_lt_exitTime hx hK hD (by rw [hs_coe, ← hτ]; exact hms)
  · have hmeq : m = τ := le_antisymm (min_le_right _ _) (le_of_not_gt hms)
    have hτ_eq : τ = (s : WithTop ℝ≥0) := by rw [← hmeq, hs_coe]
    have hs_pos : 0 < s := by
      refine pos_iff_ne_zero.mpr ?_
      intro hs0
      apply hτ0
      rw [hτ_eq, hs0]
      rfl
    exact path_mem_exitTime hx hK hD hs_pos (by rw [← hτ, hτ_eq])

set_option linter.unusedSectionVars false in
/-- On a second-countable locally compact Hausdorff space, an adapted process with almost surely
continuous paths taking values in an open set `U` admits a compact exhaustion of `U` and a
localizing sequence after which the process stays in the corresponding compact set. -/
theorem exhaust {X : ℝ≥0 → Ω → S} (ha : Adapted 𝓕 X)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => X t ω) {U : Set S} (ho : IsOpen U)
    (hu : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ U) :
    ∃ (K : ℕ → Set S) (τ : ℕ → Ω → WithTop ℝ≥0), Monotone K ∧
      (∀ n, IsCompact (K n) ∧ K n ⊆ U) ∧ IsLocalizingSequence 𝓕 τ P ∧
      ∀ᵐ ω ∂P, ∀ n, τ n ω ≠ 0 → ∀ t, stoppedProcess X (τ n) t ω ∈ K n := by
  classical
  have : LocallyCompactSpace ↥U := ho.locallyCompactSpace
  have : SigmaCompactSpace ↥U := sigmaCompactSpace_of_locallyCompact_secondCountable
  let C : CompactExhaustion ↥U := CompactExhaustion.choice ↥U
  let K : ℕ → Set S := fun n => ((↑) : ↥U → S) '' (C n)
  have hKmono : Monotone K := fun m n hmn => Set.image_mono (C.subset hmn)
  have hKcompact : ∀ n, IsCompact (K n) := fun n => (C.isCompact n).image continuous_subtype_val
  have hKsubset : ∀ n, K n ⊆ U := by
    intro n x hx
    rcases hx with ⟨y, -, rfl⟩
    exact y.2
  have hKcover : ∀ L : Set S, IsCompact L → L ⊆ U → ∃ n, L ⊆ K n := by
    intro L hL hLU
    have hL' : IsCompact (Subtype.val ⁻¹' L : Set ↥U) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hL (by
        intro x hx
        exact ⟨⟨x, hLU hx⟩, rfl⟩)
    obtain ⟨n, hn⟩ := C.exists_superset_of_isCompact hL'
    refine ⟨n, fun x hx => ?_⟩
    exact ⟨⟨x, hLU hx⟩, hn hx, rfl⟩
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let τ : ℕ → Ω → WithTop ℝ≥0 := fun n ω => exitTime (fun t => X t ω) (K n) D
  have hτstop : ∀ n, IsStoppingTime 𝓕 (τ n) := by
    intro n
    refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous ?_
    intro i
    have hset : {ω : Ω | τ n ω < (i : WithTop ℝ≥0)} =
        ⋃ q ∈ {q : ℝ≥0 | q ∈ D ∧ q < i}, {ω : Ω | X q ω ∉ K n} := by
      ext ω
      change exitTime (fun t => X t ω) (K n) D < (i : WithTop ℝ≥0) ↔ _
      rw [exitTime_lt_coe_iff]
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨q, hqD, hqi, hqK⟩
        exact ⟨q, ⟨hqD, hqi⟩, hqK⟩
      · rintro ⟨q, ⟨hqD, hqi⟩, hqK⟩
        exact ⟨q, hqD, hqi, hqK⟩
    rw [hset]
    refine MeasurableSet.biUnion (hDcount.mono fun q hq => hq.1) ?_
    intro q hq
    have hqle : q ≤ i := le_of_lt hq.2
    have hKclosed : IsClosed (K n) := (hKcompact n).isClosed
    have hmeas : MeasurableSet[𝓕 q] {ω : Ω | X q ω ∉ K n} := by
      show MeasurableSet[𝓕 q] ((X q) ⁻¹' (K n)ᶜ)
      exact ha q ((isOpen_compl_iff.mpr hKclosed).measurableSet)
    exact (𝓕.mono hqle) _ hmeas
  have hτtop : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 ⊤) := by
    filter_upwards [hc, hu] with ω hcont huω
    rw [WithTop.tendsto_nhds_top_iff]
    intro T
    have hL : IsCompact ((fun t => X t ω) '' Set.Icc (0 : ℝ≥0) (T + 1)) :=
      (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ≥0) (T + 1))).image hcont
    have hLU : ((fun t => X t ω) '' Set.Icc (0 : ℝ≥0) (T + 1)) ⊆ U := by
      rintro _ ⟨s, -, rfl⟩
      exact huω s
    obtain ⟨N, hN⟩ := hKcover _ hL hLU
    filter_upwards [eventually_ge_atTop N] with n hn
    by_contra hnot
    have hle : τ n ω ≤ (T : WithTop ℝ≥0) := le_of_not_gt hnot
    have hlt : τ n ω < ((T + 1 : ℝ≥0) : WithTop ℝ≥0) :=
      lt_of_le_of_lt hle (WithTop.coe_lt_coe.mpr (lt_add_one T))
    obtain ⟨q, hqD, hqlt, hqbad⟩ :=
      (exitTime_lt_coe_iff (fun t => X t ω) (K n) D (T + 1)).1 hlt
    have hqmem : q ∈ Set.Icc (0 : ℝ≥0) (T + 1) := ⟨zero_le, le_of_lt hqlt⟩
    exact hqbad (hN.trans (hKmono hn) ⟨q, hqmem, rfl⟩)
  have hτmono : ∀ᵐ ω ∂P, Monotone (fun n => τ n ω) := by
    refine ae_of_all P fun ω m n hmn => ?_
    refine sInf_le_sInf (Set.image_mono ?_)
    intro q hq
    exact ⟨hq.1, fun hqKm => hq.2 (hKmono hmn hqKm)⟩
  have hcontain : ∀ᵐ ω ∂P, ∀ n, τ n ω ≠ 0 → ∀ t, stoppedProcess X (τ n) t ω ∈ K n := by
    filter_upwards [hc] with ω hcont
    intro n hτ0 t
    change X ((min (t : WithTop ℝ≥0) (τ n ω)).untopA) ω ∈ K n
    exact exitTime_mem hcont ((hKcompact n).isClosed) hDdense rfl hτ0 t
  refine ⟨K, τ, hKmono, fun n => ⟨hKcompact n, hKsubset n⟩, ?_, hcontain⟩
  exact { isStoppingTime := hτstop, tendsto_top := hτtop, mono := hτmono }

end Exhaust

end CompactStops

end Kallenberg.Internal.StochasticGeometry
