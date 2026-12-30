/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths

/-! # Auxiliary results: convergence in C(T,S) and the modulus of continuity

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathSpaceChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.FunctionalConvergence

private theorem tendsto_iSup₂_edist_iff_tendstoUniformlyOn {ι T S : Type*} [TopologicalSpace T]
    [PseudoMetricSpace S] {l : Filter ι} {K : Set T} {x : ι → T → S} {y : T → S} :
    Tendsto (fun i ↦ ⨆ t ∈ K, edist (x i t) (y t)) l (𝓝 0) ↔ TendstoUniformlyOn x y l K := by
  constructor
  · intro h
    rw [EMetric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [h.eventually (Iio_mem_nhds hε)] with i hi t ht
    have hle : edist (x i t) (y t) ≤ ⨆ t ∈ K, edist (x i t) (y t) :=
      le_iSup₂ (f := fun t _ => edist (x i t) (y t)) t ht
    have hlt : edist (x i t) (y t) < ε := lt_of_le_of_lt hle hi
    simpa only [edist_comm] using hlt
  · intro h
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    filter_upwards [(EMetric.tendstoUniformlyOn_iff.mp h) ε hε] with i hi
    refine iSup₂_le fun t ht => ?_
    have hlt : edist (x i t) (y t) < ε := by
      simpa only [edist_comm] using hi t ht
    exact hlt.le

section

variable {ι : Type*} {S T : Type*} {l : Filter ι}

/-- [kallenberg2021], formula (1) of Chapter 23: convergence in `C(T, S)` for the compact-open
topology is locally uniform convergence, `sup {ρ (x_i t, y t) ; t ∈ K} → 0` for every compact `K`.
-/
theorem tendsto_continuousMap_iff_iSup_edist [TopologicalSpace T] [PseudoMetricSpace S]
    {x : ι → C(T, S)} {y : C(T, S)} :
    Tendsto x l (𝓝 y) ↔
      ∀ K : Set T, IsCompact K → Tendsto (fun i ↦ ⨆ t ∈ K, edist (x i t) (y t)) l (𝓝 0) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  simp_rw [tendsto_iSup₂_edist_iff_tendstoUniformlyOn]

/-- For `s, t ∈ K` at distance at most `h`, the distance between `x s` and `x t` is bounded by the
modulus of continuity of `x` on `K`. -/
theorem edist_le_modulusOfContinuityOn {T S : Type*} [PseudoMetricSpace T] [PseudoEMetricSpace S]
    {K : Set T} {x : T → S} {s t : T} {h : ℝ} (hs : s ∈ K) (ht : t ∈ K)
    (hst : dist s t ≤ h) :
    edist (x s) (x t) ≤ modulusOfContinuityOn K x h := by
  unfold modulusOfContinuityOn
  exact le_iSup₂_of_le s hs (le_iSup₂_of_le t ht (le_iSup_of_le hst le_rfl))

/-- The modulus of continuity is monotone in the set and in the scale `h`. -/
theorem modulusOfContinuityOn_mono {T S : Type*} [PseudoMetricSpace T] [PseudoEMetricSpace S]
    {K K' : Set T} {x : T → S} {h h' : ℝ} (hK : K ⊆ K') (hh : h ≤ h') :
    modulusOfContinuityOn K x h ≤ modulusOfContinuityOn K' x h' := by
  unfold modulusOfContinuityOn
  refine iSup_le fun s => iSup_le fun hs => iSup_le fun t => iSup_le fun ht =>
    iSup_le fun hst => ?_
  exact le_iSup₂_of_le s (hK hs)
    (le_iSup₂_of_le t (hK ht) (le_iSup_of_le (hst.trans hh) le_rfl))

/-- Comparing the moduli of continuity of two functions on the same compact set: the difference is
controlled by twice the uniform distance between the functions on `K`. -/
theorem modulusOfContinuityOn_le_add {T S : Type*} [PseudoMetricSpace T] [PseudoEMetricSpace S]
    (K : Set T) (x y : T → S) (h : ℝ) :
    modulusOfContinuityOn K x h ≤
      modulusOfContinuityOn K y h + 2 * ⨆ t ∈ K, edist (x t) (y t) := by
  unfold modulusOfContinuityOn
  refine iSup_le fun s => iSup_le fun hs => iSup_le fun t => iSup_le fun ht =>
    iSup_le fun hst => ?_
  have h1 : edist (x s) (y s) ≤ ⨆ t ∈ K, edist (x t) (y t) :=
    le_iSup₂ (f := fun t _ => edist (x t) (y t)) s hs
  have h2 : edist (y s) (y t) ≤ modulusOfContinuityOn K y h :=
    edist_le_modulusOfContinuityOn hs ht hst
  have h3 : edist (y t) (x t) ≤ ⨆ t ∈ K, edist (x t) (y t) := by
    have hle : edist (x t) (y t) ≤ ⨆ t ∈ K, edist (x t) (y t) :=
      le_iSup₂ (f := fun t _ => edist (x t) (y t)) t ht
    simpa only [edist_comm] using hle
  calc
    edist (x s) (x t)
        ≤ edist (x s) (y s) + edist (y s) (y t) + edist (y t) (x t) :=
          edist_triangle4 _ _ _ _
    _ ≤ (⨆ t ∈ K, edist (x t) (y t)) + modulusOfContinuityOn K y h +
          (⨆ t ∈ K, edist (x t) (y t)) :=
          add_le_add (add_le_add h1 h2) h3
    _ = modulusOfContinuityOn K y h + (⨆ t ∈ K, edist (x t) (y t)) +
          (⨆ t ∈ K, edist (x t) (y t)) := by
          ac_rfl
    _ = modulusOfContinuityOn K y h + 2 * (⨆ t ∈ K, edist (x t) (y t)) := by
          rw [two_mul, add_assoc]

/-- For a function continuous on a compact set, the modulus of continuity is finite. -/
theorem modulusOfContinuityOn_lt_top {T S : Type*} [PseudoMetricSpace T] [PseudoMetricSpace S]
    {K : Set T} (hK : IsCompact K) {x : T → S} (hx : ContinuousOn x K) (h : ℝ) :
    modulusOfContinuityOn K x h < ⊤ := by
  have hcomp : IsCompact (x '' K) := hK.image_of_continuousOn hx
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hcomp.isBounded
  have hsup : modulusOfContinuityOn K x h ≤ ENNReal.ofReal C := by
    unfold modulusOfContinuityOn
    refine iSup_le fun s => iSup_le fun hs => iSup_le fun t => iSup_le fun ht =>
      iSup_le fun _hst => ?_
    have hst : dist (x s) (x t) ≤ C :=
      hC ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩
    calc
      edist (x s) (x t) = ENNReal.ofReal (dist (x s) (x t)) := edist_dist _ _
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hst
  exact lt_of_le_of_lt hsup ENNReal.ofReal_lt_top

/-- Check of `modulusOfContinuityOn`: for a function that is continuous on a compact set, the
modulus tends to `0` with `h`. -/
theorem tendsto_modulusOfContinuityOn [PseudoMetricSpace T] [PseudoMetricSpace S] {K : Set T} (hK : IsCompact K)
    {x : T → S} (hx : ContinuousOn x K) :
    Tendsto (modulusOfContinuityOn K x) (𝓝[>] 0) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεtop : ε = ⊤
  · filter_upwards with h
    simp [hεtop]
  · have hεr : 0 < ε.toReal := ENNReal.toReal_pos_iff.mpr ⟨hε, lt_top_iff_ne_top.mpr hεtop⟩
    have huc : UniformContinuousOn x K := hK.uniformContinuousOn_of_continuous hx
    obtain ⟨δ, hδpos, hδ⟩ := (Metric.uniformContinuousOn_iff_le.mp huc) ε.toReal hεr
    filter_upwards [Ioo_mem_nhdsGT hδpos] with h hh
    unfold modulusOfContinuityOn
    refine iSup_le fun s => iSup_le fun hs => iSup_le fun t => iSup_le fun ht =>
      iSup_le fun hst => ?_
    have hstδ : dist s t ≤ δ := le_of_lt (lt_of_le_of_lt hst hh.2)
    have hdist : dist (x s) (x t) ≤ ε.toReal := hδ s hs t ht hstδ
    calc
      edist (x s) (x t) = ENNReal.ofReal (dist (x s) (x t)) := edist_dist _ _
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hdist
      _ = ε := ENNReal.ofReal_toReal hεtop

/-- [kallenberg2021], before Theorem 23.4: for a compact `K` and a fixed `h`, the modulus of
continuity is a continuous function of the path `x` in `C(T, S)`, hence a measurable one. -/
theorem continuous_modulusOfContinuityOn [PseudoMetricSpace T] [PseudoMetricSpace S] {K : Set T} (hK : IsCompact K)
    (h : ℝ) :
    Continuous fun x : C(T, S) ↦ modulusOfContinuityOn K x h := by
  rw [continuous_iff_continuousAt]
  intro y
  change Tendsto (fun x : C(T, S) ↦ modulusOfContinuityOn K x h) (𝓝 y)
    (𝓝 (modulusOfContinuityOn K y h))
  have hy_top : modulusOfContinuityOn K y h ≠ ⊤ :=
    (modulusOfContinuityOn_lt_top hK y.continuous.continuousOn h).ne
  rw [ENNReal.tendsto_nhds hy_top]
  have hD : Tendsto (fun x : C(T, S) ↦ ⨆ t ∈ K, edist (x t) (y t)) (𝓝 y) (𝓝 0) :=
    (tendsto_continuousMap_iff_iSup_edist (l := 𝓝 y) (x := id) (y := y)).mp tendsto_id K hK
  intro ε hε
  have hε2pos : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hD2 : ∀ᶠ x : C(T, S) in 𝓝 y, (⨆ t ∈ K, edist (x t) (y t)) ≤ ε / 2 :=
    (ENNReal.tendsto_nhds_zero.mp hD) (ε / 2) hε2pos
  filter_upwards [hD2] with x hx
  have hmul : 2 * (⨆ t ∈ K, edist (x t) (y t)) ≤ ε := by
    calc
      2 * (⨆ t ∈ K, edist (x t) (y t))
          ≤ 2 * (ε / 2) := mul_le_mul_right hx 2
      _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  constructor
  · rw [tsub_le_iff_right]
    have hsymm : (⨆ t ∈ K, edist (y t) (x t)) = ⨆ t ∈ K, edist (x t) (y t) := by
      simp only [edist_comm]
    have hle := modulusOfContinuityOn_le_add K y x h
    rw [hsymm] at hle
    exact hle.trans (add_le_add_right hmul (modulusOfContinuityOn K x h))
  · have hle := modulusOfContinuityOn_le_add K x y h
    exact hle.trans (add_le_add_right hmul (modulusOfContinuityOn K y h))

end

end Kallenberg.Internal.FunctionalConvergence
