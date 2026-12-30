/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.Process.LawsAndPaths
public import Kallenberg.FunctionalConvergence.DefinitionsPaths

/-! # Auxiliary results: Hölder continuity of the limit under a moment condition

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.ContinuousLimitTheorems`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Kallenberg.Internal.FunctionalConvergence

/-- The truncated increment `x ↦ ρ (x s, x t) ^ a ∧ M`, as a bounded continuous function on the
paths. -/
private noncomputable def truncatedIncrement {d : ℕ} {S : Type*} [MetricSpace S]
    (s t : EuclideanSpace ℝ (Fin d)) {a : ℝ} (ha : 0 ≤ a) (M : ℝ≥0) :
    C(EuclideanSpace ℝ (Fin d), S) →ᵇ ℝ≥0 :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ min (nndist (x s) (x t) ^ a) M, by
      exact ((NNReal.continuous_rpow_const (y := a) ha).comp
        (by fun_prop : Continuous fun x : C(EuclideanSpace ℝ (Fin d), S) ↦
          nndist (x s) (x t))).min continuous_const⟩
    M fun x y ↦ by
      rw [NNReal.dist_eq]
      have hx : ((min (nndist (x s) (x t) ^ a) M : ℝ≥0) : ℝ) ∈ Set.Icc (0 : ℝ) (M : ℝ) :=
        ⟨by positivity, by exact_mod_cast min_le_right _ _⟩
      have hy : ((min (nndist (y s) (y t) ^ a) M : ℝ≥0) : ℝ) ∈ Set.Icc (0 : ℝ) (M : ℝ) :=
        ⟨by positivity, by exact_mod_cast min_le_right _ _⟩
      simpa [Real.dist_eq] using Real.dist_le_of_mem_Icc hx hy

private lemma coe_truncatedIncrement {d : ℕ} {S : Type*} [MetricSpace S]
    (s t : EuclideanSpace ℝ (Fin d)) {a : ℝ} (ha : 0 ≤ a) (M : ℝ≥0)
    (x : C(EuclideanSpace ℝ (Fin d), S)) :
    (truncatedIncrement s t ha M x : ℝ≥0∞) = min (edist (x s) (x t) ^ a) M := by
  simp only [truncatedIncrement, BoundedContinuousFunction.mkOfBound_coe]
  simp only [ContinuousMap.coe_mk]
  rw [ENNReal.coe_min, ENNReal.coe_rpow_of_nonneg _ ha, ← edist_nndist]

private lemma lintegral_min_edist_rpow_le_of_tendstoInDistribution
    {ι : Type*} {Ω : ι → Type*} {S : Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [MetricSpace S] {d : ℕ}
    {X : ∀ i, Ω i → C(EuclideanSpace ℝ (Fin d), S)} {a b : ℝ} {C : ℝ≥0}
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → C(EuclideanSpace ℝ (Fin d), S)} {l : Filter ι} [l.NeBot]
    (ha : 0 < a)
    (hmom : ∀ i s t, ∫⁻ ω, edist (X i ω s) (X i ω t) ^ a ∂P i ≤
      C * edist s t ^ ((d : ℝ) + b))
    (hZ : TendstoInDistribution X l Z P P') (s t : EuclideanSpace ℝ (Fin d)) (M : ℝ≥0) :
    ∫⁻ ω, min (edist (Z ω s) (Z ω t) ^ a) M ∂P' ≤ C * edist s t ^ ((d : ℝ) + b) := by
  have htend := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hZ.tendsto)
    (truncatedIncrement s t ha.le M)
  have hf : Measurable fun x : C(EuclideanSpace ℝ (Fin d), S) ↦ (truncatedIncrement s t ha.le M x : ℝ≥0∞) :=
    (truncatedIncrement s t ha.le M).continuous.measurable.coe_nnreal_ennreal
  simp only [ProbabilityMeasure.coe_mk] at htend
  simp_rw [lintegral_map' hf.aemeasurable (hZ.forall_aemeasurable _),
    lintegral_map' hf.aemeasurable hZ.aemeasurable_limit,
    coe_truncatedIncrement _ _ ha.le] at htend
  refine le_of_tendsto htend (Eventually.of_forall fun i ↦ ?_)
  exact (lintegral_mono fun ω ↦ min_le_left _ _).trans (hmom i s t)

private lemma iSup_min_natCast (x : ℝ≥0∞) : ⨆ n : ℕ, min x n = x :=
  (inf_iSup_eq x _).symm.trans (by rw [ENNReal.iSup_natCast, inf_top_eq])

private lemma lintegral_edist_rpow_le_of_tendstoInDistribution
    {ι : Type*} {Ω : ι → Type*} {S : Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] {d : ℕ}
    {X : ∀ i, Ω i → C(EuclideanSpace ℝ (Fin d), S)} {a b : ℝ} {C : ℝ≥0}
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → C(EuclideanSpace ℝ (Fin d), S)} {l : Filter ι} [l.NeBot]
    (ha : 0 < a)
    (hmom : ∀ i s t, ∫⁻ ω, edist (X i ω s) (X i ω t) ^ a ∂P i ≤
      C * edist s t ^ ((d : ℝ) + b))
    (hZ : TendstoInDistribution X l Z P P') (s t : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ ω, edist (Z ω s) (Z ω t) ^ a ∂P' ≤ C * edist s t ^ ((d : ℝ) + b) := by
  have he : AEMeasurable (fun ω ↦ edist (Z ω s) (Z ω t)) P' := by
    exact continuous_edist.measurable.comp_aemeasurable
      (((ContinuousMap.measurable_eval s).prodMk (ContinuousMap.measurable_eval t)).comp_aemeasurable
        hZ.aemeasurable_limit)
  have hf : ∀ n : ℕ, AEMeasurable (fun ω ↦ min (edist (Z ω s) (Z ω t) ^ a) n) P' :=
    fun n ↦ ((ENNReal.continuous_rpow_const (y := a)).measurable.comp_aemeasurable he).min
      aemeasurable_const
  calc
    ∫⁻ ω, edist (Z ω s) (Z ω t) ^ a ∂P' =
        ∫⁻ ω, ⨆ n : ℕ, min (edist (Z ω s) (Z ω t) ^ a) n ∂P' := by
      simp only [iSup_min_natCast]
    _ = ⨆ n : ℕ, ∫⁻ ω, min (edist (Z ω s) (Z ω t) ^ a) n ∂P' := by
      apply lintegral_iSup' hf
      exact Eventually.of_forall fun ω n k hnk ↦ min_le_min_left _
        (by exact_mod_cast hnk)
    _ ≤ C * edist s t ^ ((d : ℝ) + b) := by
      apply iSup_le
      intro n
      exact lintegral_min_edist_rpow_le_of_tendstoInDistribution ha hmom hZ s t n

/-- [kallenberg2021], Theorem 23.7, last assertion: under the increment moment condition, a
distributional limit of continuous paths is almost surely Hölder continuous of every admissible
order on every bounded set. -/
theorem ae_holderOnWith_of_tendstoInDistribution_of_lintegral_edist_rpow_le
    {ι : Type*} {Ω : ι → Type*} {S : Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] {d : ℕ}
    {X : ∀ i, Ω i → C(EuclideanSpace ℝ (Fin d), S)} {a b : ℝ} {C : ℝ≥0}
    {l : Filter ι} [l.NeBot] (ha : 0 < a) (hb : 0 < b)
    (hmom : ∀ i s t, ∫⁻ ω, edist (X i ω s) (X i ω t) ^ a ∂P i ≤ C * edist s t ^ ((d : ℝ) + b))
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → C(EuclideanSpace ℝ (Fin d), S)}
    (hZ : TendstoInDistribution X l Z P P') :
    ∀ᵐ ω ∂P', ∀ c : ℝ≥0, 0 < c → (c : ℝ) < b / a → ∀ A : Set (EuclideanSpace ℝ (Fin d)),
      Bornology.IsBounded A → ∃ K : ℝ≥0, HolderOnWith K c (Z ω) A := by
  let Zm := hZ.aemeasurable_limit.mk Z
  have hZm : Measurable Zm := hZ.aemeasurable_limit.measurable_mk
  have hZZm : Z =ᵐ[P'] Zm := hZ.aemeasurable_limit.ae_eq_mk
  have hZmdist : TendstoInDistribution X l Zm P P' :=
    TendstoInDistribution.congr (fun _ ↦ EventuallyEq.rfl) hZZm hZ
  have hmomZ : ∀ s t, ∫⁻ ω, edist (Zm ω s) (Zm ω t) ^ a ∂P' ≤
      C * edist s t ^ ((d : ℝ) + b) := fun s t ↦
    lintegral_edist_rpow_le_of_tendstoInDistribution ha hmom hZmdist s t
  let _ : MeasurableSpace (UniformSpace.Completion S) := borel _
  let _ : BorelSpace (UniformSpace.Completion S) := ⟨rfl⟩
  let e := EuclideanSpace.equiv (Fin d) ℝ
  let W : (Fin d → ℝ) → Ω' → UniformSpace.Completion S := fun t ω ↦
    ((Zm ω (e.symm t) : S) : UniformSpace.Completion S)
  have hW : ∀ t, Measurable (W t) := by
    intro t
    exact UniformSpace.Completion.coe_isometry.continuous.measurable.comp
      ((ContinuousMap.measurable_eval (e.symm t)).comp hZm)
  have hWdist : ∀ s t, Measurable fun ω ↦ dist (W s ω) (W t ω) := by
    intro s t
    exact (hW s).dist (hW t)
  let L : ℝ≥0 := ‖e.symm.toContinuousLinearMap‖₊
  let C' : ℝ≥0 := C * L ^ ((d : ℝ) + b)
  have hmomW : ∀ s t, ∫⁻ ω, edist (W s ω) (W t ω) ^ a ∂P' ≤
      C' * edist s t ^ ((d : ℝ) + b) := by
    intro s t
    calc
      ∫⁻ ω, edist (W s ω) (W t ω) ^ a ∂P' =
          ∫⁻ ω, edist (Zm ω (e.symm s)) (Zm ω (e.symm t)) ^ a ∂P' := by
        apply lintegral_congr
        intro ω
        rw [UniformSpace.Completion.coe_isometry.edist_eq]
      _ ≤ C * edist (e.symm s) (e.symm t) ^ ((d : ℝ) + b) := hmomZ _ _
      _ ≤ C * (L * edist s t) ^ ((d : ℝ) + b) := by
        apply mul_le_mul_right _ _
        exact ENNReal.rpow_le_rpow (e.symm.toContinuousLinearMap.lipschitzWith s t)
          (add_nonneg (Nat.cast_nonneg d) hb.le)
      _ = C' * edist s t ^ ((d : ℝ) + b) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (add_nonneg (Nat.cast_nonneg d) hb.le)]
        simp [C', L, mul_assoc]
        rw [ENNReal.coe_rpow_of_nonneg _ (add_nonneg (Nat.cast_nonneg d) hb.le)]
  obtain ⟨Y, hYmeas, hYversion, hYhold⟩ :=
    Kallenberg.exists_version_locally_holder hW hWdist ha hb C' hmomW
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense (Fin d → ℝ)
  let _ : Countable D := hDcount.to_subtype
  have hD : ∀ᵐ ω ∂P', ∀ t : D, Y t ω = W t ω := by
    rw [ae_all_iff]
    exact fun t ↦ hYversion t
  have hpath : ∀ᵐ ω ∂P', ∀ t, Y t ω = W t ω := by
    filter_upwards [hD] with ω hω
    let p : ℝ≥0 := ⟨b / (2 * a), by positivity⟩
    have hp : 0 < p := by exact_mod_cast (show 0 < b / (2 * a) by positivity)
    have hpa : (p : ℝ) < b / a := by
      change b / (2 * a) < b / a
      calc
        b / (2 * a) = (b / 2) / a := by ring
        _ < b / a := (div_lt_div_iff_of_pos_right ha).2 (by linarith)
    have hYcont : Continuous (fun t ↦ Y t ω) := by
      rw [continuous_iff_continuousAt]
      intro t
      obtain ⟨K, hK⟩ := hYhold ω p hp hpa (Metric.closedBall t 1) Metric.isBounded_closedBall
      exact (hK.continuousOn hp).continuousAt (Metric.closedBall_mem_nhds t zero_lt_one)
    have hWcont : Continuous (fun t ↦ W t ω) :=
      UniformSpace.Completion.coe_isometry.continuous.comp
        ((Zm ω).continuous.comp e.symm.continuous)
    exact congrFun (Continuous.ext_on hDdense hYcont hWcont fun t ht ↦ hω ⟨t, ht⟩)
  filter_upwards [hZZm, hpath] with ω hZeq hYW
  intro c hc hca A hA
  obtain ⟨K, hK⟩ := hYhold ω c hc hca (e '' A) (e.toContinuousLinearMap.lipschitzWith.isBounded_image hA)
  have hcomp : HolderOnWith (K * ‖e.toContinuousLinearMap‖₊ ^ (c : ℝ)) c ((fun t ↦ Y t ω) ∘ e) A := by
    simpa using hK.comp (e.toContinuousLinearMap.lipschitzWith.holderWith.holderOnWith A) (fun x hx ↦ mem_image_of_mem e hx)
  refine ⟨K * ‖e.toContinuousLinearMap‖₊ ^ (c : ℝ), ?_⟩
  rw [hZeq]
  intro x hx y hy
  have h := hcomp.edist_le hx hy
  have hx' : Y (e x) ω = ((Zm ω x : S) : UniformSpace.Completion S) := by
    simpa [W] using hYW (e x)
  have hy' : Y (e y) ω = ((Zm ω y : S) : UniformSpace.Completion S) := by
    simpa [W] using hYW (e y)
  change edist (Y (e x) ω) (Y (e y) ω) ≤ _ at h
  rw [hx', hy', UniformSpace.Completion.coe_isometry.edist_eq] at h
  exact h

end Kallenberg.Internal.FunctionalConvergence
