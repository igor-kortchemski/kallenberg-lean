/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Internal.Feller.FellerPathRegularization
public import Kallenberg.Internal.Feller.ConservativeKernelChecks
public import Kallenberg.Markov.ProcessLaws

/-! # Auxiliary results ([kallenberg2021], 17.15 (ii): conservative semigroups)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Regularization`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

omit [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- A point of the one-point compactification different from `∞` is a point of the original space.
-/
private lemma exists_eq_coe_of_ne_infty {z : OnePoint S} (hz : z ≠ OnePoint.infty) :
    ∃ y : S, z = (y : OnePoint S) := by
  induction z using OnePoint.rec with
  | infty => exact absurd rfl hz
  | coe y => exact ⟨y, rfl⟩

omit [SecondCountableTopology S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- A Feller path which never visits `∞`, neither at a time nor as a left limit, and the inverse
of the open embedding `S → OnePoint S`, give a càdlàg path in `S`. -/
private lemma isCadlag_retraction_of_isFellerPath {x : ℝ≥0 → OnePoint S} (hp : IsFellerPath x)
    (hfin : ∀ t : ℝ≥0, x t ≠ OnePoint.infty ∧ Function.leftLim x t ≠ OnePoint.infty)
    {r : OnePoint S → S} (hr : ∀ y : S, r (y : OnePoint S) = y) :
    IsCadlag fun t ↦ r (x t) := by
  have hcoe (t : ℝ≥0) : x t = ((r (x t) : S) : OnePoint S) := by
    obtain ⟨y, hy⟩ := exists_eq_coe_of_ne_infty (hfin t).1
    rw [hy, hr y]
  have hx_eq : x = ((↑) : S → OnePoint S) ∘ fun t ↦ r (x t) := by
    funext t
    simpa [Function.comp_def] using hcoe t
  have hrc : IsRightContinuous fun t ↦ r (x t) := by
    intro t
    have hcomp : Tendsto (((↑) : S → OnePoint S) ∘ fun s ↦ r (x s)) (𝓝[>] t)
        (𝓝 ((r (x t) : S) : OnePoint S)) := by
      rw [← hx_eq, ← hcoe t]
      exact hp.isCadlag.isRightContinuous t
    exact (OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff).2 hcomp
  refine ⟨hrc, fun t ↦ ?_⟩
  rcases eq_or_neBot (𝓝[<] t) with hbot | hne
  · exact ⟨r (x t), by simp [hbot]⟩
  · obtain ⟨lK, hlK⟩ := hp.isCadlag.tendsto_nhdsLT t
    have hleft : Function.leftLim x t = lK := leftLim_eq_of_tendsto hlK
    have hlK_ne : lK ≠ OnePoint.infty := by
      rw [← hleft]
      exact (hfin t).2
    obtain ⟨l, hl⟩ := exists_eq_coe_of_ne_infty hlK_ne
    have hcomp : Tendsto (((↑) : S → OnePoint S) ∘ fun s ↦ r (x s)) (𝓝[<] t)
        (𝓝 ((l : S) : OnePoint S)) := by
      rw [hl] at hlK
      rw [← hx_eq]
      exact hlK
    exact ⟨l, (OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff).2 hcomp⟩

/-- [kallenberg2021], Theorem 17.15 (ii): if the semigroup is conservative and `X 0 ∈ S` almost
surely, then the version can be chosen with values in `S`, and right-continuous with left limits
in `S`: the left limits are also in `S`. -/
theorem exists_isCadlag_version_of_isConservative {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → OnePoint S}
    [MeasurableSpace S] [BorelSpace S]
    (hX : IsFellerProcess T X 𝓕 P) (hT : IsConservativeSemigroup T)
    (h0 : ∀ᵐ ω ∂P, X 0 ω ≠ OnePoint.infty) :
    ∃ X' : ℝ≥0 → Ω → S, (∀ t, Measurable (X' t)) ∧ (∀ ω, IsCadlag fun t ↦ X' t ω) ∧
      IsVersion P X fun t ω ↦ (X' t ω : OnePoint S) := by
  classical
  obtain ⟨X₁, hX₁m, hX₁path, hX₁ver⟩ := exists_isFellerPath_version hX
  obtain ⟨μ, hμ, hXμ⟩ := hX.exists_kernels
  have hXm (s : ℝ≥0) : Measurable (X s) := (hXμ.adapted s).mono (𝓕.le s) le_rfl
  have hmeasInf : MeasurableSet ({OnePoint.infty} : Set (OnePoint S)) := measurableSet_singleton _
  have hμinf : ∀ t (x : S), μ t x {OnePoint.infty} = 0 :=
    (isConservativeSemigroup_iff_measure_infty hμ).1 hT
  have hXt_ne_infty_ae (t : ℝ≥0) : ∀ᵐ ω ∂P, X t ω ≠ OnePoint.infty := by
    have h1 : (P.map (X 0)) {OnePoint.infty} = 0 := by
      rw [Measure.map_apply (hXm 0) hmeasInf]
      exact measure_eq_zero_iff_ae_notMem.2 (by simpa using h0)
    have hbind : ((μ t) ∘ₘ P.map (X 0)) {OnePoint.infty} = 0 := by
      rw [Measure.bind_apply hmeasInf (μ t).aemeasurable,
        lintegral_eq_zero_iff ((μ t).measurable_coe hmeasInf)]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with x hx
      induction x using OnePoint.rec with
      | infty => exact (hx (by simp)).elim
      | coe y => exact hμinf t y
    have hPinf : P (X t ⁻¹' {OnePoint.infty}) = 0 := by
      rw [← Measure.map_apply (hXm t) hmeasInf, Kallenberg.map_eq_bind_initial hXμ t, hbind]
    exact by simpa using measure_eq_zero_iff_ae_notMem.1 hPinf
  have hX₁t_ne (t : ℝ≥0) : ∀ᵐ ω ∂P, X₁ t ω ≠ OnePoint.infty := by
    filter_upwards [hXt_ne_infty_ae t, hX₁ver t] with ω h1 h2
    rw [← h2]
    exact h1
  have hX₁int : ∀ᵐ ω ∂P, ∀ n : ℕ, X₁ n ω ≠ OnePoint.infty :=
    ae_all_iff.2 fun n : ℕ ↦ hX₁t_ne n
  let bad : Set Ω := {ω | ¬ (∀ n : ℕ, X₁ n ω ≠ OnePoint.infty)}
  let N : Set Ω := toMeasurable P bad
  have hNmeas : MeasurableSet N := measurableSet_toMeasurable P bad
  have hNzero : P N = 0 := by
    rw [measure_toMeasurable bad]
    exact ae_iff.1 hX₁int
  have hout_int {ω : Ω} (hω : ω ∉ N) (n : ℕ) : X₁ n ω ≠ OnePoint.infty := by
    intro h
    exact hω (subset_toMeasurable P bad (show ω ∈ bad from fun hall ↦ hall n h))
  have hout_all {ω : Ω} (hω : ω ∉ N) (t : ℝ≥0) :
      X₁ t ω ≠ OnePoint.infty ∧ Function.leftLim (fun s ↦ X₁ s ω) t ≠ OnePoint.infty := by
    have hp := hX₁path ω
    have hnat : ∃ n : ℕ, t ≤ (n : ℝ≥0) := by
      refine ⟨⌈(t : ℝ)⌉₊, ?_⟩
      rw [← NNReal.coe_le_coe]
      exact Nat.le_ceil (t : ℝ)
    obtain ⟨n, hn⟩ := hnat
    constructor
    · intro ht
      exact hout_int hω n (hp.absorbing t (Or.inl ht) (n : ℝ≥0) hn)
    · intro ht
      exact hout_int hω n (hp.absorbing t (Or.inr ht) (n : ℝ≥0) hn)
  have hSne : Nonempty S := by
    have hc : P {ω | X 0 ω = OnePoint.infty} = 0 := by
      simpa [ae_iff] using h0
    have hcompl : P {ω | X 0 ω ≠ OnePoint.infty} = 1 := by
      have hset : {ω | X 0 ω ≠ OnePoint.infty} = {ω | X 0 ω = OnePoint.infty}ᶜ := by
        ext ω
        simp
      rw [hset, prob_compl_eq_one_iff (s := {ω | X 0 ω = OnePoint.infty}) (hXm 0 hmeasInf), hc]
    have hpos : P {ω | X 0 ω ≠ OnePoint.infty} ≠ 0 := by simp [hcompl]
    obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero hpos
    obtain ⟨y, -⟩ := exists_eq_coe_of_ne_infty (z := X 0 ω₀) hω₀
    exact ⟨y⟩
  let a : S := Classical.choice hSne
  have hcoeEmb : MeasurableEmbedding ((↑) : S → OnePoint S) :=
    OnePoint.isOpenEmbedding_coe.measurableEmbedding
  obtain ⟨r, hr_meas, hr_coe⟩ :=
    hcoeEmb.exists_measurable_extend (g := id) measurable_id (fun _ ↦ ⟨a⟩)
  have hr_coe_apply (y : S) : r (y : OnePoint S) = y := congrFun hr_coe y
  let X₂ : ℝ≥0 → Ω → S := fun t ↦ N.piecewise (fun _ ↦ a) (fun ω ↦ r (X₁ t ω))
  refine ⟨X₂, fun t ↦ ?_, fun ω ↦ ?_, fun t ↦ ?_⟩
  · exact measurable_const.piecewise hNmeas (hr_meas.comp (hX₁m t))
  · by_cases hω : ω ∈ N
    · have hconst : (fun s ↦ X₂ s ω) = fun _ ↦ a := by
        funext s
        simp [X₂, hω]
      rw [hconst]
      exact IsCadlag.const
    · have hEq : (fun s ↦ X₂ s ω) = fun s ↦ r (X₁ s ω) := by
        funext s
        simp [X₂, hω]
      rw [hEq]
      exact isCadlag_retraction_of_isFellerPath (hX₁path ω) (hout_all hω) hr_coe_apply
  · filter_upwards [hX₁ver t, measure_eq_zero_iff_ae_notMem.1 hNzero] with ω h1 h2
    rw [h1]
    have hX₂ : X₂ t ω = r (X₁ t ω) := by simp [X₂, h2]
    rw [hX₂]
    obtain ⟨y, hy⟩ := exists_eq_coe_of_ne_infty (hout_all h2 t).1
    rw [hy, hr_coe_apply y]

end Kallenberg.Internal.Feller
