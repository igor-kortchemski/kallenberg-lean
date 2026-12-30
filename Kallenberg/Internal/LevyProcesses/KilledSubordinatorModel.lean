/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.InfiniteDivisibility
public import Kallenberg.Internal.LevyProcesses.CadlagRegularization
public import Kallenberg.Internal.LevyProcesses.EuclideanLine
public import Kallenberg.Internal.LevyProcesses.ConditionalIncrements
public import Kallenberg.Internal.LevyProcesses.ExponentialRate

/-! # A killed subordinator with given one-dimensional laws

Let `X` be a non-decreasing right-continuous process in `[0, ∞]` which satisfies the condition of
[kallenberg2021], Lemma 16.13, on the conditional laws of its increments. Then
`P(X_t < ∞) = exp (-q t)` for some `q ≥ 0`, and the laws of `X_t` given `X_t < ∞` form a convolution
semigroup, which is the one of a subordinator.

* `exists_killed_subordinator_model`: this subordinator, killed at an independent exponential time
  of rate `q`, has the same one-dimensional laws as `X` at the times `N⁻¹`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.LevyProcesses

section ForwardBasics

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ≥0∞}

/-- The survival probability `P(X_t < ∞)` is multiplicative in the time parameters under the
conditional increment law condition. -/
private lemma survival_mul_of_condExp
    (hXm : ∀ t, Measurable (X t)) (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω)
    (hC : ∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B})
    {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) :
    P {ω | X (s + t) ω < ∞} = P {ω | X s ω < ∞} * P {ω | X t ω < ∞} := by
  let F : Set Ω := {ω | X s ω < ∞}
  let E : Set Ω := {ω | X (s + t) ω - X s ω ∈ Set.Iio (⊤ : ℝ≥0∞)}
  have hB : MeasurableSet (Set.Iio (⊤ : ℝ≥0∞)) := measurableSet_Iio
  have hint := measure_inter_sub_mem_eq_mul_of_condExp hXm hC hs ht hB (A := Set.univ)
    MeasurableSet.univ
  simp only [Set.univ_inter] at hint
  have hXt : {ω | X t ω ∈ Set.Iio (⊤ : ℝ≥0∞)} = {ω | X t ω < ∞} := rfl
  rw [hXt] at hint
  have hset : {ω | X (s + t) ω < ∞} =ᵐ[P] F ∩ E := by
    filter_upwards [hmono] with ω hω
    refine propext ?_
    simp only [F, E, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro hlt
      refine ⟨lt_of_le_of_lt (hω (le_add_of_nonneg_right zero_le)) hlt, ?_⟩
      exact lt_of_le_of_lt tsub_le_self hlt
    · rintro ⟨hFs, hE⟩
      have hle : X s ω ≤ X (s + t) ω := hω (le_add_of_nonneg_right zero_le)
      have hadd : X s ω + (X (s + t) ω - X s ω) = X (s + t) ω := add_tsub_cancel_of_le hle
      rw [← hadd]
      exact ENNReal.add_lt_top.mpr ⟨hFs, hE⟩
  rw [measure_congr hset, hint]

/-- Right-continuity at `0` with `X_0 = 0` makes the survival probability tend to `1` at `0`. -/
private lemma tendsto_survival_zero
    (hXm : ∀ t, Measurable (X t))
    (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) :
    Tendsto (fun t : ℝ≥0 => P.real {ω | X t ω < ∞}) (𝓝[>] 0) (𝓝 1) := by
  have hFm : ∀ t : ℝ≥0, MeasurableSet {ω : Ω | X t ω < ∞} :=
    fun t => measurableSet_lt (hXm t) measurable_const
  have hmeas : ∀ t : ℝ≥0, Set.indicator {ω : Ω | X t ω < ∞} (fun _ => (1 : ℝ)) =
      (fun ω => Set.indicator {ω : Ω | X t ω < ∞} (fun _ => (1 : ℝ)) ω) := fun _ => rfl
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 =>
      Set.indicator {ω' | X t ω' < ∞} (fun _ => (1 : ℝ)) ω) (𝓝[>] 0) (𝓝 1) := by
    filter_upwards [hright, hzero] with ω hrightω hzeroω
    have hcontR : Tendsto (fun t : ℝ≥0 => X t ω) (𝓝[>] 0) (𝓝 (X 0 ω)) := hrightω 0
    have hcont0 : Tendsto (fun t : ℝ≥0 => X t ω) (𝓝[>] 0) (𝓝 0) := by
      simpa [hzeroω] using hcontR
    have hev : ∀ᶠ t in (𝓝[>] (0 : ℝ≥0)), X t ω < ∞ :=
      hcont0.eventually (isOpen_Iio.mem_nhds (by simp : (0 : ℝ≥0∞) ∈ Set.Iio (⊤ : ℝ≥0∞)))
    have heq : (fun t : ℝ≥0 => Set.indicator {ω' | X t ω' < ∞} (fun _ => (1 : ℝ)) ω)
        =ᶠ[𝓝[>] 0] (fun _ => (1 : ℝ)) := by
      filter_upwards [hev] with t ht
      rw [Set.indicator_apply]
      exact ite_eq_left ht
    exact tendsto_const_nhds.congr' heq.symm
  have hF_meas : ∀ᶠ t in (𝓝[>] (0 : ℝ≥0)), AEStronglyMeasurable
      (fun ω => Set.indicator {ω' | X t ω' < ∞} (fun _ => (1 : ℝ)) ω) P := by
    refine Eventually.of_forall fun t => ?_
    exact ((measurable_const (a := (1 : ℝ))).indicator (hFm t)).aestronglyMeasurable
  have hbound : ∀ᶠ t in (𝓝[>] (0 : ℝ≥0)), ∀ᵐ ω ∂P,
      ‖Set.indicator {ω' | X t ω' < ∞} (fun _ => (1 : ℝ)) ω‖ ≤ (fun _ : Ω => (1 : ℝ)) ω := by
    refine Eventually.of_forall fun t => ?_
    filter_upwards with ω
    by_cases h : ω ∈ {ω' : Ω | X t ω' < ∞} <;> simp [Set.indicator, h]
  have hbound_int : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const 1
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (μ := P) (l := (𝓝[>] (0 : ℝ≥0))) (F := fun t ω =>
      Set.indicator {ω' | X t ω' < ∞} (fun _ => (1 : ℝ)) ω) (f := fun _ => (1 : ℝ))
    (bound := fun _ => (1 : ℝ)) hF_meas hbound hbound_int hlim
  have hval : ∀ t : ℝ≥0, ∫ ω, Set.indicator {ω' | X t ω' < ∞} (fun _ => (1 : ℝ)) ω ∂P =
      P.real {ω | X t ω < ∞} := fun t => integral_indicator_one (hFm t)
  simp only [hval] at hDCT
  have h1 : ∫ ω : Ω, (1 : ℝ) ∂P = 1 := by simp
  rwa [h1] at hDCT

end ForwardBasics

section ConvolutionSemigroup

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ≥0∞}

/-- Each value `X s` of a process is measurable for the σ-field at time `s` of the induced
filtration. -/
lemma measurable_induced_self (hXm : ∀ t, Measurable (X t)) (s : ℝ≥0) :
    Measurable[Filtration.induced X hXm s] (X s) := by
  have hle : MeasurableSpace.comap (X s) inferInstance ≤ Filtration.induced X hXm s := by
    change MeasurableSpace.comap (X s) inferInstance ≤
      ⨆ r, ⨆ (_ : r ≤ s), MeasurableSpace.comap (X r) inferInstance
    exact le_iSup₂_of_le s le_rfl le_rfl
  exact Measurable.of_comap_le hle

/-- The finite part of the law of `X t`, as a measure on `ℝ¹` through `toEuclideanOne`. -/
private noncomputable def finiteLaw (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ≥0∞) (t : ℝ≥0) :
    Measure (EuclideanSpace ℝ (Fin 1)) :=
  (P.restrict {ω | X t ω < ∞}).map (fun ω => toEuclideanOne ((X t ω).toReal))

omit [IsProbabilityMeasure P] in
private lemma finiteLaw_univ (hXm : ∀ t, Measurable (X t)) (t : ℝ≥0) :
    finiteLaw P X t Set.univ = P {ω | X t ω < ∞} := by
  unfold finiteLaw
  have hf : Measurable (fun ω : Ω => toEuclideanOne ((X t ω).toReal)) :=
    measurable_toEuclideanOne.comp (ENNReal.measurable_toReal.comp (hXm t))
  rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ]
  simp

omit [IsProbabilityMeasure P] in
private lemma finiteLaw_compl_nonnegOrthant (hXm : ∀ t, Measurable (X t)) (t : ℝ≥0) :
    finiteLaw P X t (nonnegOrthant 1)ᶜ = 0 := by
  unfold finiteLaw
  have hf : Measurable (fun ω : Ω => toEuclideanOne ((X t ω).toReal)) :=
    measurable_toEuclideanOne.comp (ENNReal.measurable_toReal.comp (hXm t))
  have hB : MeasurableSet (nonnegOrthant 1)ᶜ := (measurableSet_nonnegOrthant 1).compl
  rw [Measure.map_apply hf hB, Measure.restrict_apply (hf hB)]
  have hempty : (fun ω : Ω => toEuclideanOne ((X t ω).toReal)) ⁻¹' (nonnegOrthant 1)ᶜ = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, nonnegOrthant,
      not_forall, not_le]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      exact absurd hi (not_lt.mpr ENNReal.toReal_nonneg)
    · intro h
      exact h.elim
  rw [hempty, Set.empty_inter]
  simp

/-- The finite-part laws form a convolution semigroup when the integrated form of the conditional
increment law holds. -/
private lemma finiteLaw_conv (hXm : ∀ t, Measurable (X t))
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω)
    (hC : ∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B})
    {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) :
    finiteLaw P X (s + t) = (finiteLaw P X s).conv (finiteLaw P X t) := by
  classical
  let F : ℝ≥0 → Set Ω := fun r => {ω | X r ω < ∞}
  let D : Ω → ℝ≥0∞ := fun ω => X (s + t) ω - X s ω
  let η : ℝ≥0 → Measure ℝ≥0∞ := fun r => (P.restrict (F r)).map (X r)
  let μ : ℝ≥0 → Measure ℝ≥0∞ := fun r => P.map (X r)
  let α : Set ℝ≥0∞ := Set.Iio (⊤ : ℝ≥0∞)
  let pairD : Ω → ℝ≥0∞ × ℝ≥0∞ := fun ω => (X s ω, D ω)
  have hpairD : Measurable pairD := (hXm s).prodMk ((hXm (s + t)).sub (hXm s))
  let κ : Measure (ℝ≥0∞ × ℝ≥0∞) := (P.restrict (F s)).map pairD
  have hFs : MeasurableSet (F s) := measurableSet_lt (hXm s) measurable_const
  have hα : MeasurableSet α := measurableSet_Iio
  have hDm : Measurable D := (hXm (s + t)).sub (hXm s)
  have hκ : (η s).prod (μ t) = κ := by
    refine Measure.prod_eq ?_
    intro U V hU hV
    have hUV : MeasurableSet (U ×ˢ V) := hU.prod hV
    have hpre : MeasurableSet (pairD ⁻¹' (U ×ˢ V)) := hpairD hUV
    have hκval : κ (U ×ˢ V) = P (F s ∩ pairD ⁻¹' (U ×ˢ V)) := by
      rw [show κ = (P.restrict (F s)).map pairD from rfl, Measure.map_apply hpairD hUV,
        Measure.restrict_apply hpre, Set.inter_comm]
    rw [hκval]
    have hset : F s ∩ pairD ⁻¹' (U ×ˢ V) = (X s ⁻¹' U) ∩ F s ∩ (D ⁻¹' V) := by
      ext ω
      simp only [F, pairD, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
      tauto
    rw [hset]
    have hUind : MeasurableSet[Filtration.induced X hXm s] (X s ⁻¹' U) :=
      (measurable_induced_self hXm s) hU
    have hint := measure_inter_sub_mem_eq_mul_of_condExp hXm hC hs ht hV hUind
    have hset2 : (X s ⁻¹' U) ∩ F s ∩ D ⁻¹' V =
        (X s ⁻¹' U) ∩ {ω | X s ω < ∞} ∩ {ω | X (s + t) ω - X s ω ∈ V} := rfl
    have hgoal : P ((X s ⁻¹' U) ∩ F s ∩ D ⁻¹' V) =
        P ((X s ⁻¹' U) ∩ F s) * P {ω | X t ω ∈ V} := by
      rw [hset2, show F s = {ω | X s ω < ∞} from rfl]
      exact hint
    rw [hgoal]
    congr 1
    · rw [show η s = (P.restrict (F s)).map (X s) from rfl, Measure.map_apply (hXm s) hU,
        Measure.restrict_apply ((hXm s) hU)]
    · rw [show μ t = P.map (X t) from rfl, Measure.map_apply (hXm t) hV]
      rfl
  have hμr : ∀ r : ℝ≥0, (μ r).restrict α = η r := by
    intro r
    rw [show μ r = P.map (X r) from rfl, show η r = (P.restrict (F r)).map (X r) from rfl,
      Measure.restrict_map (hXm r) hα]
    rw [show (X r) ⁻¹' α = F r from rfl]
  have hκr : κ.restrict (Set.univ ×ˢ α) = (η s).prod (η t) := by
    rw [← hκ, ← Measure.prod_restrict]
    simp only [Measure.restrict_univ, hμr t]
  have hset : F (s + t) =ᵐ[P] F s ∩ D ⁻¹' α := by
    filter_upwards [hmono] with ω hω
    refine propext ?_
    simp only [F, α, D, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio]
    constructor
    · intro hlt
      refine ⟨lt_of_le_of_lt (hω (le_add_of_nonneg_right zero_le)) hlt, ?_⟩
      exact lt_of_le_of_lt tsub_le_self hlt
    · rintro ⟨hFs, hD⟩
      have hle : X s ω ≤ X (s + t) ω := hω (le_add_of_nonneg_right zero_le)
      have hadd : X s ω + (X (s + t) ω - X s ω) = X (s + t) ω := add_tsub_cancel_of_le hle
      rw [← hadd]
      exact ENNReal.add_lt_top.mpr ⟨hFs, hD⟩
  let Fmap : ℝ≥0∞ × ℝ≥0∞ → EuclideanSpace ℝ (Fin 1) :=
    fun p => toEuclideanOne (p.1.toReal + p.2.toReal)
  have hFmap : Measurable Fmap :=
    measurable_toEuclideanOne.comp ((ENNReal.measurable_toReal.comp measurable_fst).add
      (ENNReal.measurable_toReal.comp measurable_snd))
  have hmap_eq : finiteLaw P X (s + t) = (κ.restrict (Set.univ ×ˢ α)).map Fmap := by
    have hpreα : MeasurableSet (pairD ⁻¹' (Set.univ ×ˢ α)) := hpairD (MeasurableSet.univ.prod hα)
    have hκr' : κ.restrict (Set.univ ×ˢ α) =
        (P.restrict (F s ∩ D ⁻¹' α)).map pairD := by
      rw [show κ = (P.restrict (F s)).map pairD from rfl,
        Measure.restrict_map hpairD (MeasurableSet.univ.prod hα)]
      congr 1
      rw [Measure.restrict_restrict hpreα]
      congr 1
      ext ω
      simp [pairD, and_comm]
    have hmap1 : (P.restrict (F s ∩ D ⁻¹' α)).map (fun ω : Ω => Fmap (pairD ω)) =
        (P.restrict (F s ∩ D ⁻¹' α)).map (fun ω : Ω => toEuclideanOne ((X (s + t) ω).toReal)) := by
      apply Measure.map_congr
      filter_upwards [ae_restrict_of_ae hmono,
        ae_restrict_mem (hFs.inter (hDm hα))] with ω hω hmem
      have hle : X s ω ≤ X (s + t) ω := hω (le_add_of_nonneg_right zero_le)
      have hadd : X s ω + D ω = X (s + t) ω := add_tsub_cancel_of_le hle
      have hto : (X s ω).toReal + (D ω).toReal = (X (s + t) ω).toReal := by
        rw [← hadd, ENNReal.toReal_add (ne_of_lt hmem.1) (ne_of_lt hmem.2)]
      simp only [Fmap, pairD, hto]
    calc finiteLaw P X (s + t)
        = (P.restrict (F (s + t))).map (fun ω : Ω => toEuclideanOne ((X (s + t) ω).toReal)) := rfl
      _ = (P.restrict (F s ∩ D ⁻¹' α)).map
            (fun ω : Ω => toEuclideanOne ((X (s + t) ω).toReal)) := by
          rw [Measure.restrict_congr_set hset]
      _ = (P.restrict (F s ∩ D ⁻¹' α)).map (fun ω : Ω => Fmap (pairD ω)) := hmap1.symm
      _ = ((P.restrict (F s ∩ D ⁻¹' α)).map pairD).map Fmap := by
          rw [Measure.map_map hFmap hpairD]
          rfl
      _ = (κ.restrict (Set.univ ×ˢ α)).map Fmap := by rw [hκr']
  let φ : ℝ≥0∞ → EuclideanSpace ℝ (Fin 1) := fun x => toEuclideanOne x.toReal
  have hφ : Measurable φ := measurable_toEuclideanOne.comp ENNReal.measurable_toReal
  have hνmap : finiteLaw P X s = (η s).map φ := by
    rw [show finiteLaw P X s = (P.restrict (F s)).map
          (fun ω => toEuclideanOne ((X s ω).toReal)) from rfl,
      show η s = (P.restrict (F s)).map (X s) from rfl, Measure.map_map hφ (hXm s)]
    rfl
  have hνmap_t : finiteLaw P X t = (η t).map φ := by
    rw [show finiteLaw P X t = (P.restrict (F t)).map
          (fun ω => toEuclideanOne ((X t ω).toReal)) from rfl,
      show η t = (P.restrict (F t)).map (X t) from rfl, Measure.map_map hφ (hXm t)]
    rfl
  have hconv : (finiteLaw P X s).conv (finiteLaw P X t) = ((η s).prod (η t)).map Fmap := by
    have hcomp : ((fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => p.1 + p.2) ∘
        Prod.map φ φ) = Fmap := by
      funext p
      simp only [Function.comp_apply, Fmap, φ]
      exact (toEuclideanOne_add p.1.toReal p.2.toReal).symm
    calc (finiteLaw P X s).conv (finiteLaw P X t)
        = ((finiteLaw P X s).prod (finiteLaw P X t)).map
            (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => p.1 + p.2) := rfl
      _ = (((η s).prod (η t)).map (Prod.map φ φ)).map
            (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => p.1 + p.2) := by
          rw [hνmap, hνmap_t, ← Measure.map_prod_map (η s) (η t) hφ hφ]
      _ = ((η s).prod (η t)).map ((fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
            p.1 + p.2) ∘ Prod.map φ φ) := by
          rw [Measure.map_map (by fun_prop) (hφ.prodMap hφ)]
      _ = ((η s).prod (η t)).map Fmap := by rw [hcomp]
  rw [hmap_eq, hκr, ← hconv]

end ConvolutionSemigroup

section NormalizedLaw

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ≥0∞}

private lemma survival_real_mul
    (hXm : ∀ t, Measurable (X t)) (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω)
    (hC : ∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B})
    {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) :
    P.real {ω | X (s + t) ω < ∞} =
      P.real {ω | X s ω < ∞} * P.real {ω | X t ω < ∞} := by
  have h := survival_mul_of_condExp hXm hmono hC hs ht
  change (P {ω | X (s + t) ω < ∞}).toReal =
    (P {ω | X s ω < ∞}).toReal * (P {ω | X t ω < ∞}).toReal
  rw [h, ENNReal.toReal_mul]

private lemma survival_real_zero
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) :
    P.real {ω | X 0 ω < ∞} = 1 := by
  have hset : {ω : Ω | X 0 ω < ∞} =ᵐ[P] Set.univ := by
    filter_upwards [hzero] with ω hω
    simp [hω]
  have hmeas : P {ω : Ω | X 0 ω < ∞} = 1 := by
    rw [measure_congr hset, measure_univ]
  simp [Measure.real, hmeas]

/-- Under the conditional increment law condition, the survival probability is `exp (-q t)` for
some `q ≥ 0`. -/
private lemma exists_survival_rate
    (hXm : ∀ t, Measurable (X t)) (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hC : ∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B}) :
    ∃ q : ℝ≥0, ∀ t : ℝ≥0, 0 < t → P.real {ω | X t ω < ∞} = Real.exp (-(q : ℝ) * (t : ℝ)) :=
  exists_rate_of_multiplicative_continuous (fun t => P.real {ω | X t ω < ∞})
    (survival_real_zero hzero) (fun _ ↦ measureReal_le_one)
    (fun _ _ hs ht => survival_real_mul hXm hmono hC hs ht)
    (tendsto_survival_zero hXm hright hzero)

private lemma survival_ne_zero_of_pos
    (hXm : ∀ t, Measurable (X t)) (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hC : ∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B})
    {t : ℝ≥0} (ht : 0 < t) :
    P {ω | X t ω < ∞} ≠ 0 := by
  obtain ⟨q, hq⟩ := exists_survival_rate hXm hmono hright hzero hC
  have hposR : (0 : ℝ) < P.real {ω | X t ω < ∞} := by
    rw [hq t ht]
    exact Real.exp_pos _
  have hpos : (0 : ℝ≥0∞) < P {ω | X t ω < ∞} := (ENNReal.toReal_pos_iff.mp hposR).1
  exact ne_of_gt hpos

private lemma isFiniteMeasure_finiteLaw (hXm : ∀ t, Measurable (X t)) (t : ℝ≥0) :
    IsFiniteMeasure (finiteLaw P X t) := by
  refine ⟨?_⟩
  rw [finiteLaw_univ hXm t]
  exact measure_lt_top P _

omit [IsProbabilityMeasure P] in
private lemma convPower_one_eq {E : Type*} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (μ : Measure E) [SFinite μ] : μ.convPower 1 = μ := by
  rw [Measure.convPower]
  exact Measure.dirac_zero_conv μ

/-- The law of `X t` conditioned on `{X t < ∞}`, as a measure on `ℝ¹`. -/
private noncomputable def normalizedLaw (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ≥0∞) (t : ℝ≥0) :
    Measure (EuclideanSpace ℝ (Fin 1)) :=
  (P {ω | X t ω < ∞})⁻¹ • finiteLaw P X t

private lemma normalizedLaw_univ (hXm : ∀ t, Measurable (X t)) (t : ℝ≥0)
    (hne : P {ω | X t ω < ∞} ≠ 0) :
    normalizedLaw P X t Set.univ = 1 := by
  rw [normalizedLaw, Measure.smul_apply, finiteLaw_univ hXm t, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hne (measure_ne_top P _)

private lemma isProbabilityMeasure_normalizedLaw (hXm : ∀ t, Measurable (X t)) (t : ℝ≥0)
    (hne : P {ω | X t ω < ∞} ≠ 0) :
    IsProbabilityMeasure (normalizedLaw P X t) :=
  ⟨normalizedLaw_univ hXm t hne⟩

omit [IsProbabilityMeasure P] in
private lemma normalizedLaw_compl_nonnegOrthant (hXm : ∀ t, Measurable (X t)) (t : ℝ≥0) :
    normalizedLaw P X t (nonnegOrthant 1)ᶜ = 0 := by
  rw [normalizedLaw, Measure.smul_apply, smul_eq_mul,
    finiteLaw_compl_nonnegOrthant hXm t, mul_zero]

private lemma normalizedLaw_conv (hXm : ∀ t, Measurable (X t))
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hC : ∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B})
    {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t) :
    normalizedLaw P X (s + t) = (normalizedLaw P X s).conv (normalizedLaw P X t) := by
  have hconv := finiteLaw_conv hXm hmono hC hs ht
  have hmul := survival_mul_of_condExp hXm hmono hC hs ht
  have hsne : P {ω | X s ω < ∞} ≠ 0 :=
    survival_ne_zero_of_pos hXm hmono hright hzero hC hs
  have htne : P {ω | X t ω < ∞} ≠ 0 :=
    survival_ne_zero_of_pos hXm hmono hright hzero hC ht
  have hstne : P {ω | X (s + t) ω < ∞} ≠ 0 := by
    rw [hmul]
    exact mul_ne_zero hsne (by
      intro h0
      exact htne h0)
  have : IsFiniteMeasure (finiteLaw P X s) := isFiniteMeasure_finiteLaw hXm s
  have : IsFiniteMeasure (finiteLaw P X t) := isFiniteMeasure_finiteLaw hXm t
  have : IsFiniteMeasure (finiteLaw P X (s + t)) := isFiniteMeasure_finiteLaw hXm (s + t)
  have : IsProbabilityMeasure (normalizedLaw P X s) := isProbabilityMeasure_normalizedLaw hXm s hsne
  have : IsProbabilityMeasure (normalizedLaw P X t) := isProbabilityMeasure_normalizedLaw hXm t htne
  have : IsProbabilityMeasure (normalizedLaw P X (s + t)) :=
    isProbabilityMeasure_normalizedLaw hXm (s + t) hstne
  calc normalizedLaw P X (s + t)
      = (P {ω | X (s + t) ω < ∞})⁻¹ • finiteLaw P X (s + t) := rfl
    _ = (P {ω | X (s + t) ω < ∞})⁻¹ • ((finiteLaw P X s).conv (finiteLaw P X t)) := by rw [hconv]
    _ = ((P {ω | X s ω < ∞}) * P {ω | X t ω < ∞})⁻¹ •
          ((finiteLaw P X s).conv (finiteLaw P X t)) := by rw [hmul]
    _ = ((P {ω | X s ω < ∞})⁻¹ * (P {ω | X t ω < ∞})⁻¹) •
          ((finiteLaw P X s).conv (finiteLaw P X t)) := by
        rw [ENNReal.mul_inv (Or.inl hsne) (Or.inl (measure_ne_top P _))]
    _ = (P {ω | X s ω < ∞})⁻¹ •
          ((P {ω | X t ω < ∞})⁻¹ • ((finiteLaw P X s).conv (finiteLaw P X t))) := by
        rw [← smul_smul]
    _ = (P {ω | X s ω < ∞})⁻¹ •
          ((finiteLaw P X s).conv ((P {ω | X t ω < ∞})⁻¹ • finiteLaw P X t)) := by
        rw [← Measure.conv_smul_right]
    _ = ((P {ω | X s ω < ∞})⁻¹ • finiteLaw P X s).conv
          ((P {ω | X t ω < ∞})⁻¹ • finiteLaw P X t) := by
        rw [← Measure.conv_smul_left]
    _ = (normalizedLaw P X s).conv (normalizedLaw P X t) := rfl

/-- Powers of the normalized finite-part law. -/
private lemma normalizedLaw_convPower (hXm : ∀ t, Measurable (X t))
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hC : ∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B})
    {t : ℝ≥0} (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k) :
    (normalizedLaw P X t).convPower k = normalizedLaw P X ((k : ℝ≥0) * t) := by
  have hne : P {ω | X t ω < ∞} ≠ 0 :=
    survival_ne_zero_of_pos hXm hmono hright hzero hC ht
  have : IsProbabilityMeasure (normalizedLaw P X t) :=
    isProbabilityMeasure_normalizedLaw hXm t hne
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => rw [convPower_one_eq]; simp
      | succ m =>
          have hmpos : (0 : ℝ≥0) < ((m + 1 : ℕ) : ℝ≥0) * t :=
            mul_pos (by exact_mod_cast Nat.succ_pos m) ht
          change (normalizedLaw P X t).convPower ((m + 1) + 1) =
            normalizedLaw P X (((m + 2 : ℕ) : ℝ≥0) * t)
          rw [Measure.convPower, ih (by omega : 1 ≤ m + 1),
            ← normalizedLaw_conv hXm hmono hright hzero hC hmpos ht]
          congr 1
          push_cast
          ring

/-- The law of `X 1` conditioned on `{X 1 < ∞}` is infinitely divisible. -/
private lemma normalizedLaw_isInfinitelyDivisible (hXm : ∀ t, Measurable (X t))
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hC : ∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B}) :
    (normalizedLaw P X 1).IsInfinitelyDivisible := by
  intro n hn
  have hnpos : 0 < n := Nat.pos_of_ne_zero hn
  have hn0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  have hne : P {ω | X ((n : ℝ≥0)⁻¹) ω < ∞} ≠ 0 :=
    survival_ne_zero_of_pos hXm hmono hright hzero hC (inv_pos.mpr (by exact_mod_cast hnpos))
  refine ⟨normalizedLaw P X ((n : ℝ≥0)⁻¹),
    isProbabilityMeasure_normalizedLaw hXm _ hne, ?_⟩
  rw [normalizedLaw_convPower hXm hmono hright hzero hC
    (inv_pos.mpr (by exact_mod_cast hnpos)) (by omega : 1 ≤ n)]
  congr 1
  rw [mul_inv_cancel₀ hn0]

end NormalizedLaw

section LevyProcessModel

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ≥0∞}

/-- Under the integrated form of the conditional increment law, there is a Lévy process in `ℝ¹`
whose time-`1` law is the normalized finite-part law of `X 1`, and whose values are almost surely
in the nonnegative orthant. -/
private lemma exists_levyProcess_normalizedLaw
    (hXm : ∀ t, Measurable (X t)) (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hC : ∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B}) :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀)
      (V : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin 1)),
      IsProbabilityMeasure P₀ ∧ (∀ t, Measurable (V t)) ∧ IsLevyProcess V P₀ ∧
        P₀.map (V 1) = normalizedLaw P X 1 ∧
        ∀ t, ∀ᵐ ω ∂P₀, V t ω ∈ nonnegOrthant 1 := by
  have hne : P {ω | X 1 ω < ∞} ≠ 0 :=
    survival_ne_zero_of_pos hXm hmono hright hzero hC (by norm_num)
  let ρ : Measure (EuclideanSpace ℝ (Fin 1)) := normalizedLaw P X 1
  have hprob : IsProbabilityMeasure ρ := isProbabilityMeasure_normalizedLaw hXm 1 hne
  have hdiv : ρ.IsInfinitelyDivisible :=
    normalizedLaw_isInfinitelyDivisible hXm hmono hright hzero hC
  have htfae := isInfinitelyDivisible_tfae (Ω := EuclideanSpace ℝ (Fin 1)) (P := ρ)
    (ξ := id) aemeasurable_id
  have hdiv' : (ρ.map id).IsInfinitelyDivisible := by simpa using hdiv
  obtain ⟨Ω₀, m₀, P₀, V, hP₀, hVm, hVlevy, hident⟩ := (htfae.out 1 3).mp hdiv'
  have hlaw : P₀.map (V 1) = ρ := by
    have h := hident.map_eq
    rw [Measure.map_id] at h
    exact h.symm
  have hNc : MeasurableSet (nonnegOrthant 1)ᶜ := (measurableSet_nonnegOrthant 1).compl
  have hρsupp : ρ (nonnegOrthant 1)ᶜ = 0 := normalizedLaw_compl_nonnegOrthant hXm 1
  have hsuppV1 : ∀ᵐ ω ∂P₀, V 1 ω ∈ nonnegOrthant 1 := by
    have hmap : P₀ ((V 1) ⁻¹' (nonnegOrthant 1)ᶜ) = 0 := by
      have h := hρsupp
      rw [← hlaw, Measure.map_apply (hVm 1) hNc] at h
      exact h
    rw [ae_iff]
    exact hmap
  have hsuppV : ∀ t, ∀ᵐ ω ∂P₀, V t ω ∈ nonnegOrthant 1 :=
    (ae_mem_nonnegOrthant_one_iff_of_isLevyProcess hVlevy).mp hsuppV1
  exact ⟨Ω₀, m₀, P₀, V, hP₀, hVm, hVlevy, hlaw, hsuppV⟩

end LevyProcessModel

section LawsAtRationalTimes

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ≥0∞}

private lemma laplaceTransform_conv
    (μ ν : Measure (EuclideanSpace ℝ (Fin 1))) [SFinite μ] [SFinite ν]
    (u : EuclideanSpace ℝ (Fin 1)) :
    laplaceTransform (μ.conv ν) u = laplaceTransform μ u * laplaceTransform ν u := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => Real.exp (-inner ℝ u x)) := by fun_prop
  have hconv : laplaceTransform (μ.conv ν) u =
      ∫ p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        Real.exp (-inner ℝ u (p.1 + p.2)) ∂(μ.prod ν) := by
    unfold laplaceTransform
    rw [show μ.conv ν = (μ.prod ν).map
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => p.1 + p.2) from rfl,
      integral_map (by fun_prop) hcont.aestronglyMeasurable]
  rw [hconv]
  have hsplit : (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      Real.exp (-inner ℝ u (p.1 + p.2))) =
      fun p => (fun x => Real.exp (-inner ℝ u x)) p.1 * (fun y => Real.exp (-inner ℝ u y)) p.2 := by
    funext p
    rw [inner_add_right, neg_add, Real.exp_add]
  rw [hsplit]
  exact integral_prod_mul (fun x : EuclideanSpace ℝ (Fin 1) => Real.exp (-inner ℝ u x))
    (fun y : EuclideanSpace ℝ (Fin 1) => Real.exp (-inner ℝ u y))

private lemma laplaceTransform_convPower
    (μ : Measure (EuclideanSpace ℝ (Fin 1))) [SFinite μ]
    (u : EuclideanSpace ℝ (Fin 1)) (k : ℕ) :
    laplaceTransform (μ.convPower k) u = (laplaceTransform μ u) ^ k := by
  have hS : ∀ k : ℕ, SFinite (μ.convPower k) := by
    intro k
    induction k with
    | zero => rw [Measure.convPower]; infer_instance
    | succ k ih => rw [Measure.convPower]; infer_instance
  induction k with
  | zero =>
      rw [Measure.convPower]
      simp [laplaceTransform]
  | succ k ih =>
      rw [Measure.convPower, laplaceTransform_conv, ih, pow_succ]

private lemma eq_of_pow_eq_pow_of_nonneg {a b : ℝ} {n : ℕ} (hn : 0 < n)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ n = b ^ n) : a = b := by
  have hrpow : a ^ (n : ℝ) = b ^ (n : ℝ) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact h
  exact (Real.rpow_left_inj ha hb (by exact_mod_cast hn.ne')).mp hrpow

/-- The law of the Lévy process at a rational time equals the normalized finite-part law of the
process `X`. -/
private lemma map_V_rat_eq
    {Ω₀ : Type} {m₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {V : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin 1)}
    (hVm : ∀ t, Measurable (V t)) (hVlevy : IsLevyProcess V P₀)
    (hVsupp : ∀ t, ∀ᵐ ω ∂P₀, V t ω ∈ nonnegOrthant 1)
    (hXm : ∀ t, Measurable (X t)) (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hC : ∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B})
    (hlaw1 : P₀.map (V 1) = normalizedLaw P X 1)
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    P₀.map (V ((p : ℝ≥0) * (q : ℝ≥0)⁻¹)) =
      normalizedLaw P X ((p : ℝ≥0) * (q : ℝ≥0)⁻¹) := by
  have hN : MeasurableSet (nonnegOrthant 1) := measurableSet_nonnegOrthant 1
  have hq0 : (q : ℝ≥0) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hq
  have hqR0 : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hq
  let t0 : ℝ≥0 := (q : ℝ≥0)⁻¹
  have ht0pos : 0 < t0 := inv_pos.mpr (by exact_mod_cast hq)
  have hμprob : IsProbabilityMeasure (P₀.map (V t0)) := inferInstance
  have hne : P {ω | X t0 ω < ∞} ≠ 0 :=
    survival_ne_zero_of_pos hXm hmono hright hzero hC ht0pos
  have hρprob : IsProbabilityMeasure (normalizedLaw P X t0) :=
    isProbabilityMeasure_normalizedLaw hXm t0 hne
  have hμpow : (P₀.map (V t0)).convPower q = P₀.map (V 1) := by
    have h := convPower_map_eval_of_stationary_indep (fun t => (hVm t).aemeasurable)
      hVlevy.zero hVlevy.hasStationaryIncrements hVlevy.hasIndepIncrements q t0
    rw [show (q : ℝ≥0) * t0 = 1 from mul_inv_cancel₀ hq0] at h
    exact h
  have hρpow : (normalizedLaw P X t0).convPower q = normalizedLaw P X 1 := by
    have h := normalizedLaw_convPower hXm hmono hright hzero hC ht0pos
      (k := q) (by omega : 1 ≤ q)
    rw [show (q : ℝ≥0) * t0 = 1 from mul_inv_cancel₀ hq0] at h
    exact h
  have hμsupp : (P₀.map (V t0)) (nonnegOrthant 1)ᶜ = 0 := by
    have h1 := (ae_map_iff (hVm t0).aemeasurable hN).mpr (hVsupp t0)
    have h2 : {x : EuclideanSpace ℝ (Fin 1) | ¬ x ∈ nonnegOrthant 1} = (nonnegOrthant 1)ᶜ := rfl
    rw [← h2]
    exact ae_iff.mp h1
  have hρsupp : (normalizedLaw P X t0) (nonnegOrthant 1)ᶜ = 0 :=
    normalizedLaw_compl_nonnegOrthant hXm t0
  have hL : ∀ u ∈ nonnegOrthant 1,
      laplaceTransform (P₀.map (V t0)) u = laplaceTransform (normalizedLaw P X t0) u := by
    intro u _
    have hpow : (laplaceTransform (P₀.map (V t0)) u) ^ q =
        (laplaceTransform (normalizedLaw P X t0) u) ^ q := by
      rw [← laplaceTransform_convPower, ← laplaceTransform_convPower]
      rw [hμpow, hρpow, hlaw1]
    have hnn1 : 0 ≤ laplaceTransform (P₀.map (V t0)) u := by
      unfold laplaceTransform
      exact integral_nonneg fun x => (Real.exp_pos _).le
    have hnn2 : 0 ≤ laplaceTransform (normalizedLaw P X t0) u := by
      unfold laplaceTransform
      exact integral_nonneg fun x => (Real.exp_pos _).le
    exact eq_of_pow_eq_pow_of_nonneg hq hnn1 hnn2 hpow
  have hroot : P₀.map (V t0) = normalizedLaw P X t0 :=
    Kallenberg.Internal.InfinitelyDivisible.eq_of_laplaceTransform_eq_on_nonnegOrthant hμsupp hρsupp hL
  calc P₀.map (V ((p : ℝ≥0) * (q : ℝ≥0)⁻¹))
      = P₀.map (V ((p : ℝ≥0) * t0)) := rfl
    _ = (P₀.map (V t0)).convPower p :=
        (convPower_map_eval_of_stationary_indep (fun t => (hVm t).aemeasurable)
          hVlevy.zero hVlevy.hasStationaryIncrements hVlevy.hasIndepIncrements p t0).symm
    _ = (normalizedLaw P X t0).convPower p := by rw [hroot]
    _ = normalizedLaw P X ((p : ℝ≥0) * t0) :=
        normalizedLaw_convPower hXm hmono hright hzero hC ht0pos (by omega : 1 ≤ p)

end LawsAtRationalTimes

section CadlagSubordinatorModel

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ≥0∞}

private lemma coe_nnratCast (q : ℚ≥0) : ((q : ℝ≥0) : ℝ) = (q : ℝ) := by
  simp [NNRat.cast_def]

private lemma isLevyProcess_coord
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {V : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin 1)}
    (hV : IsLevyProcess V P') :
    IsLevyProcess (fun t ω => (V t ω) 0) P' := by
  have hcoord : Measurable (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable
  refine ⟨?_, ?_, ?_, ?_⟩
  · filter_upwards [hV.zero] with ω h0; simp [h0]
  · intro s t h
    have hc := (hV.hasStationaryIncrements s t h).comp hcoord
    simpa [Function.comp_def, PiLp.sub_apply] using hc
  · intro n t ht
    have hc := (hV.hasIndepIncrements n t ht).comp
      (fun _ (x : EuclideanSpace ℝ (Fin 1)) => x 0) (fun _ => hcoord)
    simpa [Function.comp_def, PiLp.sub_apply] using hc
  · intro t ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hV.tendstoInMeasure t ε hε) (fun s => zero_le) ?_
    intro s
    refine measure_mono ?_
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine le_trans hω ?_
    rw [edist_eq_enorm_sub, edist_eq_enorm_sub]
    have hsub : (V s ω) 0 - (V t ω) 0 = (V s ω - V t ω) 0 := by simp
    rw [hsub]
    exact PiLp.enorm_apply_le (V s ω - V t ω) 0

private lemma ae_monotone_of_rat_rightContinuous
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {W : ℝ≥0 → Ω' → ℝ}
    (hright : ∀ᵐ ω ∂P', IsRightContinuous fun t => W t ω)
    (hmono_rat : ∀ᵐ ω ∂P', ∀ q : ℚ≥0 × ℚ≥0, q.1 ≤ q.2 → W (q.1 : ℝ≥0) ω ≤ W (q.2 : ℝ≥0) ω) :
    ∀ᵐ ω ∂P', Monotone fun t => W t ω := by
  filter_upwards [hright, hmono_rat] with ω hrightω hratω
  intro s t hst
  rcases lt_or_eq_of_le hst with hlt | rfl
  · obtain ⟨r, hsr, hrt⟩ := exists_rat_btwn (show (s : ℝ) < (t : ℝ) by exact_mod_cast hlt)
    have hrpos : 0 ≤ r := by
      have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.coe_nonneg
      have hsr' : (s : ℝ) < (r : ℝ) := by exact_mod_cast hsr
      exact_mod_cast le_of_lt (lt_of_le_of_lt hs0 hsr')
    let rnn : ℚ≥0 := ⟨r, hrpos⟩
    have hrn_eq : (((rnn : ℝ≥0) : ℝ)) = (r : ℝ) := by
      have := coe_nnratCast rnn
      simpa [rnn] using this
    have hsrR : (s : ℝ) < ((rnn : ℝ≥0) : ℝ) := by rw [hrn_eq]; exact_mod_cast hsr
    have hrtR : (((rnn : ℝ≥0) : ℝ)) < (t : ℝ) := by rw [hrn_eq]; exact_mod_cast hrt
    have h1 : W s ω ≤ W (rnn : ℝ≥0) ω := by
      obtain ⟨u, huanti, hsu, hutend⟩ := Real.exists_seq_rat_strictAnti_tendsto (s : ℝ)
      let qnn : ℕ → ℚ≥0 := fun n =>
        ⟨u n, by exact_mod_cast le_of_lt (lt_of_le_of_lt (show (0:ℝ) ≤ (s:ℝ) from s.coe_nonneg) (hsu n))⟩
      let q : ℕ → ℝ≥0 := fun n => (qnn n : ℝ≥0)
      have hq_coe : ∀ n, (q n : ℝ) = (u n : ℝ) := by
        intro n
        exact (coe_nnratCast (qnn n)).trans (rfl : (qnn n : ℝ) = (u n : ℝ))
      have hq_tend : Tendsto q atTop (𝓝 s) := by
        refine NNReal.tendsto_coe.mp ?_
        have h1 : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (s : ℝ)) := hutend
        refine h1.congr (fun n => ?_)
        exact (hq_coe n).symm
      have hq_tend_gt : Tendsto q atTop (𝓝[>] s) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hq_tend, ?_⟩
        filter_upwards with n
        have : (s : ℝ) < (q n : ℝ) := by rw [hq_coe n]; exact hsu n
        exact_mod_cast this
      have hrt_s : Tendsto (fun t : ℝ≥0 => W t ω) (𝓝[>] s) (𝓝 (W s ω)) := hrightω s
      have hseq : Tendsto (fun n => W (q n) ω) atTop (𝓝 (W s ω)) :=
        hrt_s.comp hq_tend_gt
      have hev : ∀ᶠ n in atTop, qnn n ≤ rnn := by
        have hmem : Set.Iio ((rnn : ℝ≥0) : ℝ) ∈ 𝓝 (s : ℝ) :=
          Iio_mem_nhds hsrR
        filter_upwards [hutend.eventually hmem] with n hn
        rw [hrn_eq] at hn
        exact_mod_cast hn.le
      refine le_of_tendsto_of_tendsto hseq tendsto_const_nhds ?_
      filter_upwards [hev] with n hn
      exact hratω (qnn n, rnn) hn
    have h2 : W (rnn : ℝ≥0) ω ≤ W t ω := by
      obtain ⟨u, huanti, htu, hutend⟩ := Real.exists_seq_rat_strictAnti_tendsto (t : ℝ)
      let qnn : ℕ → ℚ≥0 := fun n =>
        ⟨u n, by exact_mod_cast le_of_lt (lt_of_le_of_lt (show (0:ℝ) ≤ (s:ℝ) from s.coe_nonneg) (lt_trans hsrR (hrtR.trans (htu n))))⟩
      let q : ℕ → ℝ≥0 := fun n => (qnn n : ℝ≥0)
      have hq_coe : ∀ n, (q n : ℝ) = (u n : ℝ) := by
        intro n
        exact (coe_nnratCast (qnn n)).trans (rfl : (qnn n : ℝ) = (u n : ℝ))
      have hq_tend : Tendsto q atTop (𝓝 t) := by
        refine NNReal.tendsto_coe.mp ?_
        refine hutend.congr (fun n => ?_)
        exact (hq_coe n).symm
      have hq_tend_gt : Tendsto q atTop (𝓝[>] t) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hq_tend, ?_⟩
        filter_upwards with n
        have : (t : ℝ) < (q n : ℝ) := by rw [hq_coe n]; exact htu n
        exact_mod_cast this
      have hrt_t : Tendsto (fun t : ℝ≥0 => W t ω) (𝓝[>] t) (𝓝 (W t ω)) := hrightω t
      have hseq : Tendsto (fun n => W (q n) ω) atTop (𝓝 (W t ω)) :=
        hrt_t.comp hq_tend_gt
      have hev : ∀ᶠ n in atTop, rnn ≤ qnn n := by
        filter_upwards with n
        have hlt' : (r : ℝ) < (u n : ℝ) := lt_trans hrtR (by simpa using htu n)
        exact_mod_cast hlt'.le
      refine le_of_tendsto_of_tendsto tendsto_const_nhds hseq ?_
      filter_upwards [hev] with n hn
      exact hratω (rnn, qnn n) hn
    exact le_trans h1 h2
  · exact le_rfl

/-- A càdlàg, almost surely non-decreasing real Lévy process with nonnegative values whose rational
time laws are the normalized finite-part laws of `X`. -/
private lemma exists_cadlag_subordinator
    (hXm : ∀ t, Measurable (X t)) (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hC : ∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B}) :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀)
      (W : ℝ≥0 → Ω₀ → ℝ),
      IsProbabilityMeasure P₀ ∧ (∀ t, Measurable (W t)) ∧ IsSubordinator W P₀ ∧
        (∀ᵐ ω ∂P₀, Monotone fun t ↦ W t ω) ∧
        (∀ᵐ ω ∂P₀, IsRightContinuous fun t ↦ W t ω) ∧
        ∀ p q : ℕ, 0 < p → 0 < q →
          P₀.map (W ((p : ℝ≥0) * (q : ℝ≥0)⁻¹)) =
            (normalizedLaw P X ((p : ℝ≥0) * (q : ℝ≥0)⁻¹)).map
              (fun x : EuclideanSpace ℝ (Fin 1) => x 0) := by
  obtain ⟨Ω₀, m₀, P₀, V, hP₀, hVm, hVlevy, hlaw1, hVsupp⟩ :=
    exists_levyProcess_normalizedLaw hXm hmono hright hzero hC
  have hVae : ∀ t, AEMeasurable (V t) P₀ := fun t => (hVm t).aemeasurable
  have hcont : IsContinuousInProbability V P₀ := hVlevy.tendstoInMeasure
  have hcad : IsCadlagInProbability V P₀ :=
    ⟨fun t => TendstoInMeasure.mono nhdsWithin_le_nhds (hcont t),
      fun t => ⟨V t, hVae t, TendstoInMeasure.mono nhdsWithin_le_nhds (hcont t)⟩⟩
  obtain ⟨Y, hYm, hVY, hYcad⟩ :=
    exists_isCadlag_version_of_hasIndepIncrements hVae hVlevy.hasIndepIncrements hcad
  have hYlevy : IsLevyProcess Y P₀ := isLevyProcess_of_isVersion hVlevy hVY
  let W : ℝ≥0 → Ω₀ → ℝ := fun t ω => (Y t ω) 0
  have hcoord : Measurable (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable
  have hWm : ∀ t, Measurable (W t) := fun t => hcoord.comp (hYm t)
  have hWlevy : IsLevyProcess W P₀ := isLevyProcess_coord hYlevy
  have hYsupp : ∀ t, ∀ᵐ ω ∂P₀, Y t ω ∈ nonnegOrthant 1 := by
    intro t
    filter_upwards [hVY t, hVsupp t] with ω h1 h2
    rw [← h1]; exact h2
  have hYsupp_nonneg : ∀ t, ∀ᵐ ω ∂P₀, 0 ≤ W t ω := by
    intro t
    filter_upwards [hYsupp t] with ω hω
    exact hω 0
  have hWsub : IsSubordinator W P₀ := ⟨hWlevy, hYsupp_nonneg⟩
  have hWright_all : ∀ ω, IsCadlag (fun t => Y t ω) → IsRightContinuous (fun t => W t ω) := by
    intro ω hω
    exact hω.isRightContinuous.continuous_comp
      (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
  have hWright : ∀ᵐ ω ∂P₀, IsRightContinuous fun t => W t ω := by
    filter_upwards [Filter.Eventually.of_forall hYcad] with ω hω
    exact hWright_all ω hω
  have hWsupp : ∀ t, ∀ᵐ ω ∂P₀, 0 ≤ W t ω := hYsupp_nonneg
  have hmono_rat : ∀ᵐ ω ∂P₀, ∀ q : ℚ≥0 × ℚ≥0, q.1 ≤ q.2 →
      W (q.1 : ℝ≥0) ω ≤ W (q.2 : ℝ≥0) ω := by
    rw [ae_all_iff]
    rintro ⟨q1, q2⟩
    by_cases hle : q1 ≤ q2
    · by_cases heq : q1 = q2
      · subst heq
        exact Eventually.of_forall fun ω _ => le_rfl
      · have hqle : (q1 : ℝ≥0) ≤ (q2 : ℝ≥0) := by exact_mod_cast hle
        have hqne : (q1 : ℝ≥0) ≠ (q2 : ℝ≥0) := by exact_mod_cast heq
        have hqlt : (q1 : ℝ≥0) < (q2 : ℝ≥0) := lt_of_le_of_ne hqle hqne
        have hpos : 0 < (q2 : ℝ≥0) - (q1 : ℝ≥0) := tsub_pos_iff_lt.mpr hqlt
        have hdiff : IdentDistrib (fun ω => W (q2 : ℝ≥0) ω - W (q1 : ℝ≥0) ω)
            (fun ω => W ((q2 : ℝ≥0) - (q1 : ℝ≥0)) ω) P₀ P₀ := by
          have hstat := hWlevy.hasStationaryIncrements (q1 : ℝ≥0) 0 ((q2 : ℝ≥0) - (q1 : ℝ≥0))
          have hq1h : (q1 : ℝ≥0) + ((q2 : ℝ≥0) - (q1 : ℝ≥0)) = (q2 : ℝ≥0) :=
            add_tsub_cancel_of_le hqle
          have h0 : (fun ω => W (0 + ((q2 : ℝ≥0) - (q1 : ℝ≥0))) ω - W 0 ω) =ᵐ[P₀]
              W ((q2 : ℝ≥0) - (q1 : ℝ≥0)) := by
            filter_upwards [hWlevy.zero] with ω hω
            simp [hω]
          have h1 : (fun ω => W ((q1 : ℝ≥0) + ((q2 : ℝ≥0) - (q1 : ℝ≥0))) ω - W (q1 : ℝ≥0) ω) =
              fun ω => W (q2 : ℝ≥0) ω - W (q1 : ℝ≥0) ω := by rw [hq1h]
          rw [h1] at hstat
          exact hstat.trans (IdentDistrib.of_ae_eq
            ((hWm _).sub (hWm _)).aemeasurable h0)
        have hset : MeasurableSet {x : ℝ | 0 ≤ x} :=
          measurableSet_le measurable_const measurable_id
        have hnonneg_g : ∀ᵐ x ∂(P₀.map (fun ω => W ((q2 : ℝ≥0) - (q1 : ℝ≥0)) ω)), 0 ≤ x :=
          (ae_map_iff (hWm _).aemeasurable hset).mpr (hWsupp _)
        have hnonneg_f : ∀ᵐ x ∂(P₀.map (fun ω => W (q2 : ℝ≥0) ω - W (q1 : ℝ≥0) ω)), 0 ≤ x := by
          rw [hdiff.map_eq]; exact hnonneg_g
        have hsub := (ae_map_iff ((hWm _).sub (hWm _)).aemeasurable hset).mp hnonneg_f
        filter_upwards [hsub] with ω hω
        intro _hle
        rw [Pi.sub_apply] at hω
        linarith
    · filter_upwards with ω
      intro hle'
      exact (hle hle').elim
  have hWmono : ∀ᵐ ω ∂P₀, Monotone fun t => W t ω :=
    ae_monotone_of_rat_rightContinuous hWright hmono_rat
  have hlaws : ∀ p q : ℕ, 0 < p → 0 < q →
      P₀.map (W ((p : ℝ≥0) * (q : ℝ≥0)⁻¹)) =
        (normalizedLaw P X ((p : ℝ≥0) * (q : ℝ≥0)⁻¹)).map
          (fun x : EuclideanSpace ℝ (Fin 1) => x 0) := by
    intro p q hp hq
    have hVlaw : P₀.map (V ((p : ℝ≥0) * (q : ℝ≥0)⁻¹)) =
        normalizedLaw P X ((p : ℝ≥0) * (q : ℝ≥0)⁻¹) :=
      map_V_rat_eq hVm hVlevy hVsupp hXm hmono hright hzero hC hlaw1 p q hp hq
    have hYlaw : P₀.map (Y ((p : ℝ≥0) * (q : ℝ≥0)⁻¹)) =
        normalizedLaw P X ((p : ℝ≥0) * (q : ℝ≥0)⁻¹) := by
      rw [← hVlaw]
      exact Measure.map_congr (hVY _).symm
    -- W = coord ∘ Y
    rw [← hYlaw]
    rw [Measure.map_map hcoord (hYm _)]
    rfl
  exact ⟨Ω₀, m₀, P₀, W, hP₀, hWm, hWsub, hWmono, hWright, hlaws⟩

end CadlagSubordinatorModel

section KillingTimeModel

/-- The cumulative mass of the exponential law on `(-∞, t]`. -/
private lemma exponentialMeasure_Iic {c : ℝ} (hc : 0 < c) (t : ℝ) :
    ProbabilityTheory.expMeasure c (Set.Iic t) =
      if 0 ≤ t then ENNReal.ofReal (1 - Real.exp (-(c * t))) else 0 := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure c) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hc
  rw [← ofReal_cdf (ProbabilityTheory.expMeasure c) t, ProbabilityTheory.cdf_expMeasure_eq hc t]
  split_ifs <;> simp

/-- The tail mass of the exponential law on `(t, ∞)`. -/
private lemma exponentialMeasure_Ioi {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.expMeasure c (Set.Ioi t) =
      ENNReal.ofReal (Real.exp (-(c * t))) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure c) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hc
  have hcompl : ProbabilityTheory.expMeasure c (Set.Ioi t) =
      1 - ProbabilityTheory.expMeasure c (Set.Iic t) := by
    have h := measure_compl (μ := ProbabilityTheory.expMeasure c) (s := Set.Iic t)
      measurableSet_Iic (measure_ne_top _ _)
    simpa [Set.compl_Iic] using h
  rw [hcompl, exponentialMeasure_Iic hc t, ite_eq_left ht]
  rw [ENNReal.ofReal_sub 1 (Real.exp_pos _).le, ENNReal.ofReal_one]
  have hle : ENNReal.ofReal (Real.exp (-(c * t))) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hle]

/-- A process whose paths have the same law as those of a subordinator is a subordinator. -/
lemma isSubordinator_of_identDistrib {Ω Ω' : Type*}
    {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {X : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω' → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t)) (hY : IsSubordinator Y P')
    (h : IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P') : IsSubordinator X P where
  zero := by
    have h0 := h.comp (measurable_pi_apply (0 : ℝ≥0))
    exact h0.symm.ae_snd (p := fun x : ℝ ↦ x = 0) (measurableSet_singleton 0) hY.zero
  hasStationaryIncrements := by
    intro s t a
    have hs := h.comp ((measurable_pi_apply (s + a)).sub (measurable_pi_apply s))
    have ht := h.comp ((measurable_pi_apply (t + a)).sub (measurable_pi_apply t))
    exact hs.trans ((hY.hasStationaryIncrements s t a).trans ht.symm)
  hasIndepIncrements := by
    intro n t ht
    let g : (ℝ≥0 → ℝ) → Fin n → ℝ := fun x i ↦ x (t i.succ) - x (t i.castSucc)
    have hg : Measurable g := measurable_pi_iff.2 fun i ↦
      (measurable_pi_apply _).sub (measurable_pi_apply _)
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n ↦
      ((hXm (t i.succ)).sub (hXm (t i.castSucc))).aemeasurable).2 ?_
    have hYmap := (iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n ↦
      ((hYm (t i.succ)).sub (hYm (t i.castSucc))).aemeasurable).1 (hY.hasIndepIncrements n t ht)
    refine (h.comp hg).map_eq.trans (hYmap.trans ?_)
    congr 1
    funext i
    exact (h.comp ((measurable_pi_apply i).comp hg)).map_eq.symm
  tendstoInMeasure := by
    intro t ε hε
    refine (hY.tendstoInMeasure t ε hε).congr fun s ↦ ?_
    have hd := h.comp ((measurable_pi_apply s).edist (measurable_pi_apply t))
    exact (hd.measure_mem_eq (measurableSet_Ici (a := ε))).symm
  nonneg := by
    intro t
    exact (h.comp (measurable_pi_apply t)).symm.ae_snd (p := fun x : ℝ ↦ 0 ≤ x) measurableSet_Ici
      (hY.nonneg t)

/-- An independent killing time with survival `exp (-q t)` can be put on a product extension of the
probability space. -/
private lemma exists_independent_killing_time
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hWm : ∀ t, Measurable (W t)) (q : ℝ≥0) :
    ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω)
      (ζ : Ω₁ → ℝ≥0∞),
      IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P ∧ Measurable ζ ∧
        (∀ t : ℝ≥0, P₁ {ω | (t : ℝ≥0∞) < ζ ω} =
          ENNReal.ofReal (Real.exp (-((q * t : ℝ≥0) : ℝ)))) ∧
        IndepFun ζ (fun ω t => W t (π ω)) P₁ := by
  by_cases hq0 : q = 0
  · subst hq0
    refine ⟨Ω, m, P, id, fun _ => ∞, inferInstance, MeasurePreserving.id P, ?_, ?_, ?_⟩
    · exact measurable_const
    · intro t
      have hset : {ω : Ω | (t : ℝ≥0∞) < (∞ : ℝ≥0∞)} = Set.univ := by
        ext ω; simp
      rw [hset, measure_univ]
      simp
    · exact indepFun_const_left (μ := P) (∞ : ℝ≥0∞) (fun ω t => W t ω)
  · have hqpos : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast pos_iff_ne_zero.mpr hq0
    let ν : Measure ℝ := ProbabilityTheory.expMeasure (q : ℝ)
    have : IsProbabilityMeasure ν := ProbabilityTheory.isProbabilityMeasure_expMeasure hqpos
    let π : Ω × ℝ → Ω := Prod.fst
    let ζ : Ω × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.2
    refine ⟨Ω × ℝ, inferInstance, P.prod ν, π, ζ, inferInstance, measurePreserving_fst, ?_, ?_, ?_⟩
    · exact ENNReal.measurable_ofReal.comp measurable_snd
    · intro t
      have hset : {p : Ω × ℝ | (t : ℝ≥0∞) < ζ p} =
          Set.univ ×ˢ Set.Ioi (t : ℝ) := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioi, ζ]
        exact ENNReal.coe_lt_ofReal
      rw [hset, Measure.prod_prod, measure_univ, one_mul, exponentialMeasure_Ioi hqpos t.coe_nonneg]
      rw [NNReal.coe_mul]
    · let Wpath : Ω → (ℝ≥0 → ℝ) := fun ω t => W t ω
      have hWpath : Measurable Wpath := measurable_pi_iff.2 hWm
      have hofReal : Measurable (fun x : ℝ => ENNReal.ofReal x) := ENNReal.measurable_ofReal
      have hind : IndepFun (fun p : Ω × ℝ => Wpath p.1) (fun p : Ω × ℝ => ζ p) (P.prod ν) := by
        have h := indepFun_prod (μ := P) (ν := ν) (X := Wpath)
          (Y := fun x : ℝ => ENNReal.ofReal x) hWpath hofReal
        simpa [ζ] using h
      exact hind.symm

end KillingTimeModel

section KilledLawAtRationalTimes

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ≥0∞}

/-- At rational positive times, the killed subordinator model has the same one-dimensional law as
`X`. -/
private lemma map_killed_rat_eq
    {Ω₁ : Type} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {W : ℝ≥0 → Ω₁ → ℝ} {ζ : Ω₁ → ℝ≥0∞} {Xk : ℝ≥0 → Ω₁ → ℝ≥0∞}
    (hWm : ∀ t, Measurable (W t)) (hζm : Measurable ζ)
    (hXkm : ∀ t, Measurable (Xk t))
    (hXkeq : ∀ᵐ ω ∂P₁, ∀ t : ℝ≥0,
      ((t : ℝ≥0∞) < ζ ω → Xk t ω = ENNReal.ofReal (W t ω)) ∧ (ζ ω ≤ t → Xk t ω = ∞))
    (hζsurv : ∀ t : ℝ≥0, P₁ {ω | (t : ℝ≥0∞) < ζ ω} = P {ω | X t ω < ∞})
    (hind : IndepFun ζ (fun ω t => W t ω) P₁)
    (hlaws : ∀ p q : ℕ, 0 < p → 0 < q →
      P₁.map (W ((p : ℝ≥0) * (q : ℝ≥0)⁻¹)) =
        (normalizedLaw P X ((p : ℝ≥0) * (q : ℝ≥0)⁻¹)).map
          (fun x : EuclideanSpace ℝ (Fin 1) => x 0))
    (hXm : ∀ t, Measurable (X t)) (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hC : ∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B})
    (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    P₁.map (Xk ((p : ℝ≥0) * (q : ℝ≥0)⁻¹)) = P.map (X ((p : ℝ≥0) * (q : ℝ≥0)⁻¹)) := by
  classical
  let r : ℝ≥0 := (p : ℝ≥0) * (q : ℝ≥0)⁻¹
  have hrpos : 0 < r := mul_pos (by exact_mod_cast hp) (inv_pos.mpr (by exact_mod_cast hq))
  have hFm : MeasurableSet {ω : Ω | X r ω < ∞} := measurableSet_lt (hXm r) measurable_const
  have hFne : P {ω : Ω | X r ω < ∞} ≠ 0 :=
    survival_ne_zero_of_pos hXm hmono hright hzero hC hrpos
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply (hXkm r) hB, Measure.map_apply (hXm r) hB]
  let A : Set Ω₁ := {ω : Ω₁ | (r : ℝ≥0∞) < ζ ω}
  let B' : Set ℝ := {x : ℝ | ENNReal.ofReal x ∈ B}
  let S1 : Set Ω₁ := A ∩ (W r) ⁻¹' B'
  let S2 : Set Ω₁ := if (⊤ : ℝ≥0∞) ∈ B then Aᶜ else ∅
  have hA : MeasurableSet A := measurableSet_lt measurable_const hζm
  have hB' : MeasurableSet B' := ENNReal.measurable_ofReal hB
  have hS1 : MeasurableSet S1 := hA.inter ((hWm r) hB')
  have hS2m : MeasurableSet S2 := by
    by_cases hinf : (⊤ : ℝ≥0∞) ∈ B <;> simp [S2, hinf, hA.compl]
  have hind_r : IndepFun ζ (fun ω : Ω₁ => W r ω) P₁ := by
    have h := hind.comp measurable_id (measurable_pi_apply r)
    simpa [Function.comp_def] using h
  have hS1val : P₁ S1 = P₁ A * P₁ ((W r) ⁻¹' B') := by
    have h := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_r)
      (Set.Ioi (r : ℝ≥0∞)) B' measurableSet_Ioi hB'
    have hAeq : ζ ⁻¹' Set.Ioi (r : ℝ≥0∞) = A := by
      ext ω; simp [A]
    simpa [S1, hAeq] using h
  have hWlaw : P₁.map (W r) = (normalizedLaw P X r).map
      (fun x : EuclideanSpace ℝ (Fin 1) => x 0) := hlaws p q hp hq
  have hcoordm : Measurable (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable
  have hWmeasure : P₁ ((W r) ⁻¹' B') =
      (normalizedLaw P X r) ((fun x : EuclideanSpace ℝ (Fin 1) => x 0) ⁻¹' B') := by
    rw [← Measure.map_apply (hWm r) hB', hWlaw, Measure.map_apply hcoordm hB']
  have hfin : finiteLaw P X r ((fun x : EuclideanSpace ℝ (Fin 1) => x 0) ⁻¹' B') =
      P ({ω : Ω | X r ω < ∞} ∩ {ω : Ω | X r ω ∈ B}) := by
    unfold finiteLaw
    have hm : Measurable (fun ω : Ω => toEuclideanOne ((X r ω).toReal)) :=
      measurable_toEuclideanOne.comp (ENNReal.measurable_toReal.comp (hXm r))
    have hpre : MeasurableSet ((fun ω : Ω => toEuclideanOne ((X r ω).toReal)) ⁻¹'
        ((fun x : EuclideanSpace ℝ (Fin 1) => x 0) ⁻¹' B')) :=
      hm (hcoordm hB')
    rw [Measure.map_apply hm (hcoordm hB'), Measure.restrict_apply hpre]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hpreB, hF⟩
      refine ⟨hF, ?_⟩
      have hmemB' : (X r ω).toReal ∈ B' := by
        have hc : (toEuclideanOne ((X r ω).toReal) : EuclideanSpace ℝ (Fin 1)) 0 = (X r ω).toReal :=
          toEuclideanOne_apply _
        simpa [hc] using hpreB
      have hof : ENNReal.ofReal ((X r ω).toReal) ∈ B := hmemB'
      simpa [ENNReal.ofReal_toReal (ne_of_lt hF)] using hof
    · rintro ⟨hF, hBmem⟩
      refine ⟨?_, hF⟩
      have hmemB' : (X r ω).toReal ∈ B' := by
        have : ENNReal.ofReal ((X r ω).toReal) ∈ B := by
          simpa [ENNReal.ofReal_toReal (ne_of_lt hF)] using hBmem
        exact this
      have hc : (toEuclideanOne ((X r ω).toReal) : EuclideanSpace ℝ (Fin 1)) 0 = (X r ω).toReal :=
        toEuclideanOne_apply _
      have hgoal : ((toEuclideanOne ((X r ω).toReal) : EuclideanSpace ℝ (Fin 1)) 0) ∈ B' := by
        rw [hc]; exact hmemB'
      simpa using hgoal
  have hnorm : (normalizedLaw P X r) ((fun x : EuclideanSpace ℝ (Fin 1) => x 0) ⁻¹' B') =
      (P {ω : Ω | X r ω < ∞})⁻¹ * P ({ω : Ω | X r ω < ∞} ∩ {ω : Ω | X r ω ∈ B}) := by
    rw [normalizedLaw, Measure.smul_apply, hfin, smul_eq_mul]
  have hprod : P₁ A * P₁ ((W r) ⁻¹' B') =
      P ({ω : Ω | X r ω < ∞} ∩ {ω : Ω | X r ω ∈ B}) := by
    rw [hζsurv r, hWmeasure, hnorm]
    exact ENNReal.mul_inv_cancel_left hFne (measure_ne_top P _)
  have hdisj : Disjoint S1 S2 := by
    simp only [S1, S2]
    by_cases hinf : (⊤ : ℝ≥0∞) ∈ B
    · rw [ite_eq_left hinf]
      simp only [Set.disjoint_left, Set.mem_inter_iff, Set.mem_compl_iff, A, Set.mem_ofPred_eq]
      intro ω h1 h2
      exact h2 h1.1
    · simp [hinf]
  have hXpre : Xk r ⁻¹' B =ᵐ[P₁] S1 ∪ S2 := by
    filter_upwards [hXkeq] with ω hω
    by_cases hlt : (r : ℝ≥0∞) < ζ ω
    · have hXeq := (hω r).1 hlt
      have hnotS2 : ω ∉ S2 := by
        simp only [S2]
        split_ifs with hinf
        · simp [A, hlt]
        · simp
      simp only [Set.mem_preimage, Set.mem_union, hnotS2, or_false, S1, A, Set.mem_inter_iff,
        hlt, true_and, B', Set.mem_ofPred_eq]
      rw [hXeq]
    · have hle : ζ ω ≤ (r : ℝ≥0∞) := le_of_not_gt hlt
      have hXeq := (hω r).2 hle
      have hnotS1 : ω ∉ S1 := by simp [S1, A, hlt]
      simp only [Set.mem_preimage, Set.mem_union, hnotS1, false_or]
      rw [hXeq]
      by_cases hinf : (⊤ : ℝ≥0∞) ∈ B <;> simp [S2, hinf, A, hle]
  have hLHS : P₁ (Xk r ⁻¹' B) = P₁ S1 + P₁ S2 := by
    rw [measure_congr hXpre, measure_union hdisj hS2m]
  have hS2val : P₁ S2 = if (⊤ : ℝ≥0∞) ∈ B then P {ω : Ω | X r ω = ∞} else 0 := by
    by_cases hinf : (⊤ : ℝ≥0∞) ∈ B
    · simp only [S2, ite_eq_left hinf]
      have hcompl : P₁ Aᶜ = 1 - P₁ A := by
        have h := measure_compl (μ := P₁) (s := A) hA (measure_ne_top P₁ _)
        simpa using h
      rw [hcompl, hζsurv r]
      have hcomp : P {ω : Ω | X r ω = ∞} = 1 - P {ω : Ω | X r ω < ∞} := by
        have h := measure_compl (μ := P) (s := {ω : Ω | X r ω < ∞}) hFm (measure_ne_top P _)
        have hset : {ω : Ω | X r ω = ∞} = {ω : Ω | X r ω < ∞}ᶜ := by
          ext ω; simp
        rw [hset, h, measure_univ]
      rw [hcomp]
    · simp [S2, hinf]
  have hRHS : P (X r ⁻¹' B) = P ({ω : Ω | X r ω < ∞} ∩ {ω : Ω | X r ω ∈ B}) +
      (if (⊤ : ℝ≥0∞) ∈ B then P {ω : Ω | X r ω = ∞} else 0) := by
    have hset : {ω : Ω | X r ω ∈ B} =
        ({ω : Ω | X r ω < ∞} ∩ {ω : Ω | X r ω ∈ B}) ∪
          (if (⊤ : ℝ≥0∞) ∈ B then {ω : Ω | X r ω = ∞} else ∅) := by
      ext ω
      by_cases hF : X r ω < ∞
      · have hne : X r ω ≠ ⊤ := ne_of_lt hF
        simp [hF, hne]
      · have htop : X r ω = ⊤ := eq_top_iff.mpr (le_of_not_gt hF)
        by_cases hinf : (⊤ : ℝ≥0∞) ∈ B <;> simp [htop, hinf]
    have hdisj2 : Disjoint ({ω : Ω | X r ω < ∞} ∩ {ω : Ω | X r ω ∈ B})
        (if (⊤ : ℝ≥0∞) ∈ B then {ω : Ω | X r ω = ∞} else ∅) := by
      by_cases hinf : (⊤ : ℝ≥0∞) ∈ B
      · rw [ite_eq_left hinf, Set.disjoint_left]
        intro ω h1 h2
        exact (ne_of_lt h1.1) h2
      · simp [hinf]
    have hmeas2 : MeasurableSet (if (⊤ : ℝ≥0∞) ∈ B then {ω : Ω | X r ω = ∞} else ∅) := by
      by_cases hinf : (⊤ : ℝ≥0∞) ∈ B
      · rw [ite_eq_left hinf]
        have hseteq : {ω : Ω | X r ω = ∞} = (X r) ⁻¹' {⊤} := rfl
        rw [hseteq]
        exact (hXm r) (measurableSet_singleton ⊤)
      · simp [hinf]
    conv_lhs => rw [show X r ⁻¹' B = {ω : Ω | X r ω ∈ B} from rfl, hset]
    rw [measure_union hdisj2 hmeas2]
    by_cases hinf : (⊤ : ℝ≥0∞) ∈ B <;> simp [hinf]
  rw [hLHS, hS1val, hprod, hS2val, hRHS]

end KilledLawAtRationalTimes

section KilledSubordinatorModel

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → ℝ≥0∞}

/-- Let `X` be a non-decreasing right-continuous process in `[0, ∞]` with `X_0 = 0` such that, given
the past up to time `s` and on `{X_s < ∞}`, the increment `X_{s+t} - X_s` has the law of `X_t`. Then
some killed subordinator has the same one-dimensional laws as `X` at the times `N⁻¹`. -/
lemma exists_killed_subordinator_model
    (hXm : ∀ t, Measurable (X t)) (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ X t ω)
    (hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω)
    (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hC : ∀ s t : ℝ≥0, 0 < s → 0 < t → ∀ B : Set ℝ≥0∞, MeasurableSet B → ∀ᵐ ω ∂P, X s ω < ∞ →
        (P⟦{ω' | X (s + t) ω' - X s ω' ∈ B} | Filtration.induced X hXm s⟧) ω = P.real {ω' | X t ω' ∈ B}) :
    ∃ (Ω₁ : Type) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁)
      (W : ℝ≥0 → Ω₁ → ℝ) (ζ : Ω₁ → ℝ≥0∞) (Z : ℝ≥0 → Ω₁ → ℝ≥0∞) (q : ℝ≥0),
      IsProbabilityMeasure P₁ ∧ (∀ t, Measurable (W t)) ∧ Measurable ζ ∧ (∀ t, Measurable (Z t)) ∧
        IsKilledSubordinator Z W ζ q P₁ ∧
        ∀ N : ℕ, 0 < N → P₁.map (Z (N : ℝ≥0)⁻¹) = P.map (X (N : ℝ≥0)⁻¹) := by
  obtain ⟨q, hq⟩ := exists_survival_rate hXm hmono hright hzero hC
  obtain ⟨Ω₀, m₀, P₀, W, hP₀, hWm, hWsub, hWmono, hWright, hlaws⟩ :=
    exists_cadlag_subordinator hXm hmono hright hzero hC
  obtain ⟨Ω₁, m₁, P₁, π, ζ, hP₁, hπ, hζm, hζtail, hind⟩ :=
    exists_independent_killing_time (P := P₀) hWm q
  let W₁ : ℝ≥0 → Ω₁ → ℝ := fun t ω => W t (π ω)
  let Z : ℝ≥0 → Ω₁ → ℝ≥0∞ :=
    fun t ω => if (t : ℝ≥0∞) < ζ ω then ENNReal.ofReal (W₁ t ω) else ∞
  have hW₁m : ∀ t, Measurable (W₁ t) := fun t => (hWm t).comp hπ.measurable
  have hWpath : Measurable fun ω t ↦ W t ω := measurable_pi_iff.2 hWm
  have hW₁sub : IsSubordinator W₁ P₁ := by
    refine isSubordinator_of_identDistrib hW₁m hWm hWsub
      ⟨(hWpath.comp hπ.measurable).aemeasurable, hWpath.aemeasurable, ?_⟩
    rw [← hπ.map_eq, Measure.map_map hWpath hπ.measurable]
    rfl
  have hZm : ∀ t, Measurable (Z t) := fun t ↦
    Measurable.ite (measurableSet_lt measurable_const hζm)
      (ENNReal.measurable_ofReal.comp (hW₁m t)) measurable_const
  have hZeq : ∀ᵐ ω ∂P₁, ∀ t : ℝ≥0,
      ((t : ℝ≥0∞) < ζ ω → Z t ω = ENNReal.ofReal (W₁ t ω)) ∧ (ζ ω ≤ t → Z t ω = ∞) :=
    ae_of_all _ fun ω t ↦ ⟨fun ht ↦ ite_eq_left ht, fun ht ↦ ite_eq_right (not_lt.2 ht)⟩
  have hζsurv : ∀ t : ℝ≥0, P₁ {ω | (t : ℝ≥0∞) < ζ ω} = P {ω | X t ω < ∞} := by
    intro t
    rw [hζtail t, ← ENNReal.ofReal_toReal (measure_ne_top P {ω | X t ω < ∞})]
    congr 1
    rcases eq_or_ne t 0 with rfl | htne
    · refine Eq.trans ?_ (survival_real_zero hzero).symm
      simp
    · refine Eq.trans ?_ (hq t (pos_iff_ne_zero.mpr htne)).symm
      rw [NNReal.coe_mul, neg_mul]
  refine ⟨Ω₁, m₁, P₁, W₁, ζ, Z, q, hP₁, hW₁m, hζm, hZm,
    ⟨hW₁sub, hπ.quasiMeasurePreserving.ae hWmono, hπ.quasiMeasurePreserving.ae hWright,
      hζm.aemeasurable, hζtail, hind, hZeq⟩, fun N hN ↦ ?_⟩
  have h := map_killed_rat_eq hW₁m hζm hZm hZeq hζsurv hind (fun p q hp hq ↦ by
    rw [← hlaws p q hp hq, ← hπ.map_eq, Measure.map_map (hWm _) hπ.measurable]
    rfl) hXm hmono hright hzero hC 1 N one_pos hN
  simpa only [Nat.cast_one, one_mul] using h

end KilledSubordinatorModel

end Kallenberg.Internal.LevyProcesses
