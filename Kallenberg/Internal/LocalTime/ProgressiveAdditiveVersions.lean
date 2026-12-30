/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.Measure.Topology
public import Kallenberg.Internal.LocalTime.CanonicalFellerMarkovLaws

/-! # Auxiliary results: The progressive version, and indistinguishable functionals

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.AdditiveFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

/-! ### Dyadic times and the version along dyadic times -/

/-- The largest multiple of `2⁻ⁿ` which is at most `t`. -/
noncomputable def dyad (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊2 ^ n * t⌋₊ : ℝ≥0) / 2 ^ n

/-- The dyadic time `dyad n t` is at most `t`. -/
theorem dyad_le (n : ℕ) (t : ℝ≥0) : dyad n t ≤ t := by
  unfold dyad
  rw [div_le_iff₀ (by positivity), mul_comm t]
  exact Nat.floor_le zero_le

/-- The dyadic times `dyad n t` converge to `t`. -/
theorem tendsto_dyad (t : ℝ≥0) : Tendsto (fun n ↦ dyad n t) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  refine ((tendsto_nat_floor_mul_div_atTop t.coe_nonneg).comp h2).congr fun n ↦ ?_
  have h : ⌊(t : ℝ) * 2 ^ n⌋₊ = ⌊2 ^ n * t⌋₊ := by
    have h0 : ⌊((2 ^ n * t : ℝ≥0) : ℝ)⌋₊ = ⌊2 ^ n * t⌋₊ := rfl
    rw [← h0]
    push_cast
    rw [mul_comm]
  simp [dyad, h]

/-- The version of a real process `A` given by the limits along dyadic times from the left: the
upper limit of `A (dyad n t)`, taken in `[-∞, ∞]`, with the infinite values replaced by `0`. It is
progressive if `A` is adapted, and equal to `A` on every continuous path. -/
noncomputable def leftVersion {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (limsup (fun n ↦ ((A (dyad n t) ω : ℝ) : EReal)) atTop).toReal

/-- If `A` converges to `l` along the dyadic times `dyad n t`, then `l` is the value at `t` of
`leftVersion A`. -/
theorem leftVersion_eq_of_tendsto {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {ω : Ω} {l : ℝ}
    (h : Tendsto (fun n ↦ A (dyad n t) ω) atTop (𝓝 l)) : leftVersion A t ω = l := by
  have h' : Tendsto (fun n ↦ ((A (dyad n t) ω : ℝ) : EReal)) atTop (𝓝 (l : EReal)) :=
    (continuous_coe_real_ereal.tendsto l).comp h
  rw [leftVersion, h'.limsup_eq, EReal.toReal_coe]

/-- On a continuous path of `A`, the process `leftVersion A` is equal to `A`. -/
theorem leftVersion_eq_of_continuous {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : Continuous fun t ↦ A t ω) (t : ℝ≥0) :
    leftVersion A t ω = A t ω :=
  leftVersion_eq_of_tendsto ((h.tendsto t).comp (tendsto_dyad t))

/-- If `A` is adapted, then `leftVersion A` is progressive. No condition on the paths or on the
filtration is needed. -/
theorem isProgressive_leftVersion {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {A : ℝ≥0 → Ω → ℝ}
    (hA : Adapted 𝓕 A) : IsProgressive 𝓕 (leftVersion A) := by
  intro t
  let _ : MeasurableSpace Ω := 𝓕 t
  have hn (n : ℕ) : Measurable fun p : Set.Iic t × Ω ↦ A (dyad n p.1) p.2 := by
    have hG : Measurable fun q : ℕ × Ω ↦ A (min ((q.1 : ℝ≥0) / 2 ^ n) t) q.2 :=
      measurable_from_prod_countable_right fun k ↦
        (hA (min ((k : ℝ≥0) / 2 ^ n) t)).mono (𝓕.mono (min_le_right _ _)) le_rfl
    have hF : Measurable fun p : Set.Iic t × Ω ↦ (⌊2 ^ n * (p.1 : ℝ≥0)⌋₊, p.2) :=
      (Nat.measurable_floor.comp (measurable_const.mul (measurable_subtype_coe.comp measurable_fst))).prodMk measurable_snd
    have heq : (fun p : Set.Iic t × Ω ↦ A (dyad n p.1) p.2) =
        (fun q : ℕ × Ω ↦ A (min ((q.1 : ℝ≥0) / 2 ^ n) t) q.2) ∘
          fun p : Set.Iic t × Ω ↦ (⌊2 ^ n * (p.1 : ℝ≥0)⌋₊, p.2) := by
      funext p
      have hle : (⌊2 ^ n * (p.1 : ℝ≥0)⌋₊ : ℝ≥0) / 2 ^ n ≤ t := (dyad_le n p.1).trans p.1.2
      simp only [Function.comp_apply, min_eq_left hle, dyad]
    rw [heq]
    exact hG.comp hF
  exact (Measurable.limsup fun n ↦ (hn n).coe_real_ereal).ereal_toReal

/-! ### Exceptional sets and shifts -/

/-- A progressive real process is jointly measurable in the time and the sample point. -/
theorem measurable_uncurry_of_isProgressive {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {A : ℝ≥0 → Ω → ℝ}
    (hA : IsProgressive 𝓕 A) : Measurable fun p : ℝ≥0 × Ω ↦ A p.1 p.2 := by
  have hn (n : ℕ) : Measurable fun p : ℝ≥0 × Ω ↦ A (min p.1 n) p.2 := by
    have h1 : Measurable fun p : Set.Iic (n : ℝ≥0) × Ω ↦ A p.1 p.2 :=
      (hA n).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (𝓕.le n))) le_rfl
    have h2 : Measurable fun p : ℝ≥0 × Ω ↦ ((⟨min p.1 n, min_le_right _ _⟩ : Set.Iic (n : ℝ≥0)), p.2) :=
      ((measurable_fst.min measurable_const).subtype_mk).prodMk measurable_snd
    exact h1.comp h2
  refine measurable_of_tendsto_metrizable hn (tendsto_pi_nhds.2 fun p ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge p.1
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [min_eq_left (hN.trans (Nat.cast_le.2 hn))]

section Shift

variable {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω} {P : Kernel E Ω} {𝓕 : Filtration ℝ≥0 m} {θ : ℝ≥0 → Ω → Ω}
  {ζ : Ω → WithTop ℝ≥0} {A : ℝ≥0 → Ω → ℝ}

/-- For a Markov family, if two progressive processes are almost surely equal at all times under
every law `P_y`, then so are their compositions with a fixed shift `θ_s`. The exceptional set is a
projection, so it is only measurable up to null sets. -/
theorem ae_forall_shift_eq_of_indistinguishable {X : ℝ≥0 → Ω → E} (hP : IsMarkovFamily X 𝓕 θ P) {C : ℝ≥0 → Ω → ℝ}
    (hA : IsProgressive 𝓕 A) (hC : IsProgressive 𝓕 C) (hAC : ∀ x, Indistinguishable (P x) A C) (x : E) (s : ℝ≥0) :
    ∀ᵐ ω ∂P x, ∀ t, A t (θ s ω) = C t (θ s ω) := by
  have : IsProbabilityMeasure (P x) := hP.isMarkovKernel.isProbabilityMeasure x
  have hD : MeasurableSet {p : Ω × ℝ≥0 | A p.2 p.1 ≠ C p.2 p.1} :=
    (measurableSet_eq_fun ((measurable_uncurry_of_isProgressive hA).comp measurable_swap)
      ((measurable_uncurry_of_isProgressive hC).comp measurable_swap)).compl
  have hN : NullMeasurableSet (Prod.fst '' {p : Ω × ℝ≥0 | A p.2 p.1 ≠ C p.2 p.1}) ((P x).map (θ s)) :=
    nullMeasurableSet_fst_image_of_standardBorelSpace hD _
  obtain ⟨N', hsub, hN', hae⟩ := hN.exists_measurable_subset_ae_eq
  have hzero (y : E) : P y N' = 0 := by
    refine measure_mono_null (hsub.trans ?_) (ae_iff.1 (hAC y))
    rintro _ ⟨p, hp, rfl⟩ h
    exact hp (h p.2)
  have hmap : (P x).map (θ s) (Prod.fst '' {p : Ω × ℝ≥0 | A p.2 p.1 ≠ C p.2 p.1}) = 0 := by
    rw [← measure_congr hae, Measure.map_apply (hP.measurable_shift s) hN']
    exact measure_preimage_shift_eq_zero_of_isMarkovFamily hP hN' hzero x s
  refine measure_mono_null ?_ (Measure.preimage_null_of_map_null (hP.measurable_shift s).aemeasurable hmap)
  intro ω hω
  obtain ⟨t, ht⟩ := not_forall.1 hω
  exact ⟨(θ s ω, t), ht, rfl⟩

/-- If a continuous additive functional `C` is almost surely equal to `A` under every `P_x`, and if
`A` is progressive, then `A` is a continuous additive functional. The progressive measurability of
`A` cannot be replaced by adaptedness. -/
theorem isContinuousAdditiveFunctional_of_indistinguishable {X : ℝ≥0 → Ω → E} (hP : IsMarkovFamily X 𝓕 θ P) {C : ℝ≥0 → Ω → ℝ}
    (hC : IsContinuousAdditiveFunctional P 𝓕 θ ζ C) (hCp : IsProgressive 𝓕 C) (hA : IsProgressive 𝓕 A)
    (hAC : ∀ x, Indistinguishable (P x) A C) : IsContinuousAdditiveFunctional P 𝓕 θ ζ A where
  adapted := hA.adapted
  ae_zero x := by
    filter_upwards [hAC x, hC.ae_zero x] with ω h h0
    rw [h, h0]
  ae_monotone x := by
    filter_upwards [hAC x, hC.ae_monotone x] with ω h h0
    simpa only [h] using h0
  ae_continuous x := by
    filter_upwards [hAC x, hC.ae_continuous x] with ω h h0
    simpa only [h] using h0
  ae_eq_of_lifetime_le x := by
    filter_upwards [hAC x, hC.ae_eq_of_lifetime_le x] with ω h h0
    simpa only [h] using h0
  ae_add x s := by
    filter_upwards [hAC x, hC.ae_add x s, ae_forall_shift_eq_of_indistinguishable hP hA hCp hAC x s] with ω h h0 hs t ht
    rw [h, h, hs, h0 t ht]

/-- [kallenberg2021], before Lemma 29.19, the choice of a null set that does not depend on `t`: for
a Markov family, a process `A` is additive in the weak sense, with a null set for each pair
`(s, t)`, iff it is adapted and almost surely equal, under every `P_x`, to a continuous additive
functional `C` which is progressive. The book also assumes that the filtration is right-continuous;
it is not needed. The version is `C = leftVersion A`. -/
theorem exists_isProgressive_indistinguishable_iff_ae_add_fixedTimes {X : ℝ≥0 → Ω → E} (hP : IsMarkovFamily X 𝓕 θ P) :
    (Adapted 𝓕 A ∧
      (∀ x, ∀ᵐ ω ∂P x, A 0 ω = 0 ∧ Monotone (fun t ↦ A t ω) ∧ Continuous (fun t ↦ A t ω) ∧
        ∀ s t : ℝ≥0, ζ ω ≤ s → s ≤ t → A t ω = A s ω) ∧
      ∀ x (s t : ℝ≥0), ∀ᵐ ω ∂P x, (s : WithTop ℝ≥0) < ζ ω → A (s + t) ω = A s ω + A t (θ s ω)) ↔
      Adapted 𝓕 A ∧ ∃ C : ℝ≥0 → Ω → ℝ, IsContinuousAdditiveFunctional P 𝓕 θ ζ C ∧ IsProgressive 𝓕 C ∧
        ∀ x, Indistinguishable (P x) A C := by
  constructor
  · rintro ⟨hA, hpath, hadd⟩
    have hCp : IsProgressive 𝓕 (leftVersion A) := isProgressive_leftVersion hA
    have hAC (x : E) : ∀ᵐ ω ∂P x, ∀ t, leftVersion A t ω = A t ω := by
      filter_upwards [hpath x] with ω h t
      exact leftVersion_eq_of_continuous h.2.2.1 t
    refine ⟨hA, leftVersion A, ⟨hCp.adapted, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x s ↦ ?_⟩, hCp,
      fun x ↦ ?_⟩
    · filter_upwards [hAC x, hpath x] with ω h h0
      rw [h, h0.1]
    · filter_upwards [hAC x, hpath x] with ω h h0
      simpa only [h] using h0.2.1
    · filter_upwards [hAC x, hpath x] with ω h h0
      simpa only [h] using h0.2.2.1
    · filter_upwards [hAC x, hpath x] with ω h h0
      simpa only [h] using h0.2.2.2
    · have hall : ∀ᵐ ω ∂P x, ∀ n k : ℕ, (s : WithTop ℝ≥0) < ζ ω →
          A (s + (k : ℝ≥0) / 2 ^ n) ω = A s ω + A ((k : ℝ≥0) / 2 ^ n) (θ s ω) :=
        ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦ hadd x s _
      filter_upwards [hAC x, hpath x, hall] with ω h h0 hd t ht
      have hlim : Tendsto (fun n ↦ A (s + dyad n t) ω - A s ω) atTop (𝓝 (A (s + t) ω - A s ω)) :=
        ((h0.2.2.1.tendsto (s + t)).comp (tendsto_const_nhds.add (tendsto_dyad t))).sub_const _
      have hshift : leftVersion A t (θ s ω) = A (s + t) ω - A s ω := by
        refine leftVersion_eq_of_tendsto (hlim.congr fun n ↦ ?_)
        have := hd n ⌊2 ^ n * t⌋₊ ht
        rw [dyad, this, add_sub_cancel_left]
      rw [h, h, hshift]
      ring
    · filter_upwards [hAC x] with ω h t
      exact (h t).symm
  · rintro ⟨hA, C, hC, -, hAC⟩
    refine ⟨hA, fun x ↦ ?_, fun x s t ↦ ?_⟩
    · filter_upwards [hAC x, hC.ae_zero x, hC.ae_monotone x, hC.ae_continuous x, hC.ae_eq_of_lifetime_le x]
        with ω h h0 h1 h2 h3
      simp only [h]
      exact ⟨h0, h1, h2, h3⟩
    · have hN : MeasurableSet {ω | A t ω ≠ C t ω} :=
        (measurableSet_eq_fun ((hA t).mono (𝓕.le t) le_rfl) ((hC.adapted t).mono (𝓕.le t) le_rfl)).compl
      have hzero (y : E) : P y {ω | A t ω ≠ C t ω} = 0 :=
        ae_iff.1 ((hAC y).mono fun ω h ↦ h t)
      have hs : ∀ᵐ ω ∂P x, A t (θ s ω) = C t (θ s ω) :=
        ae_iff.2 (measure_preimage_shift_eq_zero_of_isMarkovFamily hP hN hzero x s)
      filter_upwards [hAC x, hC.ae_add x s, hs] with ω h h0 hω ht
      rw [h, h, hω, h0 t ht]

end Shift

end Kallenberg.Internal.LocalTime
