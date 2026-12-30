/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.ResolventRangeDensity
public import Kallenberg.Internal.Feller.SemigroupContinuityEquations
public import Kallenberg.Internal.Feller.GeneratorResolvent
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Auxiliary results ([kallenberg2021], 17.5, and the comparison of two semigroups)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Generator`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- A shifted difference of times adds up in `ℝ≥0`. -/
private lemma toNNReal_sub_add_toNNReal {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    (a - b).toNNReal + b.toNNReal = a.toNNReal := by
  apply NNReal.coe_inj.mp
  rw [NNReal.coe_add, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal b hb,
    Real.coe_toNNReal a (by linarith)]
  ring

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- A time difference of two semigroup actions rewrites as a single action by the difference. -/
private lemma interpolation_sub_eq (hT : IsFellerSemigroup T) (hT' : IsFellerSemigroup T')
    (f : (semigroupGenerator T).domain) (t : ℝ≥0) {s h : ℝ}
    (hs : 0 ≤ s) (hh : 0 < h) (hst : s + h ≤ (t : ℝ)) :
    T' (t - (s + h)).toNNReal (T (s + h).toNNReal f) -
        T' (t - s).toNNReal (T s.toNNReal f) =
      T' (t - (s + h)).toNNReal
        (T h.toNNReal (T s.toNNReal f) - T' h.toNNReal (T s.toNNReal f)) := by
  have huv : (t - (s + h)).toNNReal + h.toNNReal = (t - s).toNNReal := by
    have := toNNReal_sub_add_toNNReal (a := (t : ℝ) - s) (b := h) hh.le (by linarith)
    rwa [show (t : ℝ) - s - h = t - (s + h) by ring] at this
  have hsw : s.toNNReal + h.toNNReal = (s + h).toNNReal :=
    (Real.toNNReal_add hs hh.le).symm
  have h1 : T (s + h).toNNReal f = T h.toNNReal (T s.toNNReal f) := by
    rw [← hsw, add_comm, hT.add h.toNNReal s.toNNReal]
    rfl
  have h2 : T' (t - s).toNNReal (T s.toNNReal f) =
      T' (t - (s + h)).toNNReal (T' h.toNNReal (T s.toNNReal f)) := by
    rw [← huv, hT'.add (t - (s + h)).toNNReal h.toNNReal]
    rfl
  rw [h2, h1, map_sub]

/-- The interpolation between two semigroup orbits is continuous. -/
private lemma continuous_interpolation (hT : IsFellerSemigroup T) (hT' : IsFellerSemigroup T')
    (f : (semigroupGenerator T).domain) (t : ℝ≥0) :
    Continuous (fun s : ℝ ↦ T' (t - s).toNNReal (T s.toNNReal f)) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  have h1 : Tendsto (fun s : ℝ ↦ (t - s).toNNReal) (𝓝 s₀) (𝓝 ((t - s₀).toNNReal)) :=
    (continuous_real_toNNReal.tendsto ((t : ℝ) - s₀)).comp
      ((continuous_const.sub continuous_id).tendsto s₀)
  have h2 : Tendsto (fun s : ℝ ↦ T s.toNNReal f) (𝓝 s₀) (𝓝 (T s₀.toNNReal f)) := by
    have hcont : Tendsto (fun s : ℝ ↦ s.toNNReal) (𝓝 s₀) (𝓝 s₀.toNNReal) :=
      continuous_real_toNNReal.tendsto s₀
    simpa using tendsto_apply_of_tendsto hT hcont tendsto_const_nhds
  exact tendsto_apply_of_tendsto hT' h1 h2

/-- The slope of the interpolation converges to the commutator of the generators. -/
private lemma tendsto_interpolation_slope (hT : IsFellerSemigroup T) (hT' : IsFellerSemigroup T')
    (f : (semigroupGenerator T).domain) (t : ℝ≥0)
    (hf : ∀ s : ℝ≥0, s ≤ t → T s f ∈ (semigroupGenerator T').domain)
    {s : ℝ} (hs0 : 0 ≤ s) (hst : s < (t : ℝ)) :
    Tendsto
      (fun h : ℝ ↦ h⁻¹ • (T' (t - (s + h)).toNNReal (T (s + h).toNNReal f) -
        T' (t - s).toNNReal (T s.toNNReal f)))
      (𝓝[>] 0)
      (𝓝 (T' (t - s).toNNReal
        (semigroupGenerator T ⟨T s.toNNReal f, (semigroupGenerator_comm hT s.toNNReal f).choose⟩ -
          semigroupGenerator T' ⟨T s.toNNReal f,
            hf s.toNNReal ((Real.toNNReal_le_iff_le_coe).mpr hst.le)⟩))) := by
  let y : C₀(S, ℝ) := T s.toNNReal f
  let hmT : y ∈ (semigroupGenerator T).domain := (semigroupGenerator_comm hT s.toNNReal f).choose
  let hmT' : y ∈ (semigroupGenerator T').domain :=
    hf s.toNNReal ((Real.toNNReal_le_iff_le_coe).mpr hst.le)
  have hA : Tendsto (fun h : ℝ ↦ h⁻¹ • (T h.toNNReal y - y)) (𝓝[>] 0)
      (𝓝 (semigroupGenerator T ⟨y, hmT⟩)) := by
    have hspec := (⟨y, hmT⟩ : (semigroupGenerator T).domain).2.choose_spec
    have hreal := (tendsto_nhdsGT_zero_iff_toNNReal
      (F := fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ • (T h y - y))).mp hspec
    refine hreal.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [Real.coe_toNNReal h hh.le]
  have hA' : Tendsto (fun h : ℝ ↦ h⁻¹ • (T' h.toNNReal y - y)) (𝓝[>] 0)
      (𝓝 (semigroupGenerator T' ⟨y, hmT'⟩)) := by
    have hspec := (⟨y, hmT'⟩ : (semigroupGenerator T').domain).2.choose_spec
    have hreal := (tendsto_nhdsGT_zero_iff_toNNReal
      (F := fun h : ℝ≥0 ↦ (h : ℝ)⁻¹ • (T' h y - y))).mp hspec
    refine hreal.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [Real.coe_toNNReal h hh.le]
  have hF : Tendsto (fun h : ℝ ↦ h⁻¹ • (T h.toNNReal y - T' h.toNNReal y)) (𝓝[>] 0)
      (𝓝 (semigroupGenerator T ⟨y, hmT⟩ - semigroupGenerator T' ⟨y, hmT'⟩)) := by
    refine (hA.sub hA').congr' (Eventually.of_forall fun h ↦ ?_)
    rw [← smul_sub, sub_sub_sub_cancel_right]
  have hu : Tendsto (fun h : ℝ ↦ (t - (s + h)).toNNReal) (𝓝[>] 0)
      (𝓝 ((t - s).toNNReal)) := by
    have hcont : Continuous (fun h : ℝ ↦ ((t : ℝ) - (s + h)).toNNReal) :=
      continuous_real_toNNReal.comp (continuous_const.sub (continuous_const.add continuous_id))
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun h : ℝ ↦ T' (t - (s + h)).toNNReal (h⁻¹ • (T h.toNNReal y - T' h.toNNReal y)))
      (𝓝[>] 0)
      (𝓝 (T' (t - s).toNNReal
        (semigroupGenerator T ⟨y, hmT⟩ - semigroupGenerator T' ⟨y, hmT'⟩))) :=
    tendsto_apply_of_tendsto hT' hu hF
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < (t : ℝ) - s by linarith))] with h hh hhlt
  simp only [Set.mem_Ioi, Set.mem_Iio] at hh hhlt
  have hstle : s + h ≤ (t : ℝ) := by linarith
  rw [map_smul, ← interpolation_sub_eq hT hT' f t hs0 hh hstle]

/-- Step for [kallenberg2021], Lemma 17.5: if `T_s f` is in the domain of `A'` for every `s ≤ t`,
the interpolation `s ↦ T'_{t-s} T_s f` between two semigroup orbits is continuous, takes the values
`T'_t f` at `0` and `T_t f` at `t`, and its right derivative on `[0, t)` is
`T'_{t-s} (A T_s f - A' T_s f)`. -/
theorem hasDerivWithinAt_interpolation (hT : IsFellerSemigroup T) (hT' : IsFellerSemigroup T')
    (f : (semigroupGenerator T).domain) (t : ℝ≥0)
    (hf : ∀ s : ℝ≥0, s ≤ t → T s f ∈ (semigroupGenerator T').domain) :
    Continuous (fun s : ℝ ↦ T' (t - s).toNNReal (T s.toNNReal f)) ∧
      (fun s : ℝ ↦ T' (t - s).toNNReal (T s.toNNReal f)) 0 = T' t f ∧
      (fun s : ℝ ↦ T' (t - s).toNNReal (T s.toNNReal f)) t = T t f ∧
      ∀ s (hs : s ∈ Set.Ico (0 : ℝ) t),
        HasDerivWithinAt (fun x : ℝ ↦ T' (t - x).toNNReal (T x.toNNReal f))
          (T' (t - s).toNNReal
            (semigroupGenerator T ⟨T s.toNNReal f, (semigroupGenerator_comm hT s.toNNReal f).choose⟩ -
              semigroupGenerator T' ⟨T s.toNNReal f,
                hf s.toNNReal ((Real.toNNReal_le_iff_le_coe).mpr hs.2.le)⟩))
          (Set.Ici s) s := by
  refine ⟨continuous_interpolation hT hT' f t, ?_, ?_, fun s hs ↦ ?_⟩
  · simp only [sub_zero, Real.toNNReal_zero, Real.toNNReal_coe, hT.zero,
      ContinuousLinearMap.id_apply]
  · simp only [sub_self, Real.toNNReal_zero, Real.toNNReal_coe, hT'.zero,
      ContinuousLinearMap.id_apply]
  · let φ : ℝ → C₀(S, ℝ) := fun x ↦ T' (t - x).toNNReal (T x.toNNReal f)
    let D : C₀(S, ℝ) := T' (t - s).toNNReal
      (semigroupGenerator T ⟨T s.toNNReal f, (semigroupGenerator_comm hT s.toNNReal f).choose⟩ -
        semigroupGenerator T' ⟨T s.toNNReal f,
          hf s.toNNReal ((Real.toNNReal_le_iff_le_coe).mpr hs.2.le)⟩)
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (φ (s + h) - φ s)) (𝓝[>] 0) (𝓝 D) :=
      tendsto_interpolation_slope hT hT' f t hf hs.1 hs.2
    have hsub : Tendsto (fun x : ℝ ↦ x - s) (𝓝[>] s) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun x : ℝ ↦ x - s) := continuous_id.sub continuous_const
        simpa using (hc.tendsto s).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.mpr hx
    have hcomp : Tendsto (fun x : ℝ ↦ (x - s)⁻¹ • (φ (s + (x - s)) - φ s)) (𝓝[>] s) (𝓝 D) := by
      simpa only [Function.comp_def] using hslope.comp hsub
    have hslope' : Tendsto (slope φ s) (𝓝[>] s) (𝓝 D) := by
      refine hcomp.congr' (Eventually.of_forall fun x ↦ ?_)
      simp only [slope_def_module]
      rw [show s + (x - s) = x by ring]
    have hset : Set.Ici s \ {s} = Set.Ioi s := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi, lt_iff_le_and_ne]
      constructor
      · rintro ⟨hle, hne⟩; exact ⟨hle, Ne.symm hne⟩
      · rintro ⟨hle, hne⟩; exact ⟨hle, Ne.symm hne⟩
    rw [hasDerivWithinAt_iff_tendsto_slope, hset]
    exact hslope'

/-- Step for [kallenberg2021], Lemma 17.5: if `T_s f` is in the domain of `A'` and
`‖A T_s f - A' T_s f‖ ≤ C` for every `s ≤ t`, then `‖T_t f - T'_t f‖ ≤ C t`. -/
theorem norm_apply_sub_apply_le_of_forall_le (hT : IsFellerSemigroup T) (hT' : IsFellerSemigroup T')
    (f : (semigroupGenerator T).domain) (t : ℝ≥0)
    (hf : ∀ s : ℝ≥0, s ≤ t → T s f ∈ (semigroupGenerator T').domain)
    (C : ℝ)
    (hC : ∀ s : ℝ≥0, ∀ hs : s ≤ t,
      ‖semigroupGenerator T ⟨T s f, (semigroupGenerator_comm hT s f).choose⟩ -
        semigroupGenerator T' ⟨T s f, hf s hs⟩‖ ≤ C) :
    ‖T t f - T' t f‖ ≤ C * (t : ℝ) := by
  let φ : ℝ → C₀(S, ℝ) := fun s ↦ T' (t - s).toNNReal (T s.toNNReal f)
  let φ' : ℝ → C₀(S, ℝ) := fun s ↦
    if hs : s ∈ Set.Ico (0 : ℝ) t then
      T' (t - s).toNNReal
        (semigroupGenerator T ⟨T s.toNNReal f, (semigroupGenerator_comm hT s.toNNReal f).choose⟩ -
          semigroupGenerator T' ⟨T s.toNNReal f,
            hf s.toNNReal ((Real.toNNReal_le_iff_le_coe).mpr hs.2.le)⟩)
    else 0
  obtain ⟨hcont, h0, ht, hderiv⟩ := hasDerivWithinAt_interpolation hT hT' f t hf
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) t, ‖φ' s‖ ≤ C := by
    intro s hs
    simp only [φ', dite_eq_left hs]
    calc
      ‖T' (t - s).toNNReal
          (semigroupGenerator T ⟨T s.toNNReal f, (semigroupGenerator_comm hT s.toNNReal f).choose⟩ -
            semigroupGenerator T' ⟨T s.toNNReal f,
              hf s.toNNReal ((Real.toNNReal_le_iff_le_coe).mpr hs.2.le)⟩)‖
          ≤ ‖T' (t - s).toNNReal‖ *
            ‖semigroupGenerator T ⟨T s.toNNReal f, (semigroupGenerator_comm hT s.toNNReal f).choose⟩ -
              semigroupGenerator T' ⟨T s.toNNReal f,
                hf s.toNNReal ((Real.toNNReal_le_iff_le_coe).mpr hs.2.le)⟩‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * C :=
        mul_le_mul (hT'.norm_le_one _)
          (hC s.toNNReal ((Real.toNNReal_le_iff_le_coe).mpr hs.2.le)) (norm_nonneg _) zero_le_one
      _ = C := one_mul C
  have hmv := norm_image_sub_le_of_norm_deriv_right_le_segment
    (a := (0 : ℝ)) (b := (t : ℝ)) (f := φ) (f' := φ') (C := C)
    hcont.continuousOn (fun s hs => by
      simp only [φ', dite_eq_left hs]
      exact hderiv s hs) hbound (t : ℝ) (Set.right_mem_Icc.mpr t.coe_nonneg)
  change φ 0 = T' t f at h0
  change φ (t : ℝ) = T t f at ht
  rw [h0, ht, sub_zero] at hmv
  exact hmv

/-- Consequence of [kallenberg2021], Theorem 17.4 (ii) and (iii): the domain of the generator is
dense in `C₀(S)`. -/
theorem dense_domain_semigroupGenerator (hT : IsFellerSemigroup T) :
    Dense ((semigroupGenerator T).domain : Set C₀(S, ℝ)) := by
  rw [domain_semigroupGenerator_eq_range hT zero_lt_one]
  exact (range_fellerResolvent_eq_and_dense hT).2 1 zero_lt_one

/-- [kallenberg2021], Lemma 17.5: a Feller semigroup is determined by its generator. The
equality of the generators contains the equality of their domains. -/
theorem eq_of_semigroupGenerator_eq (hT : IsFellerSemigroup T) (hT' : IsFellerSemigroup T')
    (h : semigroupGenerator T = semigroupGenerator T') : T = T' := by
  funext t
  apply ContinuousLinearMap.ext
  intro f
  have heq : (fun g : C₀(S, ℝ) ↦ T t g) = fun g ↦ T' t g := by
    refine Continuous.ext_on (dense_domain_semigroupGenerator hT) (T t).continuous
      (T' t).continuous ?_
    intro g hg
    let u : (semigroupGenerator T).domain := ⟨g, hg⟩
    have hmem : ∀ s : ℝ≥0, s ≤ t → T s u ∈ (semigroupGenerator T').domain :=
      fun s _ ↦ h ▸ (semigroupGenerator_comm hT s u).choose
    have hzero : ∀ s : ℝ≥0, ∀ hs : s ≤ t,
        ‖semigroupGenerator T ⟨T s u, (semigroupGenerator_comm hT s u).choose⟩ -
          semigroupGenerator T' ⟨T s u, hmem s hs⟩‖ ≤ 0 := by
      intro s hs
      rw [(LinearPMap.ext_iff.mp h).2 (hf := (semigroupGenerator_comm hT s u).choose)
        (hg := hmem s hs), sub_self, norm_zero]
    have hle := norm_apply_sub_apply_le_of_forall_le hT hT' u t hmem 0 hzero
    rw [zero_mul] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  exact congrFun heq f

end Kallenberg.Internal.Feller
