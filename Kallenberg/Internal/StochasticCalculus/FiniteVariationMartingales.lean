/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.Compensator.ConstantMartingales

/-! # Auxiliary results

[kallenberg2021], 18.2: a continuous local martingale of finite variation is constant.

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.LocalMartingales`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

/-! ### The variation of a path on `[0, t]` -/

section Paths

variable {x : ℝ≥0 → ℝ}

/-- A path of locally finite variation has finite variation on every interval `[s, t]`. -/
theorem eVariationOn_Icc_ne_top (hx : LocallyBoundedVariationOn x Set.univ) (s t : ℝ≥0) :
    eVariationOn x (Set.Icc s t) ≠ ∞ := by
  simpa only [BoundedVariationOn, Set.univ_inter] using hx s t (Set.mem_univ _) (Set.mem_univ _)

/-- The variation on `[0, t]` is a nonnegative number. -/
theorem pathVariation_nonneg (x : ℝ≥0 → ℝ) (t : ℝ≥0) : 0 ≤ pathVariation x t :=
  ENNReal.toReal_nonneg

/-- The variation on `[0, 0]` is `0`. -/
theorem pathVariation_zero (x : ℝ≥0 → ℝ) : pathVariation x 0 = 0 := by
  simp [pathVariation]

attribute [local simp] pathVariation_zero

/-- For a path of locally finite variation, the variation on `[0, t]` is the real number
`pathVariation x t`. -/
theorem ofReal_pathVariation (hx : LocallyBoundedVariationOn x Set.univ) (t : ℝ≥0) :
    ENNReal.ofReal (pathVariation x t) = eVariationOn x (Set.Icc 0 t) :=
  ENNReal.ofReal_toReal (eVariationOn_Icc_ne_top hx 0 t)

/-- The variation on `[0, t]` is the sum of those on `[0, s]` and on `[s, t]`. -/
theorem pathVariation_add_eVariationOn (hx : LocallyBoundedVariationOn x Set.univ) {s t : ℝ≥0} (hst : s ≤ t) :
    pathVariation x s + (eVariationOn x (Set.Icc s t)).toReal = pathVariation x t := by
  have h := eVariationOn.Icc_add_Icc x (s := Set.univ) (zero_le (a := s)) hst (Set.mem_univ s)
  simp only [Set.univ_inter] at h
  rw [pathVariation, pathVariation, ← h,
    ENNReal.toReal_add (eVariationOn_Icc_ne_top hx 0 s) (eVariationOn_Icc_ne_top hx s t)]

/-- The variation of a path on `[0, t]` is nondecreasing in `t`. -/
theorem monotone_pathVariation (hx : LocallyBoundedVariationOn x Set.univ) : Monotone (pathVariation x) :=
  fun _ _ hst ↦ ENNReal.toReal_mono (eVariationOn_Icc_ne_top hx 0 _)
    (eVariationOn.mono x (Set.Icc_subset_Icc_right hst))

/-- An increment of a path is at most the increment of its variation. -/
theorem abs_sub_le_pathVariation_sub (hx : LocallyBoundedVariationOn x Set.univ) {s t : ℝ≥0} (hst : s ≤ t) :
    |x t - x s| ≤ pathVariation x t - pathVariation x s := by
  rw [← pathVariation_add_eVariationOn hx hst, add_sub_cancel_left, ← Real.dist_eq]
  exact BoundedVariationOn.dist_le (eVariationOn_Icc_ne_top hx s t) (Set.right_mem_Icc.2 hst) (Set.left_mem_Icc.2 hst)

/-- The variation on `[0, t]` of a right-continuous path of locally finite variation is
right-continuous in `t`. -/
theorem isRightContinuous_pathVariation (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    IsRightContinuous (pathVariation x) := by
  intro t
  have h := hx.tendsto_eVariationOn_Icc_right (x := t) (l := x t) (by simpa using (hrc t).tendsto) (Set.mem_univ t)
  simp only [Set.univ_inter, edist_self] at h
  have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_add (pathVariation x t)
  rw [ENNReal.toReal_zero, add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact pathVariation_add_eVariationOn hx (le_of_lt hy)

/-- The variation on `[0, t]` of a continuous path of locally finite variation is continuous in `t`.
-/
theorem continuous_pathVariation (hx : LocallyBoundedVariationOn x Set.univ) (hc : Continuous x) :
    Continuous (pathVariation x) := by
  refine continuous_iff_continuousAt.2 fun t ↦ continuousAt_iff_continuous_left'_right'.2
    ⟨?_, isRightContinuous_pathVariation hx hc.isRightContinuous t⟩
  have h := hx.tendsto_eVariationOn_Icc_left (x := t) (l := x t)
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (Set.mem_univ t)
  simp only [Set.univ_inter, edist_self] at h
  have h1 := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_sub (pathVariation x t)
  rw [ENNReal.toReal_zero, sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact sub_eq_of_eq_add (pathVariation_add_eVariationOn hx (le_of_lt hy)).symm

/-- The variation on a set, computed with finite families of points instead of sequences. -/
private lemma eVariationOn_eq_iSup_fin (x : ℝ≥0 → ℝ) (D : Set ℝ≥0) :
    eVariationOn x D = ⨆ p : Σ n : ℕ, {v : Fin (n + 1) → D // Monotone v},
      ∑ i : Fin p.1, edist (x (p.2.1 i.succ)) (x (p.2.1 i.castSucc)) := by
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨n, u, hu, hD⟩
    refine le_iSup_of_le ⟨n, fun i ↦ ⟨u i, hD i⟩, fun i j hij ↦ hu hij⟩ (le_of_eq ?_)
    exact Finset.sum_range fun i ↦ edist (x (u (i + 1))) (x (u i))
  · refine iSup_le ?_
    rintro ⟨n, v, hv⟩
    let u : ℕ → ℝ≥0 := fun i ↦ v ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩
    have hu : Monotone u := fun i j hij ↦ hv (Fin.mk_le_mk.2 (min_le_min_right n hij))
    refine le_trans (le_of_eq ?_) (eVariationOn.sum_le (f := x) (s := D) (n := n) hu fun i ↦ (v _).2)
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : u (i + 1) = v i.succ := by
      simp only [u]
      congr 2
      exact Fin.ext (min_eq_left i.2)
    have h2 : u i = v i.castSucc := by
      simp only [u]
      congr 2
      exact Fin.ext (min_eq_left i.2.le)
    rw [h1, h2]

/-- For a right-continuous path, the variation on `[0, t]` is the variation on the countable set of
the times `min t (j / (k + 1))`. -/
private lemma eVariationOn_Icc_eq_countable (hrc : IsRightContinuous x) (t : ℝ≥0) :
    eVariationOn x (Set.Icc 0 t) =
      eVariationOn x (Set.range fun p : ℕ × ℕ ↦ min t ((p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1))) := by
  apply le_antisymm
  · let φ : ℕ → ℝ≥0 → ℝ≥0 := fun k s ↦ min t ((⌈s * ((k : ℝ≥0) + 1)⌉₊ : ℝ≥0) / ((k : ℝ≥0) + 1))
    have hφ : ∀ s ∈ Set.Icc 0 t, Tendsto (fun k ↦ (x ∘ φ k) s) atTop (𝓝 (x s)) := by
      intro s hs
      have h2 (k : ℕ) : s ≤ φ k s :=
        le_min hs.2 ((le_div_iff₀ (by positivity)).2 (Nat.le_ceil _))
      have h3 (k : ℕ) : φ k s ≤ s + 1 / ((k : ℝ≥0) + 1) := by
        have hk : (k : ℝ≥0) + 1 ≠ 0 := by positivity
        refine (min_le_right _ _).trans ?_
        rw [div_le_iff₀ (by positivity), add_mul, one_div_mul_cancel hk]
        exact (Nat.ceil_lt_add_one zero_le).le
      have h4 : Tendsto (fun k ↦ φ k s) atTop (𝓝 s) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h2 h3
        simpa using (tendsto_const_nhds (x := s)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
      have h5 : ContinuousWithinAt x (Set.Ici s) s := continuousWithinAt_Ioi_iff_Ici.1 (hrc s)
      exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, .of_forall h2⟩)
    refine le_of_forall_lt fun v hv ↦ ?_
    obtain ⟨k, hk⟩ := (eVariationOn.lowerSemicontinuous_aux hφ hv).exists
    refine hk.trans_le (eVariationOn.comp_le_of_monotoneOn x (φ k) ?_ ?_)
    · intro a _ b _ hab
      simp only [φ]
      gcongr
    · exact fun s _ ↦ ⟨(⌈s * ((k : ℝ≥0) + 1)⌉₊, k), rfl⟩
  · refine eVariationOn.mono x ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨zero_le, min_le_left _ _⟩

end Paths

/-! ### The variation process -/

section Processes

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The variation of a process on a countable set of times is measurable. -/
private lemma measurable_eVariationOn_countable {Ω : Type*} {m : MeasurableSpace Ω} {A : ℝ≥0 → Ω → ℝ} {D : Set ℝ≥0}
    (hD : D.Countable) (hA : ∀ s ∈ D, Measurable (A s)) : Measurable fun ω ↦ eVariationOn (fun s ↦ A s ω) D := by
  simp only [eVariationOn_eq_iSup_fin]
  have : Countable D := hD.to_subtype
  exact Measurable.iSup fun p ↦ Finset.measurable_sum _ fun i _ ↦
    (hA _ (p.2.1 i.succ).2).edist (hA _ (p.2.1 i.castSucc).2)

/-- For an adapted process with right-continuous paths, the variation on `[0, t]`, in `[0, ∞]`, is
measurable for `𝓕 t`. -/
theorem measurable_eVariationOn_Icc {A : ℝ≥0 → Ω → ℝ} (hA : Adapted 𝓕 A)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ A t ω) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω ↦ eVariationOn (fun s ↦ A s ω) (Set.Icc 0 t) := by
  simp only [fun ω ↦ eVariationOn_Icc_eq_countable (hrc ω) t]
  refine measurable_eVariationOn_countable (Set.countable_range _) ?_
  rintro _ ⟨p, rfl⟩
  exact (hA _).mono (𝓕.mono (min_le_left _ _)) le_rfl

/-- The variation process of an adapted process with right-continuous paths is adapted. It is meant
for paths of locally finite variation; the variation is read as `0` where it is infinite. -/
theorem adapted_pathVariation {A : ℝ≥0 → Ω → ℝ} (hA : Adapted 𝓕 A)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ A t ω) :
    Adapted 𝓕 fun t ω ↦ pathVariation (fun s ↦ A s ω) t :=
  fun t ↦ (measurable_eVariationOn_Icc hA hrc t).ennreal_toReal

/-- A path stopped at a time up to which its variation is at most `c`, and centered, has total
variation at most `c`. -/
theorem eVariationOn_stoppedProcess_sub_le {M : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} {ω : Ω} {c : ℝ}
    (hx : LocallyBoundedVariationOn (fun t ↦ M t ω) Set.univ)
    (hc : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω → pathVariation (fun s ↦ M s ω) t ≤ c) :
    eVariationOn (fun t ↦ stoppedProcess M τ t ω - M 0 ω) Set.univ ≤ ENNReal.ofReal c := by
  let g : ℝ≥0 → ℝ≥0 := fun t ↦ (min (t : WithTop ℝ≥0) (τ ω)).untopA
  have hg : Monotone g := fun a b hab ↦ by
    rw [← WithTop.coe_le_coe, coe_untopA_min, coe_untopA_min]
    exact min_le_min_right _ (WithTop.coe_le_coe.2 hab)
  refine iSup_le ?_
  rintro ⟨n, u, hu, -⟩
  calc ∑ i ∈ Finset.range n, edist (stoppedProcess M τ (u (i + 1)) ω - M 0 ω) (stoppedProcess M τ (u i) ω - M 0 ω)
      = ∑ i ∈ Finset.range n, edist (M (g (u (i + 1))) ω) (M (g (u i)) ω) :=
        Finset.sum_congr rfl fun i _ ↦ edist_sub_right _ _ _
    _ ≤ eVariationOn (fun s ↦ M s ω) (Set.Icc 0 (g (u n))) :=
        eVariationOn.sum_le_of_monotoneOn_Iic (f := fun s ↦ M s ω) (u := fun i ↦ g (u i))
          ((hg.comp hu).monotoneOn _) fun i hi ↦ ⟨zero_le, hg (hu hi)⟩
    _ = ENNReal.ofReal (pathVariation (fun s ↦ M s ω) (g (u n))) := (ofReal_pathVariation hx _).symm
    _ ≤ ENNReal.ofReal c :=
        ENNReal.ofReal_le_ofReal (hc _ (by rw [coe_untopA_min]; exact min_le_right _ _))

end Processes

/-! ### Local martingales of finite variation -/

section LocalMartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Proposition 18.2, the direct implication: a local martingale with almost
surely continuous paths of locally finite variation is almost surely constant in time. -/
theorem ae_const_of_isLocalMartingale_of_finiteVariation (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) (hv : HasLocallyFiniteVariation P M) :
    ∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω := by
  have h0 : LocallyBoundedVariationOn (fun _ : ℝ≥0 ↦ (0 : ℝ)) Set.univ := fun a b _ _ ↦ by
    rw [BoundedVariationOn, eVariationOn.constant_on]
    · exact ENNReal.zero_ne_top
    · rintro _ ⟨_, -, rfl⟩ _ ⟨_, -, rfl⟩
      rfl
  obtain ⟨N, hNad, hN, hMN⟩ := exists_continuous_indistinguishable_of_ae h𝓕 hM.stronglyAdapted hc
    (p := fun x ↦ LocallyBoundedVariationOn x Set.univ) h0 hv
  obtain ⟨σ, hσ, hmart⟩ := (IsLocalMartingale.congr_indistinguishable h𝓕 hM hMN).exists_localizing
  have hNrc (ω : Ω) : IsRightContinuous fun t ↦ N t ω := (hN ω).1.isRightContinuous
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ pathVariation (fun s ↦ N s ω) t
  have hWad : StronglyAdapted 𝓕 W :=
    fun t ↦ (adapted_pathVariation (fun s ↦ (hNad s).measurable) hNrc t).stronglyMeasurable
  have hWc (ω : Ω) : Continuous fun t ↦ W t ω := continuous_pathVariation (hN ω).2 (hN ω).1
  have hρ := isLocalizingSequence_firstLevel (P := P) h𝓕 hWad hWc
  have hτ := hσ.min hρ
  have key (n : ℕ) : ∀ᵐ ω ∂P, ∀ t, stoppedProcess N ((σ ⊓ fun n : ℕ ↦
      debut {p : ℝ≥0 × Ω | (n : ℝ) ≤ W p.1 p.2}) n) t ω - N 0 ω = 0 := by
    have h1 := martingale_stoppedProcess_sub_initial_of_le h𝓕 (.of_forall hNrc) (hmart n) (hτ.isStoppingTime n)
      (fun ω ↦ min_le_left _ _)
    have h2 := Kallenberg.Internal.Compensator.ae_const_of_ae_continuous_of_integrableVariation h𝓕 h1
      (.of_forall fun ω ↦ (continuous_stoppedProcess (hN ω).1 _).sub continuous_const) ?_
    · filter_upwards [h2] with ω hω t
      refine (hω t).trans ?_
      rw [stoppedProcess_zero_time, sub_self]
    · refine (lintegral_mono fun ω ↦ eVariationOn_stoppedProcess_sub_le (c := n) (hN ω).2 fun t ht ↦ ?_).trans_lt
        (?_ : ∫⁻ _, ENNReal.ofReal (n : ℝ) ∂P < ∞)
      · refine le_of_le_firstLevel (Y := W) (hWc ω) ?_ (ht.trans (min_le_right _ _))
        simp [W, pathVariation_zero]
      · simp
  filter_upwards [ae_all_iff.2 key, hτ.tendsto_top, hMN] with ω hω htop hMNω t
  obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  have h1 := hω n t
  rw [stoppedProcess_eq_of_le (le_of_lt hn)] at h1
  rw [hMNω t, hMNω 0]
  exact sub_eq_zero.1 h1

/-- [kallenberg2021], Proposition 18.2, in the form used for uniqueness: a local martingale with
almost surely continuous paths of locally finite variation, and with value `0` at time `0`, is
indistinguishable from `0`. -/
theorem ae_eq_zero_of_isLocalMartingale_of_finiteVariation (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω) (h0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hv : HasLocallyFiniteVariation P M) : ∀ᵐ ω ∂P, ∀ t, M t ω = 0 := by
  filter_upwards [ae_const_of_isLocalMartingale_of_finiteVariation h𝓕 hM hc hv, h0] with ω hω h0ω t
  rw [hω t, h0ω]

/-- [kallenberg2021], Proposition 18.2: a continuous local martingale has locally finite variation
iff it is almost surely constant in time. -/
theorem hasLocallyFiniteVariation_iff_ae_const (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    HasLocallyFiniteVariation P M ↔ ∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω := by
  refine ⟨ae_const_of_isLocalMartingale_of_finiteVariation h𝓕 hM.toIsLocalMartingale hM.continuous, fun h ↦ ?_⟩
  filter_upwards [h] with ω hω a b _ _
  rw [BoundedVariationOn, eVariationOn.constant_on]
  · exact ENNReal.zero_ne_top
  · rintro _ ⟨s, -, rfl⟩ _ ⟨t, -, rfl⟩
    exact (hω s).trans (hω t).symm

end LocalMartingales

end Kallenberg.Internal.StochasticCalculus
