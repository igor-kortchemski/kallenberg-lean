/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.CenteredJumpSums

/-! # Sums of independent centered jumps at fixed times

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.IndependentIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LevyProcesses

section Tightness

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- Symmetrization preserves tightness of a family of laws indexed by `ℕ`. -/
private lemma isTightMeasureSet_range_symmetrizedLaw {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ n, AEMeasurable (X n) P)
    (htight : IsTightMeasureSet (Set.range fun n => P.map (X n))) :
    IsTightMeasureSet (Set.range fun n => symmetrizedLaw (P.map (X n))) := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight ⊢
  intro ε hε
  obtain ⟨K, hKcomp, hK⟩ := htight (ε / 2) (ENNReal.half_pos hε.ne')
  let L : Set (EuclideanSpace ℝ (Fin d)) :=
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 - p.2) '' (K ×ˢ K)
  have hLcomp : IsCompact L :=
    (hKcomp.prod hKcomp).image (by fun_prop)
  refine ⟨L, hLcomp, fun μ hμ => ?_⟩
  obtain ⟨n, rfl⟩ := hμ
  have hmeas_sub : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      p.1 - p.2 := by fun_prop
  have hpre : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 - p.2) ⁻¹' Lᶜ ⊆
      (K ×ˢ K)ᶜ := by
    intro p hp hpK
    exact hp ⟨(p.1, p.2), hpK, rfl⟩
  have hprod : ((P.map (X n)).prod (P.map (X n))) (K ×ˢ K)ᶜ ≤
      2 * (P.map (X n)) Kᶜ := by
    have hsub : (K ×ˢ K)ᶜ ⊆ (Kᶜ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) ∪
        ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Kᶜ) := by
      intro p hp
      by_cases h1 : p.1 ∈ K
      · by_cases h2 : p.2 ∈ K
        · exact absurd ⟨h1, h2⟩ hp
        · exact Or.inr ⟨trivial, h2⟩
      · exact Or.inl ⟨h1, trivial⟩
    have huniv : (P.map (X n)) (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = 1 := by
      rw [Measure.map_apply_of_aemeasurable (hXm n) MeasurableSet.univ]
      simp
    have h1 : ((P.map (X n)).prod (P.map (X n)))
        (Kᶜ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) = (P.map (X n)) Kᶜ := by
      rw [Measure.prod_prod, huniv, mul_one]
    have h2 : ((P.map (X n)).prod (P.map (X n)))
        ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Kᶜ) = (P.map (X n)) Kᶜ := by
      rw [Measure.prod_prod, huniv, one_mul]
    calc ((P.map (X n)).prod (P.map (X n))) (K ×ˢ K)ᶜ
        ≤ ((P.map (X n)).prod (P.map (X n)))
            ((Kᶜ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) ∪
              ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Kᶜ)) := measure_mono hsub
      _ ≤ ((P.map (X n)).prod (P.map (X n)))
            (Kᶜ ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) +
          ((P.map (X n)).prod (P.map (X n)))
            ((Set.univ : Set (EuclideanSpace ℝ (Fin d))) ×ˢ Kᶜ) := measure_union_le _ _
      _ = (P.map (X n)) Kᶜ + (P.map (X n)) Kᶜ := by rw [h1, h2]
      _ = 2 * (P.map (X n)) Kᶜ := by
        rw [two_mul]
  unfold symmetrizedLaw
  rw [Measure.map_apply hmeas_sub hLcomp.isClosed.measurableSet.compl]
  calc ((P.map (X n)).prod (P.map (X n)))
        ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 - p.2) ⁻¹' Lᶜ)
      ≤ ((P.map (X n)).prod (P.map (X n))) (K ×ˢ K)ᶜ := measure_mono hpre
    _ ≤ 2 * (P.map (X n)) Kᶜ := hprod
    _ ≤ 2 * (ε / 2) := by
        gcongr
        exact hK (P.map (X n)) ⟨n, rfl⟩
    _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)

/-- Almost sure convergence implies tightness of the laws. -/
private lemma isTightMeasureSet_range_map_of_ae_tendsto {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ n, AEMeasurable (X n) P) {Z : Ω → EuclideanSpace ℝ (Fin d)} (hZm : AEMeasurable Z P)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Z ω))) :
    IsTightMeasureSet (Set.range fun n => P.map (X n)) := by
  classical
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  have hZtight : IsTightMeasureSet ({P.map Z} : Set (Measure (EuclideanSpace ℝ (Fin d)))) :=
    isTightMeasureSet_singleton
  obtain ⟨K, hKcomp, hK⟩ :=
    (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hZtight)
      (ε / 2) (ENNReal.half_pos hε.ne')
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  have hBcomp : IsCompact B := ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  let K' : Set (EuclideanSpace ℝ (Fin d)) :=
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => p.1 + p.2) '' (K ×ˢ B)
  have hK'comp : IsCompact K' := (hKcomp.prod hBcomp).image (by fun_prop)
  have hconvM : TendstoInMeasure P X atTop Z :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hXm n).aestronglyMeasurable) hconv
  have hbad := hconvM 1 (by norm_num)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1
    (hbad.eventually (Iio_mem_nhds (ENNReal.half_pos hε.ne')))
  have hEarly : ∀ n : Fin N0, ∃ L : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact L ∧ (P.map (X n.1)) Lᶜ ≤ ε := by
    intro n
    have ht : IsTightMeasureSet ({P.map (X n.1)} : Set (Measure (EuclideanSpace ℝ (Fin d)))) :=
      isTightMeasureSet_singleton
    obtain ⟨L, hLc, hLk⟩ :=
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht) ε hε
    exact ⟨L, hLc, hLk (P.map (X n.1)) (Set.mem_singleton _)⟩
  choose L hLcomp hL using hEarly
  let Lall : Set (EuclideanSpace ℝ (Fin d)) := ⋃ n : Fin N0, L n
  have hLallcomp : IsCompact Lall := isCompact_iUnion hLcomp
  let K'' : Set (EuclideanSpace ℝ (Fin d)) := K' ∪ Lall
  have hK''comp : IsCompact K'' := hK'comp.union hLallcomp
  refine ⟨K'', hK''comp, fun μ hμ => ?_⟩
  obtain ⟨n, rfl⟩ := hμ
  by_cases hn : n < N0
  · have hsub : K''ᶜ ⊆ (L ⟨n, hn⟩)ᶜ := by
      intro x hx hxL
      exact hx (Or.inr (Set.mem_iUnion.2 ⟨⟨n, hn⟩, hxL⟩))
    exact (measure_mono hsub).trans (hL ⟨n, hn⟩)
  · have hnge : N0 ≤ n := le_of_not_gt hn
    have hK''c_sub : K''ᶜ ⊆ K'ᶜ := by
      intro x hx hxK'
      exact hx (Or.inl hxK')
    refine (measure_mono hK''c_sub).trans ?_
    have hmeasKc : MeasurableSet Kᶜ := hKcomp.isClosed.measurableSet.compl
    have hmeasK'c : MeasurableSet K'ᶜ := hK'comp.isClosed.measurableSet.compl
    have hmapK' : (P.map (X n)) K'ᶜ = P ((X n) ⁻¹' K'ᶜ) :=
      Measure.map_apply_of_aemeasurable (hXm n) hmeasK'c
    rw [hmapK']
    have hpre : (X n) ⁻¹' K'ᶜ ⊆ (Z ⁻¹' Kᶜ) ∪ {ω | 1 ≤ edist (X n ω) (Z ω)} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have hZK : Z ω ∈ K := by simpa [Set.mem_compl_iff] using hnot.1
      have hdist_lt : dist (X n ω) (Z ω) < 1 := by
        have hlt : ENNReal.ofReal (dist (X n ω) (Z ω)) < ENNReal.ofReal (1 : ℝ) := by
          simpa [edist_dist] using hnot.2
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).1 hlt
      have hmemB : X n ω - Z ω ∈ B := by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
        exact hdist_lt.le
      have hmemK' : X n ω ∈ K' := by
        refine ⟨(Z ω, X n ω - Z ω), ⟨hZK, hmemB⟩, ?_⟩
        simp
      exact hω hmemK'
    have hmapZ : P (Z ⁻¹' Kᶜ) = (P.map Z) Kᶜ :=
      (Measure.map_apply_of_aemeasurable hZm hmeasKc).symm
    calc P ((X n) ⁻¹' K'ᶜ)
        ≤ P ((Z ⁻¹' Kᶜ) ∪ {ω | 1 ≤ edist (X n ω) (Z ω)}) := measure_mono hpre
      _ ≤ P (Z ⁻¹' Kᶜ) + P {ω | 1 ≤ edist (X n ω) (Z ω)} := measure_union_le _ _
      _ ≤ ε / 2 + ε / 2 := by
          rw [hmapZ]
          exact add_le_add (hK (P.map Z) (Set.mem_singleton_iff.2 rfl))
            (le_of_lt (hN0 n hnge))
      _ = ε := ENNReal.add_halves ε

end Tightness

section Jumps

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- The jump of a finite sum of steps at fixed positive times. -/
private lemma pathJump_step {D : Set ℝ≥0} (hD0 : (0 : ℝ≥0) ∉ D) (F : Finset D)
    (v : D → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    pathJump (fun u : ℝ≥0 => ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), v s) t =
      ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) = t), v s := by
  classical
  rcases eq_or_ne t 0 with rfl | ht
  · have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
      rw [show Set.Iio (0 : ℝ≥0) = ∅ by ext; simp, nhdsWithin_empty]
    have hempty : F.filter (fun s : D => (s : ℝ≥0) = 0) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun s _ hs => hD0 (hs ▸ s.2)
    rw [pathJump, leftLim_eq_of_eq_bot _ hbot, sub_self, hempty, Finset.sum_empty]
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
    have hev : ∀ᶠ u in 𝓝[<] t, ∀ s ∈ F, ((s : ℝ≥0) ≤ u ↔ (s : ℝ≥0) < t) := by
      refine (Filter.eventually_all_finset F).2 fun s _ => ?_
      rcases lt_or_ge (s : ℝ≥0) t with hs | hs
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs)] with u hu
        exact ⟨fun _ => hs, fun _ => le_of_lt hu⟩
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact ⟨fun h => h.trans_lt hu, fun h => absurd h (not_lt.2 hs)⟩
    have hlim : Function.leftLim (fun u : ℝ≥0 => ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ u), v s) t =
        ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) < t), v s := by
      refine leftLim_eq_of_tendsto (tendsto_const_nhds.congr' ?_)
      filter_upwards [hev] with u hu
      rw [Finset.filter_congr hu]
    rw [pathJump, hlim, sub_eq_iff_eq_add]
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases lt_trichotomy (s : ℝ≥0) t with h | h | h
    · simp [h, h.le, h.ne]
    · simp [h]
    · simp [h.not_ge, h.not_gt, h.ne']

/-- [kallenberg2021], Proposition 16.5, from (ii) to (iii), in a stronger form. Let `ξ_s`, `s ∈ D`,
be independent random vectors, where `D ⊆ (0, ∞)` is countable, such that
`∑_{s ∈ D, s ≤ t} (Var (ξ_s ; |ξ_s| ≤ 1) + P(|ξ_s| > 1)) < ∞` for every `t`, and let
`m_s = E (ξ_s ; |ξ_s| ≤ 1)`. There is a process `Y`, whose paths are right-continuous with left
limits, such that, for all finite sets `D_n` increasing to `D`, almost surely, the sums of the
`ξ_s - m_s` over `s ∈ D_n`, `s ≤ u`, converge to `Y_u` uniformly in `u ≤ t`, for all `t`. Almost
surely, the jump of `Y` at each `s ∈ D` is `ξ_s - m_s`, and `Y` has no other jump. For every `t`,
`Y_t` is also the limit in probability of the sums over the finite subsets of `D`, ordered by
inclusion. -/
theorem exists_uniform_limit_fixedJumps {D : Set ℝ≥0} (hD : D.Countable) (hD0 : 0 ∉ D)
    {ξ : D → Ω → EuclideanSpace ℝ (Fin d)} (hξ : ∀ s, Measurable (ξ s)) (hindep : iIndepFun ξ P)
    (hsum : ∀ t : ℝ≥0, ∑' s : {s : D // (s : ℝ≥0) ≤ t},
      (unitTruncVariance (ξ s) P + P {ω | 1 < ‖ξ s ω‖}) < ∞) :
    ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
      (∀ t, Measurable (Y t)) ∧ (∀ ω, IsCadlag fun t ↦ Y t ω) ∧
      (∀ Dn : ℕ → Finset D, Monotone Dn → (∀ s, ∃ n, s ∈ Dn n) → ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        Tendsto (fun n ↦ ⨆ u : ℝ≥0, ⨆ (_ : u ≤ t),
          ‖∑ s ∈ (Dn n).filter (fun s : D ↦ (s : ℝ≥0) ≤ u), (ξ s ω - truncMeanOf (ξ s) P 1) -
            Y u ω‖ₑ) atTop (𝓝 0)) ∧
      (∀ᵐ ω ∂P, (∀ s : D, pathJump (fun t ↦ Y t ω) s = ξ s ω - truncMeanOf (ξ s) P 1) ∧
        ∀ t ∉ D, pathJump (fun t ↦ Y t ω) t = 0) ∧
      ∀ t : ℝ≥0, TendstoInMeasure P
        (fun (F : Finset D) ω ↦ ∑ s ∈ F.filter (fun s : D ↦ (s : ℝ≥0) ≤ t),
          (ξ s ω - truncMeanOf (ξ s) P 1)) atTop (Y t) := by
  classical
  have : Countable D := hD.to_subtype
  obtain ⟨Fn, hFmono, hFtop⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset D)
  have hF : ∀ s, ∃ n, s ∈ Fn n := fun s =>
    (hFtop.eventually (eventually_ge_atTop {s})).exists.imp fun n hn => hn (Finset.mem_singleton_self s)
  obtain ⟨Y, hYm, hYc, hYlim⟩ := exists_isCadlag_tendsto_iSup_sum_step hD0 hξ hindep hFmono hF hsum
  have hprob (t : ℝ≥0) := tendstoInMeasure_sum_step hD0 hξ hindep hFmono hF (hsum t)
    (hYlim.mono fun ω hω => tendsto_of_tendsto_iSup_enorm_sub (hω t))
  refine ⟨Y, hYm, hYc, fun Dn hmono hDn => ?_, ?_, hprob⟩
  · obtain ⟨Z, -, hZc, hZlim⟩ := exists_isCadlag_tendsto_iSup_sum_step hD0 hξ hindep hmono hDn hsum
    have hZY : ∀ᵐ ω ∂P, ∀ t, Z t ω = Y t ω :=
      ae_eq_of_forall_ae_eq_of_isRightContinuous (.of_forall fun ω => (hZc ω).isRightContinuous)
        (.of_forall fun ω => (hYc ω).isRightContinuous) fun t =>
          tendstoInMeasure_ae_unique (tendstoInMeasure_sum_step hD0 hξ hindep hmono hDn (hsum t)
            (hZlim.mono fun ω hω => tendsto_of_tendsto_iSup_enorm_sub (hω t))) (hprob t)
    filter_upwards [hZlim, hZY] with ω h1 h2
    simpa only [h2] using h1
  · filter_upwards [hYlim] with ω hω
    have hjump (t : ℝ≥0) : Tendsto (fun n => ∑ s ∈ (Fn n).filter (fun s : D => (s : ℝ≥0) = t),
        (ξ s ω - truncMeanOf (ξ s) P 1)) atTop (𝓝 (pathJump (fun u => Y u ω) t)) := by
      have h := tendsto_pathJump_of_tendsto_iSup (fun n => isCadlag_finset_sum_step (Fn n)
        fun s => ξ s ω - truncMeanOf (ξ s) P 1) (hYc ω) (hω t)
      simpa only [pathJump_step hD0] using h
    refine ⟨fun s => tendsto_nhds_unique (hjump s) (tendsto_const_nhds.congr' ?_),
      fun t ht => tendsto_nhds_unique (hjump t) (tendsto_const_nhds.congr fun n => ?_)⟩
    · filter_upwards [hFtop.eventually (eventually_ge_atTop {s})] with n hn
      have hfilter : (Fn n).filter (fun r : D => (r : ℝ≥0) = s) = {s} := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun h => Subtype.ext h.2, ?_⟩
        rintro rfl
        exact ⟨hn (Finset.mem_singleton_self _), rfl⟩
      rw [hfilter, Finset.sum_singleton]
    · have hempty : (Fn n).filter (fun s : D => (s : ℝ≥0) = t) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun s _ hs => ht (hs ▸ s.2)
      rw [hempty, Finset.sum_empty]

/-- [kallenberg2021], Proposition 16.5: let `ξ_s`, `s ∈ D`, be independent random vectors, where
`D ⊆ (0, ∞)` is countable, such that almost surely, for all `t`, there are finitely many `s ≤ t`
with `|ξ_s| > 1`. Let `D_n` be finite sets increasing to `D`, and let
`Y^n_t = ∑_{s ∈ D_n, s ≤ t} (ξ_s - E (ξ_s ; |ξ_s| ≤ 1))`. There is equivalence between: for every
`t`, the laws of the symmetrizations of the `Y^n_t` are tight;
`∑_{s ∈ D, s ≤ t} (Var (ξ_s ; |ξ_s| ≤ 1) + P(|ξ_s| > 1)) < ∞` for every `t`; there is a process `Y`,
with almost surely right-continuous paths with left limits, such that `Y^n_t → Y_t` almost surely,
for every `t`. The condition (ii) does not depend on the sets `D_n`. -/
theorem isTightMeasureSet_symmetrizedLaw_sum_tfae {D : Set ℝ≥0} (hD : D.Countable) (hD0 : 0 ∉ D) {ξ : D → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ s, Measurable (ξ s)) (hindep : iIndepFun ξ P)
    (hlarge : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, {s : D | (s : ℝ≥0) ≤ t ∧ 1 < ‖ξ s ω‖}.Finite) {Dn : ℕ → Finset D} (hmono : Monotone Dn)
    (hDn : ∀ s, ∃ n, s ∈ Dn n) :
    [∀ t : ℝ≥0, IsTightMeasureSet (Set.range fun n ↦ symmetrizedLaw
        (P.map fun ω ↦ ∑ s ∈ (Dn n).filter fun s : D ↦ (s : ℝ≥0) ≤ t, (ξ s ω - truncMeanOf (ξ s) P 1))),
      ∀ t : ℝ≥0, ∑' s : {s : D // (s : ℝ≥0) ≤ t}, (unitTruncVariance (ξ s) P + P {ω | 1 < ‖ξ s ω‖}) < ∞,
      ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ t, AEMeasurable (Y t) P) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) ∧
        ∀ t : ℝ≥0, ∀ᵐ ω ∂P, Tendsto
          (fun n ↦ ∑ s ∈ (Dn n).filter fun s : D ↦ (s : ℝ≥0) ≤ t, (ξ s ω - truncMeanOf (ξ s) P 1)) atTop (𝓝 (Y t ω))].TFAE := by
  tfae_have 1 → 2 := fun h t =>
    tsum_unitTruncVariance_add_measure_lt_top hD hξ hindep hlarge hmono hDn t (h t)
  tfae_have 2 → 3 := by
    intro h
    obtain ⟨Y, hYm, hYc, hYlim, -⟩ := exists_uniform_limit_fixedJumps hD hD0 hξ hindep h
    exact ⟨Y, fun t => (hYm t).aemeasurable, .of_forall hYc, fun t =>
      (hYlim Dn hmono hDn).mono fun ω hω => tendsto_of_tendsto_iSup_enorm_sub (hω t)⟩
  tfae_have 3 → 1 := by
    rintro ⟨Y, hYm, -, hYlim⟩ t
    have hm (n : ℕ) : AEMeasurable (fun ω ↦ ∑ s ∈ (Dn n).filter fun s : D ↦ (s : ℝ≥0) ≤ t,
        (ξ s ω - truncMeanOf (ξ s) P 1)) P :=
      (Finset.measurable_sum _ fun s _ => (hξ s).sub measurable_const).aemeasurable
    exact isTightMeasureSet_range_symmetrizedLaw hm
      (isTightMeasureSet_range_map_of_ae_tendsto hm (hYm t) (hYlim t))
  tfae_finish

end Jumps

end Kallenberg.Internal.LevyProcesses
