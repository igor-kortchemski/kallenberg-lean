/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths
public import Kallenberg.Internal.FunctionalConvergence.SkorohodEmbeddingChecks

/-! # Auxiliary results

Paths of rescaled renewal processes, and the counterexample of zero variance.

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.RenewalLimitTheorems`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

/-- The composition of a càdlàg function on `ℝ≥0` with a continuous nondecreasing map from `[0, 1]`
to `ℝ≥0` is càdlàg. -/
theorem IsCadlag.comp_monotone_continuous {g : ℝ≥0 → ℝ} (hg : IsCadlag g)
    {φ : I → ℝ≥0} (hφ : Continuous φ) (hmono : Monotone φ) :
    IsCadlag (g ∘ φ) := by
  refine ⟨fun u => ?_, fun u => ?_⟩
  · have hg_ge : Tendsto g (𝓝[≥] φ u) (𝓝 (g (φ u))) :=
      continuousWithinAt_Ioi_iff_Ici.1 (hg.isRightContinuous (φ u))
    refine hg_ge.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    exact eventually_nhdsWithin_of_forall fun v hv => hmono (le_of_lt hv)
  · by_cases h : ∀ v < u, φ v < φ u
    · obtain ⟨l, hl⟩ := hg.tendsto_nhdsLT (φ u)
      refine ⟨l, hl.comp ?_⟩
      refine tendsto_nhdsWithin_iff.2 ⟨hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      exact eventually_nhdsWithin_of_forall h
    · push Not at h
      obtain ⟨v, hv, hvu⟩ := h
      have heq : φ v = φ u := le_antisymm (hmono hv.le) hvu
      refine ⟨g (φ u), ?_⟩
      have hev : ∀ᶠ w in 𝓝[<] u, φ w = φ u := by
        filter_upwards [Ioo_mem_nhdsLT hv] with w hw
        exact le_antisymm (hmono hw.2.le) (heq ▸ hmono hw.1.le)
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [hev] with w hw
      simp [hw]

namespace Kallenberg.Internal.FunctionalConvergence

private lemma occupationMeasure_Iic_lt_top_iff {Ω : Type*} {Y : ℕ → Ω → ℝ} (ω : Ω) (t : ℝ) :
    occupationMeasure Y ω (Set.Iic t) < ∞ ↔ {n : ℕ | Y n ω ≤ t}.Finite := by
  rw [Kallenberg.occupationMeasure_apply Y ω measurableSet_Iic, ENat.toENNReal_lt_top]
  simp

private lemma occupationMeasure_Iic_lt_top_of_tendsto_atTop {Ω : Type*} {Y : ℕ → Ω → ℝ} {ω : Ω}
    (htend : Tendsto (fun n => Y n ω) atTop atTop) (t : ℝ) :
    occupationMeasure Y ω (Set.Iic t) < ∞ := by
  rw [occupationMeasure_Iic_lt_top_iff]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 htend (t + 1))
  refine (Set.finite_lt_nat N).subset ?_
  intro n hn
  have hYnt : Y n ω ≤ t := by simpa using hn
  show n < N
  by_contra hge
  have hNn : t + 1 ≤ Y n ω := hN n (Nat.le_of_not_lt hge)
  linarith

private lemma renewalCountingProcess_eq_ncard {Ω : Type*} {Y : ℕ → Ω → ℝ} (ω : Ω) {t : ℝ≥0}
    (hfin : occupationMeasure Y ω (Set.Iic (t : ℝ)) < ∞) :
    renewalCountingProcess Y t ω = ({n : ℕ | Y n ω ≤ (t : ℝ)}.ncard : ℝ) := by
  have hSfin : {n : ℕ | Y n ω ≤ (t : ℝ)}.Finite :=
    (occupationMeasure_Iic_lt_top_iff ω (t : ℝ)).1 hfin
  rw [renewalCountingProcess, Measure.real_def,
    Kallenberg.occupationMeasure_apply Y ω measurableSet_Iic]
  have hset : {n : ℕ | Y n ω ∈ Set.Iic (t : ℝ)} = {n : ℕ | Y n ω ≤ (t : ℝ)} := by
    ext k
    simp
  rw [hset]
  have hencard : {n : ℕ | Y n ω ≤ (t : ℝ)}.encard =
      (({n : ℕ | Y n ω ≤ (t : ℝ)}.ncard : ℕ) : ℕ∞) := hSfin.cast_ncard_eq.symm
  rw [hencard]
  simp

private lemma exists_pos_eventually_renewalCountingProcess_eq {Ω : Type*} {Y : ℕ → Ω → ℝ} {ω : Ω}
    (hocc : ∀ t : ℝ, occupationMeasure Y ω (Set.Iic t) < ∞) (a : ℝ≥0) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t : ℝ≥0, a < t → t < a + δ →
      renewalCountingProcess Y t ω = renewalCountingProcess Y a ω := by
  let S : Set ℕ := {n : ℕ | Y n ω ≤ (a : ℝ) + 1}
  have hSfin : S.Finite :=
    (occupationMeasure_Iic_lt_top_iff ω ((a : ℝ) + 1)).1 (hocc ((a : ℝ) + 1))
  let V : Set ℝ := (fun n => Y n ω) '' S
  have hVfin : V.Finite := hSfin.image (fun n => Y n ω)
  let W : Set ℝ := V ∩ Set.Ioi (a : ℝ)
  have hWfin : W.Finite := hVfin.subset Set.inter_subset_left
  have hBdd : BddBelow W := ⟨(a : ℝ), fun x hx => le_of_lt hx.2⟩
  by_cases hWne : W.Nonempty
  · let δval : ℝ := sInf W
    have hmemW : δval ∈ W := hWfin.isClosed.csInf_mem hWne hBdd
    have hδpos : 0 < δval - (a : ℝ) := sub_pos.mpr hmemW.2
    have hδle : δval ≤ (a : ℝ) + 1 := by
      obtain ⟨k, hkS, hkEq⟩ := hmemW.1
      have hYk : Y k ω ≤ (a : ℝ) + 1 := hkS
      linarith
    let δ : ℝ≥0 := ⟨δval - (a : ℝ), le_of_lt hδpos⟩
    refine ⟨δ, by exact_mod_cast hδpos, ?_⟩
    intro t hat htaδ
    have ht_lt : (t : ℝ) < (a : ℝ) + (δval - (a : ℝ)) := by exact_mod_cast htaδ
    have ht_lt_val : (t : ℝ) < δval := by linarith
    have hset : {n : ℕ | Y n ω ≤ (t : ℝ)} = {n : ℕ | Y n ω ≤ (a : ℝ)} := by
      ext n
      constructor
      · intro hn
        have hYnt : Y n ω ≤ (t : ℝ) := by simpa using hn
        show Y n ω ≤ (a : ℝ)
        by_contra hnot
        have hgt : (a : ℝ) < Y n ω := lt_of_not_ge hnot
        have hnS : n ∈ S := by
          show Y n ω ≤ (a : ℝ) + 1
          linarith
        have hmem : Y n ω ∈ W := ⟨⟨n, hnS, rfl⟩, hgt⟩
        have hle : δval ≤ Y n ω := csInf_le hBdd hmem
        exact (lt_irrefl δval) (lt_of_le_of_lt (le_trans hle hYnt) ht_lt_val)
      · intro hn
        have hYna : Y n ω ≤ (a : ℝ) := by simpa using hn
        have hat' : (a : ℝ) < (t : ℝ) := by exact_mod_cast hat
        show Y n ω ≤ (t : ℝ)
        linarith
    rw [renewalCountingProcess_eq_ncard ω (hocc (t : ℝ)),
      renewalCountingProcess_eq_ncard ω (hocc (a : ℝ)), hset]
  · refine ⟨1, by norm_num, ?_⟩
    intro t hat htaδ
    have ht_lt : (t : ℝ) < (a : ℝ) + 1 := by exact_mod_cast htaδ
    have hat' : (a : ℝ) < (t : ℝ) := by exact_mod_cast hat
    have hset : {n : ℕ | Y n ω ≤ (t : ℝ)} = {n : ℕ | Y n ω ≤ (a : ℝ)} := by
      ext n
      constructor
      · intro hn
        have hYnt : Y n ω ≤ (t : ℝ) := by simpa using hn
        show Y n ω ≤ (a : ℝ)
        by_contra hnot
        have hgt : (a : ℝ) < Y n ω := lt_of_not_ge hnot
        have hnS : n ∈ S := by
          show Y n ω ≤ (a : ℝ) + 1
          linarith
        exact hWne ⟨Y n ω, ⟨⟨n, hnS, rfl⟩, hgt⟩⟩
      · intro hn
        have hYna : Y n ω ≤ (a : ℝ) := by simpa using hn
        show Y n ω ≤ (t : ℝ)
        linarith
    rw [renewalCountingProcess_eq_ncard ω (hocc (t : ℝ)),
      renewalCountingProcess_eq_ncard ω (hocc (a : ℝ)), hset]

private lemma exists_tendsto_renewalCountingProcess_nhdsLT {Ω : Type*} {Y : ℕ → Ω → ℝ} {ω : Ω}
    (hocc : ∀ t : ℝ, occupationMeasure Y ω (Set.Iic t) < ∞) (a : ℝ≥0) :
    ∃ l : ℝ, Tendsto (fun t : ℝ≥0 => renewalCountingProcess Y t ω) (𝓝[<] a) (𝓝 l) := by
  by_cases ha : a = 0
  · refine ⟨0, ?_⟩
    have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by
      rw [show Set.Iio (0 : ℝ≥0) = ∅ by simp, nhdsWithin_empty]
    rw [ha, hbot]
    exact tendsto_bot
  · have hapos : 0 < a := pos_iff_ne_zero.2 ha
    let S : Set ℕ := {n : ℕ | Y n ω ≤ (a : ℝ)}
    have hSfin : S.Finite := (occupationMeasure_Iic_lt_top_iff ω (a : ℝ)).1 (hocc (a : ℝ))
    let V : Set ℝ := (fun n => Y n ω) '' S
    have hVfin : V.Finite := hSfin.image (fun n => Y n ω)
    let W : Set ℝ := V ∩ Set.Iio (a : ℝ)
    have hWfin : W.Finite := hVfin.subset Set.inter_subset_left
    have hBdd : BddAbove W := ⟨(a : ℝ), fun x hx => le_of_lt hx.2⟩
    by_cases hWne : W.Nonempty
    · let M : ℝ := sSup W
      have hmemW : M ∈ W := hWfin.isClosed.csSup_mem hWne hBdd
      have hMlt : M < (a : ℝ) := hmemW.2
      let a' : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
      have ha'lt : a' < a := by
        change max M 0 < (a : ℝ)
        exact max_lt hMlt hapos
      refine ⟨renewalCountingProcess Y a' ω, ?_⟩
      have hev : ∀ᶠ t in 𝓝[<] a,
          renewalCountingProcess Y t ω = renewalCountingProcess Y a' ω := by
        filter_upwards [Ioo_mem_nhdsLT ha'lt] with t ht
        have hset : {n : ℕ | Y n ω ≤ (t : ℝ)} = {n : ℕ | Y n ω ≤ (a' : ℝ)} := by
          ext n
          constructor
          · intro hn
            have hYnt : Y n ω ≤ (t : ℝ) := by simpa using hn
            show Y n ω ≤ (a' : ℝ)
            have ht_lt_a : (t : ℝ) < (a : ℝ) := by exact_mod_cast ht.2
            have hYna : Y n ω < (a : ℝ) := lt_of_le_of_lt hYnt ht_lt_a
            have hnS : n ∈ S := le_of_lt hYna
            have hmem : Y n ω ∈ W := ⟨⟨n, hnS, rfl⟩, hYna⟩
            have hle : Y n ω ≤ M := le_csSup hBdd hmem
            exact le_trans hle (le_max_left _ _)
          · intro hn
            have hYna' : Y n ω ≤ (a' : ℝ) := by simpa using hn
            have ha'_lt_t : (a' : ℝ) < (t : ℝ) := by exact_mod_cast ht.1
            show Y n ω ≤ (t : ℝ)
            linarith
        rw [renewalCountingProcess_eq_ncard ω (hocc (t : ℝ)),
          renewalCountingProcess_eq_ncard ω (hocc (a' : ℝ)), hset]
      exact tendsto_nhds_of_eventually_eq hev
    · refine ⟨0, ?_⟩
      have hev : ∀ᶠ t in 𝓝[<] a, renewalCountingProcess Y t ω = 0 := by
        filter_upwards [Ioo_mem_nhdsLT hapos] with t ht
        have ht_lt_a : (t : ℝ) < (a : ℝ) := by exact_mod_cast ht.2
        have hset : {n : ℕ | Y n ω ≤ (t : ℝ)} = ∅ := by
          ext n
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hYnt
          have hYna : Y n ω < (a : ℝ) := lt_of_le_of_lt hYnt ht_lt_a
          have hnS : n ∈ S := le_of_lt hYna
          exact hWne ⟨Y n ω, ⟨⟨n, hnS, rfl⟩, hYna⟩⟩
        rw [renewalCountingProcess_eq_ncard ω (hocc (t : ℝ)), hset]
        simp
      exact tendsto_nhds_of_eventually_eq hev

private lemma isCadlag_renewalCountingProcess {Ω : Type*} {Y : ℕ → Ω → ℝ} {ω : Ω}
    (hocc : ∀ t : ℝ, occupationMeasure Y ω (Set.Iic t) < ∞) :
    IsCadlag (fun t : ℝ≥0 => renewalCountingProcess Y t ω) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · obtain ⟨δ, hδpos, hδ⟩ := exists_pos_eventually_renewalCountingProcess_eq hocc a
    have hlt : a < a + δ := lt_add_of_pos_right a hδpos
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
    exact hδ t ht.1 ht.2
  · exact exists_tendsto_renewalCountingProcess_nhdsLT hocc a

section Renewal

variable {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
  {P' : Measure Ω'} [IsProbabilityMeasure P'] {μ ν : Measure ℝ} {Y : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- Check of the hypothesis on the paths in 22.14 (ii): if the spacings are nonnegative and not
almost surely `0`, then almost surely the number of renewal times `Y n ≤ t` is finite for every `t`,
and the rescaled renewal processes have càdlàg paths on `[0, 1]`, for every `r` and every constant
`c`. -/
theorem ae_occupationMeasure_lt_top_and_isCadlag_renewalCountingProcess (hY : IsRandomWalkFrom Y μ ν P)
    (hμ : μ (Set.Iio 0) = 0) (hμ0 : μ {0} < 1) :
    ∀ᵐ ω ∂P, (∀ t : ℝ, occupationMeasure Y ω (Set.Iic t) < ∞) ∧
      ∀ (r : ℝ≥0) (c : ℝ), IsCadlag fun t : I ↦ (renewalCountingProcess Y (r * unitInterval.toNNReal t) ω - r * t) / c := by
  filter_upwards [ae_monotone_tendsto_atTop_of_isRandomWalkFrom hY hμ hμ0] with ω hω
  have htend : Tendsto (fun n => Y n ω) atTop atTop := hω.2
  have hocc : ∀ t : ℝ, occupationMeasure Y ω (Set.Iic t) < ∞ :=
    fun t => occupationMeasure_Iic_lt_top_of_tendsto_atTop htend t
  refine ⟨hocc, fun r c => ?_⟩
  have hg : IsCadlag (fun t : ℝ≥0 => renewalCountingProcess Y t ω) :=
    isCadlag_renewalCountingProcess hocc
  have hφcont : Continuous (fun u : I => r * unitInterval.toNNReal u) :=
    continuous_const.mul unitInterval.toNNReal_continuous
  have hφmono : Monotone (fun u : I => r * unitInterval.toNNReal u) := by
    intro u v huv
    have huv' : (unitInterval.toNNReal u : ℝ) ≤ (unitInterval.toNNReal v : ℝ) := by
      simpa using (show (u : ℝ) ≤ (v : ℝ) from huv)
    have huv'' : unitInterval.toNNReal u ≤ unitInterval.toNNReal v := by
      exact_mod_cast huv'
    exact mul_le_mul_right huv'' r
  have hcomp : IsCadlag (fun u : I => renewalCountingProcess Y (r * unitInterval.toNNReal u) ω) :=
    hg.comp_monotone_continuous hφcont hφmono
  have hlin : Continuous (fun u : I => (r : ℝ) * (u : ℝ)) :=
    continuous_const.mul continuous_subtype_val
  have hsub : IsCadlag (fun u : I =>
      renewalCountingProcess Y (r * unitInterval.toNNReal u) ω - (r : ℝ) * (u : ℝ)) :=
    hcomp.sub hlin.isCadlag
  have hdivcont : Continuous (fun x : ℝ => x / c) := continuous_id.div_const c
  exact hsub.continuous_comp hdivcont

private lemma renewalCountingProcess_nat_eq {Ω : Type*} {Y : ℕ → Ω → ℝ} {ω : Ω}
    (hY : ∀ n : ℕ, Y n ω = (n : ℝ)) (n : ℕ) :
    renewalCountingProcess Y (n : ℝ≥0) ω = (n : ℝ) + 1 := by
  have hset : {k : ℕ | Y k ω ≤ ((n : ℝ≥0) : ℝ)} = {k : ℕ | k ≤ n} := by
    ext k
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hY k,
      show ((n : ℝ≥0) : ℝ) = (n : ℝ) by simp]
    exact Nat.cast_le
  have hocc : occupationMeasure Y ω (Set.Iic ((n : ℝ≥0) : ℝ)) < ∞ := by
    rw [occupationMeasure_Iic_lt_top_iff, hset]
    exact Set.finite_le_nat n
  rw [renewalCountingProcess_eq_ncard ω hocc, hset]
  have hcard : ({k : ℕ | k ≤ n} : Set ℕ).ncard = n + 1 := by
    have hset' : {k : ℕ | k ≤ n} = {k : ℕ | k < n + 1} := by
      ext k
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      exact Nat.lt_succ_iff.symm
    rw [hset', Set.ncard, Set.Nat.encard_range]
    simp
  rw [hcard]
  simp

private lemma gaussianReal_one_Iic_zero_ne_zero_and_ne_one :
    gaussianReal 0 (1 : ℝ≥0) (Set.Iic 0) ≠ 0 ∧ gaussianReal 0 (1 : ℝ≥0) (Set.Iic 0) ≠ 1 := by
  let g := gaussianReal 0 (1 : ℝ≥0)
  have hns : NullSingletonClass g := nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)
  have hmap : g.map (fun x : ℝ => -x) = g := by
    simp [g, gaussianReal_map_neg]
  have hsymm : g (Set.Iic (0 : ℝ)) = g (Set.Ici (0 : ℝ)) := by
    calc g (Set.Iic (0 : ℝ))
        = (g.map (fun x : ℝ => -x)) (Set.Iic (0 : ℝ)) := by rw [hmap]
      _ = g (Set.Ici (0 : ℝ)) := by
          rw [Measure.map_apply measurable_neg measurableSet_Iic]
          congr 1
          ext x
          simp
  have hIoi : g (Set.Ici (0 : ℝ)) = g (Set.Ioi (0 : ℝ)) := by
    have hset : Set.Ici (0 : ℝ) = Set.Ioi 0 ∪ {0} := by
      ext x
      simp
    rw [hset, measure_union (by simp) (measurableSet_singleton 0)]
    have h0 : g {0} = 0 := hns.measure_singleton 0
    simp [h0]
  have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := Set.Iic_union_Ioi
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi (0 : ℝ)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact not_lt_of_ge hx hx'
  have hsum : (1 : ℝ≥0∞) = g (Set.Iic 0) + g (Set.Iic 0) := by
    rw [← measure_univ (μ := g), ← hunion, measure_union hdisj measurableSet_Ioi,
      ← hIoi, ← hsymm]
  refine ⟨?_, ?_⟩
  · intro h
    rw [h, add_zero] at hsum
    exact one_ne_zero hsum
  · intro h
    rw [h] at hsum
    norm_num at hsum

/-- Corollary 22.14 (ii) needs a positive variance: for a zero variance it does not hold, for any
convention on the division by `0`. If all the spacings are `1` and there is no delay, then for no
normalizing constants `a r` do the variables `a r (N r - r)` converge in distribution to the value
at time `1` of a Brownian motion. This is the case `f x = x 1`. -/
theorem not_tendstoInDistribution_renewalCountingProcess_of_dirac (hY : IsRandomWalkFrom Y (Measure.dirac 1) (Measure.dirac 0) P)
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') (a : ℝ≥0 → ℝ) :
    ¬ TendstoInDistribution (fun (r : ℝ≥0) ω ↦ a r * (renewalCountingProcess Y r ω - r)) atTop (W 1) (fun _ ↦ P) P' := by
  let X : ℝ≥0 → Ω → ℝ := fun r ω => a r * (renewalCountingProcess Y r ω - r)
  intro hTID
  obtain ⟨hX0law, ξ, _hξi, hξlaw, _hindep, hsum⟩ :=
    (Kallenberg.Internal.Renewal.isRandomWalkFrom_iff_exists_iid_sum
      (X := Y) (P := P) (μ := Measure.dirac 1) (ν := Measure.dirac 0)).1 hY
  have hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0 := hX0law.ae_eq_of_dirac
  have hξeq : ∀ᵐ ω ∂P, ∀ n : ℕ, ξ n ω = 1 := by
    rw [ae_all_iff]
    intro n
    exact (hξlaw n).ae_eq_of_dirac
  have hYeq : ∀ᵐ ω ∂P, ∀ n : ℕ, Y n ω = (n : ℝ) := by
    filter_upwards [hY0, hξeq, hsum] with ω hY0ω hξω hsumω
    intro n
    rw [hsumω n, hY0ω, Finset.sum_congr rfl (fun k _ => hξω k)]
    simp
  have hN : ∀ᵐ ω ∂P, ∀ n : ℕ, renewalCountingProcess Y (n : ℝ≥0) ω = (n : ℝ) + 1 := by
    filter_upwards [hYeq] with ω hω
    exact renewalCountingProcess_nat_eq hω
  have hX_const : ∀ n : ℕ, ∀ᵐ ω ∂P, X (n : ℝ≥0) ω = a (n : ℝ≥0) := by
    intro n
    filter_upwards [hN] with ω hω
    have hNn : renewalCountingProcess Y (n : ℝ≥0) ω = (n : ℝ) + 1 := hω n
    dsimp [X]
    rw [hNn, show ((n : ℝ≥0) : ℝ) = (n : ℝ) by simp]
    ring
  have hlaw : ∀ n : ℕ, P.map (X (n : ℝ≥0)) = Measure.dirac (a (n : ℝ≥0)) := by
    intro n
    rw [Measure.map_congr (hX_const n), Measure.map_const]
    simp
  have hnat : Tendsto (fun n : ℕ => (n : ℝ≥0)) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone (fun _ _ h => by exact_mod_cast h) ?_
    intro b
    obtain ⟨n, hn⟩ := exists_nat_ge (b : ℝ)
    exact ⟨n, by exact_mod_cast hn⟩
  let μlim : ProbabilityMeasure ℝ := ⟨P'.map (W 1), inferInstance⟩
  let μs : ℕ → ProbabilityMeasure ℝ := fun n => ⟨Measure.dirac (a (n : ℝ≥0)), inferInstance⟩
  have hcomp : Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ => (⟨P.map (X (n : ℝ≥0)), inferInstance⟩ : ProbabilityMeasure ℝ))
      atTop (𝓝 (⟨P'.map (W 1), inferInstance⟩ : ProbabilityMeasure ℝ)) :=
    hTID.tendsto.comp hnat
  have hcomp' : Tendsto (β := ProbabilityMeasure ℝ) μs atTop (𝓝 μlim) := by
    refine hcomp.congr' ?_
    exact Eventually.of_forall fun n => Subtype.ext (hlaw n)
  have hWlaw : P'.map (W 1) = gaussianReal 0 (1 : ℝ≥0) :=
    (hW.toIsPreBrownianReal.hasLaw_eval 1).map_eq
  have hfront : (μlim : Measure ℝ) (frontier (Set.Iic (0 : ℝ))) = 0 := by
    change P'.map (W 1) (frontier (Set.Iic (0 : ℝ))) = 0
    rw [frontier_Iic, hWlaw]
    exact (nullSingletonClass_gaussianReal (by norm_num : (1 : ℝ≥0) ≠ 0)).measure_singleton 0
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hcomp' hfront
  have hlim_ne_zero : (μlim : Measure ℝ) (Set.Iic (0 : ℝ)) ≠ 0 := by
    change P'.map (W 1) (Set.Iic (0 : ℝ)) ≠ 0
    rw [hWlaw]
    exact (gaussianReal_one_Iic_zero_ne_zero_and_ne_one).1
  have hlim_ne_one : (μlim : Measure ℝ) (Set.Iic (0 : ℝ)) ≠ 1 := by
    change P'.map (W 1) (Set.Iic (0 : ℝ)) ≠ 1
    rw [hWlaw]
    exact (gaussianReal_one_Iic_zero_ne_zero_and_ne_one).2
  have hval : ∀ n : ℕ, (μs n : Measure ℝ) (Set.Iic (0 : ℝ)) = 0 ∨
      (μs n : Measure ℝ) (Set.Iic (0 : ℝ)) = 1 :=
    fun _ => Measure.dirac_apply_eq_zero_or_one
  have hev1 : ∀ᶠ n : ℕ in atTop, (μs n : Measure ℝ) (Set.Iic (0 : ℝ)) = 1 := by
    filter_upwards [hport.eventually (compl_singleton_mem_nhds hlim_ne_zero)] with n hn
    rcases hval n with h0 | h1
    · exact absurd h0 hn
    · exact h1
  have hport1 : Tendsto (fun n : ℕ => (μs n : Measure ℝ) (Set.Iic (0 : ℝ))) atTop (𝓝 1) :=
    tendsto_nhds_of_eventually_eq hev1
  exact hlim_ne_one (tendsto_nhds_unique hport hport1)

end Renewal

end Kallenberg.Internal.FunctionalConvergence
