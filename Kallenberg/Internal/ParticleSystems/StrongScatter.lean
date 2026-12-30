/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.ParticleSystems.TransformLaws
public import Kallenberg.ParticleSystems.PoissonSuperpositions
public import Kallenberg.Internal.ParticleSystems.CoupledSequence
public import Kallenberg.Internal.ParticleSystems.MassTightness
public import Kallenberg.Internal.ParticleSystems.ConditionalVariation
public import Kallenberg.Internal.ParticleSystems.ArrayChecks
import Kallenberg.VagueConvergence.StrongCoxContinuity
import Kallenberg.PointProcesses.CoxAndThinning
import Kallenberg.Internal.InfinitelyDivisible.LevyIto
import Kallenberg.Internal.Measure.TotalVariation
import Kallenberg.Measure.Localized
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import Mathlib.Probability.IdentDistrib

/-! # Auxiliary results: Local variation convergence and its realization

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.DissipativeTransforms`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v w

namespace Kallenberg.Internal.ParticleSystems

section Helpers

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [Bornology S]

/-- For a random measure and a bounded measurable set, the probability that the mass exceeds a
threshold tends to zero as the threshold tends to infinity. -/
private lemma tendsto_measure_lt_measure_apply_nhds_zero {X : Ω → Measure S} (hX : IsRandomMeasure X P)
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    Tendsto (fun r : ℝ≥0 ↦ P {ω | (r : ℝ≥0∞) < X ω B}) atTop (𝓝 0) := by
  have hmeas : Measurable fun ω ↦ X ω B := (Measure.measurable_coe hB).comp hX.measurable
  have hnat : Tendsto (fun k : ℕ ↦ P {ω | (k : ℝ≥0∞) < X ω B}) atTop (𝓝 0) := by
    have hs : ∀ k : ℕ, NullMeasurableSet {ω | (k : ℝ≥0∞) < X ω B} P := fun k ↦
      (measurableSet_lt measurable_const hmeas).nullMeasurableSet
    have hanti : Antitone fun k : ℕ ↦ {ω | (k : ℝ≥0∞) < X ω B} := by
      intro k l hkl ω hω
      exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (by exact_mod_cast hkl)) hω
    have hfin : ∃ k : ℕ, P {ω | (k : ℝ≥0∞) < X ω B} ≠ ∞ := ⟨0, measure_ne_top P _⟩
    have hlim := tendsto_measure_iInter_atTop (μ := P) hs hanti hfin
    have hsub : (⋂ k : ℕ, {ω | (k : ℝ≥0∞) < X ω B}) ⊆ {ω | X ω B = ∞} := by
      intro ω hω
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hω ⊢
      by_contra hne
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hne
      exact (not_lt_of_ge hk.le) (hω k)
    have hzero_inf : P {ω | X ω B = ∞} = 0 := by
      have hae : ∀ᵐ ω ∂P, X ω B < ∞ := by
        filter_upwards [hX.ae_isBoundedlyFinite] with ω hω
        exact hω.measure_lt_top_of_isBounded hBb
      rw [ae_iff] at hae
      convert hae using 2
      ext ω
      exact ENNReal.not_lt_top.symm
    have hzero : P (⋂ k : ℕ, {ω | (k : ℝ≥0∞) < X ω B}) = 0 :=
      measure_mono_null hsub hzero_inf
    simpa [hzero, Function.comp_def] using hlim
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 hnat) ε hε)
  refine Filter.eventually_atTop.2 ⟨(K : ℝ≥0), fun r hr ↦ ?_⟩
  have hsub : {ω | (r : ℝ≥0∞) < X ω B} ⊆ {ω | (K : ℝ≥0∞) < X ω B} := by
    intro ω hω
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 hr) hω
  exact (measure_mono hsub).trans (hK K le_rfl)

/-- Replacing the target of local convergence in measure by an almost everywhere equal random
measure does not change the convergence. -/
private lemma tendstoInMeasureLocalTotalVariation_congr_right
    {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] [Bornology S]
    {P : Measure Ω} {η : ℕ → Ω → Measure S} {θ₁ θ₂ : Ω → Measure S}
    (hθ : θ₁ =ᵐ[P] θ₂) (h : TendstoInMeasureLocalTotalVariation η atTop θ₁ P) :
    TendstoInMeasureLocalTotalVariation η atTop θ₂ P := by
  intro B hB hBb ε hε
  have hcongr : (fun n ↦ P {ω | ε ≤ etvDist ((η n ω).restrict B) ((θ₂ ω).restrict B)}) =
      fun n ↦ P {ω | ε ≤ etvDist ((η n ω).restrict B) ((θ₁ ω).restrict B)} := by
    funext n
    refine (measure_congr ?_).symm
    filter_upwards [hθ] with ω hω
    simp [hω]
  rw [hcongr]
  exact h B hB hBb ε hε

/-- Local convergence in measure of random measures is preserved by pulling back along a
measure-preserving map. -/
private lemma tendstoInMeasureLocalTotalVariation_comp_measurePreserving
    {Ω Ω₁ S : Type*} {m : MeasurableSpace Ω} {m₁ : MeasurableSpace Ω₁}
    [MeasurableSpace S] [Bornology S]
    {P : Measure Ω} {Q : Measure Ω₁}
    {π : Ω₁ → Ω} (hπ : MeasurePreserving π Q P)
    {η : ℕ → Ω → Measure S} {θ : Ω → Measure S}
    (h : TendstoInMeasureLocalTotalVariation η atTop θ P) :
    TendstoInMeasureLocalTotalVariation (fun n ω ↦ η n (π ω)) atTop (fun ω ↦ θ (π ω)) Q := by
  intro B hB hBb ε hε
  have hP := h B hB hBb ε hε
  have hbound : ∀ n : ℕ, Q (π ⁻¹' {ω | ε ≤ etvDist ((η n ω).restrict B) ((θ ω).restrict B)}) ≤
      P {ω | ε ≤ etvDist ((η n ω).restrict B) ((θ ω).restrict B)} := by
    intro n
    calc Q (π ⁻¹' {ω | ε ≤ etvDist ((η n ω).restrict B) ((θ ω).restrict B)})
        ≤ Q.map π {ω | ε ≤ etvDist ((η n ω).restrict B) ((θ ω).restrict B)} :=
          Measure.le_map_apply hπ.measurable.aemeasurable _
      _ = P {ω | ε ≤ etvDist ((η n ω).restrict B) ((θ ω).restrict B)} := by rw [hπ.map_eq]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP
    (Eventually.of_forall fun _ ↦ zero_le) (Eventually.of_forall hbound)

/-- For a sequence of random measures converging locally in total variation in probability to a
random measure, the masses on each bounded measurable set are uniformly tight. -/
private lemma hasTightBoundedMasses_of_tendstoInMeasure
    {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] [Bornology S]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {D : ℕ → Ω → Measure S} {θ : Ω → Measure S}
    (hD : ∀ n, IsRandomMeasure (D n) P) (hθ : IsRandomMeasure θ P)
    (h : TendstoInMeasureLocalTotalVariation D atTop θ P) :
    HasTightBoundedMasses D (fun _ ↦ P) := by
  intro B hB hBb
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.1
    ((ENNReal.tendsto_nhds_zero.1 (tendsto_measure_lt_measure_apply_nhds_zero hθ hB hBb)) (ε / 2) hε2)
  have hbad : Tendsto (fun n ↦ P {ω | (1 : ℝ≥0∞) ≤
      etvDist ((D n ω).restrict B) ((θ ω).restrict B)}) atTop (𝓝 0) :=
    h B hB hBb 1 (by simp)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((ENNReal.tendsto_nhds_zero.1 hbad) (ε / 2) hε2)
  have htail : ∀ n ≥ N, P {ω | ((R₁ + 1 : ℝ≥0) : ℝ≥0∞) < D n ω B} ≤ ε := by
    intro n hn
    have hsub : {ω | ((R₁ + 1 : ℝ≥0) : ℝ≥0∞) < D n ω B} ⊆
        {ω | (R₁ : ℝ≥0∞) < θ ω B} ∪
        {ω | (1 : ℝ≥0∞) ≤ etvDist ((D n ω).restrict B) ((θ ω).restrict B)} := by
      intro ω hω
      by_contra hmem
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hmem
      obtain ⟨hθle, hdist⟩ := hmem
      have hfin : etvDist ((D n ω).restrict B) ((θ ω).restrict B) < ∞ :=
        lt_of_lt_of_le hdist (by simp)
      have hfin' := etvDist_lt_top_iff.mp hfin
      have hle := @Kallenberg.Internal.Measure.apply_le_add_etvDist S _ ((D n ω).restrict B)
        ((θ ω).restrict B) hfin'.1 hfin'.2 Set.univ MeasurableSet.univ
      rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ] at hle
      have hle_upper : θ ω B + etvDist ((D n ω).restrict B) ((θ ω).restrict B) ≤
          (R₁ : ℝ≥0∞) + 1 :=
        add_le_add hθle hdist.le
      rw [ENNReal.coe_add, ENNReal.coe_one] at hω
      exact (not_le.mpr hω) (hle.trans hle_upper)
    calc P {ω | ((R₁ + 1 : ℝ≥0) : ℝ≥0∞) < D n ω B}
        ≤ P ({ω | (R₁ : ℝ≥0∞) < θ ω B} ∪
            {ω | (1 : ℝ≥0∞) ≤ etvDist ((D n ω).restrict B) ((θ ω).restrict B)}) :=
          measure_mono hsub
      _ ≤ P {ω | (R₁ : ℝ≥0∞) < θ ω B} +
          P {ω | (1 : ℝ≥0∞) ≤ etvDist ((D n ω).restrict B) ((θ ω).restrict B)} :=
          measure_union_le _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add (hR₁ R₁ le_rfl) (hN n hn)
      _ = ε := ENNReal.add_halves ε
  choose R hR using fun n : ℕ ↦ Filter.eventually_atTop.1
    ((ENNReal.tendsto_nhds_zero.1 (tendsto_measure_lt_measure_apply_nhds_zero (hD n) hB hBb)) ε hε)
  let R₂ : ℝ≥0 := max (R₁ + 1) (Finset.sup (Finset.range N) R)
  refine Filter.eventually_atTop.2 ⟨R₂, fun r hr ↦ ?_⟩
  refine iSup_le fun n ↦ ?_
  by_cases hn : n < N
  · have hle : R n ≤ R₂ :=
      le_trans (Finset.le_sup (f := R) (Finset.mem_range.2 hn)) (le_max_right _ _)
    exact hR n r (hle.trans hr)
  · have hn' : N ≤ n := not_lt.mp hn
    have hle : R₁ + 1 ≤ r := le_trans (le_max_left _ _) hr
    have hsub : {ω | (r : ℝ≥0∞) < D n ω B} ⊆
        {ω | ((R₁ + 1 : ℝ≥0) : ℝ≥0∞) < D n ω B} := by
      intro ω hω
      exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 hle) hω
    exact (measure_mono hsub).trans (htail n hn')

end Helpers

section Dissipative

variable {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]

section Strong

variable {S : Type v} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- [kallenberg2021], Theorem 30.5 (ii), with a given limit: let `ξ_n` be a `ν_n`-transform of the
point process `η_n` on `T`, for dissipative kernels `ν_n` from `T` to `S` with `ν_n t S ≤ 1`. If
`‖η_n ν_n - θ‖_B → 0` in probability for every bounded measurable set `B`, then for every such `B`
the law of the restriction of `ξ_n` to `B` converges in total variation to that of `ζ`, for every
Cox process `ζ` directed by a random measure `θ'` with the law of `θ`. Here `ζ` may live on another
probability space, since there may be no such process on the given one. The space `S` is any
localized Borel space. -/
theorem StrongScatter.tendstoInLawLocalTotalVariation_of_isDissipativeAlong [StandardBorelSpace S] {Ω Ω' : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ν : ℕ → Kernel T S} (hν : Kernel.IsDissipativeAlong ν atTop)
    {ξ : ℕ → Ω → Measure S} {η : ℕ → Ω → Measure T}
    (hξ : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) P) {θ : Ω → Measure S}
    (h : TendstoInMeasureLocalTotalVariation (fun n ω ↦ (η n ω).bind (ν n)) atTop θ P) {ζ θ' : Ω' → Measure S}
    (hζ : IsCoxProcess ζ θ' P') (hθ : IdentDistrib θ' θ P' P) :
    TendstoInLawLocalTotalVariation ξ atTop ζ (fun _ ↦ P) P' := by
  let D : ℕ → Ω → Measure S := fun n ω ↦ (η n ω).bind (ν n)
  have hD : ∀ n, IsRandomMeasure (D n) P := fun n ↦ MassTightness.director (hξ n)
  let H : Ω → Measure S := hθ.aemeasurable_snd.mk θ
  have hθH_eq : θ =ᵐ[P] H := hθ.aemeasurable_snd.ae_eq_mk
  have hH_meas : Measurable H := hθ.aemeasurable_snd.measurable_mk
  have hid_mk : IdentDistrib θ H P P := hθ.aemeasurable_snd.identDistrib_mk
  have hid_θ'H : IdentDistrib θ' H P' P := hθ.trans hid_mk
  have hH_rm : IsRandomMeasure H P := by
    refine ⟨hH_meas, ?_⟩
    exact hid_θ'H.ae_snd BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
      hζ.directing.ae_isBoundedlyFinite
  have hDθ : TendstoInMeasureLocalTotalVariation D atTop θ P := h
  have hH : TendstoInMeasureLocalTotalVariation D atTop H P :=
    tendstoInMeasureLocalTotalVariation_congr_right hθH_eq hDθ
  have hD_tight : HasTightBoundedMasses D (fun _ ↦ P) :=
    hasTightBoundedMasses_of_tendstoInMeasure hD hH_rm hH
  let Dseq : ℕ → Ω → Measure S := fun k ↦ match k with
    | 0 => H
    | n + 1 => D n
  have hDseq : ∀ k, IsRandomMeasure (Dseq k) P := by
    intro k
    cases k with
    | zero => simpa [Dseq] using hH_rm
    | succ n => simpa [Dseq] using hD n
  obtain ⟨Ω₁, m₁, Q, π, Z, hQ, hπ, hπsurj, hZ⟩ :=
    CoupledSequence.extend (S := S) (P := P) hDseq
  have hcomp : TendstoInMeasureLocalTotalVariation (fun n ω ↦ D n (π ω)) atTop (fun ω ↦ H (π ω)) Q :=
    tendstoInMeasureLocalTotalVariation_comp_measurePreserving hπ hH
  have hZconv : TendstoInLawLocalTotalVariation (fun n ↦ Z (n + 1)) atTop (Z 0) (fun _ ↦ Q) Q := by
    refine Kallenberg.tendstoInLawLocalTotalVariation_of_isCoxProcess (S := S)
      (ξ := fun n ↦ Z (n + 1)) (η := fun n ω ↦ Dseq (n + 1) (π ω))
      (ζ := Z 0) (θ := fun ω ↦ Dseq 0 (π ω)) ?_ ?_ ?_
    · intro n
      exact hZ (n + 1)
    · exact hZ 0
    · exact hcomp
  have hid_Hπ_H : IdentDistrib (fun ω ↦ H (π ω)) H Q P := by
    refine ⟨(hH_meas.comp hπ.measurable).aemeasurable, hH_meas.aemeasurable, ?_⟩
    change Measure.map (H ∘ π) Q = Measure.map H P
    rw [← Measure.map_map hH_meas hπ.measurable, hπ.map_eq]
  have hid_Hπ_θ' : IdentDistrib (fun ω ↦ H (π ω)) θ' Q P' :=
    hid_Hπ_H.trans hid_θ'H.symm
  have hid_Z0_ζ : IdentDistrib (Z 0) ζ Q P' :=
    (Kallenberg.identDistrib_iff_of_isCoxProcess (hZ 0) hζ).2 hid_Hπ_θ'
  have hZconvζ : TendstoInLawLocalTotalVariation (fun n ↦ Z (n + 1)) atTop ζ (fun _ ↦ Q) P' := by
    intro B hB hBb
    have hid := hid_Z0_ζ.comp (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hB)
    have hmap : Measure.map (fun ω ↦ (Z 0 ω).restrict B) Q =
        Measure.map (fun ω ↦ (ζ ω).restrict B) P' := by
      simpa only [Function.comp_def] using hid.map_eq
    have hBconv := hZconv B hB hBb
    dsimp only [TendstoInLawTotalVariation] at hBconv ⊢
    rw [← hmap]
    exact hBconv
  have hid_Dπ : ∀ n, IdentDistrib (fun ω ↦ D n (π ω)) (fun ω ↦ (η n ω).bind (ν n)) Q P := by
    intro n
    refine ⟨((hD n).measurable.comp hπ.measurable).aemeasurable, (hD n).measurable.aemeasurable, ?_⟩
    change Measure.map (D n ∘ π) Q = Measure.map (D n) P
    rw [← Measure.map_map (hD n).measurable hπ.measurable, hπ.map_eq]
  have htfae := Kallenberg.Internal.ParticleSystems.MassTightness.hasTightBoundedMasses_tfae_of_isSubMarkovTransform
    (T := T) (S := S) (ι := ℕ) (Ω := fun _ : ℕ => Ω) (P := fun _ : ℕ => P)
    (Ω' := fun _ : ℕ => Ω₁) (P' := fun _ : ℕ => Q) (ν := ν) (ξ := ξ) (η := η) hξ
    (ζ := fun n ↦ Z (n + 1)) (θ := fun n ω ↦ D n (π ω))
    (fun n ↦ hZ (n + 1)) hid_Dπ
  have hZtight : HasTightBoundedMasses (fun n ↦ Z (n + 1)) (fun _ ↦ Q) :=
    (htfae.out 3 2).mp hD_tight
  have hequiv : EquivInLawLocalTotalVariation ξ (fun n ↦ Z (n + 1)) atTop (fun _ ↦ P) (fun _ ↦ Q) :=
    Kallenberg.Internal.ParticleSystems.ConditionalVariation.equivInLawLocalTotalVariation_of_isDissipativeAlong
      (T := T) (S := S) hν hξ (fun n ↦ hZ (n + 1)) hid_Dπ (Or.inr hZtight)
  exact (Kallenberg.Internal.ParticleSystems.ArrayChecks.tendstoInLawLocalTotalVariation_iff_of_equivInLawLocalTotalVariation
    (S := S) (l := atTop) (P := fun _ : ℕ => P) (P' := fun _ : ℕ => Q) (ξ := ξ)
    (η := fun n ↦ Z (n + 1)) (ζ := ζ) (P₀ := P') hequiv).2 hZconvζ

/-- [kallenberg2021], Theorem 30.5 (ii), with a given limit, in the top-level namespace. -/
theorem tendstoInLawLocalTotalVariation_of_isDissipativeAlong [StandardBorelSpace S] {Ω Ω' : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ν : ℕ → Kernel T S} (hν : Kernel.IsDissipativeAlong ν atTop)
    {ξ : ℕ → Ω → Measure S} {η : ℕ → Ω → Measure T}
    (hξ : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) P) {θ : Ω → Measure S}
    (h : TendstoInMeasureLocalTotalVariation (fun n ω ↦ (η n ω).bind (ν n)) atTop θ P) {ζ θ' : Ω' → Measure S}
    (hζ : IsCoxProcess ζ θ' P') (hθ : IdentDistrib θ' θ P' P) :
    TendstoInLawLocalTotalVariation ξ atTop ζ (fun _ ↦ P) P' :=
  StrongScatter.tendstoInLawLocalTotalVariation_of_isDissipativeAlong hν hξ h hζ hθ

/-- [kallenberg2021], Theorem 30.5 (ii), existence of the limit: under the same hypotheses, for a
random measure `θ`, there is an extension of the probability space with a Cox process `ζ` directed
by `θ`, and `ξ_n` converges to `ζ` in distribution, locally in total variation. -/
theorem StrongScatter.exists_extension_isCoxProcess_tendstoInLawLocalTotalVariation [StandardBorelSpace S] {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ν : ℕ → Kernel T S}
    (hν : Kernel.IsDissipativeAlong ν atTop) {ξ : ℕ → Ω → Measure S} {η : ℕ → Ω → Measure T}
    (hξ : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) P) {θ : Ω → Measure S} (hθ : IsRandomMeasure θ P)
    (h : TendstoInMeasureLocalTotalVariation (fun n ω ↦ (η n ω).bind (ν n)) atTop θ P) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ζ : Ω' → Measure S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsCoxProcess ζ (fun ω ↦ θ (π ω)) P' ∧
        TendstoInLawLocalTotalVariation ξ atTop ζ (fun _ ↦ P) P' := by
  obtain ⟨Ω₁, m₁, P₁, π, ζ, hP₁, hπ, hπsurj, _, hζ⟩ :=
    Kallenberg.exists_extension_isCoxProcess (S := S) hθ
  have hid : IdentDistrib (fun ω ↦ θ (π ω)) θ P₁ P := by
    refine ⟨(hθ.measurable.comp hπ.measurable).aemeasurable, hθ.measurable.aemeasurable, ?_⟩
    change Measure.map (θ ∘ π) P₁ = Measure.map θ P
    rw [← Measure.map_map hθ.measurable hπ.measurable, hπ.map_eq]
  have hmain := StrongScatter.tendstoInLawLocalTotalVariation_of_isDissipativeAlong (T := T) (S := S)
    hν hξ h hζ hid
  exact ⟨Ω₁, m₁, P₁, π, ζ, hP₁, hπ, hπsurj, hζ, hmain⟩

/-- [kallenberg2021], Theorem 30.5 (ii), existence of the limit, in the top-level namespace. -/
theorem exists_extension_isCoxProcess_tendstoInLawLocalTotalVariation [StandardBorelSpace S] {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ν : ℕ → Kernel T S}
    (hν : Kernel.IsDissipativeAlong ν atTop) {ξ : ℕ → Ω → Measure S} {η : ℕ → Ω → Measure T}
    (hξ : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) P) {θ : Ω → Measure S} (hθ : IsRandomMeasure θ P)
    (h : TendstoInMeasureLocalTotalVariation (fun n ω ↦ (η n ω).bind (ν n)) atTop θ P) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ζ : Ω' → Measure S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsCoxProcess ζ (fun ω ↦ θ (π ω)) P' ∧
        TendstoInLawLocalTotalVariation ξ atTop ζ (fun _ ↦ P) P' :=
  StrongScatter.exists_extension_isCoxProcess_tendstoInLawLocalTotalVariation hν hξ hθ h

end Strong

end Dissipative

end Kallenberg.Internal.ParticleSystems
