/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.PointProcesses.DissectingSemiring
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Kallenberg.Internal.PointProcesses.PoissonKernelExistence
public import Kallenberg.Internal.PointProcesses.LaplaceFunctionalUniqueness
public import Kallenberg.Internal.PointProcesses.PoissonIntegralMoments
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Kallenberg.Internal.PointProcesses.CoxProcessLaplace
public import Kallenberg.Internal.PointProcesses.CoxProcessCounts

/-! # Auxiliary results: the definition of Cox processes

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S]

/-! ### The conditional count characterization -/

/-- Under the Poisson kernel with boundedly finite intensity, the values on finitely many bounded
measurable sets are almost surely natural numbers. -/
private lemma ae_counts_nat_of_isPoissonKernel [Bornology S] [LocalizedSpace S]
    {μ : Measure S} (hμ : μ.IsBoundedlyFinite) {ι : Type*} [Fintype ι] {B : ι → Set S}
    (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i)) :
    ∀ᵐ x ∂(poissonKernel S μ), ∀ i, ∃ k : ℕ, x (B i) = (k : ℝ≥0∞) := by
  have hproc : IsPoissonProcess (fun x : Measure S => x) μ (poissonKernel S μ) :=
    (isPoissonKernel_poissonKernel (S := S)).1.isPoissonProcess μ hμ
  have hset : MeasurableSet {y : ℝ≥0∞ | ∃ k : ℕ, y = (k : ℝ≥0∞)} := by
    have hEq : {y : ℝ≥0∞ | ∃ k : ℕ, y = (k : ℝ≥0∞)} =
        ⋃ k : ℕ, ({(k : ℝ≥0∞)} : Set ℝ≥0∞) := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact Set.mem_iUnion.mpr ⟨k, rfl⟩
      · rintro hy
        obtain ⟨k, rfl⟩ := Set.mem_iUnion.mp hy
        exact ⟨k, rfl⟩
    rw [hEq]
    exact MeasurableSet.iUnion fun k => measurableSet_singleton (k : ℝ≥0∞)
  have hi : ∀ i : ι, ∀ᵐ x ∂(poissonKernel S μ), ∃ k : ℕ, x (B i) = (k : ℝ≥0∞) := by
    intro i
    have hlaw := hproc.hasLaw_apply (B i) (hB i)
      (ne_of_lt (hμ.measure_lt_top_of_isBounded (hBb i)))
    have hcast_meas : Measurable (fun n : ℕ => (n : ℝ≥0∞)) := measurable_from_nat
    have hlaw_ae : ∀ᵐ y ∂((poissonMeasure (μ (B i)).toNNReal).map fun n : ℕ => (n : ℝ≥0∞)),
        ∃ k : ℕ, y = (k : ℝ≥0∞) := by
      rw [ae_map_iff hcast_meas.aemeasurable hset]
      exact Eventually.of_forall fun k => ⟨k, rfl⟩
    exact (hlaw.ae_iff (measurableSet_setOfPred.mp hset)).mpr hlaw_ae
  exact ae_all_iff.2 hi

/-- From the conditional count formula, the values on finitely many disjoint bounded measurable
sets are almost surely natural numbers. -/
private lemma ae_counts_nat_of_forall_condExp_counts [Bornology S] [LocalizedSpace S]
    {ξ η : Ω → Measure S} (hξ : Measurable ξ) (hη : IsRandomMeasure η P)
    (hcond : ∀ (n : ℕ) (B : Fin n → Set S), (∀ i, MeasurableSet (B i)) →
      (∀ i, Bornology.IsBounded (B i)) → Pairwise (Function.onFun Disjoint B) → ∀ k : Fin n → ℕ,
        P⟦{ω | ∀ i, ξ ω (B i) = (k i : ℝ≥0∞)} | MeasurableSpace.comap η inferInstance⟧ =ᵐ[P]
          fun ω ↦ ∏ i, (poissonMeasure (η ω (B i)).toNNReal).real {k i})
    {ι : Type*} [Fintype ι] (B : ι → Set S) (hB : ∀ i, MeasurableSet (B i))
    (hBb : ∀ i, Bornology.IsBounded (B i)) (hdisj : Pairwise (Function.onFun Disjoint B)) :
    ∀ᵐ ω ∂P, ∀ i, ∃ k : ℕ, ξ ω (B i) = (k : ℝ≥0∞) := by
  classical
  have : IsMarkovKernel (poissonKernel S) :=
    (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
  let s : (ι → ℕ) → Set (Measure S) := fun k =>
    {x | ∀ i, x (B i) = (k i : ℝ≥0∞)}
  have hs_meas : ∀ k : ι → ℕ, MeasurableSet (s k) := by
    intro k
    have hEq : s k = ⋂ i, (fun x : Measure S => x (B i)) ⁻¹' {(k i : ℝ≥0∞)} := by
      ext x
      simp [s]
    rw [hEq]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_singleton _).preimage (Measure.measurable_coe (hB i))
  have hs_disj : Pairwise (Function.onFun Disjoint s) := by
    intro k k' hkk'
    rw [Function.onFun, Set.disjoint_left]
    intro x hxk hxk'
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ k' i := by
      by_contra h
      push Not at h
      exact hkk' (funext h)
    have h1 : (k i : ℝ≥0∞) = (k' i : ℝ≥0∞) := by
      have hk : x (B i) = (k i : ℝ≥0∞) := hxk i
      have hk' : x (B i) = (k' i : ℝ≥0∞) := hxk' i
      rw [← hk, hk']
    exact hi (Nat.cast_injective h1)
  let E : Set Ω := {ω | ∀ i, ∃ k : ℕ, ξ ω (B i) = (k : ℝ≥0∞)}
  have hE_eq : E = ξ ⁻¹' (⋃ k : ι → ℕ, s k) := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_iUnion, s]
    constructor
    · intro h
      choose k hk using h
      exact ⟨k, fun i => hk i⟩
    · rintro ⟨k, hk⟩ i
      exact ⟨k i, hk i⟩
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    exact (MeasurableSet.iUnion hs_meas).preimage hξ
  have hterm : ∀ k : ι → ℕ, P.real (ξ ⁻¹' s k) =
      ∫ μ : Measure S, (poissonKernel S μ).real (s k) ∂(P.map η) := by
    intro k
    have h := counts_real_eq_of_disjoint hξ hη hcond B hB hBb hdisj k
      (A := Set.univ) MeasurableSet.univ
    have hleft : P.real (η ⁻¹' (Set.univ : Set (Measure S)) ∩ ξ ⁻¹' s k) =
        P.real (ξ ⁻¹' s k) := by
      simp
    have hright : ((P.map η) ⊗ₘ poissonKernel S).real ((Set.univ : Set (Measure S)) ×ˢ s k) =
        ∫ μ : Measure S, (poissonKernel S μ).real (s k) ∂(P.map η) := by
      rw [real_compProd_apply_prod MeasurableSet.univ (hs_meas k)]
      simp
    rwa [hleft, hright] at h
  have hsum_left : P.real E = ∑' k : ι → ℕ, P.real (ξ ⁻¹' s k) := by
    rw [hE_eq, Set.preimage_iUnion, measureReal_def]
    have hs_disj_pre : Pairwise (Function.onFun Disjoint fun k : ι → ℕ => ξ ⁻¹' s k) := by
      intro k k' hkk'
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      exact Set.disjoint_left.mp (hs_disj hkk') h1 h2
    rw [measure_iUnion (μ := P)
      (f := fun k : ι → ℕ => ξ ⁻¹' s k)
      hs_disj_pre (fun k => (hs_meas k).preimage hξ)]
    rw [ENNReal.tsum_toReal_eq (fun k => ne_of_lt (measure_lt_top P _))]
    simp [Measure.real_def]
  have hreal_meas : ∀ k : ι → ℕ,
      Measurable (fun μ : Measure S => (poissonKernel S μ).real (s k)) := by
    intro k
    exact ENNReal.measurable_toReal.comp (Kernel.measurable_coe (poissonKernel S) (hs_meas k))
  have hnorm_sum : ∑' k : ι → ℕ, ∫⁻ μ : Measure S,
      ‖(poissonKernel S μ).real (s k)‖ₑ ∂(P.map η) ≠ ∞ := by
    rw [← lintegral_tsum (fun k => (hreal_meas k).enorm.aemeasurable)]
    have hfun_eq : ∀ μ : Measure S,
        (∑' k : ι → ℕ, ‖(poissonKernel S μ).real (s k)‖ₑ) =
          poissonKernel S μ (⋃ k : ι → ℕ, s k) := by
      intro μ
      have hk_eq : (fun k : ι → ℕ => ‖(poissonKernel S μ).real (s k)‖ₑ) =
          fun k : ι → ℕ => poissonKernel S μ (s k) := by
        funext k
        rw [Real.enorm_of_nonneg measureReal_nonneg, Measure.real_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hk_eq, ← measure_iUnion (μ := poissonKernel S μ) hs_disj hs_meas]
    rw [lintegral_congr hfun_eq]
    refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    calc ∫⁻ μ : Measure S, poissonKernel S μ (⋃ k : ι → ℕ, s k) ∂(P.map η)
        ≤ ∫⁻ _ : Measure S, (1 : ℝ≥0∞) ∂(P.map η) := by
          refine lintegral_mono fun μ => ?_
          rw [← measure_univ (μ := poissonKernel S μ)]
          exact measure_mono (Set.subset_univ _)
      _ = 1 := by simp
  have hsum_right : ∑' k : ι → ℕ, P.real (ξ ⁻¹' s k) = 1 := by
    rw [show (fun k : ι → ℕ => P.real (ξ ⁻¹' s k)) =
        fun k : ι → ℕ => ∫ μ : Measure S, (poissonKernel S μ).real (s k) ∂(P.map η) from
      funext hterm]
    rw [← integral_tsum (fun k => (hreal_meas k).aestronglyMeasurable) hnorm_sum]
    have hae : ∀ᵐ μ ∂(P.map η), ∑' k : ι → ℕ, (poissonKernel S μ).real (s k) = 1 := by
      filter_upwards [ae_isBoundedlyFinite_map hη] with μ hμ
      have hnat := ae_counts_nat_of_isPoissonKernel hμ hB hBb
      have hcover : ∀ᵐ x ∂(poissonKernel S μ), x ∈ ⋃ k : ι → ℕ, s k := by
        filter_upwards [hnat] with x hx
        choose k hk using hx
        exact Set.mem_iUnion.mpr ⟨k, fun i => hk i⟩
      have hcongr : (⋃ k : ι → ℕ, s k) =ᵐ[poissonKernel S μ] Set.univ := by
        filter_upwards [hcover] with x hx
        simp [hx]
      have hμuniv : (poissonKernel S μ) (⋃ k : ι → ℕ, s k) = 1 := by
        calc (poissonKernel S μ) (⋃ k : ι → ℕ, s k)
            = (poissonKernel S μ) Set.univ := measure_congr hcongr
          _ = 1 := measure_univ
      have hunion_sum : (poissonKernel S μ) (⋃ k : ι → ℕ, s k) =
          ∑' k : ι → ℕ, poissonKernel S μ (s k) :=
        measure_iUnion (μ := poissonKernel S μ) hs_disj hs_meas
      have h1 : (∑' k : ι → ℕ, poissonKernel S μ (s k)).toReal = 1 := by
        rw [← hunion_sum, hμuniv]
        simp
      rw [← h1, ENNReal.tsum_toReal_eq (fun k => ne_of_lt (measure_lt_top _ _))]
      simp [Measure.real_def]
    rw [integral_congr_ae hae]
    have hOne : ∫ _ : Measure S, (1 : ℝ) ∂(P.map η) = 1 := by
      rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact hOne
  have hPE : P.real E = 1 := by
    rw [hsum_left, hsum_right]
  have hPE1 : P E = 1 :=
    (ENNReal.toReal_eq_one_iff _).mp (by simpa [Measure.real_def] using hPE)
  have hcompl : P Eᶜ = 0 := by
    rw [measure_compl hE_meas (measure_ne_top P E), measure_univ, hPE1, tsub_self]
  rw [ae_iff]
  have hset : {ω : Ω | ¬ ∀ i, ∃ k : ℕ, ξ ω (B i) = (k : ℝ≥0∞)} = Eᶜ := by
    ext ω
    simp [E]
  rw [hset]
  exact hcompl

/-- The sum of the `enorm` of indicator functions with pairwise disjoint supports and values in
`[0, 1]` is at most one. -/
private lemma tsum_enorm_indicator_le_one {ι : Type*} {α : Type*}
    {s : ι → Set α} (hdisj : Pairwise (Function.onFun Disjoint s))
    {c : ι → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) (a : α) :
    ∑' i, ‖(s i).indicator (fun _ => c i) a‖ₑ ≤ 1 := by
  have hle : ∀ i, ‖(s i).indicator (fun _ => c i) a‖ₑ ≤
      (s i).indicator (fun _ => (1 : ℝ≥0∞)) a := by
    intro i
    by_cases ha : a ∈ s i
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha, Real.enorm_of_nonneg (hc0 i),
        ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hc1 i)
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]
      simp
  refine (ENNReal.tsum_le_tsum hle).trans ?_
  by_cases hex : ∃ i, a ∈ s i
  · obtain ⟨i0, hi0⟩ := hex
    rw [tsum_eq_single i0]
    · rw [Set.indicator_of_mem hi0]
    · intro i hi
      have hnot : a ∉ s i := fun hai => Set.disjoint_left.mp (hdisj hi) hai hi0
      rw [Set.indicator_of_notMem hnot]
  · push Not at hex
    have hzero : ∀ i, (s i).indicator (fun _ => (1 : ℝ≥0∞)) a = 0 := by
      intro i
      rw [Set.indicator_of_notMem (hex i)]
    simp [hzero]

/-- For pairwise disjoint measurable sets and values in `[0, 1]`, the sum of the `enorm` of the
weighted real measures is at most one. -/
private lemma tsum_enorm_mul_measureReal_le_one {ι : Type*} [Countable ι] {α : Type*}
    [MeasurableSpace α] {s : ι → Set α} (hs_meas : ∀ i, MeasurableSet (s i))
    (hdisj : Pairwise (Function.onFun Disjoint s)) {μ : Measure α} [IsProbabilityMeasure μ]
    {c : ι → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1) :
    ∑' i, ‖c i * μ.real (s i)‖ₑ ≤ 1 := by
  have hle : ∀ i, ‖c i * μ.real (s i)‖ₑ ≤ μ (s i) := by
    intro i
    have hnn : 0 ≤ c i * μ.real (s i) :=
      mul_nonneg (hc0 i) measureReal_nonneg
    rw [Real.enorm_of_nonneg hnn, Measure.real_def, ENNReal.ofReal_mul (hc0 i),
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    calc ENNReal.ofReal (c i) * μ (s i)
        ≤ 1 * μ (s i) := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (hc1 i)
      _ = μ (s i) := one_mul _
  refine (ENNReal.tsum_le_tsum hle).trans ?_
  rw [← measure_iUnion (μ := μ) hdisj hs_meas]
  calc μ (⋃ i, s i) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
    _ = 1 := measure_univ

/-- Integration of a finite-range nonnegative function via its nonzero level sets. -/
private lemma lintegral_nnreal_eq_sum_levelSets {S : Type*} [MeasurableSpace S]
    {f : S → ℝ≥0} (hf : Measurable f) (R : Finset ℝ≥0)
    (hR : ∀ r : ℝ≥0, r ∈ R ↔ r ∈ Set.range f ∧ r ≠ 0) (m : Measure S) :
    ∫⁻ s, (f s : ℝ≥0∞) ∂m =
      ∑ r : ↥R, ((r.1 : ℝ≥0) : ℝ≥0∞) * m (f ⁻¹' {r.1}) := by
  classical
  have hpt : ∀ s : S, (f s : ℝ≥0∞) =
      ∑ r : ↥R, ((r.1 : ℝ≥0) : ℝ≥0∞) *
        (f ⁻¹' {r.1}).indicator (fun _ => (1 : ℝ≥0∞)) s := by
    intro s
    by_cases hs0 : f s = 0
    · have hzero : ∀ r : ↥R,
          (f ⁻¹' {r.1}).indicator (fun _ => (1 : ℝ≥0∞)) s = 0 := by
        intro r
        have hrne : r.1 ≠ 0 := (hR r.1).mp r.2 |>.2
        have hnot : s ∉ f ⁻¹' {r.1} := by
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          exact fun h => hrne (by rw [← h, hs0])
        rw [Set.indicator_of_notMem hnot]
      rw [hs0, ENNReal.coe_zero]
      simp [hzero]
    · have hRmem : f s ∈ R := (hR (f s)).mpr ⟨⟨s, rfl⟩, hs0⟩
      let r0 : ↥R := ⟨f s, hRmem⟩
      have hsingle : ∀ r : ↥R, r ≠ r0 →
          (f ⁻¹' {r.1}).indicator (fun _ => (1 : ℝ≥0∞)) s = 0 := by
        intro r hrne
        have hne : r.1 ≠ f s := fun h => hrne (Subtype.ext h)
        have hnot : s ∉ f ⁻¹' {r.1} := by
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          exact fun h => hne h.symm
        rw [Set.indicator_of_notMem hnot]
      rw [Finset.sum_eq_single r0 (fun r _ hr => by rw [hsingle r hr, mul_zero]) (by simp)]
      rw [Set.indicator_of_mem (show s ∈ f ⁻¹' {r0.1} from rfl), mul_one]
  let g : ↥R → S → ℝ≥0∞ := fun r x => ((r.1 : ℝ≥0) : ℝ≥0∞) *
    (f ⁻¹' {r.1}).indicator (fun _ => (1 : ℝ≥0∞)) x
  rw [show (fun s : S => (f s : ℝ≥0∞)) = fun s => ∑ r : ↥R, g r s from funext hpt]
  rw [lintegral_finsetSum (Finset.univ : Finset ↥R) (f := g) (fun r _ =>
    measurable_const.mul (measurable_const.indicator (hf (measurableSet_singleton r.1))))]
  apply Finset.sum_congr rfl
  intro r _
  change ∫⁻ x, ((r.1 : ℝ≥0) : ℝ≥0∞) *
      (f ⁻¹' {r.1}).indicator (fun _ => (1 : ℝ≥0∞)) x ∂m = _
  rw [lintegral_const_mul _ (measurable_const.indicator (hf (measurableSet_singleton r.1))),
    lintegral_indicator_const (hf (measurableSet_singleton r.1)) (1 : ℝ≥0∞), one_mul]

/-- If the counts on the sets `D i` are all natural numbers, the exponential of the integral of `f`
is the sum over all count vectors of the corresponding indicator function. -/
private lemma expNeg_lintegral_eq_tsum_indicators
    {ι : Type*} [Fintype ι] {D : ι → Set S}
    {c : ι → ℝ≥0∞} {f : S → ℝ≥0}
    (hint : ∀ m : Measure S, ∫⁻ s, (f s : ℝ≥0∞) ∂m = ∑ i, c i * m (D i))
    {m : Measure S} (hm : ∀ i, ∃ k : ℕ, m (D i) = (k : ℝ≥0∞)) :
    ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂m) =
      ∑' k : ι → ℕ,
        ({x : Measure S | ∀ i, x (D i) = (k i : ℝ≥0∞)}).indicator
          (fun _ => ENNReal.expNeg (∑ i, c i * (k i : ℝ≥0∞))) m := by
  classical
  let Sset : (ι → ℕ) → Set (Measure S) := fun k =>
    {x | ∀ i, x (D i) = (k i : ℝ≥0∞)}
  let Fk : (ι → ℕ) → ℝ := fun k => ENNReal.expNeg (∑ i, c i * (k i : ℝ≥0∞))
  let k0 : ι → ℕ := fun i => Classical.choose (hm i)
  have hk0 : ∀ i, m (D i) = (k0 i : ℝ≥0∞) := fun i => Classical.choose_spec (hm i)
  have hm0 : m ∈ Sset k0 := fun i => hk0 i
  have hsingle : ∀ k : ι → ℕ, k ≠ k0 →
      (Sset k).indicator (fun _ => Fk k) m = 0 := by
    intro k hk
    have hnot : m ∉ Sset k := by
      intro hmk
      apply hk
      funext i
      have h1 : (k i : ℝ≥0∞) = m (D i) := (hmk i).symm
      have h2 : (k i : ℝ≥0∞) = (k0 i : ℝ≥0∞) := by rw [h1, hk0 i]
      exact Nat.cast_injective h2
    rw [Set.indicator_of_notMem hnot]
  have htsum : (∑' k : ι → ℕ, (Sset k).indicator (fun _ => Fk k) m) = Fk k0 := by
    rw [tsum_eq_single k0 (fun k hk => hsingle k hk)]
    rw [Set.indicator_of_mem hm0]
  rw [htsum]
  congr 1
  rw [hint m]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hk0 i]

/-- Check of `IsCoxProcess`: it means that, given `η`, the values of `ξ` on disjoint bounded sets
`B_i` are independent and Poisson distributed with means `η B_i`. -/
theorem isCoxProcess_iff_condExp_counts [Bornology S] [LocalizedSpace S] {ξ η : Ω → Measure S}
    (hξ : Measurable ξ) (hη : IsRandomMeasure η P) :
    IsCoxProcess ξ η P ↔ ∀ (n : ℕ) (B : Fin n → Set S), (∀ i, MeasurableSet (B i)) →
      (∀ i, Bornology.IsBounded (B i)) → Pairwise (Function.onFun Disjoint B) → ∀ k : Fin n → ℕ,
        P⟦{ω | ∀ i, ξ ω (B i) = k i} | MeasurableSpace.comap η inferInstance⟧ =ᵐ[P]
          fun ω ↦ ∏ i, (poissonMeasure (η ω (B i)).toNNReal).real {k i} := by
  constructor
  · intro h
    exact condExp_counts_of_isCoxProcess h
  · intro hcond
    have hcond' : ∀ (n : ℕ) (B : Fin n → Set S), (∀ i, MeasurableSet (B i)) →
        (∀ i, Bornology.IsBounded (B i)) → Pairwise (Function.onFun Disjoint B) → ∀ k : Fin n → ℕ,
          P⟦{ω | ∀ i, ξ ω (B i) = (k i : ℝ≥0∞)} | MeasurableSpace.comap η inferInstance⟧ =ᵐ[P]
            fun ω ↦ ∏ i, (poissonMeasure (η ω (B i)).toNNReal).real {k i} := hcond
    have : IsMarkovKernel (poissonKernel S) :=
      (isPoissonKernel_poissonKernel (S := S)).1.isMarkovKernel
    have hξ_rm : IsRandomMeasure ξ P := by
      refine ⟨hξ, ?_⟩
      have hseq : ∀ k : ℕ, ∀ᵐ ω ∂P, ∃ m : ℕ, ξ ω (LocalizedSpace.seq S k) = (m : ℝ≥0∞) := by
        intro k
        have h := ae_counts_nat_of_forall_condExp_counts hξ hη hcond' (ι := Unit)
          (B := fun _ => LocalizedSpace.seq S k)
          (fun _ => LocalizedSpace.measurableSet_seq k)
          (fun _ => LocalizedSpace.isBounded_seq k)
          (fun i j hij => (hij (Subsingleton.elim i j)).elim)
        filter_upwards [h] with ω hω
        exact hω ()
      filter_upwards [ae_all_iff.2 hseq] with ω hω
      rw [Measure.isBoundedlyFinite_iff_seq]
      intro k
      obtain ⟨m, hm⟩ := hω k
      rw [hm]
      exact ENNReal.coe_lt_top
    refine isCoxProcess_of_forall_integral_expNeg hξ_rm hη ?_
    intro A hA f hfsimple hfle
    have hspec := (isSimpleOver_spec isDissectingSemiring_boundedMeasurable).1 f hfsimple
    have hf_meas : Measurable f := hspec.1
    have hfr : (Set.range f).Finite := hspec.2.1
    have hfsupp_bdd : Bornology.IsBounded (Function.support f) := hspec.2.2
    let R : Finset ℝ≥0 := hfr.toFinset.filter (fun r => r ≠ 0)
    have hRmem : ∀ r : ℝ≥0, r ∈ R ↔ r ∈ Set.range f ∧ r ≠ 0 := by
      intro r
      simp only [R, Finset.mem_filter, Set.Finite.mem_toFinset]
    let D : ↥R → Set S := fun r => f ⁻¹' {r.1}
    let c : ↥R → ℝ≥0∞ := fun r => ((r.1 : ℝ≥0) : ℝ≥0∞)
    have hD_meas : ∀ r : ↥R, MeasurableSet (D r) :=
      fun r => hf_meas (measurableSet_singleton r.1)
    have hD_bdd : ∀ r : ↥R, Bornology.IsBounded (D r) := by
      intro r
      refine hfsupp_bdd.subset ?_
      intro s hs
      rw [Function.mem_support]
      have hs' : f s = r.1 := by simpa [D] using hs
      have hrne : r.1 ≠ 0 := (hRmem r.1).mp r.2 |>.2
      rwa [hs']
    have hD_disj : Pairwise (Function.onFun Disjoint D) := by
      intro r r' hrr'
      rw [Function.onFun, Set.disjoint_left]
      intro s hsr hsr'
      have hne : r.1 ≠ r'.1 := fun h => hrr' (Subtype.ext h)
      have hs1 : f s = r.1 := by simpa [D] using hsr
      have hs2 : f s = r'.1 := by simpa [D] using hsr'
      exact hne (hs1.symm.trans hs2)
    have hint : ∀ m : Measure S, ∫⁻ s, (f s : ℝ≥0∞) ∂m = ∑ r : ↥R, c r * m (D r) :=
      fun m => lintegral_nnreal_eq_sum_levelSets hf_meas R hRmem m
    let F : Measure S → ℝ := fun m => ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂m)
    let Fk : (↥R → ℕ) → ℝ := fun k => ENNReal.expNeg (∑ r : ↥R, c r * (k r : ℝ≥0∞))
    let sk : (↥R → ℕ) → Set (Measure S) := fun k =>
      {m | ∀ r : ↥R, m (D r) = (k r : ℝ≥0∞)}
    let Ek : (↥R → ℕ) → Set Ω := fun k => ξ ⁻¹' sk k
    have hsk_meas : ∀ k : ↥R → ℕ, MeasurableSet (sk k) := by
      intro k
      have hEq : sk k = ⋂ r : ↥R, (fun x : Measure S => x (D r)) ⁻¹' {(k r : ℝ≥0∞)} := by
        ext x
        simp [sk]
      rw [hEq]
      exact MeasurableSet.iInter fun r =>
        (measurableSet_singleton _).preimage (Measure.measurable_coe (hD_meas r))
    have hsk_disj : Pairwise (Function.onFun Disjoint sk) := by
      intro k k' hkk'
      rw [Function.onFun, Set.disjoint_left]
      intro x hxk hxk'
      obtain ⟨r, hr⟩ : ∃ r, k r ≠ k' r := by
        by_contra h
        push Not at h
        exact hkk' (funext h)
      have h1 : (k r : ℝ≥0∞) = (k' r : ℝ≥0∞) := by
        rw [← hxk r, hxk' r]
      exact hr (Nat.cast_injective h1)
    have hEk_meas : ∀ k : ↥R → ℕ, MeasurableSet (Ek k) :=
      fun k => (hsk_meas k).preimage hξ
    have hEk_disj : Pairwise (Function.onFun Disjoint Ek) := by
      intro k k' hkk'
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      exact Set.disjoint_left.mp (hsk_disj hkk') h1 h2
    have hFk_nn : ∀ k : ↥R → ℕ, 0 ≤ Fk k := fun k =>
      expNeg_nonneg _
    have hFk_le : ∀ k : ↥R → ℕ, Fk k ≤ 1 := fun k =>
      expNeg_le_one _
    have haeξ : ∀ᵐ ω ∂P, ∀ r : ↥R, ∃ k : ℕ, ξ ω (D r) = (k : ℝ≥0∞) :=
      ae_counts_nat_of_forall_condExp_counts hξ hη hcond' D hD_meas hD_bdd hD_disj
    have hleft : ∫ ω in η ⁻¹' A, F (ξ ω) ∂P =
        ∑' k : ↥R → ℕ, Fk k * P.real (η ⁻¹' A ∩ Ek k) := by
      have hcongr : ∫ ω in η ⁻¹' A, F (ξ ω) ∂P =
          ∫ ω in η ⁻¹' A, (∑' k : ↥R → ℕ,
            (Ek k).indicator (fun _ => Fk k) ω) ∂P := by
        apply setIntegral_congr_ae (hA.preimage hη.measurable)
        filter_upwards [haeξ] with ω hω _
        have h := expNeg_lintegral_eq_tsum_indicators (c := c) hint hω
        have hEkind : ∀ k : ↥R → ℕ,
            (sk k).indicator (fun _ => Fk k) (ξ ω) =
              (Ek k).indicator (fun _ => Fk k) ω := by
          intro k
          by_cases hmem : ξ ω ∈ sk k
          · rw [Set.indicator_of_mem hmem,
              Set.indicator_of_mem (show ω ∈ Ek k from hmem)]
          · rw [Set.indicator_of_notMem hmem,
              Set.indicator_of_notMem (show ω ∉ Ek k from hmem)]
        simp only [F, Fk]
        rw [h]
        refine tsum_congr fun k => hEkind k
      rw [hcongr]
      have hmeas_terms : ∀ k : ↥R → ℕ, AEStronglyMeasurable
          ((Ek k).indicator (fun _ => Fk k)) (P.restrict (η ⁻¹' A)) := by
        intro k
        exact (measurable_const.indicator (hEk_meas k)).aestronglyMeasurable
      have hnorm_terms : ∑' k : ↥R → ℕ, ∫⁻ ω : Ω,
          ‖(Ek k).indicator (fun _ => Fk k) ω‖ₑ ∂(P.restrict (η ⁻¹' A)) ≠ ∞ := by
        rw [← lintegral_tsum (fun k =>
          (measurable_const.indicator (hEk_meas k)).enorm.aemeasurable)]
        refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
        calc ∫⁻ ω : Ω, ∑' k : ↥R → ℕ, ‖(Ek k).indicator (fun _ => Fk k) ω‖ₑ
              ∂(P.restrict (η ⁻¹' A))
            ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂(P.restrict (η ⁻¹' A)) := by
              refine lintegral_mono fun ω => ?_
              exact tsum_enorm_indicator_le_one hEk_disj hFk_nn hFk_le ω
          _ = P (η ⁻¹' A) := by simp
          _ ≤ 1 := by
              calc P (η ⁻¹' A) ≤ P Set.univ := measure_mono (Set.subset_univ _)
                _ = 1 := measure_univ
      rw [integral_tsum hmeas_terms hnorm_terms]
      apply tsum_congr
      intro k
      have hterm : ∫ ω in η ⁻¹' A, (Ek k).indicator (fun _ => Fk k) ω ∂P =
          Fk k * P.real (η ⁻¹' A ∩ Ek k) := by
        rw [← integral_indicator (hA.preimage hη.measurable)]
        have hind : (η ⁻¹' A).indicator ((Ek k).indicator (fun _ => Fk k)) =
            (η ⁻¹' A ∩ Ek k).indicator (fun _ => Fk k) := by
          funext ω
          by_cases h1 : ω ∈ η ⁻¹' A <;> by_cases h2 : ω ∈ Ek k <;>
            simp [Set.indicator, h1, h2]
        rw [hind, integral_indicator_const (Fk k) ((hA.preimage hη.measurable).inter (hEk_meas k)),
          smul_eq_mul, mul_comm]
      exact hterm
    have hreal_meas : ∀ k : ↥R → ℕ,
        Measurable (fun μ : Measure S => (poissonKernel S μ).real (sk k)) := by
      intro k
      exact ENNReal.measurable_toReal.comp (Kernel.measurable_coe (poissonKernel S) (hsk_meas k))
    have hkernel_int : ∀ μ : Measure S, μ.IsBoundedlyFinite →
        ∫ m : Measure S, F m ∂(poissonKernel S μ) =
          ∑' k : ↥R → ℕ, Fk k * (poissonKernel S μ).real (sk k) := by
      intro μ hμ
      have hae : ∀ᵐ m ∂(poissonKernel S μ), ∀ r : ↥R, ∃ k : ℕ, m (D r) = (k : ℝ≥0∞) :=
        ae_counts_nat_of_isPoissonKernel hμ hD_meas hD_bdd
      have hcongr : ∫ m : Measure S, F m ∂(poissonKernel S μ) =
          ∫ m : Measure S, (∑' k : ↥R → ℕ,
            (sk k).indicator (fun _ => Fk k) m) ∂(poissonKernel S μ) := by
        apply integral_congr_ae
        filter_upwards [hae] with m hm
        exact expNeg_lintegral_eq_tsum_indicators (c := c) hint hm
      rw [hcongr]
      have hmeas_terms : ∀ k : ↥R → ℕ, AEStronglyMeasurable
          ((sk k).indicator (fun _ => Fk k)) (poissonKernel S μ) := by
        intro k
        exact (measurable_const.indicator (hsk_meas k)).aestronglyMeasurable
      have hnorm_terms : ∑' k : ↥R → ℕ, ∫⁻ m : Measure S,
          ‖(sk k).indicator (fun _ => Fk k) m‖ₑ ∂(poissonKernel S μ) ≠ ∞ := by
        rw [← lintegral_tsum (fun k =>
          (measurable_const.indicator (hsk_meas k)).enorm.aemeasurable)]
        refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
        calc ∫⁻ m : Measure S, ∑' k : ↥R → ℕ,
              ‖(sk k).indicator (fun _ => Fk k) m‖ₑ ∂(poissonKernel S μ)
            ≤ ∫⁻ _ : Measure S, (1 : ℝ≥0∞) ∂(poissonKernel S μ) := by
              refine lintegral_mono fun m => ?_
              exact tsum_enorm_indicator_le_one hsk_disj hFk_nn hFk_le m
          _ = 1 := by simp
      rw [integral_tsum hmeas_terms hnorm_terms]
      apply tsum_congr
      intro k
      rw [integral_indicator_const (Fk k) (hsk_meas k), smul_eq_mul, mul_comm]
    have hright : ∫ ω in η ⁻¹' A, (∫ m : Measure S, F m ∂poissonKernel S (η ω)) ∂P =
        ∑' k : ↥R → ℕ, Fk k * ((P.map η) ⊗ₘ poissonKernel S).real (A ×ˢ sk k) := by
      have hcongr : ∫ ω in η ⁻¹' A, (∫ m : Measure S, F m ∂poissonKernel S (η ω)) ∂P =
          ∫ ω in η ⁻¹' A, (∑' k : ↥R → ℕ,
            Fk k * (poissonKernel S (η ω)).real (sk k)) ∂P := by
        apply setIntegral_congr_ae (hA.preimage hη.measurable)
        filter_upwards [hη.ae_isBoundedlyFinite] with ω hω _
        exact hkernel_int (η ω) hω
      rw [hcongr]
      have hmeas_terms : ∀ k : ↥R → ℕ, AEStronglyMeasurable
          (fun ω : Ω => Fk k * (poissonKernel S (η ω)).real (sk k))
          (P.restrict (η ⁻¹' A)) := by
        intro k
        exact (measurable_const.mul ((hreal_meas k).comp hη.measurable)).aestronglyMeasurable
      have hnorm_terms : ∑' k : ↥R → ℕ, ∫⁻ ω : Ω,
          ‖Fk k * (poissonKernel S (η ω)).real (sk k)‖ₑ ∂(P.restrict (η ⁻¹' A)) ≠ ∞ := by
        rw [← lintegral_tsum (μ := P.restrict (η ⁻¹' A))
          (f := fun k ω => ‖Fk k * (poissonKernel S (η ω)).real (sk k)‖ₑ)
          (fun k => (measurable_const.mul ((hreal_meas k).comp hη.measurable)).enorm.aemeasurable)]
        refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
        calc ∫⁻ ω : Ω, ∑' k : ↥R → ℕ,
              ‖Fk k * (poissonKernel S (η ω)).real (sk k)‖ₑ ∂(P.restrict (η ⁻¹' A))
            ≤ ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂(P.restrict (η ⁻¹' A)) := by
              refine lintegral_mono fun ω => ?_
              exact tsum_enorm_mul_measureReal_le_one hsk_meas hsk_disj hFk_nn hFk_le
          _ = P (η ⁻¹' A) := by simp
          _ ≤ 1 := by
              calc P (η ⁻¹' A) ≤ P Set.univ := measure_mono (Set.subset_univ _)
                _ = 1 := measure_univ
      rw [integral_tsum hmeas_terms hnorm_terms]
      apply tsum_congr
      intro k
      have hconst : ∫ ω in η ⁻¹' A, Fk k * (poissonKernel S (η ω)).real (sk k) ∂P =
          Fk k * ∫ ω in η ⁻¹' A, (poissonKernel S (η ω)).real (sk k) ∂P :=
        integral_const_mul (Fk k) _
      rw [hconst]
      congr 1
      rw [real_compProd_apply_prod hA (hsk_meas k)]
      exact (setIntegral_map hA (hreal_meas k).aestronglyMeasurable hη.measurable.aemeasurable).symm
    have hcount_eq : ∀ k : ↥R → ℕ,
        P.real (η ⁻¹' A ∩ Ek k) = ((P.map η) ⊗ₘ poissonKernel S).real (A ×ˢ sk k) := by
      intro k
      exact counts_real_eq_of_disjoint hξ hη hcond' D hD_meas hD_bdd hD_disj k hA
    rw [hleft, hright]
    refine tsum_congr fun k => ?_
    rw [hcount_eq k]

end Kallenberg.Internal.PointProcesses
