/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonCounterexample
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonDirac
public import Kallenberg.Internal.PointProcesses.FibreBounds
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.MarkingFiltrationChecks
public import Kallenberg.Internal.PointProcesses.PoissonKernelExistence
public import Kallenberg.Internal.PointProcesses.LocalizedPoissonProcesses
public import Kallenberg.Internal.InfinitelyDivisible.PoissonExistence

/-! # FixedSiteLaw

Construction of an extended Poisson process from a boundedly finite measure with fibre mass at most
one, using the fixed-site law and independent Poisson processes on the complement. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.PointProcesses

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
  [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]

/-- Restricting a bound measure gives the bind of the restricted measures. -/
lemma restrict_bind_eq_bind_restrict {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ : Ω → Measure S} (hξ : Measurable ξ) {A : Set S} (hA : MeasurableSet A) :
    (P.bind ξ).restrict A = P.bind (fun ω => (ξ ω).restrict A) := by
  have hξA : Measurable fun ω => (ξ ω).restrict A := (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hA).comp hξ
  ext B hB
  rw [Measure.restrict_apply hB]
  rw [Measure.bind_apply (hB.inter hA) hξ.aemeasurable]
  rw [Measure.bind_apply hB hξA.aemeasurable]
  apply lintegral_congr
  intro ω
  exact (Measure.restrict_apply hB).symm

/-- On a disjoint measurable partition, restricting a sum of restricted measures to one part
leaves only that part. -/
private lemma sum_restrict_partition_restrict {ι S : Type*} [MeasurableSpace S]
    {E : ι → Set S} (hdisj : Pairwise (Function.onFun Disjoint E))
    (hE_meas : ∀ i, MeasurableSet (E i)) (ν : ι → Measure S) (i : ι) :
    (Measure.sum (fun j => (ν j).restrict (E j))).restrict (E i) = (ν i).restrict (E i) := by
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
  rw [Measure.sum_apply _ (hB.inter (hE_meas i))]
  rw [tsum_eq_single i]
  · rw [Measure.restrict_apply (hB.inter (hE_meas i))]
    congr 1
    ext x
    simp
  · intro j hj
    rw [Measure.restrict_apply (hB.inter (hE_meas i))]
    have hempty : (B ∩ E i) ∩ E j = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact Set.disjoint_left.mp (hdisj hj) hx.2 hx.1.2
    rw [hempty]
    simp

/-- A measurable random measure whose intensity is boundedly finite is itself almost surely
boundedly finite. -/
private lemma ae_isBoundedlyFinite_of_bind_isBoundedlyFinite {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {P : Measure Ω} {ξ : Ω → Measure S} (hξ : Measurable ξ)
    (hμ : (P.bind ξ).IsBoundedlyFinite) :
    ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite := by
  have hfinite (n : ℕ) : ∀ᵐ ω ∂P, ξ ω (LocalizedSpace.seq S n) < ∞ := by
    have hmeas : Measurable (fun ω => ξ ω (LocalizedSpace.seq S n)) :=
      (Measure.measurable_coe (LocalizedSpace.measurableSet_seq n)).comp hξ
    have hint : ∫⁻ ω, ξ ω (LocalizedSpace.seq S n) ∂P ≠ ∞ := by
      rw [← Measure.bind_apply (LocalizedSpace.measurableSet_seq n) hξ.aemeasurable]
      exact (hμ.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq n)).ne
    exact ae_lt_top hmeas hint
  filter_upwards [ae_all_iff.mpr hfinite] with ω hω
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B hB hBb
  obtain ⟨n, hBsub⟩ := LocalizedSpace.exists_subset_seq hBb
  exact lt_of_le_of_lt (measure_mono hBsub) (hω n)

/-- If a measure on a product space is boundedly finite, then its set of fixed sites is countable.
-/
private lemma countable_fixedSites_of_isBoundedlyFinite {S T : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T]
    [Bornology T] [LocalizedSpace T] (μ : Measure (S × T)) (hμ : μ.IsBoundedlyFinite) :
    μ.fixedSites.Countable := by
  let _ : SigmaFinite μ := Measure.sigmaFinite_of_isBoundedlyFinite μ
  rw [fixedSites_eq_atoms_fst (μ := μ)]
  change Set.Countable {s : S | 0 < μ.fst ({s} : Set S)}
  apply Measure.countable_meas_pos_of_disjoint_iUnion
  · intro s
    exact measurableSet_singleton s
  · intro s t hst
    exact Set.disjoint_singleton.mpr hst

/-- The intensity of a product of independent coordinate laws, glued along a measurable partition,
is the sum of the coordinate intensities. -/
private lemma bind_sum_restrict_infinitePi {S T ι : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [Countable ι] {E : ι → Set (S × T)} (hE_meas : ∀ o, MeasurableSet (E o))
    (hE_disj : Pairwise (Function.onFun Disjoint E)) (hE_union : (⋃ o, E o) = Set.univ)
    {Q : ι → Measure (Measure (S × T))} [∀ o, IsProbabilityMeasure (Q o)]
    {μ : Measure (S × T)}
    (hmean : ∀ (o : ι) (B : Set (S × T)), MeasurableSet B →
      ∫⁻ x : Measure (S × T), x (B ∩ E o) ∂(Q o) = μ (B ∩ E o)) :
    (Measure.infinitePi Q).bind
      (fun ω : ι → Measure (S × T) => Measure.sum (fun o => (ω o).restrict (E o))) = μ := by
  classical
  let P := Measure.infinitePi Q
  let ξ : (ι → Measure (S × T)) → Measure (S × T) :=
    fun ω => Measure.sum (fun o => (ω o).restrict (E o))
  have hξ_meas : Measurable ξ := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    dsimp [ξ]
    simp_rw [Measure.sum_apply _ hB]
    apply Measurable.tsum
    intro o
    have heq : (fun ω : ι → Measure (S × T) => ((ω o).restrict (E o)) B) =
        fun ω => (ω o) (B ∩ E o) := by
      funext ω
      exact Measure.restrict_apply hB
    rw [heq]
    exact (Measure.measurable_coe (hB.inter (hE_meas o))).comp (measurable_pi_apply o)
  ext B hB
  rw [Measure.bind_apply hB hξ_meas.aemeasurable]
  calc
    ∫⁻ ω, ξ ω B ∂P = ∫⁻ ω, ∑' o, (ω o) (B ∩ E o) ∂P := by
      apply lintegral_congr
      intro ω
      dsimp [ξ]
      rw [Measure.sum_apply _ hB]
      congr 1 with o
      exact Measure.restrict_apply hB
    _ = ∑' o, ∫⁻ ω, (ω o) (B ∩ E o) ∂P := by
      apply lintegral_tsum
      intro o
      exact ((Measure.measurable_coe (hB.inter (hE_meas o))).comp (measurable_pi_apply o)).aemeasurable
    _ = ∑' o, ∫⁻ x : Measure (S × T), x (B ∩ E o) ∂(Q o) := by
      apply tsum_congr
      intro o
      have hmap : P.map (fun ω : ι → Measure (S × T) => ω o) = Q o :=
        Measure.infinitePi_map_eval Q o
      calc
        ∫⁻ ω, (ω o) (B ∩ E o) ∂P =
            ∫⁻ x, x (B ∩ E o) ∂(P.map (fun ω : ι → Measure (S × T) => ω o)) := by
          rw [lintegral_map (Measure.measurable_coe (hB.inter (hE_meas o)))
            (measurable_pi_apply o)]
        _ = ∫⁻ x, x (B ∩ E o) ∂(Q o) := by rw [hmap]
    _ = ∑' o, μ (B ∩ E o) := by
      apply tsum_congr
      intro o
      exact hmean o B hB
    _ = μ B := by
      have hdisj : Pairwise (Function.onFun Disjoint fun o => B ∩ E o) := by
        intro o q hoq
        exact (hE_disj hoq).mono Set.inter_subset_right Set.inter_subset_right
      have hunion : (⋃ o, B ∩ E o) = B := by
        rw [← Set.inter_iUnion, hE_union, Set.inter_univ]
      rw [← measure_iUnion hdisj (fun o => hB.inter (hE_meas o)), hunion]

/-- The law of one possible point at a fixed site with total intensity at most one is a
probability measure. -/
private lemma isProbabilityMeasure_fixedSiteLaw {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] {μ : Measure (S × T)} {s : S}
    (hps : μ ({s} ×ˢ Set.univ) ≤ 1) :
    IsProbabilityMeasure
      ((1 - μ ({s} ×ˢ Set.univ)) • Measure.dirac (0 : Measure (S × T)) +
        (μ.restrict ({s} ×ˢ Set.univ)).map (fun x : S × T => Measure.dirac x)) := by
  constructor
  simp only [Measure.add_apply, Measure.smul_apply, Measure.map_apply Measure.measurable_dirac
    MeasurableSet.univ, Set.preimage_univ, measure_univ, smul_eq_mul, Measure.restrict_apply
    MeasurableSet.univ, Set.univ_inter, mul_one]
  exact tsub_add_cancel_of_le hps

/-- Under the fixed-site law, the intensity on every measurable set is the restriction of
`μ`. -/
private lemma lintegral_apply_fixedSiteLaw {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {μ : Measure (S × T)} (s : S) {C : Set (S × T)} (hC : MeasurableSet C) :
    ∫⁻ x : Measure (S × T), x C ∂
        ((1 - μ ({s} ×ˢ Set.univ)) • Measure.dirac (0 : Measure (S × T)) +
          (μ.restrict ({s} ×ˢ Set.univ)).map (fun y : S × T => Measure.dirac y)) =
      μ (C ∩ ({s} ×ˢ Set.univ)) := by
  rw [lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac' (0 : Measure (S × T)) (Measure.measurable_coe hC)]
  simp
  rw [lintegral_map (Measure.measurable_coe hC) Measure.measurable_dirac]
  simp_rw [Measure.dirac_apply' _ hC]
  change (∫⁻ a in ({s} ×ˢ Set.univ : Set (S × T)),
    C.indicator (fun _ => (1 : ℝ≥0∞)) a ∂μ) = μ (C ∩ ({s} ×ˢ Set.univ))
  rw [setLIntegral_indicator hC (fun _ => (1 : ℝ≥0∞)), setLIntegral_one]

/-- Under the Poisson kernel of a boundedly finite measure, the identity has the expected
intensity on every measurable set. -/
private lemma lintegral_apply_poissonKernel {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [Bornology (S × T)] [LocalizedSpace (S × T)] {ν : Measure (S × T)}
    (hν : ν.IsBoundedlyFinite) {C : Set (S × T)} (hC : MeasurableSet C) :
    ∫⁻ x : Measure (S × T), x C ∂(poissonKernel (S × T) ν) = ν C := by
  have hPK := (isPoissonKernel_poissonKernel (S := S × T)).1
  let _ : IsProbabilityMeasure (poissonKernel (S × T) ν) :=
    hPK.isMarkovKernel.isProbabilityMeasure ν
  exact lintegral_apply_of_isPoissonProcess (hPK.isPoissonProcess ν hν) hC

/-- Splitting an extended nonnegative series over `Option` into the `none` term and the `some`
terms. -/
lemma ennreal_tsum_option {ι : Type*} (f : Option ι → ℝ≥0∞) :
    ∑' o : Option ι, f o = f none + ∑' i : ι, f (some i) := by
  classical
  rw [ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  let e : ι ≃ {o : Option ι // o ≠ none} :=
    { toFun := fun i => ⟨some i, by simp⟩
      invFun := fun o =>
        match h : o.1 with
        | none => (o.2 h).elim
        | some i => i
      left_inv := fun i => rfl
      right_inv := fun o => by
        rcases o with ⟨o, ho⟩
        cases o with
        | none => exact (ho rfl).elim
        | some i => rfl }
  trans (∑' o : Option ι, (({o : Option ι | o ≠ none} : Set (Option ι)).indicator f o))
  · apply tsum_congr
    intro o
    by_cases h : o = none
    · subst h
      simp
    · simp [h, Set.indicator]
  · trans (∑' o : ({o : Option ι | o ≠ none} : Set (Option ι)), f o)
    · rw [← tsum_subtype ({o : Option ι | o ≠ none} : Set (Option ι)) f]
    · trans (∑' o : {o : Option ι // o ≠ none}, f o.1)
      · rfl
      · exact (Equiv.tsum_eq e (fun o : {o : Option ι // o ≠ none} => f o.1)).symm

/-- Splitting a sum of measures indexed by `Option`. -/
lemma measure_sum_option_eq {ι S : Type*} [MeasurableSpace S]
    (f : Option ι → Measure S) :
    Measure.sum f = f none + Measure.sum (fun i => f (some i)) := by
  ext B hB
  rw [Measure.sum_apply _ hB, Measure.add_apply, Measure.sum_apply _ hB]
  exact ennreal_tsum_option (fun o => f o B)

/-- Restricting a point measure to a measurable set gives a point measure. -/
private lemma isPointMeasure_restrict {S : Type*} [MeasurableSpace S] [Bornology S]
    {ν : Measure S} (hν : ν.IsPointMeasure) {A : Set S} (hA : MeasurableSet A) :
    (ν.restrict A).IsPointMeasure := by
  intro B hB hBb
  obtain ⟨n, hn⟩ := hν (B ∩ A) (hB.inter hA) (hBb.subset Set.inter_subset_left)
  exact ⟨n, by rw [Measure.restrict_apply hB, hn]⟩

/-- A countable sum of zero-or-one measures whose mass is finite on bounded sets is a point
measure. -/
private lemma isPointMeasure_sum_of_zero_one {ι S : Type*} [MeasurableSpace S] [Bornology S]
    {ν : ι → Measure S}
    (h01 : ∀ (i : ι) (B : Set S), MeasurableSet B → Bornology.IsBounded B →
      ν i B = 0 ∨ ν i B = 1)
    (hbf : (Measure.sum ν).IsBoundedlyFinite) :
    (Measure.sum ν).IsPointMeasure := by
  classical
  have _ : (Measure.sum ν).IsBoundedlyFinite := hbf
  intro B hB hBb
  let a : ι → ℝ≥0∞ := fun i => ν i B
  have ha01 : ∀ i, a i = 0 ∨ a i = 1 := fun i => h01 i B hB hBb
  have hlt : ∑' i, a i < ∞ := by
    have hEq : ∑' i, a i = (Measure.sum ν) B := by
      rw [Measure.sum_apply _ hB]
    rw [hEq]
    exact hbf.measure_lt_top_of_isBounded hBb
  obtain ⟨n, hn⟩ := exists_natCast_eq_tsum_of_zero_or_one ha01 hlt.ne
  refine ⟨n, ?_⟩
  rw [Measure.sum_apply _ hB]
  exact hn

/-- A value that is both an extended natural number and at most one is zero or one. -/
private lemma eq_zero_or_one_of_exists_enat_le_one {a : ℝ≥0∞}
    (h : ∃ n : ℕ∞, a = (n : ℝ≥0∞)) (ha : a ≤ 1) : a = 0 ∨ a = 1 := by
  obtain ⟨n, rfl⟩ := h
  have htop : n ≠ ⊤ := by
    intro htop
    subst htop
    simp at ha
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hm] at ha ⊢
  have hm1 : m ≤ 1 := by exact_mod_cast ha
  have hm01 : m = 0 ∨ m = 1 := by omega
  rcases hm01 with rfl | rfl <;> simp

/-- The sum of restricted coordinate measures is measurable. -/
private lemma measurable_sum_restrict_measure {ι S : Type*} [Countable ι] [MeasurableSpace S]
    {E : ι → Set S} (hE : ∀ o, MeasurableSet (E o)) :
    Measurable (fun ω : ι → Measure S => Measure.sum (fun o => (ω o).restrict (E o))) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp_rw [Measure.sum_apply _ hB]
  apply Measurable.tsum
  intro o
  have heq : (fun ω : ι → Measure S => ((ω o).restrict (E o)) B) =
      fun ω => (ω o) (B ∩ E o) := by
    funext ω
    exact Measure.restrict_apply hB
  rw [heq]
  exact (Measure.measurable_coe (hB.inter (hE o))).comp (measurable_pi_apply o)

/-- Under the fixed-site law, the coordinate is almost surely a point measure. -/
private lemma ae_fixedSiteLaw_isPointMeasure {S T : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T]
    [StandardBorelSpace T] [Bornology T] [LocalizedSpace T] {μ : Measure (S × T)} (s : S) :
    ∀ᵐ x ∂((1 - μ ({s} ×ˢ Set.univ)) • Measure.dirac (0 : Measure (S × T)) +
      (μ.restrict ({s} ×ˢ Set.univ)).map (fun y : S × T => Measure.dirac y)),
      x.IsPointMeasure := by
  have hset : MeasurableSet {x : Measure (S × T) | x.IsPointMeasure} :=
    measurableSet_isPointMeasure (S := S × T)
  rw [ae_add_measure_iff]
  constructor
  · exact Measure.ae_smul_measure (by
      rw [ae_dirac_iff hset]
      exact isPointMeasure_zero_measure) _
  · rw [ae_map_iff Measure.measurable_dirac.aemeasurable hset]
    exact Filter.Eventually.of_forall fun y => dirac_isPointMeasure y

/-- Under the fixed-site law, every measurable set has coordinate mass at most one. -/
private lemma ae_fixedSiteLaw_apply_le_one {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] {μ : Measure (S × T)} (s : S) {C : Set (S × T)}
    (hC : MeasurableSet C) :
    ∀ᵐ x ∂((1 - μ ({s} ×ˢ Set.univ)) • Measure.dirac (0 : Measure (S × T)) +
      (μ.restrict ({s} ×ˢ Set.univ)).map (fun y : S × T => Measure.dirac y)),
      x C ≤ 1 := by
  have hset : MeasurableSet {x : Measure (S × T) | x C ≤ 1} :=
    measurableSet_le (Measure.measurable_coe hC) measurable_const
  rw [ae_add_measure_iff]
  constructor
  · exact Measure.ae_smul_measure (by
      rw [ae_dirac_iff hset]
      simp only [Measure.coe_zero, Pi.zero_apply]
      exact zero_le_one) _
  · rw [ae_map_iff Measure.measurable_dirac.aemeasurable hset]
    refine Filter.Eventually.of_forall fun y => ?_
    rw [Measure.dirac_apply' y hC]
    by_cases hy : y ∈ C <;> simp [hy]

/-- Restricting a boundedly finite measure preserves bounded finiteness. -/
private lemma isBoundedlyFinite_restrict {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {μ : Measure S} (hμ : μ.IsBoundedlyFinite) (A : Set S) :
    (μ.restrict A).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B hB hBb
  rw [Measure.restrict_apply hB]
  exact lt_of_le_of_lt (measure_mono Set.inter_subset_left)
    (hμ.measure_lt_top_of_isBounded hBb)

variable {S : Type u} {T : Type v} [MeasurableSpace S] [StandardBorelSpace S] [Bornology S]
  [LocalizedSpace S] [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]

/-- Step for `exists_isExtendedPoissonProcess_iff`: every measure on `S × T` that is finite on
bounded sets and has mass at most one on each fibre is the intensity of an extended Poisson process.
-/
theorem exists_isExtendedPoissonProcess_of_isBoundedlyFinite_and_fibre_le_one
    {μ : Measure (S × T)} (hμbf : μ.IsBoundedlyFinite)
    (hμfib : ∀ s : S, μ ({s} ×ˢ Set.univ) ≤ 1) :
    ∃ (Ω : Type (max u v)) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ξ : Ω → Measure (S × T)), IsProbabilityMeasure P ∧
        IsExtendedPoissonProcess ξ P ∧ P.bind ξ = μ := by
  classical
  let D := μ.fixedSites
  have hDcount : D.Countable := countable_fixedSites_of_isBoundedlyFinite μ hμbf
  let _ : Countable D := hDcount.to_subtype
  have hDmeas : MeasurableSet D := hDcount.measurableSet
  let E : Option D → Set (S × T) := fun o =>
    ((o.elim Dᶜ (fun s => {s.1})) ×ˢ Set.univ)
  have hE_meas (o : Option D) : MeasurableSet (E o) := by
    cases o with
    | none => exact hDmeas.compl.prod MeasurableSet.univ
    | some s => exact (measurableSet_singleton s.1).prod MeasurableSet.univ
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro o q hoq
    cases o with
    | none =>
      cases q with
      | none => exact (hoq rfl).elim
      | some s =>
        rw [Function.onFun, Set.disjoint_left]
        rintro ⟨x, t⟩ hx hxs
        have hxD : x ∈ Dᶜ := hx.1
        have hxs' : x = s.1 := by simpa [E] using hxs.1
        exact hxD (hxs'.symm ▸ s.2)
    | some s =>
      cases q with
      | none =>
        rw [Function.onFun, Set.disjoint_left]
        rintro ⟨x, t⟩ hxs hx
        have hxD : x ∈ Dᶜ := hx.1
        have hxs' : x = s.1 := by simpa [E] using hxs.1
        exact hxD (hxs'.symm ▸ s.2)
      | some q =>
        rw [Function.onFun, Set.disjoint_left]
        rintro ⟨x, t⟩ hxs hxq
        have hxs' : x = s.1 := by simpa [E] using hxs.1
        have hxq' : x = q.1 := by simpa [E] using hxq.1
        apply hoq
        have hs : s = q := Subtype.ext (hxs'.symm.trans hxq')
        rw [hs]
  have hE_union : (⋃ o : Option D, E o) = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro ⟨x, t⟩
    by_cases hx : x ∈ D
    · apply Set.mem_iUnion.mpr
      refine ⟨some ⟨x, hx⟩, ?_⟩
      simp [E]
    · apply Set.mem_iUnion.mpr
      refine ⟨none, ?_⟩
      simp [E, hx]
  let ν : Measure (S × T) := μ.restrict (E none)
  have hνbf : ν.IsBoundedlyFinite := isBoundedlyFinite_restrict hμbf (E none)
  let _ : ν.IsBoundedlyFinite := hνbf
  let p : Option D → ℝ≥0∞ := fun o => μ (E o)
  let Q : Option D → Measure (Measure (S × T)) := fun o =>
    match o with
    | none => poissonKernel (S × T) ν
    | some s => (1 - p (some s)) • Measure.dirac (0 : Measure (S × T)) +
        (μ.restrict (E (some s))).map (fun y : S × T => Measure.dirac y)
  have hQprob (o : Option D) : IsProbabilityMeasure (Q o) := by
    cases o with
    | none =>
      exact (isPoissonKernel_poissonKernel (S := S × T)).1.isMarkovKernel.isProbabilityMeasure ν
    | some s =>
      have h := isProbabilityMeasure_fixedSiteLaw (S := S) (T := T) (μ := μ) (s := s.1)
        (hμfib s.1)
      simpa [Q, p, E] using h
  let _ : ∀ o, IsProbabilityMeasure (Q o) := hQprob
  let _ : IsProbabilityMeasure (Q none) := hQprob none
  let P : Measure (Option D → Measure (S × T)) := Measure.infinitePi Q
  let ξ : (Option D → Measure (S × T)) → Measure (S × T) :=
    fun ω => Measure.sum (fun o => (ω o).restrict (E o))
  have hξ_meas : Measurable ξ := measurable_sum_restrict_measure hE_meas
  have hQmean : ∀ (o : Option D) (B : Set (S × T)), MeasurableSet B →
      ∫⁻ x : Measure (S × T), x (B ∩ E o) ∂(Q o) = μ (B ∩ E o) := by
    intro o B hB
    cases o with
    | none =>
      have h := lintegral_apply_poissonKernel (ν := ν) hνbf (hB.inter (hE_meas none))
      dsimp [Q]
      rw [h]
      rw [Measure.restrict_apply (hB.inter (hE_meas none))]
      congr 1
      ext z
      simp
    | some s =>
      have h := lintegral_apply_fixedSiteLaw (μ := μ) s.1 (C := B ∩ E (some s))
        (hB.inter (hE_meas (some s)))
      simpa [Q, p, E, Set.inter_assoc] using h
  have hbind : P.bind ξ = μ :=
    bind_sum_restrict_infinitePi hE_meas hE_disj hE_union hQmean
  have hξ_bf : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite := by
    apply ae_isBoundedlyFinite_of_bind_isBoundedlyFinite hξ_meas
    exact hbind.symm ▸ hμbf
  have hcoord_ae (o : Option D) {q : Measure (S × T) → Prop}
      (hq : ∀ᵐ x ∂(Q o), q x) : ∀ᵐ ω ∂P, q (ω o) := by
    have hmap : P.map (fun ω : Option D → Measure (S × T) => ω o) = Q o :=
      Measure.infinitePi_map_eval Q o
    rw [← hmap] at hq
    exact ae_of_ae_map (measurable_pi_apply o).aemeasurable hq
  have hξ_restrict_eq (o : Option D) :
      (fun ω : Option D → Measure (S × T) => (ξ ω).restrict (E o)) =
        fun ω => (ω o).restrict (E o) := by
    funext ω
    dsimp [ξ]
    exact sum_restrict_partition_restrict hE_disj hE_meas (fun q => ω q) o
  have hξ_decomp (ω : Option D → Measure (S × T)) :
      ξ ω = (ω none).restrict (E none) +
        Measure.sum (fun s : D => (ω (some s)).restrict (E (some s))) := by
    dsimp [ξ]
    exact measure_sum_option_eq (fun o : Option D => (ω o).restrict (E o))
  have hQnone_I : IsPoissonProcess (fun x : Measure (S × T) => x) ν (Q none) := by
    dsimp [Q]
    exact (isPoissonKernel_poissonKernel (S := S × T)).1.isPoissonProcess ν hνbf
  have hQnone_rest_I : IsPoissonProcess (fun x : Measure (S × T) => x.restrict (E none))
      ν (Q none) := by
    have h0 := isPoissonProcess_restrict hQnone_I (hE_meas none)
    have hself : ν.restrict (E none) = ν := by
      dsimp [ν]
      rw [Measure.restrict_restrict (hE_meas none), Set.inter_self]
    simpa [hself] using h0
  have hQnone_le : ∀ᵐ x ∂(Q none), ∀ s : S, ((x.restrict (E none)) ({s} ×ˢ Set.univ)) ≤ 1 := by
    apply ae_forall_fibre_le_one hQnone_rest_I
    intro s
    by_cases hs : s ∈ D
    · have hempty : ({s} ×ˢ Set.univ : Set (S × T)) ∩ E none = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hz1 : z ∈ ({s} ×ˢ Set.univ : Set (S × T)) := hz.1
        have hz2 : z ∈ E none := hz.2
        have hzs : z.1 = s := (Set.mem_prod.mp hz1).1
        have hzD : z.1 ∈ Dᶜ := (Set.mem_prod.mp hz2).1
        exact hzD (by simpa [D, hzs] using hs)
      have hfib : MeasurableSet ({s} ×ˢ Set.univ : Set (S × T)) :=
        (measurableSet_singleton s).prod MeasurableSet.univ
      rw [Measure.restrict_apply hfib]
      change μ (({s} ×ˢ Set.univ) ∩ E none) = 0
      rw [hempty, measure_empty]
    · have hμzero : μ ({s} ×ˢ Set.univ) = 0 := by
        have hle : ¬ 0 < μ ({s} ×ˢ Set.univ) := by
          simpa [D, Measure.fixedSites] using hs
        exact le_antisymm (not_lt.mp hle) bot_le
      have hfib : MeasurableSet ({s} ×ˢ Set.univ : Set (S × T)) :=
        (measurableSet_singleton s).prod MeasurableSet.univ
      rw [Measure.restrict_apply hfib]
      change μ (({s} ×ˢ Set.univ) ∩ E none) = 0
      exact le_antisymm (by
        calc μ (({s} ×ˢ Set.univ) ∩ E none) ≤ μ ({s} ×ˢ Set.univ) :=
              measure_mono Set.inter_subset_left
          _ = 0 := hμzero) bot_le
  have hnone_le_P : ∀ᵐ ω ∂P, ∀ s : S, ((ω none).restrict (E none)) ({s} ×ˢ Set.univ) ≤ 1 :=
    hcoord_ae none hQnone_le
  have hQnone_pt : ∀ᵐ x ∂(Q none), x.IsPointMeasure :=
    (isPointProcess_of_isPoissonProcess hQnone_I).ae_isPointMeasure
  have hnone_pt_P : ∀ᵐ ω ∂P, ((ω none).restrict (E none)).IsPointMeasure := by
    exact hcoord_ae none (q := fun x => (x.restrict (E none)).IsPointMeasure) (by
      filter_upwards [hQnone_pt] with x hx
      exact isPointMeasure_restrict hx (hE_meas none))
  have hsite_pt_P (s : D) : ∀ᵐ ω ∂P, (ω (some s)).IsPointMeasure := by
    apply hcoord_ae (some s)
    simpa [Q, p, E] using ae_fixedSiteLaw_isPointMeasure (S := S) (T := T) (μ := μ) s.1
  have hsite_le_P (s : D) : ∀ᵐ ω ∂P, (ω (some s)) (E (some s)) ≤ 1 := by
    exact hcoord_ae (some s) (q := fun x => x (E (some s)) ≤ 1) (by
      have h := ae_fixedSiteLaw_apply_le_one (S := S) (T := T) (μ := μ) s.1
        (hE_meas (some s))
      simpa [Q, p, E] using h)
  have hsite_all_pt : ∀ᵐ ω ∂P, ∀ s : D, (ω (some s)).IsPointMeasure :=
    ae_all_iff.mpr hsite_pt_P
  have hsite_all_le : ∀ᵐ ω ∂P, ∀ s : D, (ω (some s)) (E (some s)) ≤ 1 :=
    ae_all_iff.mpr hsite_le_P
  have hξ_le_one : ∀ᵐ ω ∂P, ∀ s : S, ξ ω ({s} ×ˢ Set.univ) ≤ 1 := by
    filter_upwards [hnone_le_P, hsite_all_le] with ω hnone hsite
    intro s
    have hfib : MeasurableSet ({s} ×ˢ Set.univ : Set (S × T)) :=
      (measurableSet_singleton s).prod MeasurableSet.univ
    by_cases hs : s ∈ D
    · have hset_eq : ({s} ×ˢ Set.univ : Set (S × T)) = E (some ⟨s, hs⟩) := by simp [E]
      calc
        ξ ω ({s} ×ˢ Set.univ) = ((ξ ω).restrict (E (some ⟨s, hs⟩))) ({s} ×ˢ Set.univ) := by
          rw [Measure.restrict_apply hfib, hset_eq, Set.inter_self]
        _ = ((ω (some ⟨s, hs⟩)).restrict (E (some ⟨s, hs⟩))) ({s} ×ˢ Set.univ) := by
          rw [congrFun (hξ_restrict_eq (some ⟨s, hs⟩)) ω]
        _ = (ω (some ⟨s, hs⟩)) (E (some ⟨s, hs⟩)) := by
          rw [Measure.restrict_apply hfib, hset_eq, Set.inter_self]
        _ ≤ 1 := hsite ⟨s, hs⟩
    · have hsubset : ({s} ×ˢ Set.univ : Set (S × T)) ⊆ E none := by
        intro z hz
        rcases hz with ⟨hz1, _⟩
        have hzs : z.1 = s := by simpa using hz1
        exact ⟨by simpa [D, hzs] using hs, trivial⟩
      calc
        ξ ω ({s} ×ˢ Set.univ) = ((ξ ω).restrict (E none)) ({s} ×ˢ Set.univ) := by
          rw [Measure.restrict_apply hfib, Set.inter_eq_left.mpr hsubset]
        _ = ((ω none).restrict (E none)) ({s} ×ˢ Set.univ) := by
          rw [congrFun (hξ_restrict_eq none) ω]
        _ ≤ 1 := hnone s
  have hξ_point : ∀ᵐ ω ∂P, (ξ ω).IsPointMeasure := by
    filter_upwards [hξ_bf, hnone_pt_P, hsite_all_pt, hsite_all_le] with ω hbf hnone hpt hle
    have hsite_bf : (Measure.sum (fun s : D => (ω (some s)).restrict (E (some s)))).IsBoundedlyFinite := by
      rw [Measure.isBoundedlyFinite_iff_measurable]
      intro B hB hBb
      have hleB : (Measure.sum (fun s : D => (ω (some s)).restrict (E (some s)))) B ≤ ξ ω B := by
        rw [hξ_decomp ω, Measure.add_apply]
        exact le_add_left le_rfl
      exact lt_of_le_of_lt hleB (hbf.measure_lt_top_of_isBounded hBb)
    have hsite_pt : (Measure.sum (fun s : D => (ω (some s)).restrict (E (some s)))).IsPointMeasure := by
      apply isPointMeasure_sum_of_zero_one
        (ν := fun s : D => (ω (some s)).restrict (E (some s)))
      · intro s B hB hBb
        have hBsub : MeasurableSet (B ∩ E (some s)) := hB.inter (hE_meas (some s))
        have hBb' : Bornology.IsBounded (B ∩ E (some s)) := hBb.subset Set.inter_subset_left
        obtain ⟨n, hn⟩ := hpt s (B ∩ E (some s)) hBsub hBb'
        have hval : ((ω (some s)).restrict (E (some s))) B = (n : ℝ≥0∞) := by
          rw [Measure.restrict_apply hB]
          exact hn
        have hval_le : ((ω (some s)).restrict (E (some s))) B ≤ 1 := by
          rw [Measure.restrict_apply hB]
          exact (measure_mono Set.inter_subset_right).trans (hle s)
        exact eq_zero_or_one_of_exists_enat_le_one ⟨n, hval⟩ hval_le
      · exact hsite_bf
    rw [hξ_decomp ω]
    exact isPointMeasure_add_measure hnone hsite_pt
  have hmarked : IsMarkedPointProcess ξ P :=
    { measurable := hξ_meas
      ae_isBoundedlyFinite := hξ_bf
      ae_isPointMeasure := hξ_point
      ae_le_one := hξ_le_one }
  have hmp_none : MeasurePreserving (fun ω : Option D → Measure (S × T) => ω none) P (Q none) :=
    ⟨measurable_pi_apply none, Measure.infinitePi_map_eval Q none⟩
  have hcompl_P : IsPoissonProcess (fun ω => (ξ ω).restrict (E none)) ν P := by
    have hcomp := Kallenberg.Internal.InfinitelyDivisible.IsPoissonProcess.comp_measurePreserving hmp_none hQnone_rest_I
    have hfun : (fun ω : Option D → Measure (S × T) => (ξ ω).restrict (E none)) =
        fun ω => (ω none).restrict (E none) := hξ_restrict_eq none
    rw [hfun]
    exact hcomp
  have hcoord_indep : iIndepFun
      (fun (o : Option D) (ω : Option D → Measure (S × T)) => ω o) P := by
    dsimp [P]
    exact iIndepFun_infinitePi (P := Q)
      (X := fun _ (x : Measure (S × T)) => x) (fun _ => measurable_id)
  have hparts_indep : iIndepFun
      (fun (o : Option D) (ω : Option D → Measure (S × T)) => (ω o).restrict (E o)) P :=
    hcoord_indep.comp (fun o (x : Measure (S × T)) => x.restrict (E o))
      (fun o => Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hE_meas o))
  have hparts_ξ : iIndepFun
      (fun (o : Option D) (ω : Option D → Measure (S × T)) => (ξ ω).restrict (E o)) P := by
    refine iIndepFun.congr (f := fun (o : Option D) (ω : Option D → Measure (S × T)) =>
      (ω o).restrict (E o)) ?_ hparts_indep
    intro o
    filter_upwards with ω
    exact (congrFun (hξ_restrict_eq o) ω).symm
  have hExt : IsExtendedPoissonProcess ξ P := by
    refine ⟨hmarked, ?_, ?_⟩
    · rw [hbind]
      simpa [D, E, ν] using hcompl_P
    · rw [hbind]
      simpa [D, E] using hparts_ξ
  refine ⟨Option D → Measure (S × T), inferInstance, P, ξ, inferInstance, hExt, hbind⟩

end Kallenberg.Internal.PointProcesses
