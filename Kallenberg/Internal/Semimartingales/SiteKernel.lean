/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.Semimartingales.AtomLevels
public import Kallenberg.PointProcesses.DefinitionChecks
public import Kallenberg.PointProcesses.MarkedPoisson
public import Kallenberg.PointProcesses.IndependentIncrements
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.IdentDistribExtendedPoisson
-- `import all` for the private `identDistrib_of_zero_one_randomMeasure`
import all Kallenberg.Internal.PointProcesses.IdentDistribExtendedPoisson
public import Kallenberg.Internal.PointProcesses.TransformKernelConstruction
-- `import all` for the private `measurable_infinitePi_kernel`
import all Kallenberg.Internal.PointProcesses.TransformKernelConstruction
import Kallenberg.Measure.Localized
import Kallenberg.Internal.RandomWalk.Walks
import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Auxiliary results: Extended Poisson law as a kernel

The law of the extended Poisson process with a given intensity, as a probability kernel in the
intensity.

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialConstruction`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales.SiteKernel

variable {d : ℕ}
local notation "𝐄" => EuclideanSpace ℝ (Fin d)
local notation "𝐉" => ℝ≥0 × JumpVector 𝐄

/-! ### The partition of the space by the sites of a measure -/

/-- The fibre over the `n`-th site of `μ`, for `o = some n`, and the complement of all these fibres,
for `o = none`. -/
private def piece (μ : Measure 𝐉) (o : Option ℕ) : Set 𝐉 :=
  o.elim {p | ∀ n, AtomLevels.site d n μ ≠ (p.1 : WithTop ℝ≥0)} fun n ↦ {p | AtomLevels.site d n μ = (p.1 : WithTop ℝ≥0)}

private lemma measurableSet_graph (o : Option ℕ) : MeasurableSet {q : Measure 𝐉 × 𝐉 | q.2 ∈ piece q.1 o} := by
  have h (n : ℕ) : MeasurableSet {q : Measure 𝐉 × 𝐉 | AtomLevels.site d n q.1 = (q.2.1 : WithTop ℝ≥0)} :=
    measurableSet_eq_fun ((AtomLevels.borel n).comp measurable_fst)
      (WithTop.measurable_coe.comp (measurable_fst.comp measurable_snd))
  cases o with
  | none =>
    have e : {q : Measure 𝐉 × 𝐉 | q.2 ∈ piece q.1 none} =
        ⋂ n, {q : Measure 𝐉 × 𝐉 | AtomLevels.site d n q.1 = (q.2.1 : WithTop ℝ≥0)}ᶜ := by
      ext q
      simp [piece]
    rw [e]
    exact MeasurableSet.iInter fun n ↦ (h n).compl
  | some n => exact h n

private lemma measurableSet_piece (μ : Measure 𝐉) (o : Option ℕ) : MeasurableSet (piece μ o) :=
  measurable_prodMk_left (measurableSet_graph o)

/-- The restriction of `μ` to a piece, for a measure that is finite on bounded sets; it is `0` for
the other measures. -/
private noncomputable def part (μ : Measure 𝐉) (o : Option ℕ) : Measure 𝐉 :=
  (μ.boundedlyFiniteVersion : Measure 𝐉).restrict (piece μ o)

private lemma part_eq {μ : Measure 𝐉} (hb : μ.IsBoundedlyFinite) (o : Option ℕ) : part μ o = μ.restrict (piece μ o) := by
  rw [part, Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hb]

private lemma measurable_part (o : Option ℕ) : Measurable fun μ : Measure 𝐉 ↦ part μ o := by
  let κ : Kernel (Measure 𝐉) 𝐉 := ⟨fun μ ↦ (μ.boundedlyFiniteVersion : Measure 𝐉),
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp Internal.VagueConvergence.measurable_boundedlyFiniteVersion⟩
  have hκ : IsSFiniteKernel κ := Kernel.isSFiniteKernel_of_isBoundedlyFinite κ fun μ ↦ μ.boundedlyFiniteVersion.2
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have hs : MeasurableSet {q : Measure 𝐉 × 𝐉 | q.2 ∈ B ∩ piece q.1 o} :=
    (measurable_snd hB).inter (measurableSet_graph o)
  have h := Kernel.measurable_kernel_prodMk_left (κ := κ) hs
  have e : (fun μ : Measure 𝐉 ↦ part μ o B) =
      fun μ ↦ κ μ (Prod.mk μ ⁻¹' {q : Measure 𝐉 × 𝐉 | q.2 ∈ B ∩ piece q.1 o}) :=
    funext fun μ ↦ Measure.restrict_apply hB
  rw [e]
  exact h

/-! ### Admissible intensities -/

/-- The countable form of the hypotheses on the intensity. -/
private def valid (μ : Measure 𝐉) : Prop :=
  μ.IsBoundedlyFinite ∧ μ ({0} ×ˢ Set.univ) = 0 ∧ ∀ n, part μ (some n) Set.univ ≤ 1

private lemma measurableSet_valid : MeasurableSet {μ : Measure 𝐉 | valid μ} := by
  have h1 : MeasurableSet {μ : Measure 𝐉 | μ.IsBoundedlyFinite} := BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
  have h2 : MeasurableSet {μ : Measure 𝐉 | μ ({0} ×ˢ Set.univ) = 0} :=
    Measure.measurable_coe ((measurableSet_singleton _).prod MeasurableSet.univ) (measurableSet_singleton 0)
  have h3 : MeasurableSet {μ : Measure 𝐉 | ∀ n, part μ (some n) Set.univ ≤ 1} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun n ↦
      measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_part (some n))) measurable_const
  exact h1.inter (h2.inter h3)

private lemma piece_some_of_eq {μ : Measure 𝐉} {n : ℕ} {t : ℝ≥0} (h : AtomLevels.site d n μ = t) :
    piece μ (some n) = {t} ×ˢ Set.univ := by
  ext p
  simp only [piece, Option.elim, Set.mem_ofPred_eq, h, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
  exact WithTop.coe_inj.trans eq_comm

private lemma piece_some_of_top {μ : Measure 𝐉} {n : ℕ} (h : AtomLevels.site d n μ = ⊤) : piece μ (some n) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
  exact WithTop.top_ne_coe (h.symm.trans hp)

private lemma mem_fixedSites_iff {μ : Measure 𝐉} (hb : μ.IsBoundedlyFinite) (hz : μ ({0} ×ˢ Set.univ) = 0) (t : ℝ≥0) :
    t ∈ μ.fixedSites ↔ ∃ n, AtomLevels.site d n μ = t := by
  obtain ⟨h1, h2⟩ := AtomLevels.once μ hb hz t
  exact ⟨fun h ↦ (h1.1 h).exists, fun ⟨n, hn⟩ ↦ h2 n hn⟩

private lemma site_inj {μ : Measure 𝐉} (hb : μ.IsBoundedlyFinite) (hz : μ ({0} ×ˢ Set.univ) = 0) {t : ℝ≥0} {m n : ℕ}
    (hm : AtomLevels.site d m μ = t) (hn : AtomLevels.site d n μ = t) : m = n := by
  obtain ⟨h1, h2⟩ := AtomLevels.once μ hb hz t
  exact (h1.1 (h2 m hm)).unique hm hn

private lemma piece_none {μ : Measure 𝐉} (hb : μ.IsBoundedlyFinite) (hz : μ ({0} ×ˢ Set.univ) = 0) :
    piece μ none = μ.fixedSitesᶜ ×ˢ Set.univ := by
  ext p
  simp only [piece, Option.elim, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_compl_iff, mem_fixedSites_iff hb hz, Set.mem_univ,
    and_true, not_exists, ne_eq]

private lemma valid_iff {μ : Measure 𝐉} :
    valid μ ↔ μ.IsBoundedlyFinite ∧ μ ({0} ×ˢ Set.univ) = 0 ∧ ∀ s, μ ({s} ×ˢ Set.univ) ≤ 1 := by
  refine and_congr_right fun hb ↦ and_congr_right fun hz ↦ ⟨fun h s ↦ ?_, fun h n ↦ ?_⟩
  · by_cases hs : s ∈ μ.fixedSites
    · obtain ⟨n, hn⟩ := (mem_fixedSites_iff hb hz s).1 hs
      have := h n
      rwa [part_eq hb, piece_some_of_eq hn, Measure.restrict_apply_univ] at this
    · have h0 : μ ({s} ×ˢ Set.univ) = 0 := by simpa [Measure.fixedSites] using hs
      simp [h0]
  · rw [part_eq hb, Measure.restrict_apply_univ]
    cases hn : AtomLevels.site d n μ with
    | top => simp [piece_some_of_top hn]
    | coe t => exact piece_some_of_eq hn ▸ h t

private lemma iUnion_piece (μ : Measure 𝐉) : ⋃ o, piece μ o = Set.univ := by
  refine Set.eq_univ_of_forall fun p ↦ Set.mem_iUnion.2 ?_
  by_cases h : ∃ n, AtomLevels.site d n μ = (p.1 : WithTop ℝ≥0)
  · obtain ⟨n, hn⟩ := h
    exact ⟨some n, hn⟩
  · exact ⟨none, not_exists.1 h⟩

private lemma disjoint_piece {μ : Measure 𝐉} (hb : μ.IsBoundedlyFinite) (hz : μ ({0} ×ˢ Set.univ) = 0) :
    Pairwise (Function.onFun Disjoint (piece μ)) := by
  intro o q hoq
  rw [Function.onFun, Set.disjoint_left]
  intro p hp hq
  cases o with
  | none =>
    cases q with
    | none => exact hoq rfl
    | some n => exact hp n hq
  | some m =>
    cases q with
    | none => exact hq m hp
    | some n => exact hoq (congrArg some (site_inj hb hz hp hq))

/-! ### The law of the contribution of one site -/

/-- The law of a random measure with at most one point, with the intensity `m`. -/
private noncomputable def singleLaw (m : Measure 𝐉) : Measure (Measure 𝐉) :=
  (1 - m Set.univ) • Measure.dirac 0 + m.map Measure.dirac

private lemma measurable_singleLaw : Measurable (singleLaw (d := d)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  have e : (fun m : Measure 𝐉 ↦ singleLaw m B) =
      fun m ↦ (1 - m Set.univ) * Measure.dirac (0 : Measure 𝐉) B + m (Measure.dirac ⁻¹' B) := by
    funext m
    rw [singleLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.map_apply Measure.measurable_dirac hB]
  rw [e]
  exact ((measurable_const.sub (Measure.measurable_coe MeasurableSet.univ)).mul_const _).add
    (Measure.measurable_coe (Measure.measurable_dirac hB))

private lemma isProbabilityMeasure_singleLaw {m : Measure 𝐉} (hm : m Set.univ ≤ 1) : IsProbabilityMeasure (singleLaw m) := by
  refine ⟨?_⟩
  rw [singleLaw, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    measure_univ (μ := Measure.dirac (0 : Measure 𝐉)), mul_one, Measure.map_apply Measure.measurable_dirac MeasurableSet.univ, Set.preimage_univ, tsub_add_cancel_of_le hm]

private lemma ae_singleLaw (m : Measure 𝐉) {B : Set 𝐉} (hB : MeasurableSet B) :
    ∀ᵐ a ∂singleLaw m, a B = 0 ∨ a B = 1 := by
  have hs : MeasurableSet {a : Measure 𝐉 | a B = 0 ∨ a B = 1} :=
    (Measure.measurable_coe hB (measurableSet_singleton 0)).union (Measure.measurable_coe hB (measurableSet_singleton 1))
  rw [singleLaw, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ((ae_dirac_iff hs).2 (Or.inl (by simp))) _, ?_⟩
  rw [ae_map_iff Measure.measurable_dirac.aemeasurable hs]
  refine Eventually.of_forall fun p ↦ ?_
  rw [Measure.dirac_apply' _ hB]
  by_cases hp : p ∈ B <;> simp [hp]

private lemma lintegral_singleLaw (m : Measure 𝐉) {B : Set 𝐉} (hB : MeasurableSet B) : ∫⁻ a, a B ∂singleLaw m = m B := by
  rw [singleLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac' _ (Measure.measurable_coe hB),
    lintegral_map (Measure.measurable_coe hB) Measure.measurable_dirac]
  simp only [Measure.coe_zero, Pi.zero_apply, smul_eq_mul, mul_zero, zero_add, Measure.dirac_apply' _ hB]
  exact lintegral_indicator_one hB

/-! ### The kernel -/

open Classical in
/-- The law of the contribution of the piece `o`. -/
private noncomputable def siteLaw (μ : Measure 𝐉) (o : Option ℕ) : Measure (Measure 𝐉) :=
  if valid μ then o.elim (poissonKernel 𝐉 (part μ none)) fun n ↦ singleLaw (part μ (some n)) else Measure.dirac 0

private lemma measurable_siteLaw (o : Option ℕ) : Measurable fun μ : Measure 𝐉 ↦ siteLaw μ o := by
  classical
  refine Measurable.ite measurableSet_valid ?_ measurable_const
  cases o with
  | none => exact (poissonKernel 𝐉).measurable.comp (measurable_part none)
  | some n => exact measurable_singleLaw.comp (measurable_part (some n))

private instance isMarkovKernel_poissonKernel : IsMarkovKernel (poissonKernel 𝐉) :=
  isPoissonKernel_poissonKernel.1.isMarkovKernel

private instance isProbabilityMeasure_siteLaw (μ : Measure 𝐉) (o : Option ℕ) : IsProbabilityMeasure (siteLaw μ o) := by
  classical
  rw [siteLaw]
  split_ifs with h
  · cases o with
    | none => exact inferInstanceAs (IsProbabilityMeasure (poissonKernel 𝐉 (part μ none)))
    | some n => exact isProbabilityMeasure_singleLaw (h.2.2 n)
  · infer_instance

private lemma measurable_infinitePi_siteLaw : Measurable fun μ : Measure 𝐉 ↦ Measure.infinitePi (siteLaw μ) := by
  let _ : MeasurableSpace (Option ℕ) := ⊤
  let κ : Kernel (Measure 𝐉 × Option ℕ) (Measure 𝐉) :=
    ⟨fun q ↦ siteLaw q.1 q.2, measurable_from_prod_countable_left measurable_siteLaw⟩
  have hκ : IsMarkovKernel κ := ⟨fun q ↦ isProbabilityMeasure_siteLaw q.1 q.2⟩
  have h := Internal.PointProcesses.measurable_infinitePi_kernel (ν := κ) (ι := Option ℕ)
  have hg : Measurable fun (μ : Measure 𝐉) (o : Option ℕ) ↦ (μ, o) :=
    measurable_pi_iff.2 fun o ↦ measurable_id.prodMk measurable_const
  exact h.comp hg

private lemma measurable_measure_sum : Measurable fun f : Option ℕ → Measure 𝐉 ↦ Measure.sum f := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  simp_rw [Measure.sum_apply _ hB]
  exact Measurable.tsum fun o ↦ (Measure.measurable_coe hB).comp (measurable_pi_apply o)

/-- The law of the extended Poisson process on `ℝ₊ × (ℝᵈ \ {0})` with the intensity `μ`, as a kernel
in `μ`: the sum of independent pieces, an ordinary Poisson process off the sites of `μ` and at most
one point over each site. For a measure `μ` that is not an admissible intensity the value is `δ₀`,
see `SiteKernel.law_eq_dirac_zero`. The characterization is `SiteKernel.spec`. -/
@[no_expose]
noncomputable def law (d : ℕ) : Kernel (Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) :=
  (⟨fun μ ↦ Measure.infinitePi (siteLaw μ), measurable_infinitePi_siteLaw⟩ :
    Kernel (Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
      (Option ℕ → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))).map fun f ↦ Measure.sum f

private lemma law_apply (μ : Measure 𝐉) : law d μ = (Measure.infinitePi (siteLaw μ)).map fun f ↦ Measure.sum f :=
  Kernel.map_apply _ measurable_measure_sum _

/-- The kernel `SiteKernel.law` is a probability kernel. -/
theorem siteKernelMarkov (d : ℕ) : IsMarkovKernel (law d) := by
  refine ⟨fun μ ↦ ?_⟩
  rw [law_apply]
  exact (Measure.isProbabilityMeasure_map_iff measurable_measure_sum.aemeasurable).2 inferInstance

attribute [local instance] siteKernelMarkov

/-- The default value of the kernel `SiteKernel.law`: it is `δ₀` for a measure that does not satisfy
the hypotheses of `SiteKernel.spec`. -/
theorem law_eq_dirac_zero {μ : Measure 𝐉}
    (h : ¬ (μ.IsBoundedlyFinite ∧ μ ({0} ×ˢ Set.univ) = 0 ∧ ∀ s, μ ({s} ×ˢ Set.univ) ≤ 1)) : law d μ = Measure.dirac 0 := by
  classical
  have e : siteLaw μ = fun _ ↦ Measure.dirac 0 := funext fun o ↦ ite_eq_right fun hv ↦ h (valid_iff.1 hv)
  rw [law_apply, e, Measure.infinitePi_dirac, Measure.map_dirac' measurable_measure_sum, Measure.sum_zero]

/-! ### Comparison with an extended Poisson process -/

/-- Independence is not changed if constants are added to the family. -/
private lemma iIndepFun_of_subtype {Ω ι β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : ι → Ω → β} {L : Set ι} (h : iIndepFun (fun i : L ↦ f i) P)
    (hc : ∀ i, i ∉ L → ∃ b, f i = fun _ ↦ b) : iIndepFun f P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S A hA
  by_cases h0 : ∃ i ∈ S, i ∉ L ∧ f i ⁻¹' A i = ∅
  · obtain ⟨i, hi, -, he⟩ := h0
    rw [Finset.prod_eq_zero hi (by rw [he, measure_empty])]
    exact measure_mono_null (Set.iInter₂_subset i hi) (by rw [he, measure_empty])
  · have hu : ∀ i ∈ S, i ∉ L → f i ⁻¹' A i = Set.univ := by
      intro i hi hiL
      obtain ⟨b, hb⟩ := hc i hiL
      by_cases hbA : b ∈ A i
      · rw [hb]
        exact Set.preimage_const_of_mem hbA
      · refine absurd ⟨i, hi, hiL, ?_⟩ h0
        rw [hb]
        exact Set.preimage_const_of_notMem hbA
    have hS := h.measure_inter_preimage_eq_mul (S.subtype (· ∈ L)) (sets := fun i ↦ A i)
      fun i hi ↦ hA i (Finset.mem_subtype.1 hi)
    have e1 : ⋂ i ∈ S, f i ⁻¹' A i = ⋂ i ∈ S.subtype (· ∈ L), f i ⁻¹' A i := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_subtype]
      refine ⟨fun H i hi ↦ H i hi, fun H i hi ↦ ?_⟩
      by_cases hiL : i ∈ L
      · exact H ⟨i, hiL⟩ hi
      · rw [hu i hi hiL]
        trivial
    rw [e1, hS, Finset.prod_subtype_eq_prod_filter (s := S) (p := (· ∈ L)) (f := fun i ↦ P (f i ⁻¹' A i)),
      Finset.prod_filter]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    split_ifs with hiL
    · rfl
    · rw [hu i hi hiL, measure_univ]

section Witness

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma iIndepFun_piece {ξ : Ω → Measure 𝐉} {μ : Measure 𝐉} (hξ : IsExtendedPoissonProcess ξ P) (hμ : P.bind ξ = μ)
    (hb : μ.IsBoundedlyFinite) (hz : μ ({0} ×ˢ Set.univ) = 0) :
    iIndepFun (fun (o : Option ℕ) ω ↦ (ξ ω).restrict (piece μ o)) P := by
  classical
  have hi := hξ.iIndepFun_parts
  rw [hμ] at hi
  let L : Set (Option ℕ) := {o | ∀ n, o = some n → AtomLevels.site d n μ ≠ ⊤}
  have hg (i : L) : ∃ q : Option μ.fixedSites, piece μ i = q.elim μ.fixedSitesᶜ (fun s ↦ {s.1}) ×ˢ Set.univ ∧
      (q = none → (i : Option ℕ) = none) ∧
      ∀ s, q = some s → ∃ n, (i : Option ℕ) = some n ∧ AtomLevels.site d n μ = (s.1 : WithTop ℝ≥0) := by
    obtain ⟨o, ho⟩ := i
    cases o with
    | none => exact ⟨none, piece_none hb hz, fun _ ↦ rfl, fun s hs ↦ by cases hs⟩
    | some n =>
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (ho n rfl)
      refine ⟨some ⟨t, (mem_fixedSites_iff hb hz t).2 ⟨n, ht.symm⟩⟩, piece_some_of_eq ht.symm,
        fun h ↦ absurd h (Option.some_ne_none _), ?_⟩
      intro s hs
      cases hs
      exact ⟨n, rfl, ht.symm⟩
  choose g hg1 hg2 hg3 using hg
  have hinj : Function.Injective g := by
    intro i j hij
    refine Subtype.ext ?_
    cases hi' : g i with
    | none => rw [hg2 i hi', hg2 j (hij ▸ hi')]
    | some s =>
      obtain ⟨m, hm, hm'⟩ := hg3 i s hi'
      obtain ⟨n, hn, hn'⟩ := hg3 j s (hij ▸ hi')
      rw [hm, hn, site_inj hb hz hm' hn']
  refine iIndepFun_of_subtype (L := L) ?_ ?_
  · have h := hi.precomp hinj
    simp only [← hg1] at h
    exact h
  · intro o ho
    simp only [L, Set.mem_ofPred_eq, not_forall, not_not] at ho
    obtain ⟨n, rfl, hn⟩ := ho
    exact ⟨0, funext fun ω ↦ by rw [piece_some_of_top hn, Measure.restrict_empty]⟩

omit [IsProbabilityMeasure P] in
private lemma measurable_restrict_piece {ξ : Ω → Measure 𝐉} (μ : Measure 𝐉) (hξ : Measurable ξ) (o : Option ℕ) :
    Measurable fun ω ↦ (ξ ω).restrict (piece μ o) :=
  (Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_piece μ o)).comp hξ

private lemma map_restrict_piece {ξ : Ω → Measure 𝐉} {μ : Measure 𝐉} (hξ : IsExtendedPoissonProcess ξ P)
    (hμ : P.bind ξ = μ) (hv : valid μ) (o : Option ℕ) : P.map (fun ω ↦ (ξ ω).restrict (piece μ o)) = siteLaw μ o := by
  classical
  obtain ⟨hb, hz, hf⟩ := hv
  have hm := hξ.isMarkedPointProcess.measurable
  rw [siteLaw, ite_eq_left ⟨hb, hz, hf⟩]
  cases o with
  | none =>
    have hpb : (part μ none).IsBoundedlyFinite := by
      rw [part_eq hb, Measure.isBoundedlyFinite_iff_measurable]
      exact fun B hB hBb ↦ (Measure.restrict_apply_le _ _).trans_lt (hb.measure_lt_top_of_isBounded hBb)
    have h1 := hξ.isPoissonProcess_compl
    rw [hμ, ← piece_none hb hz, ← part_eq hb] at h1
    have h2 := isPoissonKernel_poissonKernel.1.isPoissonProcess _ hpb
    exact (identDistrib_of_isPoissonProcess h1 h2).map_eq.trans Measure.map_id
  | some n =>
    have : IsProbabilityMeasure (singleLaw (part μ (some n))) := isProbabilityMeasure_singleLaw (hf n)
    have hle : ∀ᵐ ω ∂P, (ξ ω).restrict (piece μ (some n)) Set.univ ≤ 1 := by
      filter_upwards [hξ.isMarkedPointProcess.ae_le_one] with ω hω
      rw [Measure.restrict_apply_univ]
      cases hn : AtomLevels.site d n μ with
      | top => simp [piece_some_of_top hn]
      | coe t => exact piece_some_of_eq hn ▸ hω t
    have h01 : ∀ B, MeasurableSet B → ∀ᵐ ω ∂P, (ξ ω).restrict (piece μ (some n)) B = 0 ∨
        (ξ ω).restrict (piece μ (some n)) B = 1 := by
      intro B hB
      cases hn : AtomLevels.site d n μ with
      | top => exact Eventually.of_forall fun ω ↦ Or.inl (by simp [piece_some_of_top hn])
      | coe t =>
        rw [piece_some_of_eq hn]
        exact Internal.PointProcesses.ae_eq_zero_or_one_restrict_fibre hξ.isMarkedPointProcess t B hB
    have hmean : ∀ B, MeasurableSet B → ∫⁻ ω, (ξ ω).restrict (piece μ (some n)) B ∂P = part μ (some n) B := by
      intro B hB
      have hB' := hB.inter (measurableSet_piece μ (some n))
      simp only [part_eq hb, Measure.restrict_apply hB]
      rw [← Measure.bind_apply hB' hm.aemeasurable, hμ]
    have hle' : ∀ᵐ a ∂singleLaw (part μ (some n)), a Set.univ ≤ 1 := by
      filter_upwards [ae_singleLaw (part μ (some n)) MeasurableSet.univ] with a ha
      rcases ha with ha | ha <;> simp [ha]
    exact (Internal.PointProcesses.identDistrib_of_zero_one_randomMeasure (measurable_restrict_piece μ hm (some n)) measurable_id
      h01 (fun B hB ↦ ae_singleLaw _ hB) hle hle' hmean fun B hB ↦ lintegral_singleLaw _ hB).map_eq.trans Measure.map_id

/-- The law of an extended Poisson process with the intensity `μ` is `law d μ`. -/
private lemma map_eq_law {ξ : Ω → Measure 𝐉} {μ : Measure 𝐉} (hξ : IsExtendedPoissonProcess ξ P) (hμ : P.bind ξ = μ)
    (hv : valid μ) : P.map ξ = law d μ := by
  have hm := hξ.isMarkedPointProcess.measurable
  have hp (o : Option ℕ) : Measurable fun ω ↦ (ξ ω).restrict (piece μ o) := measurable_restrict_piece μ hm o
  have h := (iIndepFun_piece hξ hμ hv.1 hv.2.1).map_fun_eq_infinitePi_map hp
  simp only [map_restrict_piece hξ hμ hv] at h
  rw [law_apply, ← h, Measure.map_map measurable_measure_sum (measurable_pi_iff.2 hp)]
  congr 1
  funext ω
  rw [Function.comp_apply, ← Measure.restrict_iUnion (disjoint_piece hv.1 hv.2.1) (measurableSet_piece μ), iUnion_piece,
    Measure.restrict_univ]

end Witness

/-! ### The characterization -/

private lemma hasIndepMarkedMasses_id_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure 𝐉} (hm : Measurable ξ) (h : HasIndepMarkedMasses ξ P) : HasIndepMarkedMasses id (P.map ξ) := by
  have : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  intro n B hB hBb hd
  have hB' : Measurable fun (a : Measure 𝐉) (i : Fin n) ↦ a.marksOver (B i) :=
    measurable_pi_iff.2 fun i ↦ Internal.PointProcesses.measurable_marksOver_of_measurableSet (hB i)
  refine Internal.RandomWalk.iIndepFun_of_identDistrib ?_ (h n B hB hBb hd)
  exact ⟨(hB'.comp hm).aemeasurable, hB'.aemeasurable, (Measure.map_map hB' hm).symm⟩

private lemma isExtendedPoissonProcess_law {μ : Measure 𝐉} (hv : valid μ) :
    IsExtendedPoissonProcess id (law d μ) ∧ (law d μ).bind id = μ := by
  obtain ⟨hb, hz, hf⟩ := valid_iff.1 hv
  obtain ⟨Ω, _, P, ξ, _, hξ, hμ⟩ := exists_isExtendedPoissonProcess_iff.2 ⟨hb, hf⟩
  have hM := hξ.isMarkedPointProcess
  have hm := hM.measurable
  have hbind : (law d μ).bind id = μ := by
    rw [← map_eq_law hξ hμ hv, Measure.bind_map hm.aemeasurable aemeasurable_id]
    exact hμ
  refine ⟨?_, hbind⟩
  have h0 : ∀ᵐ ω ∂P, ξ ω ({0} ×ˢ Set.univ) = 0 := by
    have hs : MeasurableSet (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set (JumpVector 𝐄))) :=
      (measurableSet_singleton 0).prod MeasurableSet.univ
    rw [← hμ, Measure.bind_apply hs hm.aemeasurable] at hz
    exact (lintegral_eq_zero_iff ((Measure.measurable_coe hs).comp hm)).1 hz
  have hv' : ∀ᵐ a ∂law d μ, valid a := by
    rw [← map_eq_law hξ hμ hv, ae_map_iff hm.aemeasurable measurableSet_valid]
    filter_upwards [hM.ae_isBoundedlyFinite, h0, hM.ae_le_one] with ω h1 h2 h3
    exact valid_iff.2 ⟨h1, h2, h3⟩
  have hpt : ∀ᵐ a ∂law d μ, a.IsPointMeasure := by
    rw [← map_eq_law hξ hμ hv, ae_map_iff hm.aemeasurable Internal.PointProcesses.measurableSet_isPointMeasure]
    exact hM.ae_isPointMeasure
  have hmarked : IsMarkedPointProcess (id : Measure 𝐉 → Measure 𝐉) (law d μ) :=
    { measurable := measurable_id
      ae_isBoundedlyFinite := hv'.mono fun a ha ↦ ha.1
      ae_isPointMeasure := hpt
      ae_le_one := hv'.mono fun a ha ↦ (valid_iff.1 ha).2.2 }
  refine (hasIndepMarkedMasses_iff_isExtendedPoissonProcess hmarked).1 ?_
  rw [← map_eq_law hξ hμ hv]
  exact hasIndepMarkedMasses_id_map hm ((hasIndepMarkedMasses_iff_isExtendedPoissonProcess hM).2 hξ)

/-- The restriction of an extended Poisson process to a measurable set of times is an extended
Poisson process. -/
private lemma isExtendedPoissonProcess_restrict {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure 𝐉} (hξ : IsExtendedPoissonProcess ξ P) {A : Set ℝ≥0} (hA : MeasurableSet A) :
    IsExtendedPoissonProcess (fun ω ↦ (ξ ω).restrict (A ×ˢ Set.univ)) P := by
  have hM := hξ.isMarkedPointProcess
  have hAu : MeasurableSet (A ×ˢ (Set.univ : Set (JumpVector 𝐄))) := hA.prod MeasurableSet.univ
  have hmarked : IsMarkedPointProcess (fun ω ↦ (ξ ω).restrict (A ×ˢ Set.univ)) P :=
    { measurable := (Internal.InfinitelyDivisible.measurable_restrict_measure hAu).comp hM.measurable
      ae_isBoundedlyFinite := hM.ae_isBoundedlyFinite.mono fun ω hω ↦ by
        rw [Measure.isBoundedlyFinite_iff_measurable]
        exact fun B hB hBb ↦ (Measure.restrict_apply_le _ _).trans_lt (hω.measure_lt_top_of_isBounded hBb)
      ae_isPointMeasure := hM.ae_isPointMeasure.mono fun ω hω B hB hBb ↦ by
        obtain ⟨n, hn⟩ := hω (B ∩ A ×ˢ Set.univ) (hB.inter hAu) (hBb.subset Set.inter_subset_left)
        exact ⟨n, by rw [Measure.restrict_apply hB, hn]⟩
      ae_le_one := hM.ae_le_one.mono fun ω hω s ↦ (Measure.restrict_apply_le _ _).trans (hω s) }
  refine (hasIndepMarkedMasses_iff_isExtendedPoissonProcess hmarked).1 fun n B hB hBb hd ↦ ?_
  have h := (hasIndepMarkedMasses_iff_isExtendedPoissonProcess hM).2 hξ n (fun i ↦ B i ∩ A) (fun i ↦ (hB i).inter hA)
    (fun i ↦ (hBb i).subset Set.inter_subset_left)
    fun i j hij ↦ (hd hij).mono Set.inter_subset_left Set.inter_subset_left
  simpa only [Internal.PointProcesses.marksOver_restrict_prod_univ _ hA (hB _)] using h

/-- The characterization of the kernel `SiteKernel.law`. Let `μ` be finite on bounded sets, without
mass at the time `0`, and with mass at most `1` over each time. Then `law d μ` is the law of an
extended Poisson process with the intensity `μ`. The kernel is causal: the restriction of the
process to `[0, t]` has the law that corresponds to the restriction of `μ`. -/
theorem spec (μ : Measure 𝐉) (hb : μ.IsBoundedlyFinite) (hz : μ ({0} ×ˢ Set.univ) = 0) (hf : ∀ s, μ ({s} ×ˢ Set.univ) ≤ 1) :
    IsExtendedPoissonProcess id (law d μ) ∧ (law d μ).bind id = μ ∧
      ∀ t : ℝ≥0, (law d μ).map (fun a ↦ a.restrict (Set.Iic t ×ˢ Set.univ)) = law d (μ.restrict (Set.Iic t ×ˢ Set.univ)) := by
  have h := isExtendedPoissonProcess_law (valid_iff.2 ⟨hb, hz, hf⟩)
  refine ⟨h.1, h.2, fun t ↦ ?_⟩
  have hA : MeasurableSet (Set.Iic t ×ˢ (Set.univ : Set (JumpVector 𝐄))) := measurableSet_Iic.prod MeasurableSet.univ
  refine map_eq_law (isExtendedPoissonProcess_restrict h.1 measurableSet_Iic) ?_ (valid_iff.2 ⟨?_, ?_, fun s ↦ ?_⟩)
  · refine (Internal.PointProcesses.restrict_bind_eq_bind_restrict measurable_id hA).symm.trans ?_
    rw [h.2]
  · rw [Measure.isBoundedlyFinite_iff_measurable]
    exact fun B hB hBb ↦ (Measure.restrict_apply_le _ _).trans_lt (hb.measure_lt_top_of_isBounded hBb)
  · exact le_antisymm ((Measure.restrict_apply_le _ _).trans hz.le) zero_le
  · exact (Measure.restrict_apply_le _ _).trans (hf s)

end Kallenberg.Internal.Semimartingales.SiteKernel
