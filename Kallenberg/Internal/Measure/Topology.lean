/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Order.Basic
public import Mathlib.Topology.ClusterPt
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.TietzeExtension

/-! # Auxiliary results: Topology

Lemmas for the 1.8, 3.8, A1.2 and A2 statements of `Kallenberg.Measure.Supplements`. -/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Measure

/-- Filter-to-net construction ([kallenberg2021], Lemmas A2.1–A2.2): every nontrivial filter
`F` on `X` is the image of `atTop` under a net indexed by a directed preorder in the universe
of `X`, namely the pairs `(x, s)` with `x ∈ s ∈ F`, ordered by reverse inclusion of `s`. -/
theorem exists_net_map_atTop_eq {X : Type u} (F : Filter X) [F.NeBot] :
    ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (net : ι → X), map net atTop = F := by
  let ι := {p : X × Set X // p.2 ∈ F ∧ p.1 ∈ p.2}
  let : Preorder ι := Preorder.lift (fun p : ι => OrderDual.toDual p.1.2)
  have hle : ∀ a b : ι, a ≤ b ↔ b.1.2 ⊆ a.1.2 := fun _ _ => Iff.rfl
  have hdir : IsDirected ι (· ≤ ·) := ⟨fun a b => by
    obtain ⟨x, hx⟩ := Filter.nonempty_of_mem (F.inter_mem a.2.1 b.2.1)
    exact ⟨⟨(x, a.1.2 ∩ b.1.2), F.inter_mem a.2.1 b.2.1, hx⟩,
      (hle _ _).2 inter_subset_left, (hle _ _).2 inter_subset_right⟩⟩
  obtain ⟨x0, -⟩ := Filter.nonempty_of_mem (univ_mem : (univ : Set X) ∈ F)
  have hne : Nonempty ι := ⟨⟨(x0, univ), univ_mem, mem_univ _⟩⟩
  refine ⟨ι, inferInstance, hdir, hne, fun p => p.1.1, ?_⟩
  ext s
  rw [mem_map, mem_atTop_sets]
  constructor
  · rintro ⟨a, ha⟩
    exact mem_of_superset a.2.1 fun y hy => ha ⟨(y, a.1.2), a.2.1, hy⟩ ((hle _ _).2 subset_rfl)
  · intro hs
    obtain ⟨y, hy⟩ := Filter.nonempty_of_mem hs
    exact ⟨⟨(y, s), hs, hy⟩, fun b hb => (hle _ _).1 hb b.2.2⟩

/-- A point of the closure of `A` is the limit of a net in `A` indexed by a directed preorder
in the universe of the space (used for [kallenberg2021], Lemma A2.1). -/
theorem exists_net_tendsto_of_mem_closure {X : Type u} [TopologicalSpace X] {A : Set X} {x : X}
    (hx : x ∈ closure A) :
    ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι)
      (net : ι → X), (∀ i, net i ∈ A) ∧ Tendsto net atTop (𝓝 x) := by
  have : (comap ((↑) : A → X) (𝓝 x)).NeBot := mem_closure_iff_comap_neBot.1 hx
  obtain ⟨ι, _, _, _, net, h⟩ := exists_net_map_atTop_eq (comap ((↑) : A → X) (𝓝 x))
  exact ⟨ι, ‹_›, ‹_›, ‹_›, fun i => (net i : X), fun i => (net i).2,
    tendsto_comap.comp (le_of_eq h)⟩

/-- Net characterization of compactness, converse direction ([kallenberg2021], Lemma A2.2):
if every net in `A`, indexed in the universe of the space, has a cluster point in `A`, then `A`
is compact. -/
theorem isCompact_of_forall_net {X : Type u} [TopologicalSpace X] {A : Set X}
    (h : ∀ {ι : Type u} [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] (net : ι → X),
      (∀ i, net i ∈ A) → ∃ x ∈ A, MapClusterPt x atTop net) : IsCompact A := by
  intro f hf hfA
  have hrange : range ((↑) : A → X) ∈ f := by
    rw [Subtype.range_coe]; exact le_principal_iff.1 hfA
  have : (comap ((↑) : A → X) f).NeBot := hf.comap_of_range_mem hrange
  obtain ⟨ι, _, _, _, net, hnet⟩ := exists_net_map_atTop_eq (comap ((↑) : A → X) f)
  obtain ⟨x, hxA, hx⟩ := h (fun i => (net i : X)) fun i => (net i).2
  refine ⟨x, hxA, ?_⟩
  have hmap : map (fun i => (net i : X)) atTop = f := by
    rw [show (fun i => (net i : X)) = Subtype.val ∘ net from rfl, ← map_map, hnet,
      map_comap_of_mem hrange]
  rw [MapClusterPt, hmap] at hx
  exact hx

end Kallenberg.Internal.Measure

/-- A measurable space measurably equivalent to a standard Borel space is standard Borel
(used for the converse of [kallenberg2021], Theorem 1.8 (ii)). -/
theorem MeasurableEquiv.standardBorelSpace {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] (e : α ≃ᵐ β) : StandardBorelSpace α := by
  let := upgradeStandardBorel β
  let τ : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  let h : α ≃ₜ β := e.toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩
  have hP : PolishSpace α := h.isClosedEmbedding.polishSpace
  have hB : BorelSpace α := ⟨by
    rw [borel_comap, ← BorelSpace.measurable_eq]
    exact e.measurableEmbedding.comap_eq.symm⟩
  exact ⟨⟨τ, hB, hP⟩⟩

/-- [kallenberg2021], Theorem 1.8 (ii), forward direction: a standard Borel space is
measurably equivalent to a measurable subset of `[0,1]`. -/
theorem MeasureTheory.exists_measurableEquiv_subset_Icc (α : Type*) [MeasurableSpace α]
    [StandardBorelSpace α] :
    ∃ s : Set ℝ, s ⊆ Set.Icc 0 1 ∧ MeasurableSet s ∧ Nonempty (α ≃ᵐ s) := by
  let f : α → ℝ := fun x => (unitInterval.sigmoid (embeddingReal α x) : ℝ)
  have hf : MeasurableEmbedding f :=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comp
      (measurableEmbedding_sigmoid_comp_embeddingReal α)
  refine ⟨range f, ?_, hf.measurableSet_range, ⟨hf.equivRange⟩⟩
  rintro _ ⟨x, rfl⟩
  exact (unitInterval.sigmoid (embeddingReal α x)).2

/-- [kallenberg2021], Theorem 3.8 (iii): on a compact group, a Haar measure is right invariant.
The right translate of `μ` is again a Haar measure, hence a multiple of `μ`, and comparing the
(finite, nonzero) total masses gives the factor `1`. -/
theorem MeasureTheory.Measure.isMulRightInvariant_of_compactSpace_of_isHaarMeasure
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (μ : Measure G) [IsHaarMeasure μ] : μ.IsMulRightInvariant := by
  constructor
  intro g
  have h := isMulInvariant_eq_smul_of_compactSpace (map (· * g) μ) μ
  have hu : map (· * g) μ univ = μ univ := by
    rw [map_apply (measurable_mul_const g) MeasurableSet.univ, preimage_univ]
  have hc : haarScalarFactor (map (· * g) μ) μ = 1 := by
    have h1 := congrArg (fun ν : Measure G => ν univ) h
    simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, hu] at h1
    have h0 : μ univ ≠ 0 := isOpen_univ.measure_ne_zero μ univ_nonempty
    have htop : μ univ ≠ ∞ := measure_ne_top μ univ
    have h2 : ((haarScalarFactor (map (· * g) μ) μ : ℝ≥0) : ℝ≥0∞) = 1 :=
      (ENNReal.mul_left_inj h0 htop).1 (h1.symm.trans (one_mul _).symm)
    exact_mod_cast h2
  rw [h, hc, one_smul]

namespace Kallenberg.Internal.Measure

/-- The box `{x | ∀ i, x i ≤ n i}` of the Baire space `ℕ → ℕ` is compact. -/
theorem isCompact_box (n : ℕ → ℕ) : IsCompact {x : ℕ → ℕ | ∀ i, x i ≤ n i} := by
  have : {x : ℕ → ℕ | ∀ i, x i ≤ n i} = Set.pi univ (fun i => Iic (n i)) := by
    ext x; rw [mem_univ_pi]; rfl
  rw [this]
  exact isCompact_univ_pi fun i => (finite_Iic (n i)).isCompact

/-- In the Baire space `ℕ → ℕ`, an open set containing the compact box `{x | ∀ i, x i ≤ n i}`
contains a box `{x | ∀ i < k, x i ≤ n i}` constrained on finitely many coordinates
(compactness step in the universal measurability of analytic sets, [kallenberg2021], A1.2). -/
theorem exists_finite_box_subset_of_box_subset {n : ℕ → ℕ} {U : Set (ℕ → ℕ)} (hU : IsOpen U)
    (hC : {x : ℕ → ℕ | ∀ i, x i ≤ n i} ⊆ U) :
    ∃ k, {x : ℕ → ℕ | ∀ i < k, x i ≤ n i} ⊆ U := by
  let V : ℕ → Set (ℕ → ℕ) := fun k => {c | PiNat.cylinder c k ⊆ U}
  have hVo : ∀ k, IsOpen (V k) := by
    intro k
    rw [isOpen_iff_mem_nhds]
    intro c hc
    refine Filter.mem_of_superset
      ((PiNat.isOpen_cylinder (fun _ : ℕ => ℕ) c k).mem_nhds (PiNat.self_mem_cylinder c k)) ?_
    intro c' hc'
    show PiNat.cylinder c' k ⊆ U
    rw [PiNat.mem_cylinder_iff_eq.1 hc']
    exact hc
  have hVm : Monotone V := fun k l hkl c hc => (PiNat.cylinder_anti c hkl).trans hc
  have hcompact := isCompact_box n
  have hcover : {x : ℕ → ℕ | ∀ i, x i ≤ n i} ⊆ ⋃ k, V k := by
    intro c hc
    obtain ⟨t, ⟨x, k, rfl⟩, hct, htU⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => ℕ)).exists_subset_of_mem_open (hC hc) hU
    refine mem_iUnion.2 ⟨k, ?_⟩
    show PiNat.cylinder c k ⊆ U
    rw [PiNat.mem_cylinder_iff_eq.1 hct]
    exact htU
  obtain ⟨k, hk⟩ := hcompact.elim_directed_cover V hVo hcover hVm.directed_le
  refine ⟨k, fun x hx => ?_⟩
  let c : ℕ → ℕ := fun i => min (x i) (n i)
  have hc : c ∈ {x : ℕ → ℕ | ∀ i, x i ≤ n i} := fun i => min_le_right _ _
  have hxc : x ∈ PiNat.cylinder c k := fun i hi => (min_eq_left (hx i hi)).symm
  exact hk hc hxc

/-- For a continuous map `f` from the Baire space to a Hausdorff space, the intersection of the
closures of the images of the finite-coordinate boxes lies in the image of the full box. -/
theorem iInter_closure_image_box_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : (ℕ → ℕ) → X} (hf : Continuous f) (n : ℕ → ℕ) :
    ⋂ k, closure (f '' {x | ∀ i < k, x i ≤ n i}) ⊆ f '' {x | ∀ i, x i ≤ n i} := by
  intro y hy
  by_contra hyC
  have hcompact := isCompact_box n
  obtain ⟨U, V, hU, hV, hyU, hKV, hUV⟩ :=
    SeparatedNhds.of_isCompact_isCompact isCompact_singleton (hcompact.image hf)
      (disjoint_singleton_left.2 hyC)
  obtain ⟨k, hk⟩ := exists_finite_box_subset_of_box_subset (hV.preimage hf)
    (fun x hx => hKV (mem_image_of_mem f hx))
  have hyk : y ∈ closure (f '' {x | ∀ i < k, x i ≤ n i}) := mem_iInter.1 hy k
  obtain ⟨z, hzU, x, hx, rfl⟩ :=
    mem_closure_iff.1 hyk U hU (hyU (mem_singleton y))
  exact hUV.ne_of_mem hzU (hk hx) rfl

/-- Inner approximation of analytic sets: for a finite measure on a Hausdorff space with
measurable open sets and a continuous map `f` from the Baire space, the image under `f` of some
compact box `{x | ∀ i, x i ≤ n i}` has measure within `ε` of the (outer) measure of the range
of `f`. -/
theorem exists_box_measure_range_le_add {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {f : (ℕ → ℕ) → X} (hf : Continuous f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ n : ℕ → ℕ, μ (range f) ≤ μ (f '' {x | ∀ i, x i ≤ n i}) + ε := by
  obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
  have step : ∀ (k : ℕ) (D : Set (ℕ → ℕ)), ∃ N : ℕ,
      μ (f '' D) ≤ μ (f '' (D ∩ {x | x k ≤ N})) + δ k := by
    intro k D
    by_contra! h
    have hmono : Monotone fun N : ℕ => f '' (D ∩ {x | x k ≤ N}) := fun a b hab =>
      image_mono (inter_subset_inter_right _ fun x hx => le_trans hx hab)
    have hU : f '' D = ⋃ N : ℕ, f '' (D ∩ {x | x k ≤ N}) := by
      rw [← image_iUnion, ← inter_iUnion]
      congr 1
      ext x
      exact ⟨fun hx => ⟨hx, mem_iUnion.2 ⟨x k, show x k ≤ x k from le_rfl⟩⟩, fun hx => hx.1⟩
    have h2 : μ (f '' D) = ⨆ N : ℕ, μ (f '' (D ∩ {x | x k ≤ N})) :=
      (congrArg μ hU).trans hmono.measure_iUnion
    have h1 : μ (f '' D) + δ k ≤ μ (f '' D) := by
      calc μ (f '' D) + δ k = (⨆ N : ℕ, μ (f '' (D ∩ {x | x k ≤ N}))) + δ k := by rw [← h2]
        _ = ⨆ N : ℕ, (μ (f '' (D ∩ {x | x k ≤ N})) + δ k) := ENNReal.iSup_add _
        _ ≤ μ (f '' D) := iSup_le fun N => (h N).le
    exact (ENNReal.lt_add_right (measure_ne_top μ _) (hδpos k).ne').not_ge h1
  choose N hN using step
  let D : ℕ → Set (ℕ → ℕ) := fun k => Nat.rec univ (fun k Dk => Dk ∩ {x | x k ≤ N k Dk}) k
  let n : ℕ → ℕ := fun k => N k (D k)
  let B : ℕ → Set (ℕ → ℕ) := fun k => {x | ∀ i < k, x i ≤ n i}
  have hD : ∀ k, D k = B k := by
    intro k
    induction k with
    | zero => ext x; simp [D, B]
    | succ k ih =>
      change D k ∩ {x | x k ≤ n k} = B (k + 1)
      rw [ih]
      ext x
      simp only [B, mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        exacts [h1 i hi, h2]
      · intro h
        exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩
  have hbound : ∀ k, μ (range f) ≤ μ (f '' D k) + ∑ i ∈ Finset.range k, δ i := by
    intro k
    induction k with
    | zero => simp [D, image_univ]
    | succ k ih =>
      calc μ (range f) ≤ μ (f '' D k) + ∑ i ∈ Finset.range k, δ i := ih
        _ ≤ (μ (f '' D (k + 1)) + δ k) + ∑ i ∈ Finset.range k, δ i := by
          gcongr
          exact hN k (D k)
        _ = μ (f '' D (k + 1)) + ∑ i ∈ Finset.range (k + 1), δ i := by
          rw [Finset.sum_range_succ]; ring
  have hbound' : ∀ k, μ (range f) ≤ μ (closure (f '' B k)) + ε := by
    intro k
    calc μ (range f) ≤ μ (f '' D k) + ∑ i ∈ Finset.range k, δ i := hbound k
      _ ≤ μ (closure (f '' B k)) + ε := by
        gcongr
        · rw [hD k]; exact subset_closure
        · exact (ENNReal.sum_le_tsum _).trans hδsum.le
  have hanti : Antitone fun k => closure (f '' B k) := fun k l hkl =>
    closure_mono (image_mono fun x hx i hi => hx i (lt_of_lt_of_le hi hkl))
  have hinter : μ (⋂ k, closure (f '' B k)) = ⨅ k, μ (closure (f '' B k)) :=
    hanti.measure_iInter (fun k => isClosed_closure.measurableSet.nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩
  refine ⟨n, ?_⟩
  calc μ (range f) ≤ (⨅ k, μ (closure (f '' B k))) + ε := by
        rw [ENNReal.iInf_add]; exact le_iInf hbound'
    _ = μ (⋂ k, closure (f '' B k)) + ε := by rw [hinter]
    _ ≤ μ (f '' {x | ∀ i, x i ≤ n i}) + ε := by
        gcongr
        exact iInter_closure_image_box_subset hf n

/-- If a measurable subset `M` of `s` has measure at least the (outer) measure of `s`, for a
finite measure, then `s \ M` is null. -/
theorem measure_sdiff_eq_zero_of_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {s M : Set α} (hM : MeasurableSet M) (hMs : M ⊆ s) (h : μ s ≤ μ M) :
    μ (s \ M) = 0 := by
  refine measure_mono_null (sdiff_subset_sdiff_left (subset_toMeasurable μ s)) ?_
  rw [measure_sdiff (hMs.trans (subset_toMeasurable _ _)) hM.nullMeasurableSet
    (measure_ne_top μ M), measure_toMeasurable]
  exact tsub_eq_zero_of_le h

/-- If `μ s ≤ μ (K m) + 1/m` for every `m`, then `μ s ≤ μ (⋃ m, K m)`. -/
theorem measure_le_iUnion_of_le_add_inv {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Set α} {K : ℕ → Set α} (h : ∀ m : ℕ, μ s ≤ μ (K m) + (m : ℝ≥0∞)⁻¹) :
    μ s ≤ μ (⋃ m, K m) := by
  have hlim : Tendsto (fun m : ℕ => μ (⋃ m, K m) + (m : ℝ≥0∞)⁻¹) atTop
      (𝓝 (μ (⋃ m, K m) + 0)) :=
    tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim fun m =>
    (h m).trans (by gcongr ?_ + _; exact measure_mono (subset_iUnion K m))

end Kallenberg.Internal.Measure

/-- Analytic sets are universally measurable: an analytic set in a Hausdorff space with
measurable open sets is null-measurable for every finite measure (used for [kallenberg2021],
Theorem A1.2 (i)). -/
theorem MeasureTheory.AnalyticSet.nullMeasurableSet {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X] {s : Set X} (hs : AnalyticSet s)
    (μ : Measure X) [IsFiniteMeasure μ] : NullMeasurableSet s μ := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact nullMeasurableSet_empty
  have : ∀ m : ℕ, ∃ n : ℕ → ℕ,
      μ (range f) ≤ μ (f '' {x | ∀ i, x i ≤ n i}) + (m : ℝ≥0∞)⁻¹ :=
    fun m => Kallenberg.Internal.Measure.exists_box_measure_range_le_add μ hf
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top m))
  choose n hn using this
  let K : ℕ → Set X := fun m => f '' {x | ∀ i, x i ≤ n m i}
  have hMm : MeasurableSet (⋃ m, K m) := MeasurableSet.iUnion fun m =>
    ((Kallenberg.Internal.Measure.isCompact_box (n m)).image hf).isClosed.measurableSet
  have hMs : (⋃ m, K m) ⊆ range f := iUnion_subset fun m => image_subset_range _ _
  have hMμ : μ (range f) ≤ μ (⋃ m, K m) :=
    Kallenberg.Internal.Measure.measure_le_iUnion_of_le_add_inv μ hn
  have hae : (⋃ m, K m) =ᵐ[μ] range f := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · rw [sdiff_eq_empty.2 hMs, measure_empty]
    · exact Kallenberg.Internal.Measure.measure_sdiff_eq_zero_of_le μ hMm hMs hMμ
  exact hMm.nullMeasurableSet.congr hae

namespace Kallenberg.Internal.Measure

/-- A set measurable for the σ-algebra generated by `C` is already measurable for the σ-algebra
generated by some countable subfamily of `C`. -/
theorem exists_countable_subset_measurableSet_generateFrom {α : Type*} {C : Set (Set α)}
    {s : Set α} (hs : MeasurableSet[MeasurableSpace.generateFrom C] s) :
    ∃ D ⊆ C, D.Countable ∧ MeasurableSet[MeasurableSpace.generateFrom D] s := by
  change MeasurableSpace.GenerateMeasurable C s at hs
  induction hs with
  | basic t ht =>
    exact ⟨{t}, singleton_subset_iff.2 ht, countable_singleton t,
      MeasurableSpace.measurableSet_generateFrom rfl⟩
  | empty =>
    exact ⟨∅, empty_subset _, countable_empty,
      @MeasurableSet.empty _ (MeasurableSpace.generateFrom ∅)⟩
  | compl t _ ih =>
    obtain ⟨D, hDC, hD, ht⟩ := ih
    exact ⟨D, hDC, hD, ht.compl⟩
  | iUnion f _ ih =>
    choose D hDC hD hf using ih
    refine ⟨⋃ n, D n, iUnion_subset hDC, countable_iUnion hD, MeasurableSet.iUnion fun n => ?_⟩
    exact MeasurableSpace.generateFrom_mono (subset_iUnion D n) _ (hf n)

/-- Countable coding of a product-measurable set: a measurable set in `Ω × S` is the preimage of
a measurable set of `(ℕ → Bool) × S` under `φ × id` for some measurable `φ : Ω → ℕ → Bool`. -/
theorem exists_measurable_coding_prod {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {A : Set (Ω × S)} (hA : MeasurableSet A) :
    ∃ φ : Ω → ℕ → Bool, Measurable φ ∧ ∃ B : Set ((ℕ → Bool) × S), MeasurableSet B ∧
      Prod.map φ id ⁻¹' B = A := by
  classical
  have hA': MeasurableSet[MeasurableSpace.generateFrom
      (image2 (· ×ˢ ·) {s : Set Ω | MeasurableSet s} {t : Set S | MeasurableSet t})] A := by
    rw [generateFrom_prod]; exact hA
  obtain ⟨D, hDC, hDc, hAD⟩ := exists_countable_subset_measurableSet_generateFrom hA'
  obtain ⟨r, hr⟩ := (hDc.insert (univ : Set (Ω × S))).exists_eq_range (insert_nonempty _ _)
  have hrC : ∀ j, ∃ F : Set Ω, ∃ T : Set S, MeasurableSet F ∧ MeasurableSet T ∧
      r j = F ×ˢ T := by
    intro j
    have : r j ∈ insert univ D := hr ▸ mem_range_self j
    rcases this with h | h
    · exact ⟨univ, univ, MeasurableSet.univ, MeasurableSet.univ, h.trans univ_prod_univ.symm⟩
    · obtain ⟨F, hF, T, hT, hFT⟩ := hDC h
      exact ⟨F, T, hF, hT, hFT.symm⟩
  choose F T hF hT hFT using hrC
  let φ : Ω → ℕ → Bool := fun ω j => decide (ω ∈ F j)
  have hφ : Measurable φ := by
    refine Measurable.of_eval fun j => measurable_to_bool ?_
    convert hF j
    ext ω
    simp [φ]
  refine ⟨φ, hφ, ?_⟩
  have hgen : MeasurableSpace.generateFrom D ≤
      MeasurableSpace.comap (Prod.map φ id) inferInstance := by
    refine MeasurableSpace.generateFrom_le fun t ht => ?_
    have : t ∈ range r := hr ▸ mem_insert_of_mem _ ht
    obtain ⟨j, rfl⟩ := this
    refine ⟨{b : ℕ → Bool | b j = true} ×ˢ T j, ?_, ?_⟩
    · have hj : MeasurableSet {b : ℕ → Bool | b j = true} :=
        (measurable_pi_apply (X := fun _ : ℕ => Bool) j) (measurableSet_singleton true)
      exact hj.prod (hT j)
    · rw [hFT j]
      ext ⟨ω, s⟩
      simp [φ]
  obtain ⟨B, hB, hAB⟩ := hgen A hAD
  exact ⟨B, hB, hAB⟩

end Kallenberg.Internal.Measure

/-- [kallenberg2021], Theorem A1.2 (i): the projection onto `Ω` of a product-measurable subset
of `Ω × S`, with `S` standard Borel, is null-measurable for every finite measure on `Ω`. -/
theorem MeasureTheory.nullMeasurableSet_fst_image_of_standardBorelSpace {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S] {A : Set (Ω × S)}
    (hA : MeasurableSet A) (P : Measure Ω) [IsFiniteMeasure P] :
    NullMeasurableSet (Prod.fst '' A) P := by
  obtain ⟨φ, hφ, B, hB, hAB⟩ := Kallenberg.Internal.Measure.exists_measurable_coding_prod hA
  have hproj : Prod.fst '' A = φ ⁻¹' (Prod.fst '' B) := by
    rw [← hAB]
    ext ω
    simp
  have han : AnalyticSet (Prod.fst '' B) := hB.analyticSet_image measurable_fst
  rw [hproj]
  exact (han.nullMeasurableSet (P.map φ)).preimage
    (hφ.measurePreserving P).quasiMeasurePreserving

namespace Kallenberg.Internal.Measure

/-- Measurable selection for a compact subset `L` of `Y × ℝ`: the minimum of the compact section
`{t | (y, t) ∈ L}` is a measurable function of `y`, and it lies in the section whenever `y`
belongs to the projection of `L`. -/
theorem exists_measurable_selection_of_isCompact {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {L : Set (Y × ℝ)} (hL : IsCompact L) :
    ∃ ζ : Y → ℝ, Measurable ζ ∧ ∀ y ∈ Prod.fst '' L, (y, ζ y) ∈ L := by
  let sec : Y → Set ℝ := fun y => Prod.snd '' (L ∩ Prod.fst ⁻¹' {y})
  have hsec_mem : ∀ y t, t ∈ sec y ↔ (y, t) ∈ L := by
    intro y t
    constructor
    · rintro ⟨p, ⟨hp, hpy⟩, hpt⟩
      have hpy' : p.1 = y := hpy
      rw [← hpy', ← hpt]
      exact hp
    · intro h
      exact ⟨(y, t), ⟨h, rfl⟩, rfl⟩
  have hsec_c : ∀ y, IsCompact (sec y) := fun y =>
    (hL.inter_right (isClosed_singleton.preimage continuous_fst)).image continuous_snd
  refine ⟨fun y => sInf (sec y), ?_, ?_⟩
  · apply measurable_of_Iic
    intro c
    have hset : (fun y => sInf (sec y)) ⁻¹' Iic c =
        Prod.fst '' (L ∩ Prod.snd ⁻¹' Iic c) ∪ ((Prod.fst '' L)ᶜ ∩ {_y | (0 : ℝ) ≤ c}) := by
      ext y
      simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff]
      by_cases hy : y ∈ Prod.fst '' L
      · have hne : (sec y).Nonempty := by
          obtain ⟨p, hp, hpy⟩ := hy
          exact ⟨p.2, (hsec_mem _ _).2 (by rw [← hpy]; exact hp)⟩
        have hmin := (hsec_c y).sInf_mem hne
        constructor
        · intro hle
          exact Or.inl ⟨(y, sInf (sec y)), ⟨(hsec_mem _ _).1 hmin, hle⟩, rfl⟩
        · rintro (⟨p, ⟨hp, hpc⟩, hpy⟩ | ⟨hy', -⟩)
          · have hyt : (y, p.2) ∈ L := by rw [← hpy]; exact hp
            exact (csInf_le (hsec_c y).bddBelow ((hsec_mem _ _).2 hyt)).trans
              (show p.2 ≤ c from hpc)
          · exact absurd hy hy'
      · have hempty : sec y = ∅ := by
          ext t
          rw [hsec_mem]
          exact ⟨fun h => absurd ⟨(y, t), h, rfl⟩ hy, fun h => by simp at h⟩
        rw [hempty, Real.sInf_empty]
        constructor
        · intro h
          exact Or.inr ⟨hy, h⟩
        · rintro (⟨p, ⟨hp, -⟩, hpy⟩ | ⟨-, h⟩)
          · exact absurd ⟨p, hp, hpy⟩ hy
          · exact h
    rw [hset]
    refine MeasurableSet.union ?_
      ((hL.image continuous_fst).isClosed.measurableSet.compl.inter (MeasurableSet.const _))
    exact ((hL.inter_right (isClosed_Iic.preimage continuous_snd)).image
      continuous_fst).isClosed.measurableSet
  · rintro y ⟨p, hp, rfl⟩
    have hne : (sec p.1).Nonempty := ⟨p.2, (hsec_mem _ _).2 hp⟩
    exact (hsec_mem _ _).1 ((hsec_c p.1).sInf_mem hne)

/-- Almost-everywhere measurable selection on the range of a continuous map `h` from the Baire
space into `Y × ℝ`: for a finite measure `Q` on `Y`, some measurable `ζ` selects a point of the
section of `range h` over `y`, for `Q`-almost every `y` in the projection of `range h`. -/
theorem exists_measurable_selection_ae_of_continuous {Y : Type*} [TopologicalSpace Y]
    [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y] (Q : Measure Y) [IsFiniteMeasure Q]
    {h : (ℕ → ℕ) → Y × ℝ} (hh : Continuous h) :
    ∃ ζ : Y → ℝ, Measurable ζ ∧ ∀ᵐ y ∂Q, y ∈ Prod.fst '' range h → (y, ζ y) ∈ range h := by
  classical
  have hf : Continuous (Prod.fst ∘ h) := continuous_fst.comp hh
  have : ∀ m : ℕ, ∃ n : ℕ → ℕ, Q (range (Prod.fst ∘ h)) ≤
      Q ((Prod.fst ∘ h) '' {x | ∀ i, x i ≤ n i}) + (m : ℝ≥0∞)⁻¹ :=
    fun m => exists_box_measure_range_le_add Q hf
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top m))
  choose n hn using this
  let L : ℕ → Set (Y × ℝ) := fun m => h '' {x | ∀ i, x i ≤ n m i}
  have hLc : ∀ m, IsCompact (L m) := fun m => (isCompact_box (n m)).image hh
  have hLB : ∀ m, L m ⊆ range h := fun m => image_subset_range _ _
  choose ζ hζm hζ using fun m => exists_measurable_selection_of_isCompact (hLc m)
  let P : ℕ → Set Y := fun m => Prod.fst '' L m
  have hPm : ∀ m, MeasurableSet (P m) := fun m =>
    ((hLc m).image continuous_fst).isClosed.measurableSet
  have hMm : MeasurableSet (⋃ m, P m) := MeasurableSet.iUnion hPm
  let p : ℕ → Y → Prop := fun m y => y ∈ P m ∨ y ∉ ⋃ m, P m
  have hp : ∀ y, ∃ m, p m y := by
    intro y
    by_cases hy : y ∈ ⋃ m, P m
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hy
      exact ⟨m, Or.inl hm⟩
    · exact ⟨0, Or.inr hy⟩
  have hpm : ∀ m, MeasurableSet {y | p m y} := fun m => (hPm m).union hMm.compl
  refine ⟨fun y => ζ (Nat.find (hp y)) y, Measurable.find hζm hpm hp, ?_⟩
  have hMs : (⋃ m, P m) ⊆ Prod.fst '' range h := iUnion_subset fun m => image_mono (hLB m)
  have hle : Q (Prod.fst '' range h) ≤ Q (⋃ m, P m) := by
    rw [← range_comp]
    refine measure_le_iUnion_of_le_add_inv Q fun m => ?_
    have := hn m
    rwa [image_comp] at this
  have hnull : Q (Prod.fst '' range h \ ⋃ m, P m) = 0 :=
    measure_sdiff_eq_zero_of_le Q hMm hMs hle
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with y hy hyB
  have hyM : y ∈ ⋃ m, P m := by
    by_contra hyM
    exact hy ⟨hyB, hyM⟩
  rcases Nat.find_spec (hp y) with hPy | hnot
  · exact hLB _ (hζ _ y hPy)
  · exact absurd hyM hnot

end Kallenberg.Internal.Measure

/-- [kallenberg2021], Theorem A1.2 (ii): for a product-measurable subset `A` of `Ω × S`, with
`S` standard Borel and nonempty, and a finite measure `P` on `Ω`, there is a measurable
`ξ : Ω → S` with `(ω, ξ ω) ∈ A` for `P`-almost every `ω` in the projection of `A`. -/
theorem MeasureTheory.exists_measurable_selection_ae_of_standardBorelSpace {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {A : Set (Ω × S)} (hA : MeasurableSet A) (P : Measure Ω) [IsFiniteMeasure P] :
    ∃ ξ : Ω → S, Measurable ξ ∧ ∀ᵐ ω ∂P, ω ∈ Prod.fst '' A → (ω, ξ ω) ∈ A := by
  obtain ⟨φ, hφ, B, hB, hAB⟩ := Kallenberg.Internal.Measure.exists_measurable_coding_prod hA
  let e : S → ℝ := embeddingReal S
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal S
  obtain ⟨g, hg, hge⟩ := he.exists_measurable_extend measurable_id fun _ => inferInstance
  have hge' : ∀ s, g (e s) = s := fun s => congrFun hge s
  let B' : Set ((ℕ → Bool) × ℝ) := Prod.map id g ⁻¹' B
  have hB' : MeasurableSet B' := (measurable_id.prodMap hg) hB
  have hmemB' : ∀ ω s, (ω, s) ∈ A → (φ ω, e s) ∈ B' := by
    intro ω s hωs
    rw [← hAB] at hωs
    show (φ ω, g (e s)) ∈ B
    rw [hge']
    exact hωs
  have hmemA : ∀ ω t, (φ ω, t) ∈ B' → (ω, g t) ∈ A := by
    intro ω t ht
    rw [← hAB]
    exact ht
  have hB'an : AnalyticSet B' := by
    simpa using hB'.analyticSet_image measurable_id
  rw [AnalyticSet] at hB'an
  rcases hB'an with hempty | ⟨h, hh, hrange⟩
  · refine ⟨fun _ => Classical.arbitrary S, measurable_const, ae_of_all _ ?_⟩
    rintro ω ⟨p, hpA, hpω⟩
    have hp := hmemB' p.1 p.2 hpA
    rw [hempty] at hp
    exact absurd hp (notMem_empty _)
  · obtain ⟨ζ, hζm, hζ⟩ :=
      Kallenberg.Internal.Measure.exists_measurable_selection_ae_of_continuous (P.map φ) hh
    refine ⟨fun ω => g (ζ (φ ω)), hg.comp (hζm.comp hφ), ?_⟩
    filter_upwards [ae_of_ae_map hφ.aemeasurable hζ] with ω hω hωA
    obtain ⟨p, hpA, hpω⟩ := hωA
    have hpA' : (ω, p.2) ∈ A := by rw [← hpω]; exact hpA
    have h1 : φ ω ∈ Prod.fst '' range h :=
      ⟨(φ ω, e p.2), by rw [hrange]; exact hmemB' ω p.2 hpA', rfl⟩
    have h2 := hω h1
    rw [hrange] at h2
    exact hmemA ω _ h2

-- p6-conv helpers

namespace Kallenberg.Internal.Measure

/-- The sum of two left-invariant measures is left-invariant. -/
theorem conv_isAddLeftInvariant_add {G : Type*} [MeasurableSpace G] [Add G] [MeasurableAdd G]
    (μ ν : Measure G) [μ.IsAddLeftInvariant] [ν.IsAddLeftInvariant] :
    (μ + ν).IsAddLeftInvariant :=
  ⟨fun g => by
    rw [Measure.map_add _ _ (measurable_const_add g), map_add_left_eq_self,
      map_add_left_eq_self]⟩

/-- On `G × H`, the sum over `h : H` of copies of a left-invariant measure `ν` on `G` placed
on the horizontal fibres `G × {h}` is left-invariant (it need not be s-finite). -/
theorem conv_isAddLeftInvariant_sum_map_prodMk_right {G H : Type*} [MeasurableSpace G]
    [MeasurableSpace H] [AddGroup G] [AddGroup H] [MeasurableAdd G] [MeasurableAdd (G × H)]
    (ν : Measure G) [ν.IsAddLeftInvariant] :
    (Measure.sum fun h : H => ν.map fun x => (x, h)).IsAddLeftInvariant := by
  refine ⟨fun a => ?_⟩
  rw [Measure.map_sum (measurable_const_add a).aemeasurable]
  have key : ∀ h : H, (ν.map fun x => (x, h)).map (a + ·) = ν.map fun x => (x, a.2 + h) := by
    intro h
    rw [Measure.map_map (measurable_const_add a) measurable_prodMk_right]
    conv_rhs => rw [← map_add_left_eq_self ν a.1,
      Measure.map_map measurable_prodMk_right (measurable_const_add a.1)]
    rfl
  simp_rw [key]
  exact Measure.sum_comp_equiv (Equiv.addLeft a.2) fun h => ν.map fun x => (x, h)

/-- On `G × H`, the sum over `x : G` of copies of a left-invariant measure `ν` on `H` placed
on the vertical fibres `{x} × H` is left-invariant (it need not be s-finite). -/
theorem conv_isAddLeftInvariant_sum_map_prodMk_left {G H : Type*} [MeasurableSpace G]
    [MeasurableSpace H] [AddGroup G] [AddGroup H] [MeasurableAdd H] [MeasurableAdd (G × H)]
    (ν : Measure H) [ν.IsAddLeftInvariant] :
    (Measure.sum fun x : G => ν.map (Prod.mk x)).IsAddLeftInvariant := by
  refine ⟨fun a => ?_⟩
  rw [Measure.map_sum (measurable_const_add a).aemeasurable]
  have key : ∀ x : G, (ν.map (Prod.mk x)).map (a + ·) = ν.map (Prod.mk (a.1 + x)) := by
    intro x
    rw [Measure.map_map (measurable_const_add a) measurable_prodMk_left]
    conv_rhs => rw [← map_add_left_eq_self ν a.2,
      Measure.map_map measurable_prodMk_left (measurable_const_add a.2)]
    rfl
  simp_rw [key]
  exact Measure.sum_comp_equiv (Equiv.addLeft a.1) fun x => ν.map (Prod.mk x)

/-- Counterexample data for the density formula of [kallenberg2021], Lemma 1.30 (ii), when the
invariant measure is not s-finite. On `ℝ × ℝ`, `lam` is the sum of Lebesgue measure on all
horizontal lines and on all vertical lines (translation invariant, not s-finite); `f` is the
indicator of the vertical segment `{0} × [0,1]` and `g` that of the horizontal segment
`[0,1] × {0}`. Then `f · lam` and `g · lam` are finite (both are length measure on a segment),
their convolution (Lebesgue measure on the unit square) is nonzero, but both section integrals
vanish identically, since each integrand is supported in a single point. -/
theorem conv_withDensity_counterexample :
    ∃ (lam : Measure (ℝ × ℝ)) (f g : ℝ × ℝ → ℝ≥0∞),
      lam.IsAddLeftInvariant ∧ Measurable f ∧ Measurable g ∧
      IsFiniteMeasure (lam.withDensity f) ∧ IsFiniteMeasure (lam.withDensity g) ∧
      (lam.withDensity f).conv (lam.withDensity g) ≠ 0 ∧
      (∀ s, ∫⁻ t, f (s - t) * g t ∂lam = 0) ∧ (∀ s, ∫⁻ t, f t * g (s - t) ∂lam = 0) := by
  obtain ⟨lamH, hlamH⟩ : ∃ m : Measure (ℝ × ℝ),
      m = Measure.sum fun y : ℝ => (volume : Measure ℝ).map fun x => (x, y) := ⟨_, rfl⟩
  obtain ⟨lamV, hlamV⟩ : ∃ m : Measure (ℝ × ℝ),
      m = Measure.sum fun x : ℝ => (volume : Measure ℝ).map (Prod.mk x) := ⟨_, rfl⟩
  have hH : ∀ E, MeasurableSet E → lamH E = ∑' y, volume ((fun x : ℝ => (x, y)) ⁻¹' E) := by
    intro E hE
    rw [hlamH, Measure.sum_apply _ hE]
    exact tsum_congr fun y => Measure.map_apply measurable_prodMk_right hE
  have hV : ∀ E, MeasurableSet E → lamV E = ∑' x, volume (Prod.mk x ⁻¹' E) := by
    intro E hE
    rw [hlamV, Measure.sum_apply _ hE]
    exact tsum_congr fun x => Measure.map_apply measurable_prodMk_left hE
  have hpt : ∀ p : ℝ × ℝ, (lamH + lamV) {p} = 0 := by
    intro p
    rw [Measure.add_apply, hH _ (measurableSet_singleton p), hV _ (measurableSet_singleton p)]
    have h1 : ∀ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹' {p}) = 0 := fun y =>
      measure_mono_null (fun x hx => by
        simp only [mem_preimage, mem_singleton_iff] at hx ⊢
        subst hx
        rfl) (Real.volume_singleton (a := p.1))
    have h2 : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p}) = 0 := fun x =>
      measure_mono_null (fun y hy => by
        simp only [mem_preimage, mem_singleton_iff] at hy ⊢
        subst hy
        rfl) (Real.volume_singleton (a := p.2))
    simp only [h1, h2, tsum_zero, add_zero]
  have hVset : MeasurableSet ({0} ×ˢ Icc 0 1 : Set (ℝ × ℝ)) :=
    (measurableSet_singleton 0).prod measurableSet_Icc
  have hSset : MeasurableSet (Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ)) :=
    measurableSet_Icc.prod (measurableSet_singleton 0)
  have hlamVset : (lamH + lamV) ({0} ×ˢ Icc 0 1) = 1 := by
    rw [Measure.add_apply, hH _ hVset, hV _ hVset]
    have h1 : ∀ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹' ({0} ×ˢ Icc 0 1)) = 0 := fun y =>
      measure_mono_null (fun x hx => by
        simp only [mem_preimage, mem_prod] at hx
        exact hx.1) (Real.volume_singleton (a := 0))
    simp only [h1, tsum_zero, zero_add]
    rw [tsum_eq_single 0 fun x hx => by
        rw [mk_preimage_prod_right_eq_empty (s := ({0} : Set ℝ)) (t := Icc (0 : ℝ) 1)
          (by simpa using hx), measure_empty],
      mk_preimage_prod_right (mem_singleton 0), Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hlamSset : (lamH + lamV) (Icc 0 1 ×ˢ {0}) = 1 := by
    rw [Measure.add_apply, hH _ hSset, hV _ hSset]
    have h2 : ∀ x : ℝ, volume (Prod.mk x ⁻¹' (Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ))) = 0 := fun x =>
      measure_mono_null (fun y hy => by
        simp only [mem_preimage, mem_prod] at hy
        exact hy.2) (Real.volume_singleton (a := 0))
    simp only [h2, tsum_zero, add_zero]
    rw [tsum_eq_single 0 fun y hy => by
        rw [mk_preimage_prod_left_eq_empty (s := Icc (0 : ℝ) 1) (t := ({0} : Set ℝ))
          (by simpa using hy), measure_empty],
      mk_preimage_prod_left (mem_singleton 0), Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hinv : (lamH + lamV).IsAddLeftInvariant := by
    have := conv_isAddLeftInvariant_sum_map_prodMk_right (H := ℝ) (volume : Measure ℝ)
    have := conv_isAddLeftInvariant_sum_map_prodMk_left (G := ℝ) (volume : Measure ℝ)
    rw [hlamH, hlamV]
    exact conv_isAddLeftInvariant_add _ _
  have hfinV : IsFiniteMeasure
      ((lamH + lamV).withDensity (({0} ×ˢ Icc 0 1 : Set (ℝ × ℝ)).indicator 1)) := by
    rw [withDensity_indicator_one hVset]
    exact ⟨by rw [Measure.restrict_apply_univ, hlamVset]; exact ENNReal.one_lt_top⟩
  have hfinS : IsFiniteMeasure
      ((lamH + lamV).withDensity ((Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ)).indicator 1)) := by
    rw [withDensity_indicator_one hSset]
    exact ⟨by rw [Measure.restrict_apply_univ, hlamSset]; exact ENNReal.one_lt_top⟩
  refine ⟨lamH + lamV, ({0} ×ˢ Icc 0 1 : Set (ℝ × ℝ)).indicator 1,
    (Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ)).indicator 1, hinv, measurable_one.indicator hVset,
    measurable_one.indicator hSset, hfinV, hfinS, ?_, ?_, ?_⟩
  · intro h0
    have h := congrArg (fun m : Measure (ℝ × ℝ) => m univ) h0
    simp only [Measure.coe_zero, Pi.zero_apply] at h
    rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ, preimage_univ,
      ← univ_prod_univ, Measure.prod_prod, withDensity_indicator_one hVset,
      withDensity_indicator_one hSset, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      hlamVset, hlamSset, one_mul] at h
    exact one_ne_zero h
  · intro s
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [compl_mem_ae_iff.2 (hpt (s.1, 0))] with t ht
    simp only [mem_compl_iff, mem_singleton_iff] at ht
    simp only [Pi.zero_apply]
    by_cases h2 : t ∈ (Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ))
    · by_cases h1 : s - t ∈ ({0} ×ˢ Icc 0 1 : Set (ℝ × ℝ))
      · exfalso
        apply ht
        simp only [mem_prod, mem_singleton_iff, Prod.fst_sub] at h1 h2
        refine Prod.ext ?_ ?_
        · show t.1 = s.1
          linarith [h1.1]
        · exact h2.2
      · simp [h1]
    · simp [h2]
  · intro s
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [compl_mem_ae_iff.2 (hpt (0, s.2))] with t ht
    simp only [mem_compl_iff, mem_singleton_iff] at ht
    simp only [Pi.zero_apply]
    by_cases h1 : t ∈ ({0} ×ˢ Icc 0 1 : Set (ℝ × ℝ))
    · by_cases h2 : s - t ∈ (Icc 0 1 ×ˢ {0} : Set (ℝ × ℝ))
      · exfalso
        apply ht
        simp only [mem_prod, mem_singleton_iff, Prod.snd_sub] at h1 h2
        refine Prod.ext ?_ ?_
        · exact h1.1
        · show t.2 = s.2
          linarith [h2.2]
      · simp [h2]
    · simp [h1]

/-- [kallenberg2021], Lemma 1.30 (ii), counterexample without s-finiteness of the invariant measure:
the density formula for convolutions fails (in both of its forms) for a translation-invariant
measure on `ℝ × ℝ` that is not s-finite, even though `μ = f · lam` and `ν = g · lam` are finite. The
negated statement is at universe `0`. -/
theorem conv_not_forall_withDensity_eq_lintegral :
    ¬ ∀ (G : Type) [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
      (μ ν lam : Measure G) [SigmaFinite μ] [SigmaFinite ν] [lam.IsAddLeftInvariant]
      (f g : G → ℝ≥0∞), Measurable f → Measurable g → μ = lam.withDensity f →
      ν = lam.withDensity g →
      μ.conv ν = lam.withDensity (fun s => ∫⁻ t, f (s - t) * g t ∂lam) ∧
        μ.conv ν = lam.withDensity (fun s => ∫⁻ t, f t * g (s - t) ∂lam) := by
  intro h
  obtain ⟨lam, f, g, hinv, hf, hg, hfin1, hfin2, hne, h1, -⟩ := conv_withDensity_counterexample
  have heq := (h (ℝ × ℝ) (lam.withDensity f) (lam.withDensity g) lam f g hf hg rfl rfl).1
  apply hne
  rw [heq]
  simp only [h1]
  exact withDensity_zero

end Kallenberg.Internal.Measure

-- r2 helpers

namespace Kallenberg.Internal.Measure

section R2Lusin

/-- Lusin's theorem, closed-set form (used for [kallenberg2021], Lemma 1.39): for a finite
weakly regular measure, a measurable map into a second-countable space is continuous on a
closed set whose complement has arbitrarily small measure. -/
theorem exists_isClosed_measure_compl_lt_continuousOn {α β : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β]
    [SecondCountableTopology β] [MeasurableSpace β] [OpensMeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ] [μ.WeaklyRegular] {f : α → β} (hf : Measurable f)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ F, IsClosed F ∧ μ Fᶜ < ε ∧ ContinuousOn f F := by
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis β
  have : Countable B := hBc.to_subtype
  obtain ⟨δ, hδpos, hδ⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.half_pos hε).ne' B
  have hV : ∀ t : B, ∃ V, f ⁻¹' (t : Set β) ⊆ V ∧ IsOpen V ∧ μ (V \ f ⁻¹' t) < δ t := by
    intro t
    obtain ⟨V, hsub, hVo, -, hVlt⟩ := (hf (hB.isOpen t.2).measurableSet).exists_isOpen_sdiff_lt
      (measure_ne_top μ _) (hδpos t).ne'
    exact ⟨V, hsub, hVo, hVlt⟩
  choose V hfV hVo hVμ using hV
  set E := ⋃ t : B, V t \ f ⁻¹' (t : Set β) with hE
  have hEm : MeasurableSet E := MeasurableSet.iUnion fun t =>
    (hVo t).measurableSet.diff (hf (hB.isOpen t.2).measurableSet)
  have hEμ : μ E < ε / 2 := by
    calc μ E ≤ ∑' t, μ (V t \ f ⁻¹' (t : Set β)) := measure_iUnion_le _
      _ ≤ ∑' t, δ t := ENNReal.tsum_le_tsum fun t => (hVμ t).le
      _ < ε / 2 := hδ
  obtain ⟨F, hFE, hFc, hFμ⟩ := hEm.compl.exists_isClosed_sdiff_lt (measure_ne_top μ _)
    (ENNReal.half_pos hε).ne'
  refine ⟨F, hFc, ?_, ?_⟩
  · have hsub : Fᶜ ⊆ E ∪ (Eᶜ \ F) := by
      intro x hx
      by_cases h : x ∈ E
      · exact Or.inl h
      · exact Or.inr ⟨h, hx⟩
    calc μ Fᶜ ≤ μ (E ∪ (Eᶜ \ F)) := measure_mono hsub
      _ ≤ μ E + μ (Eᶜ \ F) := measure_union_le _ _
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hEμ hFμ
      _ = ε := ENNReal.add_halves ε
  · rw [hB.continuousOn_iff]
    intro t ht
    refine ⟨V ⟨t, ht⟩, hVo _, ?_⟩
    ext x
    constructor
    · rintro ⟨hx, hxF⟩
      exact ⟨hfV ⟨t, ht⟩ hx, hxF⟩
    · rintro ⟨hx, hxF⟩
      refine ⟨?_, hxF⟩
      by_contra hn
      exact hFE hxF (mem_iUnion.2 ⟨⟨t, ht⟩, hx, hn⟩)

/-- Lusin's theorem with a global continuous approximant ([kallenberg2021], Lemma 1.39): on a
normal space with a finite weakly regular measure, a measurable real function agrees with a
continuous function outside a set of arbitrarily small measure (Tietze extension of the
closed-set form). -/
theorem exists_continuousMap_measure_ne_lt {α : Type*} [TopologicalSpace α] [NormalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    [μ.WeaklyRegular] {f : α → ℝ} (hf : Measurable f) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : C(α, ℝ), μ {x | g x ≠ f x} < ε := by
  obtain ⟨F, hFc, hFμ, hfF⟩ := exists_isClosed_measure_compl_lt_continuousOn μ hf hε
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hFc ⟨F.domRestrict f, hfF.domRestrict⟩
  refine ⟨g, lt_of_le_of_lt (measure_mono ?_) hFμ⟩
  intro x hx hxF
  exact hx (congrArg (fun h : C(F, ℝ) => h ⟨x, hxF⟩) hg)

end R2Lusin

end Kallenberg.Internal.Measure
