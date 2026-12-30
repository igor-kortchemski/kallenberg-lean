/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.ChartTransfer
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # Auxiliary results: Measurable choice of chart segments

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`: a
countable family of open sets on which the stopped martingale problem is well posed, with a
measurable choice of one of them for every initial point, and the Markov kernel of the corresponding
stopped solutions. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

open ChartTransfer SpliceMartingale

/-- Let the open sets `V n` have their closure in the open sets `U n`, and let `i z` be the least
`n` with `z ∈ V n`, for `z` near a point `x` of some `V j`. Then `x` has a neighbourhood that is
contained in `U (i z)` for all its points `z`. -/
private lemma exists_nhds_subset {X : Type*} [TopologicalSpace X] {U V : ℕ → Set X} (hU : ∀ n, IsOpen (U n)) (hV : ∀ n, IsOpen (V n))
    (hVU : ∀ n, closure (V n) ⊆ U n) {i : X → ℕ} {x : X} {j : ℕ} (hj : x ∈ V j) (hi : ∀ z ∈ V j, z ∈ V (i z) ∧ i z ≤ j) :
    ∃ W ∈ 𝓝 x, ∀ z ∈ W, W ⊆ U (i z) := by
  classical
  have h1 (n : ℕ) : ∃ O ∈ 𝓝 x, (x ∈ closure (V n) → O ⊆ U n) ∧ (x ∉ closure (V n) → Disjoint O (V n)) := by
    by_cases h : x ∈ closure (V n)
    · exact ⟨U n, (hU n).mem_nhds (hVU n h), fun _ ↦ subset_rfl, fun h' ↦ absurd h h'⟩
    · exact ⟨(closure (V n))ᶜ, isClosed_closure.isOpen_compl.mem_nhds h, fun h' ↦ absurd h' h,
        fun _ ↦ Set.disjoint_left.2 fun y hy hy' ↦ hy (subset_closure hy')⟩
  choose O hO hOU hOV using h1
  refine ⟨V j ∩ ⋂ n ∈ Finset.range (j + 1), O n,
    inter_mem ((hV j).mem_nhds hj) ((biInter_finset_mem _).2 fun n _ ↦ hO n), fun z hz ↦ ?_⟩
  obtain ⟨h2, h3⟩ := hi z hz.1
  have h4 : i z ∈ Finset.range (j + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le h3)
  have h5 : x ∈ closure (V (i z)) := by
    by_contra h
    exact Set.disjoint_left.1 (hOV _ h) (Set.mem_iInter₂.1 hz.2 _ h4) h2
  exact fun y hy ↦ hOU _ h5 (Set.mem_iInter₂.1 hy.2 _ h4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

omit [MeasurableSpace S] [BorelSpace S] in
/-- There are countably many open sets `U n`, with closure in `S`, a measurable choice `i x` of one
of them for every point `x`, and a Markov kernel `k` whose law at `x` solves the martingale problem
up to the exit from `U (i x)` or the time `1`, starts from `x`, and is stopped at that time. Every
point of `S` has a neighbourhood that is contained in the sets chosen for all its points. -/
theorem AtlasKernel.atlas (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b) [Nonempty S] :
    ∃ (U : ℕ → Set (OnePoint S)) (i : OnePoint S → ℕ) (k : Kernel (OnePoint S) C(ℝ≥0, OnePoint S)), Measurable i ∧ IsMarkovKernel k ∧
      (∀ n, IsOpen (U n) ∧ OnePoint.infty ∉ closure (U n)) ∧ (∀ x : S, ∃ W ∈ 𝓝 (x : OnePoint S), ∀ z ∈ W, W ⊆ U (i z)) ∧
      ∀ x : S, IsPiece D a c (cut (U (i x)) 1) (k x) ∧
        ∀ᵐ p ∂k x, p 0 = ↑x ∧ stop (U (i x)) 1 p = p ∧ ∀ t, p t ∈ closure (U (i x)) := by
  classical
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  choose U₀ hUo hxU hUi hk using patch D a c hc hn
  choose κ₀ hκm hκ _ using fun x ↦ hk x 1
  -- the cores
  have h1 (x : S) : ∃ V : Set (OnePoint S), IsOpen V ∧ ↑x ∈ V ∧ closure V ⊆ U₀ x := by
    obtain ⟨T, hT, hTc, hTU⟩ := exists_mem_nhds_isClosed_subset ((hUo x).mem_nhds (hxU x))
    exact ⟨interior T, isOpen_interior, mem_interior_iff_mem_nhds.2 hT, (closure_minimal interior_subset hTc).trans hTU⟩
  choose V₀ hVo hxV hVU using h1
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.countable_cover_nhds (f := fun x : S ↦ ((↑) : S → OnePoint S) ⁻¹' V₀ x)
    fun x ↦ ((hVo x).preimage OnePoint.continuous_coe).mem_nhds (hxV x)
  have hcov (x : S) : ∃ y ∈ T, (x : OnePoint S) ∈ V₀ y := by
    have h2 : x ∈ ⋃ y ∈ T, ((↑) : S → OnePoint S) ⁻¹' V₀ y := hT ▸ Set.mem_univ x
    simpa using h2
  have hTne : T.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty S›
    obtain ⟨y, hy, -⟩ := hcov x
    exact ⟨y, hy⟩
  obtain ⟨e, he⟩ := hTc.exists_eq_range hTne
  -- the least index of a core that contains the point, and `0` at infinity
  have hex (z : OnePoint S) : ∃ n, z ∈ V₀ (e n) ∨ z = OnePoint.infty := by
    induction z using OnePoint.rec with
    | infty => exact ⟨0, .inr rfl⟩
    | coe x =>
      obtain ⟨y, hy, h2⟩ := hcov x
      rw [he] at hy
      obtain ⟨n, rfl⟩ := hy
      exact ⟨n, .inl h2⟩
  let i : OnePoint S → ℕ := fun z ↦ Nat.find (hex z)
  have hi : Measurable i := measurable_find hex fun n ↦ (hVo (e n)).measurableSet.union (measurableSet_singleton OnePoint.infty)
  have hiV (x : S) : (x : OnePoint S) ∈ V₀ (e (i x)) := (Nat.find_spec (hex x)).resolve_right (OnePoint.coe_ne_infty x)
  have hVU' (n : ℕ) : V₀ (e n) ⊆ U₀ (e n) := subset_closure.trans (hVU _)
  let k : Kernel (OnePoint S) C(ℝ≥0, OnePoint S) :=
    ⟨fun z ↦ κ₀ (e (i z)) z,
      (measurable_from_prod_countable_right (f := fun q : ℕ × OnePoint S ↦ κ₀ (e q.1) q.2) fun n ↦ (κ₀ (e n)).measurable).comp
        (hi.prodMk measurable_id)⟩
  have hkm : IsMarkovKernel k := ⟨fun z ↦ (hκm (e (i z))).isProbabilityMeasure z⟩
  refine ⟨fun n ↦ U₀ (e n), i, k, hi, hkm, fun n ↦ ⟨hUo _, hUi _⟩, fun x ↦ ?_, fun x ↦ hκ (e (i x)) x (hVU' _ (hiV x))⟩
  refine exists_nhds_subset (V := fun n ↦ V₀ (e n)) (fun n ↦ hUo _) (fun n ↦ hVo _) (fun n ↦ hVU _) (hiV x) fun z hz ↦ ?_
  have hz' : z ≠ OnePoint.infty := fun h ↦ hUi _ (subset_closure (hVU' _ (h ▸ hz)))
  exact ⟨(Nat.find_spec (hex z)).resolve_right hz', Nat.find_min' (hex z) (.inl hz)⟩

end Kallenberg.Internal.StochasticGeometry
