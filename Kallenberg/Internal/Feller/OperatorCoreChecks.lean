/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Mathlib.Topology.Sequences

/-! # Auxiliary results: closable operators and cores, in terms of sequences

Lemmas for the proofs of the statements of `Kallenberg.Feller.Core`. -/

@[expose] public section

open Filter
open scoped Topology

namespace Kallenberg.Internal.Feller

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The graph of the restriction of a partial linear map `A` to a submodule `D` consists of the
pairs `(f, g)` in the graph of `A` whose first coordinate lies in `D`. -/
theorem mem_graph_domRestrict_iff {A : E →ₗ.[ℝ] E} {D : Submodule ℝ E} {f g : E} :
    (f, g) ∈ (A.domRestrict D).graph ↔ f ∈ D ∧ (f, g) ∈ A.graph := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (LinearPMap.mem_graph_iff' (A.domRestrict D)).mp h
    simp only [Prod.mk.injEq] at hy
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩
    · rw [← hy1]; exact y.2.1
    · rw [LinearPMap.mem_graph_iff']
      let w : A.domain := ⟨(y : E), y.2.2⟩
      refine ⟨w, ?_⟩
      have hdy : (A.domRestrict D) y = A w :=
        LinearPMap.domRestrict_apply (x := (y : ↥(D ⊓ A.domain))) (y := w) rfl
      rw [Prod.mk.injEq]
      exact ⟨hy1, hdy.symm.trans hy2⟩
  · rintro ⟨hfD, h⟩
    obtain ⟨z, hz⟩ := (LinearPMap.mem_graph_iff' A).mp h
    simp only [Prod.mk.injEq] at hz
    obtain ⟨hz1, hz2⟩ := hz
    rw [LinearPMap.mem_graph_iff']
    have hfA : f ∈ A.domain := hz1 ▸ z.2
    let x : ↥(D ⊓ A.domain) := ⟨f, hfD, hfA⟩
    let y : A.domain := ⟨f, hfA⟩
    refine ⟨x, ?_⟩
    rw [Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    have hxy : (A.domRestrict D) x = A y := LinearPMap.domRestrict_apply rfl
    have hyz : y = z := by
      apply Subtype.ext
      exact hz1.symm
    rw [hxy, hyz, hz2]

/-- [kallenberg2021], before Lemma 17.8, a check of Mathlib's `LinearPMap.IsClosable`: `A` is
closable iff `f_n → 0` in the domain and `A f_n → g` imply `g = 0`. -/
theorem isClosable_iff_forall_seq {A : E →ₗ.[ℝ] E} :
    A.IsClosable ↔ ∀ (u : ℕ → A.domain) (g : E), Tendsto (fun n ↦ (u n : E)) atTop (𝓝 0) →
      Tendsto (fun n ↦ A (u n)) atTop (𝓝 g) → g = 0 := by
  constructor
  · intro hcl u g hu hg
    obtain ⟨A', hA'⟩ := hcl
    have hmem : ((0 : E), g) ∈ A'.graph := by
      rw [← hA']
      change ((0 : E), g) ∈ (A.graph.topologicalClosure : Set (E × E))
      rw [Submodule.topologicalClosure_coe]
      refine mem_closure_iff_seq_limit.mpr ⟨fun n => ((u n : E), A (u n)), ?_, ?_⟩
      · intro n
        exact A.mem_graph (u n)
      · exact hu.prodMk_nhds hg
    exact A'.graph_fst_eq_zero_snd hmem rfl
  · intro hseq
    classical
    let G := A.graph.topologicalClosure
    have hG : ∀ (x : E × E) (_hx : x ∈ G) (_hx' : x.fst = 0), x.snd = 0 := by
      rintro ⟨x1, x2⟩ hx hx1
      simp only at hx1
      subst hx1
      have hxcl : ((0 : E), x2) ∈ closure (A.graph : Set (E × E)) := by
        change ((0 : E), x2) ∈ (A.graph.topologicalClosure : Set (E × E)) at hx
        rwa [Submodule.topologicalClosure_coe] at hx
      obtain ⟨p, hp_mem, hp_lim⟩ := mem_closure_iff_seq_limit.mp hxcl
      have hmem_graph : ∀ n, ∃ y : A.domain, (y : E) = (p n).1 ∧ A y = (p n).2 :=
        fun n => (LinearPMap.mem_graph_iff A).mp (hp_mem n)
      choose u hu1 hu2 using hmem_graph
      have hp := (Prod.tendsto_iff p (f := atTop) ((0 : E), x2)).mp hp_lim
      have h1 : Tendsto (fun n => (u n : E)) atTop (𝓝 0) := by
        have h := hp.1
        have h' : Tendsto (fun n => (p n).1) atTop (𝓝 (0 : E)) := by simpa using h
        exact h'.congr (fun n => (hu1 n).symm)
      have h2 : Tendsto (fun n => A (u n)) atTop (𝓝 x2) := by
        have h := hp.2
        have h' : Tendsto (fun n => (p n).2) atTop (𝓝 x2) := by simpa using h
        exact h'.congr (fun n => (hu2 n).symm)
      exact hseq u x2 h1 h2
    refine ⟨G.toLinearPMap, ?_⟩
    exact (Submodule.toLinearPMap_graph_eq G hG).symm

/-- [kallenberg2021], before Lemma 17.8, a check of Mathlib's `LinearPMap.HasCore`: let `A` be
closed, and let `D` be a subspace of its domain. Equivalent are: `D` is a core for `A` in Mathlib's
sense; the restriction of `A` to `D` is closable with closure `A`, which is the book's definition;
for each `f` in the domain there are `f_n ∈ D` with `f_n → f` and `A f_n → A f`. -/
theorem hasCore_tfae {A : E →ₗ.[ℝ] E} {D : Submodule ℝ E} (hA : A.IsClosed) (hD : D ≤ A.domain) :
    [A.HasCore D,
      (A.domRestrict D).graph.topologicalClosure = A.graph,
      ∀ f : A.domain, ∃ u : ℕ → D, Tendsto (fun n ↦ (u n : E)) atTop (𝓝 f) ∧
        Tendsto (fun n ↦ A ⟨u n, hD (u n).2⟩) atTop (𝓝 (A f))].TFAE := by
  classical
  have hclosable : (A.domRestrict D).IsClosable :=
    hA.isClosable.leIsClosable LinearPMap.domRestrict_le
  have hgraph : (A.domRestrict D).graph.topologicalClosure = (A.domRestrict D).closure.graph :=
    hclosable.graph_closure_eq_closure_graph
  have h12 : A.HasCore D ↔ (A.domRestrict D).graph.topologicalClosure = A.graph := by
    constructor
    · intro h1
      rw [hgraph, h1.closure_eq]
    · intro h2
      refine ⟨hD, LinearPMap.eq_of_eq_graph ?_⟩
      rw [← hgraph]
      exact h2
  have h23 : ((A.domRestrict D).graph.topologicalClosure = A.graph) →
      (∀ f : A.domain, ∃ u : ℕ → D, Tendsto (fun n ↦ (u n : E)) atTop (𝓝 f) ∧
        Tendsto (fun n ↦ A ⟨u n, hD (u n).2⟩) atTop (𝓝 (A f))) := by
    intro h2 f
    have hmemA : ((f : E), A f) ∈ A.graph := A.mem_graph f
    rw [← h2] at hmemA
    have hxcl : ((f : E), A f) ∈ closure ((A.domRestrict D).graph : Set (E × E)) := by
      change ((f : E), A f) ∈ ((A.domRestrict D).graph.topologicalClosure : Set (E × E)) at hmemA
      rwa [Submodule.topologicalClosure_coe] at hmemA
    obtain ⟨p, hp_mem, hp_lim⟩ := mem_closure_iff_seq_limit.mp hxcl
    have hmemB : ∀ n, ∃ y : (A.domRestrict D).domain,
        (y : E) = (p n).1 ∧ (A.domRestrict D) y = (p n).2 :=
      fun n => (LinearPMap.mem_graph_iff (A.domRestrict D)).mp (hp_mem n)
    choose y hy1 hy2 using hmemB
    let u : ℕ → D := fun n => ⟨(y n : E), (y n).2.1⟩
    refine ⟨u, ?_, ?_⟩
    · have hp := (Prod.tendsto_iff p (f := atTop) ((f : E), A f)).mp hp_lim
      have h' : Tendsto (fun n => (p n).1) atTop (𝓝 (f : E)) := by simpa using hp.1
      exact h'.congr (fun n => (hy1 n).symm)
    · have hp := (Prod.tendsto_iff p (f := atTop) ((f : E), A f)).mp hp_lim
      have h' : Tendsto (fun n => (p n).2) atTop (𝓝 (A f)) := by simpa using hp.2
      refine h'.congr (fun n => ?_)
      rw [← hy2 n]
      let x : ↥(D ⊓ A.domain) := y n
      have hB : (A.domRestrict D) x = A ⟨(y n : E), (y n).2.2⟩ :=
        LinearPMap.domRestrict_apply rfl
      rw [show (A.domRestrict D) (y n) = A ⟨(y n : E), (y n).2.2⟩ from hB]
  have h32 : (∀ f : A.domain, ∃ u : ℕ → D, Tendsto (fun n ↦ (u n : E)) atTop (𝓝 f) ∧
        Tendsto (fun n ↦ A ⟨u n, hD (u n).2⟩) atTop (𝓝 (A f))) →
      (A.domRestrict D).graph.topologicalClosure = A.graph := by
    intro h3
    apply le_antisymm
    · exact Submodule.topologicalClosure_minimal (A.domRestrict D).graph
        (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le) hA
    · intro x hx
      rw [LinearPMap.mem_graph_iff] at hx
      obtain ⟨f, hf1, hf2⟩ := hx
      obtain ⟨u, hu_lim, hAu_lim⟩ := h3 f
      have hseq_mem : ∀ n, ((u n : E), A ⟨u n, hD (u n).2⟩) ∈ (A.domRestrict D).graph := by
        intro n
        rw [mem_graph_domRestrict_iff]
        refine ⟨(u n).2, ?_⟩
        rw [LinearPMap.mem_graph_iff']
        refine ⟨⟨(u n : E), hD (u n).2⟩, ?_⟩
        rw [Prod.mk.injEq]
        exact ⟨rfl, rfl⟩
      have hseq_lim : Tendsto (fun n => ((u n : E), A ⟨u n, hD (u n).2⟩)) atTop
          (𝓝 ((f : E), A f)) := hu_lim.prodMk_nhds hAu_lim
      have hmem_cl : ((f : E), A f) ∈ closure ((A.domRestrict D).graph : Set (E × E)) :=
        mem_closure_iff_seq_limit.mpr ⟨_, hseq_mem, hseq_lim⟩
      have hmem_top : ((f : E), A f) ∈ (A.domRestrict D).graph.topologicalClosure := by
        change ((f : E), A f) ∈ ((A.domRestrict D).graph.topologicalClosure : Set (E × E))
        rw [Submodule.topologicalClosure_coe]
        exact hmem_cl
      have hxeq : x = ((f : E), A f) := by
        ext
        · exact hf1.symm
        · exact hf2.symm
      rwa [hxeq]
  tfae_have 1 → 2 := h12.mp
  tfae_have 2 → 1 := h12.mpr
  tfae_have 2 → 3 := h23
  tfae_have 3 → 2 := h32
  tfae_finish

/-- [kallenberg2021], before Lemma 17.8: a closed operator is determined by its restriction to a
core. -/
theorem eq_of_hasCore_of_domRestrict_eq {A : E →ₗ.[ℝ] E} {D : Submodule ℝ E} {B : E →ₗ.[ℝ] E}
    (hA : A.HasCore D) (hB : B.HasCore D)
    (h : A.domRestrict D = B.domRestrict D) : A = B := by
  rw [← hA.closure_eq, h, hB.closure_eq]

end Kallenberg.Internal.Feller
