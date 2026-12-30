/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.OperatorCoreChecks
public import Kallenberg.Internal.Feller.GeneratorResolvent
public import Kallenberg.Internal.Feller.SemigroupContinuityEquations
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Auxiliary results

[kallenberg2021], 17.8 and 17.9: closed generators, cores, invariant subspaces.

Lemmas for the proofs of the statements of `Kallenberg.Feller.Core`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- Step for [kallenberg2021], Lemma 17.8: for `lam > 0`, the graph of the generator is the set of
pairs `(f, k)` with `f = R_lam (lam * f - k)`. -/
theorem mem_graph_iff_eq_fellerResolvent (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    {f k : C₀(S, ℝ)} :
    (f, k) ∈ (semigroupGenerator T).graph ↔
      f = fellerResolvent T lam (lam • f - k) := by
  rw [mem_graph_semigroupGenerator_iff_resolvent hT hlam (f, k)]
  constructor
  · rintro ⟨g, hg⟩
    simp only [Prod.mk.injEq] at hg
    obtain ⟨hf, hk⟩ := hg
    rw [hf, hk]
    congr 1
    abel
  · intro h
    refine ⟨lam • f - k, Prod.ext h ?_⟩
    rw [← h]
    abel_nf

/-- [kallenberg2021], Lemma 17.8 (i): the generator of a Feller semigroup is closed. -/
theorem isClosed_semigroupGenerator (hT : IsFellerSemigroup T) : (semigroupGenerator T).IsClosed := by
  rw [LinearPMap.IsClosed]
  have hgraph : ((semigroupGenerator T).graph : Set (C₀(S, ℝ) × C₀(S, ℝ))) =
      {p : C₀(S, ℝ) × C₀(S, ℝ) | p.1 = fellerResolvent T 1 (p.1 - p.2)} := by
    ext p
    rcases p with ⟨f, k⟩
    simpa only [SetLike.mem_coe, Set.mem_ofPred_eq, Prod.fst, Prod.snd, one_smul] using
      mem_graph_iff_eq_fellerResolvent hT zero_lt_one (f := f) (k := k)
  rw [hgraph]
  exact isClosed_eq continuous_fst
    ((fellerResolvent T 1).continuous.comp (continuous_fst.sub continuous_snd))

/-- On a subspace `D` of the generator domain, the map `f ↦ lam * f - A f`. -/
private noncomputable def shiftedGenerator {D : Submodule ℝ C₀(S, ℝ)}
    (hD : D ≤ (semigroupGenerator T).domain) (lam : ℝ) : D →ₗ[ℝ] C₀(S, ℝ) where
  toFun f := lam • (f : C₀(S, ℝ)) - semigroupGenerator T ⟨f, hD f.2⟩
  map_add' f g := by
    have hdom : (⟨f + g, hD (f + g).2⟩ : (semigroupGenerator T).domain) =
        (⟨f, hD f.2⟩ : (semigroupGenerator T).domain) + ⟨g, hD g.2⟩ := by
      apply Subtype.ext
      simp
    simp only [Submodule.coe_add] at hdom ⊢
    rw [hdom, LinearPMap.map_add]
    module
  map_smul' c f := by
    have hdom : (⟨c • f, hD (c • f).2⟩ : (semigroupGenerator T).domain) =
        c • (⟨f, hD f.2⟩ : (semigroupGenerator T).domain) := by
      apply Subtype.ext
      simp
    simp only [Submodule.coe_smul] at hdom ⊢
    rw [hdom, LinearPMap.map_smul]
    simp only [RingHom.id_apply]
    module

/-- [kallenberg2021], Lemma 17.8 (ii): let `(A, D_A)` be the generator of a Feller semigroup,
`lam > 0`, and `D ⊆ D_A` a subspace. Then `D` is a core for `A` iff `(lam - A) D` is dense in
`C₀(S)`. -/
theorem hasCore_semigroupGenerator_iff_dense (hT : IsFellerSemigroup T) {lam : ℝ} (hlam : 0 < lam)
    {D : Submodule ℝ C₀(S, ℝ)} (hD : D ≤ (semigroupGenerator T).domain) :
    (semigroupGenerator T).HasCore D ↔
      Dense (Set.range fun f : D ↦ lam • (f : C₀(S, ℝ)) - semigroupGenerator T ⟨f, hD f.2⟩) := by
  let A := semigroupGenerator T
  let R := fellerResolvent T lam
  let L : D →ₗ[ℝ] C₀(S, ℝ) := shiftedGenerator hD lam
  change A.HasCore D ↔ Dense (Set.range L)
  have hAclosed : A.IsClosed := isClosed_semigroupGenerator hT
  have hseq_iff : A.HasCore D ↔ ∀ f : A.domain, ∃ u : ℕ → D,
      Tendsto (fun n ↦ (u n : C₀(S, ℝ))) atTop (𝓝 (f : C₀(S, ℝ))) ∧
        Tendsto (fun n ↦ A ⟨u n, hD (u n).2⟩) atTop (𝓝 (A f)) :=
    (List.TFAE.out (hasCore_tfae (A := A) (D := D) hAclosed hD) 1 3 rfl rfl)
  have hL_apply : ∀ f : D, L f = lam • (f : C₀(S, ℝ)) - A ⟨f, hD f.2⟩ := fun _ ↦ rfl
  constructor
  · intro hcore
    have hseq := hseq_iff.mp hcore
    intro g
    let rg : A.domain := ⟨R g, (fellerResolvent_mem_domain hT hlam g).choose⟩
    have hArg : A rg = lam • R g - g := (fellerResolvent_mem_domain hT hlam g).choose_spec
    obtain ⟨u, hu, hAu⟩ := hseq rg
    have hconv : Tendsto (fun n ↦ L (u n)) atTop (𝓝 g) := by
      have h := (hu.const_smul lam).sub hAu
      have hval : lam • (rg : C₀(S, ℝ)) - A rg = g := by
        dsimp only [rg]
        rw [hArg]
        abel
      rw [hval] at h
      refine h.congr fun n ↦ ?_
      rw [hL_apply]
    exact mem_closure_iff_seq_limit.mpr
      ⟨fun n ↦ L (u n), fun n ↦ LinearMap.mem_range_self L (u n), hconv⟩
  · intro hdense
    apply hseq_iff.mpr
    intro f
    let g : C₀(S, ℝ) := lam • (f : C₀(S, ℝ)) - A f
    obtain ⟨p, hp_mem, hp_lim⟩ := mem_closure_iff_seq_limit.mp (hdense g)
    choose v hv using hp_mem
    have hLv_lim : Tendsto (fun n ↦ L (v n)) atTop (𝓝 g) :=
      hp_lim.congr fun n ↦ (hv n).symm
    have hRg : R g = (f : C₀(S, ℝ)) :=
      (fellerResolvent_eq_iff hT hlam f g).mpr rfl
    have hRv : Tendsto (fun n ↦ (v n : C₀(S, ℝ))) atTop (𝓝 (f : C₀(S, ℝ))) := by
      have hcont : Tendsto (fun n ↦ R (L (v n))) atTop (𝓝 (R g)) :=
        (R.continuous.tendsto g).comp hLv_lim
      rw [hRg] at hcont
      refine hcont.congr fun n ↦ ?_
      exact (fellerResolvent_eq_iff hT hlam ⟨v n, hD (v n).2⟩ (L (v n))).mpr (hL_apply (v n)).symm
    have hAv : Tendsto (fun n ↦ A ⟨v n, hD (v n).2⟩) atTop (𝓝 (A f)) := by
      have h := (hRv.const_smul lam).sub hLv_lim
      have hval : lam • (f : C₀(S, ℝ)) - g = A f := by
        dsimp only [g]
        abel
      rw [hval] at h
      refine h.congr fun n ↦ ?_
      rw [hL_apply]
      abel
    exact ⟨v, hRv, hAv⟩

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- [kallenberg2021], before Proposition 17.9: for any set `B ⊆ C₀(S)`, the linear span of
`⋃_t T_t B` is invariant under the semigroup. -/
theorem map_mem_span_iUnion_image (hT : IsFellerSemigroup T) (B : Set C₀(S, ℝ)) (t : ℝ≥0) {f : C₀(S, ℝ)}
    (hf : f ∈ Submodule.span ℝ (⋃ s, T s '' B)) : T t f ∈ Submodule.span ℝ (⋃ s, T s '' B) := by
  let W : Submodule ℝ C₀(S, ℝ) := Submodule.span ℝ (⋃ s, T s '' B)
  change T t f ∈ W
  induction hf using Submodule.span_induction with
  | mem x hx =>
      simp only [Set.mem_iUnion, Set.mem_image] at hx
      obtain ⟨s, b, hb, rfl⟩ := hx
      have hadd : T t (T s b) = T (s + t) b := by
        rw [← ContinuousLinearMap.comp_apply, ← hT.add t s, add_comm]
      rw [hadd]
      exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨s + t, b, hb, rfl⟩)
  | zero => simpa only [map_zero] using W.zero_mem
  | add x y _ _ hx hy =>
      rw [map_add]
      exact W.add_mem hx hy
  | smul a x _ hx =>
      rw [map_smul]
      exact W.smul_mem a hx

/-- [kallenberg2021], Proposition 17.9 (Watanabe): let `(A, D_A)` be the generator of a Feller
semigroup. Every subspace `D ⊆ D_A` which is dense in `C₀(S)` and invariant, `T_t D ⊆ D` for all
`t ≥ 0`, is a core for `A`. -/
theorem hasCore_semigroupGenerator_of_dense_of_invariant (hT : IsFellerSemigroup T)
    {D : Submodule ℝ C₀(S, ℝ)} (hD : D ≤ (semigroupGenerator T).domain)
    (hdense : Dense (D : Set C₀(S, ℝ))) (hinv : ∀ t, ∀ f ∈ D, T t f ∈ D) :
    (semigroupGenerator T).HasCore D := by
  let A := semigroupGenerator T
  let L : D →ₗ[ℝ] C₀(S, ℝ) := shiftedGenerator hD 1
  have hDenseL : Dense (Set.range L) := by
    let M : Submodule ℝ C₀(S, ℝ) := (LinearMap.range L).topologicalClosure
    have hM_closed : IsClosed (M : Set C₀(S, ℝ)) := Submodule.isClosed_topologicalClosure _
    have hM_le : (D : Set C₀(S, ℝ)) ⊆ (M : Set C₀(S, ℝ)) := by
      intro f hf
      let fd : A.domain := ⟨f, hD hf⟩
      let g : C₀(S, ℝ) := (1 : ℝ) • f - A fd
      have hRg : fellerResolvent T 1 g = f := by
        rw [fellerResolvent_eq_iff hT zero_lt_one fd g]
      obtain ⟨hInt, hIntEq⟩ := fellerResolvent_eq_integral hT zero_lt_one g
      have hTg_mem : ∀ t : ℝ≥0, T t g ∈ M := by
        intro t
        obtain ⟨hdom, hAcomm⟩ := semigroupGenerator_comm hT t fd
        have htfD : T t f ∈ D := hinv t f hf
        have hAT : T t (A fd) = A ⟨T t f, hD htfD⟩ := by
          rw [← hAcomm]
        have hTg_eq : T t g = L ⟨T t f, htfD⟩ := by
          change T t ((1 : ℝ) • f - A fd) = (1 : ℝ) • (T t f) - A ⟨T t f, hD htfD⟩
          rw [map_sub, map_smul, hAT]
        rw [hTg_eq]
        exact Submodule.le_topologicalClosure (LinearMap.range L)
          (LinearMap.mem_range.mpr ⟨⟨T t f, htfD⟩, rfl⟩)
      have h_int_mem : (∫ t : ℝ≥0, Real.exp (-(1 : ℝ) * (t : ℝ)) • T t g ∂lebesgueNNReal) ∈ M := by
        by_contra hmem
        obtain ⟨φ, u, hφM, hφint⟩ := geometric_hahn_banach_closed_point M.convex hM_closed hmem
        have hu_pos : 0 < u := by
          have h0 := hφM 0 M.zero_mem
          simpa only [map_zero] using h0
        have hnonpos : ∀ b ∈ M, φ b ≤ 0 := by
          intro b hb
          by_contra hle
          push Not at hle
          let c : ℝ := (u + 1) / φ b
          have hc : 0 < c := div_pos (by linarith) hle
          have hmem' : c • b ∈ M := M.smul_mem c hb
          have hlt : φ (c • b) < u := hφM _ hmem'
          rw [map_smul, smul_eq_mul] at hlt
          have hcval : c * φ b = u + 1 := by
            dsimp only [c]
            field_simp [hle.ne']
          rw [hcval] at hlt
          linarith
        have hφzero : ∀ b ∈ M, φ b = 0 := by
          intro b hb
          have h1 : φ b ≤ 0 := hnonpos b hb
          have h2 : φ (-b) ≤ 0 := hnonpos (-b) (M.neg_mem hb)
          rw [map_neg] at h2
          linarith
        have hφ_zero_int :
            φ (∫ t : ℝ≥0, Real.exp (-(1 : ℝ) * (t : ℝ)) • T t g ∂lebesgueNNReal) = 0 := by
          rw [← ContinuousLinearMap.integral_comp_comm φ hInt]
          have hzero : ∀ t : ℝ≥0, φ (Real.exp (-(1 : ℝ) * (t : ℝ)) • T t g) = 0 := by
            intro t
            rw [map_smul, hφzero (T t g) (hTg_mem t), smul_zero]
          simp only [hzero, integral_zero]
        linarith
      have hf_eq : f = ∫ t : ℝ≥0, Real.exp (-(1 : ℝ) * (t : ℝ)) • T t g ∂lebesgueNNReal := by
        rw [← hRg]
        exact hIntEq
      rw [hf_eq]
      exact h_int_mem
    have hM_top : M = ⊤ := by
      apply le_antisymm le_top
      intro x _
      exact closure_minimal hM_le hM_closed (hdense x)
    intro x
    have hx : x ∈ (M : Set C₀(S, ℝ)) := by
      rw [hM_top]
      exact Set.mem_univ x
    simpa only [M, Submodule.topologicalClosure_coe, LinearMap.coe_range] using hx
  refine (hasCore_semigroupGenerator_iff_dense hT zero_lt_one hD).mpr ?_
  change Dense (Set.range L)
  exact hDenseL

end Kallenberg.Internal.Feller
