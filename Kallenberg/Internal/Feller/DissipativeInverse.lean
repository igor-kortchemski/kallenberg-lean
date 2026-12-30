/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.ZeroAtInfty
public import Kallenberg.Internal.Feller.OperatorCoreChecks
public import Kallenberg.Internal.Feller.GeneratorResolvent
public import Kallenberg.Internal.Feller.MaximumPrinciple

/-! # Feller processes: closure of a dissipative operator, and the inverse of `lam - A`

First part of the proof of [kallenberg2021], Theorem 17.11: an operator on `C₀(S)` with a dense
domain and the positive-maximum principle is closable, its closure is dissipative, and
`lam - A.closure` is onto for every `lam > 0` as soon as the range of `lam₀ - A` is dense for one
`lam₀ > 0`. The inverse of `lam - A.closure` is a positive operator of norm at most `lam⁻¹`. -/

@[expose] public section

open Filter
open scoped Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

/-! ### The closure -/

section Closure

variable {S : Type*} [TopologicalSpace S]

/-- Step for [kallenberg2021], Theorem 17.11: an operator satisfying the positive-maximum principle
and whose domain is dense is closable. -/
theorem isClosable_of_dense_domain_and_positiveMaximumPrinciple
    {A : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)}
    (hdense : Dense (A.domain : Set C₀(S, ℝ))) (hPMP : A.PositiveMaximumPrinciple) :
    A.IsClosable := by
  rw [isClosable_iff_forall_seq]
  intro u g hu hAu
  have hdiss := isDissipative_of_positiveMaximumPrinciple hPMP
  have hbound : ∀ (f : A.domain) (lam : ℝ), 0 < lam →
      lam * ‖(f : C₀(S, ℝ))‖ ≤ ‖lam • (f : C₀(S, ℝ)) - A f - lam • g‖ := by
    intro f lam hlam
    let v : ℕ → A.domain := fun n ↦ f + lam • u n
    have hv_lim : Tendsto (fun n ↦ (v n : C₀(S, ℝ))) atTop (𝓝 (f : C₀(S, ℝ))) := by
      have h1 : Tendsto (fun n ↦ lam • (u n : C₀(S, ℝ))) atTop (𝓝 (0 : C₀(S, ℝ))) := by
        simpa using hu.const_smul lam
      simpa [v] using (tendsto_const_nhds (x := (f : C₀(S, ℝ)))).add h1
    have hA_v_lim : Tendsto (fun n ↦ A (v n)) atTop (𝓝 (A f + lam • g)) := by
      have h1 : Tendsto (fun n ↦ lam • A (u n)) atTop (𝓝 (lam • g)) := hAu.const_smul lam
      have h2 := (tendsto_const_nhds (x := A f)).add h1
      refine h2.congr (fun n ↦ ?_)
      have hAeq : A (v n) = A f + lam • A (u n) := by
        rw [show v n = f + lam • u n from rfl, A.map_add, A.map_smul]
      exact hAeq.symm
    have hL : Tendsto (fun n ↦ lam * ‖(v n : C₀(S, ℝ))‖) atTop
        (𝓝 (lam * ‖(f : C₀(S, ℝ))‖)) := (hv_lim.norm).const_mul lam
    have hR : Tendsto (fun n ↦ ‖lam • (v n : C₀(S, ℝ)) - A (v n)‖) atTop
        (𝓝 ‖lam • (f : C₀(S, ℝ)) - A f - lam • g‖) := by
      have hlim := ((hv_lim.const_smul lam).sub hA_v_lim).norm
      have htarget : lam • (f : C₀(S, ℝ)) - (A f + lam • g) =
          lam • (f : C₀(S, ℝ)) - A f - lam • g := by abel
      rwa [htarget] at hlim
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n ↦ hdiss lam hlam (v n))
  have hfg : ∀ f : A.domain, ‖(f : C₀(S, ℝ))‖ ≤ ‖(f : C₀(S, ℝ)) - g‖ := by
    intro f
    have hEq : ∀ lam : ℝ, lam ≠ 0 →
        lam⁻¹ • (lam • (f : C₀(S, ℝ)) - A f - lam • g) =
          (f : C₀(S, ℝ)) - g - lam⁻¹ • A f := by
      intro lam hlam
      have h1 : lam⁻¹ • (lam • (f : C₀(S, ℝ))) = (f : C₀(S, ℝ)) := by
        rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]
      have h2 : lam⁻¹ • (lam • g) = g := by
        rw [smul_smul, inv_mul_cancel₀ hlam, one_smul]
      rw [smul_sub, smul_sub, h1, h2]
      abel
    have hinner : Tendsto (fun lam : ℝ ↦
        lam⁻¹ • (lam • (f : C₀(S, ℝ)) - A f - lam • g)) atTop
        (𝓝 ((f : C₀(S, ℝ)) - g)) := by
      have hsub : Tendsto (fun lam : ℝ ↦ (f : C₀(S, ℝ)) - g - lam⁻¹ • A f) atTop
          (𝓝 ((f : C₀(S, ℝ)) - g)) := by
        have hinv : Tendsto (fun lam : ℝ ↦ lam⁻¹ • A f) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (A f)
        simpa using (tendsto_const_nhds (x := (f : C₀(S, ℝ)) - g)).sub hinv
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      exact (hEq lam hlam.ne').symm
    have hlim : Tendsto (fun lam : ℝ ↦
        lam⁻¹ * ‖lam • (f : C₀(S, ℝ)) - A f - lam • g‖) atTop
        (𝓝 ‖(f : C₀(S, ℝ)) - g‖) := by
      refine hinner.norm.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
    have hineq_event : ∀ᶠ lam : ℝ in atTop,
        ‖(f : C₀(S, ℝ))‖ ≤ lam⁻¹ * ‖lam • (f : C₀(S, ℝ)) - A f - lam • g‖ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      have hb := hbound f lam hlam
      calc ‖(f : C₀(S, ℝ))‖ = lam⁻¹ * (lam * ‖(f : C₀(S, ℝ))‖) := by field_simp
        _ ≤ lam⁻¹ * ‖lam • (f : C₀(S, ℝ)) - A f - lam • g‖ :=
            mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hlam.le)
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim hineq_event
  by_contra hg
  have hgpos : 0 < ‖g‖ := norm_pos_iff.mpr hg
  obtain ⟨f, hfball, hfmem⟩ := Metric.dense_iff.mp hdense g (‖g‖ / 3) (by positivity)
  have hfg_norm : ‖f - g‖ < ‖g‖ / 3 := by
    have hd : dist f g < ‖g‖ / 3 := by simpa [Metric.mem_ball] using hfball
    simpa [dist_eq_norm] using hd
  have htri : ‖g‖ ≤ ‖f‖ + ‖f - g‖ := by
    have hdecomp : g = f + (g - f) := by abel
    calc ‖g‖ = ‖f + (g - f)‖ := congrArg norm hdecomp
      _ ≤ ‖f‖ + ‖g - f‖ := norm_add_le _ _
      _ = ‖f‖ + ‖f - g‖ := by rw [norm_sub_rev]
  have hle : ‖f‖ ≤ ‖f - g‖ := hfg ⟨f, hfmem⟩
  linarith

/-- Step for [kallenberg2021], Theorem 17.11: the closure of a closable dissipative operator is
dissipative. -/
theorem isDissipative_closure {A : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)} (hcl : A.IsClosable)
    (hdiss : A.IsDissipative) : A.closure.IsDissipative := by
  intro lam hlam f
  let D : Submodule ℝ C₀(S, ℝ) := A.domain
  have hDsub : D ≤ A.closure.domain := (LinearPMap.le_closure A).1
  have hcore : A.closure.HasCore D := LinearPMap.closureHasCore A
  obtain ⟨u, hu, hAu⟩ :=
    ((hasCore_tfae (A := A.closure) (D := D) hcl.closure_isClosed hDsub).out 1 3 rfl rfl).mp hcore f
  have hL : Tendsto (fun n ↦ lam * ‖(u n : C₀(S, ℝ))‖) atTop
      (𝓝 (lam * ‖(f : C₀(S, ℝ))‖)) := (hu.norm).const_mul lam
  have hR : Tendsto (fun n ↦ ‖lam • (u n : C₀(S, ℝ)) -
      A.closure ⟨u n, hDsub (u n).2⟩‖) atTop
      (𝓝 ‖lam • (f : C₀(S, ℝ)) - A.closure f‖) :=
    ((hu.const_smul lam).sub hAu).norm
  refine le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n ↦ ?_)
  have hAn : A (u n) = A.closure ⟨u n, hDsub (u n).2⟩ := (LinearPMap.le_closure A).2 rfl
  simpa [hAn] using hdiss lam hlam (u n)

/-- If the domain of an operator on `C₀(S)` is dense, then so is the domain of its closure. -/
theorem dense_domain_closure {A : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)}
    (hdense : Dense (A.domain : Set C₀(S, ℝ))) :
    Dense (A.closure.domain : Set C₀(S, ℝ)) :=
  Dense.mono (LinearPMap.le_closure A).1 hdense

/-- Step for [kallenberg2021], Theorem 17.11: if `A` is closable and dissipative, `lam > 0`, and the
range of `lam - A` is dense, then `lam - A.closure` is onto. -/
theorem sub_closure_surjective_of_dense_range {A : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)}
    (hcl : A.IsClosable) (hdiss : A.IsDissipative) {lam : ℝ} (hlam : 0 < lam)
    (hrange : Dense (Set.range fun f : A.domain ↦ lam • (f : C₀(S, ℝ)) - A f)) :
    ∀ g : C₀(S, ℝ), ∃ f : A.closure.domain, lam • (f : C₀(S, ℝ)) - A.closure f = g := by
  intro g
  let R : A.domain → C₀(S, ℝ) := fun f ↦ lam • (f : C₀(S, ℝ)) - A f
  have hmem : g ∈ closure (Set.range R) := hrange g
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose f hf using fun n ↦ hu_mem n
  have hRlim : Tendsto (fun n ↦ R (f n)) atTop (𝓝 g) := hu_lim.congr (fun n ↦ (hf n).symm)
  have hRcauchy : CauchySeq (fun n ↦ R (f n)) := hRlim.cauchySeq
  have hcauchy : CauchySeq (fun n ↦ (f n : C₀(S, ℝ))) := by
    rw [Metric.cauchySeq_iff] at hRcauchy ⊢
    intro eps heps
    obtain ⟨N, hN⟩ := hRcauchy (lam * eps) (mul_pos hlam heps)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdiff : R (f m) - R (f n) =
        lam • ((f m - f n : A.domain) : C₀(S, ℝ)) - A (f m - f n) := by
      dsimp [R]
      simp only [A.map_sub, smul_sub]
      abel
    have hb := hdiss lam hlam (f m - f n)
    have hb' : lam * ‖(f m : C₀(S, ℝ)) - (f n : C₀(S, ℝ))‖ ≤ ‖R (f m) - R (f n)‖ := by
      rw [hdiff]
      simpa [Submodule.coe_sub] using hb
    have hdistR : dist (R (f m)) (R (f n)) < lam * eps := hN m hm n hn
    rw [dist_eq_norm] at hdistR
    have : ‖(f m : C₀(S, ℝ)) - (f n : C₀(S, ℝ))‖ < eps := by nlinarith [hlam, hb', hdistR]
    simpa [dist_eq_norm] using this
  obtain ⟨f_lim, hf_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hAcoef_lim : Tendsto (fun n ↦ A (f n)) atTop (𝓝 (lam • f_lim - g)) := by
    have h1 : Tendsto (fun n ↦ lam • (f n : C₀(S, ℝ)) - R (f n)) atTop
        (𝓝 (lam • f_lim - g)) := (hf_lim.const_smul lam).sub hRlim
    refine h1.congr (fun n ↦ ?_)
    dsimp [R]
    abel
  have hmem_graph : (f_lim, lam • f_lim - g) ∈ A.closure.graph := by
    have hpair_lim : Tendsto (fun n ↦ ((f n : C₀(S, ℝ)), A (f n))) atTop
        (𝓝 (f_lim, lam • f_lim - g)) := hf_lim.prodMk_nhds hAcoef_lim
    have hmem_cl : (f_lim, lam • f_lim - g) ∈ closure (A.graph : Set (C₀(S, ℝ) × C₀(S, ℝ))) :=
      mem_closure_iff_seq_limit.mpr
        ⟨fun n ↦ ((f n : C₀(S, ℝ)), A (f n)), fun n ↦ A.mem_graph (f n), hpair_lim⟩
    have hmem_top : (f_lim, lam • f_lim - g) ∈ A.graph.topologicalClosure := by
      change (f_lim, lam • f_lim - g) ∈
        (A.graph.topologicalClosure : Set (C₀(S, ℝ) × C₀(S, ℝ)))
      rw [Submodule.topologicalClosure_coe]
      exact hmem_cl
    rwa [hcl.graph_closure_eq_closure_graph] at hmem_top
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff A.closure).mp hmem_graph
  refine ⟨y, ?_⟩
  simp only at hy1 hy2
  rw [hy2, ← hy1]
  abel

/-- If `lam - A.closure` is onto, then the range of `lam - A` is dense. -/
theorem dense_range_sub_of_sub_closure_surjective {A : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)}
    (hcl : A.IsClosable) {lam : ℝ}
    (hsurj : ∀ g : C₀(S, ℝ), ∃ f : A.closure.domain, lam • (f : C₀(S, ℝ)) - A.closure f = g) :
    Dense (Set.range fun f : A.domain ↦ lam • (f : C₀(S, ℝ)) - A f) := by
  intro g
  let Φ : C₀(S, ℝ) × C₀(S, ℝ) → C₀(S, ℝ) := fun p ↦ lam • p.1 - p.2
  have hΦ : Continuous Φ := by fun_prop
  have hmaps : Set.MapsTo Φ (A.graph : Set (C₀(S, ℝ) × C₀(S, ℝ)))
      (Set.range fun f : A.domain ↦ lam • (f : C₀(S, ℝ)) - A f) := by
    intro p hp
    obtain ⟨f, hf1, hf2⟩ := (LinearPMap.mem_graph_iff A).mp hp
    refine ⟨f, ?_⟩
    dsimp [Φ]
    rw [← hf1, ← hf2]
  obtain ⟨f, hf⟩ := hsurj g
  let p : C₀(S, ℝ) × C₀(S, ℝ) := ((f : C₀(S, ℝ)), A.closure f)
  have hpG : p ∈ A.closure.graph := A.closure.mem_graph f
  have hpcl : p ∈ closure (A.graph : Set (C₀(S, ℝ) × C₀(S, ℝ))) := by
    have hp_top : p ∈ (A.graph.topologicalClosure : Set (C₀(S, ℝ) × C₀(S, ℝ))) := by
      rw [SetLike.mem_coe, hcl.graph_closure_eq_closure_graph]
      exact hpG
    rwa [Submodule.topologicalClosure_coe] at hp_top
  have hmem : Φ p ∈ closure (Set.range fun f : A.domain ↦ lam • (f : C₀(S, ℝ)) - A f) :=
    map_mem_closure hΦ hpcl hmaps
  have hΦp : Φ p = g := hf
  rwa [hΦp] at hmem

end Closure

/-! ### The inverse of `lam - A` for a dissipative operator -/

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two elements of the domain with the same value for `lam - A` are equal, for a dissipative
operator. -/
private lemma eq_of_sub_eq_of_dissipative {G : E →ₗ.[ℝ] E} (hG : G.IsDissipative) {lam : ℝ} (hlam : 0 < lam)
    {x y : G.domain} (h : lam • (x : E) - G x = lam • (y : E) - G y) : x = y := by
  have hsub : lam • ((x - y : G.domain) : E) - G (x - y) = 0 := by
    have hcoe : ((x - y : G.domain) : E) = (x : E) - (y : E) := rfl
    rw [hcoe, G.map_sub x y, smul_sub]
    rw [show lam • (x : E) - lam • (y : E) - (G x - G y) =
        (lam • (x : E) - G x) - (lam • (y : E) - G y) by abel]
    rw [h, sub_self]
  have hdiss := hG lam hlam (x - y)
  rw [hsub, norm_zero] at hdiss
  have hnorm : ‖((x - y : G.domain) : E)‖ = 0 := by
    have := norm_nonneg ((x - y : G.domain) : E)
    nlinarith
  have hzero : (x - y : G.domain) = 0 := Subtype.ext (norm_eq_zero.mp hnorm)
  exact sub_eq_zero.mp hzero

/-- The inverse of `lam - G`, as a linear map, for a dissipative operator `G` such that `lam - G` is
onto. -/
noncomputable def dissipativeInverseLinearMap {G : E →ₗ.[ℝ] E} (hG : G.IsDissipative) {lam : ℝ} (hlam : 0 < lam)
    (hsurj : ∀ g : E, ∃ f : G.domain, lam • (f : E) - G f = g) : E →ₗ[ℝ] E where
  toFun g := ((hsurj g).choose : E)
  map_add' g1 g2 := by
    let a : G.domain := (hsurj (g1 + g2)).choose
    let b : G.domain := (hsurj g1).choose
    let c : G.domain := (hsurj g2).choose
    have ha : lam • (a : E) - G a = g1 + g2 := (hsurj (g1 + g2)).choose_spec
    have hb : lam • (b : E) - G b = g1 := (hsurj g1).choose_spec
    have hc : lam • (c : E) - G c = g2 := (hsurj g2).choose_spec
    have hbc : lam • ((b + c : G.domain) : E) - G (b + c) = g1 + g2 := by
      rw [Submodule.coe_add, G.map_add, smul_add]
      rw [show lam • (b : E) + lam • (c : E) - (G b + G c) =
          (lam • (b : E) - G b) + (lam • (c : E) - G c) by abel]
      rw [hb, hc]
    have heq : a = b + c := eq_of_sub_eq_of_dissipative hG hlam (ha.trans hbc.symm)
    simpa [a, b, c] using congrArg Subtype.val heq
  map_smul' r g := by
    let a : G.domain := (hsurj (r • g)).choose
    let b : G.domain := (hsurj g).choose
    have ha : lam • (a : E) - G a = r • g := (hsurj (r • g)).choose_spec
    have hb : lam • (b : E) - G b = g := (hsurj g).choose_spec
    have hrb : lam • ((r • b : G.domain) : E) - G (r • b) = r • g := by
      rw [Submodule.coe_smul, G.map_smul, smul_comm lam r (b : E), ← smul_sub, hb]
    have heq : a = r • b := eq_of_sub_eq_of_dissipative hG hlam (ha.trans hrb.symm)
    simpa [a, b] using congrArg Subtype.val heq

/-- The inverse of `lam - G`, as a continuous linear map, for a dissipative operator `G` such that
`lam - G` is onto. -/
noncomputable def dissipativeInverse {G : E →ₗ.[ℝ] E} (hG : G.IsDissipative) {lam : ℝ} (hlam : 0 < lam)
    (hsurj : ∀ g : E, ∃ f : G.domain, lam • (f : E) - G f = g) : E →L[ℝ] E :=
  (dissipativeInverseLinearMap hG hlam hsurj).mkContinuous lam⁻¹ (by
    intro g
    have hspec := (hsurj g).choose_spec
    have hb := hG lam hlam (hsurj g).choose
    rw [hspec] at hb
    calc ‖((hsurj g).choose : E)‖ =
        lam⁻¹ * (lam * ‖((hsurj g).choose : E)‖) := by field_simp
      _ ≤ lam⁻¹ * ‖g‖ := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hlam.le))

/-- The norm of the inverse of `lam - G` is at most `lam⁻¹`. -/
theorem norm_dissipativeInverse_le {G : E →ₗ.[ℝ] E} (hG : G.IsDissipative) {lam : ℝ} (hlam : 0 < lam)
    (hsurj : ∀ g : E, ∃ f : G.domain, lam • (f : E) - G f = g) :
    ‖dissipativeInverse hG hlam hsurj‖ ≤ lam⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr hlam.le) _

/-- The values of the inverse of `lam - G` are in the domain of `G`. -/
theorem dissipativeInverse_mem_domain {G : E →ₗ.[ℝ] E} (hG : G.IsDissipative) {lam : ℝ} (hlam : 0 < lam)
    (hsurj : ∀ g : E, ∃ f : G.domain, lam • (f : E) - G f = g) (g : E) :
    dissipativeInverse hG hlam hsurj g ∈ G.domain :=
  (hsurj g).choose.2

/-- The operator `dissipativeInverse` is a right inverse of `lam - G`. -/
theorem sub_dissipativeInverse_apply {G : E →ₗ.[ℝ] E} (hG : G.IsDissipative) {lam : ℝ} (hlam : 0 < lam)
    (hsurj : ∀ g : E, ∃ f : G.domain, lam • (f : E) - G f = g) (g : E) :
    lam • dissipativeInverse hG hlam hsurj g -
        G ⟨dissipativeInverse hG hlam hsurj g, dissipativeInverse_mem_domain hG hlam hsurj g⟩ = g :=
  (hsurj g).choose_spec

/-- The operator `dissipativeInverse` is a left inverse of `lam - G`: it maps `lam f - G f` to `f`.
-/
theorem dissipativeInverse_eq_of_sub_eq {G : E →ₗ.[ℝ] E} (hG : G.IsDissipative) {lam : ℝ} (hlam : 0 < lam)
    (hsurj : ∀ g : E, ∃ f : G.domain, lam • (f : E) - G f = g) (g : E) (f : G.domain)
    (hf : lam • (f : E) - G f = g) :
    dissipativeInverse hG hlam hsurj g = (f : E) := by
  have heq : (⟨dissipativeInverse hG hlam hsurj g, dissipativeInverse_mem_domain hG hlam hsurj g⟩ : G.domain) = f :=
    eq_of_sub_eq_of_dissipative hG hlam ((sub_dissipativeInverse_apply hG hlam hsurj g).trans hf.symm)
  exact congrArg Subtype.val heq

/-- If `lam - A` is onto and `|mu - lam| < lam`, then `mu - A` is onto, by the Neumann series
for the perturbation of the inverse. -/
private lemma sub_surjective_of_near [CompleteSpace E]
    {G : E →ₗ.[ℝ] E} (hG : G.IsDissipative) {lam mu : ℝ} (hlam : 0 < lam)
    (hsurj : ∀ g : E, ∃ f : G.domain, lam • (f : E) - G f = g)
    (hclose : |mu - lam| < lam) :
    ∀ g : E, ∃ f : G.domain, mu • (f : E) - G f = g := by
  let R : E →L[ℝ] E := dissipativeInverse hG hlam hsurj
  let T : E →L[ℝ] E := (mu - lam) • R
  have hTnorm : ‖T‖ < 1 := by
    calc ‖T‖ = |mu - lam| * ‖R‖ := by
          dsimp [T]
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |mu - lam| * lam⁻¹ :=
          mul_le_mul_of_nonneg_left (norm_dissipativeInverse_le hG hlam hsurj) (abs_nonneg _)
      _ < lam * lam⁻¹ := mul_lt_mul_of_pos_right hclose (inv_pos.mpr hlam)
      _ = 1 := mul_inv_cancel₀ hlam.ne'
  have hunit : IsUnit (1 + T : E →L[ℝ] E) := by
    have h := isUnit_one_sub_of_norm_lt_one (x := -T) (by simpa using hTnorm)
    simpa using h
  obtain ⟨u, hu⟩ := hunit
  let V : E →L[ℝ] E := (u⁻¹ : (E →L[ℝ] E)ˣ)
  have hmul : (1 + T) * V = 1 := by
    rw [← hu]
    exact u.mul_inv
  have hV (g : E) : (1 + T) (V g) = g := by
    have h := congrArg (fun L : E →L[ℝ] E => L g) hmul
    simpa using h
  intro g
  let h : E := V g
  obtain ⟨f, hf⟩ := hsurj h
  have hRh : R h = (f : E) := dissipativeInverse_eq_of_sub_eq hG hlam hsurj h f hf
  have hTh : T h = (mu - lam) • (f : E) := by
    dsimp [T]
    rw [smul_apply, hRh]
  refine ⟨f, ?_⟩
  have hcalc : mu • (f : E) - G f = (1 + T) h := by
    rw [add_apply, one_apply_eq_self, hTh, ← hf]
    module
  exact hcalc.trans (hV g)

/-- Step for [kallenberg2021], Theorem 17.11: for a dissipative operator `G`, if `lam₀ - G` is onto
for one `lam₀ > 0`, then `lam - G` is onto for every `lam > 0`. -/
theorem sub_surjective_of_isDissipative [CompleteSpace E]
    {G : E →ₗ.[ℝ] E} (hG : G.IsDissipative) {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (hsurj₀ : ∀ g : E, ∃ f : G.domain, lam₀ • (f : E) - G f = g) :
    ∀ lam : ℝ, 0 < lam → ∀ g : E, ∃ f : G.domain, lam • (f : E) - G f = g := by
  have hpow : ∀ n : ℕ, ∀ mu : ℝ, 0 < mu → mu < (2 : ℝ) ^ n * lam₀ →
      ∀ g : E, ∃ f : G.domain, mu • (f : E) - G f = g := by
    intro n
    induction n with
    | zero =>
      intro mu hmu hlt
      have hclose : |mu - lam₀| < lam₀ := by
        rw [abs_lt]
        constructor <;> linarith
      exact sub_surjective_of_near hG hlam₀ hsurj₀ hclose
    | succ n ih =>
      intro mu hmu hlt
      let M : ℝ := (2 : ℝ) ^ n * lam₀
      have hMpos : 0 < M := mul_pos (by positivity) hlam₀
      have hmu_lt : mu < 2 * M := by
        have hpow : (2 : ℝ) ^ (n + 1) * lam₀ = 2 * M := by
          dsimp [M]
          rw [pow_succ]
          ring
        rwa [hpow] at hlt
      let lam : ℝ := M / 2 + mu / 4
      have hlam_pos : 0 < lam := by dsimp [lam]; linarith
      have hlam_lt_M : lam < M := by dsimp [lam]; linarith
      have hclose : |mu - lam| < lam := by
        rw [abs_lt]
        constructor <;> dsimp [lam] <;> linarith
      exact sub_surjective_of_near hG hlam_pos (ih lam hlam_pos hlam_lt_M) hclose
  intro lam hlam
  obtain ⟨n, hn⟩ := exists_nat_gt (lam / lam₀)
  have hlt : lam < (2 : ℝ) ^ n * lam₀ := by
    have hpow_real : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast n.lt_two_pow_self.le
    exact (div_lt_iff₀ hlam₀).mp (hn.trans_le hpow_real)
  exact hpow n lam hlam hlt

/-- The inverse `R` of `lam - G` satisfies `R (G f) = lam R f - f` for `f` in the domain of `G`. -/
theorem dissipativeInverse_apply_domain {G : E →ₗ.[ℝ] E} (hG : G.IsDissipative) {lam : ℝ} (hlam : 0 < lam)
    (hsurj : ∀ g : E, ∃ f : G.domain, lam • (f : E) - G f = g) (f : G.domain) :
    dissipativeInverse hG hlam hsurj (G f) = lam • dissipativeInverse hG hlam hsurj (f : E) - (f : E) := by
  have h : dissipativeInverse hG hlam hsurj (lam • (f : E) - G f) = (f : E) :=
    dissipativeInverse_eq_of_sub_eq hG hlam hsurj (lam • (f : E) - G f) f rfl
  rw [map_sub, map_smul] at h
  exact eq_sub_of_add_eq (sub_eq_iff_eq_add'.mp h).symm

/-- The inverses of `lam - G` and `mu - G` commute. -/
theorem dissipativeInverse_comp_comm {G : E →ₗ.[ℝ] E} (hG : G.IsDissipative) {lam mu : ℝ} (hlam : 0 < lam)
    (hmu : 0 < mu) (hsurj : ∀ g : E, ∃ f : G.domain, lam • (f : E) - G f = g)
    (hsurj' : ∀ g : E, ∃ f : G.domain, mu • (f : E) - G f = g) :
    dissipativeInverse hG hlam hsurj ∘L dissipativeInverse hG hmu hsurj' =
      dissipativeInverse hG hmu hsurj' ∘L dissipativeInverse hG hlam hsurj := by
  let Rlam : E →L[ℝ] E := dissipativeInverse hG hlam hsurj
  let Rmu : E →L[ℝ] E := dissipativeInverse hG hmu hsurj'
  by_cases hEq : mu = lam
  · subst mu
    rfl
  · ext g
    change Rlam (Rmu g) = Rmu (Rlam g)
    let flam : G.domain := ⟨Rlam g, dissipativeInverse_mem_domain hG hlam hsurj g⟩
    let fmu : G.domain := ⟨Rmu g, dissipativeInverse_mem_domain hG hmu hsurj' g⟩
    have hspec_lam : lam • (flam : E) - G flam = g := sub_dissipativeInverse_apply hG hlam hsurj g
    have hspec_mu : mu • (fmu : E) - G fmu = g := sub_dissipativeInverse_apply hG hmu hsurj' g
    have hdiff_lam : lam • ((flam - fmu : G.domain) : E) - G (flam - fmu) =
        (mu - lam) • (fmu : E) := by
      have hcoe : ((flam - fmu : G.domain) : E) = (flam : E) - (fmu : E) := rfl
      rw [hcoe, G.map_sub, smul_sub]
      rw [show lam • (flam : E) - lam • (fmu : E) - (G flam - G fmu) =
          (lam • (flam : E) - G flam) - (lam • (fmu : E) - G fmu) by abel]
      rw [hspec_lam]
      have h2 : lam • (fmu : E) - G fmu = g + (lam - mu) • (fmu : E) := by
        rw [← hspec_mu]
        module
      rw [h2]
      module
    have hrel1 : (mu - lam) • Rlam (Rmu g) = Rlam g - Rmu g := by
      have h1 := dissipativeInverse_eq_of_sub_eq hG hlam hsurj ((mu - lam) • (fmu : E)) (flam - fmu) hdiff_lam
      rw [map_smul] at h1
      simpa [Rlam, Rmu, flam, fmu, Submodule.coe_sub] using h1
    have hdiff_mu : mu • ((fmu - flam : G.domain) : E) - G (fmu - flam) =
        (lam - mu) • (flam : E) := by
      have hcoe : ((fmu - flam : G.domain) : E) = (fmu : E) - (flam : E) := rfl
      rw [hcoe, G.map_sub, smul_sub]
      rw [show mu • (fmu : E) - mu • (flam : E) - (G fmu - G flam) =
          (mu • (fmu : E) - G fmu) - (mu • (flam : E) - G flam) by abel]
      rw [hspec_mu]
      have h2 : mu • (flam : E) - G flam = g + (mu - lam) • (flam : E) := by
        rw [← hspec_lam]
        module
      rw [h2]
      module
    have hrel2 : (lam - mu) • Rmu (Rlam g) = Rmu g - Rlam g := by
      have h1 := dissipativeInverse_eq_of_sub_eq hG hmu hsurj' ((lam - mu) • (flam : E)) (fmu - flam) hdiff_mu
      rw [map_smul] at h1
      simpa [Rlam, Rmu, flam, fmu, Submodule.coe_sub] using h1
    have hrel2' : (mu - lam) • Rmu (Rlam g) = Rlam g - Rmu g := by
      have hneg : (mu - lam) • Rmu (Rlam g) = -((lam - mu) • Rmu (Rlam g)) := by
        rw [show mu - lam = -(lam - mu) by ring, neg_smul]
      rw [hneg, hrel2]
      abel
    exact smul_right_injective E (sub_ne_zero.mpr hEq) (hrel1.trans hrel2'.symm)

end Inverse

/-! ### Positivity of the inverse -/

section Positive

variable {S : Type*} [TopologicalSpace S]

/-- A function in `C₀(S, ℝ)` taking a negative value attains a global minimum. -/
private lemma exists_global_min_of_exists_neg {f : C₀(S, ℝ)} (h : ∃ x, f x < 0) :
    ∃ x0, ∀ y, f x0 ≤ f y := by
  obtain ⟨x, hx⟩ := h
  let a : ℝ := -f x
  have ha : 0 < a := by dsimp [a]; linarith
  have hmem : f ⁻¹' Metric.ball (0 : ℝ) (a / 2) ∈ Filter.cocompact S :=
    zero_at_infty f (Metric.ball_mem_nhds 0 (half_pos ha))
  obtain ⟨K, hKcompact, hKsub⟩ := Filter.mem_cocompact.mp hmem
  have hxK : x ∈ K := by
    by_contra hxnot
    have hxball : f x ∈ Metric.ball (0 : ℝ) (a / 2) := hKsub (by simp [hxnot])
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hxball
    have habs : |f x| < a / 2 := by simpa [Real.norm_eq_abs] using hxball
    have hfx : f x = -a := by dsimp [a]; ring
    rw [hfx, abs_neg, abs_of_pos ha] at habs
    linarith
  have hKne : K.Nonempty := ⟨x, hxK⟩
  obtain ⟨x0, hx0K, hx0min⟩ := hKcompact.exists_isMinOn hKne f.continuous.continuousOn
  refine ⟨x0, fun y => ?_⟩
  by_cases hy : y ∈ K
  · exact hx0min hy
  · have hyball : f y ∈ Metric.ball (0 : ℝ) (a / 2) := hKsub hy
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hyball
    have hyabs : |f y| < a / 2 := by simpa [Real.norm_eq_abs] using hyball
    have hfx0_le : f x0 ≤ f x := hx0min hxK
    have hfx : f x = -a := by dsimp [a]; ring
    have hx0lt : f x0 < -a / 2 := by linarith [hfx0_le, hfx]
    have hygt : -a / 2 < f y := by linarith [neg_abs_le (f y), hyabs]
    linarith

/-- Step for [kallenberg2021], Theorem 17.11: if `A` satisfies the positive-maximum principle and
`lam * f - A f ≥ -eps` everywhere, with `eps ≥ 0` and `lam > 0`, then `f ≥ -eps / lam`. -/
private lemma le_of_sub_le_of_positiveMaximumPrinciple {A : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)}
    (hPMP : A.PositiveMaximumPrinciple) (f : A.domain) {lam eps : ℝ} (hlam : 0 < lam)
    (heps : 0 ≤ eps) (hspec : ∀ y, -eps ≤ (lam • (f : C₀(S, ℝ)) - A f) y) :
    ∀ y, -eps / lam ≤ (f : C₀(S, ℝ)) y := by
  by_contra h
  push Not at h
  obtain ⟨y0, hy0⟩ := h
  have hneg : (f : C₀(S, ℝ)) y0 < 0 := by
    have hnonpos : -eps / lam ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hlam.le
    linarith
  obtain ⟨x0, hx0min⟩ := exists_global_min_of_exists_neg ⟨y0, hneg⟩
  let nf : A.domain := -f
  have hnf_coe : (nf : C₀(S, ℝ)) = -(f : C₀(S, ℝ)) := rfl
  have hfx0_neg : (f : C₀(S, ℝ)) x0 < 0 := lt_of_le_of_lt (hx0min y0) hneg
  have hnf_nonneg : 0 ≤ (nf : C₀(S, ℝ)) x0 := by
    rw [hnf_coe, ZeroAtInftyContinuousMap.coe_neg, Pi.neg_apply]
    linarith
  have hnf_max : ∀ y, (nf : C₀(S, ℝ)) y ≤ (nf : C₀(S, ℝ)) x0 := by
    intro y
    rw [hnf_coe, ZeroAtInftyContinuousMap.coe_neg, Pi.neg_apply, Pi.neg_apply]
    linarith [hx0min y]
  have hAnf : A nf x0 ≤ 0 := hPMP nf x0 hnf_nonneg hnf_max
  have hAneg : A nf = -A f := by simpa [nf] using A.map_neg f
  have hAf_nonneg : 0 ≤ A f x0 := by
    rw [hAneg] at hAnf
    simp only [ZeroAtInftyContinuousMap.coe_neg, Pi.neg_apply] at hAnf
    linarith
  have hspec_x0 : -eps ≤ (lam • (f : C₀(S, ℝ)) - A f) x0 := hspec x0
  have hval : (lam • (f : C₀(S, ℝ)) - A f) x0 =
      lam * (f : C₀(S, ℝ)) x0 - A f x0 := by simp
  rw [hval] at hspec_x0
  have hmin_lt : lam * (f : C₀(S, ℝ)) x0 < -eps := by
    have hy_mul : lam * (f : C₀(S, ℝ)) y0 < -eps := by
      have h2 := mul_lt_mul_of_pos_left hy0 hlam
      have h3 : lam * (-eps / lam) = -eps := by field_simp
      linarith
    nlinarith [hlam, hx0min y0]
  linarith

/-- Step for [kallenberg2021], Theorem 17.11: if `A` satisfies the positive-maximum principle and
the range of `lam - A` is dense, then the inverse of `lam - A.closure` is positive. -/
theorem dissipativeInverse_closure_nonneg {A : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ)}
    (hPMP : A.PositiveMaximumPrinciple) (hGdiss : A.closure.IsDissipative)
    {lam : ℝ} (hlam : 0 < lam)
    (hsurj : ∀ g : C₀(S, ℝ), ∃ f : A.closure.domain,
      lam • (f : C₀(S, ℝ)) - A.closure f = g)
    (hdenseRange : Dense (Set.range fun f : A.domain ↦ lam • (f : C₀(S, ℝ)) - A f)) :
    ∀ g : C₀(S, ℝ), (∀ x, 0 ≤ g x) →
      ∀ x, 0 ≤ dissipativeInverse hGdiss hlam hsurj g x := by
  intro g hg x
  let R : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) := dissipativeInverse hGdiss hlam hsurj
  by_contra hneg
  push Not at hneg
  let a : ℝ := R g x
  have ha : a < 0 := hneg
  let eps : ℝ := -a * lam / 2
  have heps : 0 < eps := by dsimp [eps]; nlinarith
  have hmem : g ∈ closure (Set.range fun f : A.domain ↦
      lam • (f : C₀(S, ℝ)) - A f) := hdenseRange g
  obtain ⟨h, hh_mem, hdist⟩ := (Metric.mem_closure_iff.mp hmem) eps heps
  obtain ⟨f, hf⟩ := hh_mem
  dsimp only at hf
  have hh_lower : ∀ y, -eps ≤ h y := by
    intro y
    have hcoord : |h y - g y| ≤ ‖h - g‖ := norm_apply_le_norm_zeroAtInfty (h - g) y
    have hnorm : ‖h - g‖ < eps := by simpa [dist_eq_norm, norm_sub_rev] using hdist
    linarith [neg_abs_le (h y - g y), hg y]
  have hf_lower : ∀ y, -eps ≤ (lam • (f : C₀(S, ℝ)) - A f) y := by
    intro y
    rw [hf]
    exact hh_lower y
  have hf_bound : ∀ y, -eps / lam ≤ (f : C₀(S, ℝ)) y :=
    le_of_sub_le_of_positiveMaximumPrinciple hPMP f hlam heps.le hf_lower
  let fG : A.closure.domain := ⟨(f : C₀(S, ℝ)), (LinearPMap.le_closure A).1 f.2⟩
  have hfG : lam • (fG : C₀(S, ℝ)) - A.closure fG = h := by
    have hA_f : A f = A.closure fG := (LinearPMap.le_closure A).2 rfl
    rw [← hA_f]
    exact hf
  have hR_h : R h = (f : C₀(S, ℝ)) :=
    dissipativeInverse_eq_of_sub_eq hGdiss hlam hsurj h fG hfG
  have hRh_ge : a / 2 ≤ R h x := by
    rw [hR_h]
    have hlow := hf_bound x
    have hdiv : -eps / lam = a / 2 := by
      dsimp [eps]
      field_simp
    linarith
  have hnorm_gh : ‖g - h‖ < eps := by simpa [dist_eq_norm] using hdist
  have hclose : |a - R h x| < -a / 2 := by
    have hRdiff : a - R h x = R (g - h) x := by
      dsimp [a]
      rw [map_sub R g h]
      rfl
    rw [hRdiff]
    calc |R (g - h) x| ≤ ‖R (g - h)‖ := norm_apply_le_norm_zeroAtInfty (R (g - h)) x
      _ ≤ ‖R‖ * ‖g - h‖ := R.le_opNorm _
      _ ≤ lam⁻¹ * ‖g - h‖ :=
          mul_le_mul_of_nonneg_right (norm_dissipativeInverse_le hGdiss hlam hsurj) (norm_nonneg _)
      _ < lam⁻¹ * eps := mul_lt_mul_of_pos_left hnorm_gh (inv_pos.mpr hlam)
      _ = -a / 2 := by
          dsimp [eps]
          field_simp
  linarith [(abs_lt.mp hclose).1, (abs_lt.mp hclose).2]

end Positive

end Kallenberg.Internal.Feller
