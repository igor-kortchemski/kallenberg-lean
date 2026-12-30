/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.OperatorCoreChecks
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Auxiliary results: checks of dissipative operators and of the convergence of generators

Lemmas for the proofs of the statements of `Kallenberg.Feller.Dissipative`. -/

@[expose] public section

open Filter
open scoped Topology

namespace Kallenberg.Internal.Feller

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a sequence of points tends to `p` and the distance of each term to the sets `G n` tends to
`0`, then the distance of `p` to `G n` tends to `0`. -/
private lemma tendsto_infDist_of_tendsto_point {α : Type*} [PseudoMetricSpace α] {G : ℕ → Set α} {p : α}
    {pseq : ℕ → α} (hp : Tendsto pseq atTop (𝓝 p))
    (h : ∀ k, Tendsto (fun n ↦ Metric.infDist (pseq k) (G n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Metric.infDist p (G n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hp) (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (h k)) (ε / 2) (by linarith)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hk' : dist p (pseq k) < ε / 2 := by
    rw [dist_comm]
    exact hk k le_rfl
  have hN' : Metric.infDist (pseq k) (G n) < ε / 2 := by
    have hd := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hd
  have hbound : Metric.infDist p (G n) ≤ Metric.infDist (pseq k) (G n) + dist p (pseq k) :=
    Metric.infDist_le_infDist_add_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  linarith

/-- `LinearPMap.ApproximatedOn` can be expressed by the distance between the graph of the limit
operator and the graphs of the approximating operators tending to zero. -/
theorem approximatedOn_iff_infDist {A : ℕ → E →ₗ.[ℝ] E} {A₀ : E →ₗ.[ℝ] E} (D : Submodule ℝ E) :
    LinearPMap.ApproximatedOn A A₀ D ↔
      ∀ f : A₀.domain, (f : E) ∈ D →
        Tendsto (fun n ↦ Metric.infDist ((f : E), A₀ f) ((A n).graph : Set (E × E))) atTop (𝓝 0) := by
  constructor
  · intro h f hfD
    obtain ⟨u, hu, hAu⟩ := h f hfD
    have hq : Tendsto (fun n ↦ ((u n : E), A n (u n))) atTop (𝓝 ((f : E), A₀ f)) :=
      hu.prodMk_nhds hAu
    have hdist0 : Tendsto (fun n ↦ dist ((u n : E), A n (u n)) ((f : E), A₀ f)) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hq
    have hdist : Tendsto (fun n ↦ dist ((f : E), A₀ f) ((u n : E), A n (u n))) atTop (𝓝 0) :=
      hdist0.congr (fun n ↦ dist_comm _ _)
    refine squeeze_zero (fun n ↦ Metric.infDist_nonneg) (fun n ↦ ?_) hdist
    exact Metric.infDist_le_dist_of_mem (LinearPMap.mem_graph (A n) (u n))
  · intro h f hfD
    have hinf := h f hfD
    choose q hq_mem hq_dist using fun n ↦
      (Metric.infDist_lt_iff (s := ((A n).graph : Set (E × E)))
        (by exact ⟨(0 : E × E), Submodule.zero_mem _⟩)).mp
        (by linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity] :
          Metric.infDist ((f : E), A₀ f) ((A n).graph : Set (E × E)) <
            Metric.infDist ((f : E), A₀ f) ((A n).graph : Set (E × E)) + 1 / (n + 1 : ℝ))
    have hq_tend : Tendsto q atTop (𝓝 ((f : E), A₀ f)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have hmain : Tendsto (fun n ↦ Metric.infDist ((f : E), A₀ f) ((A n).graph : Set (E × E)))
          atTop (𝓝 0) := hinf
      have hsmall : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hsum : Tendsto (fun n ↦
          Metric.infDist ((f : E), A₀ f) ((A n).graph : Set (E × E)) + 1 / (n + 1 : ℝ))
          atTop (𝓝 0) := by
        simpa using hmain.add hsmall
      refine squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_) hsum
      simpa [dist_comm] using (hq_dist n).le
    have hq' := (Prod.tendsto_iff q (f := atTop) ((f : E), A₀ f)).mp hq_tend
    choose u hu1 hu2 using fun n ↦ (LinearPMap.mem_graph_iff (A n)).mp (hq_mem n)
    refine ⟨u, hq'.1.congr (fun n ↦ (hu1 n).symm), hq'.2.congr (fun n ↦ (hu2 n).symm)⟩

/-- Check of `LinearPMap.IsDissipative`: a multiple of the identity is dissipative iff its scalar is
nonpositive. -/
theorem isDissipative_smul_id_iff [Nontrivial E] (c : ℝ) :
    ((c • LinearMap.id : E →ₗ[ℝ] E).toPMap ⊤).IsDissipative ↔ c ≤ 0 := by
  constructor
  · intro h
    by_contra hc
    have hc' : 0 < c := lt_of_not_ge hc
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    let f : ((c • LinearMap.id : E →ₗ[ℝ] E).toPMap ⊤).domain := ⟨v, Submodule.mem_top⟩
    have hspec := h c hc' f
    have hA : ((c • LinearMap.id : E →ₗ[ℝ] E).toPMap ⊤) f = c • v := by
      change ((c • LinearMap.id : E →ₗ[ℝ] E) v) = c • v
      simp
    have hfv : (f : E) = v := rfl
    rw [hA, hfv, sub_self, norm_zero] at hspec
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hpos : 0 < c * ‖v‖ := mul_pos hc' hvpos
    linarith
  · intro hc lam hlam f
    have hA : ((c • LinearMap.id : E →ₗ[ℝ] E).toPMap ⊤) f = c • (f : E) := by
      change ((c • LinearMap.id : E →ₗ[ℝ] E) (f : E)) = c • (f : E)
      simp
    rw [hA, ← sub_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ lam - c)]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg (f : E))

/-- The condition `LinearPMap.ApproximatedOn` does not depend on the choice of a core of the limit
operator. -/
theorem approximatedOn_iff_of_hasCore {A : ℕ → E →ₗ.[ℝ] E} {A₀ : E →ₗ.[ℝ] E} {D : Submodule ℝ E}
    (hA : A₀.IsClosed) (hD : A₀.HasCore D) :
    LinearPMap.ApproximatedOn A A₀ D ↔ LinearPMap.ApproximatedOn A A₀ A₀.domain := by
  constructor
  · intro hD_approx
    have hD_inf := (approximatedOn_iff_infDist (A := A) (A₀ := A₀) (D := D)).mp hD_approx
    refine (approximatedOn_iff_infDist (A := A) (A₀ := A₀) (D := A₀.domain)).mpr ?_
    intro f _
    have hseq : ∀ f : A₀.domain, ∃ v : ℕ → D, Tendsto (fun n ↦ (v n : E)) atTop (𝓝 f) ∧
        Tendsto (fun n ↦ A₀ ⟨v n, hD.le_domain (v n).2⟩) atTop (𝓝 (A₀ f)) :=
      ((List.TFAE.out (hasCore_tfae hA hD.le_domain) 1 3 rfl rfl).mp hD)
    obtain ⟨v, hv, hAv⟩ := hseq f
    let pseq : ℕ → E × E := fun k ↦ ((v k : E), A₀ ⟨v k, hD.le_domain (v k).2⟩)
    have hp : Tendsto pseq atTop (𝓝 ((f : E), A₀ f)) := hv.prodMk_nhds hAv
    have hk : ∀ k, Tendsto (fun n ↦ Metric.infDist (pseq k) ((A n).graph : Set (E × E)))
        atTop (𝓝 0) := by
      intro k
      simpa [pseq] using hD_inf ⟨(v k : E), hD.le_domain (v k).2⟩ (v k).2
    exact tendsto_infDist_of_tendsto_point hp hk
  · intro hA_approx f hfD
    exact hA_approx f (hD.le_domain hfD)

/-- For uniformly bounded operators on the whole space, `LinearPMap.ApproximatedOn` is strong
convergence. -/
theorem approximatedOn_top_iff_tendsto {B : ℕ → E →L[ℝ] E} {B₀ : E →L[ℝ] E}
    (hB : ∃ C, ∀ n, ‖B n‖ ≤ C) :
    LinearPMap.ApproximatedOn (fun n ↦ (B n : E →ₗ[ℝ] E).toPMap ⊤)
        ((B₀ : E →ₗ[ℝ] E).toPMap ⊤) ⊤ ↔
      ∀ f, Tendsto (fun n ↦ B n f) atTop (𝓝 (B₀ f)) := by
  obtain ⟨C, hC⟩ := hB
  constructor
  · intro h f
    let f₀ : ((B₀ : E →ₗ[ℝ] E).toPMap ⊤).domain := ⟨f, Submodule.mem_top⟩
    obtain ⟨u, hu, hBu⟩ := h f₀ Submodule.mem_top
    let v : ℕ → E := fun n ↦ (u n : E)
    have hv : Tendsto v atTop (𝓝 f) := hu
    have hBv : Tendsto (fun n ↦ B n (v n)) atTop (𝓝 (B₀ f)) := by
      change Tendsto (fun n ↦ ((fun n ↦ (B n : E →ₗ[ℝ] E).toPMap ⊤) n) (u n)) atTop
        (𝓝 (((B₀ : E →ₗ[ℝ] E).toPMap ⊤) f₀))
      exact hBu
    have hnorm : Tendsto (fun n ↦ ‖f - v n‖) atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ ↦ (f : E)) atTop (𝓝 f) := tendsto_const_nhds
      have h0 : Tendsto (fun n ↦ f - v n) atTop (𝓝 (0 : E)) := by
        simpa using hconst.sub hv
      simpa using h0.norm
    have hCnorm : Tendsto (fun n ↦ C * ‖f - v n‖) atTop (𝓝 0) := by
      simpa using hnorm.const_mul C
    have hBdiff : Tendsto (fun n ↦ ‖B n (v n) - B₀ f‖) atTop (𝓝 0) := by
      have hconstB : Tendsto (fun _ : ℕ ↦ B₀ f) atTop (𝓝 (B₀ f)) := tendsto_const_nhds
      have h0 : Tendsto (fun n ↦ B n (v n) - B₀ f) atTop (𝓝 (0 : E)) := by
        simpa using hBv.sub hconstB
      simpa using h0.norm
    have hsum : Tendsto (fun n ↦ C * ‖f - v n‖ + ‖B n (v n) - B₀ f‖) atTop (𝓝 0) := by
      simpa using hCnorm.add hBdiff
    have hbound : ∀ n, dist (B n f) (B₀ f) ≤ C * ‖f - v n‖ + ‖B n (v n) - B₀ f‖ := by
      intro n
      rw [dist_eq_norm]
      have hsplit : B n f - B₀ f = B n (f - v n) + (B n (v n) - B₀ f) := by
        rw [map_sub]
        abel
      rw [hsplit]
      calc ‖B n (f - v n) + (B n (v n) - B₀ f)‖
          ≤ ‖B n (f - v n)‖ + ‖B n (v n) - B₀ f‖ := norm_add_le _ _
        _ ≤ C * ‖f - v n‖ + ‖B n (v n) - B₀ f‖ := by
          gcongr
          calc ‖B n (f - v n)‖ ≤ ‖B n‖ * ‖f - v n‖ := (B n).le_opNorm _
            _ ≤ C * ‖f - v n‖ := mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)
    exact (tendsto_iff_dist_tendsto_zero).mpr
      (squeeze_zero (fun n ↦ dist_nonneg) hbound hsum)
  · intro htend f _
    let u : ∀ n, ((fun n ↦ (B n : E →ₗ[ℝ] E).toPMap ⊤) n).domain :=
      fun n ↦ ⟨(f : E), Submodule.mem_top⟩
    refine ⟨u, ?_, ?_⟩
    · have hu : (fun n ↦ (u n : E)) = fun _ ↦ (f : E) := rfl
      rw [hu]
      exact tendsto_const_nhds
    · dsimp [u]
      change Tendsto (fun n ↦ B n (f : E)) atTop (𝓝 (B₀ (f : E)))
      exact htend (f : E)

end Kallenberg.Internal.Feller
