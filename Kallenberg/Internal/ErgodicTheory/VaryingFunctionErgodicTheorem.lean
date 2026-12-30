/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.BirkhoffPointwiseConvergence
public import Kallenberg.Internal.ErgodicTheory.BirkhoffLpConvergence

/-! # Auxiliary results ([kallenberg2021], 25.8: varying functions, almost surely and in L^p)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.PointwiseErgodicTheorem`.

Both parts rest on one fact about averages of numbers `e m k`, `k < n`: the finitely many columns
`k < j` are bounded uniformly in `m`, so they do not contribute in the limit, and the other columns
are bounded, for large `m`, by a sequence with small averages. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section Average

variable {ι : Type*} [SemilatticeSup ι]

/-- Averages of an array `e m k` tend to `0`, as `m` and `n` tend to infinity independently, if
every column is bounded and if, for every `ε > 0`, the entries with `m` and `k` large are bounded by
a sequence whose averages are eventually at most `ε`. -/
private theorem tendsto_average_zero_of_le {e : ι → ℕ → ℝ≥0∞} {B : ℕ → ℝ≥0∞} (hB : ∀ k, B k ≠ ∞) (heB : ∀ m k, e m k ≤ B k)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ (a : ι) (j : ℕ) (u : ℕ → ℝ≥0∞), (∀ m, a ≤ m → ∀ k, j ≤ k → e m k ≤ u k) ∧
      ∀ᶠ n : ℕ in atTop, (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, u k ≤ ε) :
    Tendsto (fun q : ι × ℕ ↦ (q.2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range q.2, e q.1 k) (atTop ×ˢ atTop) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨a, j, u, h1, h2⟩ := h (ε / 2) hε2
  have hC : ∑ k ∈ Finset.range j, B k ≠ ∞ := ENNReal.sum_ne_top.2 fun k _ ↦ hB k
  have h3 : Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range j, B k) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hC)
  filter_upwards [(eventually_ge_atTop a).prod_mk (h2.and (ENNReal.tendsto_nhds_zero.1 h3 _ hε2))] with q ⟨hm, hn1, hn2⟩
  have h4 : ∑ k ∈ Finset.range q.2, e q.1 k ≤ ∑ k ∈ Finset.range j, B k + ∑ k ∈ Finset.range q.2, u k := by
    calc ∑ k ∈ Finset.range q.2, e q.1 k
        ≤ ∑ k ∈ Finset.range q.2, ((if k < j then B k else 0) + u k) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          split_ifs with hk
          · exact (heB _ k).trans le_self_add
          · simpa using h1 _ hm k (not_lt.1 hk)
      _ = ∑ k ∈ Finset.range q.2 with k < j, B k + ∑ k ∈ Finset.range q.2, u k := by
          rw [Finset.sum_add_distrib, Finset.sum_filter]
      _ ≤ _ := by
          gcongr
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
          exact hk.2
  calc (q.2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range q.2, e q.1 k
      ≤ (q.2 : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.range j, B k + ∑ k ∈ Finset.range q.2, u k) := by gcongr
    _ ≤ ε / 2 + ε / 2 := by
        rw [mul_add]
        exact add_le_add hn2 hn1
    _ = ε := ENNReal.add_halves ε

private theorem enorm_natCast_inv_le (n : ℕ) : ‖(n : ℝ)⁻¹‖ₑ ≤ (n : ℝ≥0∞)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [enorm_inv (Nat.cast_ne_zero.2 hn.ne'), Real.enorm_natCast]

end Average

section StateSpace

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {T : S → S}
  {ι : Type*} [Countable ι] [Nonempty ι] [SemilatticeSup ι] [(atTop : Filter ι).IsCountablyGenerated]

omit [IsProbabilityMeasure μ] in
/-- The suprema of `D m k` over `m ≥ a j` and `k ≥ j`, where `a` is a sequence that tends to
infinity in `ι`: they tend to `0` where `D` does. -/
private theorem exists_tail_bound {D : ι → ℕ → S → ℝ≥0∞} (hD : ∀ m k, Measurable (D m k)) {H : S → ℝ≥0∞} (hDH : ∀ m k x, D m k x ≤ H x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun q : ι × ℕ ↦ D q.1 q.2 x) (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ (a : ℕ → ι) (g : ℕ → S → ℝ≥0∞), (∀ j, Measurable (g j)) ∧ (∀ j x, g j x ≤ H x) ∧
      (∀ j m, a j ≤ m → ∀ k, j ≤ k → ∀ x, D m k x ≤ g j x) ∧ ∀ᵐ x ∂μ, Tendsto (fun j ↦ g j x) atTop (𝓝 0) := by
  obtain ⟨a, -, ha⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  refine ⟨a, fun j x ↦ ⨆ (m : ι) (_ : a j ≤ m) (k : ℕ) (_ : j ≤ k), D m k x, fun j ↦ ?_, fun j x ↦ ?_, fun j m hm k hk x ↦ ?_, ?_⟩
  · exact .iSup fun m ↦ .iSup_Prop _ (.iSup fun k ↦ .iSup_Prop _ (hD m k))
  · exact iSup₂_le fun m _ ↦ iSup₂_le fun k _ ↦ hDH m k x
  · exact le_iSup₂_of_le m hm (le_iSup₂_of_le k hk le_rfl)
  · filter_upwards [hlim] with x hx
    rw [ENNReal.tendsto_nhds_zero] at hx ⊢
    intro ε hε
    have h1 := hx ε hε
    rw [prod_atTop_atTop_eq, eventually_atTop] at h1
    obtain ⟨⟨m₀, k₀⟩, h2⟩ := h1
    filter_upwards [ha.eventually_ge_atTop m₀, eventually_ge_atTop k₀] with j hj1 hj2
    exact iSup₂_le fun m hm ↦ iSup₂_le fun k hk ↦ h2 (m, k) ⟨hj1.trans hm, hj2.trans hk⟩

/-- If `g j → 0` almost everywhere with an integrable bound, then the lower limit of the conditional
expectations of `g j` given the invariant σ-field is `0`. -/
private theorem ae_liminf_condLExp_eq_zero (T : S → S) {g : ℕ → S → ℝ≥0∞} (hg : ∀ j, Measurable (g j)) {H : S → ℝ≥0∞}
    (hHi : ∫⁻ x, H x ∂μ ≠ ∞) (hgH : ∀ j x, g j x ≤ H x) (hg0 : ∀ᵐ x ∂μ, Tendsto (fun j ↦ g j x) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, liminf (fun j ↦ (μ⁻[g j | MeasurableSpace.invariants T]) x) atTop = 0 := by
  have hint : Tendsto (fun j ↦ ∫⁻ x, g j x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_lintegral_of_dominated_convergence H hg (fun j ↦ .of_forall (hgH j)) hHi hg0
  have hmeas (j : ℕ) : Measurable (μ⁻[g j | MeasurableSpace.invariants T]) := measurable_condLExp' _ _ _
  refine (lintegral_eq_zero_iff (Measurable.liminf hmeas)).1 (le_antisymm ((lintegral_liminf_le hmeas).trans ?_) zero_le)
  simp only [lintegral_condLExp (MeasurableSpace.invariants_le T)]
  exact hint.liminf_eq.le

/-- Averages along the orbits of functions `D m k` with values in `[0, ∞]`, which have an integrable
bound and tend to `0` almost everywhere, tend to `0` almost everywhere, as `m` and `n` tend to
infinity independently. -/
private theorem ae_tendsto_average_zero (hT : MeasurePreserving T μ μ) {D : ι → ℕ → S → ℝ≥0∞} (hD : ∀ m k, Measurable (D m k))
    {H : S → ℝ≥0∞} (hH : Measurable H) (hHi : ∫⁻ x, H x ∂μ ≠ ∞) (hDH : ∀ m k x, D m k x ≤ H x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun q : ι × ℕ ↦ D q.1 q.2 x) (atTop ×ˢ atTop) (𝓝 0)) :
    ∀ᵐ x ∂μ, Tendsto (fun q : ι × ℕ ↦ (q.2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range q.2, D q.1 k (T^[k] x)) (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨a, g, hg, hgH, hDg, hg0⟩ := exists_tail_bound hD hDH hlim
  have hfin : ∀ᵐ x ∂μ, ∀ k : ℕ, H (T^[k] x) ≠ ∞ :=
    ae_all_iff.2 fun k ↦ (hT.iterate k).quasiMeasurePreserving.ae ((ae_lt_top hH hHi).mono fun _ hx ↦ hx.ne)
  have hbirk := ae_all_iff.2 fun j ↦ MeasurePreserving.ae_tendsto_birkhoffAverage_condLExp hT (hg j)
  filter_upwards [ae_liminf_condLExp_eq_zero T hg hHi hgH hg0, hfin, hbirk] with x h1 h2 h3
  refine tendsto_average_zero_of_le (e := fun m k ↦ D m k (T^[k] x)) h2 (fun m k ↦ hDH m k _) fun ε hε ↦ ?_
  obtain ⟨j, hj⟩ := (frequently_lt_of_liminf_lt (by isBoundedDefault) (h1.trans_lt hε)).exists
  exact ⟨a j, j, fun k ↦ g j (T^[k] x), fun m hm k hk ↦ hDg j m hm k hk _, ((h3 j).eventually_lt_const hj).mono fun _ ↦ le_of_lt⟩

/-- Step for [kallenberg2021], Corollary 25.8 (i) (Maker), for a map `T` that preserves a
probability measure `μ`, and with the first index in a countable directed set `ι`, such as `ℕ` or
`ℕ^d`: if `F m k → f` almost everywhere, as `m` and `k` tend to infinity independently, and if
`sup_{m,k} |F m k|` is integrable, then the averages `n⁻¹ ∑_{k < n} F m k (T^k x)` converge almost
everywhere to the conditional expectation of `f` given the invariant σ-field, as `m` and `n` tend to
infinity independently. -/
theorem ae_tendsto_average_varying (hT : MeasurePreserving T μ μ) {f : S → ℝ} {F : ι → ℕ → S → ℝ}
    (hF : ∀ m k, Measurable (F m k)) (hlim : ∀ᵐ x ∂μ, Tendsto (fun q : ι × ℕ ↦ F q.1 q.2 x) (atTop ×ˢ atTop) (𝓝 (f x)))
    (hsup : (∫⁻ x, (⨆ (m : ι) (k : ℕ), ‖F m k x‖ₑ) ∂μ) < ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun q : ι × ℕ ↦ (q.2 : ℝ)⁻¹ * ∑ k ∈ Finset.range q.2, F q.1 k (T^[k] x)) (atTop ×ˢ atTop)
      (𝓝 ((μ[f | MeasurableSpace.invariants T]) x)) := by
  let G : S → ℝ≥0∞ := fun x ↦ ⨆ (m : ι) (k : ℕ), ‖F m k x‖ₑ
  have hG : Measurable G := .iSup fun m ↦ .iSup fun k ↦ (hF m k).enorm
  have hFG (m : ι) (k : ℕ) (x : S) : ‖F m k x‖ₑ ≤ G x := le_iSup₂ (f := fun m k ↦ ‖F m k x‖ₑ) m k
  have hf : AEMeasurable f μ :=
    aemeasurable_of_tendsto_metrizable_ae (atTop ×ˢ atTop : Filter (ι × ℕ)) (fun q ↦ (hF q.1 q.2).aemeasurable) hlim
  have hfG : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ G x := by
    filter_upwards [hlim] with x hx
    exact le_of_tendsto hx.enorm (.of_forall fun q ↦ hFG q.1 q.2 x)
  have hfi : Integrable f μ := ⟨hf.aestronglyMeasurable, (lintegral_mono_ae hfG).trans_lt hsup⟩
  let f' : S → ℝ := hf.mk f
  have hf' : Measurable f' := hf.measurable_mk
  have hff' : f =ᵐ[μ] f' := hf.ae_eq_mk
  have hfi' : Integrable f' μ := hfi.congr hff'
  have key := ae_tendsto_average_zero hT (D := fun m k x ↦ ‖F m k x - f' x‖ₑ) (H := fun x ↦ G x + ‖f' x‖ₑ)
    (fun m k ↦ ((hF m k).sub hf').enorm) (hG.add hf'.enorm)
    (by
      rw [lintegral_add_left hG]
      exact (ENNReal.add_lt_top.2 ⟨hsup, hfi'.2⟩).ne)
    (fun m k x ↦ enorm_sub_le.trans (add_le_add (hFG m k x) le_rfl))
    (by
      filter_upwards [hlim, hff'] with x hx hx'
      rw [hx'] at hx
      simpa using (hx.sub_const (f' x)).enorm)
  filter_upwards [key, MeasurePreserving.ae_tendsto_birkhoffAverage_condExp hT hfi',
    condExp_congr_ae (m := MeasurableSpace.invariants T) hff'] with x h1 h2 h3
  rw [h3]
  have h4 : Tendsto (fun q : ι × ℕ ↦ (q.2 : ℝ)⁻¹ * ∑ k ∈ Finset.range q.2, (F q.1 k (T^[k] x) - f' (T^[k] x)))
      (atTop ×ˢ atTop) (𝓝 0) := by
    refine tendsto_zero_iff_enorm_tendsto_zero.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun _ ↦ zero_le) fun q ↦ ?_)
    rw [enorm_mul]
    exact mul_le_mul' (enorm_natCast_inv_le _) (enorm_sum_le _ _)
  have h5 := h4.add (h2.comp tendsto_snd)
  rw [zero_add] at h5
  refine h5.congr fun q ↦ ?_
  simp only [Function.comp_apply, birkhoffAverage, birkhoffSum, smul_eq_mul]
  rw [← mul_add, ← Finset.sum_add_distrib]
  simp only [sub_add_cancel]

end StateSpace

section Targets

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], Corollary 25.8 (i) (Maker): let `f_{m,k} → f` almost everywhere for the law of
`ξ`, as `m, k → ∞` independently, and let `sup_{m,k} |f_{m,k}|` be integrable. Then
`n⁻¹ ∑_{k < n} f_{m,k}(T^k ξ) → E(f(ξ) | 𝓘_ξ)` almost surely, as `m, n → ∞` independently. The limit
`f` is almost everywhere equal to a measurable function, so its measurability is not a hypothesis.
-/
theorem ae_tendsto_inv_mul_sum_varying_condExp_invariants [IsProbabilityMeasure P] {ξ : Ω → S} (hξ : Measurable ξ) {T : S → S}
    (hT : MeasurePreserving T (P.map ξ) (P.map ξ)) {f : S → ℝ} {F : ℕ → ℕ → S → ℝ}
    (hF : ∀ m k, Measurable (F m k)) (hlim : ∀ᵐ s ∂P.map ξ, Tendsto (fun q : ℕ × ℕ ↦ F q.1 q.2 s) (atTop ×ˢ atTop) (𝓝 (f s)))
    (hsup : (∫⁻ s, (⨆ (m : ℕ) (k : ℕ), ‖F m k s‖ₑ) ∂P.map ξ) < ∞) :
    ∀ᵐ ω ∂P, Tendsto (fun q : ℕ × ℕ ↦ (q.2 : ℝ)⁻¹ * ∑ k ∈ Finset.range q.2, F q.1 k (T^[k] (ξ ω))) (atTop ×ˢ atTop)
      (𝓝 (P[fun ω ↦ f (ξ ω) | (MeasurableSpace.invariants T).comap ξ] ω)) := by
  have : IsProbabilityMeasure (P.map ξ) := (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  have hf : Integrable f (P.map ξ) := by
    refine ⟨(aemeasurable_of_tendsto_metrizable_ae (atTop ×ˢ atTop : Filter (ℕ × ℕ))
      (fun q ↦ (hF q.1 q.2).aemeasurable) hlim).aestronglyMeasurable, (lintegral_mono_ae ?_).trans_lt hsup⟩
    filter_upwards [hlim] with x hx
    exact le_of_tendsto hx.enorm (.of_forall fun q ↦ le_iSup₂ (f := fun m k ↦ ‖F m k x‖ₑ) q.1 q.2)
  filter_upwards [ae_of_ae_map hξ.aemeasurable (ae_tendsto_average_varying hT hF hlim hsup),
    condExp_comp_measurePreserving (MeasurableSpace.invariants_le T) (hξ.measurePreserving P) hf] with ω h1 h2
  exact (congrArg 𝓝 h2).symm ▸ h1

/-- [kallenberg2021], Corollary 25.8 (ii), with one more hypothesis: let `f_{m,k} → f` in `L^p`,
`1 ≤ p < ∞`, as `m, k → ∞` independently, and let `sup_m ‖f_{m,k}‖_p < ∞` for every fixed `k`. Then
the averages of part (i) converge in `L^p`, as `m, n → ∞` independently. Without the second
hypothesis the averages need not converge. -/
theorem tendsto_eLpNorm_inv_mul_sum_varying_sub_condExp_invariants [IsProbabilityMeasure P] {ξ : Ω → S} (hξ : Measurable ξ) {T : S → S}
    (hT : MeasurePreserving T (P.map ξ) (P.map ξ)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : S → ℝ} (hf : Measurable f)
    {F : ℕ → ℕ → S → ℝ} (hF : ∀ m k, Measurable (F m k))
    (hlim : Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (F q.1 q.2 - f) p (P.map ξ)) (atTop ×ˢ atTop) (𝓝 0))
    (hbdd : ∀ k, (⨆ m, eLpNorm (F m k) p (P.map ξ)) < ∞) :
    Tendsto (fun q : ℕ × ℕ ↦ eLpNorm (fun ω ↦ (q.2 : ℝ)⁻¹ * ∑ k ∈ Finset.range q.2, F q.1 k (T^[k] (ξ ω)) -
      P[fun ω ↦ f (ξ ω) | (MeasurableSpace.invariants T).comap ξ] ω) p P) (atTop ×ˢ atTop) (𝓝 0) := by
  have hle (m k : ℕ) : eLpNorm (F m k) p (P.map ξ) ≤ ⨆ m, eLpNorm (F m k) p (P.map ξ) :=
    le_iSup (fun m ↦ eLpNorm (F m k) p (P.map ξ)) m
  have hfp : MemLp f p (P.map ξ) := by
    obtain ⟨q, hq⟩ := (hlim.eventually_lt_const ENNReal.zero_lt_top).exists
    have h1 : MemLp (F q.1 q.2) p (P.map ξ) := (hle _ _).trans_lt (hbdd _)
    have h2 : MemLp (F q.1 q.2 - f) p (P.map ξ) := hq
    simpa using h1.sub h2
  have h1 : Tendsto (fun q : ℕ × ℕ ↦ (q.2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range q.2, eLpNorm (F q.1 k - f) p (P.map ξ))
      (atTop ×ˢ atTop) (𝓝 0) := by
    refine tendsto_average_zero_of_le (e := fun m k ↦ eLpNorm (F m k - f) p (P.map ξ))
      (B := fun k ↦ (⨆ m, eLpNorm (F m k) p (P.map ξ)) + eLpNorm f p (P.map ξ))
      (fun k ↦ (ENNReal.add_lt_top.2 ⟨hbdd k, hfp⟩).ne)
      (fun m k ↦ (eLpNorm_sub_le hp).trans (add_le_add (hle m k) le_rfl)) fun ε hε ↦ ?_
    have h2 := ENNReal.tendsto_nhds_zero.1 hlim ε hε
    rw [prod_atTop_atTop_eq, eventually_atTop] at h2
    obtain ⟨⟨a, j⟩, h3⟩ := h2
    refine ⟨a, j, fun _ ↦ ε, fun m hm k hk ↦ h3 (m, k) ⟨hm, hk⟩, .of_forall fun n ↦ ?_⟩
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_of_le_one_left zero_le (ENNReal.inv_mul_le_one _)
  have h2 := h1.add ((tendsto_eLpNorm_inv_mul_sum_sub_condExp_invariants hξ hT hp hp' hfp).comp tendsto_snd)
  rw [zero_add] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le) fun q ↦ ?_
  have hcomp (k : ℕ) : eLpNorm ((F q.1 k - f) ∘ (T^[k] ∘ ξ)) p P = eLpNorm (F q.1 k - f) p (P.map ξ) :=
    eLpNorm_comp_measurePreserving ((hF _ _).sub hf).aestronglyMeasurable ((hT.iterate k).comp (hξ.measurePreserving P))
  have hsum : eLpNorm ((q.2 : ℝ)⁻¹ • ∑ k ∈ Finset.range q.2, (F q.1 k - f) ∘ (T^[k] ∘ ξ)) p P ≤
      (q.2 : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range q.2, eLpNorm (F q.1 k - f) p (P.map ξ) := by
    rw [eLpNorm_const_smul]
    refine mul_le_mul' (enorm_natCast_inv_le _) ((eLpNorm_sum_le hp).trans_eq ?_)
    exact Finset.sum_congr rfl fun k _ ↦ hcomp k
  refine le_trans (le_of_eq ?_) ((eLpNorm_add_le hp).trans (add_le_add hsum le_rfl))
  congr 1
  ext ω
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_sub_distrib]
  ring

end Targets

end Kallenberg.Internal.ErgodicTheory
