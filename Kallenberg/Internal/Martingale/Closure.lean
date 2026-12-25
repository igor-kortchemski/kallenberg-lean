/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Conditioning.ConditionalIndependenceProperties
public import Kallenberg.Internal.Martingale.Crossings

/-! # Auxiliary results ([kallenberg2021], 9.22–9.26)

Lemmas for the proofs of the statements of `Kallenberg.Martingale.Convergence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Martingale

/-! ### Convergence along a linear order, tested on monotone sequences -/

section Sequences

variable {ι X : Type*} [LinearOrder ι] [Nonempty ι] [PseudoMetricSpace X] [CompleteSpace X]

private theorem exists_tendsto_atTop_of_monotone {F : ι → X}
    (h : ∀ s : ℕ → ι, Monotone s → ∃ l, Tendsto (fun n ↦ F (s n)) atTop (𝓝 l)) :
    ∃ l, Tendsto F atTop (𝓝 l) := by
  rw [← cauchy_map_iff_exists_tendsto]
  by_contra hc
  rw [Metric.cauchy_iff] at hc
  push Not at hc
  obtain ⟨ε, hε, hc⟩ := hc inferInstance
  have hstep (t : ι) : ∃ u, t ≤ u ∧ ε / 2 ≤ dist (F u) (F t) := by
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ :=
      hc (F '' Set.Ici t) (image_mem_map (Ici_mem_atTop t))
    by_contra! hcon
    linarith [dist_triangle_right (F x) (F y) (F t), hcon x hx, hcon y hy]
  choose g hg hg' using hstep
  obtain ⟨t₀⟩ := ‹Nonempty ι›
  have hs (n : ℕ) : g^[n + 1] t₀ = g (g^[n] t₀) := Function.iterate_succ_apply' g n t₀
  obtain ⟨l, hl⟩ := h (fun n ↦ g^[n] t₀)
    (monotone_nat_of_le_succ fun n ↦ by rw [hs]; exact hg _)
  have h1 := (hl.comp (tendsto_add_atTop_nat 1)).dist hl
  rw [dist_self] at h1
  have h2 : ε / 2 ≤ 0 := ge_of_tendsto' h1 fun n ↦ by
    simp only [Function.comp_apply, hs]
    exact hg' _
  linarith

private theorem exists_tendsto_atBot_of_antitone {F : ι → X}
    (h : ∀ s : ℕ → ι, Antitone s → ∃ l, Tendsto (fun n ↦ F (s n)) atTop (𝓝 l)) :
    ∃ l, Tendsto F atBot (𝓝 l) :=
  exists_tendsto_atTop_of_monotone (ι := ιᵒᵈ) (F := fun t ↦ F (OrderDual.ofDual t))
    fun s hs ↦ h (fun n ↦ OrderDual.ofDual (s n)) fun _ _ hij ↦ hs hij

end Sequences

/-! ### 9.22 and 9.23 -/

section Closure

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The filtration `𝓕 (e k)` in discrete time, for a monotone sequence `e` of indices. -/
private def monotoneSeqFiltration [Preorder ι] (𝓕 : Filtration ι m) {e : ℕ → ι} (he : Monotone e) :
    Filtration ℕ m where
  seq k := 𝓕 (e k)
  mono' _ _ hij := 𝓕.mono (he hij)
  le' _ := 𝓕.le _

private theorem martingale_monotoneSeq [Preorder ι] {𝓕 : Filtration ι m} {M : ι → Ω → ℝ}
    (hM : Martingale M 𝓕 P) {e : ℕ → ι} (he : Monotone e) :
    Martingale (fun k ↦ M (e k)) (monotoneSeqFiltration 𝓕 he) P :=
  ⟨fun _ ↦ hM.1 _, fun _ _ hij ↦ hM.2 _ _ (he hij)⟩

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem ae_eq_condExp_of_tendsto_eLpNorm [LinearOrder ι] {𝓕 : Filtration ι m}
    {M : ι → Ω → ℝ} (hM : Martingale M 𝓕 P) {ξ : Ω → ℝ} (hξ : Integrable ξ P)
    (h : Tendsto (fun t ↦ eLpNorm (M t - ξ) 1 P) atTop (𝓝 0)) (t : ι) :
    M t =ᵐ[P] P[ξ | 𝓕 t] := by
  have hne : Nonempty ι := ⟨t⟩
  rw [← sub_ae_eq_zero, ← eLpNorm_eq_zero_iff one_ne_zero, ← nonpos_iff_eq_zero]
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop t] with u hu
  refine le_trans (eLpNorm_congr_ae ?_).le (eLpNorm_condExp_le_eLpNorm (m := 𝓕 t) _ le_rfl)
  filter_upwards [condExp_sub (hM.integrable u) hξ (𝓕 t), hM.2 t u hu] with ω h1 h2
  rw [h1, Pi.sub_apply, Pi.sub_apply, h2]

/-- [kallenberg2021], before Theorem 9.22: a martingale extends to a martingale on the index set
with an added last element, for some extension of the filtration, iff it is given by the conditional
expectations of an integrable variable. -/
theorem exists_martingale_withTop_iff [LinearOrder ι] {𝓕 : Filtration ι m} {M : ι → Ω → ℝ} :
    (∃ (𝓖 : Filtration (WithTop ι) m) (N : WithTop ι → Ω → ℝ), (∀ t : ι, 𝓖 t = 𝓕 t) ∧
        (∀ t : ι, N t = M t) ∧ Martingale N 𝓖 P) ↔
      StronglyAdapted 𝓕 M ∧ ∃ ξ : Ω → ℝ, Integrable ξ P ∧ ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t] := by
  constructor
  · rintro ⟨𝓖, N, h𝓖, hN, hmart⟩
    refine ⟨fun t ↦ ?_, N ⊤, hmart.integrable ⊤, fun t ↦ ?_⟩
    · rw [← hN t, ← h𝓖 t]
      exact hmart.1 t
    · rw [← hN t, ← h𝓖 t]
      exact (hmart.2 t ⊤ le_top).symm
  · rintro ⟨hM, ξ, hξ, h⟩
    let 𝓖 : Filtration (WithTop ι) m :=
      { seq := WithTop.recTopCoe m 𝓕
        mono' := by
          intro s t hst
          induction t using WithTop.recTopCoe with
          | top =>
            induction s using WithTop.recTopCoe with
            | top => exact le_rfl
            | coe s => exact 𝓕.le s
          | coe t =>
            induction s using WithTop.recTopCoe with
            | top => exact absurd hst (by simp)
            | coe s => exact 𝓕.mono (WithTop.coe_le_coe.1 hst)
        le' := by
          intro t
          induction t using WithTop.recTopCoe with
          | top => exact le_rfl
          | coe t => exact 𝓕.le t }
    let N : WithTop ι → Ω → ℝ := WithTop.recTopCoe (hξ.aestronglyMeasurable.mk ξ) M
    have hmk : hξ.aestronglyMeasurable.mk ξ =ᵐ[P] ξ := hξ.aestronglyMeasurable.ae_eq_mk.symm
    refine ⟨𝓖, N, fun _ ↦ rfl, fun _ ↦ rfl, fun t ↦ ?_, fun s t hst ↦ ?_⟩
    · induction t using WithTop.recTopCoe with
      | top => exact hξ.aestronglyMeasurable.stronglyMeasurable_mk
      | coe t => exact hM t
    · induction t using WithTop.recTopCoe with
      | top =>
        induction s using WithTop.recTopCoe with
        | top =>
          exact (condExp_of_stronglyMeasurable le_rfl
            hξ.aestronglyMeasurable.stronglyMeasurable_mk (hξ.congr hmk.symm)).eventuallyEq
        | coe s => exact (condExp_congr_ae hmk).trans (h s).symm
      | coe t =>
        induction s using WithTop.recTopCoe with
        | top => exact absurd hst (by simp)
        | coe s =>
          exact (condExp_congr_ae (h t)).trans ((condExp_condExp_of_le
            (𝓕.mono (WithTop.coe_le_coe.1 hst)) (𝓕.le t)).trans (h s).symm)

omit [IsProbabilityMeasure P] in
/-- Convergence in `Lᵖ` along a linear order, tested on monotone sequences of indices. -/
private theorem exists_tendsto_eLpNorm_of_monotone [LinearOrder ι] [Nonempty ι] {p : ℝ≥0∞}
    (hp : 1 ≤ p) {M : ι → Ω → ℝ} (hM : ∀ t, MemLp (M t) p P)
    (h : ∀ s : ℕ → ι, Monotone s → ∃ ξ : Ω → ℝ, MemLp ξ p P ∧
      Tendsto (fun n ↦ eLpNorm (M (s n) - ξ) p P) atTop (𝓝 0)) :
    ∃ ξ : Ω → ℝ, MemLp ξ p P ∧ Tendsto (fun t ↦ eLpNorm (M t - ξ) p P) atTop (𝓝 0) := by
  have hfact : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨l, hl⟩ := exists_tendsto_atTop_of_monotone (F := fun t ↦ (hM t).toLp (M t))
    fun s hs ↦ by
      obtain ⟨ξ, hξ, hs'⟩ := h s hs
      exact ⟨hξ.toLp ξ, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n ↦ hM (s n)) ξ hξ).2 hs'⟩
  refine ⟨l, Lp.memLp l, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hM l (Lp.memLp l)).1 ?_⟩
  rwa [Lp.toLp_coeFn]

/-- [kallenberg2021], Theorem 9.22: for a martingale, uniform integrability, closability by an
integrable variable and convergence in `L¹` at the upper end of the index set are equivalent; and
any limit in `L¹` closes the martingale. -/
theorem martingale_uniformIntegrable_tfae [LinearOrder ι] {𝓕 : Filtration ι m} {M : ι → Ω → ℝ}
    (hM : Martingale M 𝓕 P) :
    [UniformIntegrable M 1 P,
      ∃ ξ : Ω → ℝ, Integrable ξ P ∧ ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t],
      ∃ ξ : Ω → ℝ, Integrable ξ P ∧
        Tendsto (fun t ↦ eLpNorm (M t - ξ) 1 P) atTop (𝓝 0)].TFAE ∧
      ∀ ξ : Ω → ℝ, Integrable ξ P → Tendsto (fun t ↦ eLpNorm (M t - ξ) 1 P) atTop (𝓝 0) →
        ∀ t, M t =ᵐ[P] P[ξ | 𝓕 t] := by
  refine ⟨?_, fun ξ hξ h ↦ ae_eq_condExp_of_tendsto_eLpNorm hM hξ h⟩
  tfae_have 1 → 3 := by
    intro hU
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨0, integrable_zero _ _ _, by simp [filter_eq_bot_of_isEmpty]⟩
    obtain ⟨ξ, hξ, h⟩ := exists_tendsto_eLpNorm_of_monotone le_rfl hU.memLp fun s hs ↦ by
      have hs' := martingale_monotoneSeq hM hs
      have hUs : UniformIntegrable (fun n ↦ M (s n)) 1 P :=
        ⟨hU.1.comp s, hU.2.imp fun C hC n ↦ hC (s n)⟩
      obtain ⟨C, hC⟩ := hUs.2
      exact ⟨_, hs'.submartingale.memLp_limitProcess hC,
        hs'.submartingale.tendsto_eLpNorm_one_limitProcess hUs⟩
    exact ⟨ξ, hξ.integrable le_rfl, h⟩
  tfae_have 3 → 2 := fun ⟨ξ, hξ, h⟩ ↦ ⟨ξ, hξ, ae_eq_condExp_of_tendsto_eLpNorm hM hξ h⟩
  tfae_have 2 → 1 := fun ⟨ξ, hξ, h⟩ ↦
    (hξ.uniformIntegrable_condExp 𝓕.le).ae_eq fun t ↦ (h t).symm
  tfae_finish

/-- The conditional expectations of a variable of `Lᵖ` have uniformly integrable `p`-th powers. -/
private theorem unifIntegrable_condExp {κ : Type*} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {ξ : Ω → ℝ} (hξ : MemLp ξ p P) (𝓐 : κ → MeasurableSpace Ω) :
    UnifIntegrable (fun i ↦ P[ξ | 𝓐 i]) p P := by
  rw [unifIntegrable_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨h, hh, hhp⟩ := hξ.exists_simpleFunc_eLpNorm_sub_lt hp' hε2.ne'
  obtain ⟨C, hC⟩ := h.exists_forall_norm_le
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le hp).ne' hp'
  have ht : Tendsto (fun δ : ℝ≥0∞ ↦ δ ^ p.toReal⁻¹ * ENNReal.ofReal C) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun δ : ℝ≥0∞ ↦ δ ^ p.toReal⁻¹ * ENNReal.ofReal C :=
      (ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).comp ENNReal.continuous_rpow_const
    have h2 := h1.tendsto 0
    rwa [ENNReal.zero_rpow_of_pos (inv_pos.2 hp0), zero_mul] at h2
  obtain ⟨δ, hδ, hδ'⟩ := ENNReal.nhds_zero_basis_Iic.eventually_iff.1
    (ENNReal.tendsto_nhds_zero.1 ht _ hε2)
  refine ⟨δ, hδ, fun i s hs ↦ ?_⟩
  have e : P[ξ | 𝓐 i] =ᵐ[P] P[ξ - ⇑h | 𝓐 i] + P[⇑h | 𝓐 i] := by
    filter_upwards [condExp_sub (hξ.integrable hp) (hhp.integrable hp) (𝓐 i)] with ω hω
    simp [hω]
  have h1 : eLpNorm (P[ξ - ⇑h | 𝓐 i]) p (P.restrict s) ≤ ε / 2 :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((eLpNorm_condExp_le_eLpNorm _ hp).trans hh.le)
  have h2 : eLpNorm (P[⇑h | 𝓐 i]) p (P.restrict s) ≤ ε / 2 := by
    refine (eLpNorm_le_of_ae_bound (C := C) integrable_condExp.aestronglyMeasurable.restrict
      (ae_restrict_of_ae (ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ hC)))).trans ?_
    rw [Measure.restrict_apply_univ]
    exact hδ' hs
  calc eLpNorm (P[ξ | 𝓐 i]) p (P.restrict s)
      = eLpNorm (P[ξ - ⇑h | 𝓐 i] + P[⇑h | 𝓐 i]) p (P.restrict s) :=
        eLpNorm_congr_ae (ae_restrict_of_ae e)
    _ ≤ ε / 2 + ε / 2 := (eLpNorm_add_le hp).trans (add_le_add h1 h2)
    _ = ε := ENNReal.add_halves _

/-- A family bounded in `Lᵖ` with `p > 1` is uniformly integrable. -/
private theorem uniformIntegrable_one_of_eLpNorm_le {κ : Type*} {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p ≠ ∞) {X : κ → Ω → ℝ} {C : ℝ≥0} (hC : ∀ i, eLpNorm (X i) p P ≤ C) :
    UniformIntegrable X 1 P := by
  refine ⟨?_, C, fun i ↦ (eLpNorm_le_eLpNorm_of_exponent_le hp.le).trans (hC i)⟩
  rw [unifIntegrable_iff]
  intro ε hε
  have hp1 : 1 < p.toReal := by simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp').2 hp
  set a : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal with ha
  have ha0 : 0 < a := by
    rw [ha, ENNReal.toReal_one, div_one, sub_pos, div_lt_one (by linarith)]
    exact hp1
  have ht : Tendsto (fun δ : ℝ≥0∞ ↦ (C : ℝ≥0∞) * δ ^ a) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun δ : ℝ≥0∞ ↦ (C : ℝ≥0∞) * δ ^ a :=
      (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp ENNReal.continuous_rpow_const
    have h2 := h1.tendsto 0
    rwa [ENNReal.zero_rpow_of_pos ha0, mul_zero] at h2
  obtain ⟨δ, hδ, hδ'⟩ := ENNReal.nhds_zero_basis_Iic.eventually_iff.1
    (ENNReal.tendsto_nhds_zero.1 ht ε hε)
  refine ⟨δ, hδ, fun i s hs ↦ ?_⟩
  have hm : AEStronglyMeasurable (X i) P :=
    MemLp.aestronglyMeasurable (p := p) ((hC i).trans_lt ENNReal.coe_lt_top)
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.le hm.restrict).trans ?_
  rw [Measure.restrict_apply_univ]
  exact (mul_le_mul_left ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC i)) _).trans
    (hδ' hs)

private theorem exists_tendsto_eLpNorm_nat {𝓖 : Filtration ℕ m} {X : ℕ → Ω → ℝ}
    (hX : Martingale X 𝓖 P) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) {C : ℝ≥0}
    (hC : ∀ n, eLpNorm (X n) p P ≤ C) :
    ∃ ξ : Ω → ℝ, MemLp ξ p P ∧ Tendsto (fun n ↦ eLpNorm (X n - ξ) p P) atTop (𝓝 0) := by
  have hU := uniformIntegrable_one_of_eLpNorm_le hp hp' hC
  have hξ := hX.submartingale.memLp_limitProcess hC
  refine ⟨_, hξ, tendsto_Lp_finite_of_tendsto_ae hp.le hp' hU.aestronglyMeasurable hξ ?_
    (hX.submartingale.ae_tendsto_limitProcess_of_uniformIntegrable hU)⟩
  exact (unifIntegrable_condExp hp.le hp' hξ (fun n ↦ 𝓖 n)).ae_eq
    fun n ↦ (hX.ae_eq_condExp_limitProcess hU n).symm

/-- [kallenberg2021], Corollary 9.23: for `1 < p < ∞`, a martingale converges in `Lᵖ` at the upper
end of the index set iff it is bounded in `Lᵖ`. -/
theorem martingale_exists_tendsto_eLpNorm_iff [LinearOrder ι] {𝓕 : Filtration ι m}
    {M : ι → Ω → ℝ} (hM : Martingale M 𝓕 P) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    (∃ ξ : Ω → ℝ, MemLp ξ p P ∧ Tendsto (fun t ↦ eLpNorm (M t - ξ) p P) atTop (𝓝 0)) ↔
      (⨆ t, eLpNorm (M t) p P) < ∞ := by
  constructor
  · rintro ⟨ξ, hξ, h⟩
    refine lt_of_le_of_lt (iSup_le fun t ↦ ?_) hξ
    have h1 : Tendsto (fun t ↦ eLpNorm (M t - ξ) 1 P) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
        fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le hp.le
    rw [eLpNorm_congr_ae (ae_eq_condExp_of_tendsto_eLpNorm hM (hξ.integrable hp.le) h1 t)]
    exact eLpNorm_condExp_le_eLpNorm _ hp.le
  · intro h
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨0, .zero, by simp [filter_eq_bot_of_isEmpty]⟩
    have hC (t : ι) : eLpNorm (M t) p P ≤ ((⨆ t, eLpNorm (M t) p P).toNNReal : ℝ≥0∞) := by
      rw [ENNReal.coe_toNNReal h.ne]
      exact le_iSup (fun t ↦ eLpNorm (M t) p P) t
    exact exists_tendsto_eLpNorm_of_monotone hp.le
      (fun t ↦ (hC t).trans_lt ENNReal.coe_lt_top)
      fun s hs ↦ exists_tendsto_eLpNorm_nat (martingale_monotoneSeq hM hs) hp hp' fun n ↦ hC (s n)

end Closure

/-! ### 9.24 and 9.25 -/

section Conditioning

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private theorem ae_exists_tendsto_condExp [LinearOrder ι] [Countable ι] [Nonempty ι]
    (𝓕 : Filtration ι m) {ξ : Ω → ℝ} (hξ : Integrable ξ P) :
    ∀ᵐ ω ∂P, (∃ l, Tendsto (fun t ↦ (P[ξ | 𝓕 t]) ω) atTop (𝓝 l)) ∧
      ∃ l, Tendsto (fun t ↦ (P[ξ | 𝓕 t]) ω) atBot (𝓝 l) := by
  have hbdd : (⨆ t, eLpNorm (P[ξ | 𝓕 t]) 1 P) < ∞ :=
    lt_of_le_of_lt (iSup_le fun t ↦ eLpNorm_condExp_le_eLpNorm _ le_rfl)
      (memLp_one_iff_integrable.2 hξ)
  filter_upwards [ae_forall_monotone_or_antitone_exists_tendsto
    (martingale_condExp ξ 𝓕 P).submartingale hbdd] with ω hω
  exact ⟨exists_tendsto_atTop_of_monotone fun s hs ↦ hω s (.inl hs),
    exists_tendsto_atBot_of_antitone fun s hs ↦ hω s (.inr hs)⟩

/-- Almost sure convergence of conditional expectations along a countably generated filter implies
convergence in `L¹`. -/
private theorem tendsto_eLpNorm_condExp_of_ae {κ : Type*} {k : Filter κ} [k.IsCountablyGenerated]
    {𝓐 : κ → MeasurableSpace Ω} (h𝓐 : ∀ i, 𝓐 i ≤ m) {ξ η : Ω → ℝ} (hξ : Integrable ξ P)
    (hη : Integrable η P) (h : ∀ᵐ ω ∂P, Tendsto (fun t ↦ (P[ξ | 𝓐 t]) ω) k (𝓝 (η ω))) :
    Tendsto (fun t ↦ eLpNorm (P[ξ | 𝓐 t] - η) 1 P) k (𝓝 0) := by
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  have hU := hξ.uniformIntegrable_condExp (ℱ := fun n ↦ 𝓐 (u n)) fun n ↦ h𝓐 (u n)
  exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hU.aestronglyMeasurable
    (memLp_one_iff_integrable.2 hη) hU.1 (h.mono fun ω hω ↦ hω.comp hu)

/-- [kallenberg2021], Theorem 9.24, at the upper end: the conditional expectations given `𝓕 t`
converge, almost surely and in `L¹`, to the one given the generated σ-field `⨆ t, 𝓕 t`. -/
theorem tendsto_condExp_atTop [LinearOrder ι] [Countable ι] [Nonempty ι] (𝓕 : Filtration ι m)
    {ξ : Ω → ℝ} (hξ : Integrable ξ P) :
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ (P[ξ | 𝓕 t]) ω) atTop (𝓝 ((P[ξ | ⨆ t, 𝓕 t]) ω))) ∧
      Tendsto (fun t ↦ eLpNorm (P[ξ | 𝓕 t] - P[ξ | ⨆ t, 𝓕 t]) 1 P) atTop (𝓝 0) := by
  have hae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ (P[ξ | 𝓕 t]) ω) atTop (𝓝 ((P[ξ | ⨆ t, 𝓕 t]) ω)) := by
    obtain ⟨s, hs, hs'⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
    have hsup : ⨆ n, monotoneSeqFiltration 𝓕 hs n = ⨆ t, 𝓕 t :=
      Monotone.iSup_comp_tendsto_atTop (f := fun t ↦ (𝓕 t : MeasurableSpace Ω))
        (fun _ _ h ↦ 𝓕.mono h) hs'
    have h1 := tendsto_ae_condExp (ℱ := monotoneSeqFiltration 𝓕 hs) (μ := P) ξ
    rw [hsup] at h1
    filter_upwards [h1, ae_exists_tendsto_condExp 𝓕 hξ] with ω hω ⟨⟨l, hl⟩, _⟩
    rwa [tendsto_nhds_unique hω (hl.comp hs')]
  exact ⟨hae, tendsto_eLpNorm_condExp_of_ae 𝓕.le hξ integrable_condExp hae⟩

private theorem measurable_limsup_nat {Ω' : Type*} {m' : MeasurableSpace Ω'} {f : ℕ → Ω' → ℝ}
    (hf : ∀ n, Measurable (f n)) : Measurable fun ω ↦ limsup (fun n ↦ f n ω) atTop :=
  Measurable.limsup hf

/-- [kallenberg2021], Theorem 9.24, at the lower end: the conditional expectations given `𝓕 t`
converge, almost surely and in `L¹`, to the one given the intersection `⨅ t, 𝓕 t`. -/
theorem tendsto_condExp_atBot [LinearOrder ι] [Countable ι] [Nonempty ι] (𝓕 : Filtration ι m)
    {ξ : Ω → ℝ} (hξ : Integrable ξ P) :
    (∀ᵐ ω ∂P, Tendsto (fun t ↦ (P[ξ | 𝓕 t]) ω) atBot (𝓝 ((P[ξ | ⨅ t, 𝓕 t]) ω))) ∧
      Tendsto (fun t ↦ eLpNorm (P[ξ | 𝓕 t] - P[ξ | ⨅ t, 𝓕 t]) 1 P) atBot (𝓝 0) := by
  obtain ⟨s, hs, hs'⟩ := exists_seq_antitone_tendsto_atTop_atBot ι
  obtain ⟨t₀⟩ := id ‹Nonempty ι›
  have hle : ⨅ t, 𝓕 t ≤ m := (iInf_le _ t₀).trans (𝓕.le t₀)
  -- the limit, as an upper limit along a sequence
  set g : Ω → ℝ := fun ω ↦ limsup (fun n ↦ (P[ξ | 𝓕 (s n)]) ω) atTop with hg
  have hg𝓕 (t : ι) : Measurable[𝓕 t] g := by
    obtain ⟨N, hN⟩ := (hs'.eventually_le_atBot t).exists
    have h1 : g = fun ω ↦ limsup (fun n ↦ (P[ξ | 𝓕 (s (n + N))]) ω) atTop :=
      funext fun ω ↦ (limsup_nat_add (fun n ↦ (P[ξ | 𝓕 (s n)]) ω) N).symm
    rw [h1]
    exact measurable_limsup_nat fun n ↦ (stronglyMeasurable_condExp.mono
      (𝓕.mono ((hs (Nat.le_add_left N n)).trans hN))).measurable
  have hgm : Measurable[⨅ t, 𝓕 t] g := fun A hA ↦
    MeasurableSpace.measurableSet_iInf.2 fun t ↦ hg𝓕 t hA
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun t ↦ (P[ξ | 𝓕 t]) ω) atBot (𝓝 (g ω)) := by
    filter_upwards [ae_exists_tendsto_condExp 𝓕 hξ] with ω ⟨_, l, hl⟩
    have h1 : g ω = l := (hl.comp hs').limsup_eq
    rwa [h1]
  have hgi : Integrable g P := by
    refine memLp_one_iff_integrable.1 (lt_of_le_of_lt (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (f := fun n ↦ P[ξ | 𝓕 (s n)]) (fun n ↦ integrable_condExp.aestronglyMeasurable) g
      (hgm.mono hle le_rfl).aestronglyMeasurable (hlim.mono fun ω hω ↦ hω.comp hs')) ?_)
    refine lt_of_le_of_lt (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
      (memLp_one_iff_integrable.2 hξ)
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (eLpNorm_condExp_le_eLpNorm _ le_rfl)
  have hL1 := tendsto_eLpNorm_condExp_of_ae 𝓕.le hξ hgi hlim
  have hgeq : P[ξ | ⨅ t, 𝓕 t] =ᵐ[P] g := by
    rw [← sub_ae_eq_zero, ← eLpNorm_eq_zero_iff one_ne_zero, ← nonpos_iff_eq_zero]
    refine ge_of_tendsto' hL1 fun t ↦ ?_
    refine le_trans (eLpNorm_congr_ae ?_).le
      (eLpNorm_condExp_le_eLpNorm (m := ⨅ t, 𝓕 t) _ le_rfl)
    filter_upwards [condExp_sub (integrable_condExp (m := 𝓕 t) (f := ξ)) hgi (⨅ t, 𝓕 t),
      condExp_condExp_of_le (μ := P) (f := ξ) (iInf_le (fun t ↦ (𝓕 t : MeasurableSpace Ω)) t)
        (𝓕.le t)] with ω h1 h2
    rw [h1, Pi.sub_apply, Pi.sub_apply, h2,
      condExp_of_stronglyMeasurable hle hgm.stronglyMeasurable hgi]
  have hae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ (P[ξ | 𝓕 t]) ω) atBot (𝓝 ((P[ξ | ⨅ t, 𝓕 t]) ω)) := by
    filter_upwards [hlim, hgeq] with ω h1 h2
    rwa [h2]
  exact ⟨hae, tendsto_eLpNorm_condExp_of_ae 𝓕.le hξ integrable_condExp hae⟩

/-- [kallenberg2021], Corollary 9.25, Lévy's theorem: the conditional probabilities of an event of
the generated terminal σ-field converge almost surely to its indicator. -/
theorem ae_tendsto_condExp_indicator (𝓕 : Filtration ℕ m) {A : Set Ω}
    (hA : MeasurableSet[⨆ n, 𝓕 n] A) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (P[A.indicator (1 : Ω → ℝ) | 𝓕 n]) ω) atTop
      (𝓝 (A.indicator (1 : Ω → ℝ) ω)) := by
  have hle : ⨆ n, 𝓕 n ≤ m := iSup_le 𝓕.le
  have hi : Integrable (A.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator (hle A hA)
  have hs : StronglyMeasurable[⨆ n, 𝓕 n] (A.indicator (1 : Ω → ℝ)) :=
    (stronglyMeasurable_const (b := (1 : ℝ))).indicator hA
  have h := (tendsto_condExp_atTop 𝓕 hi).1
  rwa [condExp_of_stronglyMeasurable hle hs hi] at h

end Conditioning

/-! ### 9.26 -/

section Tail

open Kallenberg.Internal.Conditioning

variable {Ω : Type*} {𝓖 : MeasurableSpace Ω} {m : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem setIntegral_mul_indicator_one {B C : Set Ω} (hB : MeasurableSet B)
    (hC : MeasurableSet C) (f : Ω → ℝ) :
    ∫ ω in C, (f * B.indicator fun _ ↦ (1 : ℝ)) ω ∂P = ∫ ω in B, C.indicator f ω ∂P := by
  rw [setIntegral_indicator hC, Set.inter_comm, ← setIntegral_indicator hB]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ B <;> simp [hω]

/-- Conditional independence of an event from a π-system extends to the generated σ-field. -/
private theorem condExp_inter_ae_eq_of_isPiSystem (h𝓖 : 𝓖 ≤ m) {A : Set Ω} (hA : MeasurableSet A)
    {S : Set (Set Ω)} (hS : ∀ B ∈ S, MeasurableSet B) (hpi : IsPiSystem S)
    (h : ∀ B ∈ S, P⟦A ∩ B | 𝓖⟧ =ᵐ[P] P⟦A | 𝓖⟧ * P⟦B | 𝓖⟧) {B : Set Ω}
    (hB : MeasurableSet[MeasurableSpace.generateFrom S] B) :
    P⟦A ∩ B | 𝓖⟧ =ᵐ[P] P⟦A | 𝓖⟧ * P⟦B | 𝓖⟧ := by
  have hle : MeasurableSpace.generateFrom S ≤ m := MeasurableSpace.generateFrom_le hS
  have hiA : Integrable (A.indicator fun _ ↦ (1 : ℝ)) P := integrable_indicator_one hA
  have hmul {B : Set Ω} (hB : MeasurableSet B) :
      Integrable (P⟦A | 𝓖⟧ * B.indicator fun _ ↦ (1 : ℝ)) P := by
    rw [mul_comm]
    exact integrable_indicator_one_mul hB integrable_condExp
  have hpull {B : Set Ω} (hB : MeasurableSet B) :
      P[P⟦A | 𝓖⟧ * B.indicator (fun _ ↦ (1 : ℝ)) | 𝓖] =ᵐ[P] P⟦A | 𝓖⟧ * P⟦B | 𝓖⟧ :=
    condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp (hmul hB)
      (integrable_indicator_one hB)
  have hright {B C : Set Ω} (hB : MeasurableSet B) (hC : MeasurableSet[𝓖] C) :
      ∫ ω in C, (P⟦A | 𝓖⟧ * P⟦B | 𝓖⟧) ω ∂P = ∫ ω in B, C.indicator (P⟦A | 𝓖⟧) ω ∂P := by
    rw [← setIntegral_mul_indicator_one hB (h𝓖 C hC), ← setIntegral_condExp h𝓖 (hmul hB) hC]
    exact setIntegral_congr_ae (h𝓖 C hC) ((hpull hB).mono fun ω hω _ ↦ hω.symm)
  have hleft {B C : Set Ω} (hB : MeasurableSet B) (hC : MeasurableSet[𝓖] C) :
      ∫ ω in C, (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in B, C.indicator (A.indicator fun _ ↦ (1 : ℝ)) ω ∂P := by
    rw [← setIntegral_mul_indicator_one hB (h𝓖 C hC), indicator_inter_one]
  have key (C : Set Ω) (hC : MeasurableSet[𝓖] C) :
      ∫ ω in B, C.indicator (A.indicator fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in B, C.indicator (P⟦A | 𝓖⟧) ω ∂P := by
    have hi1 : Integrable (C.indicator (A.indicator fun _ ↦ (1 : ℝ))) P :=
      hiA.indicator (h𝓖 C hC)
    have hi2 : Integrable (C.indicator (P⟦A | 𝓖⟧)) P := integrable_condExp.indicator (h𝓖 C hC)
    have huniv : ∫ ω, C.indicator (A.indicator fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω, C.indicator (P⟦A | 𝓖⟧) ω ∂P := by
      rw [integral_indicator (h𝓖 C hC), integral_indicator (h𝓖 C hC), setIntegral_condExp h𝓖 hiA hC]
    induction B, hB using MeasurableSpace.induction_on_inter rfl hpi with
    | empty => simp
    | basic B hB =>
      rw [← hleft (hS B hB) hC, ← hright (hS B hB) hC, ← setIntegral_condExp h𝓖
        (integrable_indicator_one (hA.inter (hS B hB))) hC]
      exact setIntegral_congr_ae (h𝓖 C hC) ((h B hB).mono fun ω hω _ ↦ hω)
    | compl B hB ih =>
      rw [setIntegral_compl (hle B hB) hi1, setIntegral_compl (hle B hB) hi2, ih, huniv]
    | iUnion B hd hB ih =>
      rw [integral_iUnion (fun i ↦ hle _ (hB i)) hd hi1.integrableOn,
        integral_iUnion (fun i ↦ hle _ (hB i)) hd hi2.integrableOn]
      exact tsum_congr ih
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝓖
    (integrable_indicator_one (hA.inter (hle B hB))) (fun C _ _ ↦ ?_) (fun C hC _ ↦ ?_)
    (stronglyMeasurable_condExp.mul stronglyMeasurable_condExp).aestronglyMeasurable).symm
  · exact ((integrable_condExp (m := 𝓖)).congr (hpull (hle B hB))).integrableOn
  · rw [hright (hle B hB) hC, hleft (hle B hB) hC, key C hC]

/-- Conditionally independent σ-fields may be grouped along two disjoint sets of indices. -/
private theorem condIndepField_biSup_of_disjoint {𝓗 : ℕ → MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m)
    (h𝓗 : ∀ n, 𝓗 n ≤ m) (hind : iCondIndepField 𝓖 𝓗 P) {S T : Set ℕ} (hST : Disjoint S T) :
    CondIndepField 𝓖 (⨆ i ∈ S, 𝓗 i) (⨆ i ∈ T, 𝓗 i) P := by
  classical
  let π (U : Set ℕ) : Set (Set Ω) := piiUnionInter (fun n ↦ {s | MeasurableSet[𝓗 n] s}) U
  have hπ (U : Set ℕ) : IsPiSystem (π U) :=
    isPiSystem_piiUnionInter _ (fun n ↦ (𝓗 n).isPiSystem_measurableSet) U
  have hπm (U : Set ℕ) : ∀ B ∈ π U, MeasurableSet B := by
    rintro _ ⟨t, -, f, hf, rfl⟩
    exact t.measurableSet_biInter fun i hi ↦ h𝓗 i _ (hf i hi)
  have hgen (U : Set ℕ) : MeasurableSpace.generateFrom (π U) = ⨆ i ∈ U, 𝓗 i :=
    generateFrom_piiUnionInter_measurableSet 𝓗 U
  have hle (U : Set ℕ) : ⨆ i ∈ U, 𝓗 i ≤ m := iSup₂_le fun i _ ↦ h𝓗 i
  have hbase : ∀ A ∈ π S, ∀ B ∈ π T, P⟦A ∩ B | 𝓖⟧ =ᵐ[P] P⟦A | 𝓖⟧ * P⟦B | 𝓖⟧ := by
    rintro _ ⟨s, hs, f, hf, rfl⟩ _ ⟨t, ht, g, hg, rfl⟩
    have hst : Disjoint s t := Finset.disjoint_coe.1 (hST.mono hs ht)
    have hnot {i : ℕ} (hi : i ∈ t) : i ∉ s := fun h ↦ Finset.disjoint_left.1 hst h hi
    let k (i : ℕ) : Set Ω := if i ∈ s then f i else g i
    have hks : ∀ i ∈ s, k i = f i := fun i hi ↦ ite_eq_left hi
    have hkt : ∀ i ∈ t, k i = g i := fun i hi ↦ ite_eq_right (hnot hi)
    have h1 := hind (s ∪ t) k fun i hi ↦ by
      rcases Finset.mem_union.1 hi with hi | hi
      · rw [hks i hi]; exact hf i hi
      · rw [hkt i hi]; exact hg i hi
    have h2 : ⋂ i ∈ s ∪ t, k i = (⋂ i ∈ s, f i) ∩ ⋂ i ∈ t, g i := by
      rw [← Set.iInter₂_congr hks, ← Set.iInter₂_congr hkt]
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_union, or_imp, forall_and]
    rw [h2, Finset.prod_union hst, Finset.prod_congr rfl fun i hi ↦ by rw [hks i hi],
      Finset.prod_congr (s₁ := t) rfl fun i hi ↦ by rw [hkt i hi]] at h1
    exact h1.trans ((hind s f hf).symm.mul (hind t g hg).symm)
  intro A B hA hB
  have hAm : MeasurableSet A := hle S A hA
  have hBm : MeasurableSet B := hle T B hB
  rw [← hgen] at hA hB
  rw [Set.inter_comm, mul_comm]
  refine condExp_inter_ae_eq_of_isPiSystem h𝓖 hBm (hπm S) (hπ S) (fun A' hA' ↦ ?_) hA
  rw [Set.inter_comm, mul_comm]
  exact condExp_inter_ae_eq_of_isPiSystem h𝓖 (hπm S A' hA') (hπm T) (hπ T) (hbase A' hA') hB

/-- [kallenberg2021], Corollary 9.26: the tail σ-field of a sequence of σ-fields that are
conditionally independent given `𝓖` is contained in the completion of `𝓖`. The fields are indexed
from `0`. -/
theorem iInf_iSup_le_completionWithin_of_iCondIndepField {𝓗 : ℕ → MeasurableSpace Ω}
    (h𝓖 : 𝓖 ≤ m) (h𝓗 : ∀ n, 𝓗 n ≤ m) (hind : iCondIndepField 𝓖 𝓗 P) :
    (⨅ n, ⨆ k, ⨆ (_ : n ≤ k), 𝓗 k) ≤ P.completionWithin 𝓖 h𝓖 := by
  set 𝓣 : MeasurableSpace Ω := ⨅ n, ⨆ k, ⨆ (_ : n ≤ k), 𝓗 k with h𝓣
  have htail (n : ℕ) : 𝓣 ≤ ⨆ k ∈ Set.Ici n, 𝓗 k := iInf_le _ n
  have hall : 𝓣 ≤ ⨆ k ∈ (Set.univ : Set ℕ), 𝓗 k :=
    (htail 0).trans (biSup_mono fun _ _ ↦ Set.mem_univ _)
  have hle : 𝓣 ≤ m := (htail 0).trans (iSup₂_le fun i _ ↦ h𝓗 i)
  refine (condIndepField_self_iff_le_completionWithin hle h𝓖).1 fun A B hA hB ↦ ?_
  have hB' := hall B hB
  rw [← generateFrom_piiUnionInter_measurableSet] at hB'
  refine condExp_inter_ae_eq_of_isPiSystem h𝓖 (hle A hA) ?_
    (isPiSystem_piiUnionInter _ (fun n ↦ (𝓗 n).isPiSystem_measurableSet) _) ?_ hB'
  · rintro _ ⟨t, -, f, hf, rfl⟩
    exact t.measurableSet_biInter fun i hi ↦ h𝓗 i _ (hf i hi)
  · -- an event of finitely many fields is conditionally independent of the later ones
    rintro _ ⟨t, -, f, hf, rfl⟩
    obtain ⟨N, hN⟩ := t.exists_nat_subset_range
    have hdisj : Disjoint (Set.Ici N) (Set.Iio N) :=
      Set.disjoint_left.2 fun i hi hi' ↦ not_lt.2 (Set.mem_Ici.1 hi) (Set.mem_Iio.1 hi')
    refine condIndepField_biSup_of_disjoint h𝓖 h𝓗 hind hdisj A _ (htail N A hA) ?_
    refine t.measurableSet_biInter fun i hi ↦ ?_
    exact (le_iSup₂ (f := fun i (_ : i ∈ Set.Iio N) ↦ 𝓗 i) i
      (Finset.mem_range.1 (hN hi))) _ (hf i hi)

end Tail

end Kallenberg.Internal.Martingale
