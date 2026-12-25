/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Martingale.Base
public import Kallenberg.Internal.Martingale.Crossings
public import Kallenberg.Internal.Martingale.HittingTimes

/-! # Auxiliary results ([kallenberg2021], 9.28, 9.29)

Lemmas for the proofs of the statements of `Kallenberg.Martingale.ContinuousTime`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Martingale

/-! ### One-sided limits along the rational times -/

section Deterministic

private theorem exists_forall_ge_dist_lt {ι : Type*} [Preorder ι] [Nonempty ι] {F : ι → ℝ}
    (h : ∀ s : ℕ → ι, Monotone s → ∃ l, Tendsto (fun n ↦ F (s n)) atTop (𝓝 l)) {ε : ℝ}
    (hε : 0 < ε) : ∃ t, ∀ u, t ≤ u → dist (F u) (F t) < ε := by
  by_contra! hc
  choose g hg hg' using hc
  obtain ⟨t₀⟩ := ‹Nonempty ι›
  have hs (n : ℕ) : g^[n + 1] t₀ = g (g^[n] t₀) := Function.iterate_succ_apply' g n t₀
  obtain ⟨l, hl⟩ := h (fun n ↦ g^[n] t₀)
    (monotone_nat_of_le_succ fun n ↦ by rw [hs]; exact hg _)
  have h1 := (hl.comp (tendsto_add_atTop_nat 1)).dist hl
  rw [dist_self] at h1
  refine absurd (ge_of_tendsto' h1 fun n ↦ ?_) (not_le.2 hε)
  simp only [Function.comp_apply, hs]
  exact hg' _

private theorem exists_tendsto_of_forall_dist_lt {β : Type*} {k : Filter β} [k.NeBot] {F : β → ℝ}
    (h : ∀ ε > 0, ∃ c, ∀ᶠ x in k, dist (F x) c < ε) : ∃ a, Tendsto F k (𝓝 a) := by
  rw [← cauchy_map_iff_exists_tendsto, Metric.cauchy_iff]
  refine ⟨inferInstance, fun ε hε ↦ ?_⟩
  obtain ⟨c, hc⟩ := h (ε / 2) (half_pos hε)
  refine ⟨F '' {x | dist (F x) c < ε / 2}, image_mem_map hc, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hx' : dist (F x) c < ε / 2 := hx
  have hy' : dist (F y) c < ε / 2 := hy
  linarith [dist_triangle_right (F x) (F y) c]

private theorem exists_nnrat_between {a b : ℝ≥0} (h : a < b) :
    ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨q, hq0, h1, h2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 h
  lift q to ℚ≥0 using hq0
  have hq : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    ext
    have h3 : ((q : ℝ≥0) : ℝ) = (q : ℝ) := map_nnratCast NNReal.toRealHom q
    rw [Real.coe_toNNReal _ (Rat.cast_nonneg.2 q.coe_nonneg), h3]
    simp
  rw [hq] at h1 h2
  exact ⟨q, h1, h2⟩

private theorem neBot_rational_nhdsGT (t : ℝ≥0) :
    NeBot (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) := by
  refine comap_neBot_iff.2 fun O hO ↦ ?_
  obtain ⟨v, hv, hvO⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hO
  obtain ⟨q, h1, h2⟩ := exists_nnrat_between hv
  exact ⟨q, hvO ⟨h1, h2⟩⟩

private theorem neBot_rational_nhdsLT {t : ℝ≥0} (ht : 0 < t) :
    NeBot (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[<] t)) := by
  refine comap_neBot_iff.2 fun O hO ↦ ?_
  obtain ⟨v, hv, hvO⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).1 hO
  obtain ⟨q, h1, h2⟩ := exists_nnrat_between hv
  exact ⟨q, hvO ⟨h1, h2⟩⟩

private theorem exists_antitone_rational (t : ℝ≥0) : ∃ u : ℕ → ℚ≥0, Antitone u ∧
    (∀ n, t < (u n : ℝ≥0)) ∧ Tendsto (fun n ↦ (u n : ℝ≥0)) atTop (𝓝 t) ∧
      Tendsto u atTop (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) := by
  have hd : DenseRange fun q : ℚ≥0 ↦ (q : ℝ≥0) := dense_of_exists_between fun a b hab ↦ by
    obtain ⟨q, h1, h2⟩ := exists_nnrat_between hab
    exact ⟨_, ⟨q, rfl⟩, h1, h2⟩
  obtain ⟨u, hu, htu, hut⟩ := hd.exists_seq_strictAnti_tendsto NNRat.cast_mono t
  exact ⟨u, hu.antitone, htu, hut,
    tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨hut, .of_forall htu⟩)⟩

/-- The function `f` on the rational times has a finite limit along every bounded monotone or
antitone sequence. -/
private def HasSeqLimits (f : ℚ≥0 → ℝ) : Prop :=
  ∀ (N : ℕ) (s : ℕ → ℚ≥0), (∀ n, s n ≤ N) → Monotone s ∨ Antitone s →
    ∃ l : ℝ, Tendsto (fun n ↦ f (s n)) atTop (𝓝 l)

variable {f : ℚ≥0 → ℝ}

private theorem HasSeqLimits.exists_rightLimit (hf : HasSeqLimits f) (t : ℝ≥0) :
    ∃ l, Tendsto f (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (𝓝 l) := by
  have := neBot_rational_nhdsGT t
  obtain ⟨N, hN⟩ := exists_nat_gt t
  obtain ⟨q₀, h1, h2⟩ := exists_nnrat_between hN
  let ι := {q : ℚ≥0 // t < (q : ℝ≥0) ∧ (q : ℝ≥0) < N}
  have : Nonempty ιᵒᵈ := ⟨OrderDual.toDual ⟨q₀, h1, h2⟩⟩
  refine exists_tendsto_of_forall_dist_lt fun ε hε ↦ ?_
  obtain ⟨u, hu⟩ := exists_forall_ge_dist_lt (ι := ιᵒᵈ) (F := fun q ↦ f (OrderDual.ofDual q).1)
    (fun s hs ↦ hf N (fun n ↦ (OrderDual.ofDual (s n)).1)
      (fun n ↦ by exact_mod_cast (OrderDual.ofDual (s n)).2.2.le) (.inr fun i j hij ↦ hs hij)) hε
  refine ⟨f (OrderDual.ofDual u).1, ?_⟩
  have h3 : Set.Ioo t ((OrderDual.ofDual u).1 : ℝ≥0) ∈ 𝓝[>] t :=
    Ioo_mem_nhdsGT (OrderDual.ofDual u).2.1
  filter_upwards [preimage_mem_comap h3] with q hq
  refine hu (OrderDual.toDual ⟨q, hq.1, hq.2.trans (OrderDual.ofDual u).2.2⟩) ?_
  exact NNRat.cast_le.1 hq.2.le

private theorem HasSeqLimits.exists_leftLimit (hf : HasSeqLimits f) (t : ℝ≥0) :
    ∃ l, Tendsto f (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[<] t)) (𝓝 l) := by
  rcases eq_or_ne t 0 with rfl | ht
  · refine ⟨0, ?_⟩
    simp
  replace ht : 0 < t := pos_iff_ne_zero.2 ht
  have := neBot_rational_nhdsLT ht
  obtain ⟨N, hN⟩ := exists_nat_gt t
  obtain ⟨q₀, -, h2⟩ := exists_nnrat_between ht
  let ι := {q : ℚ≥0 // (q : ℝ≥0) < t}
  have : Nonempty ι := ⟨⟨q₀, h2⟩⟩
  refine exists_tendsto_of_forall_dist_lt fun ε hε ↦ ?_
  obtain ⟨u, hu⟩ := exists_forall_ge_dist_lt (ι := ι) (F := fun q ↦ f q.1)
    (fun s hs ↦ hf N (fun n ↦ (s n).1)
      (fun n ↦ by exact_mod_cast ((s n).2.trans hN).le) (.inl fun i j hij ↦ hs hij)) hε
  refine ⟨f u.1, ?_⟩
  filter_upwards [preimage_mem_comap (Ioo_mem_nhdsLT u.2)] with q hq
  exact hu ⟨q, hq.2⟩ (NNRat.cast_le.1 hq.1.le)

private theorem tendsto_of_rational {g : ℝ≥0 → ℝ}
    (hg : ∀ s, Tendsto f (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] s)) (𝓝 (g s))) {U : Set ℝ≥0}
    (hU : IsOpen U) {t : ℝ≥0} {l : ℝ}
    (h : Tendsto f (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[U] t)) (𝓝 l)) :
    Tendsto g (𝓝[U] t) (𝓝 l) := by
  refine (closed_nhds_basis l).tendsto_right_iff.2 fun V hV ↦ ?_
  obtain ⟨O, hO, hOV⟩ := mem_comap.1 (h hV.1)
  have h1 : ∀ᶠ s in 𝓝[U] t, ∀ᶠ r in 𝓝[U] s, r ∈ O := eventually_eventually_nhdsWithin.2 hO
  filter_upwards [h1, self_mem_nhdsWithin] with s hs hsU
  rw [hU.nhdsWithin_eq hsU] at hs
  have := neBot_rational_nhdsGT s
  refine hV.2.mem_of_tendsto (hg s) ?_
  filter_upwards [preimage_mem_comap (mem_nhdsWithin_of_mem_nhds hs)] with q hq using hOV hq

private theorem HasSeqLimits.isCadlag (hf : HasSeqLimits f) {g : ℝ≥0 → ℝ}
    (hg : ∀ s, Tendsto f (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] s)) (𝓝 (g s))) : IsCadlag g where
  isRightContinuous t := tendsto_of_rational hg isOpen_Ioi (hg t)
  tendsto_nhdsLT t := (hf.exists_leftLimit t).imp fun _ h ↦ tendsto_of_rational hg isOpen_Iio h

end Deterministic

section Regularization

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-! ### 9.29 -/

private theorem mean_mono {ι : Type*} [Preorder ι] {𝓕 : Filtration ι m} {X : ι → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) : Monotone fun t ↦ ∫ ω, X t ω ∂P := fun s t hst ↦ by
  simpa using hX.setIntegral_le hst (s := Set.univ) MeasurableSet.univ

/-- In `L¹`, a sub-martingale at time `s` is as close to its prediction of the value at time `t` as
the two means are. -/
private theorem eLpNorm_condExp_sub {ι : Type*} [Preorder ι] {𝓕 : Filtration ι m}
    {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P) {s t : ι} (hst : s ≤ t) :
    eLpNorm (P[X t | 𝓕 s] - X s) 1 P =
      ENNReal.ofReal (∫ ω, X t ω ∂P - ∫ ω, X s ω ∂P) := by
  have hi : Integrable (P[X t | 𝓕 s] - X s) P := integrable_condExp.sub (hX.integrable s)
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hi, ← integral_condExp (𝓕.le s) (f := X t),
    ← integral_sub integrable_condExp (hX.integrable s)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hX.2.1 s t hst] with ω hω
  exact Real.norm_of_nonneg (sub_nonneg.2 hω)

private theorem eLpNorm_restrict_le {ι : Type*} [Preorder ι] {𝓕 : Filtration ι m}
    {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P) {s t : ι} (hst : s ≤ t) (A : Set Ω) :
    eLpNorm (X s) 1 (P.restrict A) ≤ eLpNorm (P[X t | 𝓕 s]) 1 (P.restrict A) +
      ENNReal.ofReal (∫ ω, X t ω ∂P - ∫ ω, X s ω ∂P) := by
  have h : X s = P[X t | 𝓕 s] - (P[X t | 𝓕 s] - X s) := by simp
  rw [← eLpNorm_condExp_sub hX hst]
  nth_rw 1 [h]
  exact (eLpNorm_sub_le le_rfl).trans
    (add_le_add le_rfl (eLpNorm_mono_measure _ Measure.restrict_le_self))

private theorem eLpNorm_le_add {ι : Type*} [Preorder ι] {𝓕 : Filtration ι m}
    {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P) {s t : ι} (hst : s ≤ t) :
    eLpNorm (X s) 1 P ≤ eLpNorm (X t) 1 P +
      ENNReal.ofReal (∫ ω, X t ω ∂P - ∫ ω, X s ω ∂P) := by
  have h := eLpNorm_restrict_le hX hst Set.univ
  rw [Measure.restrict_univ] at h
  exact h.trans (add_le_add (eLpNorm_condExp_le_eLpNorm _ le_rfl) le_rfl)

/-- [kallenberg2021], Lemma 9.29: a sub-martingale indexed by the nonpositive integers is uniformly
integrable iff its mean is bounded. The index `n : ℕᵒᵈ` stands for the time `-n`. -/
theorem submartingale_uniformIntegrable_iff_bounded_mean {𝓕 : Filtration ℕᵒᵈ m}
    {X : ℕᵒᵈ → Ω → ℝ} (hX : Submartingale X 𝓕 P) :
    UniformIntegrable X 1 P ↔ ∃ C : ℝ, ∀ n, |∫ ω, X n ω ∂P| ≤ C := by
  constructor
  · rintro ⟨-, C, hC⟩
    refine ⟨C, fun n ↦ (Real.norm_eq_abs _).symm.le.trans
      ((norm_integral_le_integral_norm _).trans ?_)⟩
    have h := hC n
    rw [eLpNorm_one_eq_lintegral_enorm (hX.integrable n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hX.integrable n),
      ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top] at h
    exact h
  · rintro ⟨C, hC⟩
    refine ⟨unifIntegrable_iff.2 fun ε hε ↦ ?_,
      (eLpNorm (X ⊤) 1 P + ENNReal.ofReal (C + C)).toNNReal, fun n ↦ ?_⟩
    · obtain ⟨r, hr0, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
      have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
      have hbdd : BddBelow (Set.range fun n ↦ ∫ ω, X n ω ∂P) :=
        ⟨-C, by rintro _ ⟨n, rfl⟩; exact (abs_le.1 (hC n)).1⟩
      obtain ⟨N, hN⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ n, ∫ ω, X n ω ∂P) hr0')
      obtain ⟨δ₁, hδ₁, h1⟩ := unifIntegrable_iff.1
        ((hX.integrable N).uniformIntegrable_condExp (ℱ := fun n ↦ 𝓕 n) 𝓕.le).1 _
          (ENNReal.half_pos hε.ne')
      have : Finite (Set.Ici N) := (Set.finite_Ici N).to_subtype
      obtain ⟨δ₂, hδ₂, h2⟩ := unifIntegrable_iff.1
        (unifIntegrable_finite (μ := P) (f := fun n : Set.Ici N ↦ X n) le_rfl ENNReal.one_ne_top
          fun n ↦ memLp_one_iff_integrable.2 (hX.integrable _)) ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun n A hA ↦ ?_⟩
      rcases le_total n N with hn | hn
      · refine (eLpNorm_restrict_le hX hn A).trans ?_
        rw [← ENNReal.add_halves ε]
        refine add_le_add (h1 n A (hA.trans (min_le_left _ _))) (le_trans ?_ hr.le)
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith [ciInf_le hbdd n])
      · exact h2 ⟨n, hn⟩ A (hA.trans (min_le_right _ _))
    · rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2
        ⟨(memLp_one_iff_integrable.2 (hX.integrable ⊤)).ne, ENNReal.ofReal_ne_top⟩)]
      refine (eLpNorm_le_add hX le_top).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
      linarith [(abs_le.1 (hC n)).1, (abs_le.1 (hC ⊤)).2]

/-- An almost sure limit of a sub-martingale along a non-increasing sequence of times is also a
limit in `L¹`. -/
theorem submartingale_tendsto_eLpNorm_of_antitone {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) {u : ℕ → ℝ≥0} (hu : Antitone u) {ζ : Ω → ℝ}
    (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (ζ ω))) :
    Integrable ζ P ∧ Tendsto (fun n ↦ eLpNorm (X (u n) - ζ) 1 P) atTop (𝓝 0) := by
  let 𝓖 : Filtration ℕᵒᵈ m :=
    { seq := fun n ↦ 𝓕 (u (OrderDual.ofDual n))
      mono' := fun i j hij ↦ 𝓕.mono (hu hij)
      le' := fun _ ↦ 𝓕.le _ }
  have hY : Submartingale (fun n : ℕᵒᵈ ↦ X (u (OrderDual.ofDual n))) 𝓖 P :=
    ⟨fun _ ↦ hX.1 _, fun i j hij ↦ hX.2.1 _ _ (hu hij), fun _ ↦ hX.2.2 _⟩
  have hU := (submartingale_uniformIntegrable_iff_bounded_mean hY).2
    ⟨max |∫ ω, X 0 ω ∂P| |∫ ω, X (u 0) ω ∂P|, fun n ↦
      abs_le_max_abs_abs (mean_mono hX zero_le) (mean_mono hX (hu (Nat.zero_le _)))⟩
  have hU' : UniformIntegrable (fun n ↦ X (u n)) 1 P :=
    ⟨hU.1.comp OrderDual.toDual, hU.2.imp fun C hC n ↦ hC (OrderDual.toDual n)⟩
  have hm : AEStronglyMeasurable ζ P :=
    aestronglyMeasurable_of_tendsto_ae atTop hU'.aestronglyMeasurable h
  obtain ⟨C, hC⟩ := hU'.2
  have hζ : MemLp ζ 1 P := by
    refine lt_of_le_of_lt (Lp.eLpNorm_lim_le_liminf_eLpNorm hU'.aestronglyMeasurable ζ hm h)
      (lt_of_le_of_lt (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
        (ENNReal.coe_lt_top (r := C)))
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (hC n)
  exact ⟨memLp_one_iff_integrable.1 hζ, tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    hU'.aestronglyMeasurable hζ hU'.1 h⟩

private theorem tendsto_setIntegral_of_antitone {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) {u : ℕ → ℝ≥0} (hu : Antitone u) {ζ : Ω → ℝ}
    (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (ζ ω))) (A : Set Ω) :
    Tendsto (fun n ↦ ∫ ω in A, X (u n) ω ∂P) atTop (𝓝 (∫ ω in A, ζ ω ∂P)) :=
  tendsto_setIntegral_of_L1' ζ (.of_forall fun _ ↦ hX.integrable _)
    (submartingale_tendsto_eLpNorm_of_antitone hX hu h).2 A

/-! ### The completed space -/

omit [IsProbabilityMeasure P] in
private theorem measurePreserving_completion (P : Measure Ω) :
    MeasurePreserving (α := NullMeasurableSpace Ω P) (β := Ω) (fun ω ↦ ω) P.completion P := by
  have h : Measurable (α := NullMeasurableSpace Ω P) (β := Ω) (fun ω ↦ ω) :=
    fun A hA ↦ MeasurableSet.nullMeasurableSet hA
  refine ⟨h, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply h hs]
  exact Measure.completion_apply P s

omit [IsProbabilityMeasure P] in
private theorem integrable_completion {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (α := NullMeasurableSpace Ω P) f P.completion :=
  (measurePreserving_completion P).integrable_comp_of_integrable hf

omit [IsProbabilityMeasure P] in
private theorem setIntegral_completion {f : Ω → ℝ} (hf : Integrable f P) {A B : Set Ω}
    (hB : MeasurableSet B) (hAB : A =ᵐ[P] B) :
    ∫ ω in A, f ω ∂P.completion = ∫ ω in B, f ω ∂P := by
  have hp := measurePreserving_completion P
  have h := setIntegral_map (X := NullMeasurableSpace Ω P) (Y := Ω) (μ := P.completion)
    (g := fun ω ↦ ω) (f := f) hB (by rw [hp.map_eq]; exact hf.aestronglyMeasurable)
    hp.measurable.aemeasurable
  rw [hp.map_eq] at h
  exact (setIntegral_congr_set (μ := P.completion) hAB).trans h.symm

/-! ### 9.28 -/

private theorem measurable_limsup_seq {Ω' : Type*} {m' : MeasurableSpace Ω'} {f : ℕ → Ω' → ℝ}
    (hf : ∀ n, Measurable (f n)) : Measurable fun ω ↦ limsup (fun n ↦ f n ω) atTop :=
  Measurable.limsup hf

omit [IsProbabilityMeasure P] in
/-- A right limit of an adapted process agrees almost surely with a variable measurable for the
right-continuous extension of the filtration. -/
private theorem exists_measurable_rightCont {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : StronglyAdapted 𝓕 X) {t : ℝ≥0} {u : ℕ → ℝ≥0} (hut : Tendsto u atTop (𝓝 t)) {ζ : Ω → ℝ}
    (h : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (ζ ω))) :
    ∃ g : Ω → ℝ, Measurable[𝓕.rightCont t] g ∧ ζ =ᵐ[P] g := by
  refine ⟨fun ω ↦ limsup (fun n ↦ X (u n) ω) atTop, ?_, h.mono fun ω hω ↦ hω.limsup_eq.symm⟩
  intro A hA
  rw [Filtration.rightCont_eq]
  simp only [MeasurableSpace.measurableSet_iInf]
  intro v hv
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hut.eventually (gt_mem_nhds hv))
  have h1 : (fun ω ↦ limsup (fun n ↦ X (u n) ω) atTop) =
      fun ω ↦ limsup (fun n ↦ X (u (n + N)) ω) atTop :=
    funext fun ω ↦ (limsup_nat_add (fun n ↦ X (u n) ω) N).symm
  rw [h1]
  exact measurable_limsup_seq (fun n ↦ ((hX _).mono
    (𝓕.mono (hN (n + N) (Nat.le_add_left N n)).le)).measurable) hA

/-- [kallenberg2021], Theorem 9.28 (i), for an arbitrary exceptional null set: every process which
is almost surely, at all times together, the right limit of the restriction to the rational times is
a sub-martingale for the augmented filtration. -/
theorem submartingale_augmentation_of_rational_rightLimit {𝓕 : Filtration ℝ≥0 m}
    {X Z : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hZ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun q : ℚ≥0 ↦ X (q : ℝ≥0) ω)
      (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (𝓝 (Z t ω))) :
    Submartingale (Ω := NullMeasurableSpace Ω P) Z (𝓕.augmentation P) P.completion := by
  have hP : IsProbabilityMeasure P.completion :=
    ⟨(Measure.completion_apply P Set.univ).trans measure_univ⟩
  choose u hu htu hut hu' using exists_antitone_rational
  have hu₂ (t : ℝ≥0) : Antitone fun n ↦ (u t n : ℝ≥0) := fun i j hij ↦ NNRat.cast_mono (hu t hij)
  have hlim (t : ℝ≥0) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (u t n) ω) atTop (𝓝 (Z t ω)) :=
    hZ.mono fun ω hω ↦ (hω t).comp (hu' t)
  have hint (t : ℝ≥0) : Integrable (Z t) P :=
    (submartingale_tendsto_eLpNorm_of_antitone hX (hu₂ t) (hlim t)).1
  have hset (t : ℝ≥0) := tendsto_setIntegral_of_antitone hX (hu₂ t) (hlim t)
  refine submartingale_of_setIntegral_le (fun t ↦ ?_) (fun t ↦ integrable_completion (hint t))
    fun s t hst A hA ↦ ?_
  · obtain ⟨g, hg, hZg⟩ := exists_measurable_rightCont hX.1 (hut t) (hlim t)
    exact ((P.measurable_completionWithin_iff (𝓕.rightCont t) (𝓕.rightCont.le t) (Z t)).2
      ⟨g, hg, hZg⟩).stronglyMeasurable
  · obtain ⟨B, hB, hAB⟩ := ((augmentation_eq 𝓕 P s).1 A).1 hA
    have hBm : MeasurableSet B := 𝓕.le _ _ (hB (s + 1) (lt_add_one s))
    rw [setIntegral_completion (hint s) hBm hAB, setIntegral_completion (hint t) hBm hAB]
    rcases hst.eq_or_lt with rfl | hst
    · exact le_rfl
    refine le_of_tendsto_of_tendsto (hset s B) (hset t B) ?_
    filter_upwards [(hut s).eventually (gt_mem_nhds hst)] with n hn
    exact hX.setIntegral_le (hn.trans (htu t n)).le (hB _ (htu s n))

private theorem ae_hasSeqLimits {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) : ∀ᵐ ω ∂P, HasSeqLimits fun q ↦ X (q : ℝ≥0) ω := by
  refine ae_all_iff.2 fun N ↦ ?_
  let ι := {q : ℚ≥0 // q ≤ N}
  have hι : Countable ι :=
    (NNRat.coe_injective.comp (Subtype.val_injective (p := fun q : ℚ≥0 ↦ q ≤ N))).countable
  have hmono : Monotone fun q : ι ↦ ((q : ℚ≥0) : ℝ≥0) := fun _ _ h ↦ NNRat.cast_mono h
  let 𝓖 : Filtration ι m :=
    { seq := fun q ↦ 𝓕 ((q : ℚ≥0) : ℝ≥0)
      mono' := fun i j hij ↦ 𝓕.mono (hmono hij)
      le' := fun _ ↦ 𝓕.le _ }
  have hY : Submartingale (fun q : ι ↦ X ((q : ℚ≥0) : ℝ≥0)) 𝓖 P :=
    ⟨fun _ ↦ hX.1 _, fun i j hij ↦ hX.2.1 _ _ (hmono hij), fun _ ↦ hX.2.2 _⟩
  have hbdd : (⨆ q : ι, eLpNorm (X ((q : ℚ≥0) : ℝ≥0)) 1 P) < ∞ := by
    refine lt_of_le_of_lt (iSup_le fun q ↦ ?_) (ENNReal.add_lt_top.2
      ⟨memLp_one_iff_integrable.2 (hX.integrable N),
        ENNReal.ofReal_lt_top (r := ∫ ω, X N ω ∂P - ∫ ω, X 0 ω ∂P)⟩)
    have hq : ((q : ℚ≥0) : ℝ≥0) ≤ N := by exact_mod_cast q.2
    refine (eLpNorm_le_add hX hq).trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
    exact sub_le_sub_left (mean_mono hX zero_le) _
  filter_upwards [ae_forall_monotone_or_antitone_exists_tendsto hY hbdd] with ω hω s hsN hs
  exact hω (fun n ↦ ⟨s n, hsN n⟩) hs

/-- The regularized process, with a measurable exceptional set and measurable variables. -/
private theorem exists_regular {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) :
    ∃ (A : Set Ω) (Z : ℝ≥0 → Ω → ℝ), P A = 0 ∧
      (∀ ω ∉ A, ∀ t : ℝ≥0, Tendsto (fun q : ℚ≥0 ↦ X (q : ℝ≥0) ω)
        (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (𝓝 (Z t ω))) ∧
      (∀ ω ∈ A, ∀ t, Z t ω = 0) ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧ ∀ t, Measurable (Z t) := by
  classical
  set A : Set Ω := toMeasurable P {ω | ¬ HasSeqLimits fun q ↦ X (q : ℝ≥0) ω} with hAdef
  have hAm : MeasurableSet A := measurableSet_toMeasurable _ _
  have hA0 : P A = 0 := by
    rw [hAdef, measure_toMeasurable]
    exact ae_iff.1 (ae_hasSeqLimits hX)
  have hA (ω : Ω) (hω : ω ∉ A) : HasSeqLimits fun q ↦ X (q : ℝ≥0) ω :=
    by_contra fun h ↦ hω (subset_toMeasurable _ _ h)
  have hex (t : ℝ≥0) (ω : Ω) : ∃ l : ℝ, (ω ∉ A → Tendsto (fun q : ℚ≥0 ↦ X (q : ℝ≥0) ω)
      (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (𝓝 l)) ∧ (ω ∈ A → l = 0) := by
    by_cases hω : ω ∈ A
    · exact ⟨0, fun h ↦ absurd hω h, fun _ ↦ rfl⟩
    · obtain ⟨l, hl⟩ := (hA ω hω).exists_rightLimit t
      exact ⟨l, fun _ ↦ hl, fun h ↦ absurd h hω⟩
  choose Z hZ hZ0 using hex
  refine ⟨A, Z, hA0, fun ω hω t ↦ hZ t ω hω, fun ω hω t ↦ hZ0 t ω hω, fun ω ↦ ?_, fun t ↦ ?_⟩
  · by_cases hω : ω ∈ A
    · simp only [hZ0 _ ω hω]
      exact IsCadlag.const
    · exact (hA ω hω).isCadlag fun t ↦ hZ t ω hω
  · obtain ⟨u, -, -, -, hu⟩ := exists_antitone_rational t
    refine measurable_of_tendsto_metrizable (f := fun n ↦ Aᶜ.indicator (X (u n)))
      (fun n ↦ (((hX.1 _).mono (𝓕.le _)).measurable).indicator hAm.compl)
      (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ A
    · simp [hω, hZ0 t ω hω]
    · simpa [hω, Function.comp_def] using (hZ t ω hω).comp hu

/-- [kallenberg2021], Theorem 9.28 (i): off a null set `A`, the restriction of a sub-martingale to
the rational times has a finite right limit at every time. The process `Z` equal to these limits off
`A` and to zero on `A` has right-continuous paths with finite left limits, and it is a
sub-martingale on the completed space for the augmented filtration. -/
theorem exists_isCadlag_rational_rightLimit {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : Submartingale X 𝓕 P) :
    ∃ (A : Set Ω) (Z : ℝ≥0 → Ω → ℝ), P A = 0 ∧
      (∀ ω ∉ A, ∀ t : ℝ≥0, Tendsto (fun q : ℚ≥0 ↦ X (q : ℝ≥0) ω)
        (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (𝓝 (Z t ω))) ∧
      (∀ ω ∈ A, ∀ t, Z t ω = 0) ∧
      (∀ ω, IsCadlag fun t ↦ Z t ω) ∧
      Submartingale (Ω := NullMeasurableSpace Ω P) Z (𝓕.augmentation P) P.completion := by
  obtain ⟨A, Z, hA, hZ, hZ0, hc, -⟩ := exists_regular hX
  exact ⟨A, Z, hA, hZ, hZ0, hc, submartingale_augmentation_of_rational_rightLimit hX
    (measure_eq_zero_iff_ae_notMem.1 hA |>.mono hZ)⟩

/-- For a right-continuous filtration and a right-continuous mean, the right limits along the
rational times form a version of the sub-martingale. -/
private theorem isVersion_of_isRightContinuous_mean {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {X Z : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (hZ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun q : ℚ≥0 ↦ X (q : ℝ≥0) ω)
      (comap (fun q : ℚ≥0 ↦ (q : ℝ≥0)) (𝓝[>] t)) (𝓝 (Z t ω)))
    (hmean : IsRightContinuous fun t ↦ ∫ ω, X t ω ∂P) : IsVersion P X Z := by
  intro t
  obtain ⟨u, hu, htu, hut, hu'⟩ := exists_antitone_rational t
  have hu₂ : Antitone fun n ↦ (u n : ℝ≥0) := fun i j hij ↦ NNRat.cast_mono (hu hij)
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (Z t ω)) :=
    hZ.mono fun ω hω ↦ (hω t).comp hu'
  have hint : Integrable (Z t) P := (submartingale_tendsto_eLpNorm_of_antitone hX hu₂ hlim).1
  have hset := tendsto_setIntegral_of_antitone hX hu₂ hlim
  obtain ⟨g, hg, hZg⟩ := exists_measurable_rightCont hX.1 hut hlim
  rw [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)] at hg
  have hgi : Integrable g P := hint.congr hZg
  have hle : X t ≤ᵐ[P] Z t := by
    let 𝓖 : Filtration ℕ m := ⟨fun _ ↦ 𝓕 t, fun _ _ _ ↦ le_rfl, fun _ ↦ 𝓕.le t⟩
    have hsub : Submartingale (fun n : ℕ ↦ if n = 0 then X t else g) 𝓖 P := by
      refine submartingale_of_setIntegral_le_succ (fun n ↦ ?_) (fun n ↦ ?_) fun n B hB ↦ ?_
      · dsimp only
        split_ifs
        exacts [hX.1 t, hg.stronglyMeasurable]
      · split_ifs
        exacts [hX.integrable t, hgi]
      · rcases n with _ | n
        · simp only [ite_true, zero_add, one_ne_zero, ite_false]
          rw [← setIntegral_congr_ae₀ (g := g) (f := Z t) (𝓕.le t _ hB).nullMeasurableSet
            (hZg.mono fun ω h _ ↦ h)]
          exact ge_of_tendsto' (hset B) fun n ↦ hX.setIntegral_le (htu n).le hB
        · simp
    have h := hsub.2.1 0 1 zero_le_one
    simp only [ite_true, one_ne_zero, ite_false] at h
    rw [condExp_of_stronglyMeasurable (𝓖.le 0) hg.stronglyMeasurable hgi] at h
    exact h.trans hZg.symm.le
  refine (integral_eq_iff_of_ae_le (hX.integrable t) hint hle).1 (tendsto_nhds_unique
    ((hmean t).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hut, .of_forall htu⟩)) ?_)
  simpa [Function.comp_def] using hset Set.univ

/-- [kallenberg2021], Theorem 9.28 (ii): for a right-continuous filtration, a sub-martingale has a
version with regular paths iff its mean is right-continuous. The version may be taken regular
everywhere (first form) or almost surely (second form); in the first form it is a sub-martingale
for the augmented filtration. It is not claimed to be adapted to `𝓕`. -/
theorem submartingale_exists_isCadlag_version_tfae {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → ℝ} (hX : Submartingale X 𝓕 P) :
    [∃ Z : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Z t)) ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧
        IsVersion P X Z ∧
        Submartingale (Ω := NullMeasurableSpace Ω P) Z (𝓕.augmentation P) P.completion,
      ∃ Z : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Z t)) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ Z t ω) ∧
        IsVersion P X Z,
      IsRightContinuous fun t ↦ ∫ ω, X t ω ∂P].TFAE := by
  tfae_have 1 → 2 := fun ⟨Z, hm, hc, hv, _⟩ ↦ ⟨Z, hm, ae_of_all _ hc, hv⟩
  tfae_have 2 → 3 := by
    rintro ⟨Z, -, hc, hv⟩ t
    obtain ⟨u, hu, htu, hut⟩ := exists_seq_strictAnti_tendsto t
    have hu' : Tendsto u atTop (𝓝[>] t) := tendsto_nhdsWithin_iff.2 ⟨hut, .of_forall htu⟩
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (X t ω)) := by
      filter_upwards [hc, hv t, ae_all_iff.2 fun n ↦ hv (u n)] with ω h1 h2 h3
      rw [h2]
      simp only [h3]
      exact (h1.isRightContinuous t).tendsto.comp hu'
    have h1 := tendsto_setIntegral_of_antitone hX hu.antitone hlim Set.univ
    simp only [Measure.restrict_univ] at h1
    have h2 := (mean_mono hX).tendsto_nhdsGT t
    have h3 := tendsto_nhds_unique (h2.comp hu') h1
    rw [h3] at h2
    exact h2
  tfae_have 3 → 1 := by
    intro hmean
    obtain ⟨A, Z, hA, hZ, -, hc, hm⟩ := exists_regular hX
    have hZ' := measure_eq_zero_iff_ae_notMem.1 hA |>.mono hZ
    exact ⟨Z, hm, hc, isVersion_of_isRightContinuous_mean hX hZ' hmean,
      submartingale_augmentation_of_rational_rightLimit hX hZ'⟩
  tfae_finish

/-- [kallenberg2021], Theorem 9.28 (ii), the martingale case: for a right-continuous filtration,
every martingale has a version with regular paths, which is a martingale for the augmented
filtration. -/
theorem martingale_exists_isCadlag_version {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X 𝓕 P) :
    ∃ Z : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (Z t)) ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧
      IsVersion P X Z ∧
      Martingale (Ω := NullMeasurableSpace Ω P) Z (𝓕.augmentation P) P.completion := by
  have hmean : (fun t ↦ ∫ ω, X t ω ∂P) = fun _ ↦ ∫ ω, X 0 ω ∂P := by
    funext t
    rw [← integral_condExp (𝓕.le 0) (f := X t)]
    exact integral_congr_ae (hX.2 0 t zero_le)
  obtain ⟨A, Z, hA, hZ, -, hc, hm⟩ := exists_regular hX.submartingale
  have hZ' := measure_eq_zero_iff_ae_notMem.1 hA |>.mono hZ
  refine ⟨Z, hm, hc, isVersion_of_isRightContinuous_mean hX.submartingale hZ'
    (hmean ▸ IsRightContinuous.const), martingale_iff.2 ⟨?_,
      submartingale_augmentation_of_rational_rightLimit hX.submartingale hZ'⟩⟩
  exact (submartingale_augmentation_of_rational_rightLimit (Z := -Z) hX.neg.submartingale
    (hZ'.mono fun ω hω t ↦ (hω t).neg)).neg.congr
      (submartingale_augmentation_of_rational_rightLimit hX.submartingale hZ').1
      fun t ↦ .of_forall fun ω ↦ neg_neg (Z t ω)

end Regularization

end Kallenberg.Internal.Martingale
