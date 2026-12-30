/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.PositiveOperatorLp

/-! # Auxiliary results

Checks of the infinite sum, of the partial transfers and of the filling functional.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.PartialTransfers`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section ChecksRatio

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- Check of `orbitSum`: for a positive operator and `g ≥ 0`, almost everywhere `S_∞ g` is the limit
of the sums `S_n g`, and `S_∞ g > 0` if and only if `S_n g > 0` for some `n`. -/
theorem ae_tendsto_birkhoffSum_orbitSum (hT : ∀ f, 0 ≤ f → 0 ≤ T f) {g : Lp ℝ 1 μ} (hg : 0 ≤ g) :
    ∀ᵐ s ∂μ, Tendsto (fun n ↦ ENNReal.ofReal ((birkhoffSum T id n g : Lp ℝ 1 μ) s)) atTop (𝓝 (orbitSum T g s)) ∧
      (0 < orbitSum T g s ↔ ∃ n : ℕ, 0 < (birkhoffSum T id n g : Lp ℝ 1 μ) s) := by
  have h_sum := ae_birkhoffSum_eq_sum (T := T) g
  have h_nonneg : ∀ᵐ s ∂μ, ∀ k : ℕ, 0 ≤ (T^[k] g : Lp ℝ 1 μ) s := by
    rw [eventually_countable_forall]
    intro k
    exact (Lp.coeFn_nonneg (T^[k] g)).mpr (iterate_nonneg hT hg k)
  filter_upwards [h_sum, h_nonneg] with s hs hnn
  let a : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((T^[k] g : Lp ℝ 1 μ) s)
  have hterm : ∀ n : ℕ, ENNReal.ofReal ((birkhoffSum T id n g : Lp ℝ 1 μ) s) =
      ∑ k ∈ Finset.range n, a k := by
    intro n
    rw [hs n, ENNReal.ofReal_sum_of_nonneg]
    intro k _
    exact hnn k
  constructor
  · have hlim : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, a k) atTop (𝓝 (∑' k, a k)) :=
      ENNReal.tendsto_nat_tsum a
    have hlim' : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((birkhoffSum T id n g : Lp ℝ 1 μ) s)) atTop
        (𝓝 (∑' k, a k)) :=
      hlim.congr' (Eventually.of_forall fun n ↦ (hterm n).symm)
    simpa [orbitSum, a] using hlim'
  · change 0 < ∑' k, a k ↔ ∃ n : ℕ, 0 < (birkhoffSum T id n g : Lp ℝ 1 μ) s
    rw [pos_iff_ne_zero, ne_eq, ENNReal.tsum_eq_zero]
    constructor
    · intro hnot
      rcases not_forall.mp hnot with ⟨k, hk⟩
      have hkpos : 0 < (T^[k] g : Lp ℝ 1 μ) s :=
        ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hk)
      refine ⟨k + 1, ?_⟩
      rw [hs (k + 1), Finset.sum_range_succ]
      exact lt_of_lt_of_le hkpos
        (le_add_of_nonneg_left (Finset.sum_nonneg fun j _ ↦ hnn j))
    · rintro ⟨n, hn⟩ hall
      have hsum0 : ∑ k ∈ Finset.range n, (T^[k] g : Lp ℝ 1 μ) s = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hle : (T^[k] g : Lp ℝ 1 μ) s ≤ 0 := ENNReal.ofReal_eq_zero.mp (hall k)
        exact le_antisymm hle (hnn k)
      have hzero : (birkhoffSum T id n g : Lp ℝ 1 μ) s = 0 := by
        rw [hs n, hsum0]
      rw [hzero] at hn
      exact lt_irrefl 0 hn

/-- Elements of `partialTransfers T n f` are nonnegative when `f` is nonnegative and `T` is
positive. -/
theorem nonneg_of_mem_partialTransfers (hT : ∀ f, 0 ≤ f → 0 ≤ T f) {f : Lp ℝ 1 μ} (hf : 0 ≤ f)
    {n : ℕ} {g : Lp ℝ 1 μ} (hg : g ∈ partialTransfers T n f) : 0 ≤ g := by
  cases n with
  | zero =>
      rw [partialTransfers, Set.mem_singleton_iff] at hg
      rwa [hg]
  | succ n =>
      rw [partialTransfers, Set.mem_ofPred_eq] at hg
      rcases hg with ⟨h, _, f₁, f₂, hf₁, hf₂, -, rfl⟩
      exact add_nonneg (hT f₁ hf₁) hf₂

/-- Check of `partialTransfers`: `𝒯_1(f)` is the class of the book, and for `f ≥ 0` in `L¹` the
classes `𝒯_n(f)` increase with `n`, from `𝒯_0(f) = {f}`. So the union over `n ≥ 0` is the union over
`n ≥ 1`. -/
theorem partialTransfers_one_and_monotone (hT : ∀ f, 0 ≤ f → 0 ≤ T f) {f : Lp ℝ 1 μ} (hf : 0 ≤ f) :
    partialTransfers T 1 f = {g | IsPartialTransfer T f g} ∧ Monotone fun n ↦ partialTransfers T n f := by
  constructor
  · ext g
    simp [partialTransfers]
  · refine monotone_nat_of_le_succ fun n g hg ↦ ?_
    refine ⟨g, hg, 0, g, le_rfl, nonneg_of_mem_partialTransfers hT hf hg, by simp, by simp⟩

/-- [kallenberg2021], before Lemma 26.7: for `f, g ≥ 0` in `L¹`, one has `F (f - g) = f' - g` for
some `f' ∈ 𝒯_1(f)`, where `F` is the filling operator. The book prints `U` in place of `F`. Here `T`
is any continuous linear map of `L¹`. -/
theorem exists_isPartialTransfer_fillingOperator_sub (T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    ∃ f' : Lp ℝ 1 μ, IsPartialTransfer T f f' ∧ fillingOperator T (f - g) = f' - g := by
  let f₁ : Lp ℝ 1 μ := (f - g)⁺
  let f₂ : Lp ℝ 1 μ := f ⊓ g
  have hf₁ : 0 ≤ f₁ := posPart_nonneg (f - g)
  have hf₂ : 0 ≤ f₂ := le_inf hf hg
  have hf_eq : f = f₁ + f₂ := by
    have h := inf_eq_sub_posPart_sub f g
    dsimp only [f₁, f₂]
    rw [h]
    abel
  have hneg : (f - g)⁻ = g - f₂ := by
    have h1 : f₂ = f - (f - g)⁺ := inf_eq_sub_posPart_sub f g
    have h2 : (f - g)⁺ - (f - g)⁻ = f - g := posPart_sub_negPart (f - g)
    have hpos : (f - g)⁺ = f - f₂ := by
      rw [h1]
      abel
    have hneg_eq : (f - g)⁻ = (f - g)⁺ - (f - g) := by
      have h := congrArg (fun x ↦ x + (f - g)⁻) h2
      simp only [sub_add_cancel] at h
      rw [h]
      abel
    calc (f - g)⁻ = (f - g)⁺ - (f - g) := hneg_eq
      _ = (f - f₂) - (f - g) := by rw [hpos]
      _ = g - f₂ := by abel
  refine ⟨T f₁ + f₂, ⟨f₁, f₂, hf₁, hf₂, hf_eq, rfl⟩, ?_⟩
  dsimp only [fillingOperator]
  rw [hneg]
  abel

/-- Check of `fillingFunctional`: `μ(f ; B) ≤ ψ_B f ≤ μ f` for `f ≥ 0` in `L¹`. In particular
`ψ_B f` is finite. -/
theorem fillingFunctional_le (hT : IsPositiveLpContraction T) {f : Lp ℝ 1 μ} (hf : 0 ≤ f) (B : Set S) :
    ∫⁻ s in B, ENNReal.ofReal (f s) ∂μ ≤ fillingFunctional T B f ∧
      fillingFunctional T B f ≤ ENNReal.ofReal (∫ s, f s ∂μ) := by
  have h_lower : ∫⁻ s in B, ENNReal.ofReal (f s) ∂μ ≤ fillingFunctional T B f := by
    rw [fillingFunctional]
    exact le_iSup₂_of_le f (Set.mem_iUnion.mpr ⟨0, by simp [partialTransfers]⟩) le_rfl
  refine ⟨h_lower, ?_⟩
  have h_int : ∀ u : Lp ℝ 1 μ, Integrable (u : S → ℝ) μ := fun u ↦
    memLp_one_iff_integrable.mp (Lp.memLp u)
  have h_integral_T_le : ∀ u : Lp ℝ 1 μ, 0 ≤ u → ∫ s, (T u : Lp ℝ 1 μ) s ∂μ ≤ ∫ s, u s ∂μ := by
    intro u hu
    rw [integral_eq_norm_of_nonneg _ (hT.nonneg u hu), integral_eq_norm_of_nonneg u hu]
    exact hT.norm_le u
  have h_bound : ∀ n : ℕ, ∀ g ∈ partialTransfers T n f, ∫ s, g s ∂μ ≤ ∫ s, f s ∂μ := by
    intro n
    induction n with
    | zero =>
        intro g hg
        rw [partialTransfers, Set.mem_singleton_iff] at hg
        rw [hg]
    | succ n ih =>
        intro g hg
        rw [partialTransfers, Set.mem_ofPred_eq] at hg
        rcases hg with ⟨h, hh, f₁, f₂, hf₁, hf₂, h_eq, rfl⟩
        calc ∫ s, (T f₁ + f₂ : Lp ℝ 1 μ) s ∂μ
            = ∫ s, (T f₁ : Lp ℝ 1 μ) s ∂μ + ∫ s, f₂ s ∂μ := by
              rw [← integral_add (h_int (T f₁)) (h_int f₂)]
              exact integral_congr_ae (Lp.coeFn_add (T f₁) f₂)
          _ ≤ ∫ s, f₁ s ∂μ + ∫ s, f₂ s ∂μ :=
              add_le_add (h_integral_T_le f₁ hf₁) le_rfl
          _ = ∫ s, (f₁ + f₂ : Lp ℝ 1 μ) s ∂μ := by
              rw [← integral_add (h_int f₁) (h_int f₂)]
              exact integral_congr_ae (Lp.coeFn_add f₁ f₂).symm
          _ = ∫ s, h s ∂μ := by rw [← h_eq]
          _ ≤ ∫ s, f s ∂μ := ih h hh
  rw [fillingFunctional]
  refine iSup₂_le fun g hg ↦ ?_
  rw [Set.mem_iUnion] at hg
  rcases hg with ⟨n, hn⟩
  calc ∫⁻ s in B, ENNReal.ofReal (g s) ∂μ
      ≤ ∫⁻ s, ENNReal.ofReal (g s) ∂μ := setLIntegral_le_lintegral B _
    _ = ENNReal.ofReal (∫ s, g s ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (h_int g)
          ((Lp.coeFn_nonneg g).mpr (nonneg_of_mem_partialTransfers hT.nonneg hf hn))).symm
    _ ≤ ENNReal.ofReal (∫ s, f s ∂μ) := ENNReal.ofReal_le_ofReal (h_bound n g hn)

/-- The filling functional of a positive `L¹`-contraction is finite on nonnegative classes. -/
theorem fillingFunctional_ne_top (hT : IsPositiveLpContraction T) {f : Lp ℝ 1 μ} (hf : 0 ≤ f) (B : Set S) :
    fillingFunctional T B f ≠ ∞ :=
  ((fillingFunctional_le hT hf B).2.trans_lt ENNReal.ofReal_lt_top).ne

private lemma smul_mem_partialTransfers {a : ℝ} (ha : 0 < a) {f g : Lp ℝ 1 μ} {n : ℕ}
    (hg : g ∈ partialTransfers T n f) : a • g ∈ partialTransfers T n (a • f) := by
  induction n generalizing g with
  | zero =>
      rw [partialTransfers, Set.mem_singleton_iff] at hg ⊢
      rw [hg]
  | succ n ih =>
      rw [partialTransfers, Set.mem_ofPred_eq] at hg
      rcases hg with ⟨h, hh, f₁, f₂, hf₁, hf₂, h_eq, g_eq⟩
      simp only [partialTransfers, Set.mem_ofPred_eq]
      refine ⟨a • h, ih hh, a • f₁, a • f₂, const_smul_nonneg ha.le hf₁,
        const_smul_nonneg ha.le hf₂, ?_, ?_⟩
      · rw [h_eq, smul_add]
      · rw [g_eq, smul_add, ← T.map_smul a f₁]

private lemma setLIntegral_ofReal_smul {a : ℝ} (ha : 0 ≤ a) (B : Set S) (g : Lp ℝ 1 μ) :
    ∫⁻ s in B, ENNReal.ofReal ((a • g : Lp ℝ 1 μ) s) ∂μ =
      ENNReal.ofReal a * ∫⁻ s in B, ENNReal.ofReal (g s) ∂μ := by
  have h_ae : (fun s ↦ ENNReal.ofReal ((a • g : Lp ℝ 1 μ) s)) =ᵐ[μ.restrict B]
      (fun s ↦ ENNReal.ofReal a * ENNReal.ofReal (g s)) := by
    filter_upwards [(Lp.coeFn_smul a g).filter_mono ae_restrict_le] with s hs
    rw [hs, Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul ha]
  calc ∫⁻ s in B, ENNReal.ofReal ((a • g : Lp ℝ 1 μ) s) ∂μ
      = ∫⁻ s in B, (ENNReal.ofReal a * ENNReal.ofReal (g s)) ∂μ :=
        lintegral_congr_ae h_ae
    _ = ENNReal.ofReal a * ∫⁻ s in B, ENNReal.ofReal (g s) ∂μ := by
        exact lintegral_const_mul'' (ENNReal.ofReal a)
          ((Lp.stronglyMeasurable g).measurable.ennreal_ofReal.aemeasurable)

private lemma fillingFunctional_mul_le_smul {a : ℝ} (ha : 0 < a) (B : Set S) (f : Lp ℝ 1 μ) :
    ENNReal.ofReal a * fillingFunctional T B f ≤ fillingFunctional T B (a • f) := by
  rw [fillingFunctional]
  simp_rw [ENNReal.mul_iSup]
  refine iSup₂_le fun g hg ↦ ?_
  rw [Set.mem_iUnion] at hg
  rcases hg with ⟨n, hn⟩
  rw [← setLIntegral_ofReal_smul ha.le B g]
  exact le_iSup₂_of_le (a • g)
    (Set.mem_iUnion.mpr ⟨n, smul_mem_partialTransfers (T := T) ha hn⟩) le_rfl

/-- Iterates of `T` on `g ≥ 0` lie in the corresponding partial-transfer classes. -/
theorem iterate_mem_partialTransfers (hT : ∀ f, 0 ≤ f → 0 ≤ T f) {g : Lp ℝ 1 μ} (hg : 0 ≤ g) (k : ℕ) :
    (T^[k] g : Lp ℝ 1 μ) ∈ partialTransfers T k g := by
  induction k with
  | zero => simp [partialTransfers]
  | succ k ih =>
      simp only [partialTransfers, Set.mem_ofPred_eq]
      refine ⟨T^[k] g, ih, T^[k] g, 0, iterate_nonneg hT hg k, le_rfl, by simp, ?_⟩
      simpa using (Function.iterate_succ_apply' T k g)

/-- Scaling a function by a positive constant scales its filling functional by the same constant. -/
theorem fillingFunctional_smul {c : ℝ} (hc : 0 < c) (B : Set S) (f : Lp ℝ 1 μ) :
    fillingFunctional T B (c • f) = ENNReal.ofReal c * fillingFunctional T B f := by
  apply le_antisymm
  · have h1 : ENNReal.ofReal c⁻¹ * fillingFunctional T B (c • f) ≤
        fillingFunctional T B (c⁻¹ • (c • f)) :=
      fillingFunctional_mul_le_smul (T := T) (inv_pos.mpr hc) B (c • f)
    have h_smul_inv : c⁻¹ • (c • f) = f := by
      rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [h_smul_inv] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal c)
    have hc_mul : ENNReal.ofReal c * ENNReal.ofReal c⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]
    rwa [← mul_assoc, hc_mul, one_mul] at h2
  · exact fillingFunctional_mul_le_smul (T := T) hc B f

/-- Iterating the filling operator on `f - g` gives `f_k - g` with `f_k ∈ 𝒯_k(f)`. -/
theorem exists_fillingOperator_iterate_sub_eq (hT : ∀ f, 0 ≤ f → 0 ≤ T f)
    {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) (k : ℕ) :
    ∃ f_k : Lp ℝ 1 μ, f_k ∈ partialTransfers T k f ∧
      (fillingOperator T)^[k] (f - g) = f_k - g := by
  induction k with
  | zero =>
      refine ⟨f, by simp [partialTransfers], ?_⟩
      simp
  | succ k ih =>
      rcases ih with ⟨f_k, hmem, hiter⟩
      have hf_k : 0 ≤ f_k := nonneg_of_mem_partialTransfers hT hf hmem
      obtain ⟨f', htrans, hfill⟩ := exists_isPartialTransfer_fillingOperator_sub T hf_k hg
      refine ⟨f', ?_, ?_⟩
      · simp only [partialTransfers, Set.mem_ofPred_eq]
        exact ⟨f_k, hmem, htrans⟩
      · rw [Function.iterate_succ_apply', hiter, hfill]

end ChecksRatio

end Kallenberg.Internal.ErgodicTheory
