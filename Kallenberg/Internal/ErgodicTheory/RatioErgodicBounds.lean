/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.FillingFunctionalComparison
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Order.LiminfLimsup

/-! # Auxiliary results ([kallenberg2021], 26.4: the ratio ergodic theorem of Chacon and Ornstein)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.RatioErgodic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section RatioTheorem

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-! ### Values of the Birkhoff sums -/

/-- Almost everywhere on the set where `S_∞ g > 0`, the sums `S_n g` are bounded below by a positive
number from some index on. -/
private lemma ae_exists_eventually_le_birkhoffSum (hT : ∀ f, 0 ≤ f → 0 ≤ T f) {g : Lp ℝ 1 μ} (hg : 0 ≤ g) :
    ∀ᵐ s ∂μ, 0 < orbitSum T g s → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, δ ≤ (birkhoffSum T id n g : Lp ℝ 1 μ) s := by
  filter_upwards [ae_tendsto_birkhoffSum_orbitSum hT hg, ae_birkhoffSum_nonneg_and_monotone hT hg] with s h1 h2 hs
  obtain ⟨N, hN⟩ := h1.2.1 hs
  exact ⟨_, hN, (eventually_ge_atTop N).mono fun n hn ↦ h2.2 hn⟩

/-- A real sequence that is infinitely often above a positive number has a positive upper limit in
`EReal`. -/
private lemma limsup_coe_pos_of_frequently_le {w : ℕ → ℝ} {η : ℝ} (hη : 0 < η) (h : ∃ᶠ n in atTop, η ≤ w n) :
    0 < limsup (fun n ↦ (w n : EReal)) atTop :=
  (EReal.coe_pos.2 hη).trans_le (le_limsup_of_frequently_le (h.mono fun _ hn ↦ EReal.coe_le_coe_iff.2 hn))

/-! ### Comparison of the filling functionals from the ratios -/

/-- If `S_∞ g > 0` and the ratio `S_n f / S_n g` is infinitely often above `b'` at every point of
`B`, then `b ψ_B g ≤ ψ_B f` for all `0 < b < b'`. -/
theorem ofReal_mul_fillingFunctional_le_of_frequently_lt_div (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f)
    (hg : 0 ≤ g) {B : Set S} (hB : MeasurableSet B) (hpos : ∀ s ∈ B, 0 < orbitSum T g s) {b b' : ℝ} (hb : 0 < b) (hbb' : b < b')
    (h : ∀ s ∈ B, ∃ᶠ n : ℕ in atTop, b' < (birkhoffSum T id n f : Lp ℝ 1 μ) s / (birkhoffSum T id n g : Lp ℝ 1 μ) s) :
    ENNReal.ofReal b * fillingFunctional T B g ≤ fillingFunctional T B f := by
  rw [← fillingFunctional_smul hb]
  refine fillingFunctional_le_of_limsup_birkhoffSum_pos hT hf (const_smul_nonneg hb.le hg) hB ?_
  filter_upwards [ae_exists_eventually_le_birkhoffSum hT.nonneg hg, ae_birkhoffSum_sub_apply (T := T) f (b • g),
    ae_birkhoffSum_smul_apply (T := T) b g] with s h1 h2 h3 hs
  obtain ⟨δ, hδ, hev⟩ := h1 (hpos s hs)
  refine limsup_coe_pos_of_frequently_le (mul_pos (sub_pos.2 hbb') hδ) (((h s hs).and_eventually hev).mono ?_)
  rintro n ⟨hn, hδn⟩
  rw [lt_div_iff₀ (hδ.trans_le hδn)] at hn
  have h4 := mul_le_mul_of_nonneg_left hδn (sub_pos.2 hbb').le
  rw [h2 n, h3 n]
  linarith

/-- If `S_∞ g > 0` and the ratio `S_n f / S_n g` is infinitely often below `a` at every point of
`B`, then `ψ_B f ≤ a' ψ_B g` for all `a' > a` with `a' > 0`. -/
theorem fillingFunctional_le_ofReal_mul_of_frequently_div_lt (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f)
    (hg : 0 ≤ g) {B : Set S} (hB : MeasurableSet B) (hpos : ∀ s ∈ B, 0 < orbitSum T g s) {a a' : ℝ} (ha' : 0 < a') (haa' : a < a')
    (h : ∀ s ∈ B, ∃ᶠ n : ℕ in atTop, (birkhoffSum T id n f : Lp ℝ 1 μ) s / (birkhoffSum T id n g : Lp ℝ 1 μ) s < a) :
    fillingFunctional T B f ≤ ENNReal.ofReal a' * fillingFunctional T B g := by
  rw [← fillingFunctional_smul ha']
  refine fillingFunctional_le_of_limsup_birkhoffSum_pos hT (const_smul_nonneg ha'.le hg) hf hB ?_
  filter_upwards [ae_exists_eventually_le_birkhoffSum hT.nonneg hg, ae_birkhoffSum_sub_apply (T := T) (a' • g) f,
    ae_birkhoffSum_smul_apply (T := T) a' g] with s h1 h2 h3 hs
  obtain ⟨δ, hδ, hev⟩ := h1 (hpos s hs)
  refine limsup_coe_pos_of_frequently_le (mul_pos (sub_pos.2 haa') hδ) (((h s hs).and_eventually hev).mono ?_)
  rintro n ⟨hn, hδn⟩
  rw [div_lt_iff₀ (hδ.trans_le hδn)] at hn
  have h4 := mul_le_mul_of_nonneg_left hδn (sub_pos.2 haa').le
  rw [h2 n, h3 n]
  linarith

/-- If `S_∞ g > 0` on `B` and `ψ_B g = 0`, then `B` is a null set. -/
theorem measure_eq_zero_of_fillingFunctional_eq_zero (hT : ∀ f, 0 ≤ f → 0 ≤ T f) {g : Lp ℝ 1 μ} (hg : 0 ≤ g) {B : Set S}
    (hB : MeasurableSet B) (hpos : ∀ s ∈ B, 0 < orbitSum T g s) (h : fillingFunctional T B g = 0) : μ B = 0 := by
  have hk : ∀ᵐ s ∂μ, ∀ k : ℕ, s ∈ B → ENNReal.ofReal ((T^[k] g : Lp ℝ 1 μ) s) = 0 := by
    refine ae_all_iff.2 fun k ↦ ?_
    refine (setLIntegral_eq_zero_iff hB (Lp.stronglyMeasurable _).measurable.ennreal_ofReal).1 (le_antisymm ?_ zero_le)
    rw [← h]
    exact le_iSup₂_of_le (T^[k] g) (Set.mem_iUnion.2 ⟨k, iterate_mem_partialTransfers hT hg k⟩) le_rfl
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hk] with s hs hsB
  exact (hpos s hsB).ne' (ENNReal.tsum_eq_zero.2 fun k ↦ hs k hsB)

/-! ### Measurability -/

/-- The infinite sum `S_∞ g` is measurable. -/
theorem measurable_orbitSum (g : Lp ℝ 1 μ) : Measurable (orbitSum T g) :=
  Measurable.tsum fun _ ↦ (Lp.stronglyMeasurable _).measurable.ennreal_ofReal

/-- The ratios `S_n f / S_n g` are measurable. -/
private lemma measurable_ratio (f g : Lp ℝ 1 μ) (n : ℕ) :
    Measurable fun s ↦ (birkhoffSum T id n f : Lp ℝ 1 μ) s / (birkhoffSum T id n g : Lp ℝ 1 μ) s :=
  (Lp.stronglyMeasurable _).measurable.div (Lp.stronglyMeasurable _).measurable

/-- The set of the points that lie in infinitely many of the measurable sets `A n` is measurable. -/
theorem measurableSet_frequently {A : ℕ → Set S} (hA : ∀ n, MeasurableSet (A n)) :
    MeasurableSet {s | ∃ᶠ n in atTop, s ∈ A n} := by
  have h : {s | ∃ᶠ n in atTop, s ∈ A n} = limsup A atTop := by
    ext s
    exact mem_limsup_iff_frequently_mem.symm
  rw [h]
  exact MeasurableSet.measurableSet_limsup hA

/-! ### Boundedness and absence of oscillation -/

/-- For `f, g ≥ 0`, the ratios `S_n f / S_n g` are bounded above almost everywhere on the set where
`S_∞ g > 0`. -/
private lemma ae_exists_eventually_ratio_le (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    ∀ᵐ s ∂μ, 0 < orbitSum T g s → ∃ c : ℕ, ∀ᶠ n : ℕ in atTop,
      (birkhoffSum T id n f : Lp ℝ 1 μ) s / (birkhoffSum T id n g : Lp ℝ 1 μ) s ≤ c := by
  let B : Set S := {s | 0 < orbitSum T g s} ∩ ⋂ c : ℕ, {s | ∃ᶠ n : ℕ in atTop,
    s ∈ {s | (c : ℝ) < (birkhoffSum T id n f : Lp ℝ 1 μ) s / (birkhoffSum T id n g : Lp ℝ 1 μ) s}}
  have hB : MeasurableSet B := (measurableSet_lt measurable_const (measurable_orbitSum g)).inter
    (MeasurableSet.iInter fun c ↦ measurableSet_frequently fun n ↦ measurableSet_lt measurable_const (measurable_ratio f g n))
  have hpos : ∀ s ∈ B, 0 < orbitSum T g s := fun s hs ↦ hs.1
  have hfreq : ∀ c : ℕ, ∀ s ∈ B, ∃ᶠ n : ℕ in atTop,
      (c : ℝ) < (birkhoffSum T id n f : Lp ℝ 1 μ) s / (birkhoffSum T id n g : Lp ℝ 1 μ) s :=
    fun c s hs ↦ Set.mem_iInter.1 hs.2 c
  have hfin := fillingFunctional_ne_top hT hf B
  have hle : ∀ c : ℕ, ((c : ℝ) + 1) * (fillingFunctional T B g).toReal ≤ (fillingFunctional T B f).toReal := by
    intro c
    have hc : (0 : ℝ) < (c : ℝ) + 1 := by positivity
    have h1 := ofReal_mul_fillingFunctional_le_of_frequently_lt_div hT hf hg hB hpos hc
      (b' := ((c + 2 : ℕ) : ℝ)) (by push_cast; linarith) (hfreq (c + 2))
    have h2 := ENNReal.toReal_mono hfin h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at h2
  have hzero : fillingFunctional T B g = 0 := by
    by_contra hne
    have hr : 0 < (fillingFunctional T B g).toReal := ENNReal.toReal_pos hne (fillingFunctional_ne_top hT hg B)
    obtain ⟨c, hc⟩ := exists_nat_gt ((fillingFunctional T B f).toReal / (fillingFunctional T B g).toReal)
    rw [div_lt_iff₀ hr] at hc
    linarith [hle c]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_eq_zero_of_fillingFunctional_eq_zero hT.nonneg hg hB hpos hzero)]
    with s hs hs0
  by_contra! hcon
  exact hs ⟨hs0, Set.mem_iInter.2 fun c ↦ (hcon c).mono fun n hn ↦ hn⟩

/-- For `f, g ≥ 0` and `a < b`, almost everywhere on the set where `S_∞ g > 0`, the ratios
`S_n f / S_n g` are not both infinitely often below `a` and infinitely often above `b`. -/
private lemma ae_not_frequently_ratio_lt_and_lt (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    {a b : ℝ} (hab : a < b) :
    ∀ᵐ s ∂μ, 0 < orbitSum T g s →
      ¬((∃ᶠ n : ℕ in atTop, (birkhoffSum T id n f : Lp ℝ 1 μ) s / (birkhoffSum T id n g : Lp ℝ 1 μ) s < a) ∧
        ∃ᶠ n : ℕ in atTop, b < (birkhoffSum T id n f : Lp ℝ 1 μ) s / (birkhoffSum T id n g : Lp ℝ 1 μ) s) := by
  rcases le_or_gt a 0 with ha | ha
  · filter_upwards [ae_birkhoffSum_nonneg_and_monotone hT.nonneg hf, ae_birkhoffSum_nonneg_and_monotone hT.nonneg hg]
      with s h1 h2 _ hcon
    obtain ⟨n, hn⟩ := hcon.1.exists
    exact (hn.trans_le ha).not_ge (div_nonneg (h1.1 n) (h2.1 n))
  obtain ⟨a', haa', ha'b⟩ := exists_between hab
  obtain ⟨b', ha'b', hb'b⟩ := exists_between ha'b
  have ha' : 0 < a' := ha.trans haa'
  have hb' : 0 < b' := ha'.trans ha'b'
  let C : Set S := {s | 0 < orbitSum T g s} ∩ ({s | ∃ᶠ n : ℕ in atTop,
      s ∈ {s | (birkhoffSum T id n f : Lp ℝ 1 μ) s / (birkhoffSum T id n g : Lp ℝ 1 μ) s < a}} ∩
    {s | ∃ᶠ n : ℕ in atTop, s ∈ {s | b < (birkhoffSum T id n f : Lp ℝ 1 μ) s / (birkhoffSum T id n g : Lp ℝ 1 μ) s}})
  have hC : MeasurableSet C := (measurableSet_lt measurable_const (measurable_orbitSum g)).inter
    ((measurableSet_frequently fun n ↦ measurableSet_lt (measurable_ratio f g n) measurable_const).inter
      (measurableSet_frequently fun n ↦ measurableSet_lt measurable_const (measurable_ratio f g n)))
  have hpos : ∀ s ∈ C, 0 < orbitSum T g s := fun s hs ↦ hs.1
  have h1 := ofReal_mul_fillingFunctional_le_of_frequently_lt_div hT hf hg hC hpos hb' hb'b fun s hs ↦ hs.2.2
  have h2 := fillingFunctional_le_ofReal_mul_of_frequently_div_lt hT hf hg hC hpos ha' haa' fun s hs ↦ hs.2.1
  have hfin := fillingFunctional_ne_top hT hg C
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (h1.trans h2)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha'.le, ENNReal.toReal_ofReal hb'.le] at h3
  have hzero : fillingFunctional T C g = 0 := by
    by_contra hne
    exact absurd (le_of_mul_le_mul_right h3 (ENNReal.toReal_pos hne hfin)) (not_le.2 ha'b')
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_eq_zero_of_fillingFunctional_eq_zero hT.nonneg hg hC hpos hzero)]
    with s hs hs0 hcon
  exact hs ⟨hs0, hcon⟩

/-! ### The theorem -/

/-- The ratio ergodic theorem for `f ≥ 0`. -/
private lemma ae_exists_tendsto_ratio_of_nonneg (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    ∀ᵐ s ∂μ, 0 < orbitSum T g s →
      ∃ c : ℝ, Tendsto (fun n : ℕ ↦ (birkhoffSum T id n f : Lp ℝ 1 μ) s / (birkhoffSum T id n g : Lp ℝ 1 μ) s) atTop (𝓝 c) := by
  have hosc : ∀ᵐ s ∂μ, ∀ p : ℚ × ℚ, (p.1 : ℝ) < p.2 → 0 < orbitSum T g s →
      ¬((∃ᶠ n : ℕ in atTop, (birkhoffSum T id n f : Lp ℝ 1 μ) s / (birkhoffSum T id n g : Lp ℝ 1 μ) s < p.1) ∧
        ∃ᶠ n : ℕ in atTop, (p.2 : ℝ) < (birkhoffSum T id n f : Lp ℝ 1 μ) s / (birkhoffSum T id n g : Lp ℝ 1 μ) s) := by
    refine ae_all_iff.2 fun p ↦ ?_
    by_cases hp : (p.1 : ℝ) < p.2
    · filter_upwards [ae_not_frequently_ratio_lt_and_lt hT hf hg hp] with s hs _ using hs
    · exact Eventually.of_forall fun s h ↦ absurd h hp
  filter_upwards [hosc, ae_exists_eventually_ratio_le hT hf hg, ae_birkhoffSum_nonneg_and_monotone hT.nonneg hf,
    ae_birkhoffSum_nonneg_and_monotone hT.nonneg hg] with s h1 h2 h3 h4 hs
  obtain ⟨c, hc⟩ := h2 hs
  refine tendsto_of_no_upcrossings (Rat.denseRange_cast (𝕜 := ℝ)) ?_ (isBoundedUnder_of_eventually_le hc)
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n ↦ div_nonneg (h3.1 n) (h4.1 n)))
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  exact h1 (a, b) hab hs

/-- [kallenberg2021], Theorem 26.4 (Chacon and Ornstein): for a positive `L¹`-contraction on any
measure space, `f` in `L¹` and `g ≥ 0` in `L¹`, the ratio `S_n f / S_n g` converges to a finite
limit almost everywhere on the set where `S_∞ g > 0`. -/
theorem ae_exists_tendsto_birkhoffSum_div (hT : IsPositiveLpContraction T) (f : Lp ℝ 1 μ) {g : Lp ℝ 1 μ} (hg : 0 ≤ g) :
    ∀ᵐ s ∂μ, 0 < orbitSum T g s →
      ∃ c : ℝ, Tendsto (fun n : ℕ ↦ (birkhoffSum T id n f : Lp ℝ 1 μ) s / (birkhoffSum T id n g : Lp ℝ 1 μ) s) atTop (𝓝 c) := by
  filter_upwards [ae_exists_tendsto_ratio_of_nonneg hT (posPart_nonneg f) hg,
    ae_exists_tendsto_ratio_of_nonneg hT (negPart_nonneg f) hg, ae_birkhoffSum_sub_apply (T := T) f⁺ f⁻] with s h1 h2 h3 hs
  obtain ⟨c, hc⟩ := h1 hs
  obtain ⟨d, hd⟩ := h2 hs
  rw [posPart_sub_negPart] at h3
  refine ⟨c - d, (hc.sub hd).congr fun n ↦ ?_⟩
  rw [h3 n, sub_div]

end RatioTheorem

end Kallenberg.Internal.ErgodicTheory
