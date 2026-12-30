/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.BrownianCalculus.PositiveDensity
public import Kallenberg.Internal.StochasticCalculus.FiniteVariationMartingales
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Mathlib.Data.Finset.Lattice.Fold

/-! # The density process is bounded below on bounded intervals, almost surely for Q

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.ChangeOfMeasure`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

/-- A càdlàg path with positive values and positive left limits has a positive uniform lower
bound, together with its left limits, on every compact interval `[0, t]`. -/
theorem exists_pos_le_of_isCadlag {f : ℝ≥0 → ℝ} (hcad : IsCadlag f)
    (hpos : ∀ s, 0 < f s) (hleft : ∀ s, 0 < Function.leftLim f s) (t : ℝ≥0) :
    ∃ c : ℝ, 0 < c ∧ ∀ s ≤ t, c ≤ f s ∧ c ≤ Function.leftLim f s := by
  classical
  let cx : ℝ≥0 → ℝ := fun x ↦ min (f x) (Function.leftLim f x) / 2
  have hcx_pos : ∀ x, 0 < cx x := fun x ↦ by
    exact half_pos (lt_min (hpos x) (hleft x))
  have hcx_le_f : ∀ x, cx x < f x := fun x ↦ by
    have h := min_le_left (f x) (Function.leftLim f x)
    have hfx := hpos x
    dsimp only [cx]
    linarith
  have hcx_le_l : ∀ x, cx x < Function.leftLim f x := fun x ↦ by
    have h := min_le_right (f x) (Function.leftLim f x)
    have hlx := hleft x
    dsimp only [cx]
    linarith
  let W : ℝ≥0 → Set ℝ≥0 := fun x ↦
    {s | (x < s → cx x ≤ f s) ∧ (s < x → cx x ≤ f s)}
  have hW : ∀ x, W x ∈ 𝓝 x := by
    intro x
    have hright : ∀ᶠ s in 𝓝 x, x < s → cx x ≤ f s := by
      have h := (hcad.isRightContinuous x).tendsto.eventually (Ioi_mem_nhds (hcx_le_f x))
      exact (eventually_nhdsWithin_iff.1 h).mono fun s hs hxs ↦ (hs hxs).le
    have hleftev : ∀ᶠ s in 𝓝 x, s < x → cx x ≤ f s := by
      have h := (hcad.tendsto_nhdsLT_leftLim x).eventually (Ioi_mem_nhds (hcx_le_l x))
      exact (eventually_nhdsWithin_iff.1 h).mono fun s hs hsx ↦ (hs hsx).le
    change ∀ᶠ s in 𝓝 x, s ∈ W x
    filter_upwards [hright, hleftev] with s h1 h2
    exact ⟨h1, h2⟩
  let U : ℝ≥0 → Set ℝ≥0 := fun x ↦ (W x).ordConnectedComponent x
  have hU_nhds : ∀ x ∈ Set.Icc (0 : ℝ≥0) t, U x ∈ 𝓝 x :=
    fun x _ ↦ Set.ordConnectedComponent_mem_nhds.2 (hW x)
  obtain ⟨F, hFsub, hFcover⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).elim_nhds_subcover U hU_nhds
  have hFne : F.Nonempty := by
    have h0 : (0 : ℝ≥0) ∈ Set.Icc (0 : ℝ≥0) t := ⟨le_rfl, zero_le⟩
    obtain ⟨x, hxF, -⟩ := Set.mem_iUnion₂.mp (hFcover h0)
    exact ⟨x, hxF⟩
  let c : ℝ := F.inf' hFne cx
  have hcpos : 0 < c :=
    (Finset.lt_inf'_iff (s := F) (H := hFne) (f := cx) (a := 0)).mpr fun x _ ↦ hcx_pos x
  have hbound_f : ∀ s ≤ t, c ≤ f s := by
    intro s hs
    have hsI : s ∈ Set.Icc (0 : ℝ≥0) t := ⟨zero_le, hs⟩
    obtain ⟨x, hxF, hsU⟩ := Set.mem_iUnion₂.mp (hFcover hsI)
    have hxW : s ∈ W x := Set.ordConnectedComponent_subset hsU
    have hc_le : c ≤ cx x := Finset.inf'_le cx hxF
    have hcx_le : cx x ≤ f s := by
      rcases lt_trichotomy s x with hsx | rfl | hxs
      · exact hxW.2 hsx
      · have h := min_le_left (f s) (Function.leftLim f s)
        have hfspos := hpos s
        dsimp only [cx]
        linarith
      · exact hxW.1 hxs
    exact hc_le.trans hcx_le
  refine ⟨c, hcpos, fun s hs ↦ ⟨hbound_f s hs, ?_⟩⟩
  by_cases hs0 : s = 0
  · subst s
    rw [leftLim_eq_of_isBot (f := f) (a := 0) (fun _ ↦ zero_le)]
    exact hbound_f 0 (zero_le)
  · have hsgt : 0 < s := pos_iff_ne_zero.mpr hs0
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hsgt⟩
    have hlim : Tendsto f (𝓝[<] s) (𝓝 (Function.leftLim f s)) :=
      hcad.tendsto_nhdsLT_leftLim s
    refine ge_of_tendsto hlim ?_
    exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun r hr ↦
      hbound_f r (le_trans (le_of_lt hr) hs))

private lemma locallyBoundedVariationOn_of_forall_eVariationOn_Icc_nat {x : ℝ≥0 → ℝ}
    (hx : ∀ m : ℕ, eVariationOn x (Set.Icc 0 (m : ℝ≥0)) ≠ ∞) :
    LocallyBoundedVariationOn x Set.univ := by
  intro a b _ _
  rw [BoundedVariationOn, Set.univ_inter]
  obtain ⟨m, hm⟩ := exists_nat_ge (b : ℝ)
  have hbm : b ≤ (m : ℝ≥0) := by exact_mod_cast hm
  exact ne_top_of_le_ne_top (hx m) (eVariationOn.mono x (Set.Icc_subset_Icc zero_le hbm))

private lemma lintegral_inv_lt_top_of_pos_le {x y : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hbound : ∃ c : ℝ, 0 < c ∧ ∀ s ≤ t, c ≤ y s) :
    ∫⁻ s in Set.Ioc 0 t, ‖(y s)⁻¹‖ₑ ∂pathVariationMeasure x < ∞ := by
  obtain ⟨c, hcpos, hcs⟩ := hbound
  have hfin : pathVariationMeasure x (Set.Ioc 0 t) < ∞ :=
    Kallenberg.Internal.StochasticCalculus.pathVariationMeasure_Ioc_lt_top hx hrc t
  have hle : ∀ s ∈ Set.Ioc 0 t, ‖(y s)⁻¹‖ₑ ≤ ENNReal.ofReal (c⁻¹) := by
    intro s hs
    have hypos : 0 < y s := lt_of_lt_of_le hcpos (hcs s hs.2)
    calc
      ‖(y s)⁻¹‖ₑ = ENNReal.ofReal |(y s)⁻¹| := Real.enorm_eq_ofReal_abs _
      _ = ENNReal.ofReal ((y s)⁻¹) := by rw [abs_of_pos (inv_pos.mpr hypos)]
      _ ≤ ENNReal.ofReal (c⁻¹) := ENNReal.ofReal_le_ofReal (inv_anti₀ hcpos (hcs s hs.2))
  calc
    ∫⁻ s in Set.Ioc 0 t, ‖(y s)⁻¹‖ₑ ∂pathVariationMeasure x
        ≤ ∫⁻ _ in Set.Ioc 0 t, ENNReal.ofReal (c⁻¹) ∂pathVariationMeasure x :=
          setLIntegral_mono' measurableSet_Ioc hle
    _ = ENNReal.ofReal (c⁻¹) * pathVariationMeasure x (Set.Ioc 0 t) := by
          rw [setLIntegral_const]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

private lemma ae_exists_pos_le_and_leftLim_of_ae_bound {Ω : Type*} {m : MeasurableSpace Ω}
    {Q : Measure Ω} {Z : ℝ≥0 → Ω → ℝ}
    (hbound : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, ∃ c : ℝ, 0 < c ∧ ∀ s ≤ t, c ≤ Z s ω)
    (hcad : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ Z t ω) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, ∃ c : ℝ, 0 < c ∧ ∀ s ≤ t, c ≤ Z s ω ∧ c ≤ leftLimProcess Z s ω := by
  filter_upwards [hbound, hcad] with ω hb hc t
  obtain ⟨c, hcpos, hcs⟩ := hb t
  refine ⟨c, hcpos, fun s hs ↦ ⟨hcs s hs, ?_⟩⟩
  by_cases hs0 : s = 0
  · subst s
    have hleft0 : leftLimProcess Z (0 : ℝ≥0) ω = Z 0 ω := by
      simp only [leftLimProcess]
      exact leftLim_eq_of_isBot (f := fun r : ℝ≥0 ↦ Z r ω) (a := 0) (fun _ ↦ zero_le)
    rw [hleft0]
    exact hcs 0 (zero_le)
  · have hsgt : 0 < s := pos_iff_ne_zero.mpr hs0
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hsgt⟩
    have hlim : Tendsto (fun r : ℝ≥0 ↦ Z r ω) (𝓝[<] s)
        (𝓝 (Function.leftLim (fun r : ℝ≥0 ↦ Z r ω) s)) :=
      hc.tendsto_nhdsLT_leftLim s
    have hle : c ≤ Function.leftLim (fun r : ℝ≥0 ↦ Z r ω) s :=
      ge_of_tendsto hlim (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun r hr ↦
        hcs r (le_trans (le_of_lt hr) hs)))
    simpa only [leftLimProcess] using hle

section ChangeOfMeasure

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] in
/-- If `Z` is a density process of `Q`, then `c 1_A Z` is a density process of `c 1_A · Q`, for an
event `A` of `𝓕 0`. -/
private lemma isLocalDensity_smul_restrict {Z : ℝ≥0 → Ω → ℝ} (hZ : IsLocalDensity 𝓕 P Q Z) {A : Set Ω}
    (hA : MeasurableSet[𝓕 0] A) (c : ℝ≥0) :
    IsLocalDensity 𝓕 P ((c : ℝ≥0∞) • Q.restrict A) fun t ↦ A.indicator fun ω ↦ (c : ℝ) * Z t ω where
  stronglyAdapted t := ((hZ.stronglyAdapted t).const_mul (c : ℝ)).indicator (𝓕.mono zero_le _ hA)
  nonneg t := by
    filter_upwards [hZ.nonneg t] with ω hω
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h]
      exact mul_nonneg c.coe_nonneg hω
    · rw [Set.indicator_of_notMem h]
  measure_eq t B hB := by
    have h1 : ∀ ω, ENNReal.ofReal (A.indicator (fun ω ↦ (c : ℝ) * Z t ω) ω) =
        A.indicator (fun ω ↦ (c : ℝ≥0∞) * ENNReal.ofReal (Z t ω)) ω := by
      intro ω
      by_cases h : ω ∈ A
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.ofReal_zero]
    simp only [h1]
    rw [setLIntegral_indicator (𝓕.le 0 _ hA), lintegral_const_mul' _ _ ENNReal.coe_ne_top, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (𝓕.le t _ hB), Set.inter_comm, hZ.measure_eq t _ ((𝓕.mono zero_le _ hA).inter hB)]

omit [IsProbabilityMeasure P] in
/-- The measure `Q` need not be a probability measure for the lower bound of its density process
`Z`: the restrictions of `Q` to the events `{Z_0 ≤ n}` have finite mass, and one may normalize them.
-/
private lemma ae_exists_pos_forall_le_of_forall_isProbabilityMeasure [IsFiniteMeasure P] {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsLocalDensity 𝓕 P Q Z)
    (h : ∀ (Q' : Measure Ω) (Z' : ℝ≥0 → Ω → ℝ), IsProbabilityMeasure Q' → IsLocalDensity 𝓕 P Q' Z' →
      (∀ ω, IsRightContinuous (fun t ↦ Z t ω) → IsRightContinuous fun t ↦ Z' t ω) →
        ∀ᵐ ω ∂Q', ∀ T : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ≥0, s ≤ T → δ ≤ Z' s ω) :
    ∀ᵐ ω ∂Q, ∀ T : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ≥0, s ≤ T → δ ≤ Z s ω := by
  let A : ℕ → Set Ω := fun n ↦ {ω | Z 0 ω ≤ n}
  have hA (n : ℕ) : MeasurableSet[𝓕 0] (A n) := (hZ.stronglyAdapted 0).measurable measurableSet_Iic
  have key (n : ℕ) : ∀ᵐ ω ∂Q, ω ∈ A n → ∀ T : ℝ≥0, ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ≥0, s ≤ T → δ ≤ Z s ω := by
    have hfin : Q (A n) ≠ ∞ := by
      rw [hZ.measure_eq 0 _ (hA n)]
      refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal n) (𝓕.le 0 _ (hA n))
        fun ω hω ↦ ENNReal.ofReal_le_ofReal hω)
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P _)
    rcases eq_or_ne (Q (A n)) 0 with h0 | h0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω h1 h2 using absurd h2 h1
    let c : ℝ≥0 := (Q (A n)).toNNReal⁻¹
    have hc₀ : (Q (A n)).toNNReal ≠ 0 := ENNReal.toNNReal_ne_zero.2 ⟨h0, hfin⟩
    have hc : (c : ℝ≥0∞) = (Q (A n))⁻¹ := by rw [ENNReal.coe_inv hc₀, ENNReal.coe_toNNReal hfin]
    have hcpos : 0 < (c : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (inv_ne_zero hc₀))
    have hprob : IsProbabilityMeasure ((c : ℝ≥0∞) • Q.restrict (A n)) :=
      ⟨by rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, hc, ENNReal.inv_mul_cancel h0 hfin]⟩
    have h1 := h _ _ hprob (isLocalDensity_smul_restrict hZ (hA n) c) fun ω hω ↦ by
      by_cases h2 : ω ∈ A n
      · have h3 : Continuous fun x : ℝ ↦ (c : ℝ) * x := by fun_prop
        simpa only [Set.indicator_of_mem h2] using hω.fun_continuous_comp h3
      · simpa only [Set.indicator_of_notMem h2] using IsRightContinuous.const
    rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.coe_ne_zero.2 (inv_ne_zero hc₀)), ae_restrict_iff' (𝓕.le 0 _ (hA n))] at h1
    filter_upwards [h1] with ω h2 hω T
    obtain ⟨δ, hδ, h3⟩ := h2 hω T
    refine ⟨δ / c, div_pos hδ hcpos, fun s hs ↦ ?_⟩
    have h4 := h3 s hs
    rw [Set.indicator_of_mem hω] at h4
    rwa [div_le_iff₀' hcpos]
  filter_upwards [ae_all_iff.2 key] with ω h1
  obtain ⟨n, hn⟩ := exists_nat_ge (Z 0 ω)
  exact h1 n hn

/-- [kallenberg2021], Theorem 20.9 and its proof: `Z` may vanish with positive probability for `P`,
but almost surely for `Q` it is bounded below by a positive constant on every `[0, t]`. So
`∫_0^t Z_-⁻¹ |dD|` is finite, almost surely for `Q`, for every process `D` with regular paths of
locally finite variation, almost surely for `P`. -/
theorem ae_exists_pos_le_of_isDensityProcess (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℝ} (hZ : IsDensityProcess 𝓕 P Q Z) :
    (∀ᵐ ω ∂Q, ∀ t : ℝ≥0, ∃ c : ℝ, 0 < c ∧ ∀ s ≤ t, c ≤ Z s ω ∧ c ≤ leftLimProcess Z s ω) ∧
      ∀ D : ℝ≥0 → Ω → ℝ, (∀ᵐ ω ∂P, IsCadlag fun t ↦ D t ω) → HasLocallyFiniteVariation P D → ∀ᵐ ω ∂Q, ∀ t : ℝ≥0,
        ∫⁻ s in Set.Ioc 0 t, ‖(leftLimProcess Z s ω)⁻¹‖ₑ ∂pathVariationMeasure (fun s ↦ D s ω) < ∞ := by
  have hQP : Q ≪ P := by
    intro A hA
    exact hZ.toIsLocalDensity.absolutelyContinuous_on (h𝓕.measurableSet_of_null 0 A hA) hA
  have hcadP : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Z t ω := hZ.isCadlag
  have hcadQ : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ Z t ω := hQP.ae_le hcadP
  have hboundZ : ∀ᵐ ω ∂Q, ∀ T : ℝ≥0, ∃ c : ℝ, 0 < c ∧ ∀ s ≤ T, c ≤ Z s ω :=
    ae_exists_pos_forall_le_of_forall_isProbabilityMeasure hZ.toIsLocalDensity fun _ _ _ hZ' hrc ↦
      Kallenberg.Internal.BrownianCalculus.ae_exists_pos_forall_le_of_isLocalDensity h𝓕 hZ'
        (hcadP.mono fun ω hω ↦ hrc ω hω.isRightContinuous)
  have hfirst := ae_exists_pos_le_and_leftLim_of_ae_bound hboundZ hcadQ
  refine ⟨hfirst, ?_⟩
  intro D hDcadP hDvar
  have hDcadQ : ∀ᵐ ω ∂Q, IsCadlag fun t ↦ D t ω := hQP.ae_le hDcadP
  have hDvarQ : ∀ᵐ ω ∂Q, LocallyBoundedVariationOn (fun t ↦ D t ω) Set.univ := hQP.ae_le hDvar
  filter_upwards [hfirst, hDcadQ, hDvarQ] with ω hZbound hDcad hDvarω t
  obtain ⟨c, hcpos, hc⟩ := hZbound t
  exact lintegral_inv_lt_top_of_pos_le hDvarω hDcad.isRightContinuous
    ⟨c, hcpos, fun s hs ↦ (hc s hs).2⟩

/-- The bounds of `ae_exists_pos_le_of_isDensityProcess` when `𝓕` need not be complete. The paths of
`Z` and `D` are regular for every `ω`, and `D` is adapted: an exceptional null set of `P` that
depends on the whole future could have positive measure for `Q`. So the integral in
`isLocalMartingale_sub_integral_of_isCompleteOnFiniteHorizons` exists almost surely for `Q`. -/
theorem ae_exists_pos_le_of_isDensityProcess_of_forall_isCadlag {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsDensityProcess 𝓕 P Q Z) (hZcad : ∀ ω, IsCadlag fun t ↦ Z t ω) :
    (∀ᵐ ω ∂Q, ∀ t : ℝ≥0, ∃ c : ℝ, 0 < c ∧ ∀ s ≤ t, c ≤ Z s ω ∧ c ≤ leftLimProcess Z s ω) ∧
      ∀ D : ℝ≥0 → Ω → ℝ, Adapted 𝓕 D → (∀ ω, IsCadlag fun t ↦ D t ω) → HasLocallyFiniteVariation P D → ∀ᵐ ω ∂Q, ∀ t : ℝ≥0,
        ∫⁻ s in Set.Ioc 0 t, ‖(leftLimProcess Z s ω)⁻¹‖ₑ ∂pathVariationMeasure (fun s ↦ D s ω) < ∞ := by
  have hboundZ : ∀ᵐ ω ∂Q, ∀ T : ℝ≥0, ∃ c : ℝ, 0 < c ∧ ∀ s ≤ T, c ≤ Z s ω :=
    ae_exists_pos_forall_le_of_forall_isProbabilityMeasure hZ.toIsLocalDensity fun _ _ _ hZ' hrc ↦
      Kallenberg.Internal.BrownianCalculus.ae_exists_pos_forall_le_of_isLocalDensity_of_isRightContinuous hZ'
        fun ω ↦ hrc ω (hZcad ω).isRightContinuous
  have hfirst := ae_exists_pos_le_and_leftLim_of_ae_bound hboundZ (Eventually.of_forall hZcad)
  refine ⟨hfirst, ?_⟩
  intro D hDadapt hDcad hDvar
  let E : ℕ → Set Ω := fun m ↦
    {ω | eVariationOn (fun s ↦ D s ω) (Set.Icc 0 (m : ℝ≥0)) = ∞}
  have hEmeas : ∀ m : ℕ, MeasurableSet[𝓕 (m : ℝ≥0)] (E m) := by
    intro m
    have hmeas : Measurable[𝓕 (m : ℝ≥0)]
        (fun ω ↦ eVariationOn (fun s ↦ D s ω) (Set.Icc 0 (m : ℝ≥0))) :=
      Kallenberg.Internal.StochasticCalculus.measurable_eVariationOn_Icc hDadapt
        (fun ω ↦ (hDcad ω).isRightContinuous) (m : ℝ≥0)
    exact hmeas (measurableSet_singleton ∞)
  have hEP : ∀ m : ℕ, P (E m) = 0 := by
    intro m
    have hae : ∀ᵐ ω ∂P, eVariationOn (fun s ↦ D s ω) (Set.Icc 0 (m : ℝ≥0)) ≠ ∞ :=
      hDvar.mono fun ω hω ↦ by
        simpa only [BoundedVariationOn, Set.univ_inter] using
          hω 0 (m : ℝ≥0) (Set.mem_univ _) (Set.mem_univ _)
    simpa [E] using ae_iff.mp hae
  have hEQ : ∀ m : ℕ, Q (E m) = 0 := fun m ↦
    hZ.toIsLocalDensity.absolutelyContinuous_on (hEmeas m) (hEP m)
  have hEunion : Q (⋃ m : ℕ, E m) = 0 := measure_iUnion_null hEQ
  have hnotunion : ∀ᵐ ω ∂Q, ω ∉ ⋃ m : ℕ, E m := by
    rw [ae_iff]
    have hset : {ω : Ω | ¬ ω ∉ (⋃ m : ℕ, E m)} = ⋃ m : ℕ, E m := by
      ext ω
      simp
    rw [hset, hEunion]
  filter_upwards [hfirst, hnotunion] with ω hZbound hnotunionω t
  have hvarω : LocallyBoundedVariationOn (fun s ↦ D s ω) Set.univ := by
    refine locallyBoundedVariationOn_of_forall_eVariationOn_Icc_nat fun m ↦ ?_
    intro hEq
    exact hnotunionω (Set.mem_iUnion.mpr ⟨m, hEq⟩)
  obtain ⟨c, hcpos, hc⟩ := hZbound t
  exact lintegral_inv_lt_top_of_pos_le hvarω (hDcad ω).isRightContinuous
    ⟨c, hcpos, fun s hs ↦ (hc s hs).2⟩

end ChangeOfMeasure

end Kallenberg.Internal.Semimartingales
