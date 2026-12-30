/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.CompensatedJumpIncrements
public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.Internal.LevyProcesses.IndependentIncrementSemimartingales
public import Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks
public import Kallenberg.Internal.Semimartingales.JumpPathDecomposition
public import Kallenberg.Internal.Semimartingales.DeterministicSemimartingales
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.NonnegativeOrthant

/-! # When a process with independent increments is a semi-martingale

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.SemimartingaleIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-! ### Paths of locally finite variation in `ℝᵈ` -/

section Paths

variable {d : ℕ}

/-- The jump point measure depends only on the jumps of the path. -/
private lemma jumpPointMeasure_congr {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {x y : ℝ≥0 → E}
    (h : pathJump x = pathJump y) : jumpPointMeasure x = jumpPointMeasure y :=
  congrArg (fun j : ℝ≥0 → E ↦ Measure.sum fun t : {t : ℝ≥0 // 0 < t ∧ j t ≠ 0} ↦
    Measure.dirac ((t : ℝ≥0), (⟨j t, t.2.2⟩ : JumpVector E))) h

/-- The jump point measure of a path does not change when the path is started at `0`. -/
theorem jumpPointMeasure_sub_initial {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hx : IsCadlag x) :
    jumpPointMeasure (fun t ↦ x t - x 0) = jumpPointMeasure x := by
  refine jumpPointMeasure_congr (funext fun t ↦ ?_)
  rcases eq_or_ne t 0 with rfl | ht
  · rw [pathJump_zero_eq, pathJump_zero_eq]
  · simpa only [zero_add] using pathJump_shift_sub hx 0 (pos_iff_ne_zero.2 ht)

/-- A sum of squares in `[0, ∞]` is finite if the sum is finite. -/
private lemma tsum_sq_lt_top {ι : Type*} {a : ι → ℝ≥0∞} (h : ∑' i, a i < ∞) : ∑' i, a i ^ 2 < ∞ := by
  calc ∑' i, a i ^ 2 ≤ ∑' i, a i * ∑' j, a j :=
        ENNReal.tsum_le_tsum fun i ↦ by
          rw [sq]
          exact mul_le_mul_right (ENNReal.le_tsum i) _
    _ = (∑' i, a i) * ∑' j, a j := ENNReal.tsum_mul_right
    _ < ∞ := ENNReal.mul_lt_top h h

/-- Step for [kallenberg2021], Corollary 16.10 (iii): the jumps on `[0, t]` of a right-continuous
path in `ℝᵈ` with left limits and of locally finite variation are square summable. -/
theorem tsum_enorm_pathJump_sq_lt_top {b : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hb : IsCadlag b)
    (hbv : LocallyBoundedVariationOn b Set.univ) (t : ℝ≥0) : ∑' s : Set.Iic t, ‖pathJump b (s : ℝ≥0)‖ₑ ^ 2 < ∞ := by
  simp only [enorm_sq_eq_sum_coord]
  rw [Summable.tsum_finsetSum fun i _ ↦ ENNReal.summable]
  refine ENNReal.sum_lt_top.2 fun i _ ↦ tsum_sq_lt_top ?_
  have hc : IsCadlag fun s ↦ b s i := hb.continuous_comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hv : LocallyBoundedVariationOn (fun s ↦ b s i) Set.univ :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).lipschitzWith.comp_locallyBoundedVariationOn hbv
  have h := Kallenberg.Internal.Semimartingales.summable_abs_pathJump hv hc.isRightContinuous t
  simp only [pathJump_apply_coord hb]
  have h2 := h.tsum_ofReal_lt_top
  simpa only [← Real.norm_eq_abs, ofReal_norm] using h2

end Paths

/-! ### The mass of an intensity of jumps -/

section Intensity

variable {d : ℕ}

private lemma add_sq_le_four (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 4 * a ^ 2 + 4 * b ^ 2 := by
  have h : ∀ c : ℝ≥0∞, (c + c) ^ 2 = 4 * c ^ 2 := fun c ↦ by ring
  rcases le_total a b with hab | hab
  · calc (a + b) ^ 2 ≤ (b + b) ^ 2 := by gcongr
      _ = 4 * b ^ 2 := h b
      _ ≤ _ := le_add_self
  · calc (a + b) ^ 2 ≤ (a + a) ^ 2 := by gcongr
      _ = 4 * a ^ 2 := h a
      _ ≤ _ := le_self_add

/-- Step for [kallenberg2021], Corollary 16.10 (iii): at a site `s` of mass at most `1`, the
integral of `|x|² ∧ 1` is controlled by the spread and by the square of the truncated mean of the
jump. -/
theorem lintegral_site_min_enorm_sq_one_le {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} {s : ℝ≥0}
    (hs : μ ({s} ×ˢ Set.univ) ≤ 1) :
    ∫⁻ p in {s} ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ ≤ 4 * μ.siteSpread s + 4 * ‖μ.siteMean s‖ₑ ^ 2 := by
  let κ := μ.marksOver {s}
  let c := μ.siteMean s
  let A : Set (JumpVector (EuclideanSpace ℝ (Fin d))) := {x | ‖x.val‖ ≤ 1}
  have hvm : Measurable fun x : JumpVector (EuclideanSpace ℝ (Fin d)) ↦ x.val := JumpVector.measurable_val
  have hA : MeasurableSet A := measurableSet_le hvm.norm measurable_const
  have hAc : Aᶜ = {x | 1 < ‖x.val‖} := by
    ext x
    simp [A]
  have hκ : κ A ≤ 1 := (measure_mono (Set.subset_univ A)).trans <| by
    rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable μ MeasurableSet.univ]
    exact hs
  have hf : Measurable fun x : JumpVector (EuclideanSpace ℝ (Fin d)) ↦ min (‖x.val‖ₑ ^ 2) 1 :=
    (hvm.enorm.pow_const 2).min measurable_const
  have h1 : ∫⁻ p in {s} ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ = ∫⁻ x, min (‖x.val‖ₑ ^ 2) 1 ∂κ := by
    rw [show κ = (μ.restrict ({s} ×ˢ Set.univ)).map Prod.snd from rfl, lintegral_map hf measurable_snd]
  have h2 : ∫⁻ x in A, min (‖x.val‖ₑ ^ 2) 1 ∂κ ≤ 4 * (∫⁻ x in A, ‖x.val - c‖ₑ ^ 2 ∂κ) + 4 * ‖c‖ₑ ^ 2 := by
    calc ∫⁻ x in A, min (‖x.val‖ₑ ^ 2) 1 ∂κ ≤ ∫⁻ x in A, (4 * ‖x.val - c‖ₑ ^ 2 + 4 * ‖c‖ₑ ^ 2) ∂κ := by
          refine lintegral_mono fun x ↦ (min_le_left _ _).trans ?_
          refine le_trans ?_ (add_sq_le_four _ _)
          have h : ‖x.val‖ₑ ≤ ‖x.val - c‖ₑ + ‖c‖ₑ := by simpa using enorm_add_le (x.val - c) c
          gcongr
      _ = 4 * (∫⁻ x in A, ‖x.val - c‖ₑ ^ 2 ∂κ) + 4 * ‖c‖ₑ ^ 2 * κ A := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const,
            lintegral_const_mul _ ((hvm.sub_const c).enorm.pow_const 2)]
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right' hκ)
  have h3 : ∫⁻ x in Aᶜ, min (‖x.val‖ₑ ^ 2) 1 ∂κ ≤ 4 * κ {x | 1 < ‖x.val‖} := by
    calc ∫⁻ x in Aᶜ, min (‖x.val‖ₑ ^ 2) 1 ∂κ ≤ ∫⁻ _ in Aᶜ, 1 ∂κ := lintegral_mono fun x ↦ min_le_right _ _
      _ = κ {x | 1 < ‖x.val‖} := by rw [setLIntegral_one, hAc]
      _ ≤ _ := le_mul_of_one_le_left' (by norm_num)
  rw [h1, ← lintegral_add_compl _ hA]
  calc _ ≤ (4 * (∫⁻ x in A, ‖x.val - c‖ₑ ^ 2 ∂κ) + 4 * ‖c‖ₑ ^ 2) + 4 * κ {x | 1 < ‖x.val‖} := add_le_add h2 h3
    _ = 4 * ((∫⁻ x in A, ‖x.val - c‖ₑ ^ 2 ∂κ) + κ {x | 1 < ‖x.val‖}) + 4 * ‖c‖ₑ ^ 2 := by ring
    _ ≤ 4 * ((∫⁻ x in A, ‖x.val - c‖ₑ ^ 2 ∂κ) + (1 - κ A) * ‖c‖ₑ ^ 2 + κ {x | 1 < ‖x.val‖}) + 4 * ‖c‖ₑ ^ 2 := by
      gcongr
      exact le_self_add

/-- Step for [kallenberg2021], Corollary 16.10 (iii): let `μ` be an intensity of jumps, with
countably many fixed sites and of mass at most `1` at each of them. If the truncated means of the
jumps at the fixed sites are square summable on `(0, t]`, then `∫_0^t ∫ (|x|² ∧ 1) dμ < ∞`. -/
theorem lintegral_min_enorm_sq_one_lt_top_of_tsum_siteMean {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hμ : μ.IsJumpIntensity) (hD : μ.fixedSites.Countable) (h1 : ∀ s, μ ({s} ×ˢ Set.univ) ≤ 1) {t : ℝ≥0}
    (hm : ∑' s : ↥(μ.fixedSites ∩ Set.Ioc 0 t), ‖μ.siteMean s‖ₑ ^ 2 < ∞) :
    ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ < ∞ := by
  let D := μ.fixedSites ∩ Set.Ioc 0 t
  have hDc : Countable D := (hD.mono Set.inter_subset_left).to_subtype
  have hsub : (Set.Ioc 0 t ×ˢ Set.univ : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) ⊆
      ((Set.Ioc 0 t \ μ.fixedSites) ×ˢ Set.univ) ∪ ⋃ s : D, {(s : ℝ≥0)} ×ˢ Set.univ := by
    rintro ⟨s, x⟩ ⟨hs, -⟩
    by_cases h : s ∈ μ.fixedSites
    · exact Or.inr (Set.mem_iUnion.2 ⟨⟨s, h, hs⟩, rfl, trivial⟩)
    · exact Or.inl ⟨⟨hs, h⟩, trivial⟩
  refine (lintegral_mono_set hsub).trans_lt ((lintegral_union_le _ _ _).trans_lt ?_)
  refine ENNReal.add_lt_top.2 ⟨hμ.lintegral_lt_top t, (lintegral_iUnion_le _ _).trans_lt ?_⟩
  refine (ENNReal.tsum_le_tsum fun s : D ↦ lintegral_site_min_enorm_sq_one_le (h1 s)).trans_lt ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) (hμ.tsum_lt_top t), ENNReal.mul_lt_top (by norm_num) hm⟩

end Intensity

/-! ### Semi-martingales -/

section Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {d : ℕ} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], Corollary 20.21, in the Euclidean space: a right-continuous function with left
limits is a semi-martingale iff it has locally finite variation. -/
theorem isVectorSemimartingale_deterministic_euclidean_iff (h𝓕 : 𝓕.IsCompleteFor P) {b : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hb : IsCadlag b) :
    (IsVectorSemimartingale 𝓕 P fun t _ i ↦ b t i) ↔ LocallyBoundedVariationOn b Set.univ := by
  let e := EuclideanSpace.equiv (Fin d) ℝ
  have hc : IsCadlag fun t (i : Fin d) ↦ b t i := hb.continuous_comp e.continuous
  rw [Kallenberg.Internal.Semimartingales.isVectorSemimartingale_deterministic_iff (P := P) h𝓕 (x := fun t i ↦ b t i)]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hc, ?_⟩⟩
  · exact (e.symm : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d)).lipschitzWith.comp_locallyBoundedVariationOn h.2
  · exact (e : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)).lipschitzWith.comp_locallyBoundedVariationOn h

/-- [kallenberg2021], Corollary 16.10 (ii): let `b` be a function, right-continuous with left
limits, such that `X - b` is a semi-martingale. Then `X` is a semi-martingale iff `b` has locally
finite variation. This holds for every process `X`, with independent increments or not. -/
theorem isVectorSemimartingale_iff_locallyBoundedVariationOn (h𝓕 : 𝓕.IsCompleteFor P) {b : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hb : IsCadlag b) (hXb : IsVectorSemimartingale 𝓕 P fun t ω i ↦ (X t ω - b t) i) :
    (IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i) ↔ LocallyBoundedVariationOn b Set.univ := by
  have hlin := (Kallenberg.Internal.Semimartingales.isSemimartingale_of_isLocalMartingale_and_linear (P := P) h𝓕).2.2
  rw [← isVectorSemimartingale_deterministic_euclidean_iff (P := P) h𝓕 hb]
  refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
  · convert hlin _ _ (h i) (hXb i) 1 (-1) using 3 with t ω
    simp only [PiLp.sub_apply]
    ring
  · convert hlin _ _ (hXb i) (h i) 1 1 using 3 with t ω
    simp only [PiLp.sub_apply]
    ring

/-- [kallenberg2021], Corollary 16.10 (i), with the centering made explicit: for a process `X` with
increments after `t` independent of `𝓕 t`, let `b` be the drift in the decomposition of Theorem 16.3
of `X - X_0`. Then `X - b` is a semi-martingale. -/
theorem exists_isAdditiveDecomposition_and_isVectorSemimartingale_sub (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : HasIndepFutureIncrements X 𝓕 P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    ∃ (b : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (G Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
      (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))),
      IsAdditiveDecomposition (fun t ω ↦ X t ω - X 0 ω) b G Z η P ∧
        IsVectorSemimartingale 𝓕 P fun t ω i ↦ (X t ω - b t) i := by
  obtain ⟨b, G, Z, η, M, L, hdec, hL, hXe, hM, -, hMc, hLa, hLc, hLv⟩ := exists_martingale_add_largeJumps h𝓕 hX hcadlag
  refine ⟨b, G, Z, η, hdec, fun i ↦ ?_⟩
  let π : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hM0 : ∀ ω, M 0 ω = 0 := fun ω ↦ by
    have h1 := hXe 0 ω
    have h2 : L 0 ω = 0 := by simp [hL, largeJumps]
    rw [hdec.drift_zero, h2, add_zero, add_zero] at h1
    simpa using h1
  have hMi : Martingale (fun t ω ↦ M t ω i) 𝓕 P := by
    refine ⟨fun t ↦ π.continuous.comp_stronglyMeasurable (hM.stronglyAdapted t), fun s t hst ↦ ?_⟩
    refine (π.comp_condExp_comm (μ := P) (m := 𝓕 s) (hM.integrable t)).symm.trans ?_
    filter_upwards [hM.condExp_ae_eq hst] with ω h
    exact congrArg π h
  have hN : IsLocalMartingale 𝓕 P fun t ω ↦ X 0 ω i + M t ω i := by
    refine ⟨fun t ↦ ?_, fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
    · exact (π.continuous.comp_stronglyMeasurable
        ((hX.adapted 0).stronglyMeasurable.mono (𝓕.mono zero_le))).add (hMi.stronglyAdapted t)
    · simpa [stoppedProcess_const_top, hM0] using hMi
  obtain ⟨h1, h2, h3⟩ :=
    Kallenberg.Internal.Semimartingales.isSemimartingale_of_isLocalMartingale_and_linear (P := P) h𝓕
  have h := h3 _ _
    (h1 _ hN (hMc.mono fun ω h ↦ (h.continuous_comp π.continuous).continuous_comp (continuous_const_add (X 0 ω i))))
    (h2 (fun t ω ↦ L t ω i) (fun t ↦ π.continuous.measurable.comp (hLa t))
      (hLc.mono fun ω h ↦ h.continuous_comp π.continuous) (hLv.mono fun ω h ↦ h i)) 1 1
  convert h using 3 with t ω
  change (X t ω - b t) i = _
  rw [hXe t ω]
  simp only [PiLp.sub_apply, PiLp.add_apply]
  ring

/-- [kallenberg2021], Corollary 16.10 (iii): if `X`, as in (i), is a semi-martingale, then
`∫_0^t ∫ (|x|² ∧ 1) E η(ds dx) < ∞` for every `t`, where `η` is the jump point process of `X`. Here
the fixed jumps are included without centering. -/
theorem lintegral_min_enorm_sq_one_lt_top_of_isVectorSemimartingale (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : HasIndepFutureIncrements X 𝓕 P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hsemi : IsVectorSemimartingale 𝓕 P fun t ω i ↦ X t ω i)
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hηX : ∀ᵐ ω ∂P, η ω = jumpMeasure X ω)
    (t : ℝ≥0) :
    ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂P.bind η < ∞ := by
  obtain ⟨b, G, Z, η', hdec, hXb⟩ := exists_isAdditiveDecomposition_and_isVectorSemimartingale_sub h𝓕 hX hcadlag
  have hηη' : η =ᵐ[P] η' := by
    filter_upwards [hcadlag, hηX, hdec.ae_eq_jumpMeasure] with ω h1 h2 h3
    rw [h2, h3]
    exact (jumpPointMeasure_sub_initial h1).symm
  rw [Measure.bind_congr_right hηη']
  have hbv := (isVectorSemimartingale_iff_locallyBoundedVariationOn h𝓕 hdec.isCadlag_drift hXb).1 hsemi
  have hjump := (hasIndepIncrements_of_isAdditiveDecomposition hdec).2.2.2.2
  have hη' := hdec.isExtendedPoissonProcess
  refine lintegral_min_enorm_sq_one_lt_top_of_tsum_siteMean hdec.isJumpIntensity
    (Kallenberg.Internal.PointProcesses.countable_fixedSites hη'.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure)
    (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_and_fibre_le_one_of_isExtendedPoissonProcess hη').2 ?_
  calc ∑' s : ↥((P.bind η').fixedSites ∩ Set.Ioc 0 t), ‖(P.bind η').siteMean s‖ₑ ^ 2
      = ∑' s : ↥((P.bind η').fixedSites ∩ Set.Ioc 0 t), ‖pathJump b (s : ℝ≥0)‖ₑ ^ 2 :=
        tsum_congr fun s ↦ by rw [hjump s s.2.2.1]
    _ ≤ ∑' s : Set.Iic t, ‖pathJump b (s : ℝ≥0)‖ₑ ^ 2 :=
        ENNReal.tsum_mono_subtype (fun s ↦ ‖pathJump b s‖ₑ ^ 2) fun s hs ↦ hs.2.2
    _ < ∞ := tsum_enorm_pathJump_sq_lt_top hdec.isCadlag_drift hbv t

end Semimartingales

end Kallenberg.Internal.LevyProcesses
