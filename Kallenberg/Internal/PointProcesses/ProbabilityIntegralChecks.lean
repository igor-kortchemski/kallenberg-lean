/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.PoissonIntegralDefinitions
public import Kallenberg.Internal.PointProcesses.PoissonLaw

/-! # Auxiliary results: the definition of integrals in probability

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.PoissonIntegralChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PointProcesses

variable {S : Type*} [MeasurableSpace S] [Bornology S]

/-- Check of `IsElementaryApprox`: every measurable function has an approximating sequence, which
may start with any given elementary function `g` dominated by `f`. -/
theorem exists_isElementaryApprox [LocalizedSpace S] {f g : S → ℝ} (hf : Measurable f)
    (hg : IsElementaryAbsLE f g) : ∃ u, IsElementaryApprox f u ∧ u 0 = g := by
  let v : ℕ → S → ℝ := fun n ↦
    (LocalizedSpace.seq S n ∩ {s | |f s| ≤ (n : ℝ)}).indicator f
  let u : ℕ → S → ℝ := fun n ↦ if n = 0 then g else v n
  have hfa : Measurable (fun s ↦ |f s|) := by
    simpa only [Real.norm_eq_abs] using hf.norm
  have hv (n : ℕ) : IsElementaryAbsLE f (v n) := by
    refine ⟨(hf.indicator ((LocalizedSpace.measurableSet_seq n).inter
      (measurableSet_le hfa measurable_const))), ⟨n, fun s ↦ ?_⟩, ?_, fun s ↦ ?_⟩
    · by_cases hs : s ∈ LocalizedSpace.seq S n ∩ {s | |f s| ≤ (n : ℝ)}
      · simp only [v, Set.indicator_of_mem hs]
        exact hs.2
      · simp [v, Set.indicator_of_notMem hs]
    · apply (LocalizedSpace.isBounded_seq n).subset
      intro s hs
      by_contra hsn
      have : v n s = 0 := Set.indicator_of_notMem (fun h ↦ hsn h.1) f
      exact hs this
    · by_cases hs : s ∈ LocalizedSpace.seq S n ∩ {s | |f s| ≤ (n : ℝ)}
      · simp [v, Set.indicator_of_mem hs]
      · simp [v, Set.indicator_of_notMem hs]
  refine ⟨u, ⟨fun n ↦ ?_, fun s ↦ ?_⟩, rfl⟩
  · by_cases hn : n = 0
    · simpa [u, hn] using hg
    · simpa [u, hn] using hv n
  ·
    have hs : s ∈ ⋃ n, LocalizedSpace.seq S n := by
      rw [LocalizedSpace.iUnion_seq]
      exact Set.mem_univ s
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hs
    obtain ⟨m, hm⟩ := exists_nat_ge |f s|
    let N := max (max n m) 1
    have heq : ∀ᶠ k in atTop, u k s = f s := by
      filter_upwards [eventually_ge_atTop N] with k hk
      have hk0 : k ≠ 0 := by omega
      have hnk : n ≤ k := le_trans (le_trans (le_max_left n m) (le_max_left _ 1)) hk
      have hmk : m ≤ k := le_trans (le_trans (le_max_right n m) (le_max_left _ 1)) hk
      have hmem : s ∈ LocalizedSpace.seq S k ∩ {s | |f s| ≤ (k : ℝ)} :=
        ⟨LocalizedSpace.monotone_seq hnk hn,
          hm.trans (Nat.cast_le.mpr hmk)⟩
      simp [u, v, hk0, Set.indicator_of_mem hmem]
    have heq' : (fun k ↦ u k s) =ᶠ[atTop] (fun _ ↦ f s) := heq
    exact tendsto_const_nhds.congr' heq'.symm

/-- Check of `IsElementaryAbsLE`: the zero function is elementary and dominated by every function.
-/
theorem isElementaryAbsLE_zero (f : S → ℝ) : IsElementaryAbsLE f 0 := by
  refine ⟨measurable_const, ⟨0, fun s ↦ by simp⟩, ?_, fun s ↦ by simp⟩
  simp [Function.support]

/-- An elementary function is integrable with respect to every boundedly finite measure. -/
lemma integrable_of_isElementaryAbsLE {μ : Measure S} (hμ : μ.IsBoundedlyFinite)
    {f g : S → ℝ} (hg : IsElementaryAbsLE f g) : Integrable g μ := by
  obtain ⟨C, hC⟩ := hg.exists_abs_le
  rw [← integrableOn_iff_integrable_of_support_subset (Set.Subset.refl (Function.support g))]
  exact IntegrableOn.of_bound
    (hμ.measure_lt_top_of_isBounded hg.isBounded_support)
    hg.measurable.aestronglyMeasurable.restrict C
    (Eventually.of_forall fun s ↦ by simpa only [Real.norm_eq_abs] using hC s)

/-- Check of `elementaryIntegral`: for random measures that are almost surely boundedly finite, the
elementary integrals are random variables, and both integrals are almost surely those of integrable
functions. -/
theorem aemeasurable_elementaryIntegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ ζ : Ω → Measure S} {f : S → ℝ} (hξ : Measurable ξ) (hζ : Measurable ζ)
    (hξb : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite) (hζb : ∀ᵐ ω ∂P, (ζ ω).IsBoundedlyFinite)
    {g : S → ℝ} (hg : IsElementaryAbsLE f g) :
    AEMeasurable (elementaryIntegral ξ ζ g) P ∧
      ∀ᵐ ω ∂P, Integrable g (ξ ω) ∧ Integrable g (ζ ω) := by
  have hInt : ∀ᵐ ω ∂P, Integrable g (ξ ω) ∧ Integrable g (ζ ω) := by
    filter_upwards [hξb, hζb] with ω hξω hζω
    exact ⟨integrable_of_isElementaryAbsLE hξω hg, integrable_of_isElementaryAbsLE hζω hg⟩
  refine ⟨?_, hInt⟩
  have hξint : AEMeasurable (fun ω ↦ ∫ s, g s ∂ξ ω) P := by
    let F : Measure S → ℝ := fun μ ↦
      (∫⁻ s, ENNReal.ofReal (g s) ∂μ).toReal - (∫⁻ s, ENNReal.ofReal (-g s) ∂μ).toReal
    have hF : Measurable F := by
      exact ENNReal.measurable_toReal.comp
        (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg.measurable)) |>.sub
        (ENNReal.measurable_toReal.comp (Measure.measurable_lintegral
          (ENNReal.measurable_ofReal.comp hg.measurable.neg)))
    apply (hF.comp hξ).aemeasurable.congr
    filter_upwards [hξb] with ω hω
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (integrable_of_isElementaryAbsLE hω hg)).symm
  have hζint : AEMeasurable (fun ω ↦ ∫ s, g s ∂ζ ω) P := by
    let F : Measure S → ℝ := fun μ ↦
      (∫⁻ s, ENNReal.ofReal (g s) ∂μ).toReal - (∫⁻ s, ENNReal.ofReal (-g s) ∂μ).toReal
    have hF : Measurable F := by
      exact ENNReal.measurable_toReal.comp
        (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hg.measurable)) |>.sub
        (ENNReal.measurable_toReal.comp (Measure.measurable_lintegral
          (ENNReal.measurable_ofReal.comp hg.measurable.neg)))
    apply (hF.comp hζ).aemeasurable.congr
    filter_upwards [hζb] with ω hω
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (integrable_of_isElementaryAbsLE hω hg)).symm
  exact hξint.sub hζint

/-- Check of `HasIntegralInProbability`: the integral is unique up to a null set. -/
theorem ae_eq_of_hasIntegralInProbability [LocalizedSpace S] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ ζ : Ω → Measure S} {f : S → ℝ} {Z Z' : Ω → ℝ}
    (hZ : HasIntegralInProbability ξ ζ f Z P) (hZ' : HasIntegralInProbability ξ ζ f Z' P) :
    Z =ᵐ[P] Z' := by
  obtain ⟨u, hu, -⟩ := exists_isElementaryApprox hZ.measurable_integrand (isElementaryAbsLE_zero f)
  exact tendstoInMeasure_ae_unique (hZ.tendstoInMeasure u hu) (hZ'.tendstoInMeasure u hu)

private lemma isElementaryApprox_alternate {f : S → ℝ} {u v : ℕ → S → ℝ}
    (hu : IsElementaryApprox f u) (hv : IsElementaryApprox f v) :
    IsElementaryApprox f (fun n ↦ if n % 2 = 0 then u (n / 2) else v (n / 2)) := by
  refine ⟨fun n ↦ ?_, fun s ↦ ?_⟩
  · split_ifs
    · exact hu.isElementaryAbsLE _
    · exact hv.isElementaryAbsLE _
  · refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨Nu, hNu⟩ := Metric.tendsto_atTop.1 (hu.tendsto s) ε hε
    obtain ⟨Nv, hNv⟩ := Metric.tendsto_atTop.1 (hv.tendsto s) ε hε
    refine ⟨2 * max Nu Nv, fun n hn ↦ ?_⟩
    by_cases hn2 : n % 2 = 0
    · simp only [hn2, ↓reduceIte]
      exact hNu (n / 2) (by omega)
    · simp only [hn2, ↓reduceIte]
      exact hNv (n / 2) (by omega)

/-- Check of `ExistsIntegralInProbability`: it is enough that the elementary integrals converge in
probability along each approximating sequence. The limit is then automatically independent of the
sequence. -/
theorem existsIntegralInProbability_iff_forall_exists [LocalizedSpace S] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ξ ζ : Ω → Measure S}
    {f : S → ℝ} (hξ : Measurable ξ) (hζ : Measurable ζ)
    (hξb : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite) (hζb : ∀ᵐ ω ∂P, (ζ ω).IsBoundedlyFinite)
    (hf : Measurable f) :
    ExistsIntegralInProbability ξ ζ f P ↔ ∀ u : ℕ → S → ℝ, IsElementaryApprox f u →
      ∃ Z : Ω → ℝ, TendstoInMeasure P (fun n ↦ elementaryIntegral ξ ζ (u n)) atTop Z := by
  constructor
  · rintro ⟨Z, hZ⟩ u hu
    exact ⟨Z, hZ.tendstoInMeasure u hu⟩
  · intro h
    obtain ⟨u, hu, -⟩ := exists_isElementaryApprox hf (isElementaryAbsLE_zero f)
    obtain ⟨Z, hZ⟩ := h u hu
    refine ⟨Z, ⟨hf, hZ.aemeasurable (fun n ↦
      (aemeasurable_elementaryIntegral hξ hζ hξb hζb (hu.isElementaryAbsLE n)).1), fun v hv ↦ ?_⟩⟩
    obtain ⟨Zv, hZv⟩ := h v hv
    let w : ℕ → S → ℝ := fun n ↦ if n % 2 = 0 then u (n / 2) else v (n / 2)
    have hw : IsElementaryApprox f w := isElementaryApprox_alternate hu hv
    obtain ⟨W, hW⟩ := h w hw
    have hw_even (n : ℕ) : w (2 * n) = u n := by simp [w]
    have hw_odd (n : ℕ) : w (2 * n + 1) = v n := by
      simp only [w]
      rw [ite_eq_right (by omega : ¬(2 * n + 1) % 2 = 0),
        show (2 * n + 1) / 2 = n by omega]
    have hdouble : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have hdoubleSucc : Tendsto (fun n : ℕ ↦ 2 * n + 1) atTop atTop :=
      tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩
    have hWeven := hW.comp hdouble
    have hWodd := hW.comp hdoubleSucc
    change TendstoInMeasure P (fun n ↦ elementaryIntegral ξ ζ (w (2 * n))) atTop W at hWeven
    change TendstoInMeasure P (fun n ↦ elementaryIntegral ξ ζ (w (2 * n + 1))) atTop W at hWodd
    simp_rw [hw_even] at hWeven
    simp_rw [hw_odd] at hWodd
    have hZW : Z =ᵐ[P] W := tendstoInMeasure_ae_unique hZ hWeven
    have hZvW : Zv =ᵐ[P] W := tendstoInMeasure_ae_unique hZv hWodd
    exact hZv.congr_right (hZvW.trans hZW.symm)

private lemma tendsto_integral_of_isElementaryApprox {μ : Measure S} (hμ : μ.IsBoundedlyFinite)
    {f : S → ℝ} (hf : IsElementaryAbsLE f f) {u : ℕ → S → ℝ}
    (hu : IsElementaryApprox f u) :
    Tendsto (fun n ↦ ∫ s, u n s ∂μ) atTop (𝓝 (∫ s, f s ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun s ↦ |f s|)
  · exact fun n ↦ (hu.isElementaryAbsLE n).measurable.aestronglyMeasurable
  · simpa only [Real.norm_eq_abs] using (integrable_of_isElementaryAbsLE hμ hf).norm
  · exact fun n ↦ Eventually.of_forall fun s ↦ by
      simpa only [Real.norm_eq_abs] using (hu.isElementaryAbsLE n).abs_le_abs s
  · exact Eventually.of_forall hu.tendsto

/-- Check of `HasIntegralInProbability`: if `f` is itself bounded with bounded support, then the
integral `(ξ - ζ) f` exists and is the elementary one. -/
theorem hasIntegralInProbability_elementaryIntegral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ ζ : Ω → Measure S} {f : S → ℝ}
    (hξ : Measurable ξ) (hζ : Measurable ζ) (hξb : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite)
    (hζb : ∀ᵐ ω ∂P, (ζ ω).IsBoundedlyFinite) (hf : IsElementaryAbsLE f f) :
    HasIntegralInProbability ξ ζ f (elementaryIntegral ξ ζ f) P := by
  refine ⟨hf.measurable, (aemeasurable_elementaryIntegral hξ hζ hξb hζb hf).1, fun u hu ↦ ?_⟩
  apply tendstoInMeasure_of_tendsto_ae (fun n ↦
    (aemeasurable_elementaryIntegral hξ hζ hξb hζb (hu.isElementaryAbsLE n)).1.aestronglyMeasurable)
  filter_upwards [hξb, hζb] with ω hξω hζω
  exact (tendsto_integral_of_isElementaryApprox hξω hf hu).sub
    (tendsto_integral_of_isElementaryApprox hζω hf hu)

/-- Check of `elementaryIntegralLaws`: tightness says that the elementary integrals of all
elementary functions dominated by `f` are bounded in probability, uniformly. -/
theorem isTightMeasureSet_elementaryIntegralLaws_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ ζ : Ω → Measure S} {f : S → ℝ} (hξ : Measurable ξ) (hζ : Measurable ζ)
    (hξb : ∀ᵐ ω ∂P, (ξ ω).IsBoundedlyFinite) (hζb : ∀ᵐ ω ∂P, (ζ ω).IsBoundedlyFinite) :
    IsTightMeasureSet (elementaryIntegralLaws ξ ζ f P) ↔ ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ,
      ∀ g : S → ℝ, IsElementaryAbsLE f g → P {ω | M < |elementaryIntegral ξ ζ g ω|} ≤ ε := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  constructor
  · intro h ε hε
    obtain ⟨K, hK, htail⟩ := h ε hε
    obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨M, fun g hg ↦ ?_⟩
    calc
      P {ω | M < |elementaryIntegral ξ ζ g ω|} ≤
          P (elementaryIntegral ξ ζ g ⁻¹' Kᶜ) := by
        apply measure_mono
        intro ω hω hKω
        have hle := hM hKω
        simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hle
        exact (not_le_of_gt hω) hle
      _ = (P.map (elementaryIntegral ξ ζ g)) Kᶜ :=
        (Measure.map_apply_of_aemeasurable
          (aemeasurable_elementaryIntegral hξ hζ hξb hζb hg).1
          hK.isClosed.measurableSet.compl).symm
      _ ≤ ε := htail _ ⟨g, hg, rfl⟩
  · intro h ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine ⟨Metric.closedBall 0 M, isCompact_closedBall _ _, ?_⟩
    rintro ρ ⟨g, hg, rfl⟩
    rw [Measure.map_apply_of_aemeasurable
      (aemeasurable_elementaryIntegral hξ hζ hξb hζb hg).1
      (isCompact_closedBall (0 : ℝ) M).isClosed.measurableSet.compl]
    rw [show elementaryIntegral ξ ζ g ⁻¹' (Metric.closedBall 0 M)ᶜ =
      {ω | M < |elementaryIntegral ξ ζ g ω|} by
        ext ω
        simp [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]]
    exact hM g hg

/-- Check of `HasIntegralInProbability` for `μ = 0`: the integrals `ξ f` and `(ξ - ξ') f` of every
measurable function exist and are zero. -/
theorem hasIntegralInProbability_of_intensity_zero [LocalizedSpace S] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → Measure S} {f : S → ℝ}
    {ξ' : Ω → Measure S} (hξ : IsPoissonProcess ξ 0 P) (hξ' : IsPoissonProcess ξ' 0 P)
    (hf : Measurable f) :
    HasIntegralInProbability ξ (fun _ ↦ 0) f 0 P ∧
      HasIntegralInProbability ξ ξ' f 0 P := by
  have hξ0 := ae_eq_zero_of_isPoissonProcess_zero hξ
  have hξ'0 := ae_eq_zero_of_isPoissonProcess_zero hξ'
  have hconst : TendstoInMeasure P (fun _ : ℕ ↦ (0 : Ω → ℝ)) atTop 0 := by
    intro ε hε
    simp [hε.ne']
  constructor
  · refine ⟨hf, aemeasurable_const, fun u hu ↦ ?_⟩
    apply hconst.congr_left
    intro n
    filter_upwards [hξ0] with ω hω
    simp [elementaryIntegral, hω]
  · refine ⟨hf, aemeasurable_const, fun u hu ↦ ?_⟩
    apply hconst.congr_left
    intro n
    filter_upwards [hξ0, hξ'0] with ω hω hω'
    simp [elementaryIntegral, hω, hω']

omit [Bornology S] in
private lemma ae_const_of_isPoissonProcess_dirac {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → Measure S} {c : ℝ≥0} {s : S}
    (hξ : IsPoissonProcess ξ (c • Measure.dirac s) P) {g : S → ℝ} (hg : Measurable g) :
    ∀ᵐ ω ∂P, g =ᵐ[ξ ω] fun _ ↦ g s := by
  let B := {x | g x ≠ g s}
  have hB : MeasurableSet B := by
    change MeasurableSet {x | g x ≠ g s}
    exact MeasurableSet.compl (measurableSet_eq_fun hg measurable_const)
  have hsB : s ∉ B := by simp [B]
  have hμB : (c • Measure.dirac s) B = 0 := by
    rw [Measure.smul_apply, Measure.dirac_apply' _ hB, Set.indicator_of_notMem hsB]
    simp
  filter_upwards [Kallenberg.Internal.JumpProcess.ae_apply_eq_zero_of_isPoissonProcess hξ hB hμB] with ω hω
  exact ae_iff.2 hω

omit [Bornology S] in
private lemma integral_eq_mul_real_univ_of_isPoissonProcess_dirac {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → Measure S} {c : ℝ≥0} {s : S}
    (hξ : IsPoissonProcess ξ (c • Measure.dirac s) P) {g : S → ℝ} (hg : Measurable g) :
    ∀ᵐ ω ∂P, (∫ x, g x ∂ξ ω) = g s * (ξ ω).real Set.univ := by
  filter_upwards [ae_const_of_isPoissonProcess_dirac hξ hg] with ω hω
  rw [integral_congr_ae hω, integral_const]
  simp [smul_eq_mul, mul_comm]

/-- Check of `HasIntegralInProbability` for one atom, `μ = c δ_s`: the three integrals of every
measurable function exist. They are `f(s) N`, `f(s) (N - N')` and `f(s) (N - c)`, where `N` and `N'`
are the total masses of `ξ` and `ξ'`. -/
theorem hasIntegralInProbability_of_intensity_dirac [LocalizedSpace S] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → Measure S} {f : S → ℝ}
    {ξ' : Ω → Measure S} {c : ℝ≥0} {s : S}
    (hξ : IsPoissonProcess ξ (c • Measure.dirac s) P)
    (hξ' : IsPoissonProcess ξ' (c • Measure.dirac s) P) (hf : Measurable f) :
    HasIntegralInProbability ξ (fun _ ↦ 0) f (fun ω ↦ f s * (ξ ω).real Set.univ) P ∧
      HasIntegralInProbability ξ ξ' f
        (fun ω ↦ f s * ((ξ ω).real Set.univ - (ξ' ω).real Set.univ)) P ∧
      HasIntegralInProbability ξ (fun _ ↦ c • Measure.dirac s) f
        (fun ω ↦ f s * ((ξ ω).real Set.univ - c)) P := by
  let intensityDirac_isProbabilityMeasure : IsProbabilityMeasure P :=
    (hξ.hasLaw_apply ∅ MeasurableSet.empty (by simp)).isProbabilityMeasure
  have hN : Measurable (fun ω ↦ (ξ ω).real Set.univ) :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe MeasurableSet.univ).comp hξ.measurable)
  have hN' : Measurable (fun ω ↦ (ξ' ω).real Set.univ) :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe MeasurableSet.univ).comp hξ'.measurable)
  refine ⟨⟨hf, measurable_const.mul hN |>.aemeasurable, fun u hu ↦ ?_⟩,
    ⟨hf, measurable_const.mul (hN.sub hN') |>.aemeasurable, fun u hu ↦ ?_⟩,
    ⟨hf, measurable_const.mul (hN.sub measurable_const) |>.aemeasurable, fun u hu ↦ ?_⟩⟩
  · have hAEM (n : ℕ) : AEMeasurable (elementaryIntegral ξ (fun _ ↦ 0) (u n)) P := by
      apply ((measurable_const (a := u n s)).mul hN).aemeasurable.congr
      filter_upwards [integral_eq_mul_real_univ_of_isPoissonProcess_dirac hξ
        (hu.isElementaryAbsLE n).measurable] with ω hω
      simp [elementaryIntegral, hω]
    apply tendstoInMeasure_of_tendsto_ae (fun n ↦ (hAEM n).aestronglyMeasurable)
    filter_upwards [ae_all_iff.2 fun n ↦
      integral_eq_mul_real_univ_of_isPoissonProcess_dirac hξ
        (hu.isElementaryAbsLE n).measurable] with ω hω
    convert (hu.tendsto s).mul_const ((ξ ω).real Set.univ) using 1
    funext n
    simp [elementaryIntegral, hω n]
  · have hAEM (n : ℕ) : AEMeasurable (elementaryIntegral ξ ξ' (u n)) P := by
      apply ((measurable_const (a := u n s)).mul (hN.sub hN')).aemeasurable.congr
      filter_upwards [integral_eq_mul_real_univ_of_isPoissonProcess_dirac hξ
        (hu.isElementaryAbsLE n).measurable,
        integral_eq_mul_real_univ_of_isPoissonProcess_dirac hξ'
          (hu.isElementaryAbsLE n).measurable] with ω hω hω'
      simp only [elementaryIntegral, hω, hω', Pi.mul_apply, Pi.sub_apply]
      ring
    apply tendstoInMeasure_of_tendsto_ae (fun n ↦ (hAEM n).aestronglyMeasurable)
    filter_upwards [ae_all_iff.2 fun n ↦
      integral_eq_mul_real_univ_of_isPoissonProcess_dirac hξ
        (hu.isElementaryAbsLE n).measurable,
      ae_all_iff.2 fun n ↦ integral_eq_mul_real_univ_of_isPoissonProcess_dirac hξ'
        (hu.isElementaryAbsLE n).measurable] with ω hω hω'
    convert (hu.tendsto s).mul_const ((ξ ω).real Set.univ - (ξ' ω).real Set.univ) using 1
    funext n
    simp only [elementaryIntegral, hω n, hω' n]
    ring
  · have hdet (n : ℕ) : (∫ x, u n x ∂(c • Measure.dirac s)) = (c : ℝ) * u n s := by
      rw [integral_smul_nnreal_measure,
        integral_dirac' _ _ (hu.isElementaryAbsLE n).measurable.stronglyMeasurable]
      rfl
    have hAEM (n : ℕ) : AEMeasurable (elementaryIntegral ξ (fun _ ↦ c • Measure.dirac s) (u n)) P := by
      apply ((measurable_const (a := u n s)).mul
        (hN.sub (measurable_const (a := (c : ℝ))))).aemeasurable.congr
      filter_upwards [integral_eq_mul_real_univ_of_isPoissonProcess_dirac hξ
        (hu.isElementaryAbsLE n).measurable] with ω hω
      simp only [elementaryIntegral, hω, hdet, Pi.mul_apply, Pi.sub_apply]
      ring
    apply tendstoInMeasure_of_tendsto_ae (fun n ↦ (hAEM n).aestronglyMeasurable)
    filter_upwards [ae_all_iff.2 fun n ↦
      integral_eq_mul_real_univ_of_isPoissonProcess_dirac hξ
        (hu.isElementaryAbsLE n).measurable] with ω hω
    convert (hu.tendsto s).mul_const ((ξ ω).real Set.univ - (c : ℝ)) using 1
    funext n
    simp only [elementaryIntegral, hω n, hdet]
    ring

end Kallenberg.Internal.PointProcesses
