/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.StandardExtension
public import Kallenberg.LimitTheorems.Series
public import Kallenberg.Internal.Martingale.Inequalities
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.BridgePaths

/-! # Auxiliary results: uniform convergence of the series of centered jumps at uniform times

For deterministic jumps `b_j`, the partial sums `Y^n_t` divided by `1 - t` form a martingale in
`t ∈ [0, 1/2]`, for every `n`. The maximum over `n` of their absolute values is a submartingale in
`t`, so Doob's inequality in `L²`, first in `t` and then in `n`, gives one square-integrable bound
for all `n` and all `t ≤ 1/2`. The times `1 - τ_j` give the bound for `t ≥ 1/2`. Applied to the
tails of the series, it shows that the partial sums are almost surely uniformly Cauchy. For the
converse, the series at the time `1/2` has independent symmetric terms `± b_j / 2`. Random jumps are
reduced to deterministic ones by independence. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

section Doob

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι] [Countable ι] {𝓕 : Filtration ι m}

/-- Doob's inequality in `L²` for a nonnegative submartingale indexed by a countable set. -/
theorem lintegral_iSup_enorm_sq_le_of_submartingale {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P)
    (h0 : ∀ s ω, 0 ≤ X s ω) (t : ι) :
    ∫⁻ ω, (⨆ s ≤ t, ‖X s ω‖ₑ) ^ 2 ∂P ≤ 4 * ∫⁻ ω, ‖X t ω‖ₑ ^ 2 ∂P := by
  have hconj : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hXm (s : ι) : Measurable (X s) := (hX.stronglyMeasurable s).measurable.mono (𝓕.le s) le_rfl
  have hS : Measurable fun ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ :=
    Measurable.iSup fun s ↦ Measurable.iSup_Prop _ (hXm s).enorm
  have h := Internal.Martingale.lintegral_rpow_le_of_forall_mul_measure_le (P := P) hconj hS (hXm t).enorm
    fun c ↦ by
      have hset : {ω | (c : ℝ≥0∞) ≤ ⨆ s ≤ t, ‖X s ω‖ₑ} =
          {ω | ((c : ℝ) : EReal) ≤ ⨆ s ≤ t, ((X s ω : ℝ) : EReal)} := by
        ext ω
        have he (s : ι) : ((X s ω : ℝ) : EReal) = ((‖X s ω‖ₑ : ℝ≥0∞) : EReal) := by
          rw [Real.enorm_eq_ofReal (h0 s ω), EReal.coe_ennreal_ofReal, max_eq_left (h0 s ω)]
        have hs : (⨆ s ≤ t, ((X s ω : ℝ) : EReal)) = ((⨆ s ≤ t, ‖X s ω‖ₑ : ℝ≥0∞) : EReal) := by
          apply le_antisymm
          · refine iSup₂_le fun s hs ↦ ?_
            rw [he]
            exact EReal.coe_ennreal_le_coe_ennreal_iff.2 (le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ‖X s ω‖ₑ) s hs)
          · have hb : (0 : EReal) ≤ ⨆ s ≤ t, ((X s ω : ℝ) : EReal) :=
              (EReal.coe_nonneg.2 (h0 t ω)).trans
                (le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ((X s ω : ℝ) : EReal)) t le_rfl)
            rw [← EReal.coe_toENNReal hb]
            refine EReal.coe_ennreal_le_coe_ennreal_iff.2 (iSup₂_le fun s hs ↦ ?_)
            rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal hb, ← he]
            exact le_iSup₂ (f := fun s (_ : s ≤ t) ↦ ((X s ω : ℝ) : EReal)) s hs
        have hc : ((c : ℝ) : EReal) = ((c : ℝ≥0∞) : EReal) := rfl
        simp only [Set.mem_ofPred_eq]
        rw [hs, hc, EReal.coe_ennreal_le_coe_ennreal_iff]
      have h := ENNReal.ofReal_le_ofReal (Internal.Martingale.mul_measureReal_iSup_ge_le hX c t).1
      rw [hset]
      rw [ENNReal.ofReal_mul c.coe_nonneg, ofReal_measureReal, ENNReal.ofReal_coe_nnreal] at h
      refine h.trans (le_of_eq ?_)
      rw [ofReal_integral_eq_lintegral_ofReal (hX.integrable t).integrableOn
        (Eventually.of_forall fun ω ↦ h0 t ω)]
      exact lintegral_congr fun ω ↦ (Real.enorm_eq_ofReal (h0 t ω)).symm
  have h2 := ENNReal.rpow_le_rpow h (zero_le_two (α := ℝ))
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at h2
  norm_num at h2
  exact h2

end Doob

section OneTime

/-- The function `u ↦ 1 - 1 {u > t} / (1 - t)` on `[0, 1]`: for a uniform time it is a martingale in
`t < 1`, equal to `(1 {u ≤ t} - t) / (1 - t)`. -/
private noncomputable def jumpKernel (t u : I) : ℝ := 1 - (Set.Ioi t).indicator (fun _ ↦ (1 - (t : ℝ))⁻¹) u

private lemma measurable_jumpKernel (t : I) : Measurable (jumpKernel t) :=
  measurable_const.sub (measurable_const.indicator measurableSet_Ioi)

private lemma jumpKernel_of_le {t u : I} (h : u ≤ t) : jumpKernel t u = 1 := by
  simp [jumpKernel, h]

private lemma jumpKernel_of_lt {t u : I} (h : t < u) : jumpKernel t u = 1 - (1 - (t : ℝ))⁻¹ := by
  simp [jumpKernel, h]

private lemma one_sub_mul_jumpKernel {t : I} (ht : t < 1) (u : I) :
    (1 - (t : ℝ)) * jumpKernel t u = (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) u - t := by
  have h : (1 - (t : ℝ)) ≠ 0 := (sub_pos.2 (by exact_mod_cast ht : (t : ℝ) < 1)).ne'
  rcases le_or_gt u t with hu | hu
  · simp [jumpKernel_of_le hu, hu]
  · rw [jumpKernel_of_lt hu, Set.indicator_of_notMem (by simpa using hu)]
    field_simp
    ring

private lemma abs_jumpKernel_le (t u : I) : |jumpKernel t u| ≤ 1 + (1 - (t : ℝ))⁻¹ := by
  have h : 0 ≤ (1 - (t : ℝ))⁻¹ := inv_nonneg.2 (sub_nonneg.2 t.2.2)
  rcases le_or_gt u t with hu | hu
  · rw [jumpKernel_of_le hu, abs_one]; linarith
  · rw [jumpKernel_of_lt hu]
    exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma integral_jumpKernel {t : I} (ht : t < 1) : ∫ u, jumpKernel t u = 0 := by
  have h : 0 < 1 - (t : ℝ) := sub_pos.2 (by exact_mod_cast ht : (t : ℝ) < 1)
  unfold jumpKernel
  rw [integral_sub (integrable_const _) ((integrable_const _).indicator measurableSet_Ioi),
    integral_indicator measurableSet_Ioi, setIntegral_const, measureReal_def, unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal h.le]
  simp [h.ne']

/-- The information on `u` at time `s`: `u` itself if `u ≤ s`, and `1` otherwise. -/
private noncomputable def timeCut (s u : I) : I := if u ≤ s then u else 1

private lemma measurable_timeCut (s : I) : Measurable (timeCut s) :=
  Measurable.ite measurableSet_Iic measurable_id measurable_const

private lemma timeCut_timeCut {s t : I} (h : s ≤ t) (u : I) : timeCut s (timeCut t u) = timeCut s u := by
  by_cases hu : u ≤ t
  · rw [show timeCut t u = u from ite_eq_left hu]
  · have h1 : timeCut t u = 1 := ite_eq_right hu
    have h2 : timeCut s u = 1 := ite_eq_right fun h3 ↦ hu (h3.trans h)
    rw [h1, h2]
    exact ite_self _

private lemma jumpKernel_timeCut {s : I} (hs : s < 1) (u : I) : jumpKernel s (timeCut s u) = jumpKernel s u := by
  unfold timeCut
  split_ifs with h
  · rfl
  · rw [jumpKernel_of_lt hs, jumpKernel_of_lt (not_le.1 h)]

end OneTime

section Mart

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {τ : ℕ → Ω → I}

/-- The σ-fields generated by the times `τ_j`, seen up to the time `s`. -/
private noncomputable def jumpFiltration (hτ : ∀ j, Measurable (τ j)) : Filtration I m where
  seq s := ⨆ j, MeasurableSpace.comap (fun ω ↦ timeCut s (τ j ω)) inferInstance
  mono' s t hst := iSup_mono fun j ↦ by
    have h : (fun ω ↦ timeCut s (τ j ω)) = timeCut s ∘ fun ω ↦ timeCut t (τ j ω) := by
      funext ω; exact (timeCut_timeCut hst _).symm
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_timeCut s).comap_le
  le' s := iSup_le fun j ↦ ((measurable_timeCut s).comp (hτ j)).comap_le

private lemma integrable_jumpKernel [IsProbabilityMeasure P] (hτ : IsUniformFamily τ P) (j : ℕ) (t : I) :
    Integrable (fun ω ↦ jumpKernel t (τ j ω)) P :=
  Integrable.of_bound ((measurable_jumpKernel t).comp (hτ.measurable j)).aestronglyMeasurable _
    (Eventually.of_forall fun _ ↦ abs_jumpKernel_le t _)

private lemma integral_jumpKernel_comp (hτ : IsUniformFamily τ P) (j : ℕ) {t : I} (ht : t < 1) :
    ∫ ω, jumpKernel t (τ j ω) ∂P = 0 := by
  rw [← integral_jumpKernel ht]
  exact (hτ.hasLaw j).integral_comp (measurable_jumpKernel t).aestronglyMeasurable

private lemma condExp_jumpKernel [IsProbabilityMeasure P] (hτ : IsUniformFamily τ P) (j : ℕ) {s t : I} (hst : s ≤ t)
    (ht : t < 1) : P[fun ω ↦ jumpKernel t (τ j ω) | jumpFiltration hτ.measurable s] =ᵐ[P]
      fun ω ↦ jumpKernel s (τ j ω) := by
  have hs : s < 1 := hst.trans_lt ht
  set 𝓗 : MeasurableSpace Ω := MeasurableSpace.comap (fun ω ↦ timeCut s (τ j ω)) inferInstance with h𝓗
  set 𝓐 : MeasurableSpace Ω := MeasurableSpace.comap (τ j) inferInstance with h𝓐
  set 𝓑 : MeasurableSpace Ω := ⨆ i ∈ ({j}ᶜ : Set ℕ), MeasurableSpace.comap (fun ω ↦ timeCut s (τ i ω)) inferInstance
    with h𝓑
  have hcut (i : ℕ) : MeasurableSpace.comap (fun ω ↦ timeCut s (τ i ω)) inferInstance ≤
      MeasurableSpace.comap (τ i) inferInstance := by
    have h : (fun ω ↦ timeCut s (τ i ω)) = timeCut s ∘ τ i := rfl
    rw [h, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_timeCut s).comap_le
  have h𝓐m : 𝓐 ≤ m := (hτ.measurable j).comap_le
  have h𝓑m : 𝓑 ≤ m := iSup₂_le fun i _ ↦ (hcut i).trans (hτ.measurable i).comap_le
  have hind : Indep 𝓐 𝓑 P := by
    have h := indep_iSup_of_disjoint (fun i ↦ (hτ.measurable i).comap_le) hτ.iIndepFun
      (S := {j}) (T := {j}ᶜ) disjoint_compl_right
    simp only [Set.mem_singleton_iff, iSup_iSup_eq_left] at h
    exact indep_of_indep_of_le_right h (iSup₂_mono fun i _ ↦ hcut i)
  have hsup : (jumpFiltration hτ.measurable s : MeasurableSpace Ω) = 𝓗 ⊔ 𝓑 := by
    change (⨆ i, MeasurableSpace.comap (fun ω ↦ timeCut s (τ i ω)) inferInstance) = _
    apply le_antisymm
    · refine iSup_le fun i ↦ ?_
      rcases eq_or_ne i j with rfl | hij
      · exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂ (f := fun i (_ : i ∈ ({j}ᶜ : Set ℕ)) ↦
          MeasurableSpace.comap (fun ω ↦ timeCut s (τ i ω)) inferInstance) i hij)
    · exact sup_le (le_iSup (fun i ↦ MeasurableSpace.comap (fun ω ↦ timeCut s (τ i ω)) inferInstance) j)
        (iSup₂_le fun i _ ↦ le_iSup (fun i ↦ MeasurableSpace.comap (fun ω ↦ timeCut s (τ i ω)) inferInstance) i)
  have hint := integrable_jumpKernel hτ j
  have h1 : P[fun ω ↦ jumpKernel t (τ j ω) | 𝓗 ⊔ 𝓑] =ᵐ[P] P[fun ω ↦ jumpKernel t (τ j ω) | 𝓗] :=
    Internal.BrownianCalculus.condExp_sup_of_indep (hcut j) h𝓐m h𝓑m hind
      ((measurable_jumpKernel t).comp (comap_measurable (τ j))).stronglyMeasurable (hint t)
  rw [hsup]
  refine h1.trans ?_
  have hsm : StronglyMeasurable[𝓗] fun ω ↦ jumpKernel s (τ j ω) := by
    have h : (fun ω ↦ jumpKernel s (τ j ω)) = jumpKernel s ∘ fun ω ↦ timeCut s (τ j ω) := by
      funext ω; exact (jumpKernel_timeCut hs _).symm
    rw [h]
    exact ((measurable_jumpKernel s).comp (comap_measurable _)).stronglyMeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((hcut j).trans h𝓐m) (hint t)
    (fun _ _ _ ↦ (hint s).integrableOn) ?_ hsm.aestronglyMeasurable).symm
  rintro A ⟨B, hB, rfl⟩ -
  have hA : MeasurableSet[m] ((fun ω ↦ timeCut s (τ j ω)) ⁻¹' B) :=
    (measurable_timeCut s).comp (hτ.measurable j) hB
  rw [← sub_eq_zero, ← integral_sub (hint s).integrableOn (hint t).integrableOn, ← integral_indicator hA]
  have hpt : ((fun ω ↦ timeCut s (τ j ω)) ⁻¹' B).indicator
      (fun ω ↦ jumpKernel s (τ j ω) - jumpKernel t (τ j ω)) =
      fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) 1 * (jumpKernel s (τ j ω) - jumpKernel t (τ j ω)) := by
    funext ω
    by_cases h : τ j ω ≤ s
    · have h0 : jumpKernel s (τ j ω) - jumpKernel t (τ j ω) = 0 := by
        rw [jumpKernel_of_le h, jumpKernel_of_le (h.trans hst), sub_self]
      simp [h0]
    · have h1 : timeCut s (τ j ω) = 1 := ite_eq_right h
      by_cases h2 : (1 : I) ∈ B <;> simp [h1, h2]
  rw [hpt, integral_const_mul, integral_sub (hint s) (hint t), integral_jumpKernel_comp hτ j hs,
    integral_jumpKernel_comp hτ j ht, sub_self, mul_zero]

/-- The partial sums `∑_{k ≤ n} b_k (1 {τ_k ≤ t} - t) / (1 - t)`. -/
private noncomputable def jumpMart (b : ℕ → ℝ) (τ : ℕ → Ω → I) (n : ℕ) (t : I) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), b k * jumpKernel t (τ k ω)

private lemma measurable_jumpMart (hτ : ∀ j, Measurable (τ j)) (b : ℕ → ℝ) (n : ℕ) (t : I) :
    Measurable (jumpMart b τ n t) :=
  Finset.measurable_sum _ fun k _ ↦ ((measurable_jumpKernel t).comp (hτ k)).const_mul _

variable [IsProbabilityMeasure P]

/-- The process `jumpMart` is a martingale in the time `t`, on a set of times that are less than
`1`. -/
private lemma martingale_jumpMart (hτ : IsUniformFamily τ P) (b : ℕ → ℝ) (n : ℕ) {D : Set I} (hD : ∀ t ∈ D, t < 1) :
    Martingale (fun (t : D) ↦ jumpMart b τ n t)
      ⟨fun t : D ↦ jumpFiltration hτ.measurable t, fun _ _ h ↦ (jumpFiltration hτ.measurable).mono h,
        fun t ↦ (jumpFiltration hτ.measurable).le t⟩ P := by
  refine ⟨fun t ↦ ?_, fun s t hst ↦ ?_⟩
  · refine Measurable.stronglyMeasurable ?_
    refine Finset.measurable_sum _ fun k _ ↦ Measurable.const_mul ?_ _
    have h : (fun ω ↦ jumpKernel t (τ k ω)) = jumpKernel t ∘ fun ω ↦ timeCut t (τ k ω) := by
      funext ω; exact (jumpKernel_timeCut (hD t t.2) _).symm
    rw [h]
    exact (measurable_jumpKernel _).comp ((comap_measurable _).mono
      (le_iSup (fun j ↦ MeasurableSpace.comap (fun ω ↦ timeCut t (τ j ω)) inferInstance) k) le_rfl)
  · have h1 (r : I) : jumpMart b τ n r = ∑ k ∈ Finset.range (n + 1), b k • fun ω ↦ jumpKernel r (τ k ω) := by
      funext ω; simp [jumpMart]
    simp only [h1]
    refine (condExp_finsetSum (fun k _ ↦ (integrable_jumpKernel hτ k t).smul (b k)) _).trans ?_
    refine eventuallyEq_sum fun k _ ↦ ?_
    refine (condExp_smul _ _ _).trans ?_
    exact (condExp_jumpKernel hτ k hst (hD t t.2)).const_smul (b k)

/-- The middle `1 / 2` of `[0, 1]`. -/
private noncomputable def midTime : I := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma midTime_lt_one : midTime < 1 := by
  rw [← Subtype.coe_lt_coe]; norm_num [midTime]

private lemma abs_jumpKernel_midTime (u : I) : |jumpKernel midTime u| = 1 := by
  rcases le_or_gt u midTime with hu | hu
  · rw [jumpKernel_of_le hu, abs_one]
  · rw [jumpKernel_of_lt hu]; norm_num [midTime]

private lemma lintegral_jumpMart_midTime_sq (hτ : IsUniformFamily τ P) (b : ℕ → ℝ) (n : ℕ) :
    ∫⁻ ω, ‖jumpMart b τ n midTime ω‖ₑ ^ 2 ∂P = ∑ k ∈ Finset.range (n + 1), ‖b k‖ₑ ^ 2 := by
  have hmeas (k : ℕ) : Measurable fun ω ↦ b k * jumpKernel midTime (τ k ω) :=
    ((measurable_jumpKernel midTime).comp (hτ.measurable k)).const_mul _
  have hmean (k : ℕ) : ∫ ω, b k * jumpKernel midTime (τ k ω) ∂P = 0 := by
    rw [integral_const_mul, integral_jumpKernel_comp hτ k midTime_lt_one, mul_zero]
  have hL2 (k : ℕ) : MemLp (fun ω ↦ b k * jumpKernel midTime (τ k ω)) 2 P :=
    MemLp.of_bound (hmeas k).aestronglyMeasurable |b k| (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_jumpKernel_midTime, mul_one])
  have hind : iIndepFun (fun k ω ↦ b k * jumpKernel midTime (τ k ω)) P :=
    hτ.iIndepFun.comp (fun k u ↦ b k * jumpKernel midTime u) fun k ↦ (measurable_jumpKernel midTime).const_mul _
  have h := Internal.LimitTheorems.evariance_finsetSum hind hL2 (Finset.range (n + 1))
  have h0 : ∫ ω, ∑ k ∈ Finset.range (n + 1), b k * jumpKernel midTime (τ k ω) ∂P = 0 := by
    rw [integral_finsetSum _ fun k _ ↦ (hL2 k).integrable (by norm_num)]
    simp only [hmean, Finset.sum_const_zero]
  simp only [evariance, h0, hmean, sub_zero] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  have h1 (ω : Ω) : ‖b k * jumpKernel midTime (τ k ω)‖ₑ = ‖b k‖ₑ := by
    rw [enorm_mul, Real.enorm_eq_ofReal_abs (jumpKernel _ _), abs_jumpKernel_midTime, ENNReal.ofReal_one, mul_one]
  simp only [h1, lintegral_const, measure_univ, mul_one]

/-- The double maximal inequality for `jumpMart`, on a countable set of times. -/
private lemma lintegral_iSup_jumpMart_le (hτ : IsUniformFamily τ P) (b : ℕ → ℝ) (n : ℕ) {D : Set I} (hDc : D.Countable)
    (hD : ∀ t ∈ D, t ≤ midTime) (hm : midTime ∈ D) :
    ∫⁻ ω, (⨆ t : D, ⨆ k ≤ n, ‖jumpMart b τ k t ω‖ₑ) ^ 2 ∂P ≤ 16 * ∑' k, ‖b k‖ₑ ^ 2 := by
  have _ : Countable D := hDc.to_subtype
  have hD1 : ∀ t ∈ D, t < 1 := fun t ht ↦ (hD t ht).trans_lt midTime_lt_one
  set X : ℕ →o (D → Ω → ℝ) := partialSups fun k (t : D) ω ↦ |jumpMart b τ k t ω| with hXdef
  have habs (k : ℕ) := (martingale_jumpMart hτ b k hD1).submartingale.sup
    (martingale_jumpMart hτ b k hD1).neg.submartingale
  have hX : ∀ k, Submartingale (X k) ⟨fun t : D ↦ jumpFiltration hτ.measurable t,
      fun _ _ h ↦ (jumpFiltration hτ.measurable).mono h, fun t ↦ (jumpFiltration hτ.measurable).le t⟩ P := by
    intro k
    induction k with
    | zero => rw [hXdef, partialSups_zero]; exact habs 0
    | succ k ih =>
      rw [hXdef, partialSups_add_one]
      exact ih.sup (habs (k + 1))
  have hXe (k : ℕ) (t : D) (ω : Ω) : 0 ≤ X k t ω ∧ ‖X k t ω‖ₑ = ⨆ i ≤ k, ‖jumpMart b τ i t ω‖ₑ := by
    induction k with
    | zero => simp [hXdef]
    | succ k ih =>
      have h1 : X (k + 1) t ω = max (X k t ω) |jumpMart b τ (k + 1) t ω| := by
        rw [hXdef, partialSups_add_one]; rfl
      refine ⟨h1 ▸ ih.1.trans (le_max_left _ _), ?_⟩
      have h2 : (⨆ i ≤ k + 1, ‖jumpMart b τ i t ω‖ₑ) =
          (⨆ i ≤ k, ‖jumpMart b τ i t ω‖ₑ) ⊔ ‖jumpMart b τ (k + 1) t ω‖ₑ := by
        simp only [Nat.le_succ_iff, iSup_or, iSup_sup_eq, iSup_iSup_eq_left]
      rw [h2, ← ih.2, h1, Real.enorm_eq_ofReal (ih.1.trans (le_max_left _ _)), Real.enorm_eq_ofReal ih.1,
        Real.enorm_eq_ofReal_abs (jumpMart _ _ _ _ _), ENNReal.ofReal_max]
  have hmart := Internal.LimitTheorems.martingale_partialSums (P := P)
    (ξ := fun k ω ↦ b k * jumpKernel midTime (τ k ω))
    (fun k ↦ ((measurable_jumpKernel midTime).comp (hτ.measurable k)).const_mul _)
    (hτ.iIndepFun.comp (fun k u ↦ b k * jumpKernel midTime u) fun k ↦ (measurable_jumpKernel midTime).const_mul _)
    (fun k ↦ (integrable_jumpKernel hτ k midTime).const_mul _)
    (fun k ↦ by rw [integral_const_mul, integral_jumpKernel_comp hτ k midTime_lt_one, mul_zero])
  have h2 := lintegral_iSup_enorm_sq_le_of_submartingale (hmart.submartingale.sup hmart.neg.submartingale)
    (fun k ω ↦ abs_nonneg _) n
  have h1 := lintegral_iSup_enorm_sq_le_of_submartingale (hX n) (fun t ω ↦ (hXe n t ω).1) ⟨midTime, hm⟩
  calc ∫⁻ ω, (⨆ t : D, ⨆ k ≤ n, ‖jumpMart b τ k t ω‖ₑ) ^ 2 ∂P
      = ∫⁻ ω, (⨆ t ≤ (⟨midTime, hm⟩ : D), ‖X n t ω‖ₑ) ^ 2 ∂P := by
        refine lintegral_congr fun ω ↦ ?_
        congr 1
        refine iSup_congr fun t ↦ ?_
        rw [(hXe n t ω).2, iSup_pos (show t ≤ ⟨midTime, hm⟩ from hD t t.2)]
    _ ≤ 4 * ∫⁻ ω, ‖X n ⟨midTime, hm⟩ ω‖ₑ ^ 2 ∂P := h1
    _ ≤ 4 * (4 * ∫⁻ ω, ‖jumpMart b τ n midTime ω‖ₑ ^ 2 ∂P) := by
        refine mul_le_mul_right (le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))) _
        · refine lintegral_congr fun ω ↦ ?_
          rw [(hXe n _ ω).2]
          congr 1
          exact iSup_congr fun k ↦ iSup_congr fun _ ↦ (Real.enorm_abs _).symm
        · congr 1
          refine lintegral_congr fun ω ↦ ?_
          congr 1
          exact Real.enorm_abs _
    _ ≤ 16 * ∑' k, ‖b k‖ₑ ^ 2 := by
        rw [lintegral_jumpMart_midTime_sq hτ, ← mul_assoc]
        norm_num
        exact mul_le_mul_right (ENNReal.sum_le_tsum _) _

/-- One square-integrable variable bounds all the values of `jumpMart` at the times of a countable
subset of `[0, 1/2]`. -/
private lemma exists_bound_jumpMart (hτ : IsUniformFamily τ P) (b : ℕ → ℝ) {S : Set I} (hS : S.Countable) :
    ∃ G : Ω → ℝ≥0∞, Measurable G ∧ ∫⁻ ω, G ω ^ 2 ∂P ≤ 16 * ∑' k, ‖b k‖ₑ ^ 2 ∧
      ∀ ω n, ∀ t ∈ insert midTime S, t ≤ midTime → ‖jumpMart b τ n t ω‖ₑ ≤ G ω := by
  set D : Set I := insert midTime S ∩ Set.Iic midTime with hDdef
  have hDc : D.Countable := (hS.insert _).mono Set.inter_subset_left
  have _ : Countable D := hDc.to_subtype
  have hmeas (n : ℕ) : Measurable fun ω ↦ ⨆ t : D, ⨆ k ≤ n, ‖jumpMart b τ k t ω‖ₑ :=
    Measurable.iSup fun t ↦ Measurable.iSup fun k ↦ Measurable.iSup_Prop _ (measurable_jumpMart hτ.measurable b k t).enorm
  have hmono (ω : Ω) : Monotone fun n ↦ ⨆ t : D, ⨆ k ≤ n, ‖jumpMart b τ k t ω‖ₑ := fun n n' h ↦
    iSup_mono fun t ↦ biSup_mono fun k hk ↦ hk.trans h
  refine ⟨fun ω ↦ ⨆ n, ⨆ t : D, ⨆ k ≤ n, ‖jumpMart b τ k t ω‖ₑ, Measurable.iSup hmeas, ?_, ?_⟩
  · simp only [ENNReal.iSup_pow_of_ne_zero (ι := ℕ) two_ne_zero]
    rw [lintegral_iSup (fun n ↦ (hmeas n).pow_const 2) fun n n' hn ω ↦ pow_le_pow_left' (hmono ω hn) 2]
    exact iSup_le fun n ↦ lintegral_iSup_jumpMart_le hτ b n hDc (fun t ht ↦ ht.2)
      ⟨Set.mem_insert _ _, le_rfl⟩
  · intro ω n t ht ht'
    exact (le_iSup₂ (f := fun k (_ : k ≤ n) ↦ ‖jumpMart b τ k t ω‖ₑ) n le_rfl).trans
      ((le_iSup (fun t : D ↦ ⨆ k ≤ n, ‖jumpMart b τ k t ω‖ₑ) ⟨t, ht, ht'⟩).trans
        (le_iSup (fun n ↦ ⨆ t : D, ⨆ k ≤ n, ‖jumpMart b τ k t ω‖ₑ) n))

end Mart

section Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma tendsto_indicator_Iic_nhdsGT (u t : I) :
    Tendsto (fun r : I ↦ (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) u) (𝓝[>] t) (𝓝 ((Set.Iic t).indicator (fun _ ↦ 1) u)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases le_or_gt u t with h | h
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Set.indicator_of_mem (Set.mem_Iic.2 h), Set.indicator_of_mem (Set.mem_Iic.2 (h.trans (le_of_lt hr)))]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with r hr
    rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_notMem (by simpa using hr)]

private lemma tendsto_indicator_Iic_nhdsLT (u t : I) :
    Tendsto (fun r : I ↦ (Set.Iic r).indicator (fun _ ↦ (1 : ℝ)) u) (𝓝[<] t) (𝓝 ((Set.Iio t).indicator (fun _ ↦ 1) u)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_ge u t with h | h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with r hr
    rw [Set.indicator_of_mem (Set.mem_Iio.2 h), Set.indicator_of_mem (show u ∈ Set.Iic r from le_of_lt hr)]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Set.indicator_of_notMem (by simpa using h),
      Set.indicator_of_notMem (by simpa using lt_of_lt_of_le hr h)]

private lemma tendsto_centeredJumpSum_nhdsLT (b : ℕ → E) (x : ℕ → I) (n : ℕ) (t : I) :
    Tendsto (fun r ↦ centeredJumpSum b x n r) (𝓝[<] t)
      (𝓝 (∑ j ∈ Finset.range n, ((Set.Iio t).indicator (fun _ ↦ (1 : ℝ)) (x j) - t) • b j)) :=
  tendsto_finsetSum _ fun j _ ↦ ((tendsto_indicator_Iic_nhdsLT (x j) t).sub
    (continuous_subtype_val.continuousAt.mono_left nhdsWithin_le_nhds)).smul_const _

/-- The partial sums of the centered jump series have right-continuous paths with left limits. -/
theorem isCadlag_centeredJumpSum (b : ℕ → E) (x : ℕ → I) (n : ℕ) : IsCadlag (centeredJumpSum b x n) where
  isRightContinuous t := tendsto_finsetSum _ fun j _ ↦ ((tendsto_indicator_Iic_nhdsGT (x j) t).sub
    (continuous_subtype_val.continuousAt.mono_left nhdsWithin_le_nhds)).smul_const _
  tendsto_nhdsLT t := ⟨_, tendsto_centeredJumpSum_nhdsLT b x n t⟩

private lemma frequently_mem_nhdsGT {S : Set I} (hS : Dense S) {t : I} (ht : t < 1) : ∃ᶠ r in 𝓝[>] t, r ∈ S := by
  rw [(nhdsGT_basis_of_exists_gt ⟨1, ht⟩).frequently_iff]
  intro u hu
  obtain ⟨r, hr, h⟩ := hS.exists_between hu
  exact ⟨r, h, hr⟩

private lemma frequently_mem_nhdsLT {S : Set I} (hS : Dense S) {t : I} (ht : 0 < t) : ∃ᶠ r in 𝓝[<] t, r ∈ S := by
  rw [(nhdsLT_basis_of_exists_lt ⟨0, ht⟩).frequently_iff]
  intro u hu
  obtain ⟨r, hr, h⟩ := hS.exists_between hu
  exact ⟨r, h, hr⟩

omit [NormedSpace ℝ E] in
/-- A uniform limit of functions on `[0, 1]` that are right-continuous with left limits has the same
property. -/
theorem isCadlag_of_tendstoUniformly [CompleteSpace E] {f : ℕ → I → E} {g : I → E} (hf : ∀ n, IsCadlag (f n))
    (h : TendstoUniformly f g atTop) : IsCadlag g := by
  rw [Metric.tendstoUniformly_iff] at h
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨n, hn⟩ := (h (ε / 3) (by positivity)).exists
    filter_upwards [Metric.tendsto_nhds.1 ((hf n).isRightContinuous t) (ε / 3) (by positivity)] with r hr
    have h1 := hn r
    have h2 := hn t
    rw [dist_comm] at h2
    have h3 := dist_triangle4 (g r) (f n r) (f n t) (g t)
    linarith
  · rcases (𝓝[<] t).eq_or_neBot with hb | hb
    · exact ⟨0, by rw [hb]; exact tendsto_bot⟩
    · refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
      obtain ⟨n, hn⟩ := (h (ε / 4) (by positivity)).exists
      obtain ⟨l, hl⟩ := (hf n).tendsto_nhdsLT t
      refine ⟨g '' {r | dist (f n r) l < ε / 4},
        image_mem_map (Metric.tendsto_nhds.1 hl (ε / 4) (by positivity)), ?_⟩
      rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
      have h1 := hn r
      have h2 := hn s
      rw [dist_comm] at h2
      have h3 := dist_triangle4 (g r) (f n r) (f n s) (g s)
      have h4 := dist_triangle_right (f n r) (f n s) l
      have hr' : dist (f n r) l < ε / 4 := hr
      have hs' : dist (f n s) l < ε / 4 := hs
      linarith

end Paths

section Bound

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {τ : ℕ → Ω → I} [IsProbabilityMeasure P]

private lemma enorm_centeredJumpSum_le (b : ℕ → ℝ) (ω : Ω) {G : ℝ≥0∞} {t : I} (ht : t ≤ midTime)
    (h : ∀ n, ‖jumpMart b τ n t ω‖ₑ ≤ G) (n : ℕ) : ‖centeredJumpSum b (fun j ↦ τ j ω) n t‖ₑ ≤ G := by
  have ht1 := ht.trans_lt midTime_lt_one
  cases n with
  | zero => simp [centeredJumpSum]
  | succ n =>
    have h1 : centeredJumpSum b (fun j ↦ τ j ω) (n + 1) t = (1 - (t : ℝ)) * jumpMart b τ n t ω := by
      rw [centeredJumpSum, jumpMart, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← one_sub_mul_jumpKernel ht1, smul_eq_mul]
      ring
    rw [h1, enorm_mul]
    refine (mul_le_mul_left ?_ _).trans ((one_mul _).le.trans (h n))
    rw [Real.enorm_eq_ofReal (sub_nonneg.2 t.2.2)]
    exact ENNReal.ofReal_le_one.2 (sub_le_self _ t.2.1)

/-- Step for [kallenberg2021], Lemma 27.11: the maximal inequality behind the uniform convergence.
For real coefficients `b_j` and independent uniform times `τ_j`, one random variable `G` with
`E G² ≤ 32 ∑ b_j²` bounds all the partial sums `∑_{j < n} b_j (1 {τ_j ≤ t} - t)`, for all `n` and
all `t ∈ [0, 1]`. -/
theorem exists_lintegral_sq_le_forall_enorm_centeredJumpSum_le (hτ : IsUniformFamily τ P) (b : ℕ → ℝ) :
    ∃ G : Ω → ℝ≥0∞, Measurable G ∧ ∫⁻ ω, G ω ^ 2 ∂P ≤ 32 * ∑' j, ‖b j‖ₑ ^ 2 ∧
      ∀ ω n t, ‖centeredJumpSum b (fun j ↦ τ j ω) n t‖ₑ ≤ G ω := by
  obtain ⟨S, hSc, hS⟩ := TopologicalSpace.exists_countable_dense I
  have hτ' : IsUniformFamily (fun j ω ↦ unitInterval.symm (τ j ω)) P :=
    ⟨fun j ↦ unitInterval.measurable_symm.comp (hτ.measurable j),
      fun j ↦ (unitInterval.measurePreserving_symm.hasLaw).comp (hτ.hasLaw j),
      hτ.iIndepFun.comp (fun _ ↦ unitInterval.symm) fun _ ↦ unitInterval.measurable_symm⟩
  obtain ⟨G₁, hG₁, hG₁i, hG₁b⟩ := exists_bound_jumpMart hτ b hSc
  obtain ⟨G₂, hG₂, hG₂i, hG₂b⟩ := exists_bound_jumpMart hτ' b hSc
  refine ⟨fun ω ↦ max (G₁ ω) (G₂ ω), hG₁.max hG₂, ?_, fun ω n t ↦ ?_⟩
  · calc ∫⁻ ω, max (G₁ ω) (G₂ ω) ^ 2 ∂P ≤ ∫⁻ ω, (G₁ ω ^ 2 + G₂ ω ^ 2) ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          rcases max_choice (G₁ ω) (G₂ ω) with h | h <;> simp only [h]
          · exact le_self_add
          · exact le_add_self
      _ = ∫⁻ ω, G₁ ω ^ 2 ∂P + ∫⁻ ω, G₂ ω ^ 2 ∂P := lintegral_add_left (hG₁.pow_const 2) _
      _ ≤ 16 * ∑' j, ‖b j‖ₑ ^ 2 + 16 * ∑' j, ‖b j‖ₑ ^ 2 := add_le_add hG₁i hG₂i
      _ = 32 * ∑' j, ‖b j‖ₑ ^ 2 := by rw [← add_mul]; norm_num
  · rcases le_or_gt t midTime with ht | ht
    · refine le_max_of_le_left ?_
      rcases ht.eq_or_lt with rfl | ht'
      · exact enorm_centeredJumpSum_le b ω le_rfl (fun n ↦ hG₁b ω n _ (Set.mem_insert _ _) le_rfl) n
      · refine le_of_tendsto_of_frequently
          ((continuous_enorm.tendsto _).comp ((isCadlag_centeredJumpSum b (fun j ↦ τ j ω) n).isRightContinuous t)) ?_
        refine ((frequently_mem_nhdsGT hS (ht'.trans midTime_lt_one)).and_eventually
          (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht'))).mono fun r hr ↦ ?_
        exact enorm_centeredJumpSum_le b ω (le_of_lt hr.2)
          (fun n ↦ hG₁b ω n _ (Set.mem_insert_of_mem _ hr.1) (le_of_lt hr.2)) n
    · refine le_max_of_le_right ?_
      set s : I := unitInterval.symm t with hs
      have hsm : s ≤ midTime := by
        have h1 : (1 / 2 : ℝ) < t := ht
        have h2 : (s : ℝ) = 1 - t := unitInterval.coe_symm_eq t
        rw [← Subtype.coe_le_coe, h2]
        change 1 - (t : ℝ) ≤ 1 / 2
        linarith
      have h1 : centeredJumpSum b (fun j ↦ τ j ω) n t =
          -∑ j ∈ Finset.range n, ((Set.Iio s).indicator (fun _ ↦ (1 : ℝ)) (unitInterval.symm (τ j ω)) - s) • b j := by
        rw [centeredJumpSum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← neg_smul]
        congr 1
        have h2 : (s : ℝ) = 1 - t := unitInterval.coe_symm_eq t
        by_cases h : τ j ω ≤ t
        · rw [Set.indicator_of_mem (Set.mem_Iic.2 h), Set.indicator_of_notMem (by simpa [hs] using h), h2]
          ring
        · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_mem (by simpa [hs] using h), h2]
          ring
      rw [h1, enorm_neg]
      rcases (unitInterval.nonneg' (t := s)).eq_or_lt with h0 | h0
      · rw [← h0]
        simp
      · refine le_of_tendsto_of_frequently ((continuous_enorm.tendsto _).comp
          (tendsto_centeredJumpSum_nhdsLT b (fun j ↦ unitInterval.symm (τ j ω)) n s)) ?_
        refine ((frequently_mem_nhdsLT hS h0).and_eventually self_mem_nhdsWithin).mono fun r hr ↦ ?_
        have hr2 : r ≤ midTime := (le_of_lt hr.2).trans hsm
        exact enorm_centeredJumpSum_le (τ := fun j ω ↦ unitInterval.symm (τ j ω)) b ω hr2
          (fun n ↦ hG₂b ω n _ (Set.mem_insert_of_mem _ hr.1) hr2) n

/-- Used for [kallenberg2021], Lemma 27.11: the second moment at a fixed time. For real coefficients
`b_j` and independent uniform times `τ_j`, the partial sum `∑_{j < n} b_j (1 {τ_j ≤ t} - t)` has
second moment `t (1 - t) ∑_{j < n} b_j²`. -/
theorem integral_centeredJumpSum_sq (hτ : IsUniformFamily τ P) (b : ℕ → ℝ) (n : ℕ) (t : I) :
    ∫ ω, centeredJumpSum b (fun j ↦ τ j ω) n t ^ 2 ∂P = t * (1 - t) * ∑ j ∈ Finset.range n, b j ^ 2 := by
  let g (u : I) : ℝ := (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) u - t
  have hg : Measurable g := (measurable_const.indicator measurableSet_Iic).sub_const _
  have hgb (u : I) : ‖g u‖ ≤ 1 := by
    have h0 := t.2.1
    have h1 := t.2.2
    rw [Real.norm_eq_abs, abs_le]
    by_cases h : u ∈ Set.Iic t
    · simp only [g, Set.indicator_of_mem h]; constructor <;> linarith
    · simp only [g, Set.indicator_of_notMem h]; constructor <;> linarith
  have hind1 : ∫ u : I, (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) u = t := integral_indicator_Iic_unitInterval t
  have hint : Integrable ((Set.Iic t).indicator fun _ ↦ (1 : ℝ)) (volume : Measure I) :=
    (integrable_const _).indicator measurableSet_Iic
  have hg0 : ∫ u, g u = 0 := by
    simp only [g]
    rw [integral_sub hint (integrable_const _), hind1]
    simp
  have hg2 : ∫ u, g u ^ 2 = t * (1 - t) := by
    have h (u : I) : g u ^ 2 = (1 - 2 * t) * (Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) u + (t : ℝ) ^ 2 := by
      by_cases h : u ∈ Set.Iic t
      · simp only [g, Set.indicator_of_mem h]; ring
      · simp only [g, Set.indicator_of_notMem h]; ring
    simp only [h]
    rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul, hind1]
    simp
    ring
  have hL2 (j : ℕ) : MemLp (fun ω ↦ g (τ j ω) * b j) 2 P :=
    MemLp.of_bound ((hg.comp (hτ.measurable j)).mul_const _).aestronglyMeasurable |b j| (Eventually.of_forall fun ω ↦ by
      rw [norm_mul, Real.norm_eq_abs (b j)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hgb _))
  have hmean (j : ℕ) : ∫ ω, g (τ j ω) * b j ∂P = 0 := by
    rw [integral_mul_const, show ∫ ω, g (τ j ω) ∂P = ∫ u, g u from
      (hτ.hasLaw j).integral_comp hg.aestronglyMeasurable, hg0, zero_mul]
  have hind : iIndepFun (fun j ω ↦ g (τ j ω) * b j) P := hτ.iIndepFun.comp (fun j u ↦ g u * b j) fun j ↦ hg.mul_const _
  have hvar := IndepFun.variance_sum (s := Finset.range n) (fun j _ ↦ hL2 j) fun i _ j _ hij ↦ hind.indepFun hij
  have hfun : (∑ j ∈ Finset.range n, fun ω ↦ g (τ j ω) * b j) = fun ω ↦ centeredJumpSum b (fun j ↦ τ j ω) n t := by
    funext ω
    simp [centeredJumpSum, g]
  have hsum0 : ∫ ω, centeredJumpSum b (fun j ↦ τ j ω) n t ∂P = 0 := by
    rw [show (fun ω ↦ centeredJumpSum b (fun j ↦ τ j ω) n t) = fun ω ↦ ∑ j ∈ Finset.range n, g (τ j ω) * b j from by
      funext ω; simp [centeredJumpSum, g], integral_finsetSum _ fun j _ ↦ (hL2 j).integrable (by norm_num)]
    simp only [hmean, Finset.sum_const_zero]
  rw [hfun, variance_of_integral_eq_zero (hfun ▸ (memLp_finsetSum' _ fun j _ ↦ hL2 j).aemeasurable) hsum0] at hvar
  rw [hvar, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [variance_of_integral_eq_zero (hL2 j).aemeasurable (hmean j)]
  simp only [mul_pow]
  rw [integral_mul_const, show ∫ ω, g (τ j ω) ^ 2 ∂P = ∫ u, g u ^ 2 from
    (hτ.hasLaw j).integral_comp (f := fun u ↦ g u ^ 2) (hg.pow_const 2).aestronglyMeasurable, hg2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma map_centeredJumpSum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (b : ℕ → E)
    (x : ℕ → I) (n : ℕ) (t : I) : L (centeredJumpSum b x n t) = centeredJumpSum (fun j ↦ L (b j)) x n t := by
  simp [centeredJumpSum, map_sum]

variable [FiniteDimensional ℝ E]

variable (E) in
/-- The maximal inequality for the centered jump series with coefficients in a finite-dimensional
space `E`: there is a constant `C`, that depends only on `E`, such that one random variable `G` with
`E G² ≤ C ∑ ‖b_j‖²` bounds all the partial sums at all times. -/
theorem exists_forall_exists_lintegral_sq_le_forall_enorm_centeredJumpSum_le :
    ∃ C : ℝ≥0, ∀ {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {τ : ℕ → Ω → I},
      IsUniformFamily τ P → ∀ b : ℕ → E, ∃ G : Ω → ℝ≥0∞, Measurable G ∧ ∫⁻ ω, G ω ^ 2 ∂P ≤ C * ∑' j, ‖b j‖ₑ ^ 2 ∧
        ∀ ω n t, ‖centeredJumpSum b (fun j ↦ τ j ω) n t‖ₑ ≤ G ω := by
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFunL
  let c (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp (L : E →L[ℝ] _)
  refine ⟨‖(L.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖₊ ^ 2 * ∑ i, 32 * ‖c i‖₊ ^ 2, ?_⟩
  intro Ω m P _ τ hτ b
  choose G hG hGi hGb using fun i ↦ exists_lintegral_sq_le_forall_enorm_centeredJumpSum_le hτ fun j ↦ c i (b j)
  refine ⟨fun ω ↦ ‖(L.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖₊ * ⨆ i, G i ω,
    (Measurable.iSup hG).const_mul _, ?_, fun ω n t ↦ ?_⟩
  · simp only [mul_pow]
    rw [lintegral_const_mul _ ((Measurable.iSup hG).pow_const 2)]
    push_cast
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    calc ∫⁻ ω, (⨆ i, G i ω) ^ 2 ∂P ≤ ∫⁻ ω, ∑ i, G i ω ^ 2 ∂P := by
          refine lintegral_mono fun ω ↦ ?_
          rw [ENNReal.iSup_pow_of_ne_zero two_ne_zero]
          exact iSup_le fun i ↦ Finset.single_le_sum (f := fun i ↦ G i ω ^ 2) (fun _ _ ↦ zero_le) (Finset.mem_univ i)
      _ = ∑ i, ∫⁻ ω, G i ω ^ 2 ∂P := lintegral_finsetSum _ fun i _ ↦ (hG i).pow_const 2
      _ ≤ ∑ i, 32 * (‖c i‖₊ : ℝ≥0∞) ^ 2 * ∑' j, ‖b j‖ₑ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ (hGi i).trans ?_
          rw [mul_assoc]
          refine mul_le_mul_right ((ENNReal.tsum_le_tsum fun j ↦ ?_).trans ENNReal.tsum_mul_left.le) _
          rw [← mul_pow]
          exact pow_le_pow_left' ((c i).le_opENorm (b j)) 2
      _ = _ := by rw [Finset.sum_mul]
  · have h1 : centeredJumpSum b (fun j ↦ τ j ω) n t =
        (L.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E) (L (centeredJumpSum b (fun j ↦ τ j ω) n t)) := by simp
    rw [h1]
    refine (ContinuousLinearMap.le_opENorm _ _).trans (mul_le_mul_right ?_ _)
    rw [← edist_zero_right, edist_pi_le_iff]
    intro i
    rw [Pi.zero_apply, edist_zero_right]
    refine (le_trans (le_of_eq ?_) (hGb i ω n t)).trans (le_iSup (fun i ↦ G i ω) i)
    rw [← map_centeredJumpSum (c i)]
    rfl

end Bound

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The pairs of a sequence of jumps and a sequence of times for which the partial sums are
uniformly Cauchy on the set `S`. -/
private def jumpCauchySet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set I) : Set ((ℕ → E) × (ℕ → I)) :=
  {p | ∀ k : ℕ, ∃ n, ∀ i ≥ n, ∀ t ∈ S, ‖centeredJumpSum p.1 p.2 i t - centeredJumpSum p.1 p.2 n t‖ ≤ 1 / ((k : ℝ) + 1)}

private lemma mem_jumpCauchySet_univ {S : Set I} (hS : Dense S) (h1 : 1 ∈ S) {p : (ℕ → E) × (ℕ → I)}
    (hp : p ∈ jumpCauchySet E S) : p ∈ jumpCauchySet E Set.univ := by
  intro k
  obtain ⟨n, hn⟩ := hp k
  refine ⟨n, fun i hi t _ ↦ ?_⟩
  rcases (unitInterval.le_one' (t := t)).eq_or_lt with rfl | ht
  · exact hn i hi _ h1
  · exact le_of_tendsto_of_frequently (((isCadlag_centeredJumpSum p.1 p.2 i).isRightContinuous t).sub
      ((isCadlag_centeredJumpSum p.1 p.2 n).isRightContinuous t)).norm
      ((frequently_mem_nhdsGT hS ht).mono fun r hr ↦ hn i hi r hr)

private lemma tendstoUniformly_of_mem_jumpCauchySet {p : (ℕ → E) × (ℕ → I)} (hp : p ∈ jumpCauchySet E Set.univ) {y : I → E}
    (hy : ∀ t, Tendsto (fun n ↦ centeredJumpSum p.1 p.2 n t) atTop (𝓝 (y t))) :
    TendstoUniformly (centeredJumpSum p.1 p.2) y atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨n, hn⟩ := hp k
  filter_upwards [eventually_ge_atTop n] with i hi t
  have h1 : dist (y t) (centeredJumpSum p.1 p.2 n t) ≤ 1 / ((k : ℝ) + 1) :=
    le_of_tendsto ((hy t).dist tendsto_const_nhds) (by
      filter_upwards [eventually_ge_atTop n] with j hj
      rw [dist_eq_norm]
      exact hn j hj t trivial)
  have h2 : dist (centeredJumpSum p.1 p.2 i t) (centeredJumpSum p.1 p.2 n t) ≤ 1 / ((k : ℝ) + 1) := by
    rw [dist_eq_norm]; exact hn i hi t trivial
  have h3 := dist_triangle_right (y t) (centeredJumpSum p.1 p.2 i t) (centeredJumpSum p.1 p.2 n t)
  linarith

private lemma exists_tendsto_of_mem_jumpCauchySet [CompleteSpace E] {p : (ℕ → E) × (ℕ → I)}
    (hp : p ∈ jumpCauchySet E Set.univ) (t : I) : ∃ y, Tendsto (fun n ↦ centeredJumpSum p.1 p.2 n t) atTop (𝓝 y) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨n, hn⟩ := hp k
  exact ⟨n, fun i hi ↦ by rw [dist_eq_norm]; exact (hn i hi t trivial).trans_lt hk⟩

section Meas

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- For a fixed time `t`, the partial sums of the centered jump series are measurable, for
measurable jumps at measurable times. -/
theorem measurable_centeredJumpSum_comp {X : Type*} [MeasurableSpace X] {β : X → ℕ → E} {τ : X → ℕ → I} (hβ : Measurable β)
    (hτ : Measurable τ) (n : ℕ) (t : I) : Measurable fun x ↦ centeredJumpSum (β x) (τ x) n t := by
  refine Finset.measurable_sum _ fun j _ ↦ Measurable.smul ?_ ((measurable_pi_apply j).comp hβ)
  exact ((measurable_const.indicator measurableSet_Iic).comp ((measurable_pi_apply j).comp hτ)).sub_const _

/-- For a fixed time `t`, the partial sums of the centered jump series are jointly measurable in the
jumps and their times. -/
theorem measurable_centeredJumpSum (n : ℕ) (t : I) :
    Measurable fun p : (ℕ → E) × (ℕ → I) ↦ centeredJumpSum p.1 p.2 n t :=
  measurable_centeredJumpSum_comp measurable_fst measurable_snd n t

private lemma measurableSet_jumpCauchySet {S : Set I} (hS : S.Countable) : MeasurableSet (jumpCauchySet E S) := by
  have h : jumpCauchySet E S = ⋂ k : ℕ, ⋃ n, ⋂ i ≥ n, ⋂ t ∈ S,
      {p | ‖centeredJumpSum p.1 p.2 i t - centeredJumpSum p.1 p.2 n t‖ ≤ 1 / ((k : ℝ) + 1)} := by
    ext p; simp only [jumpCauchySet, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [h]
  exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.biInter hS fun t _ ↦
      measurableSet_le ((measurable_centeredJumpSum i t).sub (measurable_centeredJumpSum n t)).norm measurable_const

end Meas

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {τ : ℕ → Ω → I}

private lemma ae_mem_jumpCauchySet [IsProbabilityMeasure P] [FiniteDimensional ℝ E] (hτ : IsUniformFamily τ P) {b : ℕ → E}
    (hb : ∑' j, ‖b j‖ₑ ^ 2 ≠ ∞) : ∀ᵐ ω ∂P, (b, fun j ↦ τ j ω) ∈ jumpCauchySet E Set.univ := by
  obtain ⟨C, hC⟩ := exists_forall_exists_lintegral_sq_le_forall_enorm_centeredJumpSum_le E
  choose G hG hGi hGb using fun n ↦ hC hτ ((Set.Ici n).indicator b)
  have htail (n : ℕ) : ∑' j, ‖(Set.Ici n).indicator b j‖ₑ ^ 2 = ∑' k, ‖b (k + n)‖ₑ ^ 2 := by
    rw [← Summable.sum_add_tsum_nat_add' (k := n) ENNReal.summable, Finset.sum_eq_zero, zero_add]
    · exact tsum_congr fun k ↦ by rw [Set.indicator_of_mem (Set.mem_Ici.2 (Nat.le_add_left n k))]
    · intro j hj
      rw [Set.indicator_of_notMem (by simpa using hj)]
      simp
  have hlim : Tendsto (fun n ↦ (C : ℝ≥0∞) * ∑' k, ‖b (k + n)‖ₑ ^ 2) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_sum_nat_add _ hb) (Or.inr ENNReal.coe_ne_top)
  have h0 : ∫⁻ ω, ⨅ n, G n ω ^ 2 ∂P = 0 := by
    refine le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)) zero_le
    rw [← htail n]
    exact (lintegral_mono fun ω ↦ iInf_le _ n).trans (hGi n)
  rw [lintegral_eq_zero_iff (Measurable.iInf fun n ↦ (hG n).pow_const 2)] at h0
  filter_upwards [h0] with ω hω k
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) ^ 2 :=
    ENNReal.pow_pos (ENNReal.ofReal_pos.2 (by positivity)) 2
  rw [← show (⨅ n, G n ω ^ 2) = 0 from hω, iInf_lt_iff] at hpos
  obtain ⟨n, hn⟩ := hpos
  have hn' : G n ω < ENNReal.ofReal (1 / ((k : ℝ) + 1)) := lt_of_pow_lt_pow_left' 2 hn
  refine ⟨n, fun i hi t _ ↦ ?_⟩
  have h1 : centeredJumpSum b (fun j ↦ τ j ω) i t - centeredJumpSum b (fun j ↦ τ j ω) n t =
      centeredJumpSum ((Set.Ici n).indicator b) (fun j ↦ τ j ω) i t := by
    have h2 : ∑ j ∈ Finset.range n, ((Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (τ j ω) - t) • (Set.Ici n).indicator b j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [show (Set.Ici n).indicator b j = 0 from Set.indicator_of_notMem (by simpa using hj) _, smul_zero]
    simp only [centeredJumpSum]
    rw [← Finset.sum_range_add_sum_Ico _ hi, add_sub_cancel_left, ← Finset.sum_range_add_sum_Ico _ hi, h2, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Set.indicator_of_mem (Set.mem_Ici.2 (Finset.mem_Ico.1 hj).1)]
  simp only [h1]
  have h2 := ((hGb n ω i t).trans hn'.le)
  rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2

/-- Step for [kallenberg2021], Lemma 27.11, for deterministic jumps: if the times are independent
and uniform on `[0, 1]` and `∑ ‖b_j‖² < ∞`, then almost surely the partial sums of the centered jump
series converge uniformly on `[0, 1]`. -/
theorem ae_exists_tendstoUniformly_centeredJumpSum [IsProbabilityMeasure P] [FiniteDimensional ℝ E]
    (hτ : IsUniformFamily τ P) {b : ℕ → E} (hb : Summable fun j ↦ ‖b j‖ ^ 2) :
    ∀ᵐ ω ∂P, ∃ y : I → E, TendstoUniformly (centeredJumpSum b fun j ↦ τ j ω) y atTop := by
  have _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hb' : ∑' j, ‖b j‖ₑ ^ 2 ≠ ∞ := by
    have h := hb.tsum_ofReal_ne_top
    simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h
  filter_upwards [ae_mem_jumpCauchySet hτ hb'] with ω hω
  choose y hy using exists_tendsto_of_mem_jumpCauchySet hω
  exact ⟨y, tendstoUniformly_of_mem_jumpCauchySet hω hy⟩

end Convergence

section Necessity

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {τ : ℕ → Ω → I} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private lemma identDistrib_neg_jumpKernel (hτ : IsUniformFamily τ P) (a : ℝ) (j : ℕ) :
    IdentDistrib (fun ω ↦ a * jumpKernel midTime (τ j ω)) (fun ω ↦ -(a * jumpKernel midTime (τ j ω))) P P := by
  have h1 : IdentDistrib (τ j) (fun ω ↦ unitInterval.symm (τ j ω)) P P :=
    ⟨(hτ.measurable j).aemeasurable, (unitInterval.measurable_symm.comp (hτ.measurable j)).aemeasurable, by
      rw [(hτ.hasLaw j).map_eq]
      exact ((unitInterval.measurePreserving_symm.hasLaw).comp (hτ.hasLaw j)).map_eq.symm⟩
  have hm := (measurable_jumpKernel midTime).const_mul a
  refine (h1.comp hm).trans (IdentDistrib.of_ae_eq
    (hm.comp (unitInterval.measurable_symm.comp (hτ.measurable j))).aemeasurable ?_)
  have hne : ∀ᵐ ω ∂P, τ j ω ≠ midTime :=
    ((hτ.hasLaw j).ae_iff (p := (· ≠ midTime)) (measurableSet_setOfPred.1 (measurableSet_singleton midTime).compl)).2
      (compl_mem_ae_iff.2 (measure_singleton midTime))
  filter_upwards [hne] with ω hω
  have hsymm : ((unitInterval.symm (τ j ω) : I) : ℝ) = 1 - τ j ω := unitInterval.coe_symm_eq _
  change a * jumpKernel midTime (unitInterval.symm (τ j ω)) = -(a * jumpKernel midTime (τ j ω))
  have hmid : (midTime : ℝ) = 1 / 2 := rfl
  rcases lt_or_gt_of_ne hω with h | h
  · have h' : midTime < unitInterval.symm (τ j ω) := by
      rw [← Subtype.coe_lt_coe, hsymm, hmid]
      have h2 : (τ j ω : ℝ) < 1 / 2 := h
      linarith
    rw [jumpKernel_of_le h.le, jumpKernel_of_lt h', hmid]
    ring
  · have h' : unitInterval.symm (τ j ω) ≤ midTime := by
      rw [← Subtype.coe_le_coe, hsymm, hmid]
      have h2 : (1 / 2 : ℝ) < τ j ω := h
      linarith
    rw [jumpKernel_of_le h', jumpKernel_of_lt h, hmid]
    ring

private lemma summable_sq_of_ae_tendsto_real (hτ : IsUniformFamily τ P) {b : ℕ → ℝ}
    (h : ∀ᵐ ω ∂P, ∃ y, Tendsto (fun n ↦ centeredJumpSum b (fun j ↦ τ j ω) n midTime) atTop (𝓝 y)) :
    Summable fun j ↦ b j ^ 2 := by
  have h1 : ∀ᵐ ω ∂P, ∃ s : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), b k * jumpKernel midTime (τ k ω)) atTop (𝓝 s) := by
    filter_upwards [h] with ω ⟨y, hy⟩
    refine ⟨2 * y, (((tendsto_add_atTop_iff_nat 1).2 hy).const_mul 2).congr fun n ↦ ?_⟩
    rw [centeredJumpSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← one_sub_mul_jumpKernel midTime_lt_one, smul_eq_mul]
    have hmid : (midTime : ℝ) = 1 / 2 := rfl
    rw [hmid]
    ring
  have h2 := (ae_symmetric_series_converges_iff_square_sum_finite
    (fun k ↦ ((measurable_jumpKernel midTime).comp (hτ.measurable k)).const_mul _)
    (hτ.iIndepFun.comp (fun k u ↦ b k * jumpKernel midTime u) fun k ↦ (measurable_jumpKernel midTime).const_mul _)
    fun k ↦ identDistrib_neg_jumpKernel hτ (b k) k).1 h1
  obtain ⟨ω, hω⟩ := h2.exists
  have h3 (k : ℕ) : (b k * jumpKernel midTime (τ k ω)) ^ 2 = b k ^ 2 := by
    rw [mul_pow, ← sq_abs (jumpKernel _ _), abs_jumpKernel_midTime, one_pow, mul_one]
  exact (Internal.LimitTheorems.summable_iff_tsum_ofReal_lt_top fun k ↦ sq_nonneg (b k)).2
    (lt_of_eq_of_lt (tsum_congr fun k ↦ congrArg ENNReal.ofReal (h3 k).symm) hω)

/-- Step for [kallenberg2021], Lemma 27.11, for deterministic jumps: if the times are independent
and uniform on `[0, 1]` and the partial sums of the centered jump series converge almost surely at
the time `1 / 2`, then `∑ ‖b_j‖² < ∞`. -/
theorem summable_sq_of_ae_tendsto_centeredJumpSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hτ : IsUniformFamily τ P) {b : ℕ → E}
    (h : ∀ᵐ ω ∂P, ∃ y, Tendsto (fun n ↦ centeredJumpSum b (fun j ↦ τ j ω) n ⟨1 / 2, by norm_num, by norm_num⟩) atTop (𝓝 y)) :
    Summable fun j ↦ ‖b j‖ ^ 2 := by
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFunL
  let c (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).comp (L : E →L[ℝ] _)
  have hc (i : Fin (Module.finrank ℝ E)) : Summable fun j ↦ c i (b j) ^ 2 := by
    refine summable_sq_of_ae_tendsto_real hτ (h.mono fun ω ⟨y, hy⟩ ↦ ⟨c i y, ?_⟩)
    refine (((c i).continuous.tendsto y).comp hy).congr fun n ↦ ?_
    exact map_centeredJumpSum (c i) b _ n _
  set K := ‖(L.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖
  refine Summable.of_nonneg_of_le (fun j ↦ sq_nonneg _) (fun j ↦ ?_)
    ((summable_sum fun i (_ : i ∈ Finset.univ) ↦ hc i).mul_left (K ^ 2))
  have h1 : ‖b j‖ ≤ K * ‖L (b j)‖ := by
    simpa using (L.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E).le_opNorm (L (b j))
  have h2 : ‖L (b j)‖ ≤ √(∑ i, c i (b j) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i ↦ ?_
    refine Real.le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact Finset.single_le_sum (f := fun i ↦ c i (b j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  calc ‖b j‖ ^ 2 ≤ (K * √(∑ i, c i (b j) ^ 2)) ^ 2 := by gcongr; exact h1.trans (by gcongr)
    _ = K ^ 2 * ∑ i, c i (b j) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

end Necessity

section Main

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Lemma 27.11: let the times `τ_j` be independent and uniform on `[0, 1]`, and
independent of the sequence `β` of random variables. For the partial sums
`Y^n_t = ∑_{j < n} β_j (1 {τ_j ≤ t} - t)`, the following are equivalent: `∑ β_j² < ∞` almost surely;
for every `t ∈ [0, 1]`, `Y^n_t` converges almost surely; there is a process `Y` with
right-continuous paths with left limits such that almost surely `Y^n → Y` uniformly on `[0, 1]`. The
jumps can be vectors in a finite-dimensional space `E`; the book has `E = ℝ`. -/
theorem summable_sq_tendstoUniformly_centeredJumpSum_tfae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {β : ℕ → Ω → E} {τ : ℕ → Ω → I} (hβ : ∀ j, Measurable (β j)) (hτ : IsUniformFamily τ P)
    (h : IndepFun (fun ω j ↦ β j ω) (fun ω j ↦ τ j ω) P) :
    List.TFAE [∀ᵐ ω ∂P, Summable fun j ↦ ‖β j ω‖ ^ 2,
      ∀ t : I, ∀ᵐ ω ∂P, ∃ y : E, Tendsto (fun n ↦ centeredJumpSum (fun j ↦ β j ω) (fun j ↦ τ j ω) n t) atTop (𝓝 y),
      ∃ Y : I → Ω → E, (∀ t, Measurable (Y t)) ∧ (∀ ω, IsCadlag fun t ↦ Y t ω) ∧
        ∀ᵐ ω ∂P, TendstoUniformly (fun n t ↦ centeredJumpSum (fun j ↦ β j ω) (fun j ↦ τ j ω) n t) (fun t ↦ Y t ω) atTop] := by
  have _ : IsProbabilityMeasure P := (hτ.hasLaw 0).isProbabilityMeasure_iff.2 inferInstance
  have _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  have hβm : Measurable fun ω j ↦ β j ω := measurable_pi_iff.2 hβ
  have hτm : Measurable fun ω j ↦ τ j ω := measurable_pi_iff.2 hτ.measurable
  have hsm (b : ℕ → E) : (Summable fun j ↦ ‖b j‖ ^ 2) ↔ ∑' j, ‖b j‖ₑ ^ 2 < ∞ := by
    rw [Internal.LimitTheorems.summable_iff_tsum_ofReal_lt_top fun j ↦ sq_nonneg ‖b j‖]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hsmeas : MeasurableSet {b : ℕ → E | Summable fun j ↦ ‖b j‖ ^ 2} := by
    simp only [hsm]
    exact measurableSet_lt (Measurable.tsum fun j ↦ (measurable_pi_apply j).enorm.pow_const 2) measurable_const
  -- a property of the pair `(β, τ)` holds almost surely iff it does so for almost every fixed value of `β`
  have hprod {A : Set ((ℕ → E) × (ℕ → I))} (hA : MeasurableSet A) :
      (∀ᵐ ω ∂P, ((fun j ↦ β j ω), fun j ↦ τ j ω) ∈ A) ↔
        ∀ᵐ b ∂P.map (fun ω j ↦ β j ω), ∀ᵐ ω ∂P, (b, fun j ↦ τ j ω) ∈ A := by
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map hβm.aemeasurable hτm.aemeasurable).1 h
    have h2 := ae_map_iff (μ := P) (hβm.prodMk hτm).aemeasurable (p := (· ∈ A)) hA
    rw [← h2, h1, Measure.ae_prod_iff_ae_ae (p := (· ∈ A)) hA]
    refine eventually_congr (Eventually.of_forall fun b ↦ ?_)
    exact ae_map_iff hτm.aemeasurable (measurable_prodMk_left hA)
  tfae_have 3 → 2 := by
    rintro ⟨Y, -, -, hY⟩ t
    exact hY.mono fun ω hω ↦ ⟨Y t ω, hω.tendsto_at t⟩
  tfae_have 2 → 1 := by
    intro h2
    have hA : MeasurableSet {p : (ℕ → E) × (ℕ → I) | ∃ y, Tendsto (fun n ↦ centeredJumpSum p.1 p.2 n midTime) atTop (𝓝 y)} :=
      measurableSet_exists_tendsto fun n ↦ measurable_centeredJumpSum n midTime
    have h3 := (hprod hA).1 (h2 midTime)
    have h4 : ∀ᵐ b ∂P.map (fun ω j ↦ β j ω), Summable fun j ↦ ‖b j‖ ^ 2 :=
      h3.mono fun b hb ↦ summable_sq_of_ae_tendsto_centeredJumpSum hτ hb
    exact (ae_map_iff hβm.aemeasurable hsmeas).1 h4
  tfae_have 1 → 3 := by
    intro h1
    obtain ⟨S₀, hS₀c, hS₀⟩ := TopologicalSpace.exists_countable_dense I
    set S : Set I := insert 1 S₀ with hSdef
    have hSc : S.Countable := hS₀c.insert _
    have hS : Dense S := hS₀.mono (Set.subset_insert _ _)
    have hU := measurableSet_jumpCauchySet (E := E) hSc
    set U := jumpCauchySet E S with hUdef
    have hUu {p : (ℕ → E) × (ℕ → I)} (hp : p ∈ U) : p ∈ jumpCauchySet E Set.univ :=
      mem_jumpCauchySet_univ hS (Set.mem_insert _ _) hp
    have hae : ∀ᵐ ω ∂P, ((fun j ↦ β j ω), fun j ↦ τ j ω) ∈ U := by
      refine (hprod hU).2 (((ae_map_iff hβm.aemeasurable hsmeas).2 h1).mono fun b hb ↦ ?_)
      filter_upwards [ae_mem_jumpCauchySet hτ ((hsm b).1 hb).ne] with ω hω k
      obtain ⟨n, hn⟩ := hω k
      exact ⟨n, fun i hi t _ ↦ hn i hi t trivial⟩
    let f (n : ℕ) (t : I) : (ℕ → E) × (ℕ → I) → E := U.indicator fun p ↦ centeredJumpSum p.1 p.2 n t
    have hex (t : I) (p : (ℕ → E) × (ℕ → I)) : ∃ y, Tendsto (fun n ↦ f n t p) atTop (𝓝 y) := by
      by_cases hp : p ∈ U
      · obtain ⟨y, hy⟩ := exists_tendsto_of_mem_jumpCauchySet (hUu hp) t
        exact ⟨y, by simpa only [f, Set.indicator_of_mem hp] using hy⟩
      · exact ⟨0, by simp only [f, Set.indicator_of_notMem hp]; exact tendsto_const_nhds⟩
    choose Y hY using hex
    have hYU {p : (ℕ → E) × (ℕ → I)} (hp : p ∈ U) :
        TendstoUniformly (centeredJumpSum p.1 p.2) (fun t ↦ Y t p) atTop :=
      tendstoUniformly_of_mem_jumpCauchySet (hUu hp) fun t ↦ by
        simpa only [f, Set.indicator_of_mem hp] using hY t p
    refine ⟨fun t ω ↦ Y t ((fun j ↦ β j ω), fun j ↦ τ j ω), fun t ↦ ?_, fun ω ↦ ?_, ?_⟩
    · have hYm : Measurable (Y t) := measurable_of_tendsto_metrizable
        (fun n ↦ (measurable_centeredJumpSum n t).indicator hU) (tendsto_pi_nhds.2 (hY t))
      exact hYm.comp (hβm.prodMk hτm)
    · by_cases hp : ((fun j ↦ β j ω), fun j ↦ τ j ω) ∈ U
      · exact isCadlag_of_tendstoUniformly (fun n ↦ isCadlag_centeredJumpSum _ _ n) (hYU hp)
      · have h0 (t : I) : Y t ((fun j ↦ β j ω), fun j ↦ τ j ω) = 0 :=
          tendsto_nhds_unique (hY t _) (by simp only [f, Set.indicator_of_notMem hp]; exact tendsto_const_nhds)
        simp only [h0]
        exact IsCadlag.const
    · exact hae.mono fun ω hω ↦ hYU hω
  tfae_finish

end Main

end Kallenberg.Internal.Exchangeability
