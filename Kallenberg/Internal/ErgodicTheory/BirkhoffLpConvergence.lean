/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Kallenberg.Internal.ErgodicTheory.BirkhoffPointwiseConvergence

/-! # Auxiliary results ([kallenberg2021], 25.6: values in [0, ∞], and convergence in L^p)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.PointwiseErgodicTheorem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Conditional expectation: suprema and pull-back -/

/-- Conditional expectation commutes with a countable increasing supremum of nonnegative measurable
functions. -/
theorem condLExp_iSup_ae_eq {Ω : Type*} {m₁ m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (hm₁ : m₁ ≤ m) {f : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hmono : Monotone f) :
    P⁻[(⨆ n, f n) | m₁] =ᵐ[P] fun ω ↦ ⨆ n, P⁻[f n | m₁] ω := by
  have hmono_ae : ∀ᵐ ω ∂P, Monotone fun n ↦ P⁻[f n | m₁] ω := by
    filter_upwards [ae_all_iff.2 fun n ↦
      condLExp_mono (Filter.Eventually.of_forall (hmono (Nat.le_succ n)))] with ω hω
    exact monotone_nat_of_le_succ fun n ↦ hω n
  have hY : Measurable[m₁] (fun ω ↦ ⨆ n, P⁻[f n | m₁] ω) :=
    Measurable.iSup fun n ↦ measurable_condLExp m₁ P (f n)
  refine (ae_eq_condLExp hm₁ P (⨆ n, f n) hY fun s hs ↦ ?_).symm
  have hmono_pt : ∀ ω : Ω, Monotone fun n ↦ f n ω :=
    fun ω _ _ hnm ↦ hmono hnm ω
  have h1 : ∀ n, AEMeasurable (fun ω ↦ P⁻[f n | m₁] ω) (P.restrict s) :=
    fun n ↦ ((measurable_condLExp m₁ P (f n)).mono hm₁ le_rfl).aemeasurable.restrict (s := s)
  have h2 : ∀ᵐ ω ∂(P.restrict s), Monotone fun n ↦ P⁻[f n | m₁] ω :=
    ae_restrict_of_ae (s := s) hmono_ae
  have hsum : ∫⁻ ω in s, ⨆ n, P⁻[f n | m₁] ω ∂P =
      ⨆ n, ∫⁻ ω in s, P⁻[f n | m₁] ω ∂P := by
    rw [lintegral_iSup' h1 h2]
  have h3 : ∀ n, AEMeasurable (fun ω ↦ f n ω) (P.restrict s) :=
    fun n ↦ (Measurable.aemeasurable (μ := P) (hf n)).restrict (s := s)
  have h4 : ∀ᵐ ω ∂(P.restrict s), Monotone fun n ↦ f n ω :=
    ae_restrict_of_ae (s := s) (Filter.Eventually.of_forall hmono_pt)
  rw [hsum]
  simp_rw [iSup_apply]
  rw [lintegral_iSup' h3 h4]
  apply iSup_congr
  intro n
  exact setLIntegral_condLExp hm₁ P (f n) hs

/-- The conditional expectation commutes with the pull-back along a measure-preserving map between
probability spaces. -/
theorem condLExp_comp_measurePreserving {Ω Ω' : Type*} {m₁ m : MeasurableSpace Ω} [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {π : Ω' → Ω} (hm₁ : m₁ ≤ m) (hπ : MeasurePreserving π P' P) {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    P'⁻[f ∘ π | m₁.comap π] =ᵐ[P'] P⁻[f | m₁] ∘ π := by
  have hcomap : m₁.comap π ≤ ‹MeasurableSpace Ω'› :=
    (MeasurableSpace.comap_mono hm₁).trans hπ.measurable.comap_le
  have hY : Measurable[m₁.comap π] (P⁻[f | m₁] ∘ π) :=
    (measurable_condLExp m₁ P f).comp (comap_measurable π)
  refine (ae_eq_condLExp hcomap P' (f ∘ π) hY fun s hs ↦ ?_).symm
  obtain ⟨A, hA, rfl⟩ := hs
  have hA' : MeasurableSet A := hm₁ A hA
  simp only [Function.comp_apply]
  rw [← setLIntegral_map (μ := P') hA' ((measurable_condLExp m₁ P f).mono hm₁ le_rfl) hπ.measurable,
    hπ.map_eq,
    ← setLIntegral_map (μ := P') hA' hf hπ.measurable, hπ.map_eq]
  exact setLIntegral_condLExp hm₁ P f hA

/-! ### The pointwise ergodic theorem for values in `[0, ∞]` -/

/-- Converts a `ℝ`-valued average of a finite nonnegative function into an `ℝ≥0∞`-valued average. -/
private theorem ennreal_avg_eq_ofReal {S : Type*} {T : S → S} {g : S → ℝ≥0∞} {x : S}
    (hgfin : ∀ k : ℕ, g (T^[k] x) ≠ ∞) (n : ℕ) :
    (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, g (T^[k] x) =
      ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (g (T^[k] x)).toReal) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hn),
      ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ ENNReal.toReal_nonneg)]
    simp only [ENNReal.ofReal_natCast]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ (ENNReal.ofReal_toReal (hgfin k)).symm

section Nonnegative

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} {T : S → S}

/-- Step for [kallenberg2021], Theorem 25.6: the pointwise ergodic theorem on the state space, for a
nonnegative measurable function whose integral is finite. -/
private theorem MeasurePreserving.ae_tendsto_birkhoffAverage_condLExp_of_lintegral_ne_top
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) {g : S → ℝ≥0∞} (hg : Measurable g)
    (hgi : ∫⁻ x, g x ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, g (T^[k] x)) atTop
      (𝓝 (μ⁻[g | MeasurableSpace.invariants T] x)) := by
  have hint : Integrable (fun x ↦ (g x).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top hg.aemeasurable hgi
  have hbirk := MeasurePreserving.ae_tendsto_birkhoffAverage_condExp hT hint
  have hnonneg : 0 ≤ᵐ[μ] fun x ↦ (g x).toReal :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
  have hcond := condLExp_ofReal (MeasurableSpace.invariants T) hint hnonneg
  have hg_ae_top : ∀ᵐ x ∂μ, g x ≠ ∞ := (ae_lt_top hg hgi).mono fun x hx ↦ hx.ne
  have hcongr : (fun x ↦ ENNReal.ofReal ((g x).toReal)) =ᵐ[μ] g :=
    hg_ae_top.mono fun x hx ↦ ENNReal.ofReal_toReal hx
  have hcondg : μ⁻[g | MeasurableSpace.invariants T] =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (μ[fun x ↦ (g x).toReal | MeasurableSpace.invariants T] x) :=
    (condLExp_congr_ae (mΩ := MeasurableSpace.invariants T) hcongr).symm.trans hcond
  have hη_lt_top : ∀ᵐ x ∂μ, μ⁻[g | MeasurableSpace.invariants T] x ≠ ∞ := condLExp_ne_top hgi
  have horbit_fin : ∀ᵐ x ∂μ, ∀ k : ℕ, g (T^[k] x) ≠ ∞ := by
    rw [ae_all_iff]
    intro k
    have hnull : μ {x | g x = ∞} = 0 :=
      measure_eq_zero_iff_ae_notMem.2 hg_ae_top
    have hpre := (hT.iterate k).preimage_null hnull
    exact measure_eq_zero_iff_ae_notMem.1 hpre
  have hsum_conv : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (g (T^[k] x)).toReal) atTop
        (𝓝 (μ[fun x ↦ (g x).toReal | MeasurableSpace.invariants T] x)) := by
    filter_upwards [hbirk] with x hx
    simpa [birkhoffAverage, birkhoffSum] using hx
  filter_upwards [hsum_conv, hcondg, hη_lt_top, horbit_fin] with x hx hcondx _ hfin
  have h_ofReal := ENNReal.tendsto_ofReal hx
  rw [← hcondx] at h_ofReal
  refine h_ofReal.congr' ?_
  filter_upwards with n
  exact (ennreal_avg_eq_ofReal hfin n).symm

/-- Lower bound in the pointwise ergodic theorem for a nonnegative measurable function:
for every finite `a < μ⁻[f | 𝓘] x`, the orbit averages of `f` are eventually above `a`. -/
private theorem MeasurePreserving.eventually_lt_birkhoffAverage_condLExp
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ x ∂μ, ∀ a : ℝ≥0∞, a < ∞ → a < μ⁻[f | MeasurableSpace.invariants T] x →
      ∀ᶠ n : ℕ in atTop, a < (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] x) := by
  let g : ℕ → S → ℝ≥0∞ := fun r x ↦ f x ⊓ (r : ℝ≥0∞)
  have hg_meas : ∀ r, Measurable (g r) := fun r ↦ hf.min measurable_const
  have hg_mono : Monotone g := fun r s hrs x ↦ inf_le_inf_left _ (Nat.cast_le.2 hrs)
  have hg_int : ∀ r : ℕ, ∫⁻ x, g r x ∂μ ≠ ∞ := by
    intro r
    have hle : ∫⁻ x, g r x ∂μ ≤ ∫⁻ _ : S, (r : ℝ≥0∞) ∂μ :=
      lintegral_mono fun x ↦ inf_le_right
    rw [lintegral_const, measure_univ, mul_one] at hle
    exact (hle.trans_lt ENNReal.coe_lt_top).ne
  have hconv : ∀ᵐ x ∂μ, ∀ r : ℕ,
      Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, g r (T^[k] x)) atTop
        (𝓝 (μ⁻[g r | MeasurableSpace.invariants T] x)) :=
    ae_all_iff.2 fun r ↦
      MeasurePreserving.ae_tendsto_birkhoffAverage_condLExp_of_lintegral_ne_top hT (hg_meas r) (hg_int r)
  have hsup : (⨆ r : ℕ, g r) = f := by
    funext x
    rw [iSup_apply]
    apply le_antisymm
    · exact iSup_le fun r ↦ inf_le_left
    · change f x ≤ ⨆ r : ℕ, f x ⊓ (r : ℝ≥0∞)
      by_cases hfx : f x = ∞
      · simp only [hfx, top_inf_eq, ENNReal.iSup_natCast]
        exact le_rfl
      · obtain ⟨r, hr⟩ := ENNReal.exists_nat_gt hfx
        exact le_iSup_of_le r (le_of_eq (inf_eq_left.2 (le_of_lt hr)).symm)
  have hsup_cond : ∀ᵐ x ∂μ,
      μ⁻[f | MeasurableSpace.invariants T] x = ⨆ r : ℕ, μ⁻[g r | MeasurableSpace.invariants T] x := by
    have h1 : μ⁻[(⨆ r : ℕ, g r) | MeasurableSpace.invariants T] =ᵐ[μ]
        fun ω ↦ ⨆ r : ℕ, μ⁻[g r | MeasurableSpace.invariants T] ω :=
      condLExp_iSup_ae_eq (P := μ) (MeasurableSpace.invariants_le T) hg_meas hg_mono
    rw [hsup] at h1
    exact h1
  filter_upwards [hconv, hsup_cond] with x hconvx hsupx
  intro a ha hlt
  have hex : ∃ r : ℕ, a < μ⁻[g r | MeasurableSpace.invariants T] x := by
    by_contra h
    have hle : (⨆ r : ℕ, μ⁻[g r | MeasurableSpace.invariants T] x) ≤ a :=
      iSup_le fun r ↦ not_lt.1 fun hlt' ↦ h ⟨r, hlt'⟩
    rw [← hsupx] at hle
    exact not_lt.2 hle hlt
  obtain ⟨r, hr⟩ := hex
  have hev : ∀ᶠ n : ℕ in atTop,
      a < (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, g r (T^[k] x) :=
    (tendsto_order.1 (hconvx r)).1 a hr
  filter_upwards [hev] with n hn
  refine hn.trans_le ?_
  exact mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ inf_le_left) _

/-- Upper bound in the pointwise ergodic theorem for a nonnegative measurable function on the
measurable invariant set where the conditional expectation is at most `r`. -/
private theorem MeasurePreserving.ae_tendsto_birkhoffAverage_condLExp_on_le
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) {f : S → ℝ≥0∞} (hf : Measurable f)
    (r : ℕ) :
    ∀ᵐ x ∂μ, x ∈ {y | (μ⁻[f | MeasurableSpace.invariants T]) y ≤ (r : ℝ≥0∞)} →
      Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] x)) atTop
        (𝓝 (μ⁻[f | MeasurableSpace.invariants T] x)) := by
  have h𝓘 : MeasurableSpace.invariants T ≤ ‹MeasurableSpace S› := MeasurableSpace.invariants_le T
  let A : Set S := {y | (μ⁻[f | MeasurableSpace.invariants T]) y ≤ (r : ℝ≥0∞)}
  have hA_η : MeasurableSet[MeasurableSpace.invariants T] A :=
    (measurable_condLExp (MeasurableSpace.invariants T) μ f) (measurableSet_Iic (a := (r : ℝ≥0∞)))
  have hA_meas : MeasurableSet A := h𝓘 A hA_η
  have hA_inv : T ⁻¹' A = A :=
    (MeasurableSpace.measurableSet_invariants.1 hA_η).2
  let g : S → ℝ≥0∞ := A.indicator f
  have hg_meas : Measurable g := hf.indicator hA_meas
  have hg_int : ∫⁻ x, g x ∂μ ≠ ∞ := by
    have h1 : ∫⁻ x, g x ∂μ = ∫⁻ x in A, f x ∂μ := lintegral_indicator hA_meas f
    rw [h1, ← setLIntegral_condLExp h𝓘 μ f hA_η]
    have h2 : ∫⁻ x in A, (μ⁻[f | MeasurableSpace.invariants T]) x ∂μ ≤
        ∫⁻ x in A, (r : ℝ≥0∞) ∂μ :=
      setLIntegral_mono (measurable_const : Measurable fun _ : S ↦ (r : ℝ≥0∞)) fun _ hx ↦ hx
    have h3 : ∫⁻ x in A, (r : ℝ≥0∞) ∂μ = (r : ℝ≥0∞) * μ A := setLIntegral_const A _
    have h4 : μ A ≤ 1 := by
      calc μ A ≤ μ Set.univ := measure_mono (Set.subset_univ A)
        _ = 1 := measure_univ
    have hgoal : ∫⁻ x in A, (μ⁻[f | MeasurableSpace.invariants T]) x ∂μ < ∞ := by
      calc
        ∫⁻ x in A, (μ⁻[f | MeasurableSpace.invariants T]) x ∂μ ≤ ∫⁻ x in A, (r : ℝ≥0∞) ∂μ := h2
        _ = (r : ℝ≥0∞) * μ A := h3
        _ ≤ (r : ℝ≥0∞) * 1 := by gcongr
        _ = (r : ℝ≥0∞) := mul_one _
        _ < ∞ := ENNReal.coe_lt_top
    exact hgoal.ne
  have hcond_g : μ⁻[g | MeasurableSpace.invariants T] =ᵐ[μ]
      A.indicator (μ⁻[f | MeasurableSpace.invariants T]) := by
    refine (ae_eq_condLExp h𝓘 μ g
      ((measurable_condLExp (MeasurableSpace.invariants T) μ f).indicator hA_η) fun s hs ↦ ?_).symm
    rw [setLIntegral_indicator hA_meas, setLIntegral_indicator hA_meas]
    exact setLIntegral_condLExp h𝓘 μ f (hA_η.inter hs)
  have hconv_g :=
    MeasurePreserving.ae_tendsto_birkhoffAverage_condLExp_of_lintegral_ne_top hT hg_meas hg_int
  have hiter : ∀ k : ℕ, ∀ x ∈ A, T^[k] x ∈ A := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      show T^[k] x ∈ T ⁻¹' A
      exact hA_inv.symm ▸ ih x hx
  filter_upwards [hconv_g, hcond_g] with x hx hcondx hxA
  have havg_eq : ∀ n : ℕ, (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, g (T^[k] x) =
      (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] x) := by
    intro n
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ Set.indicator_of_mem (hiter k x hxA) f
  have hlim_eq : μ⁻[g | MeasurableSpace.invariants T] x = μ⁻[f | MeasurableSpace.invariants T] x := by
    have h := hcondx
    rw [Set.indicator_of_mem (s := A) (a := x) hxA
      (fun y ↦ μ⁻[f | MeasurableSpace.invariants T] y)] at h
    exact h
  rw [← hlim_eq]
  exact hx.congr' (Filter.Eventually.of_forall fun n ↦ havg_eq n)

/-- Step for [kallenberg2021], Theorem 25.6 (Birkhoff): almost everywhere convergence for `f ≥ 0` on
a probability space with a measure-preserving map. -/
theorem MeasurePreserving.ae_tendsto_birkhoffAverage_condLExp [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] x)) atTop
      (𝓝 (μ⁻[f | MeasurableSpace.invariants T] x)) := by
  have hlow := MeasurePreserving.eventually_lt_birkhoffAverage_condLExp hT hf
  have hup : ∀ᵐ x ∂μ, ∀ r : ℕ, x ∈ {y | (μ⁻[f | MeasurableSpace.invariants T]) y ≤ (r : ℝ≥0∞)} →
      Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] x)) atTop
        (𝓝 (μ⁻[f | MeasurableSpace.invariants T] x)) := by
    rw [ae_all_iff]
    exact fun r ↦ MeasurePreserving.ae_tendsto_birkhoffAverage_condLExp_on_le hT hf r
  filter_upwards [hlow, hup] with x hlowx hupx
  by_cases hfin : (μ⁻[f | MeasurableSpace.invariants T]) x = ∞
  · rw [hfin]
    rw [nhds_top_order]
    simp only [tendsto_iInf, tendsto_principal]
    intro a ha
    have hlt : a < (μ⁻[f | MeasurableSpace.invariants T]) x := by rw [hfin]; exact ha
    exact hlowx a ha hlt
  · obtain ⟨r, hr⟩ := ENNReal.exists_nat_gt hfin
    exact hupx r (le_of_lt hr)

/-- Step for [kallenberg2021], Theorem 25.6 (Birkhoff): convergence in `L^p` on a probability space
with a measure-preserving map. -/
theorem MeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : S → ℝ}
    (hf : MemLp f p μ) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun x ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] x) -
      μ[f | MeasurableSpace.invariants T] x) p μ) atTop (𝓝 0) := by
  have hf_aes : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  have hf_ae : AEMeasurable f μ := hf_aes.aemeasurable
  have hident : ∀ k : ℕ, IdentDistrib (fun x ↦ f (T^[k] x)) (fun x ↦ f (T^[0] x)) μ μ := by
    intro k
    refine ⟨?_, hf_ae, ?_⟩
    · exact (hf_aes.comp_quasiMeasurePreserving (hT.iterate k).quasiMeasurePreserving).aemeasurable
    · have hmap : Measure.map f (Measure.map (T^[k]) μ) = Measure.map (f ∘ T^[k]) μ := by
        refine AEMeasurable.map_map_of_aemeasurable ?_ (hT.iterate k).measurable.aemeasurable
        rwa [(hT.iterate k).map_eq]
      rw [(hT.iterate k).map_eq] at hmap
      exact hmap.symm
  have hUI : UniformIntegrable (fun k : ℕ ↦ fun x ↦ f (T^[k] x)) p μ :=
    MemLp.uniformIntegrable_of_identDistrib (j := 0) hp hp' hf hident
  have hUI_avg :=
    uniformIntegrable_average (μ := μ) (f := fun k : ℕ ↦ fun x ↦ f (T^[k] x)) hp hUI
  have havg_eq : (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, (fun x ↦ f (T^[i] x)))
      = fun n : ℕ ↦ fun x ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] x) := by
    funext n x
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [havg_eq] at hUI_avg
  have hcomp : ∀ k : ℕ, AEStronglyMeasurable (fun x ↦ f (T^[k] x)) μ :=
    fun k ↦ hf_aes.comp_quasiMeasurePreserving (hT.iterate k).quasiMeasurePreserving
  have havg : ∀ n : ℕ, AEStronglyMeasurable
      (fun x ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] x)) μ := by
    intro n
    have h := ((Finset.range n).aestronglyMeasurable_fun_sum
      (fun k _ ↦ hcomp k)).const_smul (n : ℝ)⁻¹
    have hfun : ((n : ℝ)⁻¹ • fun a ↦ ∑ i ∈ Finset.range n, f (T^[i] a))
        = fun x ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] x) := by
      funext x
      simp [Pi.smul_apply, smul_eq_mul]
    rwa [hfun] at h
  have hg : MemLp (fun x ↦ μ[f | MeasurableSpace.invariants T] x) p μ :=
    hf.condExp (m := MeasurableSpace.invariants T) hp
  have hbirk := MeasurePreserving.ae_tendsto_birkhoffAverage_condExp hT (hf.integrable hp)
  have hae_conv : ∀ᵐ x ∂μ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] x)) atTop
        (𝓝 (μ[f | MeasurableSpace.invariants T] x)) := by
    filter_upwards [hbirk] with x hx
    simpa [birkhoffAverage, birkhoffSum, smul_eq_mul] using hx
  exact tendsto_Lp_finite_of_tendsto_ae hp hp' havg hg hUI_avg.1 hae_conv

end Nonnegative

section Targets

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], Theorem 25.6 (Birkhoff), almost sure convergence for `f ≥ 0`: if `T` preserves
the law of `ξ`, then `n⁻¹ ∑_{k < n} f(T^k ξ) → E(f(ξ) | 𝓘_ξ)` almost surely, for every measurable
`f` with values in `[0, ∞]`. The limit may be infinite. -/
theorem ae_tendsto_inv_mul_sum_condLExp_invariants [IsProbabilityMeasure P] {ξ : Ω → S} (hξ : Measurable ξ) {T : S → S}
    (hT : MeasurePreserving T (P.map ξ) (P.map ξ)) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] (ξ ω))) atTop
      (𝓝 (P⁻[fun ω ↦ f (ξ ω) | (MeasurableSpace.invariants T).comap ξ] ω)) := by
  have : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  have hstate := MeasurePreserving.ae_tendsto_birkhoffAverage_condLExp hT hf
  have hcond := condLExp_comp_measurePreserving (MeasurableSpace.invariants_le T) (hξ.measurePreserving P) hf
  filter_upwards [ae_of_ae_map hξ.aemeasurable hstate, hcond] with ω hω hω'
  simp only [Function.comp_apply] at hω'
  rw [← hω'] at hω
  exact hω

/-- [kallenberg2021], Theorem 25.6 (Birkhoff), convergence in `L^p`: if `f` is in `L^p` for the law
of `ξ`, with `1 ≤ p < ∞`, then the averages converge in `L^p`. The function `f` is real, of any
sign. -/
theorem tendsto_eLpNorm_inv_mul_sum_sub_condExp_invariants [IsProbabilityMeasure P] {ξ : Ω → S} (hξ : Measurable ξ) {T : S → S}
    (hT : MeasurePreserving T (P.map ξ) (P.map ξ)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : S → ℝ} (hf : MemLp f p (P.map ξ)) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] (ξ ω)) -
      P[fun ω ↦ f (ξ ω) | (MeasurableSpace.invariants T).comap ξ] ω) p P) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  have hstate := MeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp hT hp hp' hf
  let G : ℕ → S → ℝ := fun n x ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] x) -
    (P.map ξ)[f | MeasurableSpace.invariants T] x
  have hG_aes : ∀ n, AEStronglyMeasurable (G n) (P.map ξ) := by
    intro n
    have hf_aes : AEStronglyMeasurable f (P.map ξ) := hf.aestronglyMeasurable
    have hcomp : ∀ k : ℕ, AEStronglyMeasurable (fun x ↦ f (T^[k] x)) (P.map ξ) :=
      fun k ↦ hf_aes.comp_quasiMeasurePreserving (hT.iterate k).quasiMeasurePreserving
    have havg : AEStronglyMeasurable
        (fun x ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] x)) (P.map ξ) := by
      have h := ((Finset.range n).aestronglyMeasurable_fun_sum
        (fun k _ ↦ hcomp k)).const_smul (n : ℝ)⁻¹
      have hfun : ((n : ℝ)⁻¹ • fun a ↦ ∑ i ∈ Finset.range n, f (T^[i] a))
          = fun x ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] x) := by
        funext x
        simp [Pi.smul_apply, smul_eq_mul]
      rwa [hfun] at h
    have hcond : AEStronglyMeasurable ((P.map ξ)[f | MeasurableSpace.invariants T]) (P.map ξ) :=
      (hf.condExp (m := MeasurableSpace.invariants T) hp).aestronglyMeasurable
    exact havg.sub hcond
  have hcond_ae : P[fun ω ↦ f (ξ ω) | (MeasurableSpace.invariants T).comap ξ] =ᵐ[P]
      fun ω ↦ (P.map ξ)[f | MeasurableSpace.invariants T] (ξ ω) :=
    condExp_comp_measurePreserving (MeasurableSpace.invariants_le T) (hξ.measurePreserving P)
      (hf.integrable hp)
  have hEq : ∀ n : ℕ,
      eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f (T^[k] (ξ ω)) -
        P[fun ω ↦ f (ξ ω) | (MeasurableSpace.invariants T).comap ξ] ω) p P =
      eLpNorm (G n) p (P.map ξ) := by
    intro n
    rw [eLpNorm_map_measure (hG_aes n) hξ.aemeasurable]
    apply eLpNorm_congr_ae
    filter_upwards [hcond_ae] with ω hω
    simp only [G, Function.comp_apply, hω]
  exact hstate.congr' (Filter.Eventually.of_forall fun n ↦ (hEq n).symm)

/-- The ergodic theorem for a stationary sequence, deduced from [kallenberg2021], Theorem 25.6: if
`g (X 0)` is integrable, then the averages of the variables `g (X k)` converge almost surely and in
`L¹` to an integrable variable `Z` with the mean of `g (X 0)`. If the law of the sequence is ergodic
for the shift, then `Z` is almost surely equal to this mean. -/
theorem IsStationaryProcess.exists_tendsto_average [IsProbabilityMeasure P] {X : ℕ → Ω → S}
    (hX : IsStationaryProcess X P) {g : S → ℝ} (hg : Measurable g)
    (hint : Integrable (fun ω ↦ g (X 0 ω)) P) :
    ∃ Z : Ω → ℝ, Integrable Z P ∧
      ∫ ω, Z ω ∂P = ∫ ω, g (X 0 ω) ∂P ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (X k ω)) atTop (𝓝 (Z ω))) ∧
      (Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (X k ω) - Z ω) 1 P)
        atTop (𝓝 0)) ∧
      (Ergodic (shiftPath 1) (P.map fun ω n ↦ X n ω) → Z =ᵐ[P] fun _ ↦ ∫ ω, g (X 0 ω) ∂P) := by
  let path : Ω → ℕ → S := fun ω n ↦ X n ω
  let μ : Measure (ℕ → S) := P.map path
  have hpath : AEMeasurable path P := IsStationaryProcess.aemeasurable_path hX
  have hμ : IsProbabilityMeasure μ := by
    dsimp only [μ]
    exact (Measure.isProbabilityMeasure_map_iff hpath).2 inferInstance
  have hT : MeasurePreserving (shiftPath 1) μ μ := by
    simpa [μ, path] using IsStationaryProcess.measurePreserving_shiftPath hX
  let G : (ℕ → S) → ℝ := fun x ↦ g (x 0)
  have hG_meas : Measurable G := hg.comp (measurable_pi_apply 0)
  have hG_int : Integrable G μ := by
    have hcomp_eq : G ∘ path = fun ω ↦ g (X 0 ω) := by
      funext ω
      rfl
    have h1 : Integrable (G ∘ path) P := by
      rw [hcomp_eq]
      exact hint
    exact (integrable_map_measure hG_meas.aestronglyMeasurable hpath).2 h1
  let Z : Ω → ℝ := fun ω ↦ (μ[G | MeasurableSpace.invariants (shiftPath 1)]) (path ω)
  have hZ_int : Integrable Z P := by
    have h1 : Integrable (μ[G | MeasurableSpace.invariants (shiftPath 1)]) μ :=
      integrable_condExp (m := MeasurableSpace.invariants (shiftPath 1)) (f := G) (μ := μ)
    exact h1.comp_aemeasurable hpath
  have hZ_mean : ∫ ω, Z ω ∂P = ∫ ω, g (X 0 ω) ∂P := by
    have hcond_int : Integrable (μ[G | MeasurableSpace.invariants (shiftPath 1)]) μ :=
      integrable_condExp (m := MeasurableSpace.invariants (shiftPath 1)) (f := G) (μ := μ)
    have h1 : ∫ ω, Z ω ∂P = ∫ x, (μ[G | MeasurableSpace.invariants (shiftPath 1)]) x ∂μ := by
      simpa [Z, Function.comp_apply] using
        (integral_map (μ := P) (φ := path) hpath hcond_int.aestronglyMeasurable).symm
    rw [h1, integral_condExp (MeasurableSpace.invariants_le (shiftPath 1))]
    have h2 : ∫ x, G x ∂μ = ∫ ω, g (X 0 ω) ∂P := by
      have h := integral_map (μ := P) (φ := path) hpath hG_meas.aestronglyMeasurable
      simpa [G, path] using h
    exact h2
  have hae_state := MeasurePreserving.ae_tendsto_birkhoffAverage_condExp hT hG_int
  have hZ_ae : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (X k ω)) atTop (𝓝 (Z ω)) := by
    filter_upwards [ae_of_ae_map hpath hae_state] with ω hω
    have hterm : ∀ k : ℕ, G ((shiftPath 1)^[k] (path ω)) = g (X k ω) := by
      intro k
      rw [shiftPath_iterate]
      simp [G, path, shiftPath]
    have hfun : ∀ n : ℕ, birkhoffAverage ℝ (shiftPath 1) G n (path ω)
        = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (X k ω) := by
      intro n
      rw [birkhoffAverage, birkhoffSum, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ hterm k
    exact hω.congr' (Filter.Eventually.of_forall hfun)
  let H : ℕ → (ℕ → S) → ℝ := fun n x ↦
    (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, G ((shiftPath 1)^[k] x) -
      (μ[G | MeasurableSpace.invariants (shiftPath 1)]) x
  have hH_aes : ∀ n, AEStronglyMeasurable (H n) μ := by
    intro n
    have hcomp : ∀ k : ℕ, AEStronglyMeasurable (fun x : ℕ → S ↦ G ((shiftPath 1)^[k] x)) μ :=
      fun k ↦ hG_meas.aestronglyMeasurable.comp_quasiMeasurePreserving
        (hT.iterate k).quasiMeasurePreserving
    have havg : AEStronglyMeasurable
        (fun x : ℕ → S ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, G ((shiftPath 1)^[k] x)) μ := by
      have h := ((Finset.range n).aestronglyMeasurable_fun_sum
        (fun k _ ↦ hcomp k)).const_smul (n : ℝ)⁻¹
      have hfun : ((n : ℝ)⁻¹ • fun a : ℕ → S ↦
            ∑ i ∈ Finset.range n, G ((shiftPath 1)^[i] a))
          = fun x : ℕ → S ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, G ((shiftPath 1)^[k] x) := by
        funext x
        simp [Pi.smul_apply, smul_eq_mul]
      rwa [hfun] at h
    have hcond : AEStronglyMeasurable (μ[G | MeasurableSpace.invariants (shiftPath 1)]) μ :=
      (integrable_condExp (m := MeasurableSpace.invariants (shiftPath 1)) (f := G) (μ := μ)).aestronglyMeasurable
    exact havg.sub hcond
  have hL1_state :=
    MeasurePreserving.tendsto_eLpNorm_birkhoffAverage_sub_condExp (μ := μ) (T := shiftPath 1) hT
      (p := 1) le_rfl ENNReal.one_ne_top (f := G) (memLp_one_iff_integrable.2 hG_int)
  have hL1_eq : ∀ n : ℕ,
      eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (X k ω) - Z ω) 1 P =
      eLpNorm (H n) 1 μ := by
    intro n
    rw [eLpNorm_map_measure (hH_aes n) hpath]
    apply eLpNorm_congr_ae
    filter_upwards with ω
    change (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (X k ω) - Z ω =
      (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, G ((shiftPath 1)^[k] (path ω)) -
        (μ[G | MeasurableSpace.invariants (shiftPath 1)]) (path ω)
    have hterm : ∀ k : ℕ, G ((shiftPath 1)^[k] (path ω)) = g (X k ω) := by
      intro k
      rw [shiftPath_iterate]
      simp [G, path, shiftPath]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ (hterm k).symm
  have hZ_L1 : Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g (X k ω) - Z ω) 1 P)
      atTop (𝓝 0) := by
    refine hL1_state.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    exact (hL1_eq n).symm
  have hZ_erg : Ergodic (shiftPath 1) μ → Z =ᵐ[P] fun _ ↦ ∫ ω, g (X 0 ω) ∂P := by
    intro hErg
    have hcond_mean : μ[G | MeasurableSpace.invariants (shiftPath 1)] =ᵐ[μ]
        fun _ ↦ ∫ x, G x ∂μ :=
      Ergodic.condExp_invariants_ae_eq hErg hG_int
    have h1 : Z =ᵐ[P] fun _ ↦ ∫ x, G x ∂μ := by
      filter_upwards [ae_of_ae_map hpath hcond_mean] with ω hω
      simpa [Z, path] using hω
    have h2 : ∫ x, G x ∂μ = ∫ ω, g (X 0 ω) ∂P := by
      have h := integral_map (μ := P) (φ := path) hpath hG_meas.aestronglyMeasurable
      simpa [G, path] using h
    filter_upwards [h1] with ω hω
    rw [hω, h2]
  refine ⟨Z, hZ_int, hZ_mean, hZ_ae, hZ_L1, ?_⟩
  intro hErg
  simpa [μ, path] using hZ_erg hErg

end Targets

end Kallenberg.Internal.ErgodicTheory
