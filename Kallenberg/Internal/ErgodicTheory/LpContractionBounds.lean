/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsContractions
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Auxiliary results: The condition on L¹ alone: truncation lemma, L^p bounds on L¹

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.L1LinftyContractions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S}

/-- For a positive operator on `L^p`, `|T f| ≤ T |f|`. -/
theorem abs_map_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {T : Lp ℝ p μ →L[ℝ] Lp ℝ p μ}
    (hT : IsPositiveLpContraction T) (f : Lp ℝ p μ) : |T f| ≤ T |f| := by
  have hmono := (monotone_iff_map_nonneg T).2 hT.nonneg
  refine abs_le'.2 ⟨hmono (le_abs_self f), ?_⟩
  rw [← map_neg]
  exact hmono (neg_le_abs f)

variable {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- Under the condition on `L¹` alone, if `f ≤ c` almost everywhere with `c ≥ 0`, then
`T f ≤ c` almost everywhere. -/
theorem ae_map_le_of_ae_le (hT : IsPositiveL1LinftyContractionOnL1 T) (f : Lp ℝ 1 μ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ s ∂μ, f s ≤ c) :
    ∀ᵐ s ∂μ, T f s ≤ c := by
  have hmono := (monotone_iff_map_nonneg T).2 hT.toIsPositiveLpContraction.nonneg
  have hf_pos : f ≤ Lp.posPart f := by
    rw [← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_posPart f] with s hs
    rw [hs]
    exact le_max_left _ _
  have hle : T f ≤ T (Lp.posPart f) := hmono hf_pos
  have hpos_bound : ∀ᵐ s ∂μ, ‖(Lp.posPart f : S → ℝ) s‖ ≤ c := by
    filter_upwards [h, Lp.coeFn_posPart f] with s hs hpos
    rw [hpos]
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le hs hc
  have hTbound : eLpNorm (T (Lp.posPart f)) ∞ μ ≤ ENNReal.ofReal c := by
    calc eLpNorm (T (Lp.posPart f)) ∞ μ
        ≤ eLpNorm (Lp.posPart f) ∞ μ := hT.eLpNorm_top_le _
      _ = eLpNormEssSup (Lp.posPart f : S → ℝ) μ :=
          eLpNorm_exponent_top (Lp.aestronglyMeasurable _)
      _ ≤ ENNReal.ofReal c := eLpNormEssSup_le_of_ae_bound hpos_bound
  have hT_le : ∀ᵐ s ∂μ, (T (Lp.posPart f) : S → ℝ) s ≤ c := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable (T (Lp.posPart f)))] at hTbound
    filter_upwards [ae_le_eLpNormEssSup (f := (T (Lp.posPart f) : S → ℝ)) (μ := μ)] with s hs
    rw [Real.enorm_eq_ofReal_abs] at hs
    have hc' : |(T (Lp.posPart f) : S → ℝ) s| ≤ c :=
      (ENNReal.ofReal_le_ofReal_iff hc).mp (hs.trans hTbound)
    exact (le_abs_self _).trans hc'
  filter_upwards [(Lp.coeFn_le (T f) (T (Lp.posPart f))).mpr hle, hT_le] with s hle_s hT_s
  exact hle_s.trans hT_s

/-- Under the condition on `L¹` alone, the iterates of `T` preserve an almost everywhere upper
bound with nonnegative constant. -/
theorem ae_iterate_map_le_of_ae_le (hT : IsPositiveL1LinftyContractionOnL1 T) (f : Lp ℝ 1 μ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ᵐ s ∂μ, f s ≤ c) (n : ℕ) :
    ∀ᵐ s ∂μ, (T^[n] f : Lp ℝ 1 μ) s ≤ c := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ae_map_le_of_ae_le hT (T^[n] f) hc ih

/-- The operator on `L¹` of a positive `L¹`-`L^∞`-contraction satisfies the weaker condition on `L¹`
alone. The measure is arbitrary. -/
theorem isPositiveL1LinftyContractionOnL1_of_isPositiveL1LinftyContraction
    {T : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Lp ℝ p μ →L[ℝ] Lp ℝ p μ} (hT : IsPositiveL1LinftyContraction T) :
    IsPositiveL1LinftyContractionOnL1 (T 1) := by
  refine ⟨hT.isPositiveLpContraction 1, ?_⟩
  intro f
  by_cases htop : eLpNorm f ∞ μ = ∞
  · rw [htop]
    exact le_top
  · have hmem : MemLp (f : S → ℝ) ∞ μ := by
      show eLpNorm (f : S → ℝ) ∞ μ < ∞
      exact lt_top_iff_ne_top.mpr htop
    let g : Lp ℝ ∞ μ := hmem.toLp (f : S → ℝ)
    have hfg : f =ᵐ[μ] g := (MemLp.coeFn_toLp hmem).symm
    have hnorm : ‖T ∞ g‖ ≤ ‖g‖ := (hT.isPositiveLpContraction ∞).norm_le g
    rw [Lp.norm_def, Lp.norm_def] at hnorm
    have hle_g : eLpNorm (T ∞ g) ∞ μ ≤ eLpNorm g ∞ μ :=
      (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp hnorm
    calc eLpNorm (T 1 f) ∞ μ
        = eLpNorm (T ∞ g) ∞ μ := eLpNorm_congr_ae (hT.ae_eq 1 ∞ f g hfg)
      _ ≤ eLpNorm g ∞ μ := hle_g
      _ = eLpNorm f ∞ μ := (eLpNorm_congr_ae hfg).symm

/-- Check of `IsPositiveL1LinftyContractionOnL1`: if `μ` is finite, a positive `L¹`-contraction
satisfies the condition if and only if `T 1 ≤ 1`. By `exists_isPositiveL1LinftyContraction_of_onL1`,
it is then the action on `L¹` of a positive `L¹`-`L^∞`-contraction. -/
theorem isPositiveL1LinftyContractionOnL1_iff_map_const_one_le [IsFiniteMeasure μ] (hT : IsPositiveLpContraction T) :
    IsPositiveL1LinftyContractionOnL1 T ↔ T (Lp.const 1 μ (1 : ℝ)) ≤ Lp.const 1 μ (1 : ℝ) := by
  constructor
  · intro h
    have hconst : ∀ᵐ s ∂μ, (Lp.const 1 μ (1 : ℝ) : S → ℝ) s ≤ (1 : ℝ) := by
      filter_upwards [Lp.coeFn_const (α := S) 1 μ (1 : ℝ)] with s hs
      simpa using hs.le
    have hbound := ae_map_le_of_ae_le h (Lp.const 1 μ (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1) hconst
    have hbound' : (T (Lp.const 1 μ (1 : ℝ)) : S → ℝ) ≤ᵐ[μ] (Lp.const 1 μ (1 : ℝ) : S → ℝ) := by
      filter_upwards [hbound, Lp.coeFn_const (α := S) 1 μ (1 : ℝ)] with s hs hc
      rw [hc]
      exact hs
    exact (Lp.coeFn_le (T (Lp.const 1 μ (1 : ℝ))) (Lp.const 1 μ (1 : ℝ))).mp hbound'
  · intro h
    refine ⟨hT, ?_⟩
    intro f
    by_cases htop : eLpNorm f ∞ μ = ∞
    · rw [htop]
      exact le_top
    · let C : ℝ := (eLpNorm f ∞ μ).toReal
      have hC_nonneg : 0 ≤ C := ENNReal.toReal_nonneg
      have hC_ofReal : eLpNorm f ∞ μ = ENNReal.ofReal C := (ENNReal.ofReal_toReal htop).symm
      have hf_bound_ae : ∀ᵐ s ∂μ, |(f : S → ℝ) s| ≤ C := by
        have hf_ess : ∀ᵐ s ∂μ, ‖(f : S → ℝ) s‖ₑ ≤ eLpNormEssSup (f : S → ℝ) μ :=
          ae_le_eLpNormEssSup
        have hf_top : eLpNormEssSup (f : S → ℝ) μ = eLpNorm f ∞ μ :=
          (eLpNorm_exponent_top (Lp.aestronglyMeasurable f)).symm
        filter_upwards [hf_ess] with s hs
        rw [hf_top, hC_ofReal, Real.enorm_eq_ofReal_abs] at hs
        exact (ENNReal.ofReal_le_ofReal_iff hC_nonneg).mp hs
      have habs_le : |f| ≤ C • Lp.const 1 μ (1 : ℝ) := by
        rw [← Lp.coeFn_le]
        filter_upwards [Lp.coeFn_abs f, Lp.coeFn_smul C (Lp.const 1 μ (1 : ℝ)),
          Lp.coeFn_const (α := S) 1 μ (1 : ℝ), hf_bound_ae] with s habs hsmul hconst hbound_s
        rw [habs, hsmul]
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [hconst]
        simpa using hbound_s
      have hmono := (monotone_iff_map_nonneg T).2 hT.nonneg
      have hT_le : T |f| ≤ T (C • Lp.const 1 μ (1 : ℝ)) := hmono habs_le
      have hlin : T (C • Lp.const 1 μ (1 : ℝ)) = C • T (Lp.const 1 μ (1 : ℝ)) :=
        map_smul T C (Lp.const 1 μ (1 : ℝ))
      have hsmul_le : C • T (Lp.const 1 μ (1 : ℝ)) ≤ C • Lp.const 1 μ (1 : ℝ) := by
        rw [← Lp.coeFn_le]
        have hconst_le_ae : (T (Lp.const 1 μ (1 : ℝ)) : S → ℝ) ≤ᵐ[μ]
            (Lp.const 1 μ (1 : ℝ) : S → ℝ) := (Lp.coeFn_le _ _).mpr h
        filter_upwards [hconst_le_ae, Lp.coeFn_smul C (T (Lp.const 1 μ (1 : ℝ))),
          Lp.coeFn_smul C (Lp.const 1 μ (1 : ℝ))] with s hle hsmulT hsmulC
        rw [hsmulT, hsmulC]
        simp only [Pi.smul_apply, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hle hC_nonneg
      have hTf_le : |T f| ≤ C • Lp.const 1 μ (1 : ℝ) := by
        calc |T f| ≤ T |f| := abs_map_le hT f
          _ ≤ T (C • Lp.const 1 μ (1 : ℝ)) := hT_le
          _ = C • T (Lp.const 1 μ (1 : ℝ)) := hlin
          _ ≤ C • Lp.const 1 μ (1 : ℝ) := hsmul_le
      have hTf_bound : ∀ᵐ s ∂μ, ‖(T f : S → ℝ) s‖ ≤ C := by
        filter_upwards [(Lp.coeFn_le |T f| (C • Lp.const 1 μ (1 : ℝ))).mpr hTf_le,
          Lp.coeFn_abs (T f), Lp.coeFn_smul C (Lp.const 1 μ (1 : ℝ)),
          Lp.coeFn_const (α := S) 1 μ (1 : ℝ)] with s hle habs hsmul hconst
        rw [habs] at hle
        rw [hsmul] at hle
        simp only [Pi.smul_apply, smul_eq_mul] at hle
        rw [hconst] at hle
        rw [Real.norm_eq_abs]
        simpa using hle
      calc eLpNorm (T f) ∞ μ
          = eLpNormEssSup (T f : S → ℝ) μ := eLpNorm_exponent_top (Lp.aestronglyMeasurable (T f))
        _ ≤ ENNReal.ofReal C := eLpNormEssSup_le_of_ae_bound hTf_bound
        _ = eLpNorm f ∞ μ := hC_ofReal.symm

/-- Young's inequality in the form `q * a^(q-1) * x - x^q ≤ (q-1) * a^q` for `q > 1` and
`a, x ≥ 0`. -/
private lemma young_sub_rpow_le {q a x : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hx : 0 ≤ x) :
    q * a ^ (q - 1) * x - x ^ q ≤ (q - 1) * a ^ q := by
  have hq_pos : 0 < q := by linarith
  have hq_sub_pos : 0 < q - 1 := by linarith
  have hpq : Real.HolderConjugate q (q / (q - 1)) :=
    Real.HolderConjugate.conjExponent hq
  have hY := Real.young_inequality_of_nonneg hx (Real.rpow_nonneg ha (q - 1)) hpq
  have h_rpow : (a ^ (q - 1)) ^ (q / (q - 1)) = a ^ q := by
    rw [← Real.rpow_mul ha]
    congr 1
    field_simp [hq_sub_pos.ne']
  rw [h_rpow] at hY
  have hmul : q * (x * a ^ (q - 1)) ≤ q * (x ^ q / q + a ^ q / (q / (q - 1))) :=
    mul_le_mul_of_nonneg_left hY hq_pos.le
  have hright : q * (x ^ q / q + a ^ q / (q / (q - 1))) = x ^ q + (q - 1) * a ^ q := by
    field_simp [hq_pos.ne', hq_sub_pos.ne']
  have hleft : q * (x * a ^ (q - 1)) = q * a ^ (q - 1) * x := by ring
  rw [hleft, hright] at hmul
  linarith

/-- If an inequality in a parameter `a ≥ 0` holds for all rational `a`, then it holds at the
real nonnegative `x` after taking the maximum over `a`. -/
private lemma rpow_le_of_forall_rat_mul_rpow_sub_le {q x y : ℝ} (hq : 1 < q) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (h : ∀ a : ℚ, 0 ≤ (a : ℝ) → q * (a : ℝ) ^ (q - 1) * x - y ≤ (q - 1) * (a : ℝ) ^ q) :
    x ^ q ≤ y := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simpa [Real.zero_rpow (by linarith : q ≠ 0)] using hy
  · obtain ⟨u, _, hu_mem, hu_tendsto⟩ :=
      Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt
        (Rat.cast_strictMono.monotone) hxpos
    have hu_pos : ∀ n : ℕ, 0 ≤ (u n : ℝ) := fun n => (hu_mem n).1.le
    have hle : ∀ n : ℕ,
        q * (u n : ℝ) ^ (q - 1) * x - (q - 1) * (u n : ℝ) ^ q ≤ y := by
      intro n
      have := h (u n) (hu_pos n)
      linarith
    have hc1 : Continuous fun a : ℝ => a ^ (q - 1) := Real.continuous_rpow_const (by linarith)
    have hc2 : Continuous fun a : ℝ => a ^ q := Real.continuous_rpow_const (by linarith)
    have hcont : Continuous fun a : ℝ => q * a ^ (q - 1) * x - (q - 1) * a ^ q :=
      (continuous_const.mul hc1 |>.mul continuous_const).sub (continuous_const.mul hc2)
    have hlim : Tendsto (fun n : ℕ => q * (u n : ℝ) ^ (q - 1) * x - (q - 1) * (u n : ℝ) ^ q)
        atTop (𝓝 (q * x ^ (q - 1) * x - (q - 1) * x ^ q)) :=
      (hcont.tendsto x).comp hu_tendsto
    have hbound := le_of_tendsto' hlim hle
    have hxrpow : x ^ (q - 1) * x = x ^ q := by
      calc x ^ (q - 1) * x = x ^ (q - 1) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ ((q - 1) + 1) := (Real.rpow_add hxpos (q - 1) 1).symm
        _ = x ^ q := by ring_nf
    have hsimp : q * x ^ (q - 1) * x - (q - 1) * x ^ q = x ^ q := by
      rw [mul_assoc, hxrpow]
      ring
    simpa [hsimp] using hbound

/-- [kallenberg2021], before Lemma 26.1: under the condition on `L¹` alone, `‖T f‖_p ≤ ‖f‖_p` for
every `p` in `[1, ∞]` and every `f` in `L¹`. The right-hand side is `∞` if `f` is not in `L^p`. -/
theorem eLpNorm_le_of_isPositiveL1LinftyContractionOnL1 (hT : IsPositiveL1LinftyContractionOnL1 T) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (f : Lp ℝ 1 μ) : eLpNorm (T f) p μ ≤ eLpNorm f p μ := by
  by_cases hp1 : p = 1
  · subst hp1
    have hnorm : ‖T f‖ ≤ ‖f‖ := hT.toIsPositiveLpContraction.norm_le f
    rw [Lp.norm_def, Lp.norm_def] at hnorm
    exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp hnorm
  by_cases hptop : p = ∞
  · subst hptop
    exact hT.eLpNorm_top_le f
  by_cases hfin : eLpNorm f p μ = ∞
  · rw [hfin]
    exact le_top
  have hp_one_lt : (1 : ℝ≥0∞) < p := lt_of_le_of_ne hp (Ne.symm hp1)
  have hp_ne_zero : p ≠ 0 := by
    intro h0
    rw [h0] at hp
    exact (not_le_of_gt zero_lt_one) hp
  let q : ℝ := p.toReal
  have hq_gt_one : 1 < q := by
    have := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp_one_lt
    simpa [q] using this
  have hfp_mem : MemLp (f : S → ℝ) p μ := by
    show eLpNorm (f : S → ℝ) p μ < ∞
    exact lt_top_iff_ne_top.mpr hfin
  have hG_mem : MemLp (fun s : S => ‖(f : S → ℝ) s‖ ^ q) 1 μ :=
    hfp_mem.norm_rpow hp_ne_zero hptop
  let F : Lp ℝ 1 μ := |f|
  let G : Lp ℝ 1 μ := hG_mem.toLp (fun s : S => ‖(f : S → ℝ) s‖ ^ q)
  have hF_abs : (F : S → ℝ) =ᵐ[μ] fun s => |(f : S → ℝ) s| := Lp.coeFn_abs f
  have hG_val : (G : S → ℝ) =ᵐ[μ] fun s => ‖(f : S → ℝ) s‖ ^ q :=
    MemLp.coeFn_toLp hG_mem
  have hF_nonneg : 0 ≤ F := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hF_abs] with s hs
    rw [hs]
    exact abs_nonneg _
  have hG_nonneg : 0 ≤ G := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [hG_val] with s hs
    rw [hs]
    exact Real.rpow_nonneg (norm_nonneg _) q
  have hTF_nonneg : 0 ≤ T F := hT.toIsPositiveLpContraction.nonneg F hF_nonneg
  have hTG_nonneg : 0 ≤ T G := hT.toIsPositiveLpContraction.nonneg G hG_nonneg
  have hae_rat : ∀ᵐ s ∂μ, ∀ a : ℚ, 0 ≤ (a : ℝ) →
      q * (a : ℝ) ^ (q - 1) * (T F : S → ℝ) s - (T G : S → ℝ) s ≤ (q - 1) * (a : ℝ) ^ q := by
    rw [ae_all_iff]
    intro a
    by_cases ha : 0 ≤ (a : ℝ)
    · let coeff : ℝ := q * (a : ℝ) ^ (q - 1)
      let c : ℝ := (q - 1) * (a : ℝ) ^ q
      have hc_nonneg : 0 ≤ c := by
        dsimp [c]
        exact mul_nonneg (sub_pos.mpr hq_gt_one).le (Real.rpow_nonneg ha q)
      let u : Lp ℝ 1 μ := coeff • F - G
      have hu_le : ∀ᵐ s ∂μ, (u : S → ℝ) s ≤ c := by
        filter_upwards [hF_abs, hG_val, Lp.coeFn_smul coeff F,
          Lp.coeFn_sub (coeff • F) G] with s hFabs hGval hsmul hsub
        have hFnn : 0 ≤ (F : S → ℝ) s := by
          rw [hFabs]
          exact abs_nonneg _
        have hG_eq : (G : S → ℝ) s = (F : S → ℝ) s ^ q := by
          rw [hGval, hFabs, Real.norm_eq_abs]
        have hy := young_sub_rpow_le hq_gt_one ha hFnn
        rw [hsub]
        simp only [Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul, hG_eq]
        simpa [coeff, c] using hy
      have hT_u := ae_map_le_of_ae_le hT u hc_nonneg hu_le
      have hTval : (T u : S → ℝ) =ᵐ[μ] fun s =>
          coeff * (T F : S → ℝ) s - (T G : S → ℝ) s := by
        have hTeq : T u = coeff • T F - T G := by
          simp [u]
        rw [hTeq]
        filter_upwards [Lp.coeFn_smul coeff (T F), Lp.coeFn_sub (coeff • T F) (T G)] with s hsmul hsub
        rw [hsub]
        simp only [Pi.sub_apply, hsmul, Pi.smul_apply, smul_eq_mul]
      have hpoint : ∀ᵐ s ∂μ, coeff * (T F : S → ℝ) s - (T G : S → ℝ) s ≤ c := by
        filter_upwards [hT_u, hTval] with s hle hval
        rwa [hval] at hle
      filter_upwards [hpoint] with s hs _
      simpa [coeff, c] using hs
    · exact Eventually.of_forall fun s h => (ha h).elim
  have hTf_bound : ∀ᵐ s ∂μ, |(T f : S → ℝ) s| ^ q ≤ (T G : S → ℝ) s := by
    have hle_lp : |T f| ≤ T F := abs_map_le hT.toIsPositiveLpContraction f
    have hle_abs : ∀ᵐ s ∂μ, |(T f : S → ℝ) s| ≤ (T F : S → ℝ) s := by
      filter_upwards [(Lp.coeFn_le |T f| (T F)).mpr hle_lp, Lp.coeFn_abs (T f)] with s hle habs
      rwa [habs] at hle
    filter_upwards [hae_rat, hF_abs, hG_val, hle_abs,
      (Lp.coeFn_nonneg (T F)).mpr hTF_nonneg, (Lp.coeFn_nonneg (T G)).mpr hTG_nonneg] with
        s hrat hFabs hGval hle_s hTFnn hTGnn
    have hG_eq : (G : S → ℝ) s = (F : S → ℝ) s ^ q := by
      rw [hGval, hFabs, Real.norm_eq_abs]
    have hTF_le : ((T F : S → ℝ) s) ^ q ≤ (T G : S → ℝ) s := by
      refine rpow_le_of_forall_rat_mul_rpow_sub_le hq_gt_one hTFnn hTGnn ?_
      intro a ha
      exact hrat a ha
    exact (Real.rpow_le_rpow (abs_nonneg _) hle_s (by linarith : (0 : ℝ) ≤ q)).trans hTF_le
  have hintegrand_le : ∀ᵐ s ∂μ, ‖(T f : S → ℝ) s‖ₑ ^ q ≤ ‖(T G : S → ℝ) s‖ₑ := by
    filter_upwards [hTf_bound, (Lp.coeFn_nonneg (T G)).mpr hTG_nonneg] with s hbound hTGnn
    have hLHS : ‖(T f : S → ℝ) s‖ₑ ^ q = ENNReal.ofReal (|(T f : S → ℝ) s| ^ q) := by
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith : (0 : ℝ) ≤ q)
    rw [hLHS, Real.enorm_eq_ofReal_abs, abs_of_nonneg hTGnn]
    exact ENNReal.ofReal_le_ofReal hbound
  have hG_integrand : ∀ᵐ s ∂μ, ‖(G : S → ℝ) s‖ₑ = ‖(f : S → ℝ) s‖ₑ ^ q := by
    filter_upwards [hG_val] with s hGs
    rw [hGs, Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith : (0 : ℝ) ≤ q)]
    congr 1
    rw [Real.enorm_eq_ofReal_abs, ← Real.norm_eq_abs]
  have hlintegral_le : ∫⁻ s, ‖(T f : S → ℝ) s‖ₑ ^ q ∂μ ≤ ∫⁻ s, ‖(f : S → ℝ) s‖ₑ ^ q ∂μ := by
    calc ∫⁻ s, ‖(T f : S → ℝ) s‖ₑ ^ q ∂μ
        ≤ ∫⁻ s, ‖(T G : S → ℝ) s‖ₑ ∂μ := lintegral_mono_ae hintegrand_le
      _ = eLpNorm (T G) 1 μ := (eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable (T G))).symm
      _ ≤ eLpNorm G 1 μ := by
            have hnorm : ‖T G‖ ≤ ‖G‖ := hT.toIsPositiveLpContraction.norm_le G
            rw [Lp.norm_def, Lp.norm_def] at hnorm
            exact (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).mp hnorm
      _ = ∫⁻ s, ‖(G : S → ℝ) s‖ₑ ∂μ := eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable G)
      _ = ∫⁻ s, ‖(f : S → ℝ) s‖ₑ ^ q ∂μ := lintegral_congr_ae hG_integrand
  have hformula_T := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ) (p := p)
    hp_ne_zero hptop (Lp.aestronglyMeasurable (T f))
  have hformula_f := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ) (p := p)
    hp_ne_zero hptop (Lp.aestronglyMeasurable f)
  rw [hformula_T, hformula_f]
  have hmono := ENNReal.rpow_le_rpow hlintegral_le (one_div_nonneg.mpr (by linarith : (0 : ℝ) ≤ q))
  simpa [q] using hmono

end Kallenberg.Internal.ErgodicTheory
