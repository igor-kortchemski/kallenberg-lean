/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Conditioning.ConditionalIndependence
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Auxiliary results ([kallenberg2021], 8.13)

Lemmas for the proofs of the statements of `Kallenberg.Conditioning.Basic`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.Conditioning

variable {Ω : Type*} {𝓕 𝓖 𝓗 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω}
  {P : @Measure Ω mΩ} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The centered `L²` space is monotone in the σ-field. -/
private theorem centeredL2_mono {𝓕 𝓕' : MeasurableSpace Ω} (h : 𝓕 ≤ 𝓕') :
    centeredL2 𝓕 P ≤ centeredL2 𝓕' P := by
  rintro f ⟨hmeas, hint, hintg⟩
  exact ⟨AEStronglyMeasurable.mono h hmeas, hint, hintg⟩

/-- Membership in `centeredL2` for a probability measure: measurability and zero integral. -/
private theorem mem_centeredL2_iff {𝓕 : MeasurableSpace Ω} {f : Lp ℝ 2 P} :
    f ∈ centeredL2 𝓕 P ↔ AEStronglyMeasurable[𝓕] f P ∧ ∫ ω, f ω ∂P = 0 := by
  constructor
  · rintro ⟨hmeas, hint, -⟩
    exact ⟨hmeas, hint⟩
  · rintro ⟨hmeas, hint⟩
    exact ⟨hmeas, hint, (Lp.memLp f).integrable (by norm_num)⟩

/-- On a centered `L²` function, the orthogonal projection onto the orthogonal complement of
`centeredL2 𝓖 P` is `f - P[f | 𝓖]`. -/
private theorem starProjection_centeredL2_orthogonal_eq_sub {𝓖 : MeasurableSpace Ω}
    (h𝓖 : 𝓖 ≤ mΩ) {f : Lp ℝ 2 P} (hf0 : ∫ ω, f ω ∂P = 0) :
    (centeredL2 𝓖 P)ᗮ.starProjection f =
      f - (condExpL2 ℝ ℝ h𝓖 f : Lp ℝ 2 P) := by
  let G : Submodule ℝ (Lp ℝ 2 P) := centeredL2 𝓖 P
  let g : Lp ℝ 2 P := (condExpL2 ℝ ℝ h𝓖 f : Lp ℝ 2 P)
  have hg_mem : g ∈ G := by
    refine mem_centeredL2_iff.mpr ⟨?_, ?_⟩
    · simpa [g] using aestronglyMeasurable_condExpL2 h𝓖 f
    · have h := integral_condExpL2_eq (E' := ℝ) (𝕜 := ℝ) h𝓖 f MeasurableSet.univ
        (measure_ne_top P Set.univ)
      simp only [setIntegral_univ] at h
      simpa [g, hf0] using h
  have hfg_orth : f - g ∈ Gᗮ := by
    intro w hw
    rw [inner_sub_right, real_inner_comm g w, real_inner_comm f w]
    have hgw : ⟪g, w⟫ = ⟪f, w⟫ := by
      simpa [g] using inner_condExpL2_eq_inner_fun (𝕜 := ℝ) h𝓖 f w hw.1
    rw [hgw, sub_self]
  have hg_orth : g ∈ Gᗮᗮ := (Submodule.le_orthogonal_orthogonal (K := G)) hg_mem
  have h := Submodule.eq_starProjection_of_mem_orthogonal' (K := Gᗮ) (u := f) (v := f - g) (z := g)
    hfg_orth hg_orth (by abel)
  simpa [G, g] using h

/-- The constant `1` as an element of `L²`. -/
private noncomputable def oneLp (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) [IsFiniteMeasure P] :
    Lp ℝ 2 P :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)

/-- The integral of `oneLp` is `1` for a probability measure. -/
private theorem integral_oneLp :
    ∫ ω, oneLp mΩ P ω ∂P = 1 := by
  rw [oneLp, integral_congr_ae indicatorConstLp_coeFn]
  simp

/-- Conditional expectation of `oneLp` is `oneLp`. -/
private theorem condExpL2_oneLp {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ mΩ) :
    (condExpL2 ℝ ℝ h𝓖 (oneLp mΩ P) : Lp ℝ 2 P) = oneLp mΩ P := by
  rw [oneLp]
  exact condExpL2_indicator_of_measurable h𝓖 MeasurableSet.univ (measure_ne_top P Set.univ) (1 : ℝ)

/-- Centering at `oneLp` does not change the projection onto `(centeredL2 𝓖 P)ᗮ`. -/
private theorem sub_smul_oneLp_condExpL2_eq {𝓖 : MeasurableSpace Ω}
    (h𝓖 : 𝓖 ≤ mΩ) (u : Lp ℝ 2 P) :
    (u - (∫ ω, u ω ∂P) • oneLp mΩ P) -
        (condExpL2 ℝ ℝ h𝓖 (u - (∫ ω, u ω ∂P) • oneLp mΩ P) : Lp ℝ 2 P) =
      u - (condExpL2 ℝ ℝ h𝓖 u : Lp ℝ 2 P) := by
  set c : ℝ := ∫ ω, u ω ∂P
  have hone := condExpL2_oneLp (P := P) h𝓖
  have hmap : (condExpL2 ℝ ℝ h𝓖 (u - c • oneLp mΩ P) : Lp ℝ 2 P) =
      (condExpL2 ℝ ℝ h𝓖 u : Lp ℝ 2 P) - c • oneLp mΩ P := by
    have h1 : condExpL2 ℝ ℝ h𝓖 (u - c • oneLp mΩ P) =
        condExpL2 ℝ ℝ h𝓖 u - condExpL2 ℝ ℝ h𝓖 (c • oneLp mΩ P) := by
      rw [map_sub]
    have h2 : condExpL2 ℝ ℝ h𝓖 (c • oneLp mΩ P) = c • condExpL2 ℝ ℝ h𝓖 (oneLp mΩ P) := by
      rw [map_smul]
    have h3 : ((condExpL2 ℝ ℝ h𝓖 (u - c • oneLp mΩ P) : Lp ℝ 2 P)) =
        ((condExpL2 ℝ ℝ h𝓖 u - condExpL2 ℝ ℝ h𝓖 (c • oneLp mΩ P)) : Lp ℝ 2 P) := by
      rw [h1]; rfl
    rw [h3, h2]
    simp [hone]
  rw [hmap]
  abel

/-- `1_A - P(A)` belongs to `centeredL2 𝓕 P` for every `𝓕`-measurable set `A`. -/
private theorem indLp_sub_integral_smul_oneLp_mem_centeredL2
    {𝓕 : MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ) {s : Set Ω} (hs : MeasurableSet[𝓕] s) :
    indicatorConstLp 2 (h𝓕 s hs) (measure_ne_top P s) (1 : ℝ) -
      (∫ ω, (indicatorConstLp 2 (h𝓕 s hs) (measure_ne_top P s) (1 : ℝ)) ω ∂P) •
        oneLp mΩ P ∈ centeredL2 𝓕 P := by
  set u : Lp ℝ 2 P := indicatorConstLp 2 (h𝓕 s hs) (measure_ne_top P s) (1 : ℝ)
  refine mem_centeredL2_iff.mpr ⟨?_, ?_⟩
  · have hu_meas : AEStronglyMeasurable[𝓕] u P := by
      simpa [u] using (mem_lpMeas_iff_aestronglyMeasurable (m := 𝓕) (m0 := mΩ) (μ := P)).mp
        (mem_lpMeas_indicatorConstLp (F := ℝ) (𝕜 := ℝ) (p := 2) (μ := P) h𝓕 hs
          (measure_ne_top P s) (c := (1 : ℝ)))
    have hone_meas : AEStronglyMeasurable[𝓕] (oneLp mΩ P) P := by
      simpa [oneLp] using (mem_lpMeas_iff_aestronglyMeasurable (m := 𝓕) (m0 := mΩ) (μ := P)).mp
        (mem_lpMeas_indicatorConstLp (F := ℝ) (𝕜 := ℝ) (p := 2) (μ := P) h𝓕 MeasurableSet.univ
          (measure_ne_top P Set.univ) (c := (1 : ℝ)))
    have hcsmul : AEStronglyMeasurable[𝓕] ((∫ ω, u ω ∂P) • oneLp mΩ P) P :=
      (hone_meas.const_smul (∫ ω, u ω ∂P)).congr
        (Lp.coeFn_smul (∫ ω, u ω ∂P) (oneLp mΩ P)).symm
    exact (hu_meas.sub hcsmul).congr (Lp.coeFn_sub u ((∫ ω, u ω ∂P) • oneLp mΩ P)).symm
  · set c : ℝ := ∫ ω, u ω ∂P
    have hu_int : Integrable u P := (Lp.memLp u).integrable (by norm_num)
    have hone_intg : Integrable (oneLp mΩ P) P := (Lp.memLp _).integrable (by norm_num)
    have hfun : (⇑(u - c • oneLp mΩ P)) =ᵐ[P] fun ω => u ω - c * (oneLp mΩ P) ω := by
      filter_upwards [Lp.coeFn_sub u (c • oneLp mΩ P),
        Lp.coeFn_smul c (oneLp mΩ P)] with ω h1 h2
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
    rw [integral_congr_ae hfun]
    rw [integral_sub hu_int (hone_intg.const_mul c), integral_const_mul, integral_oneLp]
    simp [c]

/-- Conditional orthogonality of the centered `L²` spaces implies conditional independence
(`[kallenberg2021]`, Theorem 8.9). -/
private theorem condIndepField_of_condOrthogonal
    (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) (h𝓗 : 𝓗 ≤ mΩ)
    (h : (centeredL2 𝓖 P).CondOrthogonal (centeredL2 (𝓕 ⊔ 𝓖) P) (centeredL2 𝓗 P)) :
    CondIndepField 𝓖 𝓕 𝓗 P := by
  rw [condIndepField_iff_condExp_sup_ae_eq h𝓕 h𝓖 h𝓗]
  intro H hH
  have hSup : 𝓕 ⊔ 𝓖 ≤ mΩ := sup_le h𝓕 h𝓖
  have hgm : AEStronglyMeasurable[𝓕 ⊔ 𝓖] (P⟦H | 𝓖⟧) P :=
    StronglyMeasurable.aestronglyMeasurable
      ((stronglyMeasurable_condExp (m := 𝓖) (m₀ := mΩ) (μ := P)
        (f := H.indicator fun _ => (1 : ℝ))).mono le_sup_right)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hSup (integrable_indicator_one (h𝓗 H hH))
    (fun _ _ _ => integrable_condExp.integrableOn) (fun A hA hAfin => ?_) hgm).symm
  have hA_ne : P A ≠ ∞ := hAfin.ne
  let u : Lp ℝ 2 P := indicatorConstLp 2 (hSup A hA) hA_ne (1 : ℝ)
  let v : Lp ℝ 2 P := indicatorConstLp 2 (h𝓗 H hH) (measure_ne_top P H) (1 : ℝ)
  let f : Lp ℝ 2 P := u - (∫ ω, u ω ∂P) • oneLp mΩ P
  let h' : Lp ℝ 2 P := v - (∫ ω, v ω ∂P) • oneLp mΩ P
  have hf_mem : f ∈ centeredL2 (𝓕 ⊔ 𝓖) P := by
    simpa [f, u] using indLp_sub_integral_smul_oneLp_mem_centeredL2 (P := P) hSup hA
  have hh_mem : h' ∈ centeredL2 𝓗 P := by
    simpa [h', v] using indLp_sub_integral_smul_oneLp_mem_centeredL2 (P := P) h𝓗 hH
  have hf0 : ∫ ω, f ω ∂P = 0 := (mem_centeredL2_iff.mp hf_mem).2
  have hh0 : ∫ ω, h' ω ∂P = 0 := (mem_centeredL2_iff.mp hh_mem).2
  have horth := h f hf_mem h' hh_mem
  have hproj_f : (centeredL2 𝓖 P)ᗮ.starProjection f =
      u - (condExpL2 ℝ ℝ h𝓖 u : Lp ℝ 2 P) := by
    rw [starProjection_centeredL2_orthogonal_eq_sub h𝓖 hf0]
    simpa [f, u] using sub_smul_oneLp_condExpL2_eq (P := P) h𝓖 u
  have hproj_h : (centeredL2 𝓖 P)ᗮ.starProjection h' =
      v - (condExpL2 ℝ ℝ h𝓖 v : Lp ℝ 2 P) := by
    rw [starProjection_centeredL2_orthogonal_eq_sub h𝓖 hh0]
    simpa [h', v] using sub_smul_oneLp_condExpL2_eq (P := P) h𝓖 v
  rw [hproj_f, hproj_h] at horth
  have hzero : ⟪(condExpL2 ℝ ℝ h𝓖 u : Lp ℝ 2 P),
      v - (condExpL2 ℝ ℝ h𝓖 v : Lp ℝ 2 P)⟫ = 0 := by
    rw [inner_sub_right]
    have h1 : ⟪(condExpL2 ℝ ℝ h𝓖 u : Lp ℝ 2 P), v⟫ =
        ⟪u, (condExpL2 ℝ ℝ h𝓖 v : Lp ℝ 2 P)⟫ := by
      simpa using inner_condExpL2_left_eq_right (E := ℝ) (𝕜 := ℝ) h𝓖 (f := u) (g := v)
    have h2 : ⟪(condExpL2 ℝ ℝ h𝓖 u : Lp ℝ 2 P),
        (condExpL2 ℝ ℝ h𝓖 v : Lp ℝ 2 P)⟫ =
        ⟪u, (condExpL2 ℝ ℝ h𝓖 v : Lp ℝ 2 P)⟫ := by
      simpa using inner_condExpL2_eq_inner_fun (E := ℝ) (𝕜 := ℝ) h𝓖 u
        (condExpL2 ℝ ℝ h𝓖 v : Lp ℝ 2 P) (aestronglyMeasurable_condExpL2 h𝓖 v)
    rw [h1, h2, sub_self]
  rw [inner_sub_left, hzero, sub_zero] at horth
  have hinner2 : ⟪u, v⟫ = ⟪u, (condExpL2 ℝ ℝ h𝓖 v : Lp ℝ 2 P)⟫ := by
    rw [inner_sub_right] at horth
    exact sub_eq_zero.mp horth
  have hπv_cond : (condExpL2 ℝ ℝ h𝓖 v : Lp ℝ 2 P) =ᵐ[P] P[fun ω => v ω | 𝓖] := by
    have hmem := (Lp.memLp v).condExpL2_ae_eq_condExp (E := ℝ) (𝕜 := ℝ) h𝓖
    rwa [Lp.toLp_coeFn] at hmem
  have hπv : (condExpL2 ℝ ℝ h𝓖 v : Lp ℝ 2 P) =ᵐ[P] P⟦H | 𝓖⟧ := by
    refine hπv_cond.trans ?_
    simp only [v]
    exact condExp_congr_ae indicatorConstLp_coeFn
  calc
    ∫ x in A, (P⟦H | 𝓖⟧) x ∂P
        = ∫ x in A, (condExpL2 ℝ ℝ h𝓖 v : Lp ℝ 2 P) x ∂P :=
          (setIntegral_congr_ae (hSup A hA) (hπv.mono fun x hx _ => hx)).symm
    _ = ⟪u, (condExpL2 ℝ ℝ h𝓖 v : Lp ℝ 2 P)⟫ :=
          (L2.inner_indicatorConstLp_one (𝕜 := ℝ) (hSup A hA) hA_ne _).symm
    _ = ⟪u, v⟫ := hinner2.symm
    _ = ∫ x in A, v x ∂P := L2.inner_indicatorConstLp_one (𝕜 := ℝ) (hSup A hA) hA_ne v
    _ = ∫ x in A, H.indicator (fun _ => (1 : ℝ)) x ∂P := by
          have hv_eq : (v : Ω → ℝ) =ᵐ[P] H.indicator (fun _ => (1 : ℝ)) := by
            simpa [v] using indicatorConstLp_coeFn
          exact setIntegral_congr_ae (hSup A hA) (hv_eq.mono fun x hx _ => hx)

/-- Integrability of an `𝓗`-simple function for a probability measure on a larger σ-field. -/
private theorem simpleFunc_integrable_of_le
    (h𝓗 : 𝓗 ≤ mΩ) (s : @SimpleFunc Ω 𝓗 ℝ) : Integrable (fun ω => s ω) P := by
  obtain ⟨C, hC⟩ := @SimpleFunc.exists_forall_norm_le Ω ℝ 𝓗 _ s
  have hmeas : AEStronglyMeasurable (fun ω => s ω) P :=
    StronglyMeasurable.aestronglyMeasurable ((SimpleFunc.stronglyMeasurable s).mono h𝓗)
  exact Integrable.of_bound hmeas C (Filter.Eventually.of_forall fun ω => hC ω)

/-- Conditional independence gives equality of conditional expectations of an `𝓗`-simple
function with respect to `𝓕 ⊔ 𝓖` and `𝓖`. -/
private theorem condExp_simpleFunc_eq
    (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) (h𝓗 : 𝓗 ≤ mΩ)
    (hCI : CondIndepField 𝓖 𝓕 𝓗 P) (s : @SimpleFunc Ω 𝓗 ℝ) :
    MeasureTheory.condExp (𝓕 ⊔ 𝓖) P (fun ω => s ω) =ᵐ[P]
      MeasureTheory.condExp 𝓖 P (fun ω => s ω) := by
  let motive : @SimpleFunc Ω 𝓗 ℝ → Prop := fun s =>
    MeasureTheory.condExp (𝓕 ⊔ 𝓖) P (fun ω => s ω) =ᵐ[P]
      MeasureTheory.condExp 𝓖 P (fun ω => s ω)
  change motive s
  refine @SimpleFunc.induction Ω ℝ 𝓗 _ (motive := motive) ?_ ?_ s
  · intro c t ht
    let pw : @SimpleFunc Ω 𝓗 ℝ :=
      @SimpleFunc.piecewise Ω ℝ 𝓗 t ht (@SimpleFunc.const Ω ℝ 𝓗 c) (@SimpleFunc.const Ω ℝ 𝓗 0)
    change MeasureTheory.condExp (𝓕 ⊔ 𝓖) P (fun ω => pw ω) =ᵐ[P]
      MeasureTheory.condExp 𝓖 P (fun ω => pw ω)
    have h8 : P⟦t | 𝓕 ⊔ 𝓖⟧ =ᵐ[P] P⟦t | 𝓖⟧ :=
      (condIndepField_iff_condExp_sup_ae_eq h𝓕 h𝓖 h𝓗).mp hCI t ht
    have hfun : (fun ω => pw ω) = c • (t.indicator fun _ => (1 : ℝ)) := by
      ext ω; by_cases hω : ω ∈ t <;> simp [pw, SimpleFunc.coe_piecewise, hω]
    rw [hfun]
    calc
      MeasureTheory.condExp (𝓕 ⊔ 𝓖) P (c • (t.indicator fun _ => (1 : ℝ)))
          =ᵐ[P] c • (MeasureTheory.condExp (𝓕 ⊔ 𝓖) P (t.indicator fun _ => (1 : ℝ))) :=
            MeasureTheory.condExp_smul c _ (𝓕 ⊔ 𝓖)
      _ =ᵐ[P] c • (MeasureTheory.condExp 𝓖 P (t.indicator fun _ => (1 : ℝ))) :=
            h8.const_smul c
      _ =ᵐ[P] MeasureTheory.condExp 𝓖 P (c • (t.indicator fun _ => (1 : ℝ))) :=
            (MeasureTheory.condExp_smul c _ 𝓖).symm
  · intro f g hdisj hf hg
    change MeasureTheory.condExp (𝓕 ⊔ 𝓖) P (fun ω => (f + g) ω) =ᵐ[P]
      MeasureTheory.condExp 𝓖 P (fun ω => (f + g) ω)
    have hf_int : Integrable (fun ω => f ω) P := simpleFunc_integrable_of_le h𝓗 f
    have hg_int : Integrable (fun ω => g ω) P := simpleFunc_integrable_of_le h𝓗 g
    have hadd : (fun ω => (f + g : @SimpleFunc Ω 𝓗 ℝ) ω) = (fun ω => f ω) + (fun ω => g ω) :=
      @SimpleFunc.coe_add Ω ℝ 𝓗 _ f g
    rw [hadd]
    calc
      MeasureTheory.condExp (𝓕 ⊔ 𝓖) P ((fun ω => f ω) + (fun ω => g ω))
          =ᵐ[P] MeasureTheory.condExp (𝓕 ⊔ 𝓖) P (fun ω => f ω) +
              MeasureTheory.condExp (𝓕 ⊔ 𝓖) P (fun ω => g ω) :=
            MeasureTheory.condExp_add hf_int hg_int (𝓕 ⊔ 𝓖)
      _ =ᵐ[P] MeasureTheory.condExp 𝓖 P (fun ω => f ω) +
              MeasureTheory.condExp 𝓖 P (fun ω => g ω) := hf.add hg
      _ =ᵐ[P] MeasureTheory.condExp 𝓖 P ((fun ω => f ω) + (fun ω => g ω)) :=
            (MeasureTheory.condExp_add hf_int hg_int 𝓖).symm

/-- Under conditional independence, the `L²` conditional expectations given `𝓕 ⊔ 𝓖` and given
`𝓖` agree on every `𝓗`-measurable `L²` function. -/
private theorem condExpL2_sup_eq_condExpL2
    (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) (h𝓗 : 𝓗 ≤ mΩ)
    (hCI : CondIndepField 𝓖 𝓕 𝓗 P) {f : Lp ℝ 2 P}
    (hf : AEStronglyMeasurable[𝓗] f P) :
    (condExpL2 ℝ ℝ (sup_le h𝓕 h𝓖) f : Lp ℝ 2 P) =
      (condExpL2 ℝ ℝ h𝓖 f : Lp ℝ 2 P) := by
  let g : Ω → ℝ := hf.mk f
  have hg_eq : (f : Ω → ℝ) =ᵐ[P] g := hf.ae_eq_mk
  have hg_meas : Measurable[𝓗] g := hf.measurable_mk
  have hg_sm : StronglyMeasurable[𝓗] g := hf.stronglyMeasurable_mk
  have hg_mem : MemLp g 2 P := MemLp.ae_eq hg_eq (Lp.memLp f)
  have hg_int : Integrable g P := hg_mem.integrable (by norm_num)
  have hsep : TopologicalSpace.SeparableSpace (Set.range g ∪ {0} : Set ℝ) :=
    hg_sm.separableSpace_range_union_singleton
  let s : ℕ → @SimpleFunc Ω 𝓗 ℝ := fun n =>
    @SimpleFunc.approxOn ℝ Ω _ _ _ 𝓗 g hg_meas (Set.range g ∪ {0} : Set ℝ) 0 (by simp) hsep n
  have hs_le : ∀ n ω, |s n ω| ≤ 2 * |g ω| := by
    intro n ω
    have h := @SimpleFunc.norm_approxOn_y₀_le Ω ℝ 𝓗 _ _ _ g hg_meas
      (Set.range g ∪ {0} : Set ℝ) 0 (by simp) hsep ω n
    have h' : |s n ω| ≤ |g ω| + |g ω| := by simpa [s, Real.norm_eq_abs] using h
    linarith
  have hs_tendsto : ∀ ω, Tendsto (fun n => s n ω) atTop (𝓝 (g ω)) := by
    intro ω
    exact @SimpleFunc.tendsto_approxOn ℝ Ω _ _ _ 𝓗 g hg_meas (Set.range g ∪ {0} : Set ℝ)
      0 (by simp) hsep ω (subset_closure (by simp))
  have hstep : ∀ n, condExpL1 (sup_le h𝓕 h𝓖) P (fun ω => s n ω) =
      condExpL1 h𝓖 P (fun ω => s n ω) := by
    intro n
    apply MeasureTheory.Lp.ext_iff.mpr
    calc
      (condExpL1 (sup_le h𝓕 h𝓖) P (fun ω => s n ω) : Ω → ℝ)
          =ᵐ[P] P[fun ω => s n ω | 𝓕 ⊔ 𝓖] :=
            (condExp_ae_eq_condExpL1 (sup_le h𝓕 h𝓖) (fun ω => s n ω)).symm
      _ =ᵐ[P] P[fun ω => s n ω | 𝓖] := condExp_simpleFunc_eq h𝓕 h𝓖 h𝓗 hCI (s n)
      _ =ᵐ[P] (condExpL1 h𝓖 P (fun ω => s n ω) : Ω → ℝ) :=
            condExp_ae_eq_condExpL1 h𝓖 (fun ω => s n ω)
  have hbound_int : Integrable (fun ω => 2 * |g ω|) P := hg_int.abs.const_mul 2
  have hconv1 : Tendsto (fun n => condExpL1 (sup_le h𝓕 h𝓖) P (fun ω => s n ω)) atTop
      (𝓝 (condExpL1 (sup_le h𝓕 h𝓖) P g)) :=
    tendsto_condExpL1_of_dominated_convergence (sup_le h𝓕 h𝓖) (μ := P)
      (fs := fun n => fun ω => s n ω) (f := g) (bound_fs := fun ω => 2 * |g ω|)
      (fun n => (simpleFunc_integrable_of_le h𝓗 (s n)).1) hbound_int
      (fun n => Filter.Eventually.of_forall fun ω => hs_le n ω)
      (Filter.Eventually.of_forall hs_tendsto)
  have hconv2 : Tendsto (fun n => condExpL1 h𝓖 P (fun ω => s n ω)) atTop
      (𝓝 (condExpL1 h𝓖 P g)) :=
    tendsto_condExpL1_of_dominated_convergence h𝓖 (μ := P)
      (fs := fun n => fun ω => s n ω) (f := g) (bound_fs := fun ω => 2 * |g ω|)
      (fun n => (simpleFunc_integrable_of_le h𝓗 (s n)).1) hbound_int
      (fun n => Filter.Eventually.of_forall fun ω => hs_le n ω)
      (Filter.Eventually.of_forall hs_tendsto)
  have hlim_eq : condExpL1 (sup_le h𝓕 h𝓖) P g = condExpL1 h𝓖 P g :=
    tendsto_nhds_unique_of_eventuallyEq hconv1 hconv2
      (Filter.Eventually.of_forall hstep)
  have hcond_eq : P[fun ω => g ω | 𝓕 ⊔ 𝓖] =ᵐ[P] P[fun ω => g ω | 𝓖] := by
    calc
      P[fun ω => g ω | 𝓕 ⊔ 𝓖]
          =ᵐ[P] (condExpL1 (sup_le h𝓕 h𝓖) P g : Ω → ℝ) :=
            condExp_ae_eq_condExpL1 (sup_le h𝓕 h𝓖) g
      _ =ᵐ[P] (condExpL1 h𝓖 P g : Ω → ℝ) := by rw [hlim_eq]
      _ =ᵐ[P] P[fun ω => g ω | 𝓖] :=
            (condExp_ae_eq_condExpL1 h𝓖 g).symm
  have hcond_f : P[fun ω => f ω | 𝓕 ⊔ 𝓖] =ᵐ[P] P[fun ω => f ω | 𝓖] := by
    calc
      P[fun ω => f ω | 𝓕 ⊔ 𝓖] =ᵐ[P] P[fun ω => g ω | 𝓕 ⊔ 𝓖] := condExp_congr_ae hg_eq
      _ =ᵐ[P] P[fun ω => g ω | 𝓖] := hcond_eq
      _ =ᵐ[P] P[fun ω => f ω | 𝓖] := (condExp_congr_ae hg_eq).symm
  apply MeasureTheory.Lp.ext_iff.mpr
  calc
    (condExpL2 ℝ ℝ (sup_le h𝓕 h𝓖) f : Lp ℝ 2 P) =ᵐ[P] P[fun ω => f ω | 𝓕 ⊔ 𝓖] := by
      have hmem := (Lp.memLp f).condExpL2_ae_eq_condExp (E := ℝ) (𝕜 := ℝ) (sup_le h𝓕 h𝓖)
      rwa [Lp.toLp_coeFn] at hmem
    _ =ᵐ[P] P[fun ω => f ω | 𝓖] := hcond_f
    _ =ᵐ[P] (condExpL2 ℝ ℝ h𝓖 f : Lp ℝ 2 P) := by
      have hmem := (Lp.memLp f).condExpL2_ae_eq_condExp (E := ℝ) (𝕜 := ℝ) h𝓖
      rw [Lp.toLp_coeFn] at hmem
      exact hmem.symm

omit [IsProbabilityMeasure P] in
/-- A conditional expectation residual is orthogonal to the `𝓖`-conditional expectation. -/
private theorem inner_condExpL2_sub_eq_zero {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ mΩ)
    (u v : Lp ℝ 2 P) :
    ⟪(condExpL2 ℝ ℝ h𝓖 u : Lp ℝ 2 P),
      v - (condExpL2 ℝ ℝ h𝓖 v : Lp ℝ 2 P)⟫ = 0 := by
  rw [inner_sub_right]
  have h1 : ⟪(condExpL2 ℝ ℝ h𝓖 u : Lp ℝ 2 P), v⟫ =
      ⟪u, (condExpL2 ℝ ℝ h𝓖 v : Lp ℝ 2 P)⟫ := by
    simpa using inner_condExpL2_left_eq_right (E := ℝ) (𝕜 := ℝ) h𝓖 (f := u) (g := v)
  have h2 : ⟪(condExpL2 ℝ ℝ h𝓖 u : Lp ℝ 2 P),
      (condExpL2 ℝ ℝ h𝓖 v : Lp ℝ 2 P)⟫ =
      ⟪u, (condExpL2 ℝ ℝ h𝓖 v : Lp ℝ 2 P)⟫ := by
    simpa using inner_condExpL2_eq_inner_fun (E := ℝ) (𝕜 := ℝ) h𝓖 u
      (condExpL2 ℝ ℝ h𝓖 v : Lp ℝ 2 P) (aestronglyMeasurable_condExpL2 h𝓖 v)
  rw [h1, h2, sub_self]

/-- Conditional independence implies conditional orthogonality of the centered `L²` spaces, using
the centered space of `𝓕 ⊔ 𝓖` ([kallenberg2021], Theorem 8.13). -/
private theorem condOrthogonal_of_condIndepField
    (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) (h𝓗 : 𝓗 ≤ mΩ)
    (hCI : CondIndepField 𝓖 𝓕 𝓗 P) :
    (centeredL2 𝓖 P).CondOrthogonal (centeredL2 (𝓕 ⊔ 𝓖) P) (centeredL2 𝓗 P) := by
  intro f hf h hh
  have hf0 : ∫ ω, f ω ∂P = 0 := (mem_centeredL2_iff.mp hf).2
  have hh0 : ∫ ω, h ω ∂P = 0 := (mem_centeredL2_iff.mp hh).2
  rw [starProjection_centeredL2_orthogonal_eq_sub h𝓖 hf0,
    starProjection_centeredL2_orthogonal_eq_sub h𝓖 hh0]
  have hsup : 𝓕 ⊔ 𝓖 ≤ mΩ := sup_le h𝓕 h𝓖
  have h_eq : (condExpL2 ℝ ℝ hsup h : Lp ℝ 2 P) =
      (condExpL2 ℝ ℝ h𝓖 h : Lp ℝ 2 P) :=
    condExpL2_sup_eq_condExpL2 h𝓕 h𝓖 h𝓗 hCI (mem_centeredL2_iff.mp hh).1
  have hinner_f : ⟪f, h - (condExpL2 ℝ ℝ h𝓖 h : Lp ℝ 2 P)⟫ = 0 := by
    rw [← h_eq, inner_sub_right]
    have h1 : ⟪f, (condExpL2 ℝ ℝ hsup h : Lp ℝ 2 P)⟫ = ⟪f, h⟫ := by
      rw [real_inner_comm (condExpL2 ℝ ℝ hsup h : Lp ℝ 2 P) f, real_inner_comm h f]
      exact inner_condExpL2_eq_inner_fun (E := ℝ) (𝕜 := ℝ) hsup h f
        (mem_centeredL2_iff.mp hf).1
    rw [h1, sub_self]
  have hinner_pi : ⟪(condExpL2 ℝ ℝ h𝓖 f : Lp ℝ 2 P),
      h - (condExpL2 ℝ ℝ h𝓖 h : Lp ℝ 2 P)⟫ = 0 :=
    inner_condExpL2_sub_eq_zero h𝓖 f h
  rw [inner_sub_left, hinner_f, hinner_pi, sub_self]

/-- [kallenberg2021], Theorem 8.13, modified statement: the centered space of `𝓕 ⊔ 𝓖` is
conditionally orthogonal to that of `𝓗`. -/
theorem condIndepField_iff_condOrthogonal
    (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) (h𝓗 : 𝓗 ≤ mΩ) :
    CondIndepField 𝓖 𝓕 𝓗 P ↔
      (centeredL2 𝓖 P).CondOrthogonal (centeredL2 (𝓕 ⊔ 𝓖) P) (centeredL2 𝓗 P) :=
  ⟨condOrthogonal_of_condIndepField h𝓕 h𝓖 h𝓗, condIndepField_of_condOrthogonal h𝓕 h𝓖 h𝓗⟩

/-- [kallenberg2021], Theorem 8.13, the implication that holds without further conditions. -/
theorem CondIndepField.condOrthogonal (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) (h𝓗 : 𝓗 ≤ mΩ)
    (h : CondIndepField 𝓖 𝓕 𝓗 P) :
    (centeredL2 𝓖 P).CondOrthogonal (centeredL2 𝓕 P) (centeredL2 𝓗 P) := by
  intro f hf h' hh'
  exact condOrthogonal_of_condIndepField h𝓕 h𝓖 h𝓗 h f
    (centeredL2_mono (le_sup_left : 𝓕 ≤ 𝓕 ⊔ 𝓖) hf) h' hh'

private def cexX : Bool × Bool → ℝ := fun ω => if ω.1 then 1 else -1
private def cexY : Bool × Bool → ℝ := fun ω => if ω.2 then 1 else -1
private def cexZ : Bool × Bool → ℝ := fun ω => cexX ω * cexY ω
@[instance_reducible] private def cexF : MeasurableSpace (Bool × Bool) :=
  MeasurableSpace.comap cexX (⊤ : MeasurableSpace ℝ)
@[instance_reducible] private def cexG : MeasurableSpace (Bool × Bool) :=
  MeasurableSpace.comap cexZ (⊤ : MeasurableSpace ℝ)
@[instance_reducible] private def cexH : MeasurableSpace (Bool × Bool) :=
  MeasurableSpace.comap cexY (⊤ : MeasurableSpace ℝ)
private noncomputable def cexP : Measure (Bool × Bool) :=
  (4 : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Bool × Bool))

private def cexA : Set (Bool × Bool) := {ω | ω.1 = true}
private def cexB : Set (Bool × Bool) := {ω | ω.2 = true}
private def cexGset : Set (Bool × Bool) := {ω | cexZ ω = 1}

private instance cexP_isProbability : IsProbabilityMeasure cexP := by
  constructor
  unfold cexP
  rw [Measure.smul_apply, Measure.count_apply MeasurableSet.univ]
  simp [Set.encard_univ, ENat.card_eq_coe_fintype_card]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma cexP_integral (f : Bool × Bool → ℝ) :
    ∫ ω, f ω ∂cexP = (1/4) * ∑ ω, f ω := by
  unfold cexP
  rw [integral_smul_measure, integral_count]
  simp [ENNReal.toReal_inv]

private lemma cexP_setIntegral (S : Set (Bool × Bool)) (f : Bool × Bool → ℝ) :
    ∫ ω in S, f ω ∂cexP = (1/4) * ∑ ω, S.indicator f ω := by
  have h := integral_indicator (μ := cexP) (s := S) (f := f) (by measurability : MeasurableSet S)
  rw [← h, cexP_integral]

private lemma cex_sum_prod (f : Bool × Bool → ℝ) :
    ∑ ω : Bool × Bool, f ω =
      f (true, true) + f (true, false) + f (false, true) + f (false, false) := by
  simp [Fintype.sum_prod_type]
  ring

private lemma cexF_le : cexF ≤ (inferInstance : MeasurableSpace (Bool × Bool)) := by
  intro s hs
  rcases (MeasurableSpace.measurableSet_comap.mp hs) with ⟨T, -, rfl⟩
  measurability

private lemma cexG_le : cexG ≤ (inferInstance : MeasurableSpace (Bool × Bool)) := by
  intro s hs
  rcases (MeasurableSpace.measurableSet_comap.mp hs) with ⟨T, -, rfl⟩
  measurability

private lemma cexH_le : cexH ≤ (inferInstance : MeasurableSpace (Bool × Bool)) := by
  intro s hs
  rcases (MeasurableSpace.measurableSet_comap.mp hs) with ⟨T, -, rfl⟩
  measurability

private lemma cexZ_preimage_eq (T : Set ℝ) [Decidable ((1 : ℝ) ∈ T)]
    [Decidable ((-1 : ℝ) ∈ T)] :
    cexZ ⁻¹' T = (if (1 : ℝ) ∈ T then cexGset else ∅) ∪
      (if (-1 : ℝ) ∈ T then cexGsetᶜ else ∅) := by
  ext ω
  rcases ω with ⟨x, y⟩
  cases x <;> cases y <;> by_cases h1 : (1 : ℝ) ∈ T <;> by_cases hm : (-1 : ℝ) ∈ T <;>
    simp [cexZ, cexX, cexY, cexGset, h1, hm, show (-1 : ℝ) ≠ 1 by norm_num]

private lemma cexG_eq_generateFrom : cexG = MeasurableSpace.generateFrom {cexGset} := by
  apply le_antisymm
  · intro s hs
    classical
    rcases (MeasurableSpace.measurableSet_comap.mp hs) with ⟨T, -, rfl⟩
    rw [cexZ_preimage_eq T]
    by_cases h1 : (1 : ℝ) ∈ T <;> by_cases hm : (-1 : ℝ) ∈ T
    · simp only [h1, hm, ↓reduceIte]
      have : cexGset ∪ cexGsetᶜ = (Set.univ : Set (Bool × Bool)) := Set.union_compl_self _
      rw [this]
      exact MeasurableSet.univ
    · simp only [h1, hm, ↓reduceIte]
      simpa using MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton cexGset)
    · simp only [h1, hm, ↓reduceIte]
      have hc : MeasurableSet[MeasurableSpace.generateFrom {cexGset}] cexGsetᶜ :=
        (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton cexGset)).compl
      simpa using hc
    · simp only [h1, hm, ↓reduceIte]
      simp
  · apply MeasurableSpace.generateFrom_le
    intro s hs
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact (MeasurableSpace.measurableSet_comap).mpr ⟨{1}, trivial, rfl⟩

private lemma cexG_setIntegral_eq_of_eq_cexGset
    {f g : Bool × Bool → ℝ} (hf : Integrable f cexP) (hg : Integrable g cexP)
    (huniv : ∫ ω, f ω ∂cexP = ∫ ω, g ω ∂cexP)
    (hbasic : ∫ ω in cexGset, f ω ∂cexP = ∫ ω in cexGset, g ω ∂cexP)
    {s : Set (Bool × Bool)} (hs : MeasurableSet[cexG] s) :
    ∫ ω in s, f ω ∂cexP = ∫ ω in s, g ω ∂cexP := by
  have hgen : cexG = MeasurableSpace.generateFrom {cexGset} := cexG_eq_generateFrom
  have hpi : IsPiSystem ({cexGset} : Set (Set (Bool × Bool))) := IsPiSystem.singleton cexGset
  induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp
  | basic s hs =>
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact hbasic
  | compl s hs ih =>
      rw [setIntegral_compl (cexG_le s hs) hf, setIntegral_compl (cexG_le s hs) hg, ih, huniv]
  | iUnion s hd hs ih =>
      rw [integral_iUnion (fun i => cexG_le _ (hs i)) hd hf.integrableOn,
          integral_iUnion (fun i => cexG_le _ (hs i)) hd hg.integrableOn]
      exact tsum_congr ih

private lemma cex_condExp_indicator_eq_half
    {E : Set (Bool × Bool)}
    (hE_univ : ∑ ω : Bool × Bool, E.indicator (fun _ => (1 : ℝ)) ω = 2)
    (hE_G : ∑ ω : Bool × Bool, cexGset.indicator (E.indicator (fun _ => (1 : ℝ))) ω = 1) :
    cexP⟦E | cexG⟧ =ᵐ[cexP] fun _ => (1 / 2 : ℝ) := by
  have hf : Integrable (fun _ : Bool × Bool => (1 / 2 : ℝ)) cexP := integrable_const _
  have hg : Integrable (E.indicator (fun _ => (1 : ℝ))) cexP :=
    integrable_indicator_one (by measurability)
  have hsum_half_univ : ∑ ω : Bool × Bool, (1 / 2 : ℝ) = 2 := by
    rw [cex_sum_prod]; norm_num
  have huniv : ∫ ω, (1 / 2 : ℝ) ∂cexP = ∫ ω, E.indicator (fun _ => (1 : ℝ)) ω ∂cexP := by
    rw [cexP_integral, cexP_integral, hE_univ, hsum_half_univ]
  have hsum_G_half : ∑ ω : Bool × Bool, cexGset.indicator (fun _ => (1 / 2 : ℝ)) ω = 1 := by
    rw [cex_sum_prod]
    simp [cexGset, cexZ, cexX, cexY]
    norm_num
  have hbasic : ∫ ω in cexGset, (1 / 2 : ℝ) ∂cexP =
      ∫ ω in cexGset, E.indicator (fun _ => (1 : ℝ)) ω ∂cexP := by
    rw [cexP_setIntegral, cexP_setIntegral, hsum_G_half, hE_G]
  refine (ae_eq_condExp_of_forall_setIntegral_eq cexG_le hg
    (fun _ _ _ => (integrable_const (1 / 2 : ℝ)).integrableOn)
    (fun s hs _ => ?_) aestronglyMeasurable_const).symm
  simpa using cexG_setIntegral_eq_of_eq_cexGset hf hg huniv hbasic hs

private lemma cexA_measurable : MeasurableSet[cexF] cexA := by
  have h : cexA = cexX ⁻¹' ({1} : Set ℝ) := by
    ext ω; cases ω.1 <;> simp [cexA, cexX, show (-1 : ℝ) ≠ 1 by norm_num]
  rw [h]
  exact (MeasurableSpace.measurableSet_comap).mpr ⟨{1}, trivial, rfl⟩

private lemma cexB_measurable : MeasurableSet[cexH] cexB := by
  have h : cexB = cexY ⁻¹' ({1} : Set ℝ) := by
    ext ω; cases ω.2 <;> simp [cexB, cexY, show (-1 : ℝ) ≠ 1 by norm_num]
  rw [h]
  exact (MeasurableSpace.measurableSet_comap).mpr ⟨{1}, trivial, rfl⟩

private lemma cexGset_measurable : MeasurableSet[cexG] cexGset := by
  have h : cexGset = cexZ ⁻¹' ({1} : Set ℝ) := by
    ext ω; simp [cexGset]
  rw [h]
  exact (MeasurableSpace.measurableSet_comap).mpr ⟨{1}, trivial, rfl⟩

private lemma cexA_cond : cexP⟦cexA | cexG⟧ =ᵐ[cexP] fun _ => (1 / 2 : ℝ) := by
  refine cex_condExp_indicator_eq_half ?_ ?_ <;>
    rw [cex_sum_prod] <;> simp [cexA, cexGset, cexZ, cexX, cexY] <;> norm_num

private lemma cexB_cond : cexP⟦cexB | cexG⟧ =ᵐ[cexP] fun _ => (1 / 2 : ℝ) := by
  refine cex_condExp_indicator_eq_half ?_ ?_ <;>
    rw [cex_sum_prod] <;> simp [cexB, cexGset, cexZ, cexX, cexY] <;> norm_num

private lemma cex_not_condIndepField : ¬ CondIndepField cexG cexF cexH cexP := by
  intro hCI
  have hAB : cexP⟦cexA ∩ cexB | cexG⟧ =ᵐ[cexP]
      cexP⟦cexA | cexG⟧ * cexP⟦cexB | cexG⟧ :=
    hCI cexA cexB cexA_measurable cexB_measurable
  have hint_eq : ∫ ω in cexGset, (cexP⟦cexA ∩ cexB | cexG⟧) ω ∂cexP =
      ∫ ω in cexGset, (cexP⟦cexA | cexG⟧ * cexP⟦cexB | cexG⟧) ω ∂cexP :=
    setIntegral_congr_ae (by measurability : MeasurableSet cexGset)
      (hAB.mono fun x hx _ => hx)
  have hLHS : ∫ ω in cexGset, (cexP⟦cexA ∩ cexB | cexG⟧) ω ∂cexP = (1 / 4 : ℝ) := by
    rw [setIntegral_condExp cexG_le (integrable_indicator_one (by measurability))
      cexGset_measurable]
    rw [cexP_setIntegral, cex_sum_prod]
    simp [cexGset, cexA, cexB, cexZ, cexX, cexY]
    norm_num
  have hRHS : ∫ ω in cexGset, (cexP⟦cexA | cexG⟧ * cexP⟦cexB | cexG⟧) ω ∂cexP =
      (1 / 8 : ℝ) := by
    have hprod : (cexP⟦cexA | cexG⟧ * cexP⟦cexB | cexG⟧) =ᵐ[cexP] fun _ => (1 / 4 : ℝ) := by
      filter_upwards [cexA_cond, cexB_cond] with ω hA hB
      rw [Pi.mul_apply, hA, hB]
      norm_num
    rw [setIntegral_congr_ae (by measurability : MeasurableSet cexGset)
      (hprod.mono fun x hx _ => hx)]
    rw [cexP_setIntegral, cex_sum_prod]
    simp [cexGset, cexZ, cexX, cexY]
    norm_num
  rw [hLHS, hRHS] at hint_eq
  norm_num at hint_eq

private lemma cexX_memLp : MemLp cexX 2 cexP :=
  MemLp.of_bound (by measurability) 1 (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]
    rcases ω with ⟨x, y⟩
    cases x <;> norm_num [cexX])

private lemma cexY_memLp : MemLp cexY 2 cexP :=
  MemLp.of_bound (by measurability) 1 (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]
    rcases ω with ⟨x, y⟩
    cases y <;> norm_num [cexY])

private noncomputable def cexXlp : Lp ℝ 2 cexP := cexX_memLp.toLp cexX
private noncomputable def cexYlp : Lp ℝ 2 cexP := cexY_memLp.toLp cexY

private lemma cexXlp_ae_eq : (cexXlp : Bool × Bool → ℝ) =ᵐ[cexP] cexX := by
  simpa [cexXlp] using cexX_memLp.coeFn_toLp

private lemma cexYlp_ae_eq : (cexYlp : Bool × Bool → ℝ) =ᵐ[cexP] cexY := by
  simpa [cexYlp] using cexY_memLp.coeFn_toLp

private lemma cex_eq_of_comap_X {g : Bool × Bool → ℝ} (hg : Measurable[cexF] g)
    {ω₁ ω₂ : Bool × Bool} (hX : cexX ω₁ = cexX ω₂) : g ω₁ = g ω₂ := by
  by_contra hne
  have hS : MeasurableSet[cexF] {ω | g ω = g ω₁} :=
    hg (measurableSet_singleton (g ω₁))
  rcases (MeasurableSpace.measurableSet_comap.mp hS) with ⟨T, -, hT⟩
  have h1 : ω₁ ∈ cexX ⁻¹' T := by rw [hT]; rfl
  have h2 : ω₂ ∈ cexX ⁻¹' T := by
    change cexX ω₂ ∈ T
    rw [← hX]
    exact h1
  rw [hT] at h2
  exact hne h2.symm

private lemma cex_eq_of_comap_Y {g : Bool × Bool → ℝ} (hg : Measurable[cexH] g)
    {ω₁ ω₂ : Bool × Bool} (hY : cexY ω₁ = cexY ω₂) : g ω₁ = g ω₂ := by
  by_contra hne
  have hS : MeasurableSet[cexH] {ω | g ω = g ω₁} :=
    hg (measurableSet_singleton (g ω₁))
  rcases (MeasurableSpace.measurableSet_comap.mp hS) with ⟨T, -, hT⟩
  have h1 : ω₁ ∈ cexY ⁻¹' T := by rw [hT]; rfl
  have h2 : ω₂ ∈ cexY ⁻¹' T := by
    change cexY ω₂ ∈ T
    rw [← hY]
    exact h1
  rw [hT] at h2
  exact hne h2.symm

private lemma cex_centeredL2_F_eq_smul (f : Lp ℝ 2 cexP) (hf : f ∈ centeredL2 cexF cexP) :
    ∃ a : ℝ, f = a • cexXlp := by
  have hmeas : AEStronglyMeasurable[cexF] f cexP := (mem_centeredL2_iff.mp hf).1
  have hf0 : ∫ ω, f ω ∂cexP = 0 := (mem_centeredL2_iff.mp hf).2
  let g : Bool × Bool → ℝ := hmeas.mk f
  have hg_eq : (f : Bool × Bool → ℝ) =ᵐ[cexP] g := hmeas.ae_eq_mk
  have hg_meas : Measurable[cexF] g := hmeas.measurable_mk
  let a : ℝ := g (true, true)
  let b : ℝ := g (false, false)
  have hg_const : ∀ ω, g ω = if ω.1 then a else b := by
    intro ω
    by_cases hω : ω.1
    · have hX : cexX ω = cexX (true, true) := by simp [cexX, hω]
      have h := cex_eq_of_comap_X hg_meas hX
      simpa [a, hω] using h
    · have hX : cexX ω = cexX (false, false) := by simp [cexX, hω]
      have h := cex_eq_of_comap_X hg_meas hX
      simpa [b, hω] using h
  have hg0 : ∫ ω, g ω ∂cexP = 0 := by
    rw [← integral_congr_ae hg_eq]
    exact hf0
  have hsum_g : ∑ ω : Bool × Bool, g ω = 2 * (a + b) := by
    rw [cex_sum_prod]
    simp [hg_const]
    ring
  rw [cexP_integral, hsum_g] at hg0
  have hab : b = -a := by linarith
  have hg_mul : ∀ ω, g ω = a * cexX ω := by
    intro ω
    rw [hg_const ω, hab]
    by_cases hω : ω.1 <;> simp [cexX, hω]
  refine ⟨a, ?_⟩
  apply MeasureTheory.Lp.ext_iff.mpr
  have hsmul : (a • cexXlp : Lp ℝ 2 cexP) =ᵐ[cexP] fun ω => a * cexX ω := by
    filter_upwards [Lp.coeFn_smul a cexXlp, cexXlp_ae_eq] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  calc
    (f : Bool × Bool → ℝ) =ᵐ[cexP] g := hg_eq
    _ =ᵐ[cexP] fun ω => a * cexX ω := Filter.Eventually.of_forall hg_mul
    _ =ᵐ[cexP] (a • cexXlp : Lp ℝ 2 cexP) := hsmul.symm

private lemma cex_centeredL2_H_eq_smul (f : Lp ℝ 2 cexP) (hf : f ∈ centeredL2 cexH cexP) :
    ∃ a : ℝ, f = a • cexYlp := by
  have hmeas : AEStronglyMeasurable[cexH] f cexP := (mem_centeredL2_iff.mp hf).1
  have hf0 : ∫ ω, f ω ∂cexP = 0 := (mem_centeredL2_iff.mp hf).2
  let g : Bool × Bool → ℝ := hmeas.mk f
  have hg_eq : (f : Bool × Bool → ℝ) =ᵐ[cexP] g := hmeas.ae_eq_mk
  have hg_meas : Measurable[cexH] g := hmeas.measurable_mk
  let a : ℝ := g (true, true)
  let b : ℝ := g (false, false)
  have hg_const : ∀ ω, g ω = if ω.2 then a else b := by
    intro ω
    by_cases hω : ω.2
    · have hY : cexY ω = cexY (true, true) := by simp [cexY, hω]
      have h := cex_eq_of_comap_Y hg_meas hY
      simpa [a, hω] using h
    · have hY : cexY ω = cexY (false, false) := by simp [cexY, hω]
      have h := cex_eq_of_comap_Y hg_meas hY
      simpa [b, hω] using h
  have hg0 : ∫ ω, g ω ∂cexP = 0 := by
    rw [← integral_congr_ae hg_eq]
    exact hf0
  have hsum_g : ∑ ω : Bool × Bool, g ω = 2 * (a + b) := by
    rw [cex_sum_prod]
    simp [hg_const]
    ring
  rw [cexP_integral, hsum_g] at hg0
  have hab : b = -a := by linarith
  have hg_mul : ∀ ω, g ω = a * cexY ω := by
    intro ω
    rw [hg_const ω, hab]
    by_cases hω : ω.2 <;> simp [cexY, hω]
  refine ⟨a, ?_⟩
  apply MeasureTheory.Lp.ext_iff.mpr
  have hsmul : (a • cexYlp : Lp ℝ 2 cexP) =ᵐ[cexP] fun ω => a * cexY ω := by
    filter_upwards [Lp.coeFn_smul a cexYlp, cexYlp_ae_eq] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  calc
    (f : Bool × Bool → ℝ) =ᵐ[cexP] g := hg_eq
    _ =ᵐ[cexP] fun ω => a * cexY ω := Filter.Eventually.of_forall hg_mul
    _ =ᵐ[cexP] (a • cexYlp : Lp ℝ 2 cexP) := hsmul.symm

private lemma cex_setIntegral_Xlp_eq_zero {s : Set (Bool × Bool)} (hs : MeasurableSet[cexG] s) :
    ∫ ω in s, cexXlp ω ∂cexP = 0 := by
  have hf : Integrable (fun ω => cexXlp ω) cexP := (Lp.memLp cexXlp).integrable (by norm_num)
  have hg : Integrable (fun _ : Bool × Bool => (0 : ℝ)) cexP := integrable_zero _ _ _
  have huniv : ∫ ω, cexXlp ω ∂cexP = ∫ ω, (0 : ℝ) ∂cexP := by
    rw [integral_congr_ae (cexXlp_ae_eq), integral_zero]
    rw [cexP_integral, cex_sum_prod]
    simp [cexX]
  have hbasic : ∫ ω in cexGset, cexXlp ω ∂cexP = ∫ ω in cexGset, (0 : ℝ) ∂cexP := by
    rw [setIntegral_congr_ae (by measurability : MeasurableSet cexGset)
      ((cexXlp_ae_eq).mono fun x hx _ => hx)]
    rw [show ∫ ω in cexGset, (0 : ℝ) ∂cexP = 0 from by simp, cexP_setIntegral, cex_sum_prod]
    simp [cexGset, cexZ, cexX, cexY]
    norm_num
  simpa using cexG_setIntegral_eq_of_eq_cexGset hf hg huniv hbasic hs

private lemma cex_setIntegral_Ylp_eq_zero {s : Set (Bool × Bool)} (hs : MeasurableSet[cexG] s) :
    ∫ ω in s, cexYlp ω ∂cexP = 0 := by
  have hf : Integrable (fun ω => cexYlp ω) cexP := (Lp.memLp cexYlp).integrable (by norm_num)
  have hg : Integrable (fun _ : Bool × Bool => (0 : ℝ)) cexP := integrable_zero _ _ _
  have huniv : ∫ ω, cexYlp ω ∂cexP = ∫ ω, (0 : ℝ) ∂cexP := by
    rw [integral_congr_ae (cexYlp_ae_eq), integral_zero]
    rw [cexP_integral, cex_sum_prod]
    simp [cexY]
  have hbasic : ∫ ω in cexGset, cexYlp ω ∂cexP = ∫ ω in cexGset, (0 : ℝ) ∂cexP := by
    rw [setIntegral_congr_ae (by measurability : MeasurableSet cexGset)
      ((cexYlp_ae_eq).mono fun x hx _ => hx)]
    rw [show ∫ ω in cexGset, (0 : ℝ) ∂cexP = 0 from by simp, cexP_setIntegral, cex_sum_prod]
    simp [cexGset, cexZ, cexX, cexY]
    norm_num
  simpa using cexG_setIntegral_eq_of_eq_cexGset hf hg huniv hbasic hs

private lemma cex_condExpL2_X_eq_zero :
    (condExpL2 ℝ ℝ cexG_le cexXlp : Lp ℝ 2 cexP) = 0 := by
  have hf_int : Integrable (fun ω => cexXlp ω) cexP := (Lp.memLp cexXlp).integrable (by norm_num)
  have hcond : cexP[fun ω => cexXlp ω | cexG] =ᵐ[cexP] (0 : Bool × Bool → ℝ) := by
    have hzero : (fun _ : Bool × Bool => (0 : ℝ)) =ᵐ[cexP] cexP[fun ω => cexXlp ω | cexG] :=
      ae_eq_condExp_of_forall_setIntegral_eq cexG_le hf_int
        (fun _ _ _ => (integrable_const (0 : ℝ)).integrableOn)
        (fun s hs _ => by rw [integral_zero]; exact (cex_setIntegral_Xlp_eq_zero hs).symm)
        aestronglyMeasurable_const
    exact hzero.symm
  apply MeasureTheory.Lp.ext_iff.mpr
  have hmem := (Lp.memLp cexXlp).condExpL2_ae_eq_condExp (E := ℝ) (𝕜 := ℝ) cexG_le
  rw [Lp.toLp_coeFn] at hmem
  calc
    (condExpL2 ℝ ℝ cexG_le cexXlp : Lp ℝ 2 cexP)
        =ᵐ[cexP] cexP[fun ω => cexXlp ω | cexG] := hmem
    _ =ᵐ[cexP] (0 : Bool × Bool → ℝ) := hcond
    _ =ᵐ[cexP] (0 : Lp ℝ 2 cexP) := (Lp.coeFn_zero ℝ 2 cexP).symm

private lemma cex_condExpL2_Y_eq_zero :
    (condExpL2 ℝ ℝ cexG_le cexYlp : Lp ℝ 2 cexP) = 0 := by
  have hf_int : Integrable (fun ω => cexYlp ω) cexP := (Lp.memLp cexYlp).integrable (by norm_num)
  have hcond : cexP[fun ω => cexYlp ω | cexG] =ᵐ[cexP] (0 : Bool × Bool → ℝ) := by
    have hzero : (fun _ : Bool × Bool => (0 : ℝ)) =ᵐ[cexP] cexP[fun ω => cexYlp ω | cexG] :=
      ae_eq_condExp_of_forall_setIntegral_eq cexG_le hf_int
        (fun _ _ _ => (integrable_const (0 : ℝ)).integrableOn)
        (fun s hs _ => by rw [integral_zero]; exact (cex_setIntegral_Ylp_eq_zero hs).symm)
        aestronglyMeasurable_const
    exact hzero.symm
  apply MeasureTheory.Lp.ext_iff.mpr
  have hmem := (Lp.memLp cexYlp).condExpL2_ae_eq_condExp (E := ℝ) (𝕜 := ℝ) cexG_le
  rw [Lp.toLp_coeFn] at hmem
  calc
    (condExpL2 ℝ ℝ cexG_le cexYlp : Lp ℝ 2 cexP)
        =ᵐ[cexP] cexP[fun ω => cexYlp ω | cexG] := hmem
    _ =ᵐ[cexP] (0 : Bool × Bool → ℝ) := hcond
    _ =ᵐ[cexP] (0 : Lp ℝ 2 cexP) := (Lp.coeFn_zero ℝ 2 cexP).symm

private lemma cex_Xlp_inner_Ylp : ⟪cexXlp, cexYlp⟫ = 0 := by
  rw [L2.inner_def]
  have hcov : (fun ω => ⟪cexXlp ω, cexYlp ω⟫) =ᵐ[cexP] fun ω => cexX ω * cexY ω := by
    filter_upwards [cexXlp_ae_eq, cexYlp_ae_eq] with ω hx hy
    rw [hx, hy, Real.inner_apply]
  rw [integral_congr_ae hcov, cexP_integral, cex_sum_prod]
  simp [cexX, cexY]

private lemma cex_condOrthogonal :
    (centeredL2 cexG cexP).CondOrthogonal (centeredL2 cexF cexP) (centeredL2 cexH cexP) := by
  intro f hf h hh
  obtain ⟨a, rfl⟩ := cex_centeredL2_F_eq_smul f hf
  obtain ⟨b, rfl⟩ := cex_centeredL2_H_eq_smul h hh
  have hf0 : ∫ ω, (a • cexXlp) ω ∂cexP = 0 := (mem_centeredL2_iff.mp hf).2
  have hh0 : ∫ ω, (b • cexYlp) ω ∂cexP = 0 := (mem_centeredL2_iff.mp hh).2
  rw [starProjection_centeredL2_orthogonal_eq_sub cexG_le hf0,
    starProjection_centeredL2_orthogonal_eq_sub cexG_le hh0]
  have hpa : (condExpL2 ℝ ℝ cexG_le (a • cexXlp) : Lp ℝ 2 cexP) = 0 := by
    have h1 : condExpL2 ℝ ℝ cexG_le (a • cexXlp) = a • condExpL2 ℝ ℝ cexG_le cexXlp := by
      rw [map_smul]
    have h2 : ((condExpL2 ℝ ℝ cexG_le (a • cexXlp) : Lp ℝ 2 cexP)) =
        ((a • condExpL2 ℝ ℝ cexG_le cexXlp : _) : Lp ℝ 2 cexP) := by rw [h1]
    rw [h2]
    simp [cex_condExpL2_X_eq_zero]
  have hpb : (condExpL2 ℝ ℝ cexG_le (b • cexYlp) : Lp ℝ 2 cexP) = 0 := by
    have h1 : condExpL2 ℝ ℝ cexG_le (b • cexYlp) = b • condExpL2 ℝ ℝ cexG_le cexYlp := by
      rw [map_smul]
    have h2 : ((condExpL2 ℝ ℝ cexG_le (b • cexYlp) : Lp ℝ 2 cexP)) =
        ((b • condExpL2 ℝ ℝ cexG_le cexYlp : _) : Lp ℝ 2 cexP) := by rw [h1]
    rw [h2]
    simp [cex_condExpL2_Y_eq_zero]
  rw [hpa, hpb, sub_zero, sub_zero]
  rw [real_inner_smul_left, real_inner_smul_right, cex_Xlp_inner_Ylp, mul_zero, mul_zero]

/-- [kallenberg2021], Theorem 8.13, counterexample to the literal reading: independent fair signs
`X`, `Y`, with `𝓕 = σ(X)`, `𝓖 = σ(X Y)`, `𝓗 = σ(Y)`. -/
theorem not_condIndepFieldIffCondOrthogonalWithoutSup :
    ¬ (∀ (Ω : Type) (𝓕 𝓖 𝓗 mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ), IsProbabilityMeasure P →
      𝓕 ≤ mΩ → 𝓖 ≤ mΩ → 𝓗 ≤ mΩ →
        (CondIndepField 𝓖 𝓕 𝓗 P ↔
          (centeredL2 𝓖 P).CondOrthogonal (centeredL2 𝓕 P) (centeredL2 𝓗 P))) := by
  intro h
  have hiff := h (Bool × Bool) cexF cexG cexH
    (inferInstance : MeasurableSpace (Bool × Bool)) cexP
    cexP_isProbability cexF_le cexG_le cexH_le
  exact cex_not_condIndepField (hiff.mpr cex_condOrthogonal)

end Kallenberg.Internal.Conditioning
