/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.Definitions
public import Kallenberg.Internal.Exchangeability.RotatableConditionalIndependence
public import Kallenberg.Internal.MalliavinCalculus.SectionIsometry
import Kallenberg.Internal.MalliavinCalculus.TensorSections
import all Kallenberg.Internal.MalliavinCalculus.TensorSections -- private general section L² lemma
public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.Martingale.Convergence

/-! # Auxiliary results: Progressive conditional versions with parameters

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.AdaptedDerivatives`.

For a square-integrable process `X` with a parameter and the filtration `F` that a continuous
process generates, the conditional expectations `P[X s t | F t]` have one version that is
progressive jointly with the parameter. At a fixed time `q` the version comes from the section
isometry of `L²` spaces; at a time `t` it is the limit along the dyadic times that increase to `t`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MalliavinCalculus

/-! ### Conditional expectations of the sections, given one σ-field -/

section Sections

variable {T Ω : Type*} [MeasurableSpace T] {m₀ m : MeasurableSpace Ω} {μ : Measure T} [SigmaFinite μ] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : T → Ω → ℝ}

/-- The conditional expectations given `m₀` of the sections of a function in `L²(μ ⊗ P)` have a
version that is jointly measurable for the parameter and `m₀`. -/
private theorem exists_section_condExp (hm : m₀ ≤ m) (hX : MemLp (Function.uncurry X) 2 (μ.prod P)) :
    ∃ W : T × Ω → ℝ, Measurable[(inferInstance : MeasurableSpace T).prod m₀] W ∧
      ∀ᵐ t ∂μ, (fun ω ↦ W (t, ω)) =ᵐ[P] P[X t | m₀] := by
  obtain ⟨e, he⟩ := SectionIsometry.sections μ P
  obtain ⟨e', he'⟩ := @SectionIsometry.sections T Ω _ m₀ μ (P.trim hm) _ _
  let L : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 (P.trim hm) :=
    (lpMeasToLpTrimLie ℝ ℝ 2 P hm).toContinuousLinearEquiv.toContinuousLinearMap ∘L condExpL2 ℝ ℝ hm
  refine ⟨e'.symm (L.compLp (e hX.toLp)), (Lp.stronglyMeasurable _).measurable, ?_⟩
  filter_upwards [he hX.toLp, he' (e'.symm (L.compLp (e hX.toLp))), L.coeFn_compLp (e hX.toLp),
    Measure.ae_ae_of_ae_prod hX.coeFn_toLp] with t h1 h2 h3 h4
  rw [e'.apply_symm_apply, h3] at h2
  have h4' : (fun ω ↦ (hX.toLp : Lp ℝ 2 (μ.prod P)) (t, ω)) =ᵐ[P] X t := h4
  have h5 : X t =ᵐ[P] e hX.toLp t := h4'.symm.trans h1
  have h6 : MemLp (X t) 2 P := (Lp.memLp (e hX.toLp t)).ae_eq h5.symm
  have h7 : h6.toLp = e hX.toLp t := Lp.ext (h6.coeFn_toLp.trans h5)
  rw [← h7] at h2
  exact (ae_eq_of_ae_eq_trim h2).trans ((lpMeasToLpTrim_ae_eq hm _).trans (h6.condExpL2_ae_eq_condExp hm))

end Sections

/-! ### Dyadic times -/

/-- The dyadic time of level `n` just before `t`. -/
private noncomputable def dyadicTime (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌊t * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n

private theorem dyadicTime_le (n : ℕ) (t : ℝ≥0) : dyadicTime n t ≤ t := by
  rw [dyadicTime, div_le_iff₀ (by positivity)]
  exact Nat.floor_le zero_le

private theorem monotone_dyadicTime (t : ℝ≥0) : Monotone fun n ↦ dyadicTime n t := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have h : ⌊t * 2 ^ n⌋₊ * 2 ≤ ⌊t * 2 ^ (n + 1)⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    rw [pow_succ, ← mul_assoc]
    exact mul_le_mul_left (Nat.floor_le zero_le) 2
  have h' : (⌊t * 2 ^ n⌋₊ : ℝ≥0) * 2 ≤ ⌊t * 2 ^ (n + 1)⌋₊ := by exact_mod_cast h
  rw [dyadicTime, dyadicTime, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (⌊t * 2 ^ n⌋₊ : ℝ≥0) * 2 ^ (n + 1) = ⌊t * 2 ^ n⌋₊ * 2 * 2 ^ n := by ring
    _ ≤ ⌊t * 2 ^ (n + 1)⌋₊ * 2 ^ n := by gcongr

private theorem tendsto_dyadicTime (t : ℝ≥0) : Tendsto (fun n ↦ dyadicTime n t) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have h := (tendsto_nat_floor_mul_div_atTop t.coe_nonneg).comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  refine h.congr fun n ↦ ?_
  have h1 : ⌊(t : ℝ) * 2 ^ n⌋₊ = ⌊t * 2 ^ n⌋₊ := Nonneg.nat_floor_coe (t * 2 ^ n : ℝ≥0)
  simp only [Function.comp_apply, dyadicTime]
  rw [h1]
  push_cast
  rfl

/-- A limit along the dyadic times before a measurable time is measurable. -/
private theorem measurable_limUnder_dyadic {α : Type*} {mα : MeasurableSpace α} {τ : α → ℝ≥0} (hτ : Measurable τ)
    {f : ℕ → ℕ → α → ℝ} (hf : ∀ n k, Measurable (f n k)) :
    Measurable fun a ↦ limUnder atTop fun n ↦ f n ⌊τ a * 2 ^ n⌋₊ a := by
  refine (StronglyMeasurable.limUnder (f := fun n a ↦ f n ⌊τ a * 2 ^ n⌋₊ a) fun n ↦ ?_).measurable
  exact ((measurable_from_prod_countable_right (f := fun p : ℕ × α ↦ f n p.1 p.2) (hf n)).comp
    ((Nat.measurable_floor.comp (hτ.mul_const _)).prodMk measurable_id)).stronglyMeasurable

/-! ### Convergence along the dyadic times -/

section Convergence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-- For the filtration that an almost surely continuous process generates, the conditional
expectations given the σ-fields at the dyadic times before `t` converge almost surely to the one
given the σ-field at `t`. -/
private theorem tendsto_condExp_dyadic (hm : ∀ t, Measurable (B t)) (hc : ∀ᵐ ω ∂P, Continuous (B · ω)) {g : Ω → ℝ}
    (hg : Integrable g P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (P[g | Filtration.induced B hm (dyadicTime n t)]) ω) atTop
      (𝓝 ((P[g | Filtration.induced B hm t]) ω)) := by
  let G : Filtration ℕ m :=
    { seq := fun n ↦ Filtration.induced B hm (dyadicTime n t)
      mono' := fun _ _ h ↦ (Filtration.induced B hm).mono (monotone_dyadicTime t h)
      le' := fun _ ↦ (Filtration.induced B hm).le _ }
  have hG : (⨆ n, G n) ≤ m := iSup_le G.le
  have hle : (⨆ n, G n) ≤ Filtration.induced B hm t :=
    iSup_le fun n ↦ (Filtration.induced B hm).mono (dyadicTime_le n t)
  have hB (u : ℝ≥0) (n : ℕ) (hu : u ≤ dyadicTime n t) : Measurable[⨆ n, G n] (B u) := by
    refine Measurable.of_comap_le (le_trans ?_ (le_iSup (fun n ↦ (G n : MeasurableSpace Ω)) n))
    exact le_iSup₂_of_le (f := fun (s : ℝ≥0) (_ : s ≤ dyadicTime n t) ↦ MeasurableSpace.comap (B s) inferInstance) u hu le_rfl
  have hcomp : Filtration.induced B hm t ≤ P.completionWithin (⨆ n, G n) hG := by
    refine iSup₂_le fun u hu ↦ Measurable.comap_le ?_
    rw [Measure.measurable_completionWithin_iff]
    rcases hu.lt_or_eq with hu | rfl
    · obtain ⟨n, hn⟩ := ((tendsto_dyadicTime t).eventually (lt_mem_nhds hu)).exists
      exact ⟨B u, hB u n hn.le, .rfl⟩
    · refine ⟨fun ω ↦ limUnder atTop fun n ↦ B (dyadicTime n u) ω, ?_, ?_⟩
      · let _ : MeasurableSpace Ω := ⨆ n, G n
        exact (StronglyMeasurable.limUnder (f := fun n ω ↦ B (dyadicTime n u) ω)
          fun n ↦ (hB _ n le_rfl).stronglyMeasurable).measurable
      · filter_upwards [hc] with ω hω
        exact ((hω.tendsto u).comp (tendsto_dyadicTime u)).limUnder_eq.symm
  filter_upwards [tendsto_ae_condExp (ℱ := G) (μ := P) g,
    Internal.Exchangeability.condExp_ae_eq_of_le_completionWithin hG ((Filtration.induced B hm).le t) hle hcomp hg] with ω h1 h2
  rw [h2]
  exact h1

end Convergence

/-! ### The progressive version -/

/-- For the filtration `F` that an almost surely continuous process generates, and a process `X`
with a parameter that is square integrable for `ρ ⊗ ν ⊗ P`, the conditional expectations
`P[X s t | F t]` have a version that is progressive jointly with the parameter and square integrable
for `ρ ⊗ ν ⊗ P`. -/
theorem PastProjection.project {Ω : Type*} {S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] {ρ : Measure S}
    [SigmaFinite ρ] {ν : Measure ℝ≥0} [SigmaFinite ν] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hm : ∀ t, Measurable (B t)) (hc : ∀ᵐ w ∂P, Continuous (B · w)) {X : S → ℝ≥0 → Ω → ℝ}
    (hx : MemLp (fun p : (S × ℝ≥0) × Ω ↦ X p.1.1 p.1.2 p.2) 2 ((ρ.prod ν).prod P)) :
    let F := Filtration.induced B hm
    ∃ V : S → ℝ≥0 → Ω → ℝ, IsParamProgressive F V ∧
      MemLp (fun p : (S × ℝ≥0) × Ω ↦ V p.1.1 p.1.2 p.2) 2 ((ρ.prod ν).prod P) ∧
      ∀ᵐ p ∂ρ.prod ν, V p.1 p.2 =ᵐ[P] P[X p.1 p.2 | F p.2] := by
  intro F
  have hx' : MemLp (Function.uncurry fun p : S × ℝ≥0 ↦ X p.1 p.2) 2 ((ρ.prod ν).prod P) := hx
  choose W hW hWX using fun q : ℝ≥0 ↦ exists_section_condExp (F.le q) hx'
  have hmono {a b : MeasurableSpace Ω} (h : a ≤ b) : (inferInstance : MeasurableSpace (S × ℝ≥0)).prod a ≤
      (inferInstance : MeasurableSpace (S × ℝ≥0)).prod b :=
    sup_le_sup_left (MeasurableSpace.comap_mono h) _
  let V : S → ℝ≥0 → Ω → ℝ := fun s t ω ↦ limUnder atTop fun n ↦ W (dyadicTime n t) ((s, t), ω)
  have hVX : ∀ᵐ p ∂ρ.prod ν, V p.1 p.2 =ᵐ[P] P[X p.1 p.2 | F p.2] := by
    have hall : ∀ᵐ p ∂ρ.prod ν, ∀ n k : ℕ, (fun ω ↦ W ((k : ℝ≥0) / 2 ^ n) (p, ω)) =ᵐ[P]
        P[X p.1 p.2 | F ((k : ℝ≥0) / 2 ^ n)] := ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦ hWX _
    filter_upwards [hall, section_memLp_ae hx'] with p hp hXp
    filter_upwards [tendsto_condExp_dyadic hm hc (hXp.integrable one_le_two) p.2,
      ae_all_iff.2 fun n ↦ hp n ⌊p.2 * 2 ^ n⌋₊] with ω h1 h2
    exact (h1.congr fun n ↦ (h2 n).symm).limUnder_eq
  have hVm : Measurable fun p : (S × ℝ≥0) × Ω ↦ V p.1.1 p.1.2 p.2 :=
    measurable_limUnder_dyadic (τ := fun p : (S × ℝ≥0) × Ω ↦ p.1.2) (measurable_snd.comp measurable_fst)
      (f := fun n k p ↦ W ((k : ℝ≥0) / 2 ^ n) p) fun n k ↦ (hW _).mono (hmono (F.le _)) le_rfl
  refine ⟨V, fun r ↦ ?_, ?_, hVX⟩
  · classical
    let _ : MeasurableSpace Ω := F r
    let i : (S × Set.Iic r) × Ω → (S × ℝ≥0) × Ω := fun p ↦ ((p.1.1, p.1.2), p.2)
    have hi : Measurable i := by fun_prop
    have h := measurable_limUnder_dyadic (τ := fun p : (S × Set.Iic r) × Ω ↦ (p.1.2 : ℝ≥0)) (by fun_prop)
      (f := fun n k p ↦ if (k : ℝ≥0) / 2 ^ n ≤ r then W ((k : ℝ≥0) / 2 ^ n) (i p) else 0) fun n k ↦ by
        by_cases hk : (k : ℝ≥0) / 2 ^ n ≤ r
        · simp only [hk, ite_true]
          exact ((hW _).mono (hmono (F.mono hk)) le_rfl).comp hi
        · simp only [hk, ite_false]
          exact measurable_const
    convert h using 1
    funext p
    refine congrArg (limUnder atTop) (funext fun n ↦ ?_)
    exact (ite_eq_left ((dyadicTime_le n p.1.2).trans p.1.2.2)).symm
  · rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hVm.aestronglyMeasurable,
      lintegral_prod _ (hVm.enorm.pow_const _).aemeasurable]
    have hxa := hx.aestronglyMeasurable
    have hX2 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two_ne_zero ENNReal.ofNat_ne_top hxa).1 hx
    rw [lintegral_prod _ (hxa.enorm.pow_const _)] at hX2
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hX2
    filter_upwards [hVX, section_memLp_ae hx'] with p hp hXp
    have hXp' : MemLp (X p.1 p.2) 2 P := by simpa [Function.uncurry] using hXp
    have h := (eLpNorm_congr_ae hp).trans_le (eLpNorm_condExp_le_eLpNorm (m := F p.2) (X p.1 p.2) one_le_two)
    have hVp : AEStronglyMeasurable (V p.1 p.2) P := (hVm.comp measurable_prodMk_left).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hVp,
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top hXp'.aestronglyMeasurable] at h
    exact (ENNReal.rpow_le_rpow_iff (by norm_num)).1 h

end Kallenberg.Internal.MalliavinCalculus
