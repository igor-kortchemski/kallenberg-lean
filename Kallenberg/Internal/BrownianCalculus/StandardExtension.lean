/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.Conditioning.ConditionalIndependence
public import Mathlib.Probability.ConditionalExpectation

/-! # Auxiliary results

Standard extensions through conditional expectations; the trivial and the independent extension.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- Dominated convergence for two conditioning σ-fields when the conditional expectations agree
almost everywhere at every stage. -/
private theorem condExp_ae_eq_of_dominated_convergence_two_fields {m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ m) (hm₂ : m₂ ≤ m) {fs : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hfs_int : ∀ n, Integrable (fs n) P)
    (hfs : ∀ᵐ ω ∂P, Tendsto (fun n ↦ fs n ω) atTop (𝓝 (Y ω))) (bound : Ω → ℝ)
    (hbound_int : Integrable bound P) (hfs_bound : ∀ n, ∀ᵐ ω ∂P, ‖fs n ω‖ ≤ bound ω)
    (hfg : ∀ n, P[fs n | m₁] =ᵐ[P] P[fs n | m₂]) : P[Y | m₁] =ᵐ[P] P[Y | m₂] := by
  have hlim₁ : Tendsto (fun n ↦ condExpL1 hm₁ P (fs n)) atTop (𝓝 (condExpL1 hm₁ P Y)) :=
    tendsto_condExpL1_of_dominated_convergence hm₁ bound (fun n ↦ (hfs_int n).1)
      hbound_int hfs_bound hfs
  have hlim₂ : Tendsto (fun n ↦ condExpL1 hm₂ P (fs n)) atTop (𝓝 (condExpL1 hm₂ P Y)) :=
    tendsto_condExpL1_of_dominated_convergence hm₂ bound (fun n ↦ (hfs_int n).1)
      hbound_int hfs_bound hfs
  have hn : ∀ n, condExpL1 hm₁ P (fs n) = condExpL1 hm₂ P (fs n) := by
    intro n
    ext1
    exact (condExp_ae_eq_condExpL1 hm₁ (fs n)).symm.trans
      ((hfg n).trans (condExp_ae_eq_condExpL1 hm₂ (fs n)))
  refine (condExp_ae_eq_condExpL1 hm₁ Y).trans
    ((condExp_ae_eq_condExpL1 hm₂ Y).trans ?_).symm
  rw [← Lp.ext_iff]
  exact tendsto_nhds_unique_of_eventuallyEq hlim₂ hlim₁
    (Eventually.of_forall fun n ↦ (hn n).symm)

/-- Conditional expectations given two σ-fields agree on simple functions measurable for a third
σ-field when they agree on the indicators of its measurable sets. -/
private theorem condExp_eq_simpleFunc {m₁ m₂ 𝓗 : MeasurableSpace Ω}
    (h𝓗 : 𝓗 ≤ m)
    (hind : ∀ H, MeasurableSet[𝓗] H → P⟦H | m₁⟧ =ᵐ[P] P⟦H | m₂⟧)
    (f : @SimpleFunc Ω 𝓗 ℝ) :
    P[⇑f | m₁] =ᵐ[P] P[⇑f | m₂] := by
  have hint (g : @SimpleFunc Ω 𝓗 ℝ) : Integrable (⇑g) P := by
    obtain ⟨C, hC⟩ := @SimpleFunc.exists_forall_norm_le Ω ℝ 𝓗 _ g
    exact Integrable.of_bound (g.stronglyMeasurable.mono h𝓗).aestronglyMeasurable C
      (Eventually.of_forall hC)
  induction f using SimpleFunc.induction with
  | @const c s hs =>
    have h₁ := hind s hs
    have h₁c : c • P⟦s | m₁⟧ =ᵐ[P] c • P⟦s | m₂⟧ :=
      h₁.mono fun ω hω ↦ by simp only [Pi.smul_apply, hω]
    have heq : s.indicator (fun _ ↦ c) = c • s.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [hω]
    change P[s.indicator (fun _ ↦ c) | m₁] =ᵐ[P] P[s.indicator (fun _ ↦ c) | m₂]
    rw [heq]
    exact (condExp_smul c (s.indicator fun _ ↦ (1 : ℝ)) m₁).trans
      (h₁c.trans (condExp_smul c (s.indicator fun _ ↦ (1 : ℝ)) m₂).symm)
  | @add f g hfg ihf ihg =>
    exact (condExp_add (hint f) (hint g) m₁).trans
      ((ihf.add ihg).trans (condExp_add (hint f) (hint g) m₂).symm)

/-- Conditional expectations given two σ-fields agree on bounded strongly measurable functions
measurable for a third σ-field when they agree on the indicators of its measurable sets. -/
private theorem condExp_eq_bounded {m₁ m₂ 𝓗 : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ m) (hm₂ : m₂ ≤ m) (h𝓗 : 𝓗 ≤ m)
    (hind : ∀ H, MeasurableSet[𝓗] H → P⟦H | m₁⟧ =ᵐ[P] P⟦H | m₂⟧)
    {Y : Ω → ℝ} (hY : StronglyMeasurable[𝓗] Y) {c : ℝ} (hc : 0 ≤ c)
    (hY_bound : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ c) :
    P[Y | m₁] =ᵐ[P] P[Y | m₂] := by
  let fs := hY.approxBounded c
  have hfs_int (n : ℕ) : Integrable (fs n : Ω → ℝ) P :=
    Integrable.of_bound ((fs n).stronglyMeasurable.mono h𝓗).aestronglyMeasurable c
      (Eventually.of_forall (hY.norm_approxBounded_le hc n))
  exact condExp_ae_eq_of_dominated_convergence_two_fields hm₁ hm₂
    hfs_int (hY.tendsto_approxBounded_ae hY_bound) (fun _ ↦ c) (integrable_const c)
    (fun n ↦ Eventually.of_forall (hY.norm_approxBounded_le hc n))
    (fun n ↦ condExp_eq_simpleFunc h𝓗 hind (fs n))

/-- Conditional expectations given two σ-fields agree on integrable strongly measurable functions
measurable for a third σ-field when they agree on the indicators of its measurable sets. -/
private theorem condExp_eq_of_stronglyMeasurable {m₁ m₂ 𝓗 : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ m) (hm₂ : m₂ ≤ m) (h𝓗 : 𝓗 ≤ m)
    (hind : ∀ H, MeasurableSet[𝓗] H → P⟦H | m₁⟧ =ᵐ[P] P⟦H | m₂⟧)
    {Y : Ω → ℝ} (hY : StronglyMeasurable[𝓗] Y) (hY_int : Integrable Y P) :
    P[Y | m₁] =ᵐ[P] P[Y | m₂] := by
  let fs : ℕ → Ω → ℝ := fun n ↦ {ω | |Y ω| ≤ (n : ℝ)}.indicator Y
  have hset (n : ℕ) : MeasurableSet[𝓗] {ω | |Y ω| ≤ (n : ℝ)} := by
    change MeasurableSet[𝓗] ((fun ω ↦ |Y ω|) ⁻¹' Set.Iic (n : ℝ))
    simpa only [Real.norm_eq_abs] using hY.norm.measurable measurableSet_Iic
  have hfs_meas (n : ℕ) : StronglyMeasurable[𝓗] (fs n) := hY.indicator (hset n)
  have hfs_int (n : ℕ) : Integrable (fs n) P := hY_int.indicator (h𝓗 _ (hset n))
  have hfs_bound_nat (n : ℕ) : ∀ᵐ ω ∂P, ‖fs n ω‖ ≤ (n : ℝ) := by
    filter_upwards with ω
    by_cases hω : |Y ω| ≤ (n : ℝ) <;> simp [fs, hω, Real.norm_eq_abs, Nat.cast_nonneg n]
  have hfs_bound (n : ℕ) : ∀ᵐ ω ∂P, ‖fs n ω‖ ≤ |Y ω| := by
    filter_upwards with ω
    by_cases hω : |Y ω| ≤ (n : ℝ) <;> simp [fs, hω, Real.norm_eq_abs]
  have hfs_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ fs n ω) atTop (𝓝 (Y ω)) := by
    filter_upwards with ω
    obtain ⟨N, hN⟩ := exists_nat_ge |Y ω|
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnorm : |Y ω| ≤ (n : ℝ) := hN.trans (Nat.cast_le.2 hn)
    simp [fs, hnorm]
  exact condExp_ae_eq_of_dominated_convergence_two_fields hm₁ hm₂
    hfs_int hfs_lim (fun ω ↦ |Y ω|) hY_int.abs hfs_bound (fun n ↦
      condExp_eq_bounded hm₁ hm₂ h𝓗 hind (hfs_meas n) (Nat.cast_nonneg n) (hfs_bound_nat n))

/-- [kallenberg2021], before Theorem 19.4: a filtration `𝓖 ⊇ 𝓕` is a standard extension of `𝓕`
iff `E (ξ | 𝓖 t) = E (ξ | 𝓕 t)` a.s. for every `t` and every integrable `𝓕_∞`-measurable `ξ`. -/
theorem isStandardExtension_iff_condExp {𝓖 : Filtration ℝ≥0 m} (hle : ∀ t, 𝓕 t ≤ 𝓖 t) :
    IsStandardExtension 𝓕 𝓖 P ↔ ∀ ξ : Ω → ℝ, StronglyMeasurable[⨆ s, 𝓕 s] ξ → Integrable ξ P →
      ∀ t, P[ξ | 𝓖 t] =ᵐ[P] P[ξ | 𝓕 t] := by
  have h𝓕le : (⨆ s, 𝓕 s) ≤ m := iSup_le fun s ↦ 𝓕.le s
  constructor
  · intro h ξ hξ hξ_int t
    have hind := (Kallenberg.Internal.Conditioning.condIndepField_iff_condExp_sup_ae_eq
      (𝓕 := 𝓖 t) (𝓖 := 𝓕 t) (𝓗 := ⨆ s, 𝓕 s) (mΩ := m) (P := P)
      (𝓖.le t) (𝓕.le t) h𝓕le).1 (h.condIndepField t)
    have hind' : ∀ H, MeasurableSet[⨆ s, 𝓕 s] H → P⟦H | 𝓖 t⟧ =ᵐ[P] P⟦H | 𝓕 t⟧ := by
      intro H hH
      have := hind H hH
      rwa [sup_eq_left.mpr (hle t)] at this
    exact condExp_eq_of_stronglyMeasurable (𝓖.le t) (𝓕.le t) h𝓕le hind' hξ hξ_int
  · intro h
    refine ⟨hle, fun t ↦ ?_⟩
    rw [Kallenberg.Internal.Conditioning.condIndepField_iff_condExp_sup_ae_eq
      (𝓕 := 𝓖 t) (𝓖 := 𝓕 t) (𝓗 := ⨆ s, 𝓕 s) (mΩ := m) (P := P)
      (𝓖.le t) (𝓕.le t) h𝓕le]
    intro H hH
    have hξ_sm : StronglyMeasurable[⨆ s, 𝓕 s] (H.indicator fun _ ↦ (1 : ℝ)) :=
      stronglyMeasurable_const.indicator hH
    have hξ_int : Integrable (H.indicator fun _ ↦ (1 : ℝ)) P :=
      Kallenberg.Internal.Conditioning.integrable_indicator_one (h𝓕le H hH)
    have hcongr := h (H.indicator fun _ ↦ (1 : ℝ)) hξ_sm hξ_int t
    rw [sup_eq_left.mpr (hle t)]
    exact hcongr

/-- If `𝓐` is independent of `𝓑`, `ζ` is integrable and `𝓐`-strongly measurable, and
`G ∈ 𝓑`, then the integral of `ζ` over `G` factors as `P(G) ∫ ζ`. -/
private theorem setIntegral_eq_measureReal_mul_integral_of_indep
    {m𝓐 m𝓑 : MeasurableSpace Ω} (h𝓐 : m𝓐 ≤ m) (h𝓑 : m𝓑 ≤ m)
    (hind : Indep m𝓐 m𝓑 P) {ζ : Ω → ℝ} (hζ : StronglyMeasurable[m𝓐] ζ)
    (hζ_int : Integrable ζ P) {G : Set Ω} (hG : MeasurableSet[m𝓑] G) :
    ∫ ω in G, ζ ω ∂P = P.real G * ∫ ω, ζ ω ∂P := by
  have hcond := condExp_indep_eq h𝓐 h𝓑 hζ hind
  calc
    ∫ ω in G, ζ ω ∂P = ∫ ω in G, P[ζ | m𝓑] ω ∂P :=
      (setIntegral_condExp h𝓑 hζ_int hG).symm
    _ = ∫ ω in G, (fun _ ↦ ∫ ω, ζ ω ∂P) ω ∂P :=
      setIntegral_congr_ae (h𝓑 G hG) (hcond.mono fun x hx _ ↦ hx)
    _ = P.real G * ∫ ω, ζ ω ∂P := by
      rw [setIntegral_const, smul_eq_mul]

/-- If `𝓗 ≤ 𝓐`, `𝓐` is independent of `𝓑`, `ζ` is integrable and `𝓐`-strongly measurable,
`F ∈ 𝓗` and `G ∈ 𝓑`, then `∫_{F ∩ G} ζ = P(G) ∫_F ζ`. -/
private theorem setIntegral_inter_eq_measureReal_mul_setIntegral_of_indep
    {𝓗 𝓐 𝓑 : MeasurableSpace Ω} (h𝓗 : 𝓗 ≤ 𝓐) (h𝓐 : 𝓐 ≤ m) (h𝓑 : 𝓑 ≤ m)
    (hind : Indep 𝓐 𝓑 P) {ζ : Ω → ℝ} (hζ : StronglyMeasurable[𝓐] ζ)
    (hζ_int : Integrable ζ P) {F : Set Ω} (hF : MeasurableSet[𝓗] F)
    {G : Set Ω} (hG : MeasurableSet[𝓑] G) :
    ∫ ω in F ∩ G, ζ ω ∂P = P.real G * ∫ ω in F, ζ ω ∂P := by
  have hF_meas : @MeasurableSet Ω m F := h𝓐 F (h𝓗 F hF)
  have hζ_int_F : Integrable (F.indicator (fun _ ↦ (1 : ℝ)) * ζ) P :=
    Kallenberg.Internal.Conditioning.integrable_indicator_one_mul hF_meas hζ_int
  have hζ_sm_F : StronglyMeasurable[𝓐] (F.indicator (fun _ ↦ (1 : ℝ)) * ζ) :=
    (stronglyMeasurable_const.indicator (h𝓗 F hF)).mul hζ
  have heq : (fun ω ↦ F.indicator (fun _ ↦ (1 : ℝ)) ω * ζ ω) = F.indicator ζ := by
    ext ω
    by_cases hω : ω ∈ F <;> simp [hω]
  have hset1 : ∫ ω in G, (F.indicator (fun _ ↦ (1 : ℝ)) * ζ) ω ∂P = ∫ ω in F ∩ G, ζ ω ∂P := by
    calc
      ∫ ω in G, (F.indicator (fun _ ↦ (1 : ℝ)) * ζ) ω ∂P =
          ∫ ω in G, F.indicator ζ ω ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ congrFun heq ω)
      _ = ∫ ω in G ∩ F, ζ ω ∂P := setIntegral_indicator hF_meas
      _ = ∫ ω in F ∩ G, ζ ω ∂P := by rw [Set.inter_comm]
  have hset2 : ∫ ω, (F.indicator (fun _ ↦ (1 : ℝ)) * ζ) ω ∂P = ∫ ω in F, ζ ω ∂P := by
    calc
      ∫ ω, (F.indicator (fun _ ↦ (1 : ℝ)) * ζ) ω ∂P = ∫ ω, F.indicator ζ ω ∂P :=
        integral_congr_ae (Eventually.of_forall fun ω ↦ congrFun heq ω)
      _ = ∫ ω in F, ζ ω ∂P := integral_indicator hF_meas
  calc
    ∫ ω in F ∩ G, ζ ω ∂P = ∫ ω in G, (F.indicator (fun _ ↦ (1 : ℝ)) * ζ) ω ∂P := hset1.symm
    _ = P.real G * ∫ ω, (F.indicator (fun _ ↦ (1 : ℝ)) * ζ) ω ∂P :=
      setIntegral_eq_measureReal_mul_integral_of_indep h𝓐 h𝓑 hind hζ_sm_F hζ_int_F hG
    _ = P.real G * ∫ ω in F, ζ ω ∂P := by rw [hset2]

/-- If `𝓗 ≤ 𝓐`, `𝓐` is independent of `𝓑`, and `ξ` is integrable and `𝓐`-strongly measurable,
then `E(ξ | 𝓗 ⊔ 𝓑) = E(ξ | 𝓗)` almost surely. -/
theorem condExp_sup_of_indep {𝓗 𝓐 𝓑 : MeasurableSpace Ω}
    (h𝓗 : 𝓗 ≤ 𝓐) (h𝓐 : 𝓐 ≤ m) (h𝓑 : 𝓑 ≤ m) (hind : Indep 𝓐 𝓑 P)
    {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝓐] ξ) (hξ_int : Integrable ξ P) :
    P[ξ | 𝓗 ⊔ 𝓑] =ᵐ[P] P[ξ | 𝓗] := by
  let η : Ω → ℝ := P[ξ | 𝓗]
  have hη_sm : StronglyMeasurable[𝓗] η := stronglyMeasurable_condExp
  have hη_int : Integrable η P := integrable_condExp
  have hind' : Indep 𝓗 𝓑 P := indep_of_indep_of_le_left hind h𝓗
  have hFG : ∀ F G, MeasurableSet[𝓗] F → MeasurableSet[𝓑] G →
      ∫ ω in F ∩ G, ξ ω ∂P = ∫ ω in F ∩ G, η ω ∂P := by
    intro F G hF hG
    calc
      ∫ ω in F ∩ G, ξ ω ∂P = P.real G * ∫ ω in F, ξ ω ∂P :=
        setIntegral_inter_eq_measureReal_mul_setIntegral_of_indep h𝓗 h𝓐 h𝓑 hind hξ hξ_int hF hG
      _ = P.real G * ∫ ω in F, η ω ∂P := by
        rw [setIntegral_condExp (h𝓗.trans h𝓐) hξ_int hF]
      _ = ∫ ω in F ∩ G, η ω ∂P :=
        (setIntegral_inter_eq_measureReal_mul_setIntegral_of_indep (𝓐 := 𝓗) (𝓑 := 𝓑)
          le_rfl (h𝓗.trans h𝓐) h𝓑 hind' hη_sm hη_int hF hG).symm
  have hA : ∀ A, MeasurableSet[𝓗 ⊔ 𝓑] A → ∫ ω in A, ξ ω ∂P = ∫ ω in A, η ω ∂P :=
    fun A hA ↦ Kallenberg.Internal.Conditioning.setIntegral_eq_of_forall_inter (mΩ := m) (P := P)
      (𝓕 := 𝓗) (𝓖 := 𝓑) (h𝓗.trans h𝓐) h𝓑 hξ_int hη_int hFG hA
  refine (ae_eq_condExp_of_forall_setIntegral_eq (m := 𝓗 ⊔ 𝓑) (μ := P)
    (sup_le (h𝓗.trans h𝓐) h𝓑) hξ_int
    (fun s _ _ ↦ hη_int.integrableOn)
    (fun s hs _ ↦ (hA s hs).symm)
    (hη_sm.mono le_sup_left).aestronglyMeasurable).symm

/-- [kallenberg2021], before Theorem 19.4: every filtration is a standard extension of itself,
and `𝓕 ⊔ 𝓧` is a standard extension of `𝓕` when `𝓧_∞` is independent of `𝓕_∞`. -/
theorem isStandardExtension_refl_and_sup :
    IsStandardExtension 𝓕 𝓕 P ∧
      ∀ 𝓧 : Filtration ℝ≥0 m, Indep (⨆ t, 𝓕 t) (⨆ t, 𝓧 t) P →
        IsStandardExtension 𝓕 (𝓕 ⊔ 𝓧) P := by
  refine ⟨?_, fun 𝓧 h𝓧 ↦ ?_⟩
  · exact (isStandardExtension_iff_condExp (𝓕 := 𝓕) (𝓖 := 𝓕) fun _ ↦ le_rfl).2
      (fun _ _ _ _ ↦ EventuallyEq.refl _ _)
  · have h𝓕le : (⨆ s, 𝓕 s) ≤ m := iSup_le fun s ↦ 𝓕.le s
    have hle : ∀ t, 𝓕 t ≤ (𝓕 ⊔ 𝓧) t := fun t ↦ le_sup_left
    refine (isStandardExtension_iff_condExp (𝓕 := 𝓕) (𝓖 := 𝓕 ⊔ 𝓧) hle).2 ?_
    intro ξ hξ hξ_int t
    have h𝓧t : Indep (⨆ s, 𝓕 s) (𝓧 t) P :=
      indep_of_indep_of_le_right h𝓧 (le_iSup (fun s ↦ 𝓧 s) t)
    have hcond := condExp_sup_of_indep (𝓗 := 𝓕 t) (𝓐 := ⨆ s, 𝓕 s) (𝓑 := 𝓧 t)
      (le_iSup (fun s ↦ 𝓕 s) t) h𝓕le (𝓧.le t) h𝓧t hξ hξ_int
    simpa only [Filtration.coeFn_sup, Pi.sup_apply] using hcond

end Kallenberg.Internal.BrownianCalculus
