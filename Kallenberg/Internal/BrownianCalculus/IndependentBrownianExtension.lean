/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.StandardExtension
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Martingale.Convergence
public import Kallenberg.Internal.Brownian.FutureIncrements
public import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Independence.Integration

/-! # Auxiliary results: a standard extension carrying an independent Brownian motion

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.DefinitionChecks`.

* `hasIndepFutureIncrements_augmentation`: independent future increments pass to the usual
  augmentation.
* `isStandardExtension_of_ae_eq_sup`: a filtration that is, up to null sets, the right-continuous
  version of `𝓚 ⊔ 𝓦`, with `𝓦` independent of `𝓚`, is a standard extension of `𝓚`.
* `isBrownianVec_comp_measurePreserving`: a Brownian motion composed with a measure-preserving map.
* `exists_isStandardExtensionBy_brownian`: the standard extension that carries a Brownian motion. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.BrownianCalculus

/-! ### Independence -/

section Independence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- If `A` is independent of `B ⊔ C` and `B` of `C`, then `A ⊔ B` is independent of `C`. -/
private theorem indep_sup_left_of_indep_sup [IsProbabilityMeasure P] {A B C : MeasurableSpace Ω}
    (hA : A ≤ m) (hB : B ≤ m) (hC : C ≤ m) (h1 : Indep A (B ⊔ C) P) (h2 : Indep B C P) :
    Indep (A ⊔ B) C P := by
  let p : Set (Set Ω) := {s | ∃ a b, MeasurableSet[A] a ∧ MeasurableSet[B] b ∧ a ∩ b = s}
  have hp : IsPiSystem p := by
    rintro _ ⟨a, b, ha, hb, rfl⟩ _ ⟨a', b', ha', hb', rfl⟩ -
    exact ⟨a ∩ a', b ∩ b', MeasurableSet.inter ha ha', MeasurableSet.inter hb hb',
      Set.inter_inter_inter_comm _ _ _ _⟩
  have hgen : A ⊔ B = MeasurableSpace.generateFrom p := by
    refine le_antisymm (sup_le (fun a ha ↦ ?_) fun b hb ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨a, Set.univ, ha, MeasurableSet.univ, Set.inter_univ a⟩
    · exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, b, MeasurableSet.univ, hb, Set.univ_inter b⟩
    · rintro _ ⟨a, b, ha, hb, rfl⟩
      exact MeasurableSet.inter ((le_sup_left : A ≤ A ⊔ B) a ha) ((le_sup_right : B ≤ A ⊔ B) b hb)
  refine IndepSets.indep (sup_le hA hB) hC hp (@MeasurableSpace.isPiSystem_measurableSet Ω C) hgen
    (@MeasurableSpace.generateFrom_measurableSet Ω C).symm ((IndepSets_iff _ _ _).2 ?_)
  rintro _ c ⟨a, b, ha, hb, rfl⟩ hc
  have hb' : MeasurableSet[B ⊔ C] b := (le_sup_left : B ≤ B ⊔ C) b hb
  have hc' : MeasurableSet[B ⊔ C] c := (le_sup_right : C ≤ B ⊔ C) c hc
  rw [Set.inter_assoc, (Indep_iff _ _ _).1 h1 a _ ha (MeasurableSet.inter hb' hc'),
    (Indep_iff _ _ _).1 h2 b c hb hc, (Indep_iff _ _ _).1 h1 a b ha hb', mul_assoc]

/-- Independence for a measure and for its completion are the same. -/
private theorem indep_completion {A B : MeasurableSpace Ω} (h : Indep A B P) :
    Indep A B P.completion :=
  (Indep_iff _ _ _).2 fun a b ha hb ↦ (Indep_iff _ _ _).1 h a b ha hb

/-- A measure-preserving map is measure preserving on the completed space. -/
private theorem measurePreserving_completion {E : Type*} {mE : MeasurableSpace E} {ν : Measure E}
    {f : Ω → E} (hf : MeasurePreserving f P ν) :
    MeasurePreserving (α := NullMeasurableSpace Ω P) f P.completion ν := by
  have h1 : Measurable (α := NullMeasurableSpace Ω P) f := fun A hA ↦ (hf.measurable hA).nullMeasurableSet
  refine ⟨h1, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply h1 hA]
  exact hf.measure_preimage hA.nullMeasurableSet

/-- Independence of the σ-fields pulled back by a measure-preserving map. -/
private theorem indep_comap_of_measurePreserving {E : Type*} {A B mE : MeasurableSpace E} {ν : Measure E}
    {f : Ω → E} (hf : MeasurePreserving f P ν) (hA : A ≤ mE) (hB : B ≤ mE)
    (h : Indep A B ν) : Indep (A.comap f) (B.comap f) P := by
  refine (Indep_iff _ _ _).2 ?_
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  rw [← Set.preimage_inter, hf.measure_preimage ((hA a ha).inter (hB b hb)).nullMeasurableSet,
    hf.measure_preimage (hA a ha).nullMeasurableSet, hf.measure_preimage (hB b hb).nullMeasurableSet]
  exact (Indep_iff _ _ _).1 h a b ha hb

end Independence

/-! ### Independent future increments for the augmentation -/

section Increments

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- If `Y n` is independent of the event `B` for every `n`, and `Y n → Z` almost surely, then `Z` is
independent of `B`. -/
private theorem measure_inter_of_tendsto [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {Y : ℕ → Ω → E} {Z : Ω → E} (hY : ∀ n, Measurable (Y n)) (hZ : Measurable Z)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Z ω))) {B : Set Ω}
    (hind : ∀ n C, MeasurableSet C → P (Y n ⁻¹' C ∩ B) = P (Y n ⁻¹' C) * P B)
    {C : Set E} (hC : MeasurableSet C) : P (Z ⁻¹' C ∩ B) = P (Z ⁻¹' C) * P B := by
  have hn (n : ℕ) : (P.restrict B).map (Y n) = P B • P.map (Y n) := by
    ext D hD
    rw [Measure.map_apply (hY n) hD, Measure.restrict_apply (hY n hD), Measure.smul_apply,
      Measure.map_apply (hY n) hD, hind n D hD, smul_eq_mul, mul_comm]
  have hfin : IsFiniteMeasure (P B • P.map Z) := Measure.smul_finite _ (measure_ne_top P B)
  have key : (P.restrict B).map Z = P B • P.map Z := by
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
    have hconv (μ : Measure Ω) [IsFiniteMeasure μ] (hμ : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Z ω))) :
        Tendsto (fun n ↦ ∫ ω, f (Y n ω) ∂μ) atTop (𝓝 (∫ ω, f (Z ω) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
        (fun n ↦ (f.continuous.measurable.comp (hY n)).aestronglyMeasurable) (integrable_const _)
        (fun n ↦ ae_of_all _ fun ω ↦ f.norm_coe_le_norm _) ?_
      filter_upwards [hμ] with ω hω using (f.continuous.tendsto _).comp hω
    have h1 := hconv (P.restrict B) (ae_restrict_of_ae hlim)
    have h2 := (hconv P hlim).const_mul (P B).toReal
    have h3 (n : ℕ) : ∫ ω, f (Y n ω) ∂(P.restrict B) = (P B).toReal * ∫ ω, f (Y n ω) ∂P := by
      rw [← integral_map (hY n).aemeasurable f.continuous.aestronglyMeasurable, hn n, integral_smul_measure,
        integral_map (hY n).aemeasurable f.continuous.aestronglyMeasurable, smul_eq_mul]
    simp only [h3] at h1
    rw [integral_map hZ.aemeasurable f.continuous.aestronglyMeasurable, integral_smul_measure,
      integral_map hZ.aemeasurable f.continuous.aestronglyMeasurable, smul_eq_mul]
    exact tendsto_nhds_unique h1 h2
  have h := congrArg (fun μ : Measure E ↦ μ C) key
  simp only [Measure.smul_apply, smul_eq_mul] at h
  rwa [Measure.map_apply hZ hC, Measure.restrict_apply (hZ hC), Measure.map_apply hZ hC, mul_comm] at h

/-- [kallenberg2021], before Theorem 19.4: a process with almost surely continuous paths whose
future increments are independent of the filtration `𝓗` has the same property for the usual
augmentation of `𝓗`, on the completed space. -/
theorem hasIndepFutureIncrements_augmentation [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {𝓗 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E}
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) (h : HasIndepFutureIncrements X 𝓗 P) :
    HasIndepFutureIncrements (Ω := NullMeasurableSpace Ω P) X (𝓗.augmentation P) P.completion := by
  have hP' : IsProbabilityMeasure P.completion := ⟨measure_univ (μ := P)⟩
  have hle := (augmentation_isLeast 𝓗 P).1.2.2
  obtain ⟨had, hinc⟩ := Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le.1 h
  have hm (t : ℝ≥0) : Measurable (X t) := (had t).mono (𝓗.le t) le_rfl
  refine (Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le (Ω := NullMeasurableSpace Ω P)
    (P := P.completion)).2 ⟨fun t C hC ↦ hle t _ (had t hC), fun s t hst ↦ ?_⟩
  refine (Indep_iff _ _ _).2 ?_
  rintro _ A ⟨C, hC, rfl⟩ hA
  obtain ⟨B, hB, hAB⟩ := ((augmentation_eq 𝓗 P s).1 A).1 hA
  change P ((fun ω ↦ X t ω - X s ω) ⁻¹' C ∩ A) = P ((fun ω ↦ X t ω - X s ω) ⁻¹' C) * P A
  have hAB' : ((fun ω ↦ X t ω - X s ω) ⁻¹' C ∩ A : Set Ω) =ᵐ[P] ((fun ω ↦ X t ω - X s ω) ⁻¹' C ∩ B : Set Ω) :=
    ae_eq_set_inter (ae_eq_refl _) hAB
  rw [measure_congr hAB, measure_congr hAB']
  obtain ⟨v, -, hv, hv0⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  refine measure_inter_of_tendsto (Y := fun n ω ↦ X (t + v n) ω - X (s + v n) ω)
    (fun n ↦ (hm _).sub (hm _)) ((hm t).sub (hm s)) ?_ (fun n D hD ↦ ?_) hC
  · filter_upwards [hc] with ω hω
    have h1 (r : ℝ≥0) : Tendsto (fun n ↦ X (r + v n) ω) atTop (𝓝 (X r ω)) := by
      refine (hω.tendsto r).comp ?_
      simpa using hv0.const_add r
    exact (h1 t).sub (h1 s)
  · exact (Indep_iff _ _ _).1 (hinc (s + v n) (t + v n) (by gcongr)) _ B ⟨D, hD, rfl⟩
      (hB _ (lt_add_of_pos_right s (hv n)))

end Increments

/-! ### Standard extensions -/

section Extension

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Conditional expectations along a right-continuous filtration: if `∫_B ξ = ∫_B E(ξ | 𝓚 u)` for
all `u > s`, then `∫_B ξ = ∫_B E(ξ | 𝓚 s)`. -/
private theorem setIntegral_condExp_of_forall_gt {𝓚 : Filtration ℝ≥0 m} [h𝓚 : 𝓚.IsRightContinuous]
    {ξ : Ω → ℝ} (hξ : Integrable ξ P) {s : ℝ≥0} {B : Set Ω}
    (h : ∀ u > s, ∫ ω in B, ξ ω ∂P = ∫ ω in B, (P[ξ | 𝓚 u]) ω ∂P) :
    ∫ ω in B, ξ ω ∂P = ∫ ω in B, (P[ξ | 𝓚 s]) ω ∂P := by
  obtain ⟨v, hv, hvs, hv0⟩ := exists_seq_strictAnti_tendsto s
  let 𝓛 : Filtration ℕᵒᵈ m :=
    ⟨fun n ↦ 𝓚 (v (OrderDual.ofDual n)), fun a b hab ↦ 𝓚.mono (hv.antitone hab), fun n ↦ 𝓚.le _⟩
  have hinf : (⨅ n, 𝓛 n : MeasurableSpace Ω) = 𝓚 s := by
    refine le_antisymm ?_ (le_iInf fun n ↦ 𝓚.mono (hvs _).le)
    have h1 : (⨅ u > s, 𝓚 u : MeasurableSpace Ω) ≤ 𝓚 s := by
      rw [← Filtration.rightCont_eq]
      exact h𝓚.RC s
    refine le_trans (le_iInf₂ fun u hu ↦ ?_) h1
    obtain ⟨n, hn⟩ := (hv0.eventually_lt_const hu).exists
    exact (iInf_le (fun n ↦ (𝓛 n : MeasurableSpace Ω)) (OrderDual.toDual n)).trans (𝓚.mono hn.le)
  have hlim := (tendsto_condExp_atBot 𝓛 hξ).2
  rw [hinf] at hlim
  have h2 : Tendsto (fun n ↦ ∫ ω in B, (P[ξ | 𝓛 n]) ω ∂P) atBot (𝓝 (∫ ω in B, (P[ξ | 𝓚 s]) ω ∂P)) :=
    tendsto_setIntegral_of_L1' _
      (Eventually.of_forall fun n ↦ integrable_condExp) hlim B
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ ?_) h2
  exact h _ (hvs _)

/-- [kallenberg2021], before Theorem 19.4: let `𝓚` be a right-continuous filtration, `𝓦` a
filtration independent of `𝓚`, and `𝓖 ⊇ 𝓚` a filtration such that every event of `𝓖 s` is almost
surely equal to an event of `⋂_{u > s} (𝓚 u ⊔ 𝓦 u)`. Then `𝓖` is a standard extension of `𝓚`. -/
theorem isStandardExtension_of_ae_eq_sup {𝓚 𝓦 𝓖 : Filtration ℝ≥0 m} [𝓚.IsRightContinuous]
    (hle : ∀ t, 𝓚 t ≤ 𝓖 t) (hind : Indep (⨆ t, 𝓚 t) (⨆ t, 𝓦 t) P)
    (h𝓖 : ∀ s A, MeasurableSet[𝓖 s] A → ∃ B, (∀ u > s, MeasurableSet[𝓚 u ⊔ 𝓦 u] B) ∧ A =ᵐ[P] B) :
    IsStandardExtension 𝓚 𝓖 P := by
  refine (isStandardExtension_iff_condExp hle).2 fun ξ hξm hξ s ↦ ?_
  have h𝓚le : (⨆ t, 𝓚 t : MeasurableSpace Ω) ≤ m := iSup_le 𝓚.le
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓖.le s) hξ (fun _ _ _ ↦ integrable_condExp.integrableOn)
    (fun A hA _ ↦ ?_) (stronglyMeasurable_condExp.mono (hle s)).aestronglyMeasurable).symm
  obtain ⟨B, hB, hAB⟩ := h𝓖 s A hA
  rw [setIntegral_congr_set hAB, setIntegral_congr_set hAB]
  refine (setIntegral_condExp_of_forall_gt hξ fun u hu ↦ ?_).symm
  have hsup : (𝓚 u ⊔ 𝓦 u : MeasurableSpace Ω) ≤ m := sup_le (𝓚.le u) (𝓦.le u)
  have h1 := condExp_sup_of_indep (le_iSup (fun t ↦ (𝓚 t : MeasurableSpace Ω)) u) h𝓚le (𝓦.le u)
    (indep_of_indep_of_le_right hind (le_iSup (fun t ↦ (𝓦 t : MeasurableSpace Ω)) u)) hξm hξ
  rw [← setIntegral_condExp hsup hξ (hB u hu)]
  exact setIntegral_congr_ae (hsup _ (hB u hu)) (h1.mono fun ω hω _ ↦ hω)

/-- The pull-back of a right-continuous filtration by a surjective map is right-continuous. -/
theorem isRightContinuous_comap {Ω' : Type*} {m' : MeasurableSpace Ω'} {𝓕 : Filtration ℝ≥0 m}
    [h𝓕 : 𝓕.IsRightContinuous] {π : Ω' → Ω} (hπ : Measurable π) (hs : Function.Surjective π) :
    (𝓕.comap π hπ).IsRightContinuous := by
  refine ⟨fun s A hA ↦ ?_⟩
  rw [Filtration.rightCont_eq] at hA
  simp only [MeasurableSpace.measurableSet_iInf] at hA
  obtain ⟨B, -, rfl⟩ := hA (s + 1) (by simp)
  refine ⟨B, h𝓕.RC s B ?_, rfl⟩
  rw [Filtration.rightCont_eq]
  simp only [MeasurableSpace.measurableSet_iInf]
  intro u hu
  obtain ⟨C, hC, hCB⟩ := hA u hu
  rwa [← hs.preimage_injective hCB]

end Extension

/-! ### Brownian motion and measure-preserving maps -/

/-- A Brownian motion composed with a measure-preserving map is a Brownian motion. -/
theorem isBrownianVec_comp_measurePreserving {Ω E ι : Type*} [Fintype ι] {m : MeasurableSpace Ω} {mE : MeasurableSpace E}
    {P : Measure Ω} {ν : Measure E} {f : Ω → E} (hf : MeasurePreserving f P ν)
    {W : ℝ≥0 → E → EuclideanSpace ℝ ι} (hWm : ∀ t, Measurable (W t)) (hW : IsBrownianVec W ν) :
    IsBrownianVec (fun t ω ↦ W t (f ω)) P where
  isBrownianReal i :=
    { hasLaw := fun J ↦ ((hW.isBrownianReal i).hasLaw J).comp hf.hasLaw
      cont := hf.quasiMeasurePreserving.ae (hW.isBrownianReal i).cont }
  iIndepFun := by
    have hm (i : ι) : Measurable fun e (t : ℝ≥0) ↦ W t e i :=
      Measurable.of_eval fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hWm t)
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun S sets hsets ↦ ?_
    have h := iIndepFun_iff_measure_inter_preimage_eq_mul.1 hW.iIndepFun S hsets
    have hpre : (⋂ i ∈ S, (fun ω (t : ℝ≥0) ↦ W t (f ω) i) ⁻¹' sets i) =
        f ⁻¹' ⋂ i ∈ S, (fun e (t : ℝ≥0) ↦ W t e i) ⁻¹' sets i := by
      simp only [Set.preimage_iInter]
      rfl
    rw [hpre, hf.measure_preimage (Finset.measurableSet_biInter S fun i hi ↦ hm i (hsets i hi)).nullMeasurableSet, h]
    exact Finset.prod_congr rfl fun i hi ↦
      (hf.measure_preimage (hm i (hsets i hi)).nullMeasurableSet).symm

/-! ### The product extension -/

/-- [kallenberg2021], before Theorem 19.4: every filtered space with a right-continuous filtration
has a standard extension that carries a Brownian motion in `ℝ^d`, for the new filtration,
independent of the original space. It is the completed product with the space of a Brownian motion,
with the augmented product filtration. -/
theorem exists_isStandardExtensionBy_brownian {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (d : ℕ) :
    ∃ (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : Measure Ω') (𝓖 : Filtration ℝ≥0 m') (π : Ω' → Ω)
      (B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧ IsStandardExtensionBy 𝓕 P 𝓖 P' π ∧
        IsFiltrationBrownianVec 𝓖 P' B ∧ IndepFun (fun ω t ↦ B t ω) π P' := by
  obtain ⟨E, mE, ν, W, hν, hWm, -, hWc, hW⟩ := Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous d
  have hE : Nonempty E := nonempty_of_isProbabilityMeasure ν
  let P₁ : Measure (Ω × E) := P.prod ν
  let 𝓦 : Filtration ℝ≥0 mE := Filtration.induced W hWm
  let 𝓗 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Ω × E)) :=
    𝓕.comap Prod.fst measurable_fst ⊔ 𝓦.comap Prod.snd measurable_snd
  have hfst : MeasurePreserving Prod.fst P₁ P := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd P₁ ν := measurePreserving_snd
  -- the two factors are independent
  have hind : Indep (m.comap (Prod.fst : Ω × E → Ω)) (mE.comap (Prod.snd : Ω × E → E)) P₁ :=
    (IndepFun_iff_Indep _ _ _).1 (indepFun_prod (X := id) (Y := id) measurable_id measurable_id)
  -- the Brownian motion for the product filtration
  have hB₁ : HasIndepFutureIncrements (fun t (ω : Ω × E) ↦ W t ω.2) 𝓗 P₁ := by
    have hWi := Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced hWm hW
    refine ⟨fun t ↦ ?_, fun s ↦ ?_⟩
    · have h1 : Measurable[(𝓦 t).comap (Prod.snd : Ω × E → E)] fun ω : Ω × E ↦ W t ω.2 :=
        (hWi.adapted t).comp (comap_measurable _)
      exact h1.mono le_sup_right le_rfl
    · have hF : MeasurableSpace.comap (fun e (t : ℝ≥0) ↦ W (s + t) e - W s e) inferInstance ≤ mE :=
        (Measurable.of_eval fun t ↦ (hWm _).sub (hWm _)).comap_le
      have h2 := indep_comap_of_measurePreserving hsnd hF (𝓦.le s) (hWi.indep s)
      rw [MeasurableSpace.comap_comp] at h2
      have hF' : MeasurableSpace.comap (fun (ω : Ω × E) (t : ℝ≥0) ↦ W (s + t) ω.2 - W s ω.2) inferInstance ≤
          mE.comap (Prod.snd : Ω × E → E) :=
        MeasurableSpace.comap_comp.symm.le.trans (MeasurableSpace.comap_mono hF)
      refine (indep_sup_left_of_indep_sup ((𝓕.comap Prod.fst measurable_fst).le s)
        ((𝓦.comap Prod.snd measurable_snd).le s) (hF'.trans measurable_snd.comap_le) ?_ h2.symm).symm
      exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind (sup_le
        (MeasurableSpace.comap_mono (𝓦.le s)) hF')) (MeasurableSpace.comap_mono (𝓕.le s))
  -- the completed space
  have hP₁ : IsProbabilityMeasure P₁ := inferInstanceAs (IsProbabilityMeasure (P.prod ν))
  have hP' : IsProbabilityMeasure P₁.completion := ⟨measure_univ (μ := P₁)⟩
  let π : NullMeasurableSpace (Ω × E) P₁ → Ω := fun ω ↦ Prod.fst (α := Ω) (β := E) ω
  let σ : NullMeasurableSpace (Ω × E) P₁ → E := fun ω ↦ Prod.snd (α := Ω) (β := E) ω
  have hπ : MeasurePreserving π P₁.completion P := measurePreserving_completion hfst
  have hσ : MeasurePreserving σ P₁.completion ν := measurePreserving_completion hsnd
  have hπs : Function.Surjective π := Prod.fst_surjective
  have hind' := indep_completion hind
  obtain ⟨⟨hrc, hcomp, hle⟩, -⟩ := augmentation_isLeast 𝓗 P₁
  have hB₂ := hasIndepFutureIncrements_augmentation (P := P₁) (ae_of_all _ fun ω ↦ hWc ω.2) hB₁
  have hrc' : (𝓕.comap π hπ.measurable).IsRightContinuous := isRightContinuous_comap _ hπs
  refine ⟨NullMeasurableSpace (Ω × E) P₁, inferInstance, P₁.completion, 𝓗.augmentation P₁, π,
    fun t ω ↦ W t (σ ω), hP',
    ⟨hπ, hπs, hrc, hcomp, ?_⟩, ⟨isBrownianVec_comp_measurePreserving hσ hWm hW, hB₂⟩, ?_⟩
  · refine isStandardExtension_of_ae_eq_sup (𝓦 := 𝓦.comap σ hσ.measurable)
      (fun t A hA ↦ hle t A ((le_sup_left : _ ≤ 𝓗 t) A hA)) ?_
      fun s A hA ↦ ((augmentation_eq 𝓗 P₁ s).1 A).1 hA
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind'
      (iSup_le fun t ↦ MeasurableSpace.comap_mono (𝓦.le t))) (iSup_le fun t ↦ MeasurableSpace.comap_mono (𝓕.le t))
  · refine (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left hind'.symm ?_)
    have h1 : Measurable fun e (t : ℝ≥0) ↦ W t e := Measurable.of_eval hWm
    exact MeasurableSpace.comap_comp.symm.le.trans (MeasurableSpace.comap_mono h1.comap_le)

end Kallenberg.Internal.BrownianCalculus
