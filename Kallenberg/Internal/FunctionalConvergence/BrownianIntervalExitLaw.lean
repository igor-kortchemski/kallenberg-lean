/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Order.IntermediateValue
public import Kallenberg.Brownian.StrongMarkov
public import Kallenberg.Internal.Brownian.Reflection
public import Kallenberg.Internal.FunctionalConvergence.SkorohodEmbeddingChecks
public import Kallenberg.Internal.FunctionalConvergence.RandomPairHittingOptionality
public import Kallenberg.Internal.FunctionalConvergence.BrownianOptionalTimeMoments
public import Kallenberg.Internal.FunctionalConvergence.Independence
public import Kallenberg.Internal.FunctionalConvergence.PathMeasurability

/-! # Auxiliary results: law and moments at the exit from a random interval

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodEmbedding`.

* `isFiltrationBrownianReal_of_indepFun`: a Brownian motion stays Brownian when an independent
  variable is added to its induced filtration.
* `hasLaw_stoppedValue_pairHittingTime_const`: the law and the moments at the exit from a fixed
  interval.
* `lintegral_pair_path_eq`: integration over an independent pair and path, one after the other.
* `hasLaw_stoppedValue_pairHittingTime`: the law and the moments at the exit from an independent
  random interval. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ} {α β : Ω → ℝ}

/-! ### The enlarged filtration -/

/-- Step for [kallenberg2021], Lemma 22.5: if `Z` is independent of the Brownian motion `B`, then
`B` is a Brownian motion for the filtration `σ(Z ; B_s, s ≤ t)`. -/
theorem isFiltrationBrownianReal_of_indepFun {E : Type*} [MeasurableSpace E] {Z : Ω → E} {B : ℝ≥0 → Ω → ℝ}
    {𝓕 : Filtration ℝ≥0 m} (hB : IsBrownianReal B P) (hindep : IndepFun Z (fun ω t ↦ B t ω) P)
    (h𝓕 : ∀ t, 𝓕 t = MeasurableSpace.comap Z inferInstance ⊔ ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance) :
    IsFiltrationBrownianReal 𝓕 P B := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hle (s t : ℝ≥0) (hst : s ≤ t) : MeasurableSpace.comap (B s) inferInstance ≤ 𝓕 t := by
    rw [h𝓕 t]
    exact (le_iSup₂ (f := fun s (_ : s ≤ t) ↦ MeasurableSpace.comap (B s) inferInstance) s hst).trans le_sup_right
  have had (t : ℝ≥0) : Measurable[𝓕 t] (B t) := (comap_measurable (B t)).mono (hle t t le_rfl) le_rfl
  have hBm (t : ℝ≥0) : Measurable (B t) := (had t).mono (𝓕.le t) le_rfl
  have hpath : Measurable[MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance] fun ω t ↦ B t ω :=
    comap_measurable _
  have hev (t : ℝ≥0) : Measurable[MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance] (B t) :=
    (measurable_pi_apply t).comp hpath
  refine ⟨hB, fun t ↦ (had t), fun s ↦ ?_⟩
  have hind := (Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced_real hBm hB).indep s
  have hsup : (⨆ (u : ℝ≥0) (_ : u ≤ s), MeasurableSpace.comap (B u) inferInstance) ≤ Filtration.induced B hBm s :=
    iSup₂_le fun u hu ↦
      ((Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced_real hBm hB).adapted u).comap_le.trans
        ((Filtration.induced B hBm).mono hu)
  have hA : MeasurableSpace.comap Z inferInstance ≤ m := by
    refine le_trans ?_ (𝓕.le 0)
    rw [h𝓕 0]
    exact le_sup_left
  have hC : Measurable fun ω (t : ℝ≥0) ↦ B (s + t) ω - B s ω :=
    measurable_pi_iff.2 fun t ↦ (hBm _).sub (hBm _)
  rw [h𝓕 s]
  refine (indep_sup_left_of_indep_sup hA (iSup₂_le fun u _ ↦ (hBm u).comap_le) hC.comap_le ?_
    (indep_of_indep_of_le_left hind.symm hsup)).symm
  refine indep_of_indep_of_le_right hindep (sup_le (iSup₂_le fun u _ ↦ (hev u).comap_le) ?_)
  have hincr : Measurable fun (w : ℝ≥0 → ℝ) (t : ℝ≥0) ↦ w (s + t) - w s :=
    measurable_pi_iff.2 fun t ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
  exact (hincr.comp hpath).comap_le

/-! ### The exit from a fixed interval -/

/-- Up to the hitting time of `a` or `b`, a continuous path from `0` stays in `[a, b]`. -/
private theorem mem_Icc_of_le_pairHittingTime {X : ℝ≥0 → Ω → ℝ} {a b : ℝ} {ω : Ω} (hX : Continuous fun t ↦ X t ω)
    (h0 : X 0 ω = 0) (ha : a ≤ 0) (hb : 0 ≤ b) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ pairHittingTime X (fun _ ↦ a) (fun _ ↦ b) ω) : X t ω ∈ Set.Icc a b := by
  have key (u : ℝ≥0) (hut : u ≤ t) (hu : X u ω = a ∨ X u ω = b) : u = t := by
    have h : pairHittingTime X (fun _ ↦ a) (fun _ ↦ b) ω ≤ (u : WithTop ℝ≥0) := sInf_le ⟨u, hu, rfl⟩
    exact le_antisymm hut (WithTop.coe_le_coe.1 (ht.trans h))
  have hz : (0 : ℝ≥0) ≤ t := zero_le
  constructor
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨u, hu, hua⟩ := intermediate_value_Icc' hz hX.continuousOn
      (show a ∈ Set.Icc (X t ω) (X 0 ω) from ⟨hlt.le, by rw [h0]; exact ha⟩)
    have hut := key u hu.2 (Or.inl hua)
    subst hut
    exact hlt.ne hua
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨u, hu, hub⟩ := intermediate_value_Icc hz hX.continuousOn
      (show b ∈ Set.Icc (X 0 ω) (X t ω) from ⟨by rw [h0]; exact hb, hlt.le⟩)
    have hut := key u hu.2 (Or.inr hub)
    subst hut
    exact hlt.ne' hub

/-- Step for [kallenberg2021], Lemma 22.5: for a fixed pair `a ≤ 0 ≤ b` and a Brownian motion `B`
with continuous paths from `0`: the hitting time `τ` of `{a, b}` is almost surely finite, `B_τ` has
the centered law `ν_{a, b}` on `{a, b}`, `E τ = ∫ x² ν_{a, b}(dx)` and `E τ² ≤ 4 ∫ x⁴ ν_{a, b}(dx)`.
-/
theorem hasLaw_stoppedValue_pairHittingTime_const (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hB0 : ∀ ω, B 0 ω = 0) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    (∀ᵐ ω ∂P, pairHittingTime B (fun _ ↦ a) (fun _ ↦ b) ω < ⊤) ∧
      HasLaw (stoppedValue B (pairHittingTime B (fun _ ↦ a) fun _ ↦ b)) (Measure.centeredTwoPoint a b) P ∧
        ∫⁻ ω, (((pairHittingTime B (fun _ ↦ a) (fun _ ↦ b) ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ∂P =
          ∫⁻ x, ‖x‖ₑ ^ 2 ∂Measure.centeredTwoPoint a b ∧
          ∫⁻ ω, (((pairHittingTime B (fun _ ↦ a) (fun _ ↦ b) ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P ≤
            4 * ∫⁻ x, ‖x‖ₑ ^ 4 ∂Measure.centeredTwoPoint a b := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let 𝓖 : Filtration ℝ≥0 m :=
    { seq := fun t ↦ MeasurableSpace.comap (fun _ : Ω ↦ (a, b)) inferInstance ⊔
        ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance
      mono' := fun s t hst ↦ sup_le_sup_left (iSup₂_le fun u hu ↦
        le_iSup₂_of_le (f := fun u (_ : u ≤ t) ↦ MeasurableSpace.comap (B u) inferInstance) u (hu.trans hst) le_rfl) _
      le' := fun t ↦ sup_le (measurable_const (a := (a, b))).comap_le (iSup₂_le fun s _ ↦ (hBm s).comap_le) }
  have h𝓖 (t : ℝ≥0) : 𝓖 t = MeasurableSpace.comap (fun _ : Ω ↦ (a, b)) inferInstance ⊔
      ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance := rfl
  have hB𝓖 : IsFiltrationBrownianReal 𝓖 P B :=
    isFiltrationBrownianReal_of_indepFun hB (indepFun_const_left (a, b) _) h𝓖
  have hτ : IsStoppingTime 𝓖 (pairHittingTime B (fun _ ↦ a) fun _ ↦ b) := isStoppingTime_pairHittingTime hBc h𝓖
  have hbound (ω : Ω) (t : ℝ≥0) :
      |stoppedProcess B (pairHittingTime B (fun _ ↦ a) fun _ ↦ b) t ω| ≤ max |a| |b| := by
    have hmem : stoppedProcess B (pairHittingTime B (fun _ ↦ a) fun _ ↦ b) t ω ∈ Set.Icc a b := by
      rcases le_total (t : WithTop ℝ≥0) (pairHittingTime B (fun _ ↦ a) (fun _ ↦ b) ω) with h | h
      · rw [stoppedProcess_eq_of_le h]
        exact mem_Icc_of_le_pairHittingTime (hBc ω) (hB0 ω) ha hb h
      · rw [stoppedProcess_eq_of_ge h]
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
        rw [← hr]
        exact mem_Icc_of_le_pairHittingTime (hBc ω) (hB0 ω) ha hb hr.le
    exact abs_le_max_abs_abs hmem.1 hmem.2
  obtain ⟨hfin, hint, hmean, h2, h4⟩ :=
    integral_stoppedValue_eq_zero_and_lintegral_eq_of_isFiltrationBrownianReal hB𝓖 hτ
      (ae_of_all P fun ω ↦ hbound ω)
  have hlaw : HasLaw (stoppedValue B (pairHittingTime B (fun _ ↦ a) fun _ ↦ b)) (Measure.centeredTwoPoint a b) P := by
    refine ⟨hint.aemeasurable, (eq_centeredTwoPoint_iff ha hb).2 ⟨?_, ?_, ?_⟩⟩
    · exact (Measure.isProbabilityMeasure_map_iff hint.aemeasurable).2 this
    · rw [Measure.map_apply_of_aemeasurable hint.aemeasurable (by measurability)]
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hfin] with ω hω hmem
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hω.ne
      have h := ((pairHittingTime_eq_coe_iff (hBc ω) (hB0 ω) ha hb r).1 hr.symm).1
      apply hmem
      have e : stoppedValue B (pairHittingTime B (fun _ ↦ a) fun _ ↦ b) ω = B r ω := by
        rw [stoppedValue, ← hr]
        rfl
      rw [e]
      exact h
    · rw [integral_map hint.aemeasurable (by fun_prop)]
      exact hmean
  refine ⟨hfin, hlaw, h2.trans ?_, h4.trans_eq ?_⟩
  · exact hlaw.lintegral_comp (f := fun x ↦ ‖x‖ₑ ^ 2) (by fun_prop)
  · rw [hlaw.lintegral_comp (f := fun x ↦ ‖x‖ₑ ^ 4) (by fun_prop)]

/-! ### The exit from an independent random interval -/

/-- If the pair `(α, β)` with law `κ` is independent of the random continuous path `W`, the integral
of a function `G ≥ 0` of `α`, `β` and `W` is computed by integrating first over the path, for a
fixed pair, and then over the pair. -/
theorem lintegral_pair_path_eq [IsProbabilityMeasure P] {κ : Measure (ℝ × ℝ)} (hαβ : HasLaw (fun ω ↦ (α ω, β ω)) κ P)
    {W : Ω → C(ℝ≥0, ℝ)} (hW : Measurable W) (hindep : IndepFun (fun ω ↦ (α ω, β ω)) W P)
    {G : ℝ × ℝ × C(ℝ≥0, ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (α ω, β ω, W ω) ∂P = ∫⁻ p, ∫⁻ ω, G (p.1, p.2, W ω) ∂P ∂κ := by
  have hG' : Measurable fun q : (ℝ × ℝ) × C(ℝ≥0, ℝ) ↦ G (q.1.1, q.1.2, q.2) := hG.comp (by fun_prop)
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map hαβ.aemeasurable hW.aemeasurable).1 hindep
  rw [hαβ.map_eq] at hprod
  have : IsProbabilityMeasure (P.map W) := (Measure.isProbabilityMeasure_map_iff hW.aemeasurable).2 ‹_›
  calc ∫⁻ ω, G (α ω, β ω, W ω) ∂P
      = ∫⁻ q, G (q.1.1, q.1.2, q.2) ∂P.map fun ω ↦ ((α ω, β ω), W ω) :=
        (lintegral_map' hG'.aemeasurable (hαβ.aemeasurable.prodMk hW.aemeasurable)).symm
    _ = ∫⁻ p, ∫⁻ w, G (p.1, p.2, w) ∂P.map W ∂κ := by
        rw [hprod, lintegral_prod _ hG'.aemeasurable]
    _ = ∫⁻ p, ∫⁻ ω, G (p.1, p.2, W ω) ∂P ∂κ :=
        lintegral_congr fun p ↦ lintegral_map (hG.comp (by fun_prop)) hW

/-- [kallenberg2021], Lemma 22.5, the law and the moments: let `B` be a Brownian motion, and
`(α, β)` a random pair independent of `B`, whose law `κ` is carried by `(-∞, 0] × [0, ∞)` and
satisfies `μ = ∫ κ(dx dy) ν_{x, y}`. Let `τ = inf {t ≥ 0 ; B_t ∈ {α, β}}` and
`𝓕_t = σ(α, β ; B_s, s ≤ t)`. Then `B` is an `𝓕`-Brownian motion, `τ` is almost surely finite, `B_τ`
has law `μ`, `E τ = ∫ x² μ(dx)` and `E τ² ≤ 4 ∫ x⁴ μ(dx)`, in `[0, ∞]`. -/
theorem hasLaw_stoppedValue_pairHittingTime (hB : IsBrownianReal B P) {κ : Measure (ℝ × ℝ)} {μ : Measure ℝ}
    (hαβ : HasLaw (fun ω ↦ (α ω, β ω)) κ P) (hindep : IndepFun (fun ω ↦ (α ω, β ω)) (fun ω t ↦ B t ω) P)
    (hκ : κ (Set.Iic 0 ×ˢ Set.Ici 0)ᶜ = 0) (hμ : κ.bind (fun p ↦ Measure.centeredTwoPoint p.1 p.2) = μ)
    (h𝓕 : ∀ t, 𝓕 t = MeasurableSpace.comap (fun ω ↦ (α ω, β ω)) inferInstance ⊔
      ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance) :
    IsFiltrationBrownianReal 𝓕 P B ∧ (∀ᵐ ω ∂P, pairHittingTime B α β ω < ⊤) ∧
      HasLaw (stoppedValue B (pairHittingTime B α β)) μ P ∧
        ∫⁻ ω, (((pairHittingTime B α β ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ∂P = ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ ∧
          ∫⁻ ω, (((pairHittingTime B α β ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P ≤ 4 * ∫⁻ x, ‖x‖ₑ ^ 4 ∂μ := by
  classical
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  refine ⟨isFiltrationBrownianReal_of_indepFun hB hindep h𝓕, ?_⟩
  -- a version with continuous paths, as a random element of the path space
  obtain ⟨Y, hYm, hYc, hY0, hYB⟩ := Kallenberg.Internal.Brownian.exists_continuous_modification hB
  have hY : IsBrownianReal Y P :=
    { toIsPreBrownianReal := hB.toIsPreBrownianReal.congr fun t ↦ by
        filter_upwards [hYB] with ω hω using (hω t).symm
      cont := ae_of_all P hYc }
  let W : Ω → C(ℝ≥0, ℝ) := fun ω ↦ ⟨fun t ↦ Y t ω, hYc ω⟩
  have hW : Measurable W := ContinuousMap.measurable_iff_eval.2 hYm
  have hindY : IndepFun (fun ω ↦ (α ω, β ω)) (fun ω t ↦ Y t ω) P :=
    hindep.congr EventuallyEq.rfl (by filter_upwards [hYB] with ω hω using funext fun t ↦ (hω t).symm)
  have hindW : IndepFun (fun ω ↦ (α ω, β ω)) W P := by
    refine indep_of_indep_of_le_right hindY (Measurable.comap_le ?_)
    exact measurable_continuousMap_of_eval (𝓖 := MeasurableSpace.comap (fun ω t ↦ Y t ω) inferInstance) fun t ↦
      (measurable_pi_apply t).comp (comap_measurable fun ω t ↦ Y t ω)
  -- the hitting time and the value, as measurable functions of the pair and of the path
  let T : ℝ × ℝ × C(ℝ≥0, ℝ) → WithTop ℝ≥0 :=
    pairHittingTime (fun t (q : ℝ × ℝ × C(ℝ≥0, ℝ)) ↦ q.2.2 t) (fun q ↦ q.1) fun q ↦ q.2.1
  let V : ℝ × ℝ × C(ℝ≥0, ℝ) → ℝ := fun p ↦ if T p = ⊤ then 0 else p.2.2 ((T p).untopD 0)
  have hT : Measurable T := measurable_pairHittingTime_path
  have hV : Measurable V := measurable_eval_pairHittingTime_path
  have hTD : Measurable fun p ↦ (((T p).untopD 0 : ℝ≥0) : ℝ≥0∞) := (hT.untopD 0).coe_nnreal_ennreal
  have hTY (p : ℝ × ℝ) (ω : Ω) : T (p.1, p.2, W ω) = pairHittingTime Y (fun _ ↦ p.1) (fun _ ↦ p.2) ω := rfl
  have hVY (p : ℝ × ℝ) (ω : Ω) (h : pairHittingTime Y (fun _ ↦ p.1) (fun _ ↦ p.2) ω < ⊤) :
      V (p.1, p.2, W ω) = stoppedValue Y (pairHittingTime Y (fun _ ↦ p.1) fun _ ↦ p.2) ω := by
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h.ne
    have e : V (p.1, p.2, W ω) = if T (p.1, p.2, W ω) = ⊤ then 0 else Y ((T (p.1, p.2, W ω)).untopD 0) ω := rfl
    rw [e, hTY, stoppedValue, ← hr, ite_eq_right WithTop.coe_ne_top]
    rfl
  have hTB : ∀ᵐ ω ∂P, pairHittingTime B α β ω = T (α ω, β ω, W ω) := by
    filter_upwards [hYB] with ω hω
    have e : T (α ω, β ω, W ω) = sInf ((fun s : ℝ≥0 ↦ (s : WithTop ℝ≥0)) '' {s | Y s ω = α ω ∨ Y s ω = β ω}) := rfl
    rw [e]
    simp only [hω]
    rfl
  have hκ' : ∀ᵐ p ∂κ, p.1 ≤ 0 ∧ 0 ≤ p.2 := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hκ] with p hp
    exact not_not.1 hp
  have hconst (p : ℝ × ℝ) (hp : p.1 ≤ 0 ∧ 0 ≤ p.2) :=
    hasLaw_stoppedValue_pairHittingTime_const hY hYm hYc hY0 hp.1 hp.2
  have hν : Measurable fun p : ℝ × ℝ ↦ Measure.centeredTwoPoint p.1 p.2 :=
    measurable_and_isProbabilityMeasure_centeredTwoPoint.1
  have hbind {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
      ∫⁻ x, f x ∂μ = ∫⁻ p, ∫⁻ x, f x ∂Measure.centeredTwoPoint p.1 p.2 ∂κ := by
    rw [← hμ, Measure.lintegral_bind hν.aemeasurable hf.aemeasurable]
  -- finiteness
  have hfin : ∀ᵐ ω ∂P, T (α ω, β ω, W ω) < ⊤ := by
    have hS : MeasurableSet {q | T q = ⊤} := hT (measurableSet_singleton ⊤)
    have h0 : ∫⁻ ω, {q | T q = ⊤}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (α ω, β ω, W ω) ∂P = 0 := by
      rw [lintegral_pair_path_eq hαβ hW hindW (measurable_const.indicator hS)]
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [hκ'] with p hp
      refine lintegral_eq_zero_of_ae_eq_zero ?_
      filter_upwards [(hconst p hp).1] with ω hω
      have hn : (p.1, p.2, W ω) ∉ {q | T q = ⊤} := fun h ↦ hω.ne h
      exact Set.indicator_of_notMem hn fun _ ↦ (1 : ℝ≥0∞)
    have hm : AEMeasurable (fun ω ↦ {q | T q = ⊤}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (α ω, β ω, W ω)) P :=
      (measurable_const.indicator hS).comp_aemeasurable
        (hαβ.aemeasurable.fst.prodMk (hαβ.aemeasurable.snd.prodMk hW.aemeasurable))
    filter_upwards [(lintegral_eq_zero_iff' hm).1 h0] with ω hω
    refine lt_top_iff_ne_top.2 fun h ↦ ?_
    rw [Set.indicator_of_mem (show (α ω, β ω, W ω) ∈ {q | T q = ⊤} from h)] at hω
    exact one_ne_zero hω
  have hVm : AEMeasurable (fun ω ↦ V (α ω, β ω, W ω)) P :=
    hV.comp_aemeasurable (hαβ.aemeasurable.fst.prodMk (hαβ.aemeasurable.snd.prodMk hW.aemeasurable))
  have hVB : stoppedValue B (pairHittingTime B α β) =ᵐ[P] fun ω ↦ V (α ω, β ω, W ω) := by
    filter_upwards [hYB, hTB, hfin] with ω h1 h2 h3
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h3.ne
    have e : V (α ω, β ω, W ω) = if T (α ω, β ω, W ω) = ⊤ then 0 else Y ((T (α ω, β ω, W ω)).untopD 0) ω := rfl
    rw [e, stoppedValue, h2, ← hr, ite_eq_right WithTop.coe_ne_top, h1]
    rfl
  have hlaw : HasLaw (fun ω ↦ V (α ω, β ω, W ω)) μ P := by
    refine ⟨hVm, Measure.ext fun A hA ↦ ?_⟩
    have hf : Measurable (A.indicator fun _ ↦ (1 : ℝ≥0∞)) := measurable_const.indicator hA
    rw [← lintegral_indicator_one hA, ← lintegral_indicator_one hA]
    change ∫⁻ x, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂_ = ∫⁻ x, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂_
    rw [lintegral_map' hf.aemeasurable hVm, hbind hf]
    refine (lintegral_pair_path_eq hαβ hW hindW (hf.comp hV)).trans ?_
    refine lintegral_congr_ae ?_
    filter_upwards [hκ'] with p hp
    obtain ⟨hp1, hp2, -⟩ := hconst p hp
    rw [← hp2.lintegral_comp hf.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [hp1] with ω hω
    exact congrArg _ (hVY p ω hω)
  refine ⟨?_, hlaw.congr hVB, ?_, ?_⟩
  · filter_upwards [hTB, hfin] with ω h1 h2
    rw [h1]
    exact h2
  · calc ∫⁻ ω, (((pairHittingTime B α β ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ∂P
        = ∫⁻ ω, (((T (α ω, β ω, W ω)).untopD 0 : ℝ≥0) : ℝ≥0∞) ∂P :=
          lintegral_congr_ae (by filter_upwards [hTB] with ω h using by rw [h])
      _ = ∫⁻ p, ∫⁻ ω, (((T (p.1, p.2, W ω)).untopD 0 : ℝ≥0) : ℝ≥0∞) ∂P ∂κ :=
          lintegral_pair_path_eq hαβ hW hindW hTD
      _ = ∫⁻ p, ∫⁻ x, ‖x‖ₑ ^ 2 ∂Measure.centeredTwoPoint p.1 p.2 ∂κ :=
          lintegral_congr_ae (by filter_upwards [hκ'] with p hp using (hconst p hp).2.2.1)
      _ = ∫⁻ x, ‖x‖ₑ ^ 2 ∂μ := (hbind (by fun_prop)).symm
  · calc ∫⁻ ω, (((pairHittingTime B α β ω).untopD 0 : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P
        = ∫⁻ ω, (((T (α ω, β ω, W ω)).untopD 0 : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P :=
          lintegral_congr_ae (by filter_upwards [hTB] with ω h using by rw [h])
      _ = ∫⁻ p, ∫⁻ ω, (((T (p.1, p.2, W ω)).untopD 0 : ℝ≥0) : ℝ≥0∞) ^ 2 ∂P ∂κ :=
          lintegral_pair_path_eq hαβ hW hindW (hTD.pow_const 2)
      _ ≤ ∫⁻ p, 4 * ∫⁻ x, ‖x‖ₑ ^ 4 ∂Measure.centeredTwoPoint p.1 p.2 ∂κ :=
          lintegral_mono_ae (by filter_upwards [hκ'] with p hp using (hconst p hp).2.2.2)
      _ = 4 * ∫⁻ x, ‖x‖ₑ ^ 4 ∂μ := by
          rw [lintegral_const_mul' _ _ (by norm_num), hbind (by fun_prop)]

end Kallenberg.Internal.FunctionalConvergence
