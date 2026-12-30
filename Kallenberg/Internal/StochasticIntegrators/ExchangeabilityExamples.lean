/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticIntegrators.Definitions
public import Kallenberg.Internal.Exchangeability.IncrementSymmetryChecks
public import Kallenberg.Internal.Exchangeability.MixedLevyProcesses
public import Kallenberg.Internal.Exchangeability.BridgeExchangeability
public import Kallenberg.Internal.BrownianCalculus.BrownianDefinitionChecks

/-! # Stochastic integrators and predictable transformations helpers: restriction to `[0, 1]`, Lévy processes and the Brownian bridge

Lemmas for the proofs of the statements of
`Kallenberg.StochasticIntegrators.FiltrationExchangeability`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.StochasticIntegrators

section ConditionalExchangeability

/- The conditioning σ-field is bound before the ambient one, so that the latter is the inferred
instance. -/
variable {Ω : Type*} {𝓖 : MeasurableSpace Ω} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- If a family is independent of a σ-field and exchangeable, then it is exchangeable given that
σ-field. -/
theorem isExchangeableGiven_of_indep {ι S : Type*} [MeasurableSpace S]
    {D : ι → Ω → S} (h𝓖 : 𝓖 ≤ m)
    (hind : Indep (MeasurableSpace.comap (fun ω i ↦ D i ω) inferInstance) 𝓖 P)
    (hD : IsExchangeable D P) : IsExchangeableGiven 𝓖 D P := by
  rw [Kallenberg.Internal.Exchangeability.isExchangeable_iff_forall_perm] at hD
  intro A hA
  rw [Kallenberg.Internal.Exchangeability.isExchangeable_iff_forall_perm]
  intro π
  have hπ := hD π
  have hle (ρ : Equiv.Perm ι) :
      MeasurableSpace.comap (fun ω i ↦ D (ρ i) ω) inferInstance ≤
        MeasurableSpace.comap (fun ω i ↦ D i ω) inferInstance := by
    rintro _ ⟨B, hB, rfl⟩
    refine ⟨(fun x i ↦ x (ρ i)) ⁻¹' B, ?_, rfl⟩
    exact (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (ρ i)) hB
  have hmap (ρ : Equiv.Perm ι) :
      (P.restrict A).map (fun ω i ↦ D (ρ i) ω) = P A • P.map (fun ω i ↦ D i ω) := by
    have hρ := hD ρ
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply_of_aemeasurable hρ.aemeasurable_fst.restrict hB,
      Measure.smul_apply, smul_eq_mul, Measure.map_apply_of_aemeasurable hπ.aemeasurable_snd hB,
      Measure.restrict_apply₀' (h𝓖 A hA).nullMeasurableSet]
    have hi := (Indep_iff _ _ _).1 (indep_of_indep_of_le_left hind (hle ρ))
      ((fun ω i ↦ D (ρ i) ω) ⁻¹' B) A ⟨B, hB, rfl⟩ hA
    rw [hi, hρ.measure_mem_eq hB, mul_comm]
  refine ⟨hπ.aemeasurable_fst.restrict, hπ.aemeasurable_snd.restrict, ?_⟩
  simpa using (hmap π).trans (hmap (Equiv.refl ι)).symm

/-- Affine transforms with a measurable coefficient remain exchangeable given a σ-field independent
of the original family. -/
private lemma isExchangeableGiven_affine_of_indep [IsProbabilityMeasure P] {n : ℕ}
    {C : Ω → ℝ} {Δ : Fin n → Ω → ℝ} (a b : ℝ) (h𝓖 : 𝓖 ≤ m) (hC : Measurable[𝓖] C)
    (hΔm : ∀ i, AEMeasurable (Δ i) P)
    (hind : Indep (MeasurableSpace.comap (fun ω i ↦ Δ i ω) inferInstance) 𝓖 P)
    (hΔ : IsExchangeable Δ P) :
    IsExchangeableGiven 𝓖 (fun i ω ↦ a * Δ i ω - b * C ω) P := by
  rw [Kallenberg.Internal.Exchangeability.isExchangeable_iff_forall_perm] at hΔ
  intro A hA
  rw [Kallenberg.Internal.Exchangeability.isExchangeable_iff_forall_perm]
  intro π
  have hΔπ := hΔ π
  have hCm : Measurable C := hC.mono h𝓖 le_rfl
  have hblock (ρ : Equiv.Perm (Fin n)) : AEMeasurable (fun ω i ↦ Δ (ρ i) ω) P :=
    aemeasurable_pi_iff.2 fun i ↦ hΔm (ρ i)
  have hle (ρ : Equiv.Perm (Fin n)) :
      MeasurableSpace.comap (fun ω i ↦ Δ (ρ i) ω) inferInstance ≤
        MeasurableSpace.comap (fun ω i ↦ Δ i ω) inferInstance := by
    rintro _ ⟨B, hB, rfl⟩
    refine ⟨(fun x i ↦ x (ρ i)) ⁻¹' B, ?_, rfl⟩
    exact (measurable_pi_iff.2 fun i ↦ measurable_pi_apply (ρ i)) hB
  have hprod (ρ : Equiv.Perm (Fin n)) :
      ((P.restrict A).map C).prod (P.map fun ω i ↦ Δ (ρ i) ω) =
        (P.restrict A).map (fun ω ↦ (C ω, fun i ↦ Δ (ρ i) ω)) := by
    refine Measure.prod_eq fun U V hU hV ↦ ?_
    rw [Measure.map_apply_of_aemeasurable
        ((hCm.aemeasurable.restrict).prodMk (hblock ρ).restrict) (hU.prod hV),
      Measure.map_apply hCm hU, Measure.map_apply_of_aemeasurable (hblock ρ) hV,
      Measure.restrict_apply₀' (h𝓖 A hA).nullMeasurableSet,
      Measure.restrict_apply₀' (h𝓖 A hA).nullMeasurableSet, mul_comm,
      ← (Indep_iff _ _ _).1 (indep_of_indep_of_le_left hind (hle ρ)) _ _
        ⟨V, hV, rfl⟩ ((hC hU).inter hA)]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  let Ψ : ℝ × (Fin n → ℝ) → (Fin n → ℝ) := fun p i ↦ a * p.2 i - b * p.1
  have hΨ : Measurable Ψ := measurable_pi_iff.2 fun i ↦
    (measurable_const.mul ((measurable_pi_apply i).comp measurable_snd)).sub
      (measurable_const.mul measurable_fst)
  have hjoint : IdentDistrib (fun ω ↦ (C ω, fun i ↦ Δ (π i) ω))
      (fun ω ↦ (C ω, fun i ↦ Δ i ω)) (P.restrict A) (P.restrict A) := by
    refine ⟨(hCm.aemeasurable.prodMk (hblock π)).restrict,
      (hCm.aemeasurable.prodMk (hblock (Equiv.refl _))).restrict, ?_⟩
    rw [← hprod π]
    exact (congrArg (fun μ : Measure (Fin n → ℝ) ↦ ((P.restrict A).map C).prod μ) hΔπ.map_eq).trans
      (by simpa using hprod (Equiv.refl (Fin n)))
  simpa only [Ψ, Function.comp_def] using hjoint.comp hΨ

end ConditionalExchangeability

section BridgeTimeChange

variable {Ω : Type*} {r u : I}

/-- The affine map sending the normalized future interval back to the interval after `r`. -/
private noncomputable def bridgeTimeForward (r x : I) : I :=
  ⟨(r : ℝ) + (1 - (r : ℝ)) * (x : ℝ),
    add_nonneg r.2.1 (mul_nonneg (sub_nonneg.mpr r.2.2) x.2.1), by
      have h := mul_nonneg (sub_nonneg.mpr r.2.2) (sub_nonneg.mpr x.2.2)
      nlinarith [r.2.2, x.2.2]⟩

/-- The time in the normalized future corresponding to a time after `r`. -/
private noncomputable def bridgeTimeBackward (r u : I) (hr : r < 1) (hu : r ≤ u) : I :=
  ⟨((u : ℝ) - (r : ℝ)) / (1 - (r : ℝ)),
    div_nonneg (sub_nonneg.mpr (show (r : ℝ) ≤ (u : ℝ) from hu))
      (sub_pos.mpr (show (r : ℝ) < 1 from hr)).le,
    (div_le_one (sub_pos.mpr (show (r : ℝ) < 1 from hr))).2 (by nlinarith [u.2.2])⟩

private lemma bridgeTimeForward_backward (hr : r < 1) (hu : r ≤ u) :
    bridgeTimeForward r (bridgeTimeBackward r u hr hu) = u := by
  apply Subtype.ext
  simp only [bridgeTimeForward, bridgeTimeBackward]
  have hr0 : 1 - (r : ℝ) ≠ 0 := (sub_pos.mpr (show (r : ℝ) < 1 from hr)).ne'
  field_simp [hr0]
  ring

private lemma strictMono_bridgeTimeForward (hr : r < 1) : StrictMono (bridgeTimeForward r) := by
  intro x y hxy
  apply Subtype.mk_lt_mk.2
  change (r : ℝ) + (1 - (r : ℝ)) * (x : ℝ) < (r : ℝ) + (1 - (r : ℝ)) * (y : ℝ)
  have hpos : 0 < 1 - (r : ℝ) := sub_pos.mpr (show (r : ℝ) < 1 from hr)
  have hxy' : (x : ℝ) < (y : ℝ) := hxy
  nlinarith

private lemma bridgeTimeBackward_le {u v : I} (hr : r < 1) (hu : r ≤ u) (hv : r ≤ v) (huv : u ≤ v) :
    bridgeTimeBackward r u hr hu ≤ bridgeTimeBackward r v hr hv := by
  apply Subtype.mk_le_mk.2
  exact (div_le_div_iff_of_pos_right (sub_pos.mpr (show (r : ℝ) < 1 from hr))).2
    (sub_le_sub_right (show (u : ℝ) ≤ (v : ℝ) from huv) (r : ℝ))

private lemma dist_bridgeTimeBackward {u v : I} (hr : r < 1) (hu : r ≤ u) (hv : r ≤ v) (huv : u ≤ v) :
    dist (bridgeTimeBackward r u hr hu) (bridgeTimeBackward r v hr hv) = dist u v / (1 - (r : ℝ)) := by
  have hle := bridgeTimeBackward_le hr hu hv huv
  rw [dist_comm, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg
      (sub_nonneg.mpr (show (bridgeTimeBackward r u hr hu : ℝ) ≤ bridgeTimeBackward r v hr hv from hle)),
    dist_comm, Subtype.dist_eq, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (show (u : ℝ) ≤ (v : ℝ) from huv))]
  change ((v : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) - ((u : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) =
    ((v : ℝ) - (u : ℝ)) / (1 - (r : ℝ))
  ring

private lemma toNNReal_add_mul_bridgeTimeBackward (hr : r < 1) (hu : r ≤ u) :
    unitInterval.toNNReal r + (1 - unitInterval.toNNReal r) *
      unitInterval.toNNReal (bridgeTimeBackward r u hr hu) = unitInterval.toNNReal u := by
  apply NNReal.coe_injective
  have hr1 : unitInterval.toNNReal r ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    simpa using r.2.2
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hr1, NNReal.coe_one, unitInterval.coe_toNNReal]
  exact congrArg Subtype.val (bridgeTimeForward_backward hr hu)

private lemma disjoint_bridgeTimeBackward {u v u' v' : I} (hr : r < 1)
    (hu : r ≤ u) (hv : r ≤ v) (hu' : r ≤ u') (hv' : r ≤ v')
    (h : Disjoint (Set.Ioc u v) (Set.Ioc u' v')) :
    Disjoint (Set.Ioc (bridgeTimeBackward r u hr hu) (bridgeTimeBackward r v hr hv))
      (Set.Ioc (bridgeTimeBackward r u' hr hu') (bridgeTimeBackward r v' hr hv')) := by
  rw [Set.disjoint_left] at h ⊢
  intro x hx hx'
  apply h (show bridgeTimeForward r x ∈ Set.Ioc u v from ?_) (show bridgeTimeForward r x ∈ Set.Ioc u' v' from ?_)
  · constructor
    · simpa only [bridgeTimeForward_backward hr hu] using strictMono_bridgeTimeForward hr hx.1
    · simpa only [bridgeTimeForward_backward hr hv] using (strictMono_bridgeTimeForward hr).monotone hx.2
  · constructor
    · simpa only [bridgeTimeForward_backward hr hu'] using strictMono_bridgeTimeForward hr hx'.1
    · simpa only [bridgeTimeForward_backward hr hv'] using (strictMono_bridgeTimeForward hr).monotone hx'.2

private lemma isDisjointEqualLength_bridgeTimeBackward {n : ℕ} {s t : Fin n → I} {h : ℝ}
    (hr : r < 1) (hrs : ∀ i, r ≤ s i) (hst : IsDisjointEqualLength s t h) :
    IsDisjointEqualLength (fun i ↦ bridgeTimeBackward r (s i) hr (hrs i))
      (fun i ↦ bridgeTimeBackward r (t i) hr ((hrs i).trans (hst.le i))) (h / (1 - (r : ℝ))) where
  le i := bridgeTimeBackward_le hr (hrs i) ((hrs i).trans (hst.le i)) (hst.le i)
  dist_eq i := by rw [dist_bridgeTimeBackward hr (hrs i) ((hrs i).trans (hst.le i)) (hst.le i), hst.dist_eq i]
  pairwise_disjoint i j hij := disjoint_bridgeTimeBackward hr (hrs i) ((hrs i).trans (hst.le i))
    (hrs j) ((hrs j).trans (hst.le j)) (hst.pairwise_disjoint hij)

private lemma bridgeTimeBackward_sub {u v : I} (hr : r < 1) (hu : r ≤ u) (hv : r ≤ v) (huv : u ≤ v) :
    (bridgeTimeBackward r v hr hv : ℝ) - (bridgeTimeBackward r u hr hu : ℝ) =
      dist u v / (1 - (r : ℝ)) := by
  have h := dist_bridgeTimeBackward hr hu hv huv
  rw [dist_comm, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg
    (sub_nonneg.mpr (show (bridgeTimeBackward r u hr hu : ℝ) ≤ bridgeTimeBackward r v hr hv from
      bridgeTimeBackward_le hr hu hv huv))] at h
  exact h

private lemma bridgeFuture_mul_sqrt (X : ℝ≥0 → Ω → ℝ) (hr : r < 1) (hu : r ≤ u) (ω : Ω) :
    √(1 - (r : ℝ)) * bridgeFuture X (unitInterval.toNNReal r) (bridgeTimeBackward r u hr hu) ω =
      X (unitInterval.toNNReal u) ω - (1 - (bridgeTimeBackward r u hr hu : ℝ)) * X (unitInterval.toNNReal r) ω := by
  rw [bridgeFuture, toNNReal_add_mul_bridgeTimeBackward hr hu]
  have hsqrt : √(1 - (r : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.2 (sub_pos.mpr (show (r : ℝ) < 1 from hr))).ne'
  simp only [unitInterval.coe_toNNReal]
  field_simp [hsqrt]

private lemma bridge_affine_increment (X : ℝ≥0 → Ω → ℝ) {n : ℕ} {s t : Fin n → I} {h : ℝ}
    (hr : r < 1) (hrs : ∀ i, r ≤ s i) (hst : IsDisjointEqualLength s t h) (i : Fin n) (ω : Ω) :
    √(1 - (r : ℝ)) *
        (bridgeFuture X (unitInterval.toNNReal r) (bridgeTimeBackward r (t i) hr ((hrs i).trans (hst.le i))) ω -
          bridgeFuture X (unitInterval.toNNReal r) (bridgeTimeBackward r (s i) hr (hrs i)) ω) -
      (h / (1 - (r : ℝ))) * X (unitInterval.toNNReal r) ω =
        X (unitInterval.toNNReal (t i)) ω - X (unitInterval.toNNReal (s i)) ω := by
  rw [mul_sub, bridgeFuture_mul_sqrt X hr ((hrs i).trans (hst.le i)), bridgeFuture_mul_sqrt X hr (hrs i)]
  have hlen := bridgeTimeBackward_sub hr (hrs i) ((hrs i).trans (hst.le i)) (hst.le i)
  rw [hst.dist_eq i] at hlen
  rw [← hlen]
  ring

end BridgeTimeChange

section FiltrationExchangeable

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

/-- The restriction to `[0, 1]` of an `𝓕`-exchangeable process on `ℝ≥0` is exchangeable for the
restricted filtration. -/
theorem isFiltrationExchangeableProcess_restrict_unitInterval {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E} (hX : IsFiltrationExchangeableProcess 𝓕 X P) :
    IsFiltrationExchangeableProcess (𝓕.reindex unitInterval.toNNReal unitInterval.monotone_toNNReal)
      (fun t : I ↦ X (unitInterval.toNNReal t)) P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    exact hX.adapted (unitInterval.toNNReal t)
  · simpa using hX.zero
  · intro t
    exact TendstoInMeasure.comp (f := X) (ns := unitInterval.toNNReal)
      (hX.isContinuousInProbability (unitInterval.toNNReal t))
      (unitInterval.toNNReal_continuous.tendsto t)
  · intro r n s t h hst hrs
    exact hX.isExchangeableGiven (unitInterval.toNNReal r) n
      (fun i ↦ unitInterval.toNNReal (s i)) (fun i ↦ unitInterval.toNNReal (t i)) h
      (Kallenberg.Internal.Exchangeability.isDisjointEqualLength_toNNReal hst) hrs

/-- [kallenberg2021], after Theorem 27.16: a Lévy process with independent future increments for `𝓕`
is `𝓕`-exchangeable. -/
theorem isFiltrationExchangeableProcess_of_isLevyProcess {𝓕 : Filtration ℝ≥0 m}
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess X P)
    (h𝓕 : HasIndepFutureIncrements X 𝓕 P) : IsFiltrationExchangeableProcess 𝓕 X P := by
  refine ⟨h𝓕.adapted, hX.zero, hX.tendstoInMeasure, ?_⟩
  intro r n s t h hst hrs
  refine isExchangeableGiven_of_indep (𝓕.le r) ?_ ?_
  · let Φ : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin d)) :=
      fun y i ↦ y (t i - r) - y (s i - r)
    have hΦ : Measurable Φ := measurable_pi_iff.2 fun i ↦
      (measurable_pi_apply (t i - r)).sub (measurable_pi_apply (s i - r))
    have e : (fun ω i ↦ X (t i) ω - X (s i) ω) =
        Φ ∘ fun ω (u : ℝ≥0) ↦ X (r + u) ω - X r ω := by
      funext ω i
      simp only [Function.comp_apply]
      dsimp only [Φ]
      rw [add_tsub_cancel_of_le (hrs i), add_tsub_cancel_of_le ((hrs i).trans (hst.le i))]
      abel
    rw [e, ← MeasurableSpace.comap_comp]
    exact indep_of_indep_of_le_left (h𝓕.indep r) (MeasurableSpace.comap_mono hΦ.comap_le)
  · have hinc := Kallenberg.Internal.Exchangeability.iIndepFun_increments_of_isLevyProcess hX hst
    rintro _ ⟨π, rfl⟩ _ ⟨π', rfl⟩
    exact IdentDistrib.pi (fun i ↦ hinc.2 (π i) (π' i))
      (hinc.1.precomp π.injective) (hinc.1.precomp π'.injective)

/-- [kallenberg2021], after Theorem 27.16: an `𝓕`-Brownian bridge is exchangeable on `[0, 1]` for
the restricted filtration. -/
theorem isFiltrationExchangeableProcess_of_isFiltrationBrownianBridge {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}
    (hX : IsFiltrationBrownianBridge 𝓕 P X) :
    IsFiltrationExchangeableProcess (𝓕.reindex unitInterval.toNNReal unitInterval.monotone_toNNReal)
      (fun t : I ↦ X (unitInterval.toNNReal t)) P := by
  have hBridge : IsBrownianBridgeReal (fun t : I ↦ X (unitInterval.toNNReal t)) P :=
    Kallenberg.Internal.BrownianCalculus.isBrownianBridgeReal_of_isFiltrationBrownianBridge hX
  have hP : IsProbabilityMeasure P := hBridge.isGaussianProcess.isProbabilityMeasure
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    exact hX.adapted (unitInterval.toNNReal t)
  · simpa using hX.zero
  · exact (Kallenberg.Internal.Exchangeability.isExchangeableProcess_and_not_isRotatableProcess_of_isBrownianBridgeReal
      hBridge).1.isContinuousInProbability
  · intro r n s t h hst hrs
    by_cases hr : r = 1
    · subst r
      have hs : ∀ i, s i = 1 := fun i ↦ le_antisymm (s i).2.2 (hrs i)
      have ht : ∀ i, t i = 1 := fun i ↦ le_antisymm (t i).2.2 ((hrs i).trans (hst.le i))
      intro A hA
      simp only [hs, ht, sub_self]
      rintro _ ⟨π, rfl⟩ _ ⟨π', rfl⟩
      exact ⟨by fun_prop, by fun_prop, rfl⟩
    · have hr : r < 1 := lt_of_le_of_ne r.2.2 hr
      have hrNN : unitInterval.toNNReal r < 1 := by
        rw [← NNReal.coe_lt_coe]
        simpa using hr
      have hB := hX.isBrownianBridgeReal (unitInterval.toNNReal r) hrNN
      have hBex := (Kallenberg.Internal.Exchangeability.isExchangeableProcess_and_not_isRotatableProcess_of_isBrownianBridgeReal
        hB).1
      let Δ : Fin n → Ω → ℝ := fun i ω ↦
        bridgeFuture X (unitInterval.toNNReal r) (bridgeTimeBackward r (t i) hr ((hrs i).trans (hst.le i))) ω -
          bridgeFuture X (unitInterval.toNNReal r) (bridgeTimeBackward r (s i) hr (hrs i)) ω
      have hΔ : IsExchangeable Δ P := hBex.hasExchangeableIncrements n _ _ _
        (isDisjointEqualLength_bridgeTimeBackward hr hrs hst)
      have hΔm (i : Fin n) : AEMeasurable (Δ i) P :=
        (hB.isGaussianProcess.aemeasurable _).sub (hB.isGaussianProcess.aemeasurable _)
      have hind : Indep (MeasurableSpace.comap (fun ω i ↦ Δ i ω) inferInstance) (𝓕 (unitInterval.toNNReal r)) P := by
        let Φ : (I → ℝ) → (Fin n → ℝ) := fun y i ↦
          y (bridgeTimeBackward r (t i) hr ((hrs i).trans (hst.le i))) - y (bridgeTimeBackward r (s i) hr (hrs i))
        have hΦ : Measurable Φ := measurable_pi_iff.2 fun i ↦
          (measurable_pi_apply _).sub (measurable_pi_apply _)
        have e : (fun ω i ↦ Δ i ω) = Φ ∘ fun ω u ↦ bridgeFuture X (unitInterval.toNNReal r) u ω := rfl
        rw [e, ← MeasurableSpace.comap_comp]
        exact indep_of_indep_of_le_left (hX.indep (unitInterval.toNNReal r) hrNN)
          (MeasurableSpace.comap_mono hΦ.comap_le)
      change IsExchangeableGiven (𝓕 (unitInterval.toNNReal r))
        (fun i ω ↦ X (unitInterval.toNNReal (t i)) ω - X (unitInterval.toNNReal (s i)) ω) P
      have hcond := isExchangeableGiven_affine_of_indep (Δ := Δ) (C := X (unitInterval.toNNReal r))
        √(1 - (r : ℝ)) (h / (1 - (r : ℝ))) (𝓕.le (unitInterval.toNNReal r))
        (hX.adapted (unitInterval.toNNReal r)) hΔm hind hΔ
      simpa only [Δ, bridge_affine_increment X hr hrs hst] using hcond

end FiltrationExchangeable

end Kallenberg.Internal.StochasticIntegrators
