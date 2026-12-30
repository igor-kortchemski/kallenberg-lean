/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.Definitions
public import Kallenberg.Brownian.IncrementDefinitions
import Kallenberg.Internal.Markov.Groups
import Kallenberg.Internal.Markov.PathLaws
import Kallenberg.Internal.Brownian.BrownianMotion

/-! # Auxiliary results: the checks before 14.11

Results of Chapter 14 that proofs of Chapters 11 to 13 use.

* `hasIndepFutureIncrements_iff_forall_le`: independence of the whole future from that of single
  increments.
* `hasIndepFutureIncrements_induced_of_hasIndepIncrements`: the case of the induced filtration, for
  a process with independent increments that starts from `0`.
* `aemeasurable_shiftPath_of_ae_continuous`: measurability of the shifted process.
* `isPathLaw_translateKernel`: the laws of `x + B` are the path laws of Brownian motion. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Brownian

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Independence of the whole future -/

section Future

variable [IsProbabilityMeasure P]

/-- If `A` is independent of `B ⊔ C` and `B` of `C`, then `A ⊔ B` is independent of `C`. -/
private theorem indep_sup_left {A B C : MeasurableSpace Ω} (hA : A ≤ m) (hB : B ≤ m) (hC : C ≤ m)
    (h1 : Indep A (B ⊔ C) P) (h2 : Indep B C P) : Indep (A ⊔ B) C P := by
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

variable {E : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E]
  {X : ℝ≥0 → Ω → E} {𝓕 : Filtration ℝ≥0 m}

/-- Finitely many increments from the time `s` are jointly independent of `𝓕 s`, by induction on
their number, the last time being added at each step. -/
private theorem indep_finset_increments (had : Adapted 𝓕 X)
    (h : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P)
    (s : ℝ≥0) (J : Finset ℝ≥0) (hJ : ∀ r ∈ J, s ≤ r) :
    Indep (⨆ r ∈ J, MeasurableSpace.comap (fun ω ↦ X r ω - X s ω) inferInstance) (𝓕 s) P := by
  classical
  have hm (t : ℝ≥0) : Measurable (X t) := (had t).mono (𝓕.le t) le_rfl
  induction J using Finset.induction_on_max with
  | empty => simpa using indep_bot_left (𝓕 s)
  | insert a J ha ih =>
    have ih' := ih fun r hr ↦ hJ r (Finset.mem_insert_of_mem hr)
    obtain ⟨b, hsb, hba, hJb, hb⟩ :
        ∃ b, s ≤ b ∧ b ≤ a ∧ (∀ r ∈ J, r ≤ b) ∧ (b = s ∨ b ∈ J) := by
      rcases J.eq_empty_or_nonempty with rfl | hne
      · exact ⟨s, le_rfl, hJ a (by simp), by simp, Or.inl rfl⟩
      · exact ⟨J.max' hne, hJ _ (Finset.mem_insert_of_mem (J.max'_mem hne)),
          (ha _ (J.max'_mem hne)).le, fun r hr ↦ J.le_max' r hr, Or.inr (J.max'_mem hne)⟩
    have hF : ⨆ r ∈ J, MeasurableSpace.comap (fun ω ↦ X r ω - X s ω) inferInstance ≤ 𝓕 b :=
      iSup₂_le fun r hr ↦ Measurable.comap_le
        (((had r).mono (𝓕.mono (hJb r hr)) le_rfl).sub ((had s).mono (𝓕.mono hsb) le_rfl))
    have h2 := indep_sup_left ((hm a).sub (hm b)).comap_le (hF.trans (𝓕.le b)) (𝓕.le s)
      (indep_of_indep_of_le_right (h b a hba) (sup_le hF (𝓕.mono hsb))) ih'
    refine indep_of_indep_of_le_left h2 (iSup₂_le fun r hr ↦ ?_)
    have hle (r : ℝ≥0) (hr : r ∈ J) :
        MeasurableSpace.comap (fun ω ↦ X r ω - X s ω) inferInstance ≤
          ⨆ r ∈ J, MeasurableSpace.comap (fun ω ↦ X r ω - X s ω) inferInstance :=
      le_iSup₂ (f := fun r (_ : r ∈ J) ↦
        MeasurableSpace.comap (fun ω ↦ X r ω - X s ω) inferInstance) r hr
    rcases Finset.mem_insert.1 hr with rfl | hr
    · rcases hb with rfl | hb
      · exact le_sup_left
      · have e : (fun ω ↦ X r ω - X s ω) = fun ω ↦ (X r ω - X b ω) + (X b ω - X s ω) :=
          funext fun ω ↦ (sub_add_sub_cancel _ _ _).symm
        rw [e]
        exact Measurable.comap_le (((comap_measurable _).mono le_sup_left le_rfl).add
          ((comap_measurable _).mono ((hle b hb).trans le_sup_right) le_rfl))
    · exact (hle r hr).trans le_sup_right

/-- [kallenberg2021], after Proposition 14.10, as a check of `HasIndepFutureIncrements`: it is
enough that each single increment `X t - X s`, `s ≤ t`, be independent of `𝓕 s`. -/
theorem hasIndepFutureIncrements_iff_forall_le {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E] {X : ℝ≥0 → Ω → E} {𝓕 : Filtration ℝ≥0 m} :
    HasIndepFutureIncrements X 𝓕 P ↔
      Adapted 𝓕 X ∧ ∀ s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P := by
  classical
  constructor
  · refine fun h ↦ ⟨h.adapted, fun s t hst ↦ indep_of_indep_of_le_left (h.indep s) ?_⟩
    have e : (fun ω ↦ X t ω - X s ω) =
        (fun y : ℝ≥0 → E ↦ y (t - s)) ∘ fun ω (u : ℝ≥0) ↦ X (s + u) ω - X s ω := by
      funext ω
      simp only [Function.comp_apply, add_tsub_cancel_of_le hst]
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (t - s)).comap_le
  · rintro ⟨had, h⟩
    have hm (t : ℝ≥0) : Measurable (X t) := (had t).mono (𝓕.le t) le_rfl
    refine ⟨had, fun s ↦ ?_⟩
    have e : MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X (s + t) ω - X s ω) inferInstance =
        ⨆ J : Finset ℝ≥0, ⨆ t ∈ J,
          MeasurableSpace.comap (fun ω ↦ X (s + t) ω - X s ω) inferInstance := by
      rw [← iSup_eq_iSup_finset]
      change MeasurableSpace.comap _ (⨆ t, MeasurableSpace.comap _ _) = _
      rw [MeasurableSpace.comap_iSup]
      simp only [MeasurableSpace.comap_comp]
      rfl
    rw [e]
    refine indep_iSup_of_directed_le (fun J ↦ ?_)
      (fun J ↦ iSup₂_le fun r _ ↦ ((hm _).sub (hm _)).comap_le) (𝓕.le s) fun I J ↦ ⟨I ∪ J,
        biSup_mono fun _ ↦ Finset.mem_union_left J, biSup_mono fun _ ↦ Finset.mem_union_right I⟩
    refine indep_of_indep_of_le_left (indep_finset_increments had h s (J.image (s + ·)) ?_)
      (iSup₂_le fun r hr ↦ ?_)
    · intro r hr
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hr
      exact le_self_add
    · exact le_iSup₂ (f := fun r (_ : r ∈ J.image (s + ·)) ↦
        MeasurableSpace.comap (fun ω ↦ X r ω - X s ω) inferInstance) (s + r)
        (Finset.mem_image_of_mem _ hr)

/-- A process with independent increments that starts from `0` has future increments independent of
its induced filtration. -/
theorem hasIndepFutureIncrements_induced_of_hasIndepIncrements (hX : ∀ t, Measurable (X t))
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0) (h : HasIndepIncrements X P) :
    HasIndepFutureIncrements X (Filtration.induced X hX) P := by
  let _ : MeasurableSpace (Multiplicative E) := ‹MeasurableSpace E›
  have : MeasurableMul₂ (Multiplicative E) :=
    ⟨(measurable_add : Measurable fun p : E × E ↦ p.1 + p.2)⟩
  have : MeasurableInv (Multiplicative E) := ⟨(measurable_neg : Measurable fun x : E ↦ -x)⟩
  have e (s t : ℝ≥0) (ω : Ω) : (Multiplicative.ofAdd (X s ω))⁻¹ * Multiplicative.ofAdd (X t ω) =
      Multiplicative.ofAdd (X t ω - X s ω) := by
    rw [← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]
  have h1 := (Kallenberg.Internal.Markov.hasFilteredIndepIncrements_induced_iff (P := P)
    (X := fun t ω ↦ Multiplicative.ofAdd (X t ω)) hX).2 fun n t ht ↦ by
      simp only [e]
      refine ⟨h n t ht, ?_⟩
      refine (indepFun_const_left (Multiplicative.ofAdd (0 : E)) _).congr ?_ EventuallyEq.rfl
      filter_upwards [h0] with ω hω
      exact (congrArg Multiplicative.ofAdd hω).symm
  refine hasIndepFutureIncrements_iff_forall_le.2 ⟨h1.adapted, fun s t hst ↦ ?_⟩
  have h2 := h1.indep hst
  simp only [e] at h2
  exact h2

end Future

/-! ### Brownian motion and its induced filtration -/

section Brownian

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A Brownian motion in `ℝᵈ` starts from `0` almost surely. -/
private theorem eval_zero_ae_eq_zero_of_isBrownianVec {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) : ∀ᵐ ω ∂P, B 0 ω = 0 := by
  filter_upwards [ae_all_iff.2 fun i ↦ (hB.isBrownianReal i).eval_zero_ae_eq_zero] with ω hω
  ext i
  exact hω i

/-- [kallenberg2021], after Proposition 14.10, as a check of `HasIndepFutureIncrements`: a Brownian
motion in `ℝᵈ` is a Brownian motion for its induced filtration. -/
theorem hasIndepFutureIncrements_induced {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hBm : ∀ t, Measurable (B t)) (hB : IsBrownianVec B P) :
    HasIndepFutureIncrements B (Filtration.induced B hBm) P :=
  hasIndepFutureIncrements_induced_of_hasIndepIncrements hBm
    (eval_zero_ae_eq_zero_of_isBrownianVec hB) (hasIndepIncrements_of_isBrownianVec hB)

/-- The same check for a real Brownian motion. -/
theorem hasIndepFutureIncrements_induced_real {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hB : IsBrownianReal B P) : HasIndepFutureIncrements B (Filtration.induced B hBm) P :=
  hasIndepFutureIncrements_induced_of_hasIndepIncrements hBm hB.eval_zero_ae_eq_zero
    hB.hasIndepIncrements

end Brownian

/-! ### Measurability of the shifted process -/

/-- Check of `HasStrongMarkovAt` for processes whose paths are continuous only almost surely: the
shifted process `θ_τ X` is almost everywhere equal to a measurable map into the path space. So the
events of the definition have well-defined conditional probabilities. Nothing better holds: `X τ`
itself need not be measurable. -/
theorem aemeasurable_shiftPath_of_ae_continuous [IsProbabilityMeasure P] {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {X : ℝ≥0 → Ω → S} (hX : ∀ t, Measurable (X t))
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    AEMeasurable (fun ω ↦ shiftPath (τ ω) fun t ↦ X t ω) P := by
  classical
  obtain ⟨N, hN, hNm, hPN⟩ := exists_measurable_superset_of_null (ae_iff.1 hcont)
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let x₀ : S := X 0 (Classical.arbitrary Ω)
  let Y : ℝ≥0 → Ω → S := fun t ω ↦ if ω ∈ N then x₀ else X t ω
  have hY (t : ℝ≥0) : Measurable (Y t) := Measurable.ite hNm measurable_const (hX t)
  have hYc (ω : Ω) : Continuous fun t ↦ Y t ω := by
    by_cases hω : ω ∈ N
    · simpa only [Y, ite_eq_left hω] using continuous_const
    · simpa only [Y, ite_eq_right hω] using not_not.1 fun h ↦ hω (hN h)
  have hYu : Measurable (Function.uncurry Y) := measurable_uncurry_of_continuous_of_measurable hYc hY
  refine ⟨fun ω s ↦ Y (s + τ ω) ω, measurable_pi_iff.2 fun s ↦ ?_, ?_⟩
  · exact hYu.comp ((measurable_const.add hτ).prodMk measurable_id)
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hPN] with ω hω
    funext s
    simp only [shiftPath, Y, ite_eq_right hω]

/-! ### The laws of the translated process -/

section Translate

variable [IsProbabilityMeasure P]

/-- Check of `translateKernel`: the measure at `x` is the law of `x + X`. -/
theorem translateKernel_apply {ι E : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {X : ι → Ω → E} (hX : ∀ t, Measurable (X t)) (x : E) :
    translateKernel X P x = P.map fun ω t ↦ x + X t ω := by
  have hadd : Measurable fun (p : E × (ι → E)) (t : ι) ↦ p.1 + p.2 t :=
    measurable_pi_iff.2 fun t ↦ measurable_fst.add ((measurable_pi_apply t).comp measurable_snd)
  rw [translateKernel, Kernel.map_apply _ hadd, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hadd measurable_prodMk_left,
    Measure.map_map (hadd.comp measurable_prodMk_left) (measurable_pi_iff.2 hX)]
  rfl

/-- The law at the time `t` under the measure at `x` is the law of `x + X t`. -/
private theorem translateKernel_map_eval_apply {ι E : Type*} [Add E] [MeasurableSpace E]
    [MeasurableAdd₂ E] {X : ι → Ω → E} (hX : ∀ t, Measurable (X t)) (t : ι) (x : E) :
    ((translateKernel X P).map fun y ↦ y t) x = P.map fun ω ↦ x + X t ω := by
  rw [Kernel.map_apply _ (measurable_pi_apply t), translateKernel_apply hX,
    Measure.map_map (measurable_pi_apply t) (measurable_pi_iff.2 fun t ↦ (hX t).const_add x)]
  rfl

/-- If `U` is `𝓖`-measurable and `V` is independent of `𝓖`, the translations of the law of `V` give
the conditional probabilities of `U + V` given `𝓖`. -/
private theorem condProb_add_of_indep {Ω E : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {𝓖 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ m) {U V : Ω → E}
    (hU : Measurable[𝓖] U) (hV : Measurable V)
    (h : Indep (MeasurableSpace.comap V inferInstance) 𝓖 P) (κ : Kernel E E) [IsMarkovKernel κ]
    (hκ : ∀ z, κ z = (P.map V).map (z + ·)) {B : Set E} (hB : MeasurableSet B) :
    P⟦(fun ω ↦ U ω + V ω) ⁻¹' B | 𝓖⟧ =ᵐ[P] fun ω ↦ (κ (U ω)).real B := by
  have hUm : Measurable U := hU.mono h𝓖 le_rfl
  refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict h𝓖 hU (hUm.add hV) κ).2
    (fun A hA ↦ Measure.ext fun B hB ↦ ?_) hB
  have hprod : ((P.restrict A).map U).prod (P.map V) = (P.restrict A).map fun ω ↦ (U ω, V ω) := by
    refine Measure.prod_eq fun a b ha hb ↦ ?_
    rw [Measure.map_apply (hUm.prodMk hV) (ha.prod hb), Measure.map_apply hUm ha,
      Measure.map_apply hV hb, Measure.restrict_apply ((hUm.prodMk hV) (ha.prod hb)),
      Measure.restrict_apply (hUm ha), mul_comm,
      ← (Indep_iff _ _ _).1 h _ _ ⟨b, hb, rfl⟩ (MeasurableSet.inter (hU ha) hA)]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  have hS : MeasurableSet ((fun p : E × E ↦ p.1 + p.2) ⁻¹' B) := measurable_add hB
  have h1 := congrArg (fun ν : Measure (E × E) ↦ ν ((fun p : E × E ↦ p.1 + p.2) ⁻¹' B)) hprod
  simp only [Measure.prod_apply hS, Measure.map_apply (hUm.prodMk hV) hS] at h1
  rw [Measure.bind_apply hB κ.aemeasurable, Measure.map_apply (hUm.add hV) hB]
  refine h1.symm.trans (lintegral_congr fun z ↦ ?_)
  rw [hκ, Measure.map_apply (measurable_const_add z) hB]
  rfl

/-- [kallenberg2021], Theorem 11.5, for the process `x + X`: if the increments of `X` after `s` are
independent of `𝓕 s` and stationary, then `x + X` has the transition kernels of the translations of
the law of `X`. -/
theorem hasTransitionKernels_const_add {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E] {X : ℝ≥0 → Ω → E} {𝓕 : Filtration ℝ≥0 m}
    (h : HasIndepFutureIncrements X 𝓕 P)
    (hs : ∀ s t, s ≤ t → P.map (fun ω ↦ X t ω - X s ω) = P.map (X (t - s))) (x : E) :
    HasTransitionKernels (fun t ω ↦ x + X t ω) 𝓕
      (fun s t ↦ (translateKernel X P).map fun y ↦ y (t - s)) P := by
  obtain ⟨had, hind⟩ := hasIndepFutureIncrements_iff_forall_le.1 h
  have hm (t : ℝ≥0) : Measurable (X t) := (had t).mono (𝓕.le t) le_rfl
  have hker (u : ℝ≥0) : IsMarkovKernel ((translateKernel X P).map fun y ↦ y u) := by
    refine ⟨fun z ↦ ?_⟩
    rw [translateKernel_map_eval_apply hm]
    exact (Measure.isProbabilityMeasure_map_iff ((hm u).const_add z).aemeasurable).2 ‹_›
  refine ⟨fun t ↦ (had t).const_add x, fun s t _ ↦ hker _, fun s t hst B hB ↦ ?_⟩
  have := hker (t - s)
  have e : (fun ω ↦ x + X t ω) = fun ω ↦ (x + X s ω) + (X t ω - X s ω) :=
    funext fun ω ↦ by abel
  rw [e]
  refine condProb_add_of_indep (𝓕.le s) ((had s).const_add x) ((hm t).sub (hm s)) (hind s t hst) _
    (fun z ↦ ?_) hB
  have hs' : P.map (X t - X s) = P.map (X (t - s)) := hs s t hst
  rw [translateKernel_map_eval_apply hm, hs', Measure.map_map (measurable_const_add z) (hm _)]
  rfl

variable {d : ℕ}

omit [IsProbabilityMeasure P] in
/-- The increment over `[s, t]` of a Brownian motion in `ℝᵈ` has law `N(0, (t - s) I)`. -/
theorem hasLaw_sub_of_isBrownianVec {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianVec B P) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω ↦ B t ω - B s ω)
      (multivariateGaussian 0 (((t - s : ℝ≥0) : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have h : HasLaw (fun ω i ↦ B t ω i - B s ω i)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (t - s)) P := by
    refine iIndepFun.hasLaw_pi (fun i ↦ ?_)
      (hB.iIndepFun.comp (fun _ f ↦ f t - f s) fun _ ↦ by fun_prop)
    have h1 := (hB.isBrownianReal i).hasLaw_sub t s
    have h2 : nndist t.1 s.1 = t - s := by
      ext
      rw [coe_nndist, NNReal.coe_sub hst, Real.dist_eq]
      exact abs_of_nonneg (sub_nonneg.2 hst)
    rw [h2] at h1
    exact h1
  exact (hasLaw_toLp_pi_gaussianReal (t - s)).comp h

/-- The translate by `x` of a centered Gaussian law has mean `x`. -/
private theorem map_const_add_multivariateGaussian (x : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) :
    (multivariateGaussian 0 S).map (x + ·) = multivariateGaussian x S := by
  rw [multivariateGaussian, multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext y
  simp

/-- Check of `translateKernel`: for a Brownian motion `B` in `ℝᵈ`, the law at time `t` under `P_x`
is `N(x, t I)`, and `P_x` is the path law, in the sense of Chapter 11, started from `x` with these
transition kernels. -/
theorem isPathLaw_translateKernel {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hBm : ∀ t, Measurable (B t)) (hB : IsBrownianVec B P) (x : EuclideanSpace ℝ (Fin d)) :
    (∀ t : ℝ≥0, ((translateKernel B P).map fun y ↦ y t) x =
        multivariateGaussian x ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
      IsPathLaw (fun s t ↦ (translateKernel B P).map fun y ↦ y (t - s)) (Measure.dirac x)
        (translateKernel B P x) := by
  refine ⟨fun t ↦ ?_, ?_⟩
  · rw [translateKernel_map_eval_apply hBm, ← map_const_add_multivariateGaussian,
      ← (hasLaw_of_isBrownianVec hB t).map_eq, Measure.map_map (measurable_const_add x) (hBm t)]
    rfl
  · have h := Kallenberg.Internal.Markov.isPathLaw_map (hasTransitionKernels_const_add
      (hasIndepFutureIncrements_induced hBm hB) (fun s t hst ↦ by
        rw [(hasLaw_sub_of_isBrownianVec hB hst).map_eq, (hasLaw_of_isBrownianVec hB _).map_eq]) x)
    have h0 : P.map (fun ω ↦ x + B ⊥ ω) = Measure.dirac x := by
      have h1 : (fun ω ↦ x + B ⊥ ω) =ᵐ[P] fun _ ↦ x := by
        filter_upwards [eval_zero_ae_eq_zero_of_isBrownianVec hB] with ω hω
        exact (congrArg (x + ·) hω).trans (add_zero x)
      rw [Measure.map_congr h1, Measure.map_const, measure_univ, one_smul]
    rw [h0, ← translateKernel_apply hBm x] at h
    exact h

end Translate

end Kallenberg.Internal.Brownian
