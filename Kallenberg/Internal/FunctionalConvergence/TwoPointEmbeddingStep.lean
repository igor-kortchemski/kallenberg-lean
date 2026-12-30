/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.FunctionalConvergence.EmbeddingGoodPaths
public import Kallenberg.Internal.FunctionalConvergence.EmbeddingSequences
public import Kallenberg.Internal.FunctionalConvergence.BrownianIntervalExitLaw
public import Kallenberg.Internal.FunctionalConvergence.CenteredLawMixture

/-! # Auxiliary results: One step of the embedding, with a pair chosen by a uniform variable

* `exists_measurable_selection`: centered laws that depend measurably on a parameter are mixtures of
  two-point laws, whose pairs of points are measurable functions of the parameter and of a uniform
  variable.
* `stepLaw`, `map_step_eq`, `stepLaw_moments`: the first hitting time of such a pair by a Brownian
  motion, the value then, and the restarted path. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.PathEmbedding

attribute [local irreducible] hit

/-- Step for [kallenberg2021], Theorem 22.16: if the laws `μ x` have mean zero and depend measurably
on `x`, then there are pairs `f x u` of points `a ≤ 0 ≤ b`, jointly measurable in `x` and
`u ∈ [0, 1]`, such that `μ x` is the mixture of the centered two-point laws on the pairs `f x u`,
for `u` uniform. -/
theorem exists_measurable_selection {X : Type*} [MeasurableSpace X] (μ : Kernel X ℝ) [IsMarkovKernel μ]
    (hint : ∀ x, Integrable id (μ x)) (hmean : ∀ x, ∫ y, y ∂μ x = 0) :
    ∃ f : X → unitInterval → CenteredPair, Measurable (Function.uncurry f) ∧
      ∀ x, ((volume.map (f x)).map Subtype.val).bind (fun p ↦ Measure.centeredTwoPoint p.1 p.2) = μ x := by
  obtain ⟨κ, hκ, hκsupp, hκbind⟩ := exists_kernel_bind_centeredTwoPoint
  let K : Kernel X (ℝ × ℝ) := Kernel.comap κ μ μ.measurable
  have : IsMarkovKernel K := Kernel.IsMarkovKernel.comap κ μ.measurable
  obtain ⟨f, hf, hfmap⟩ := Kernel.exists_measurable_map_eq_unitInterval K
  obtain ⟨c, hc, hcmap⟩ := exists_measurable_centeredPair
  refine ⟨fun x u ↦ c (f x u), hc.comp hf, fun x ↦ ?_⟩
  have hmap : (volume.map (c ∘ f x)).map Subtype.val = K x := by
    rw [← Measure.map_map hc hf.of_uncurry_left, hfmap]
    exact hcmap _ (hκsupp (μ x))
  change ((volume.map (c ∘ f x)).map Subtype.val).bind _ = _
  rw [hmap]
  exact hκbind (μ x) inferInstance (hint x) (hmean x)

/-- The law of the hitting time and the value then, when the centered pair is selected by a uniform
variable. -/
noncomputable def stepLaw (ν : Measure GoodPath) (g : unitInterval → CenteredPair) : Measure (ℝ≥0 × ℝ) :=
  (ν.prod volume).map fun x ↦ (hit (g x.2) x.1, x.1.1 (hit (g x.2) x.1))

private abbrev UniformStage : Type := GoodPath × (ℕ → unitInterval)

private noncomputable def uniformHitTime (g : unitInterval → CenteredPair) (x : UniformStage) : ℝ≥0 :=
  hit (g (x.2 0)) x.1

private noncomputable def uniformFirstStep (g : unitInterval → CenteredPair) (x : UniformStage) : ℝ≥0 × ℝ :=
  (uniformHitTime g x, x.1.1 (uniformHitTime g x))

private noncomputable def uniformRestart (g : unitInterval → CenteredPair) (x : UniformStage) : UniformStage :=
  (shiftGood (uniformHitTime g x) x.1, fun k ↦ x.2 (k + 1))

private lemma measurable_uniformHitTime {g : unitInterval → CenteredPair} (hg : Measurable g) :
    Measurable (uniformHitTime g) := by
  have h : Measurable fun x : UniformStage ↦ (g (x.2 0), x.1) :=
    (hg.comp ((measurable_pi_apply 0).comp measurable_snd)).prodMk measurable_fst
  exact measurable_hit.comp h

private lemma measurable_uniformFirstStep {g : unitInterval → CenteredPair} (hg : Measurable g) :
    Measurable (uniformFirstStep g) := by
  have h : Measurable fun x : UniformStage ↦ x.1.1 := measurable_subtype_coe.comp measurable_fst
  exact (measurable_uniformHitTime hg).prodMk (measurable_eval_path h (measurable_uniformHitTime hg))

private lemma measurable_uniformRestart {g : unitInterval → CenteredPair} (hg : Measurable g) :
    Measurable (uniformRestart g) := by
  have h : Measurable fun (x : UniformStage) (k : ℕ) ↦ x.2 (k + 1) :=
    measurable_pi_iff.2 fun k ↦ (measurable_pi_apply (k + 1)).comp measurable_snd
  exact (measurable_shiftGood.comp ((measurable_uniformHitTime hg).prodMk measurable_fst)).prodMk h

private lemma pairHittingTime_eq_uniformHitTime (g : unitInterval → CenteredPair) :
    pairHittingTime (fun t (x : UniformStage) ↦ x.1.1 t) (fun x ↦ (g (x.2 0)).1.1)
      (fun x ↦ (g (x.2 0)).1.2) = fun x ↦ (uniformHitTime g x : WithTop ℝ≥0) :=
  funext fun x ↦ (coe_hit (g (x.2 0)) x.1).symm

/-- The path after the first hitting time is independent of this time and of the value then, and has
the law of the original path; the law of the first value, and the first two moments of the first
time. -/
private theorem shiftGood_uniformHitTime_properties {ν : Measure GoodPath} {g : unitInterval → CenteredPair}
    (hν : IsBrownianReal (fun t (w : GoodPath) ↦ w.1 t) ν) (hg : Measurable g) {μ : Measure ℝ}
    (hμ : ((volume.map g).map Subtype.val).bind (fun p ↦ Measure.centeredTwoPoint p.1 p.2) = μ) :
    IndepFun (fun x : UniformStage ↦ shiftGood (uniformHitTime g x) x.1) (uniformFirstStep g) (ν.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))) ∧
      (ν.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))).map (fun x : UniformStage ↦ shiftGood (uniformHitTime g x) x.1) = ν ∧
        HasLaw (fun x ↦ (uniformFirstStep g x).2) μ (ν.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))) ∧
          ∫⁻ x, ((uniformFirstStep g x).1 : ℝ≥0∞) ∂(ν.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))) = ∫⁻ y, ‖y‖ₑ ^ 2 ∂μ ∧
            ∫⁻ x, ((uniformFirstStep g x).1 : ℝ≥0∞) ^ 2 ∂(ν.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))) ≤ 4 * ∫⁻ y, ‖y‖ₑ ^ 4 ∂μ := by
  have : IsProbabilityMeasure ν := hν.isGaussianProcess.isProbabilityMeasure
  set π : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval) with hπ
  set Q : Measure UniformStage := ν.prod π with hQ
  let B : ℝ≥0 → UniformStage → ℝ := fun t x ↦ x.1.1 t
  let α : UniformStage → ℝ := fun x ↦ (g (x.2 0)).1.1
  let β : UniformStage → ℝ := fun x ↦ (g (x.2 0)).1.2
  have hB : IsBrownianReal B Q := isBrownianReal_comp_fst hν (fun t ↦ (measurable_pi_apply t).comp measurable_goodPath_eval)
    fun w ↦ w.1.continuous
  have hBc (x : UniformStage) : Continuous fun t ↦ B t x := x.1.1.continuous
  have hBp : Measurable fun (x : UniformStage) (t : ℝ≥0) ↦ B t x := measurable_goodPath_eval.comp measurable_fst
  have hBm (t : ℝ≥0) : Measurable (B t) := (measurable_pi_apply t).comp hBp
  have hαβm : Measurable fun x : UniformStage ↦ (α x, β x) := by
    have h : Measurable fun x : UniformStage ↦ (g (x.2 0)).1 :=
      measurable_subtype_coe.comp (hg.comp ((measurable_pi_apply 0).comp measurable_snd))
    exact h
  have h12 : IndepFun (Prod.fst : UniformStage → GoodPath) (Prod.snd : UniformStage → ℕ → unitInterval) Q :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hαβ : HasLaw (fun x ↦ (α x, β x)) ((volume.map g).map Subtype.val) Q := by
    refine ⟨hαβm.aemeasurable, ?_⟩
    have e : (fun x : UniformStage ↦ (α x, β x)) = (Subtype.val ∘ g ∘ fun p : ℕ → unitInterval ↦ p 0) ∘ Prod.snd := rfl
    have h0 : Measurable fun p : ℕ → unitInterval ↦ p 0 := measurable_pi_apply 0
    rw [e, ← Measure.map_map (measurable_subtype_coe.comp (hg.comp h0)) measurable_snd,
      measurePreserving_snd.map_eq, ← Measure.map_map measurable_subtype_coe (hg.comp h0),
      ← Measure.map_map hg h0, hπ, Measure.infinitePi_map_eval]
  have hindep : IndepFun (fun x ↦ (α x, β x)) (fun x t ↦ B t x) Q := by
    have hf : Measurable fun p : ℕ → unitInterval ↦ (g (p 0)).1 := measurable_subtype_coe.comp (hg.comp (measurable_pi_apply 0))
    exact h12.symm.comp hf measurable_goodPath_eval
  have hκ : ((volume.map g).map Subtype.val) (Set.Iic (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_Iic.prod measurableSet_Ici).compl]
    have e : (Subtype.val : CenteredPair → ℝ × ℝ) ⁻¹' (Set.Iic (0 : ℝ) ×ˢ Set.Ici (0 : ℝ))ᶜ = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp ↦ hp ⟨p.2.1, p.2.2⟩
    rw [e, measure_empty]
  let 𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace UniformStage) :=
    { seq := fun t ↦ MeasurableSpace.comap (fun x ↦ (α x, β x)) inferInstance ⊔
        ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (B s) inferInstance
      mono' := fun s t hst ↦ sup_le_sup_left (iSup₂_le fun u hu ↦
        le_iSup₂_of_le (f := fun u (_ : u ≤ t) ↦ MeasurableSpace.comap (B u) inferInstance) u (hu.trans hst) le_rfl) _
      le' := fun t ↦ sup_le hαβm.comap_le (iSup₂_le fun s _ ↦ (hBm s).comap_le) }
  obtain ⟨hBF, -, hlaw, h2, h4⟩ := hasLaw_stoppedValue_pairHittingTime (𝓕 := 𝓖) hB hαβ hindep hκ hμ fun t ↦ rfl
  have hτ : IsStoppingTime 𝓖 (pairHittingTime B α β) := isStoppingTime_pairHittingTime hBc fun t ↦ rfl
  have eT : pairHittingTime B α β = fun x ↦ (uniformHitTime g x : WithTop ℝ≥0) := pairHittingTime_eq_uniformHitTime g
  rw [eT] at hlaw h2 h4 hτ
  have hw : IsWeaklyOptional 𝓖 fun x ↦ (uniformHitTime g x : WithTop ℝ≥0) := fun t _ ↦ hτ.measurableSet_lt t
  have hle : hτ.measurableSpace ≤ hw.rightSpace := by
    intro A hA
    rw [(Kallenberg.rightSpace_eq hw).1, (Kallenberg.rightSpace_eq hw).2]
    refine ⟨hτ.measurableSpace_le A hA, fun t _ ↦ ?_⟩
    have e : A ∩ {x | (uniformHitTime g x : WithTop ℝ≥0) < t} =
        A ∩ {x | (uniformHitTime g x : WithTop ℝ≥0) ≤ t} ∩ {x | (uniformHitTime g x : WithTop ℝ≥0) < t} := by
      ext x
      exact ⟨fun h ↦ ⟨⟨h.1, (show (uniformHitTime g x : WithTop ℝ≥0) < t from h.2).le⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    rw [e]
    exact MeasurableSet.inter (hA.2 t) (hτ.measurableSet_lt t)
  have hprog : IsStronglyProgressive 𝓖 B :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t ↦ (hBF.hasIndepFutureIncrements.adapted t).stronglyMeasurable) hBc
  have hstep : Measurable[hτ.measurableSpace] (uniformFirstStep g) :=
    Measurable.prodMk (hτ.measurable.untopD 0) (measurable_stoppedValue hprog hτ)
  -- the strong Markov property
  obtain ⟨hid, hind⟩ := strongMarkov_of_isBrownianReal hB hBF.hasIndepFutureIncrements hw
  let R : UniformStage → GoodPath := fun x ↦ shiftGood (uniformHitTime g x) x.1
  have hR : Measurable R := measurable_shiftGood.comp ((measurable_uniformHitTime hg).prodMk measurable_fst)
  have h1 : IndepFun R (uniformFirstStep g) Q := by
    rw [IndepFun_iff_Indep]
    refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hind ?_) (hstep.comap_le.trans hle)
    have e : (Subtype.instMeasurableSpace : MeasurableSpace GoodPath) =
        MeasurableSpace.comap (fun (w : GoodPath) (t : ℝ≥0) ↦ w.1 t) inferInstance := comap_goodPath_eval.symm
    rw [e, MeasurableSpace.comap_comp]
    exact le_rfl
  have hRlaw : Q.map R = ν := by
    refine measure_ext_of_comap_eq comap_goodPath_eval ?_
    rw [Measure.map_map measurable_goodPath_eval hR]
    refine hid.map_eq.symm.trans ?_
    have e : (fun (x : UniformStage) (t : ℝ≥0) ↦ B t x) = (fun (w : GoodPath) (t : ℝ≥0) ↦ w.1 t) ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map measurable_goodPath_eval measurable_fst, measurePreserving_fst.map_eq]
  exact ⟨h1, hRlaw, hlaw, h2, h4⟩

private lemma measurable_simpleStep {g : unitInterval → CenteredPair} (hg : Measurable g) :
    Measurable fun x : GoodPath × unitInterval ↦ (hit (g x.2) x.1, x.1.1 (hit (g x.2) x.1)) := by
  have ht : Measurable fun x : GoodPath × unitInterval ↦ hit (g x.2) x.1 :=
    measurable_hit.comp ((hg.comp measurable_snd).prodMk measurable_fst)
  exact ht.prodMk (measurable_eval_path (measurable_subtype_coe.comp measurable_fst) ht)

private lemma map_uniformFirstStep {ν : Measure GoodPath} {g : unitInterval → CenteredPair}
    (hν : IsBrownianReal (fun t (w : GoodPath) ↦ w.1 t) ν) (hg : Measurable g) :
    (ν.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))).map (uniformFirstStep g) =
      stepLaw ν g := by
  have : IsProbabilityMeasure ν := hν.isGaussianProcess.isProbabilityMeasure
  let π : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)
  let Q : Measure UniformStage := ν.prod π
  let Φ : UniformStage → GoodPath × unitInterval := fun x ↦ (x.1, x.2 0)
  have h0 : Measurable fun p : ℕ → unitInterval ↦ p 0 := measurable_pi_apply 0
  have hΦ : Measurable Φ := measurable_fst.prodMk (h0.comp measurable_snd)
  have h12 : IndepFun (Prod.fst : UniformStage → GoodPath) (fun x : UniformStage ↦ x.2 0) Q :=
    (indepFun_prod (X := id) (Y := id) measurable_id measurable_id).comp measurable_id h0
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    (h0.comp measurable_snd).aemeasurable).1 h12
  have hΦlaw : Q.map Φ = ν.prod volume := by
    calc
      Q.map Φ = (Q.map Prod.fst).prod (Q.map fun x : UniformStage ↦ x.2 0) := hprod
      _ = ν.prod volume := by
        rw [measurePreserving_fst.map_eq]
        congr 1
        change Q.map ((fun p : ℕ → unitInterval ↦ p 0) ∘ Prod.snd) = volume
        rw [← Measure.map_map h0 measurable_snd, measurePreserving_snd.map_eq]
        exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ (volume : Measure unitInterval)) 0
  change Q.map (uniformFirstStep g) = stepLaw ν g
  rw [stepLaw, ← hΦlaw, Measure.map_map (measurable_simpleStep hg) hΦ]
  rfl

/-- Step for [kallenberg2021], Theorem 22.16: the first hitting time and the value then have the
joint law `stepLaw ν g`, and are independent of the restarted path and the remaining uniform
variables, which have the joint law of the original path and variables. -/
theorem map_step_eq {ν : Measure GoodPath} {g : unitInterval → CenteredPair}
    (hν : IsBrownianReal (fun t (w : GoodPath) ↦ w.1 t) ν) (hg : Measurable g) :
    (ν.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))).map
      (fun x : GoodPath × (ℕ → unitInterval) ↦ ((hit (g (x.2 0)) x.1, x.1.1 (hit (g (x.2 0)) x.1)),
        (shiftGood (hit (g (x.2 0)) x.1) x.1, fun k ↦ x.2 (k + 1)))) =
      (stepLaw ν g).prod (ν.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))) := by
  have : IsProbabilityMeasure ν := hν.isGaussianProcess.isProbabilityMeasure
  let Q : Measure UniformStage := ν.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval))
  obtain ⟨h1, hRlaw, -⟩ := shiftGood_uniformHitTime_properties hν hg
    (μ := ((volume.map g).map Subtype.val).bind (fun p ↦ Measure.centeredTwoPoint p.1 p.2)) rfl
  obtain ⟨hXp, hrlaw⟩ := indepFun_fst_zero_succ ν (volume : Measure unitInterval)
  have hR : Measurable fun x : UniformStage ↦ shiftGood (uniformHitTime g x) x.1 :=
    measurable_shiftGood.comp ((measurable_uniformHitTime hg).prodMk measurable_fst)
  have hr : Measurable fun (x : UniformStage) (k : ℕ) ↦ x.2 (k + 1) :=
    measurable_pi_iff.2 fun k ↦ (measurable_pi_apply (k + 1)).comp measurable_snd
  have hfun : Measurable fun q : GoodPath × unitInterval ↦
      (shiftGood (hit (g q.2) q.1) q.1, (hit (g q.2) q.1, q.1.1 (hit (g q.2) q.1))) := by
    have hh : Measurable fun q : GoodPath × unitInterval ↦ hit (g q.2) q.1 :=
      measurable_hit.comp ((hg.comp measurable_snd).prodMk measurable_fst)
    have hv : Measurable fun q : GoodPath × unitInterval ↦ q.1.1 := measurable_subtype_coe.comp measurable_fst
    exact (measurable_shiftGood.comp (hh.prodMk measurable_fst)).prodMk
      (hh.prodMk (measurable_eval_path hv hh))
  have hall : IndepFun (fun x : UniformStage ↦
      (shiftGood (uniformHitTime g x) x.1, uniformFirstStep g x)) (fun x k ↦ x.2 (k + 1)) Q :=
    hXp.comp hfun measurable_id
  have hRr := hall.comp measurable_fst measurable_id
  have hrestart : Q.map (uniformRestart g) = Q := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hr.aemeasurable).1 hRr
    rw [hRlaw, hrlaw] at h
    exact h
  have hind : IndepFun (uniformFirstStep g) (uniformRestart g) Q := by
    have h := indepFun_prodMk_left_of_indepFun_prodMk hr hR (measurable_uniformFirstStep hg) hall.symm h1
    exact (h.comp measurable_swap measurable_id).symm
  have h := (indepFun_iff_map_prod_eq_prod_map_map (measurable_uniformFirstStep hg).aemeasurable
    (measurable_uniformRestart hg).aemeasurable).1 hind
  rw [map_uniformFirstStep hν hg, hrestart] at h
  change Q.map (fun x ↦ (uniformFirstStep g x, uniformRestart g x)) = (stepLaw ν g).prod Q
  exact h

/-- Step for [kallenberg2021], Theorem 22.16: under `stepLaw ν g`, the stopped value has the
prescribed law `μ`, the mean of the hitting time is the second moment of `μ`, and the second moment
of the hitting time is at most four times the fourth moment of `μ`. -/
theorem stepLaw_moments {ν : Measure GoodPath} {g : unitInterval → CenteredPair}
    (hν : IsBrownianReal (fun t (w : GoodPath) ↦ w.1 t) ν) (hg : Measurable g) {μ : Measure ℝ}
    (hμ : ((volume.map g).map Subtype.val).bind (fun p ↦ Measure.centeredTwoPoint p.1 p.2) = μ) :
    (stepLaw ν g).map Prod.snd = μ ∧
      ∫⁻ p, (p.1 : ℝ≥0∞) ∂stepLaw ν g = ∫⁻ y, ‖y‖ₑ ^ 2 ∂μ ∧
      ∫⁻ p, (p.1 : ℝ≥0∞) ^ 2 ∂stepLaw ν g ≤ 4 * ∫⁻ y, ‖y‖ₑ ^ 4 ∂μ := by
  obtain ⟨-, -, hlaw, h2, h4⟩ := shiftGood_uniformHitTime_properties hν hg hμ
  have hmap := map_uniformFirstStep hν hg
  refine ⟨?_, ?_, ?_⟩
  · rw [← hmap, Measure.map_map measurable_snd (measurable_uniformFirstStep hg)]
    exact hlaw.map_eq
  · rw [← hmap, lintegral_map measurable_fst.coe_nnreal_ennreal (measurable_uniformFirstStep hg)]
    exact h2
  · rw [← hmap, lintegral_map (measurable_fst.coe_nnreal_ennreal.pow_const 2)
      (measurable_uniformFirstStep hg)]
    exact h4

end Kallenberg.Internal.FunctionalConvergence.PathEmbedding
