/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.Card
public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.FunctionalConvergence.DefinitionsPaths

/-! # Auxiliary results: the evaluation σ-field is strictly smaller than the uniform Borel σ-field

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.PathSpaceChecks`. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology unitInterval

namespace Kallenberg.Internal.FunctionalConvergence

/-! ### Continuity and measurability of the evaluations -/

private lemma continuous_eval_locallyUniform (t : I) :
    Continuous[CadlagMap.locallyUniformTopology I ℝ, inferInstance] (fun x : CadlagMap I ℝ => x t) := by
  let 𝔖 : Set (Set I) := {K : Set I | IsCompact K}
  let τ := UniformOnFun.topologicalSpace I ℝ 𝔖
  let f : CadlagMap I ℝ → UniformOnFun I ℝ 𝔖 := fun x => UniformOnFun.ofFun 𝔖 x
  have hcomm : UniformContinuous (Function.eval t ∘ ⇑(UniformOnFun.toFun 𝔖)) :=
    UniformOnFun.uniformContinuous_eval_of_mem ℝ 𝔖 (s := {t}) (x := t) (by simp) (by simp [𝔖])
  have hf : Continuous[TopologicalSpace.induced f τ, τ] f :=
    continuous_induced_dom (f := f) (t := τ)
  have hg : Continuous[τ, (inferInstance : TopologicalSpace ℝ)] (Function.eval t ∘ ⇑(UniformOnFun.toFun 𝔖)) :=
    hcomm.continuous
  exact @Continuous.comp (CadlagMap I ℝ) (UniformOnFun I ℝ 𝔖) ℝ
    (TopologicalSpace.induced f τ) τ (inferInstance : TopologicalSpace ℝ) f
    (Function.eval t ∘ ⇑(UniformOnFun.toFun 𝔖)) hg hf

private lemma eval_borel_measurable (t : I) :
    @Measurable (CadlagMap I ℝ) ℝ (@borel (CadlagMap I ℝ) (CadlagMap.locallyUniformTopology I ℝ))
      (inferInstance : MeasurableSpace ℝ) (fun x : CadlagMap I ℝ => x t) :=
  @Continuous.borel_measurable (CadlagMap I ℝ) ℝ
    (CadlagMap.locallyUniformTopology I ℝ) (inferInstance : TopologicalSpace ℝ)
    (fun x : CadlagMap I ℝ => x t) (continuous_eval_locallyUniform t)

private lemma evaluation_le_borel :
    (inferInstance : MeasurableSpace (CadlagMap I ℝ)) ≤
      @borel (CadlagMap I ℝ) (CadlagMap.locallyUniformTopology I ℝ) := by
  change MeasurableSpace.comap (fun x : CadlagMap I ℝ => fun t : I => x t) MeasurableSpace.pi ≤ _
  rw [MeasurableSpace.comap_le_iff_le_map]
  rw [MeasurableSpace.pi]
  refine iSup_le fun t => ?_
  rw [MeasurableSpace.comap_le_iff_le_map]
  rw [MeasurableSpace.map_comp]
  exact (eval_borel_measurable t).le_map

/-! ### The step paths `1_{[u,1]}` -/

private noncomputable def stepFun (u : I) : I → ℝ := fun t => if u ≤ t then 1 else 0

private lemma isCadlag_stepFun (u : I) : IsCadlag (stepFun u) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · by_cases h : u ≤ a
    · have hfa : stepFun u a = 1 := by simp [stepFun, h]
      rw [ContinuousWithinAt, hfa]
      have heq : (fun _ : I => (1:ℝ)) =ᶠ[𝓝[>] a] stepFun u := by
        rw [Filter.EventuallyEq]
        refine Filter.mem_of_superset (self_mem_nhdsWithin (s := Set.Ioi a)) ?_
        intro t ht
        have hut : u ≤ t := le_trans h (le_of_lt ht)
        simp [stepFun, hut]
      exact tendsto_const_nhds.congr' heq
    · have hlt : a < u := lt_of_not_ge h
      have hfa : stepFun u a = 0 := by simp [stepFun, h]
      rw [ContinuousWithinAt, hfa]
      have heq : (fun _ : I => (0:ℝ)) =ᶠ[𝓝[>] a] stepFun u := by
        rw [Filter.EventuallyEq]
        have hmem : Set.Iio u ∈ 𝓝[Set.Ioi a] a :=
          nhdsWithin_le_nhds (s := Set.Ioi a) (isOpen_Iio.mem_nhds hlt)
        refine Filter.mem_of_superset hmem ?_
        intro t ht
        have htu : t < u := ht
        have hnu : ¬ u ≤ t := not_le.mpr htu
        simp only [Set.mem_ofPred_eq, stepFun, ite_eq_right hnu]
      exact tendsto_const_nhds.congr' heq
  · by_cases h : u < a
    · refine ⟨1, ?_⟩
      have heq : (fun _ : I => (1:ℝ)) =ᶠ[𝓝[<] a] stepFun u := by
        rw [Filter.EventuallyEq]
        have hmem : Set.Ioi u ∈ 𝓝[Set.Iio a] a :=
          nhdsWithin_le_nhds (s := Set.Iio a) (isOpen_Ioi.mem_nhds h)
        refine Filter.mem_of_superset hmem ?_
        intro t ht
        have hut : u ≤ t := le_of_lt ht
        simp [stepFun, hut]
      exact tendsto_const_nhds.congr' heq
    · have hle : a ≤ u := le_of_not_gt h
      refine ⟨0, ?_⟩
      have heq : (fun _ : I => (0:ℝ)) =ᶠ[𝓝[<] a] stepFun u := by
        rw [Filter.EventuallyEq]
        refine Filter.mem_of_superset (self_mem_nhdsWithin (s := Set.Iio a)) ?_
        intro t ht
        have htu : t < u := lt_of_lt_of_le ht hle
        have hnu : ¬ u ≤ t := not_le.mpr htu
        simp only [Set.mem_ofPred_eq, stepFun, ite_eq_right hnu]
      exact tendsto_const_nhds.congr' heq

private noncomputable def stepPath (u : I) : CadlagMap I ℝ := ⟨stepFun u, isCadlag_stepFun u⟩

private lemma stepPath_apply (u t : I) :
    stepPath u t = if u ≤ t then 1 else 0 := rfl

private lemma stepPath_ne_edist (u v : I) (h : u ≠ v) :
    ∃ t : I, (1/2 : ℝ≥0∞) ≤ edist (stepPath u t) (stepPath v t) := by
  rcases lt_or_gt_of_ne h with huv | hvu
  · refine ⟨u, ?_⟩
    have h1 : stepPath u u = 1 := by simp [stepPath_apply]
    have h2 : stepPath v u = 0 := by
      simp only [stepPath_apply, ite_eq_right (not_le.mpr huv)]
    rw [h1, h2]
    norm_num
  · refine ⟨v, ?_⟩
    have h1 : stepPath v v = 1 := by simp [stepPath_apply]
    have h2 : stepPath u v = 0 := by
      simp only [stepPath_apply, ite_eq_right (not_le.mpr hvu)]
    rw [h1, h2]
    norm_num

private lemma stepPath_eq_of_iSup_edist_lt (u v : I)
    (h : ⨆ t : I, edist (stepPath u t) (stepPath v t) < 1/2) : u = v := by
  by_contra huv
  obtain ⟨t, ht⟩ := stepPath_ne_edist u v huv
  have hle : (1/2 : ℝ≥0∞) ≤ ⨆ t : I, edist (stepPath u t) (stepPath v t) :=
    le_trans ht (le_iSup (fun t : I => edist (stepPath u t) (stepPath v t)) t)
  exact not_lt_of_ge hle h

private lemma measurable_stepPath_apply (t : I) :
    @Measurable I ℝ (borel I) (inferInstance : MeasurableSpace ℝ) (fun u : I => stepPath u t) := by
  let : MeasurableSpace I := borel I
  let : OpensMeasurableSpace I := ⟨le_rfl⟩
  have hp : MeasurableSet {u : I | u ≤ t} := isClosed_Iic.measurableSet
  have h : Measurable (fun u : I => if u ≤ t then (1:ℝ) else 0) :=
    Measurable.ite hp measurable_const measurable_const
  simpa only [stepPath_apply] using h

private lemma measurable_stepPath :
    @Measurable I (CadlagMap I ℝ) (borel I) (inferInstance : MeasurableSpace (CadlagMap I ℝ))
      (fun u : I => stepPath u) := by
  let : MeasurableSpace I := borel I
  refine measurable_comap_iff.2 ?_
  rw [measurable_pi_iff]
  intro t
  exact measurable_stepPath_apply t

/-! ### Openness of the uniform balls around the step paths -/

private lemma isOpen_iSup_edist_lt_half (z : CadlagMap I ℝ) :
    IsOpen[CadlagMap.locallyUniformTopology I ℝ]
      {x : CadlagMap I ℝ | ⨆ t : I, edist (x t) (z t) < 1/2} := by
  rw [@isOpen_iff_mem_nhds (CadlagMap I ℝ) (CadlagMap.locallyUniformTopology I ℝ)]
  intro x hx
  obtain ⟨d, hdpos, hd⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 hx
  obtain ⟨ε, hεpos, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε ≤ d :=
    ⟨d, NNReal.coe_pos.2 hdpos, ENNReal.ofReal_coe_nnreal.le⟩
  let 𝔖 : Set (Set I) := {K : Set I | IsCompact K}
  let τ₀ := UniformOnFun.topologicalSpace I ℝ 𝔖
  let f : CadlagMap I ℝ → UniformOnFun I ℝ 𝔖 := fun y => UniformOnFun.ofFun 𝔖 y
  let V : Set (ℝ × ℝ) := {p | dist p.1 p.2 < ε}
  have hV : V ∈ uniformity ℝ := Metric.dist_mem_uniformity hεpos
  have h𝔖 : 𝔖.Nonempty := ⟨∅, isCompact_empty⟩
  have hdir : DirectedOn (· ⊆ ·) 𝔖 := by
    intro s hs t ht
    exact ⟨s ∪ t, hs.union ht, Set.subset_union_left, Set.subset_union_right⟩
  let U : Set (UniformOnFun I ℝ 𝔖) := {g | (g, f x) ∈ UniformOnFun.gen 𝔖 Set.univ V}
  have hU : U ∈ 𝓝 (f x) := by
    have hmem := (UniformOnFun.hasBasis_nhds I ℝ 𝔖 (f x) h𝔖 hdir).mem_of_mem
      (i := (Set.univ, V)) ?_
    · exact hmem
    · exact ⟨isCompact_univ, hV⟩
  change {x : CadlagMap I ℝ | ⨆ t : I, edist (x t) (z t) < 1/2} ∈
    @nhds (CadlagMap I ℝ) (TopologicalSpace.induced f τ₀) x
  rw [mem_nhds_induced]
  refine ⟨U, hU, ?_⟩
  intro y hy
  have hy' : ∀ t : I, dist (y t) (x t) < ε := by
    intro t
    have := hy t (Set.mem_univ t)
    simpa [U, V, f, UniformOnFun.gen, UniformOnFun.toFun_ofFun] using this
  have hbound : ∀ t : I, edist (y t) (z t) ≤ d + ⨆ s : I, edist (x s) (z s) := by
    intro t
    calc
      edist (y t) (z t) ≤ edist (y t) (x t) + edist (x t) (z t) := edist_triangle _ _ _
      _ ≤ d + ⨆ s : I, edist (x s) (z s) := by
        refine add_le_add ?_ (le_iSup (fun s : I => edist (x s) (z s)) t)
        calc
          edist (y t) (x t) = ENNReal.ofReal (dist (y t) (x t)) := edist_dist _ _
          _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (le_of_lt (hy' t))
          _ ≤ d := hε
  have hsup : ⨆ t : I, edist (y t) (z t) ≤ d + ⨆ s : I, edist (x s) (z s) :=
    iSup_le hbound
  have hsum : d + ⨆ s : I, edist (x s) (z s) = (⨆ s : I, edist (x s) (z s)) + d := add_comm _ _
  exact lt_of_le_of_lt hsup (by rw [hsum]; exact hd)

private lemma isOpen_union_step_balls (N : Set I) :
    IsOpen[CadlagMap.locallyUniformTopology I ℝ]
      {x : CadlagMap I ℝ | ∃ u ∈ N, ⨆ t : I, edist (x t) (stepPath u t) < 1/2} := by
  have hset : {x : CadlagMap I ℝ | ∃ u ∈ N, ⨆ t : I, edist (x t) (stepPath u t) < 1/2}
      = ⋃ u ∈ N, {x : CadlagMap I ℝ | ⨆ t : I, edist (x t) (stepPath u t) < 1/2} := by
    ext x
    simp
  rw [hset]
  exact @isOpen_biUnion (CadlagMap I ℝ) I (CadlagMap.locallyUniformTopology I ℝ) N
    (fun u => {x : CadlagMap I ℝ | ⨆ t : I, edist (x t) (stepPath u t) < 1/2})
    (fun u _ => isOpen_iSup_edist_lt_half (stepPath u))

/-! ### A non-Borel subset of `[0,1]` -/

private lemma exists_not_borel_unitInterval :
    ∃ N : Set I, ¬ @MeasurableSet I (borel I) N := by
  obtain ⟨b, hbcount, hbgen⟩ := SecondCountableTopology.is_open_generated_countable (α := I)
  have hborel : @borel I inferInstance = MeasurableSpace.generateFrom b :=
    borel_eq_generateFrom_of_subbasis hbgen
  have hcard_b : Cardinal.mk b ≤ Cardinal.continuum :=
    le_trans hbcount.le_aleph0 Cardinal.aleph0_le_continuum
  have hcard_borel : Cardinal.mk {t : Set I | @MeasurableSet I (borel I) t} ≤ Cardinal.continuum := by
    rw [hborel]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum hcard_b
  by_contra hnone
  have hall : ∀ N : Set I, @MeasurableSet I (borel I) N := by
    intro N
    by_contra hN
    exact hnone ⟨N, hN⟩
  let S : Set (Set I) := {t : Set I | @MeasurableSet I (borel I) t}
  have hS : S = Set.univ := by
    ext t
    simp [S, hall t]
  have hle : Cardinal.mk (Set I) ≤ Cardinal.continuum := by
    have h := hcard_borel
    change Cardinal.mk S ≤ Cardinal.continuum at h
    rw [hS, Cardinal.mk_univ] at h
    exact h
  have hgt : Cardinal.continuum < Cardinal.mk (Set I) := by
    rw [Cardinal.mk_set, Cardinal.mk_unitInterval]
    exact Cardinal.cantor Cardinal.continuum
  exact not_le_of_gt hgt hle

/-! ### Strictness of the inclusion -/

private lemma evaluation_ne_borel :
    (inferInstance : MeasurableSpace (CadlagMap I ℝ)) ≠
      @borel (CadlagMap I ℝ) (CadlagMap.locallyUniformTopology I ℝ) := by
  intro heq
  obtain ⟨N, hN⟩ := exists_not_borel_unitInterval
  let S : Set (CadlagMap I ℝ) :=
    {x : CadlagMap I ℝ | ∃ u ∈ N, ⨆ t : I, edist (x t) (stepPath u t) < 1/2}
  have hS_open : IsOpen[CadlagMap.locallyUniformTopology I ℝ] S := isOpen_union_step_balls N
  have hS_borel : @MeasurableSet (CadlagMap I ℝ)
      (@borel (CadlagMap I ℝ) (CadlagMap.locallyUniformTopology I ℝ)) S := by
    unfold borel
    exact MeasurableSpace.measurableSet_generateFrom
      (s := {U : Set (CadlagMap I ℝ) | IsOpen[CadlagMap.locallyUniformTopology I ℝ] U}) hS_open
  have hS_eval : @MeasurableSet (CadlagMap I ℝ)
      (inferInstance : MeasurableSpace (CadlagMap I ℝ)) S := by
    rw [heq]
    exact hS_borel
  have hφ : @Measurable I (CadlagMap I ℝ) (borel I)
      (inferInstance : MeasurableSpace (CadlagMap I ℝ)) (fun u : I => stepPath u) :=
    measurable_stepPath
  have hpre : @MeasurableSet I (borel I) ((fun u : I => stepPath u) ⁻¹' S) := hφ hS_eval
  have hpre_eq : (fun u : I => stepPath u) ⁻¹' S = N := by
    ext v
    constructor
    · intro hv
      obtain ⟨u, huN, hlt⟩ := hv
      have hvu : v = u := stepPath_eq_of_iSup_edist_lt v u hlt
      rwa [hvu]
    · intro hvN
      refine ⟨v, hvN, ?_⟩
      have hzero : ⨆ t : I, edist (stepPath v t) (stepPath v t) < 1/2 := by
        have h : ∀ t : I, edist (stepPath v t) (stepPath v t) = 0 := fun t => edist_self _
        simp only [h]
        norm_num
      exact hzero
  rw [hpre_eq] at hpre
  exact hN hpre

/-- [kallenberg2021], footnote before Theorem 22.9: the σ-field of the evaluations is strictly
smaller than the Borel σ-field of the uniform norm. This is why the topology is not an instance. -/
theorem measurableSpace_cadlagMap_lt_borel :
    (inferInstance : MeasurableSpace (CadlagMap I ℝ)) < @borel _ (CadlagMap.locallyUniformTopology I ℝ) := by
  rw [lt_iff_le_and_ne]
  exact ⟨evaluation_le_borel, evaluation_ne_borel⟩

end Kallenberg.Internal.FunctionalConvergence
