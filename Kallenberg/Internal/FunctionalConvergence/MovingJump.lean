/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsSkorohod
public import Kallenberg.Internal.FunctionalConvergence.BallBasis
public import Kallenberg.Internal.FunctionalConvergence.ClockFit

/-! # Auxiliary results: Strict comparison by one moving jump

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.SkorohodSpace`. -/

@[expose] public section

open Filter
open scoped NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence

/-- The indicator of `[u, ∞)` is càdlàg. -/
private lemma isCadlag_stepFun {T : Type} [LinearOrder T] [TopologicalSpace T] [OrderTopology T]
    (u : T) : IsCadlag (fun t : T => if u ≤ t then (1 : ℝ) else 0) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · by_cases h : u ≤ a
    · rw [ContinuousWithinAt, ite_eq_left h]
      have heq : (fun _ : T => (1 : ℝ)) =ᶠ[𝓝[>] a] (fun t : T => if u ≤ t then 1 else 0) := by
        rw [Filter.EventuallyEq]
        refine Filter.mem_of_superset (self_mem_nhdsWithin (s := Set.Ioi a)) ?_
        intro t ht
        have hut : u ≤ t := le_trans h (le_of_lt ht)
        change (1 : ℝ) = (if u ≤ t then 1 else 0)
        rw [ite_eq_left hut]
      exact tendsto_const_nhds.congr' heq
    · have hlt : a < u := lt_of_not_ge h
      rw [ContinuousWithinAt, ite_eq_right h]
      have heq : (fun _ : T => (0 : ℝ)) =ᶠ[𝓝[>] a] (fun t : T => if u ≤ t then 1 else 0) := by
        rw [Filter.EventuallyEq]
        have hmem : Set.Iio u ∈ 𝓝[Set.Ioi a] a :=
          nhdsWithin_le_nhds (s := Set.Ioi a) (isOpen_Iio.mem_nhds hlt)
        refine Filter.mem_of_superset hmem ?_
        intro t ht
        have htu : t < u := ht
        have hnu : ¬ u ≤ t := not_le.mpr htu
        change (0 : ℝ) = (if u ≤ t then 1 else 0)
        rw [ite_eq_right hnu]
      exact tendsto_const_nhds.congr' heq
  · by_cases h : u < a
    · refine ⟨1, ?_⟩
      have heq : (fun _ : T => (1 : ℝ)) =ᶠ[𝓝[<] a] (fun t : T => if u ≤ t then 1 else 0) := by
        rw [Filter.EventuallyEq]
        have hmem : Set.Ioi u ∈ 𝓝[Set.Iio a] a :=
          nhdsWithin_le_nhds (s := Set.Iio a) (isOpen_Ioi.mem_nhds h)
        refine Filter.mem_of_superset hmem ?_
        intro t ht
        have hut : u ≤ t := le_of_lt ht
        change (1 : ℝ) = (if u ≤ t then 1 else 0)
        rw [ite_eq_left hut]
      exact tendsto_const_nhds.congr' heq
    · have hle : a ≤ u := le_of_not_gt h
      refine ⟨0, ?_⟩
      have heq : (fun _ : T => (0 : ℝ)) =ᶠ[𝓝[<] a] (fun t : T => if u ≤ t then 1 else 0) := by
        rw [Filter.EventuallyEq]
        refine Filter.mem_of_superset (self_mem_nhdsWithin (s := Set.Iio a)) ?_
        intro t ht
        have htu : t < u := lt_of_lt_of_le ht hle
        have hnu : ¬ u ≤ t := not_le.mpr htu
        change (0 : ℝ) = (if u ≤ t then 1 else 0)
        rw [ite_eq_right hnu]
      exact tendsto_const_nhds.congr' heq

/-- The step path with a jump at `u`. -/
private noncomputable def stepPath {T : Type} [LinearOrder T] [TopologicalSpace T] [OrderTopology T]
    (u : T) : CadlagMap T ℝ :=
  ⟨fun t : T => if u ≤ t then (1 : ℝ) else 0, isCadlag_stepFun u⟩

/-- Evaluation at a point is continuous for the locally uniform topology. -/
private lemma continuous_eval_locallyUniform {T : Type} [TopologicalSpace T] [Preorder T] (t : T) :
    Continuous[CadlagMap.locallyUniformTopology T ℝ, inferInstance] (fun x : CadlagMap T ℝ => x t) := by
  let 𝔖 : Set (Set T) := {K : Set T | IsCompact K}
  let τ := UniformOnFun.topologicalSpace T ℝ 𝔖
  let f : CadlagMap T ℝ → UniformOnFun T ℝ 𝔖 := fun x => UniformOnFun.ofFun 𝔖 x
  have hcomm : UniformContinuous (Function.eval t ∘ ⇑(UniformOnFun.toFun 𝔖)) :=
    UniformOnFun.uniformContinuous_eval_of_mem ℝ 𝔖 (s := {t}) (x := t) (by simp) (by simp [𝔖])
  have hf : Continuous[TopologicalSpace.induced f τ, τ] f :=
    continuous_induced_dom (f := f) (t := τ)
  have hg : Continuous[τ, (inferInstance : TopologicalSpace ℝ)] (Function.eval t ∘ ⇑(UniformOnFun.toFun 𝔖)) :=
    hcomm.continuous
  exact @Continuous.comp (CadlagMap T ℝ) (UniformOnFun T ℝ 𝔖) ℝ
    (TopologicalSpace.induced f τ) τ (inferInstance : TopologicalSpace ℝ) f
    (Function.eval t ∘ ⇑(UniformOnFun.toFun 𝔖)) hg hf

/-- A single upward move of the jump point produces Skorohod balls where evaluation at the moved
jump really jumps. -/
private theorem not_skorohod_le_locallyUniform
    {T : Type} [MetricSpace T] [ConditionallyCompleteLinearOrder T] [OrderBot T]
    [OrderTopology T] [DenselyOrdered T] [ProperSpace T]
    (ax : ClockFit.Axis T) (a : T) (C : Finset T) (hbotC : ⊥ ∈ C) (haC : a ∈ C)
    (htopC : ∀ t, IsTop t → t ∈ C)
    (hsepC : ∀ s ∈ C, ∀ t ∈ C, s ≠ t → (1 / 2 : ℝ) ≤ dist s t)
    (hperturb : ∀ δ > 0, ∃ g : T → T,
      g ⊥ = ⊥ ∧ (∀ t, IsTop t → g t = t) ∧
        (∀ s ∈ C, dist (g s) s ≤ δ) ∧ a < g a) :
    ¬ (CadlagMap.skorohodTopology : TopologicalSpace (CadlagMap T ℝ)) ≤
      CadlagMap.locallyUniformTopology T ℝ := by
  intro h
  let x : CadlagMap T ℝ := stepPath a
  have hxa : x a = 1 := by simp [x, stepPath]
  let G : Set (CadlagMap T ℝ) := {y | (1 / 2 : ℝ) < y a}
  have hxG : x ∈ G := by
    change (1 / 2 : ℝ) < x a
    rw [hxa]
    norm_num
  have hG_localu : IsOpen[CadlagMap.locallyUniformTopology T ℝ] G := by
    change @IsOpen (CadlagMap T ℝ) (CadlagMap.locallyUniformTopology T ℝ)
      ((fun y : CadlagMap T ℝ => y a) ⁻¹' Set.Ioi (1 / 2))
    exact @Continuous.isOpen_preimage (CadlagMap T ℝ) ℝ
      (CadlagMap.locallyUniformTopology T ℝ) inferInstance
      (fun y : CadlagMap T ℝ => y a) (continuous_eval_locallyUniform a)
      (Set.Ioi (1 / 2)) isOpen_Ioi
  have hG_skorohod : IsOpen[CadlagMap.skorohodTopology] G := h G hG_localu
  obtain ⟨K, hK, U, hU, V, hV, hsub⟩ := hG_skorohod x hxG
  obtain ⟨WU, hWU, htube⟩ :=
    BallBasis.exists_entourage_tube (x := fun t : T => t) continuous_id.isCadlag hK hU
  obtain ⟨η, hηpos, hη⟩ := Metric.mem_uniformity_dist.mp hWU
  obtain ⟨δ, hδpos, hfit⟩ := ClockFit.exists_orderIso_good ax (e := η / 2) (h := (1 / 2 : ℝ))
    (by positivity) (by norm_num)
  obtain ⟨g, hg_bot, hg_top, hg_close, hg_gt⟩ := hperturb δ hδpos
  obtain ⟨φ, hφGood, hφC⟩ := hfit C g hbotC hg_bot
    (fun t ht => ⟨htopC t ht, hg_top t ht⟩) hsepC hg_close
  have hφa_eq : φ a = g a := hφC a haC
  have hφa_gt : a < φ a := by
    rw [hφa_eq]
    exact hg_gt
  let y : CadlagMap T ℝ := stepPath (φ a)
  have hya : y a = 0 := by
    simp [y, stepPath, not_le.mpr hφa_gt]
  have hy_ball : y ∈ x.skorohodBall K U V := by
    refine ⟨φ, fun t ht => ⟨?_, ?_⟩⟩
    · have hdist : dist (φ t) t < η := by
        have h1 := hφGood.1 t
        linarith
      exact htube t ht (φ t) (hη hdist)
    · have hyx : y (φ t) = x t := by
        have hiff : φ a ≤ φ t ↔ a ≤ t := OrderIso.le_iff_le φ
        simp only [y, x, stepPath]
        by_cases h : a ≤ t
        · have h' : φ a ≤ φ t := hiff.mpr h
          simp [h, h']
        · have h' : ¬ φ a ≤ φ t := mt hiff.mp h
          simp [h, h']
      rw [hyx]
      exact mem_of_mem_nhds (mem_nhdsSet_iff_forall.1 hV (x t, x t) rfl)
  have hyG : y ∈ G := hsub hy_ball
  change (1 / 2 : ℝ) < y a at hyG
  rw [hya] at hyG
  norm_num at hyG

/-- [kallenberg2021], after formula (2) of Appendix 5: Skorohod convergence does not imply locally
uniform convergence, for real paths on `ℝ≥0` and on `[0, 1]`. -/
theorem not_skorohodTopology_le_locallyUniformTopology :
    ¬ (CadlagMap.skorohodTopology : TopologicalSpace (CadlagMap ℝ≥0 ℝ)) ≤ CadlagMap.locallyUniformTopology ℝ≥0 ℝ ∧
      ¬ (CadlagMap.skorohodTopology : TopologicalSpace (CadlagMap unitInterval ℝ)) ≤ CadlagMap.locallyUniformTopology unitInterval ℝ := by
  constructor
  · let a : ℝ≥0 := 1 / 2
    let C : Finset ℝ≥0 := {⊥, a}
    have hbot : (⊥ : ℝ≥0) ∈ C := by simp [C]
    have ha_mem : a ∈ C := by simp [C]
    have htop : ∀ t : ℝ≥0, IsTop t → t ∈ C := by
      intro t ht
      exact (not_le.mpr (lt_add_one t) (ht (t + 1))).elim
    have hsep : ∀ s ∈ C, ∀ t ∈ C, s ≠ t → (1 / 2 : ℝ) ≤ dist s t := by
      intro s hs t ht hst
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · exact (hst rfl).elim
      · rw [NNReal.dist_eq]
        norm_num [a]
      · rw [NNReal.dist_eq]
        norm_num [a]
      · exact (hst rfl).elim
    refine not_skorohod_le_locallyUniform ClockFit.axis_nnreal a C hbot ha_mem htop hsep ?_
    intro δ hδ
    let d : ℝ := min (δ / 2) (1 / 4)
    have hdpos : 0 < d := lt_min (by linarith) (by norm_num)
    let p : ℝ≥0 := ⟨(1 / 2 : ℝ) + d, by linarith⟩
    let g : ℝ≥0 → ℝ≥0 := fun t => if t = a then p else t
    have hba : (⊥ : ℝ≥0) ≠ a := by simp [a]
    have hga : g a = p := by simp [g]
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · dsimp [g]
      rw [ite_eq_right hba]
    · intro t ht
      exact (not_le.mpr (lt_add_one t) (ht (t + 1))).elim
    · intro s hs
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · dsimp [g]
        rw [ite_eq_right hba, dist_self]
        exact hδ.le
      · rw [hga]
        change dist p a ≤ δ
        rw [NNReal.dist_eq]
        have hp : (p : ℝ) = (1 / 2 : ℝ) + d := rfl
        have ha' : (a : ℝ) = 1 / 2 := by simp [a]
        rw [hp, ha', show (1 / 2 + d) - 1 / 2 = d by ring, abs_of_pos hdpos]
        have hdle : d ≤ δ / 2 := min_le_left _ _
        linarith
    · rw [hga]
      change (1 / 2 : ℝ) < (1 / 2 : ℝ) + d
      linarith
  · let a : unitInterval := ⟨1 / 2, by norm_num⟩
    let C : Finset unitInterval := {⊥, a, ⊤}
    have hbot : (⊥ : unitInterval) ∈ C := by simp [C]
    have ha_mem : a ∈ C := by simp [C]
    have htop : ∀ t : unitInterval, IsTop t → t ∈ C := by
      intro t ht
      rw [ht.eq_top]
      simp [C]
    have htop_ne_a : (⊤ : unitInterval) ≠ a := by
      intro h
      have hv : ((⊤ : unitInterval) : ℝ) = (a : ℝ) := congrArg Subtype.val h
      simp [a] at hv
    have hsep : ∀ s ∈ C, ∀ t ∈ C, s ≠ t → (1 / 2 : ℝ) ≤ dist s t := by
      intro s hs t ht hst
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
      · exact (hst rfl).elim
      · rw [Subtype.dist_eq, Real.dist_eq]
        norm_num [a]
      · rw [Subtype.dist_eq, Real.dist_eq]
        norm_num [a]
      · rw [Subtype.dist_eq, Real.dist_eq]
        norm_num [a]
      · exact (hst rfl).elim
      · rw [Subtype.dist_eq, Real.dist_eq]
        norm_num [a]
      · rw [Subtype.dist_eq, Real.dist_eq]
        norm_num [a]
      · rw [Subtype.dist_eq, Real.dist_eq]
        norm_num [a]
      · exact (hst rfl).elim
    refine not_skorohod_le_locallyUniform ClockFit.axis_unitInterval a C hbot ha_mem htop hsep ?_
    intro δ hδ
    let d : ℝ := min (δ / 2) (1 / 4)
    have hdpos : 0 < d := lt_min (by linarith) (by norm_num)
    have hdle : d ≤ 1 / 4 := min_le_right _ _
    let p : unitInterval := ⟨(1 / 2 : ℝ) + d, by
      refine ⟨by linarith, ?_⟩
      linarith⟩
    let g : unitInterval → unitInterval := fun t => if t = a then p else t
    have hba : (⊥ : unitInterval) ≠ a := by
      intro h
      have hv : ((⊥ : unitInterval) : ℝ) = (a : ℝ) := congrArg Subtype.val h
      simp [a] at hv
    have hga : g a = p := by simp [g]
    refine ⟨g, ?_, ?_, ?_, ?_⟩
    · dsimp [g]
      rw [ite_eq_right hba]
    · intro t ht
      rw [ht.eq_top]
      dsimp [g]
      rw [ite_eq_right htop_ne_a]
    · intro s hs
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · dsimp [g]
        rw [ite_eq_right hba, dist_self]
        exact hδ.le
      · rw [hga]
        change dist p a ≤ δ
        rw [Subtype.dist_eq, Real.dist_eq]
        rw [show (1 / 2 + d) - 1 / 2 = d by ring, abs_of_pos hdpos]
        have hdle' : d ≤ δ / 2 := min_le_left _ _
        linarith
      · dsimp [g]
        rw [ite_eq_right htop_ne_a, dist_self]
        exact hδ.le
    · rw [hga]
      change (1 / 2 : ℝ) < (1 / 2 : ℝ) + d
      linarith

end Kallenberg.Internal.FunctionalConvergence
