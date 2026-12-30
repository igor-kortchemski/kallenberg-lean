/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsPopulations
import Kallenberg.Internal.ParticleSystems.ThinnedYuleLaws
-- `import all` for the private `rootAt`, `measurable_rootAt`, `isBrownianBranching_H` and `measurable_rootConfiguration_iff`
import all Kallenberg.Internal.ParticleSystems.PopulationChecks
-- `import all` for the private `measurable_pi_kernel`
import all Kallenberg.Internal.PointProcesses.TransformKernelConstruction

/-! # Auxiliary results: The ancestral process of a random population

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BranchingPopulations`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval
open Kallenberg.Internal.JumpProcess Kallenberg.Internal.ParticleSystems

namespace Kallenberg.Internal.ParticleSystems

/-- The ancestral tree of the coded tree input `z` started at `x`, as a path over `[0, t]`. -/
private noncomputable def treePathAt {d : ℕ} (t : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d))
    (z : Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) :
    Set.Iic t → Measure (EuclideanSpace ℝ (Fin d)) :=
  fun s => LabelPositions.A x t (s : ℝ≥0) z

private lemma measurable_treePathAt {d : ℕ} (t : ℝ≥0) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) ×
        (Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) =>
      treePathAt t p.1 p.2 := by
  refine measurable_pi_iff.2 fun s => ?_
  have h := PopulationChecks.measurable_ancestralTree_joint d t (s : ℝ≥0)
  simpa [treePathAt, LabelPositions.A] using h

/-- The ancestral path of the coded tree input `z` at root `x` equals the ancestral tree
computed from the variables of the label `i`. -/
private lemma treePathAt_codedInput {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d} {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (i : ι) (ω : Ω) :
    treePathAt t x (PopulationChecks.codedInput hF i ω) =
      fun s : Set.Iic t => ancestralTree x (L i) (D i) (W i) t (s : ℝ≥0) ω := by
  funext s
  simp only [treePathAt, LabelPositions.A, PopulationChecks.codedInput, MotionInputs.pack, treeLife, treeSplit]
  unfold ancestralTree
  rfl

private noncomputable def zeroExtend {ι : Type*} (s : Finset ι) {S : Type*} [Zero S] :
    (s → S) → (ι → S) := by
  classical
  exact fun x i => if h : i ∈ s then x ⟨i, h⟩ else 0

private lemma measurable_zeroExtend {ι : Type*} (s : Finset ι) {S : Type*}
    [MeasurableSpace S] [Zero S] :
    Measurable (zeroExtend s : (s → S) → (ι → S)) := by
  refine measurable_pi_iff.2 fun i => ?_
  classical
  by_cases h : i ∈ s
  · simp [zeroExtend, h]
    exact measurable_pi_apply (⟨i, h⟩ : s)
  · simp [zeroExtend, h]

/-- For a Brownian Yule tree, the product of the single-tree thinned laws, pushed by finite
summation, is measurable in the initial configuration. -/
private lemma measurable_forestYuleKernel {ι : Type*} {d : ℕ}
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {e : List Bool → Ω' → ℝ} {W' : List Bool → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : IsBrownianYule e W' P') (t : ℝ≥0) :
    Measurable fun c : RootConfiguration ι d =>
      (Measure.pi fun i : c.1 ↦ thinnedYuleLaw t e W' P' (c.2 i)).map
        (fun η : c.1 → (Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))) => ∑ i, η i) := by
  classical
  let Y := Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))
  let νK : Kernel (EuclideanSpace ℝ (Fin d)) Y :=
    ⟨fun x => thinnedYuleLaw t e W' P' x, ThinnedYuleLaws.measurable_thinnedYuleLaw hY t⟩
  have : IsMarkovKernel νK :=
    ⟨fun x => (isProbabilityMeasure_thinnedYuleLaw hY hY t x).1⟩
  rw [measurable_rootConfiguration_iff]
  intro s
  have hpi_ext : Measurable fun y : ι → EuclideanSpace ℝ (Fin d) =>
      Measure.pi fun i : s => νK (y i) :=
    Kallenberg.Internal.PointProcesses.measurable_pi_kernel (ν := νK) s
  have hpi : Measurable fun x : s → EuclideanSpace ℝ (Fin d) =>
      Measure.pi fun i : s => νK (x i) := by
    have h := hpi_ext.comp (measurable_zeroExtend s (S := EuclideanSpace ℝ (Fin d)))
    have h' : Measurable fun x : s → EuclideanSpace ℝ (Fin d) =>
        Measure.pi fun i : s => νK (zeroExtend s x i) := h
    convert h' using 1
    funext x
    congr 1
    funext i
    simp [zeroExtend, i.2]
  have hsum : Measurable fun η : s → Y => ∑ i : s, η i :=
    Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hcomp := (Measure.measurable_map _ hsum).comp hpi
  simpa [Y, νK, Function.comp_def] using hcomp

/-- The law of the ancestral path of a coded tree input at root `x`. -/
private lemma map_treePathAt {d : ℕ} {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {e : List Bool → Ω' → ℝ} {W' : List Bool → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : IsBrownianYule e W' P') (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    (BrownianCuts.H d).map (fun z => treePathAt t x z) = thinnedYuleLaw t e W' P' x := by
  let hT : IsBrownianBranching
      (fun (u : List Bool) (z : Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) =>
        treeLife z.1 u)
      (fun (u : List Bool) (z : Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) =>
        treeSplit z.1 u)
      (fun (u : List Bool) (r : ℝ≥0)
        (z : Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) => (z.2 u) r)
      (BrownianCuts.H d) := isBrownianBranching_H d
  have h := (hasLaw_ancestralTree_thinnedYuleLaw hT hY x t).map_eq
  have hfg : (fun z => treePathAt t x z) =
      (fun ω (s : Set.Iic t) => ancestralTree x (fun u z => treeLife z.1 u)
        (fun u z => treeSplit z.1 u) (fun u r z => (z.2 u) r) t (s : ℝ≥0) ω) := by
    funext z s
    simp only [treePathAt, LabelPositions.A]
    unfold ancestralTree
    rfl
  rw [hfg]
  exact h

/-- The path of the ancestral forest when the initial labels are the finite set `s`, the
positions are `x` and the coded inputs are `w`. -/
private noncomputable def forestPathOfFinset {ι : Type*} {d : ℕ} (t : ℝ≥0) (s : Finset ι)
    (x : s → EuclideanSpace ℝ (Fin d))
    (w : s → Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) :
    Set.Iic t → Measure (EuclideanSpace ℝ (Fin d)) :=
  fun r => ∑ i : s, treePathAt t (x i) (w i) r

private lemma measurable_forestPathOfFinset {ι : Type*} {d : ℕ} (t : ℝ≥0) (s : Finset ι) :
    Measurable fun p : (s → EuclideanSpace ℝ (Fin d)) ×
        (s → Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) =>
      forestPathOfFinset t s p.1 p.2 := by
  refine measurable_pi_iff.2 fun r => ?_
  have hterm : ∀ i : s, Measurable fun p : (s → EuclideanSpace ℝ (Fin d)) ×
      (s → Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) =>
        treePathAt t (p.1 i) (p.2 i) r := fun i => by
    have hq : Measurable fun p : (s → EuclideanSpace ℝ (Fin d)) ×
        (s → Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) => (p.1 i, p.2 i) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    have h := ((measurable_pi_apply r).comp (measurable_treePathAt (d := d) t)).comp hq
    simpa [Function.comp_def] using h
  have hsum : Measurable fun p : (s → EuclideanSpace ℝ (Fin d)) ×
      (s → Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))) =>
      ∑ i : s, treePathAt t (p.1 i) (p.2 i) r :=
    Finset.measurable_sum (f := fun (i : s) (p : (s → EuclideanSpace ℝ (Fin d)) ×
        (s → Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))))) =>
        treePathAt t (p.1 i) (p.2 i) r)
      (Finset.univ : Finset s) (fun i _ => hterm i)
  simpa [forestPathOfFinset] using hsum

private lemma map_forestPathOfFinset {ι : Type*} {d : ℕ}
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {e : List Bool → Ω' → ℝ} {W' : List Bool → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : IsBrownianYule e W' P') (t : ℝ≥0) (s : Finset ι)
    (x : s → EuclideanSpace ℝ (Fin d)) :
    (Measure.pi fun _ : s => BrownianCuts.H d).map
        (fun w : s → Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))) =>
          forestPathOfFinset t s x w) =
      (Measure.pi fun i : s => thinnedYuleLaw t e W' P' (x i)).map
        (fun η : s → (Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))) => ∑ i : s, η i) := by
  classical
  let Y := Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))
  let β := Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
  let F : (i : s) → β → Y := fun i z => treePathAt t (x i) z
  have : IsProbabilityMeasure (BrownianCuts.H d) := BrownianCuts.prob d
  have hFmeas : ∀ i : s, Measurable (F i) := fun i =>
    (measurable_treePathAt (d := d) t).comp (measurable_const.prodMk measurable_id)
  have hFmap : ∀ i : s, (BrownianCuts.H d).map (F i) = thinnedYuleLaw t e W' P' (x i) :=
    fun i => map_treePathAt hY t (x i)
  have hcoord : Measurable fun w : s → β => fun i : s => F i (w i) :=
    measurable_pi_iff.2 fun i => (hFmeas i).comp (measurable_pi_apply i)
  have hpi : (Measure.pi fun _ : s => BrownianCuts.H d).map
      (fun w : s → β => fun i : s => F i (w i)) =
      Measure.pi fun i : s => thinnedYuleLaw t e W' P' (x i) := by
    have h := Measure.pi_map_pi (μ := fun _ : s => BrownianCuts.H d)
      (f := fun i : s => F i) (hf := fun i => (hFmeas i).aemeasurable)
    simpa [hFmap] using h
  have hfun : (fun w : s → β => forestPathOfFinset t s x w) =
      (fun η : s → Y => ∑ i : s, η i) ∘ (fun w : s → β => fun i : s => F i (w i)) := by
    funext w
    funext r
    simp only [Function.comp_apply, forestPathOfFinset, F]
    rw [Finset.sum_apply r]
  calc
    (Measure.pi fun _ : s => BrownianCuts.H d).map
        (fun w : s → β => forestPathOfFinset t s x w)
        = (Measure.pi fun _ : s => BrownianCuts.H d).map
            ((fun η : s → Y => ∑ i : s, η i) ∘
              (fun w : s → β => fun i : s => F i (w i))) := by rw [hfun]
    _ = ((Measure.pi fun _ : s => BrownianCuts.H d).map
            (fun w : s → β => fun i : s => F i (w i))).map
            (fun η : s → Y => ∑ i : s, η i) := by
          rw [Measure.map_map (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) hcoord]
    _ = (Measure.pi fun i : s => thinnedYuleLaw t e W' P' (x i)).map
            (fun η : s → Y => ∑ i : s, η i) := by rw [hpi]

private lemma measurableSet_rootConfiguration_fiber {ι : Type*} {d : ℕ} (s : Finset ι)
    {C : Set (s → EuclideanSpace ℝ (Fin d))} (hC : MeasurableSet C) :
    MeasurableSet ((Sigma.mk s) '' C : Set (RootConfiguration ι d)) := by
  rw [← measurable_mem]
  rw [measurable_rootConfiguration_iff]
  intro s'
  by_cases hss : s' = s
  · subst s'
    have h : (fun x : s → EuclideanSpace ℝ (Fin d) =>
        (⟨s, x⟩ : RootConfiguration ι d) ∈ ((Sigma.mk s) '' C : Set (RootConfiguration ι d))) =
        fun x => x ∈ C := by
      funext x
      apply propext
      constructor
      · rintro ⟨y, hy, hxy⟩
        have hyx : y = x := by simpa using hxy
        simpa [hyx] using hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    rw [h]
    exact hC.mem
  · have h : (fun x : s' → EuclideanSpace ℝ (Fin d) =>
        (⟨s', x⟩ : RootConfiguration ι d) ∈ ((Sigma.mk s) '' C : Set (RootConfiguration ι d))) =
        fun _ => False := by
      funext x
      apply propext
      constructor
      · rintro ⟨y, -, hxy⟩
        exact absurd (congrArg Sigma.fst hxy).symm hss
      · intro hf
        exact hf.elim
    rw [h]
    exact measurable_const

private lemma measurableSet_rootConfiguration_fst_eq {ι : Type*} {d : ℕ} (s : Finset ι) :
    MeasurableSet {c : RootConfiguration ι d | c.1 = s} := by
  have h : {c : RootConfiguration ι d | c.1 = s} =
      ((Sigma.mk s) '' (Set.univ : Set (s → EuclideanSpace ℝ (Fin d))) : Set (RootConfiguration ι d)) := by
    ext c
    constructor
    · intro hc
      obtain ⟨s', x⟩ := c
      simp only [Set.mem_ofPred_eq] at hc
      subst s'
      exact ⟨x, Set.mem_univ _, rfl⟩
    · rintro ⟨x, -, rfl⟩
      rfl
  rw [h]
  exact measurableSet_rootConfiguration_fiber s MeasurableSet.univ

private noncomputable def distributionKernel {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure β) [SFinite μ] {g : α × β → γ} (hg : Measurable g) :
    Kernel α γ :=
  ⟨fun a => μ.map (fun b => g (a, b)), by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have hS : MeasurableSet {p : α × β | g p ∈ B} := hg hB
    have hmap : ∀ a : α, (μ.map (fun b => g (a, b))) B =
        μ (Prod.mk a ⁻¹' {p : α × β | g p ∈ B}) := by
      intro a
      have hm : Measurable fun b : β => g (a, b) := hg.comp (measurable_const.prodMk measurable_id)
      rw [Measure.map_apply hm hB]
      rfl
    simp_rw [hmap]
    exact measurable_measure_prodMk_left (ν := μ) hS
  ⟩

private instance populationAncestryDistributionKernelIsFiniteKernel
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure β) [IsProbabilityMeasure μ] {g : α × β → γ} (hg : Measurable g) :
    IsFiniteKernel (distributionKernel μ hg) :=
  ⟨⟨1, ENNReal.one_lt_top, fun a => by
    change (μ.map (fun b => g (a, b))) Set.univ ≤ 1
    have hm : Measurable fun b : β => g (a, b) := hg.comp (measurable_const.prodMk measurable_id)
    rw [Measure.map_apply hm MeasurableSet.univ]
    simp⟩⟩

private lemma map_prod_distributionKernel {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {ν : Measure α} [IsProbabilityMeasure ν] {μ : Measure β} [IsProbabilityMeasure μ]
    {g : α × β → γ} (hg : Measurable g) :
    (ν.prod μ).map (fun p : α × β => (p.1, g p)) = ν ⊗ₘ distributionKernel μ hg := by
  classical
  refine Measure.ext_prod ?_
  intro A B hA hB
  have hmapmeas : Measurable (fun p : α × β => (p.1, g p)) := measurable_fst.prodMk hg
  have hset : MeasurableSet {p : α × β | p.1 ∈ A ∧ g p ∈ B} :=
    (hA.preimage measurable_fst).inter (hg hB)
  rw [Measure.map_apply hmapmeas (hA.prod hB)]
  have hpre : (fun p : α × β => (p.1, g p)) ⁻¹' (A ×ˢ B) =
      {p : α × β | p.1 ∈ A ∧ g p ∈ B} := rfl
  rw [hpre, Measure.prod_apply hset, Measure.compProd_apply_prod hA hB]
  have hinner : ∀ a : α, μ (Prod.mk a ⁻¹' {p : α × β | p.1 ∈ A ∧ g p ∈ B}) =
      A.indicator (fun a => distributionKernel μ hg a B) a := by
    intro a
    have hpre_a : Prod.mk a ⁻¹' {p : α × β | p.1 ∈ A ∧ g p ∈ B} =
        {b : β | a ∈ A ∧ g (a, b) ∈ B} := by ext b; simp
    rw [hpre_a]
    by_cases ha : a ∈ A
    · simp only [Set.indicator_of_mem ha, ha, true_and]
      change μ {b | g (a, b) ∈ B} = (μ.map (fun b => g (a, b))) B
      have hm : Measurable fun b : β => g (a, b) := hg.comp (measurable_const.prodMk measurable_id)
      exact (Measure.map_apply hm hB).symm
    · simp [Set.indicator, ha]
  simp_rw [hinner]
  rw [lintegral_indicator hA]

private noncomputable def forestYuleKernel {ι : Type*} {d : ℕ}
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {e : List Bool → Ω' → ℝ} {W' : List Bool → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : IsBrownianYule e W' P') (t : ℝ≥0) :
    Kernel (RootConfiguration ι d) (Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))) :=
  ⟨fun c => (Measure.pi fun i : c.1 ↦ thinnedYuleLaw t e W' P' (c.2 i)).map
      (fun η : c.1 → (Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))) => ∑ i, η i),
   measurable_forestYuleKernel hY t⟩

private instance populationAncestryForestYuleKernelIsFiniteKernel {ι : Type*} {d : ℕ}
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {e : List Bool → Ω' → ℝ} {W' : List Bool → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : IsBrownianYule e W' P') (t : ℝ≥0) :
    IsFiniteKernel (forestYuleKernel (ι := ι) (d := d) hY t) := by
  refine ⟨⟨1, ENNReal.one_lt_top, fun c => ?_⟩⟩
  have hc : IsProbabilityMeasure (forestYuleKernel (ι := ι) (d := d) hY t c) := by
    change IsProbabilityMeasure
      ((Measure.pi fun i : c.1 => thinnedYuleLaw t e W' P' (c.2 i)).map _)
    have : ∀ i : c.1, IsProbabilityMeasure (thinnedYuleLaw t e W' P' (c.2 i)) :=
      fun i => (isProbabilityMeasure_thinnedYuleLaw hY hY t (c.2 i)).1
    infer_instance
  rw [measure_univ]

/-- The coded tree inputs of the labels in the finite set `s`. -/
private noncomputable def codedSlice {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d} {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) (s : Finset ι) (ω : Ω) :
    s → Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :=
  fun i => PopulationChecks.codedInput hF (i : ι) ω

private lemma measurable_codedSlice {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d} {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) (s : Finset ι) :
    Measurable (codedSlice hF s) := by
  refine measurable_pi_iff.2 fun i => ?_
  exact PopulationChecks.measurable_codedInput hF (i : ι)

private lemma map_codedSlice {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d} {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) (s : Finset ι) :
    P.map (codedSlice hF s) = Measure.pi fun _ : s => BrownianCuts.H d := by
  have hind : iIndepFun (fun (i : s) (ω : Ω) => PopulationChecks.codedInput hF (i : ι) ω) P :=
    (PopulationChecks.iIndepFun_codedInputs hF).restrict s
  have hmeas : ∀ i : s, Measurable fun ω : Ω => PopulationChecks.codedInput hF (i : ι) ω :=
    fun i => PopulationChecks.measurable_codedInput hF (i : ι)
  have hlaw : ∀ i : s, P.map (fun ω : Ω => PopulationChecks.codedInput hF (i : ι) ω) =
      BrownianCuts.H d :=
    fun i => (PopulationChecks.hasLaw_codedInput hF (i : ι)).map_eq
  have h := iIndepFun.map_fun_eq_pi_map (μ := P)
    (f := fun (i : s) (ω : Ω) => PopulationChecks.codedInput hF (i : ι) ω)
    (fun i => (hmeas i).aemeasurable) hind
  simp_rw [hlaw] at h
  have hfun : codedSlice hF s = fun (ω : Ω) (i : s) => PopulationChecks.codedInput hF (i : ι) ω := rfl
  rw [hfun]
  exact h

private lemma indepFun_roots_codedSlice {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d} {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) (s : Finset ι) :
    IndepFun X₀ (codedSlice hF s) P := by
  have hX := PopulationChecks.indepFun_roots_codedInputs hF
  have hres : Measurable fun z : ι → Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))) =>
      fun i : s => z (i : ι) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply (i : ι)
  have h := hX.comp measurable_id hres
  have hfun : codedSlice hF s = fun (ω : Ω) (i : s) => PopulationChecks.codedInput hF (i : ι) ω := rfl
  rw [hfun]
  simpa [Function.comp_def] using h

private noncomputable def rootInfo {ι : Type*} {d : ℕ} (s : Finset ι)
    (c : RootConfiguration ι d) : Bool × (s → EuclideanSpace ℝ (Fin d)) := by
  classical
  exact (if c.1 = s then true else false, fun i : s => rootAt (i : ι) c)

private lemma measurable_rootInfo {ι : Type*} {d : ℕ} (s : Finset ι) :
    Measurable (rootInfo (d := d) s) := by
  classical
  have hset : MeasurableSet {c : RootConfiguration ι d | c.1 = s} :=
    measurableSet_rootConfiguration_fst_eq s
  have hb : Measurable fun c : RootConfiguration ι d => (if c.1 = s then true else false) :=
    Measurable.ite hset measurable_const measurable_const
  have hx : Measurable fun c : RootConfiguration ι d => fun i : s => rootAt (i : ι) c :=
    measurable_pi_iff.2 fun i => measurable_rootAt (i : ι)
  have hrootInfo : rootInfo (d := d) s =
      fun c => (if c.1 = s then true else false, fun i : s => rootAt (i : ι) c) := rfl
  rw [hrootInfo]
  exact hb.prodMk hx

private lemma rootInfo_fst_eq_true_iff {ι : Type*} {d : ℕ} {s : Finset ι} {c : RootConfiguration ι d} :
    (rootInfo (d := d) s c).1 = true ↔ c.1 = s := by
  classical
  by_cases h : c.1 = s <;> simp [rootInfo, h]

private lemma rootInfo_snd_sigma_mk {ι : Type*} {d : ℕ} (s : Finset ι)
    (x : s → EuclideanSpace ℝ (Fin d)) :
    (rootInfo (d := d) s (⟨s, x⟩ : RootConfiguration ι d)).2 = x := by
  classical
  funext i
  simp [rootInfo, rootAt]

private lemma indepFun_rootInfo_codedSlice {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d} {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) (s : Finset ι) :
    IndepFun (fun ω : Ω => rootInfo (d := d) s (X₀ ω)) (codedSlice hF s) P := by
  have hX := indepFun_roots_codedSlice hF s
  have h := hX.comp (measurable_rootInfo (d := d) s) measurable_id
  simpa [Function.comp_def] using h

private lemma forestPath_eq_of_fst_eq {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d} {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) (t : ℝ≥0) {s : Finset ι} {ω : Ω}
    (h : (X₀ ω).1 = s) :
    (fun r : Set.Iic t => ancestralForest X₀ L D W t (r : ℝ≥0) ω) =
      forestPathOfFinset t s (fun i : s => rootAt (i : ι) (X₀ ω)) (codedSlice hF s ω) := by
  funext r
  cases h
  unfold ancestralForest forestPathOfFinset
  refine Finset.sum_congr rfl fun i _ => ?_
  change ancestralTree ((X₀ ω).2 i) (L (i : ι)) (D (i : ι)) (W (i : ι)) t (r : ℝ≥0) ω =
    treePathAt t (rootAt (i : ι) (X₀ ω)) (codedSlice hF (X₀ ω).1 ω i) r
  have hroot : rootAt (i : ι) (X₀ ω) = (X₀ ω).2 i := by simp [rootAt, i.2]
  have hslice : codedSlice hF (X₀ ω).1 ω i = PopulationChecks.codedInput hF (i : ι) ω := rfl
  rw [hroot, hslice, treePathAt_codedInput]

private lemma sigma_mk_rootInfo_snd_eq_of_fst_eq {ι : Type*} {d : ℕ} {s : Finset ι}
    {c : RootConfiguration ι d} (h : c.1 = s) :
    (⟨s, (rootInfo (d := d) s c).2⟩ : RootConfiguration ι d) = c := by
  obtain ⟨s', x⟩ := c
  simp only at h
  subst s'
  exact congrArg (Sigma.mk s) (rootInfo_snd_sigma_mk s x)

private lemma member_sigma_mk_image_iff {ι : Type*} {d : ℕ} (s : Finset ι)
    {C : Set (s → EuclideanSpace ℝ (Fin d))} {c : RootConfiguration ι d} :
    c ∈ ((Sigma.mk s) '' C : Set (RootConfiguration ι d)) ↔
      c.1 = s ∧ (rootInfo (d := d) s c).2 ∈ C := by
  constructor
  · rintro ⟨x, hxC, rfl⟩
    refine ⟨rfl, ?_⟩
    have h : (rootInfo (d := d) s (⟨s, x⟩ : RootConfiguration ι d)).2 = x :=
      rootInfo_snd_sigma_mk s x
    rwa [h]
  · rintro ⟨hcs, hxC⟩
    exact ⟨(rootInfo (d := d) s c).2, hxC, sigma_mk_rootInfo_snd_eq_of_fst_eq hcs⟩

private lemma forestFiber_law {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {X₀ : Ω → RootConfiguration ι d}
    {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) (t : ℝ≥0)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {e : List Bool → Ω' → ℝ} {W' : List Bool → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : IsBrownianYule e W' P') (s : Finset ι)
    {C : Set (s → EuclideanSpace ℝ (Fin d))} (hC : MeasurableSet C)
    {B : Set (Set.Iic t → Measure (EuclideanSpace ℝ (Fin d)))} (hB : MeasurableSet B) :
    P {ω | X₀ ω ∈ ((Sigma.mk s) '' C : Set (RootConfiguration ι d)) ∧
        (fun r : Set.Iic t => ancestralForest X₀ L D W t (r : ℝ≥0) ω) ∈ B} =
      ((P.map X₀) ⊗ₘ forestYuleKernel hY t)
        (((Sigma.mk s) '' C : Set (RootConfiguration ι d)) ×ˢ B) := by
  classical
  let Y := Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))
  let β := Tree × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
  let Ws : Ω → Bool × (s → EuclideanSpace ℝ (Fin d)) := fun ω => rootInfo (d := d) s (X₀ ω)
  let Zs : Ω → s → β := codedSlice hF s
  let g : (Bool × (s → EuclideanSpace ℝ (Fin d))) × (s → β) → Y :=
    fun p => if p.1.1 then forestPathOfFinset t s p.1.2 p.2 else 0
  have hWs : Measurable Ws := (measurable_rootInfo (d := d) s).comp hF.measurable_roots
  have hZs : Measurable Zs := measurable_codedSlice hF s
  have hg : Measurable g := by
    have hcond : MeasurableSet {p : (Bool × (s → EuclideanSpace ℝ (Fin d))) × (s → β) | p.1.1 = true} :=
      (measurableSet_singleton true).preimage (measurable_fst.comp measurable_fst)
    have hpair : Measurable fun p : (Bool × (s → EuclideanSpace ℝ (Fin d))) × (s → β) =>
        (p.1.2, p.2) := (measurable_snd.comp measurable_fst).prodMk measurable_snd
    have hmain : Measurable fun p : (Bool × (s → EuclideanSpace ℝ (Fin d))) × (s → β) =>
        forestPathOfFinset t s p.1.2 p.2 := by
      have h := (measurable_forestPathOfFinset (ι := ι) (d := d) t s).comp hpair
      exact h
    exact Measurable.ite hcond hmain measurable_const
  have hIndep : IndepFun Ws Zs P := indepFun_rootInfo_codedSlice hF s
  have hjoint : P.map (fun ω => (Ws ω, Zs ω)) = (P.map Ws).prod (P.map Zs) :=
    hIndep.map_prod_eq_prod_map_map hWs.aemeasurable hZs.aemeasurable
  let K : Kernel (Bool × (s → EuclideanSpace ℝ (Fin d))) Y := distributionKernel (P.map Zs) hg
  have hcondLaw : P.map (fun ω => (Ws ω, g (Ws ω, Zs ω))) = (P.map Ws) ⊗ₘ K := by
    calc
      P.map (fun ω => (Ws ω, g (Ws ω, Zs ω)))
          = (P.map (fun ω => (Ws ω, Zs ω))).map (fun p => (p.1, g p)) := by
              change P.map ((fun p => (p.1, g p)) ∘ (fun ω => (Ws ω, Zs ω))) = _
              rw [← Measure.map_map (measurable_fst.prodMk hg) (hWs.prodMk hZs)]
      _ = ((P.map Ws).prod (P.map Zs)).map (fun p => (p.1, g p)) := by rw [hjoint]
      _ = (P.map Ws) ⊗ₘ K := map_prod_distributionKernel hg
  have hK_true : ∀ x : s → EuclideanSpace ℝ (Fin d),
      K (true, x) = forestYuleKernel hY t (⟨s, x⟩ : RootConfiguration ι d) := by
    intro x
    change (P.map Zs).map (fun z => (if (true : Bool) then forestPathOfFinset t s x z else 0)) = _
    rw [show (fun z : s → β => (if (true : Bool) then forestPathOfFinset t s x z else 0)) =
        (fun z : s → β => forestPathOfFinset t s x z) by funext z; simp]
    rw [map_codedSlice hF s, map_forestPathOfFinset hY t s x]
    rfl
  have hmem : ∀ ω : Ω, Ws ω ∈ (({true} ×ˢ C) : Set (Bool × (s → EuclideanSpace ℝ (Fin d)))) ↔
      X₀ ω ∈ ((Sigma.mk s) '' C : Set (RootConfiguration ι d)) := by
    intro ω
    rw [Set.mem_prod, Set.mem_singleton_iff, member_sigma_mk_image_iff,
      rootInfo_fst_eq_true_iff]
  have hpathOn : ∀ ω : Ω,
      Ws ω ∈ (({true} ×ˢ C) : Set (Bool × (s → EuclideanSpace ℝ (Fin d)))) →
      g (Ws ω, Zs ω) = (fun r : Set.Iic t => ancestralForest X₀ L D W t (r : ℝ≥0) ω) := by
    intro ω hmemω
    have hb : (Ws ω).1 = true := by
      have := (Set.mem_prod.1 hmemω).1
      simpa using this
    have hfst : (X₀ ω).1 = s := (rootInfo_fst_eq_true_iff).1 hb
    have hgamma : g (Ws ω, Zs ω) = forestPathOfFinset t s (Ws ω).2 (Zs ω) := by
      simp [g, hb]
    rw [hgamma]
    have hpath := forestPath_eq_of_fst_eq hF t hfst
    rw [hpath]
    congr 1
  have hEvent : ∀ ω : Ω,
      (X₀ ω ∈ ((Sigma.mk s) '' C : Set (RootConfiguration ι d)) ∧
        (fun r : Set.Iic t => ancestralForest X₀ L D W t (r : ℝ≥0) ω) ∈ B) ↔
      (Ws ω ∈ (({true} ×ˢ C) : Set (Bool × (s → EuclideanSpace ℝ (Fin d)))) ∧
        g (Ws ω, Zs ω) ∈ B) := by
    intro ω
    rw [← hmem ω]
    constructor
    · rintro ⟨hprod, hY'⟩
      exact ⟨hprod, by rw [hpathOn ω hprod]; exact hY'⟩
    · rintro ⟨hprod, hgB⟩
      exact ⟨hprod, by rw [← hpathOn ω hprod]; exact hgB⟩
  have hset_event : {ω : Ω | X₀ ω ∈ ((Sigma.mk s) '' C : Set (RootConfiguration ι d)) ∧
        (fun r : Set.Iic t => ancestralForest X₀ L D W t (r : ℝ≥0) ω) ∈ B} =
      {ω : Ω | Ws ω ∈ (({true} ×ˢ C) : Set (Bool × (s → EuclideanSpace ℝ (Fin d)))) ∧
        g (Ws ω, Zs ω) ∈ B} := by
    ext ω
    exact hEvent ω
  rw [hset_event]
  let prodC : Set (Bool × (s → EuclideanSpace ℝ (Fin d))) := {true} ×ˢ C
  have hprodC : MeasurableSet prodC := MeasurableSet.prod (measurableSet_singleton true) hC
  have hpair : Measurable fun ω : Ω => (Ws ω, g (Ws ω, Zs ω)) :=
    hWs.prodMk (hg.comp (hWs.prodMk hZs))
  have hprob : P {ω : Ω | Ws ω ∈ prodC ∧ g (Ws ω, Zs ω) ∈ B} =
      (P.map (fun ω : Ω => (Ws ω, g (Ws ω, Zs ω)))) (prodC ×ˢ B) := by
    rw [Measure.map_apply hpair (hprodC.prod hB)]
    rfl
  rw [hprob, hcondLaw, Measure.compProd_apply_prod hprodC hB,
    Measure.compProd_apply_prod (measurableSet_rootConfiguration_fiber s hC) hB]
  rw [setLIntegral_map hprodC (K.measurable_coe hB) hWs,
    setLIntegral_map (measurableSet_rootConfiguration_fiber s hC)
      ((forestYuleKernel hY t).measurable_coe hB) hF.measurable_roots]
  have hpre : Ws ⁻¹' prodC =
      X₀ ⁻¹' ((Sigma.mk s) '' C : Set (RootConfiguration ι d)) := by
    ext ω
    exact hmem ω
  rw [← hpre]
  refine setLIntegral_congr_fun (hWs hprodC) ?_
  intro ω hω
  dsimp only
  have hb : (Ws ω).1 = true := by
    have := (Set.mem_prod.1 hω).1
    simpa using this
  have hfst : (X₀ ω).1 = s := (rootInfo_fst_eq_true_iff).1 hb
  have hWs_eq : Ws ω = (true, (Ws ω).2) := Prod.ext hb rfl
  have hXσ : X₀ ω = (⟨s, (Ws ω).2⟩ : RootConfiguration ι d) :=
    (sigma_mk_rootInfo_snd_eq_of_fst_eq hfst).symm
  rw [hWs_eq, hXσ, hK_true (Ws ω).2]

private lemma measurable_sigma_mk {ι : Type*} {d : ℕ} (s : Finset ι) :
    Measurable (fun x : s → EuclideanSpace ℝ (Fin d) => (⟨s, x⟩ : RootConfiguration ι d)) := by
  rw [measurable_iff_le_map]
  exact iInf_le _ s

private lemma hasCondDistrib_ancestralForest_forestYuleKernel {Ω ι : Type*} [Countable ι]
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d}
    {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) (t : ℝ≥0)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {e : List Bool → Ω' → ℝ} {W' : List Bool → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : IsBrownianYule e W' P') :
    HasCondDistrib (fun ω (s : Set.Iic t) => ancestralForest X₀ L D W t s ω) X₀
      (forestYuleKernel hY t) P := by
  classical
  let Yt := Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))
  let κ : Kernel (RootConfiguration ι d) Yt := forestYuleKernel hY t
  let Y_eq : Ω → Yt := fun ω r => ancestralForest X₀ L D W t (r : ℝ≥0) ω
  have hYmeas : Measurable Y_eq := by
    refine measurable_pi_iff.2 fun r => ?_
    exact PopulationChecks.measurable_ancestralForest hF t (r : ℝ≥0)
  have hpairmeas : Measurable fun ω : Ω => (X₀ ω, Y_eq ω) :=
    hF.measurable_roots.prodMk hYmeas
  refine ⟨hpairmeas.aemeasurable, ?_⟩
  refine Measure.ext_prod ?_
  intro A B hA hB
  have hLHS_map : (P.map (fun ω : Ω => (X₀ ω, Y_eq ω))) (A ×ˢ B) =
      P {ω : Ω | X₀ ω ∈ A ∧ Y_eq ω ∈ B} := by
    rw [Measure.map_apply hpairmeas (hA.prod hB)]
    rfl
  have hE_union : {ω : Ω | X₀ ω ∈ A ∧ Y_eq ω ∈ B} =
      ⋃ s : Finset ι,
        {ω : Ω | X₀ ω ∈ A ∩ {c : RootConfiguration ι d | c.1 = s} ∧ Y_eq ω ∈ B} := by
    ext ω
    constructor
    · rintro ⟨hAω, hBω⟩
      exact Set.mem_iUnion.2 ⟨(X₀ ω).1, ⟨⟨hAω, rfl⟩, hBω⟩⟩
    · intro hmem
      rcases Set.mem_iUnion.1 hmem with ⟨s, ⟨⟨hAω, -⟩, hBω⟩⟩
      exact ⟨hAω, hBω⟩
  have hE_meas : ∀ s : Finset ι,
      MeasurableSet {ω : Ω | X₀ ω ∈ A ∩ {c : RootConfiguration ι d | c.1 = s} ∧ Y_eq ω ∈ B} := by
    intro s
    have hset : MeasurableSet ((A ∩ {c : RootConfiguration ι d | c.1 = s}) ×ˢ B) :=
      (hA.inter (measurableSet_rootConfiguration_fst_eq s)).prod hB
    have h := hpairmeas hset
    convert h using 1
    ext ω
    simp
  have hE_disj : Pairwise (fun s t : Finset ι =>
      Disjoint {ω : Ω | X₀ ω ∈ A ∩ {c : RootConfiguration ι d | c.1 = s} ∧ Y_eq ω ∈ B}
        {ω : Ω | X₀ ω ∈ A ∩ {c : RootConfiguration ι d | c.1 = t} ∧ Y_eq ω ∈ B}) := by
    intro s t hst
    rw [Set.disjoint_left]
    intro ω hωs hωt
    exact hst (hωs.1.2.symm.trans hωt.1.2)
  have hterm : ∀ s : Finset ι,
      P {ω : Ω | X₀ ω ∈ A ∩ {c : RootConfiguration ι d | c.1 = s} ∧ Y_eq ω ∈ B} =
        ((P.map X₀) ⊗ₘ κ) ((A ∩ {c : RootConfiguration ι d | c.1 = s}) ×ˢ B) := by
    intro s
    have hCs : MeasurableSet
        ((fun x : s → EuclideanSpace ℝ (Fin d) => (⟨s, x⟩ : RootConfiguration ι d)) ⁻¹' A) :=
      (measurable_sigma_mk (d := d) s) hA
    have hAeq : A ∩ {c : RootConfiguration ι d | c.1 = s} =
        ((fun x : s → EuclideanSpace ℝ (Fin d) => (⟨s, x⟩ : RootConfiguration ι d)) ''
          ((fun x : s → EuclideanSpace ℝ (Fin d) => (⟨s, x⟩ : RootConfiguration ι d)) ⁻¹' A) :
            Set (RootConfiguration ι d)) := by
      rw [Set.image_preimage_eq_inter_range]
      exact congrArg (A ∩ ·) (Set.range_sigmaMk s).symm
    rw [hAeq]
    exact forestFiber_law hF t hY s hCs hB
  have hA_union : A = ⋃ s : Finset ι, A ∩ {c : RootConfiguration ι d | c.1 = s} := by
    ext c
    constructor
    · intro hc
      exact Set.mem_iUnion.2 ⟨c.1, ⟨hc, rfl⟩⟩
    · intro hmem
      rcases Set.mem_iUnion.1 hmem with ⟨s, ⟨hc, -⟩⟩
      exact hc
  have hA_meas : ∀ s : Finset ι,
      MeasurableSet (A ∩ {c : RootConfiguration ι d | c.1 = s}) :=
    fun s => hA.inter (measurableSet_rootConfiguration_fst_eq s)
  have hA_disj : Pairwise (fun s t : Finset ι =>
      Disjoint (A ∩ {c : RootConfiguration ι d | c.1 = s})
        (A ∩ {c : RootConfiguration ι d | c.1 = t})) := by
    intro s t hst
    rw [Set.disjoint_left]
    intro c hcs hct
    exact hst (hcs.2.symm.trans hct.2)
  have hRHS : ((P.map X₀) ⊗ₘ κ) (A ×ˢ B) =
      ∑' s : Finset ι, ((P.map X₀) ⊗ₘ κ) ((A ∩ {c : RootConfiguration ι d | c.1 = s}) ×ˢ B) := by
    rw [Measure.compProd_apply_prod hA hB]
    simp_rw [Measure.compProd_apply_prod (hA_meas _) hB]
    rw [← lintegral_iUnion hA_meas hA_disj (fun c => κ c B)]
    rw [← hA_union]
  calc
    (P.map (fun ω : Ω => (X₀ ω, Y_eq ω))) (A ×ˢ B)
        = P {ω : Ω | X₀ ω ∈ A ∧ Y_eq ω ∈ B} := hLHS_map
    _ = ∑' s : Finset ι,
          P {ω : Ω | X₀ ω ∈ A ∩ {c : RootConfiguration ι d | c.1 = s} ∧ Y_eq ω ∈ B} := by
          rw [hE_union, measure_iUnion hE_disj hE_meas]
    _ = ∑' s : Finset ι,
          ((P.map X₀) ⊗ₘ κ) ((A ∩ {c : RootConfiguration ι d | c.1 = s}) ×ˢ B) :=
          tsum_congr hterm
    _ = ((P.map X₀) ⊗ₘ κ) (A ×ˢ B) := hRHS.symm

/-- [kallenberg2021], Corollary 13.17 (iii): for a random finite initial population and a fixed
time `t`, the kernel sending an initial configuration to the law of the sum of independent
thinned Brownian Yule trees is the conditional law of the ancestral forest given the initial
configuration, and the law of the ancestral forest is the corresponding mixture. -/
theorem hasCondDistrib_ancestralForest_thinnedYuleLaw {Ω ι : Type*} [Countable ι]
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {X₀ : Ω → RootConfiguration ι d}
    {L : ι → List Bool → Ω → ℝ} {D : ι → List Bool → Ω → Bool}
    {W : ι → List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hF : IsBrownianForest X₀ L D W P) (t : ℝ≥0)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {e : List Bool → Ω' → ℝ} {W' : List Bool → ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)}
    (hY : IsBrownianYule e W' P') :
    ∃ κ : Kernel (RootConfiguration ι d) (Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))),
      (∀ c, κ c = (Measure.pi fun i : c.1 ↦ thinnedYuleLaw t e W' P' (c.2 i)).map fun η ↦ ∑ i, η i) ∧
      HasCondDistrib (fun ω (s : Set.Iic t) ↦ ancestralForest X₀ L D W t s ω) X₀ κ P ∧
      HasLaw (fun ω (s : Set.Iic t) ↦ ancestralForest X₀ L D W t s ω) ((P.map X₀).bind κ) P := by
  classical
  let κ : Kernel (RootConfiguration ι d) (Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))) :=
    forestYuleKernel hY t
  refine ⟨κ, ?_, ?_, ?_⟩
  · intro c
    rfl
  · exact hasCondDistrib_ancestralForest_forestYuleKernel hF t hY
  · have hcond := hasCondDistrib_ancestralForest_forestYuleKernel hF t hY
    have hsnd_law : HasLaw (Prod.snd : RootConfiguration ι d ×
        (Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))) →
        (Set.Iic t → Measure (EuclideanSpace ℝ (Fin d))))
        (((P.map X₀) ⊗ₘ κ).snd) ((P.map X₀) ⊗ₘ κ) := by
      simpa [Measure.snd] using
        (hasLaw_map (P := (P.map X₀) ⊗ₘ κ) measurable_snd.aemeasurable)
    have hcomp := hsnd_law.comp hcond
    have hfun : (Prod.snd ∘ fun ω : Ω => (X₀ ω,
        fun (s : Set.Iic t) => ancestralForest X₀ L D W t s ω)) =
        (fun (ω : Ω) (s : Set.Iic t) => ancestralForest X₀ L D W t s ω) := rfl
    rw [hfun] at hcomp
    rw [Measure.snd_compProd] at hcomp
    exact hcomp

end Kallenberg.Internal.ParticleSystems
