/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Independence.InfinitePi
import Kallenberg.Internal.InfinitelyDivisible.LevyIto
import Kallenberg.Internal.Brownian.GaussianIndependentIncrements
import Kallenberg.Internal.Brownian.StrongMarkov
import Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
import Kallenberg.Internal.JumpProcess.GenealogyLaw
import Mathlib.Probability.Distributions.Exponential

/-! # Auxiliary results: Continuous independent driving motions

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BrownianBranching`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.ParticleSystems

/-! ### Brownian motion on the path space -/

private theorem measure_eq_of_eval_eq {d : ℕ} {ν₁ ν₂ : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (h : ν₁.map (fun w (r : ℝ≥0) ↦ w r) = ν₂.map (fun w r ↦ w r)) : ν₁ = ν₂ := by
  let e : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
    fun w r ↦ w r
  have he : Measurable e :=
    measurable_pi_iff.2 fun r ↦ ContinuousMap.measurable_eval r
  have hcomap : MeasurableSpace.comap e inferInstance =
      (inferInstance : MeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin d))) := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  refine Measure.ext fun S hS ↦ ?_
  have hS' : MeasurableSet[MeasurableSpace.comap e inferInstance] S := by rwa [hcomap]
  rw [MeasurableSpace.measurableSet_comap] at hS'
  obtain ⟨T, hT, rfl⟩ := hS'
  have hmap := congrArg (fun ν : Measure (ℝ≥0 → EuclideanSpace ℝ (Fin d)) ↦ ν T) h
  rw [Measure.map_apply he hT, Measure.map_apply he hT] at hmap
  exact hmap

private theorem isBrownianVec_map_path {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hBm : ∀ t, Measurable (B t))
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) (hB : IsBrownianVec B P) :
    IsBrownianVec (fun r (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ w r)
      (P.map (fun ω ↦ ⟨fun r ↦ B r ω, hBc ω⟩)) := by
  classical
  let f : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
    fun ω ↦ ⟨fun r ↦ B r ω, hBc ω⟩
  have hf : Measurable f := ContinuousMap.measurable_iff_eval.2 hBm
  let X₂ : Fin d → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → (ℝ≥0 → ℝ) :=
    fun i w r ↦ w r i
  have hX₂m : ∀ i, Measurable (X₂ i) := fun i ↦ by
    rw [measurable_pi_iff]
    intro r
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (ContinuousMap.measurable_eval r)
  let X₁ : Fin d → Ω → (ℝ≥0 → ℝ) := fun i ω r ↦ B r ω i
  have hX₁m : ∀ i, Measurable (X₁ i) := fun i ↦ by
    rw [measurable_pi_iff]
    intro r
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hBm r)
  refine ⟨fun i ↦ ?_, ?_⟩
  · refine { toIsPreBrownianReal := ⟨fun (S : Finset ℝ≥0) ↦ ?_⟩, cont := ?_ }
    · let g : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) → (S → ℝ) :=
        fun w ↦ S.restrict (fun r ↦ w r i)
      have hg : Measurable g := by
        rw [measurable_pi_iff]
        intro j
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
          (ContinuousMap.measurable_eval (j : ℝ≥0))
      have hcomp : HasLaw (g ∘ f) (projectiveFamily S) P := by
        simpa [g, f, Function.comp_def, X₁] using (hB.isBrownianReal i).hasLaw S
      refine ⟨hg.aemeasurable, ?_⟩
      rw [Measure.map_map hg hf]
      exact hcomp.map_eq
    · filter_upwards with w
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp w.continuous
  · have hX₂aemeas : ∀ i, AEMeasurable (X₂ i) (P.map f) := fun i ↦ (hX₂m i).aemeasurable
    rw [iIndepFun_iff_map_fun_eq_pi_map hX₂aemeas]
    have hEval : Measurable (fun (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (i : Fin d) (r : ℝ≥0) ↦ w r i) :=
      measurable_pi_iff.2 fun i ↦ hX₂m i
    have hmapL : (P.map f).map (fun w (i : Fin d) (r : ℝ≥0) ↦ w r i) =
        P.map (fun ω (i : Fin d) (r : ℝ≥0) ↦ B r ω i) := by
      rw [Measure.map_map hEval hf]
      rfl
    have hmapR : ∀ i : Fin d, (P.map f).map (X₂ i) = P.map (X₁ i) := fun i ↦ by
      rw [Measure.map_map (hX₂m i) hf]
      rfl
    rw [hmapL]
    simp_rw [hmapR]
    exact hB.iIndepFun.map_fun_eq_pi_map fun i ↦ (hX₁m i).aemeasurable

namespace MotionInputs

/-- There is a path-space Brownian law together with a realizing Brownian motion with continuous
paths. -/
theorem exists_brownLaw (d : ℕ) :
    ∃ (ν : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (B t)) ∧ (∀ ω, Continuous fun t ↦ B t ω) ∧
        IsBrownianVec B P ∧
        ν.map (fun w (r : ℝ≥0) ↦ w r) = P.map (fun ω (r : ℝ≥0) ↦ B r ω) ∧
        IsProbabilityMeasure ν ∧
        IsBrownianVec (fun r (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ w r) ν := by
  classical
  obtain ⟨Ω, mΩ, P, B, hP, hBm, -, hBc, hB⟩ :=
    Kallenberg.Internal.Brownian.exists_isBrownianVec_continuous d
  have hPprob : IsProbabilityMeasure P := hP
  let f : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := fun ω ↦ ⟨fun r ↦ B r ω, hBc ω⟩
  have hf : Measurable f := ContinuousMap.measurable_iff_eval.2 hBm
  have heval : Measurable (fun (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (r : ℝ≥0) ↦ w r) :=
    measurable_pi_iff.2 fun r ↦ ContinuousMap.measurable_eval r
  have hpath : (P.map f).map (fun w (r : ℝ≥0) ↦ w r) = P.map (fun ω (r : ℝ≥0) ↦ B r ω) := by
    rw [Measure.map_map heval hf]
    rfl
  have hprob : IsProbabilityMeasure (P.map f) := inferInstance
  have hbrown : IsBrownianVec (fun r (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ w r) (P.map f) :=
    isBrownianVec_map_path hBm hBc hB
  exact ⟨P.map f, Ω, mΩ, P, B, hP, hBm, hBc, hB, hpath, hprob, hbrown⟩

/-- The law on the space of continuous paths of a Brownian motion in `ℝᵈ` started at `0`. -/
noncomputable def β (d : ℕ) : Measure C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  Classical.choose (exists_brownLaw d)

/-- The path-space Brownian law `β d` is a probability measure, and its evaluation process is a
Brownian motion in `ℝᵈ`. -/
theorem brown (d : ℕ) :
    IsProbabilityMeasure (β d) ∧
      IsBrownianVec (fun r (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ w r) (β d) := by
  classical
  obtain ⟨Ω, mΩ, P, B, hP, hBm, hBc, hB, hpath, hprob, hbrown⟩ :=
    Classical.choose_spec (exists_brownLaw d)
  unfold β
  exact ⟨hprob, hbrown⟩

private theorem continuousMap_comap_eval {d : ℕ} :
    MeasurableSpace.comap (fun (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (r : ℝ≥0) ↦ w r)
      inferInstance = (inferInstance : MeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin d))) := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  simp_rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- The continuous path `r ↦ W u r ω` associated with a Brownian motion family. -/
noncomputable def pack (h : IsBrownianMotionFamily W P) (ω : Ω) (u : List Bool) :
    C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun r ↦ W u r ω, h.continuous u ω⟩

private theorem field_single (h : IsBrownianMotionFamily W P) (u : List Bool) :
    MeasurableSpace.comap (fun ω ↦ pack h ω u) inferInstance =
      MeasurableSpace.comap (fun ω (r : ℝ≥0) ↦ W u r ω) inferInstance := by
  rw [← continuousMap_comap_eval (d := d)]
  rw [MeasurableSpace.comap_comp]
  rfl

/-- The `σ`-algebra generated by a Brownian motion family on the path space agrees with the one
generated by all its evaluations. -/
theorem field (h : IsBrownianMotionFamily W P) :
    MeasurableSpace.comap (pack h) inferInstance =
      MeasurableSpace.comap (fun ω (u : List Bool) (r : ℝ≥0) ↦ W u r ω) inferInstance := by
  change MeasurableSpace.comap (pack h)
      (⨆ u : List Bool, (inferInstance : MeasurableSpace C(ℝ≥0, EuclideanSpace ℝ (Fin d))).comap
        (fun f : List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ f u)) =
    MeasurableSpace.comap (fun ω (u : List Bool) (r : ℝ≥0) ↦ W u r ω)
      (⨆ u : List Bool, (inferInstance : MeasurableSpace (ℝ≥0 → EuclideanSpace ℝ (Fin d))).comap
        (fun f : List Bool → ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ f u))
  rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]
  refine iSup_congr fun u ↦ ?_
  simpa only [Function.comp_def] using field_single h u

private theorem iIndepFun_of_comap_eq {ι α β Ω' : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace Ω'] {P' : Measure Ω'} {X : ι → Ω' → α} {Y : ι → Ω' → β}
    (h : ∀ i, MeasurableSpace.comap (X i) inferInstance = MeasurableSpace.comap (Y i) inferInstance)
    (hY : iIndepFun Y P') : iIndepFun X P' := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hY ⊢
  intro S sets hsets
  classical
  have hex : ∀ i, ∃ T : Set β, MeasurableSet T ∧ (i ∈ S → Y i ⁻¹' T = X i ⁻¹' sets i) := by
    intro i
    by_cases hi : i ∈ S
    · have hXpre : MeasurableSet[MeasurableSpace.comap (X i) inferInstance] (X i ⁻¹' sets i) := by
        rw [MeasurableSpace.measurableSet_comap]
        exact ⟨sets i, hsets i hi, rfl⟩
      rw [h i] at hXpre
      rw [MeasurableSpace.measurableSet_comap] at hXpre
      obtain ⟨T, hT, hTeq⟩ := hXpre
      exact ⟨T, hT, fun _ ↦ hTeq⟩
    · exact ⟨Set.univ, MeasurableSet.univ, fun h' ↦ absurd h' hi⟩
  choose T hTmeas hTeq using hex
  have h1 := hY S (sets := T) (fun i hi ↦ hTmeas i)
  have hpre : (⋂ i ∈ S, X i ⁻¹' sets i) = (⋂ i ∈ S, Y i ⁻¹' T i) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage]
    refine forall₂_congr fun i hi ↦ ?_
    exact (Set.ext_iff.mp (hTeq i hi) x).symm
  rw [hpre, h1]
  exact Finset.prod_congr rfl fun i hi ↦ by rw [hTeq i hi]

private theorem hasLaw_pack_coord (h : IsBrownianMotionFamily W P) (u : List Bool) :
    HasLaw (fun ω ↦ pack h ω u) (β d) P := by
  classical
  unfold β
  obtain ⟨Ω₀, mΩ₀, P₀, B₀, hP₀, hB₀m, hB₀c, hB₀, hpath, -, -⟩ :=
    Classical.choose_spec (exists_brownLaw d)
  have hP : IsProbabilityMeasure P := h.iIndepFun.isProbabilityMeasure
  have hpack_meas : Measurable (fun ω ↦ pack h ω u) :=
    ContinuousMap.measurable_iff_eval.2 fun r ↦ h.measurable u r
  have heval : Measurable (fun (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (r : ℝ≥0) ↦ w r) :=
    measurable_pi_iff.2 fun r ↦ ContinuousMap.measurable_eval r
  have hpath_eq : P.map (fun ω (r : ℝ≥0) ↦ W u r ω) = P₀.map (fun ω (r : ℝ≥0) ↦ B₀ r ω) :=
    Kallenberg.Internal.Brownian.map_path_eq_of_isBrownianVec hB₀m hB₀ (h.measurable u) (h.isBrownianVec u)
  refine ⟨hpack_meas.aemeasurable, ?_⟩
  refine measure_eq_of_eval_eq ?_
  have hL : (P.map (fun ω ↦ pack h ω u)).map (fun (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (r : ℝ≥0) ↦ w r) =
      P.map (fun ω (r : ℝ≥0) ↦ W u r ω) := by
    rw [Measure.map_map heval hpack_meas]
    rfl
  rw [hL, hpath_eq, hpath]

/-- The continuous-path process of a Brownian motion family has the product law given by `β`. -/
theorem law (h : IsBrownianMotionFamily W P) :
    HasLaw (pack h) (Measure.infinitePi (fun _ : List Bool ↦ β d)) P := by
  classical
  have hcoord : ∀ u : List Bool, HasLaw (fun ω ↦ pack h ω u) (β d) P :=
    fun u ↦ hasLaw_pack_coord h u
  have hind : iIndepFun (fun u ω ↦ pack h ω u) P :=
    iIndepFun_of_comap_eq (X := fun u ω ↦ pack h ω u)
      (Y := fun u ω (r : ℝ≥0) ↦ W u r ω) (fun u ↦ field_single h u) h.iIndepFun
  have hpack_meas : Measurable (fun ω (u : List Bool) ↦ pack h ω u) :=
    measurable_pi_iff.2 fun u ↦ ContinuousMap.measurable_iff_eval.2 fun r ↦ h.measurable u r
  exact hind.hasLaw_infinitePi hcoord hpack_meas.aemeasurable

/-- The splitting of an independent product over words into the root and the two child subtrees. -/
theorem cones {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] :
    let Q := Measure.infinitePi (fun _ : List Bool ↦ μ)
    Q.map (fun z ↦ (z [], (fun u ↦ z (false :: u)), (fun u ↦ z (true :: u)))) =
      μ.prod (Q.prod Q) := by
  classical
  let Q : Measure (List Bool → A) := Measure.infinitePi (fun _ : List Bool ↦ μ)
  change Q.map (fun z : List Bool → A ↦ (z [], (fun u ↦ z (false :: u)), fun u ↦ z (true :: u))) =
    μ.prod (Q.prod Q)
  have hX : iIndepFun (fun (u : List Bool) (z : List Bool → A) ↦ z u) Q := by
    simpa [Q] using
      (iIndepFun_infinitePi (P := fun _ : List Bool ↦ μ) (X := fun _ (a : A) ↦ a)
        (fun _ ↦ measurable_id))
  have hXm : ∀ u : List Bool, Measurable (fun z : List Bool → A ↦ z u) :=
    fun u ↦ measurable_pi_apply u
  let S₀ : Set (List Bool) := {[]}
  let SN : Set (List Bool) := {u | u ≠ []}
  let Sf : Set (List Bool) := {u | ∃ v, u = false :: v}
  let St : Set (List Bool) := {u | ∃ v, u = true :: v}
  have hdisj₀ : Disjoint S₀ SN := by
    rw [Set.disjoint_left]
    intro u hu₀ huN
    exact huN hu₀
  have hdisj_ft : Disjoint Sf St := by
    rw [Set.disjoint_left]
    rintro u ⟨v, rfl⟩ ⟨w, hw⟩
    simp at hw
  have h0 := hX.indepFun_set S₀ SN hdisj₀ hXm
  have hft := hX.indepFun_set Sf St hdisj_ft hXm
  let g0 : (S₀ → A) → A := fun f ↦ f ⟨[], rfl⟩
  have hg0 : Measurable g0 := measurable_pi_apply (X := fun _ : S₀ => A) ⟨[], by simp [S₀]⟩
  let gN : (SN → A) → ((List Bool → A) × (List Bool → A)) :=
    fun f ↦ (fun u ↦ f ⟨false :: u, by simp [SN]⟩, fun u ↦ f ⟨true :: u, by simp [SN]⟩)
  have hgN : Measurable gN :=
    Measurable.prodMk
      (measurable_pi_iff.2 fun u ↦ measurable_pi_apply (X := fun _ : SN => A) ⟨false :: u, by simp [SN]⟩)
      (measurable_pi_iff.2 fun u ↦ measurable_pi_apply (X := fun _ : SN => A) ⟨true :: u, by simp [SN]⟩)
  let gf : (Sf → A) → (List Bool → A) := fun f u ↦ f ⟨false :: u, by simp [Sf]⟩
  have hgf : Measurable gf :=
    measurable_pi_iff.2 fun u ↦ measurable_pi_apply (X := fun _ : Sf => A) ⟨false :: u, by simp [Sf]⟩
  let gt : (St → A) → (List Bool → A) := fun f u ↦ f ⟨true :: u, by simp [St]⟩
  have hgt : Measurable gt :=
    measurable_pi_iff.2 fun u ↦ measurable_pi_apply (X := fun _ : St => A) ⟨true :: u, by simp [St]⟩
  have hind0 : IndepFun (fun z : List Bool → A ↦ z [])
      (fun z ↦ ((fun u ↦ z (false :: u)), (fun u ↦ z (true :: u)))) Q := by
    have := h0.comp hg0 hgN
    simpa [g0, gN, Function.comp_def] using this
  have hindft : IndepFun (fun z : List Bool → A ↦ fun u ↦ z (false :: u))
      (fun z ↦ fun u ↦ z (true :: u)) Q := by
    have := hft.comp hgf hgt
    simpa [gf, gt, Function.comp_def] using this
  have m0 : Measurable (fun z : List Bool → A ↦ z []) := measurable_pi_apply []
  have mN : Measurable (fun z : List Bool → A ↦ ((fun u ↦ z (false :: u)), (fun u ↦ z (true :: u)))) :=
    Measurable.prodMk
      (measurable_pi_iff.2 fun u ↦ measurable_pi_apply (false :: u))
      (measurable_pi_iff.2 fun u ↦ measurable_pi_apply (true :: u))
  have mf : Measurable (fun z : List Bool → A ↦ fun u ↦ z (false :: u)) :=
    measurable_pi_iff.2 fun u ↦ measurable_pi_apply (false :: u)
  have mt : Measurable (fun z : List Bool → A ↦ fun u ↦ z (true :: u)) :=
    measurable_pi_iff.2 fun u ↦ measurable_pi_apply (true :: u)
  have hmap0 : Q.map (fun z : List Bool → A ↦ (z [], ((fun u ↦ z (false :: u)), (fun u ↦ z (true :: u))))) =
      (Q.map (fun z : List Bool → A ↦ z [])).prod
        (Q.map (fun z : List Bool → A ↦ ((fun u ↦ z (false :: u)), (fun u ↦ z (true :: u))))) :=
    (indepFun_iff_map_prod_eq_prod_map_map m0.aemeasurable mN.aemeasurable).1 hind0
  have hmapft : Q.map (fun z : List Bool → A ↦ ((fun u ↦ z (false :: u)), (fun u ↦ z (true :: u)))) =
      (Q.map (fun z : List Bool → A ↦ fun u ↦ z (false :: u))).prod
        (Q.map (fun z : List Bool → A ↦ fun u ↦ z (true :: u))) :=
    (indepFun_iff_map_prod_eq_prod_map_map mf.aemeasurable mt.aemeasurable).1 hindft
  have hnil : Q.map (fun z : List Bool → A ↦ z []) = μ := by
    simpa [Q] using Measure.infinitePi_map_eval (fun _ : List Bool ↦ μ) []
  have hfalse : Q.map (fun z : List Bool → A ↦ fun u ↦ z (false :: u)) = Q := by
    simpa [Q] using (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List Bool ↦ μ)
      (f := fun u : List Bool ↦ false :: u) (List.cons_injective (a := false)))
  have htrue : Q.map (fun z : List Bool → A ↦ fun u ↦ z (true :: u)) = Q := by
    simpa [Q] using (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List Bool ↦ μ)
      (f := fun u : List Bool ↦ true :: u) (List.cons_injective (a := true)))
  rw [hmap0, hmapft, hnil, hfalse, htrue]

private theorem comap_eval_comp {Ω' : Type*} [MeasurableSpace Ω']
    {f : Ω' → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} :
    MeasurableSpace.comap (fun ω (r : ℝ≥0) ↦ (f ω) r) inferInstance =
      MeasurableSpace.comap f inferInstance := by
  rw [← continuousMap_comap_eval (d := d)]
  rw [MeasurableSpace.comap_comp]
  rfl

private theorem indepFun_comp_measurePreserving {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {P' : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure P']
    {f : Ω' → Ω} (hf : MeasurePreserving f P' P) {X : Ω → α} {Y : Ω → β}
    (hX : Measurable X) (hY : Measurable Y) (h : IndepFun X Y P) :
    IndepFun (X ∘ f) (Y ∘ f) P' := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hX.comp hf.measurable).aemeasurable
    (hY.comp hf.measurable).aemeasurable]
  have hL : P'.map (fun ω ↦ ((X ∘ f) ω, (Y ∘ f) ω)) = P.map (fun p ↦ (X p, Y p)) := by
    change P'.map ((fun p ↦ (X p, Y p)) ∘ f) = P.map (fun p ↦ (X p, Y p))
    rw [← Measure.map_map (hX.prodMk hY) hf.measurable, hf.map_eq]
  have hR1 : P'.map (X ∘ f) = P.map X := by
    rw [← Measure.map_map hX hf.measurable, hf.map_eq]
  have hR2 : P'.map (Y ∘ f) = P.map Y := by
    rw [← Measure.map_map hY hf.measurable, hf.map_eq]
  rw [hL, hR1, hR2]
  exact h.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable

private theorem isBrownianMotionFamily_of_measurePreserving
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {f : Ω' → (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))}
    (hf : MeasurePreserving f P' (Measure.infinitePi (fun _ : List Bool ↦ β d))) :
    IsBrownianMotionFamily (fun u r ω ↦ (f ω u) r) P' := by
  classical
  have hβ : IsProbabilityMeasure (β d) := (brown d).1
  have hW_ind : iIndepFun (fun u (w : List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ w u)
      (Measure.infinitePi (fun _ : List Bool ↦ β d)) :=
    iIndepFun_infinitePi (P := fun _ : List Bool ↦ β d)
      (X := fun _ (c : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ c) (fun _ ↦ measurable_id)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u r
    exact (ContinuousMap.measurable_eval r).comp ((measurable_pi_apply u).comp hf.measurable)
  · intro u ω
    exact (f ω u).continuous
  · intro u
    have hfu : MeasurePreserving (fun ω ↦ f ω u) P' (β d) :=
      (measurePreserving_eval_infinitePi (fun _ : List Bool ↦ β d) u).comp hf
    have hWm : ∀ r, Measurable (fun (w : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ↦ w r) :=
      fun r ↦ ContinuousMap.measurable_eval r
    exact Kallenberg.Internal.BrownianCalculus.isBrownianVec_comp_measurePreserving hfu hWm (brown d).2
  · have hindC : iIndepFun (fun u (ω : Ω') ↦ f ω u) P' :=
      Kallenberg.Internal.InfinitelyDivisible.iIndepFun.comp_measurePreserving hf
        (fun u ↦ measurable_pi_apply u) hW_ind
    exact iIndepFun_of_comap_eq (X := fun u ω (r : ℝ≥0) ↦ (f ω u) r)
      (Y := fun u ω ↦ f ω u) (fun _ ↦ comap_eval_comp) hindC

local instance motioninputsIsProbabilityMeasureExpMeasureOne :
    IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure (by norm_num)

end MotionInputs

/-- The variables of a critical, unit rate Brownian branching tree exist, and those of a Brownian
Yule tree also. -/
theorem exists_isBrownianBranching_and_isBrownianYule (d : ℕ) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (L : List Bool → Ω → ℝ) (D : List Bool → Ω → Bool)
      (W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P ∧ IsBrownianBranching L D W P) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (e : List Bool → Ω → ℝ) (W : List Bool → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        IsProbabilityMeasure P ∧ IsBrownianYule e W P := by
  classical
  have hβ : IsProbabilityMeasure (MotionInputs.β d) := (MotionInputs.brown d).1
  let μW : Measure (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :=
    Measure.infinitePi (fun _ : List Bool ↦ MotionInputs.β d)
  have hμW : IsProbabilityMeasure μW := inferInstance
  let μL : Measure (List Bool → ℝ) := Measure.infinitePi (fun _ : List Bool ↦ expMeasure 2)
  have hμL : IsProbabilityMeasure μL := inferInstance
  let μD : Measure (List Bool → Bool) :=
    Measure.infinitePi (fun _ : List Bool ↦ Kallenberg.Internal.JumpProcess.fairCoin)
  have hμD : IsProbabilityMeasure μD := inferInstance
  let Ωc : Type :=
    ((List Bool → ℝ) × (List Bool → Bool)) × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
  let Pc : Measure Ωc := (μL.prod μD).prod μW
  have hPc : IsProbabilityMeasure Pc := inferInstance
  let Lc : List Bool → Ωc → ℝ := fun u ω ↦ ω.1.1 u
  let Dc : List Bool → Ωc → Bool := fun u ω ↦ ω.1.2 u
  let Wc : List Bool → ℝ≥0 → Ωc → EuclideanSpace ℝ (Fin d) := fun u r ω ↦ (ω.2 u) r
  have hLproj : MeasurePreserving (fun ω : Ωc ↦ ω.1.1) Pc μL :=
    (measurePreserving_fst (μ := μL) (ν := μD)).comp
      (measurePreserving_fst (μ := μL.prod μD) (ν := μW))
  have hDproj : MeasurePreserving (fun ω : Ωc ↦ ω.1.2) Pc μD :=
    (measurePreserving_snd (μ := μL) (ν := μD)).comp
      (measurePreserving_fst (μ := μL.prod μD) (ν := μW))
  have hLlaw : ∀ u : List Bool, HasLaw (Lc u) (expMeasure 2) Pc := by
    intro u
    have h := ((measurePreserving_eval_infinitePi (fun _ : List Bool ↦ expMeasure 2) u).comp hLproj).hasLaw
    simpa [Lc, Function.comp_def] using h
  have hDlaw : ∀ u : List Bool, HasLaw (Dc u) (Kallenberg.Internal.JumpProcess.fairCoin) Pc := by
    intro u
    have h := ((measurePreserving_eval_infinitePi (fun _ : List Bool ↦ Kallenberg.Internal.JumpProcess.fairCoin) u).comp hDproj).hasLaw
    simpa [Dc, Function.comp_def] using h
  have hsplit : ∀ u : List Bool, Pc {ω : Ωc | Dc u ω = true} = 1 / 2 := by
    intro u
    have hmeas : Measurable (Dc u) :=
      (measurable_pi_apply u).comp (measurable_snd.comp measurable_fst)
    have hpre : {ω : Ωc | Dc u ω = true} = Dc u ⁻¹' {true} := rfl
    rw [hpre, ← Measure.map_apply hmeas (measurableSet_singleton true), (hDlaw u).map_eq]
    simp [Kallenberg.Internal.JumpProcess.fairCoin]
  have hindL : iIndepFun Lc Pc := by
    have hind : iIndepFun (fun (u : List Bool) (l : List Bool → ℝ) ↦ l u) μL :=
      iIndepFun_infinitePi (P := fun _ : List Bool ↦ expMeasure 2)
        (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
    have h := Kallenberg.Internal.InfinitelyDivisible.iIndepFun.comp_measurePreserving hLproj
      (fun u ↦ measurable_pi_apply (X := fun _ : List Bool => ℝ) u) hind
    simpa [Lc, Function.comp_def] using h
  have hindD : iIndepFun Dc Pc := by
    have hind : iIndepFun (fun (u : List Bool) (b : List Bool → Bool) ↦ b u) μD :=
      iIndepFun_infinitePi (P := fun _ : List Bool ↦ Kallenberg.Internal.JumpProcess.fairCoin)
        (X := fun _ (x : Bool) ↦ x) (fun _ ↦ measurable_id)
    have h := Kallenberg.Internal.InfinitelyDivisible.iIndepFun.comp_measurePreserving hDproj
      (fun u ↦ measurable_pi_apply (X := fun _ : List Bool => Bool) u) hind
    simpa [Dc, Function.comp_def] using h
  have hindLD : IndepFun (fun ω : Ωc ↦ ω.1.1) (fun ω : Ωc ↦ ω.1.2) Pc := by
    have h := indepFun_prod (μ := μL) (ν := μD) (X := id) (Y := id) measurable_id measurable_id
    have h' := MotionInputs.indepFun_comp_measurePreserving
      (measurePreserving_fst (μ := μL.prod μD) (ν := μW))
      (X := fun p : (List Bool → ℝ) × (List Bool → Bool) ↦ p.1)
      (Y := fun p : (List Bool → ℝ) × (List Bool → Bool) ↦ p.2)
      measurable_fst measurable_snd h
    simpa [Function.comp_def] using h'
  have hcrit : IsCriticalSplitting Lc Dc Pc :=
    { measurable_life := fun u ↦ (measurable_pi_apply u).comp (measurable_fst.comp measurable_fst)
      measurable_split := fun u ↦ (measurable_pi_apply u).comp (measurable_snd.comp measurable_fst)
      hasLaw_life := hLlaw
      measure_split := hsplit
      iIndepFun_life := hindL
      iIndepFun_split := hindD
      indepFun := by simpa [Lc, Dc] using hindLD }
  have hfam : IsBrownianMotionFamily Wc Pc := by
    have hf : MeasurePreserving (fun ω : Ωc ↦ ω.2) Pc μW :=
      measurePreserving_snd (μ := μL.prod μD) (ν := μW)
    have h := MotionInputs.isBrownianMotionFamily_of_measurePreserving (d := d)
      (f := fun ω : Ωc ↦ ω.2) hf
    simpa [Wc] using h
  have hindW : IndepFun (fun ω : Ωc ↦ ((fun u ↦ Lc u ω), fun u ↦ Dc u ω))
      (fun ω (u : List Bool) (r : ℝ≥0) ↦ Wc u r ω) Pc := by
    have h := indepFun_prod (μ := μL.prod μD) (ν := μW) (X := id) (Y := id)
      measurable_id measurable_id
    have hevalFun : Measurable (fun (f : List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
        (u : List Bool) (r : ℝ≥0) ↦ (f u) r) :=
      measurable_pi_iff.2 fun u ↦ measurable_pi_iff.2 fun r ↦ (ContinuousMap.measurable_eval r).comp (measurable_pi_apply u)
    have h' := h.comp measurable_id hevalFun
    simpa [Lc, Dc, Wc, Function.comp_def] using h'
  have hbranch : IsBrownianBranching Lc Dc Wc Pc :=
    { isCriticalSplitting := hcrit
      isBrownianMotionFamily := hfam
      indepFun := hindW }
  -- Brownian Yule tree
  let μE : Measure (List Bool → ℝ) := Measure.infinitePi (fun _ : List Bool ↦ expMeasure 1)
  have hμE : IsProbabilityMeasure μE := inferInstance
  let Ωy : Type := (List Bool → ℝ) × (List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
  let Py : Measure Ωy := μE.prod μW
  have hPy : IsProbabilityMeasure Py := inferInstance
  let eY : List Bool → Ωy → ℝ := fun u ω ↦ ω.1 u
  let Wy : List Bool → ℝ≥0 → Ωy → EuclideanSpace ℝ (Fin d) := fun u r ω ↦ (ω.2 u) r
  have heproj : MeasurePreserving (fun ω : Ωy ↦ ω.1) Py μE :=
    measurePreserving_fst (μ := μE) (ν := μW)
  have helaw : ∀ u : List Bool, HasLaw (eY u) (expMeasure 1) Py := by
    intro u
    have h := ((measurePreserving_eval_infinitePi (fun _ : List Bool ↦ expMeasure 1) u).comp heproj).hasLaw
    simpa [eY, Function.comp_def] using h
  have hiclocks : iIndepFun eY Py := by
    have hind : iIndepFun (fun (u : List Bool) (l : List Bool → ℝ) ↦ l u) μE :=
      iIndepFun_infinitePi (P := fun _ : List Bool ↦ expMeasure 1)
        (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
    have h := Kallenberg.Internal.InfinitelyDivisible.iIndepFun.comp_measurePreserving heproj
      (fun u ↦ measurable_pi_apply (X := fun _ : List Bool => ℝ) u) hind
    simpa [eY, Function.comp_def] using h
  have hfamY : IsBrownianMotionFamily Wy Py := by
    have hf : MeasurePreserving (fun ω : Ωy ↦ ω.2) Py μW :=
      measurePreserving_snd (μ := μE) (ν := μW)
    have h := MotionInputs.isBrownianMotionFamily_of_measurePreserving (d := d)
      (f := fun ω : Ωy ↦ ω.2) hf
    simpa [Wy] using h
  have hindY : IndepFun (fun ω u ↦ eY u ω) (fun ω (u : List Bool) (r : ℝ≥0) ↦ Wy u r ω) Py := by
    have h := indepFun_prod (μ := μE) (ν := μW) (X := id) (Y := id) measurable_id measurable_id
    have hevalFun : Measurable (fun (f : List Bool → C(ℝ≥0, EuclideanSpace ℝ (Fin d)))
        (u : List Bool) (r : ℝ≥0) ↦ (f u) r) :=
      measurable_pi_iff.2 fun u ↦ measurable_pi_iff.2 fun r ↦ (ContinuousMap.measurable_eval r).comp (measurable_pi_apply u)
    have h' := h.comp measurable_id hevalFun
    simpa [eY, Wy, Function.comp_def] using h'
  have hyule : IsBrownianYule eY Wy Py :=
    { measurable_clock := fun u ↦ (measurable_pi_apply u).comp measurable_fst
      hasLaw_clock := helaw
      iIndepFun_clock := hiclocks
      isBrownianMotionFamily := hfamY
      indepFun := hindY }
  exact ⟨⟨Ωc, inferInstance, Pc, Lc, Dc, Wc, hPc, hbranch⟩,
    ⟨Ωy, inferInstance, Py, eY, Wy, hPy, hyule⟩⟩

end Kallenberg.Internal.ParticleSystems
