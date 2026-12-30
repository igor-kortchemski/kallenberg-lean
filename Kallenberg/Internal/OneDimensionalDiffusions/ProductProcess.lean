/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.IndependentPast
public import Kallenberg.Internal.OneDimensionalDiffusions.ProductOperators
-- `import all` for the private `toOnePoint_prodMk_mul`
import all Kallenberg.Internal.OneDimensionalDiffusions.ProductOperators
import Kallenberg.Feller.Compactification
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Auxiliary results: Joined filtrations and killing

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Products`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.OneDimensionalDiffusions

namespace ProductProcess

section PairSplit

variable {S S' : Type*}

/-- The map splitting a pair in the collapsed compactification to the product of the two
compactifications, sending the collapsed point to the pair of cemetery points. -/
private def pairSplit (z : OnePoint (S × S')) : OnePoint S × OnePoint S' :=
  z.elim (OnePoint.infty, OnePoint.infty) fun p ↦
    ((p.1 : OnePoint S), (p.2 : OnePoint S'))

/-- The collapsed pair map is a right inverse of `pairSplit`. -/
private lemma prodMk_pairSplit (z : OnePoint (S × S')) :
    (pairSplit z).1.prodMk (pairSplit z).2 = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe p => rfl

end PairSplit

section Measurability

/-- The image in the one-point compactification of a closed subset is measurable. -/
private lemma measurableSet_image_coe_of_isClosed {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
    {C : Set S} (hC : IsClosed C) :
    MeasurableSet ((↑) '' C : Set (OnePoint S)) := by
  let K : CompactExhaustion S := CompactExhaustion.choice S
  have himage : ((↑) '' C : Set (OnePoint S)) =
      ⋃ n, ((↑) '' (C ∩ K n) : Set (OnePoint S)) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n, hxn⟩ := K.exists_mem x
      exact Set.mem_iUnion.2 ⟨n, x, ⟨hx, hxn⟩, rfl⟩
    · intro hz
      obtain ⟨n, x, ⟨hx, -⟩, rfl⟩ := Set.mem_iUnion.1 hz
      exact ⟨x, hx, rfl⟩
  rw [himage]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hclosed : IsClosed ((↑) '' (C ∩ K n) : Set (OnePoint S)) := by
    refine OnePoint.isClosed_image_coe.mpr ⟨hC.inter (K.isCompact n).isClosed, ?_⟩
    exact (K.isCompact n).of_isClosed_subset (hC.inter (K.isCompact n).isClosed) Set.inter_subset_right
  exact hclosed.measurableSet

variable {S S' : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [TopologicalSpace S'] [LocallyCompactSpace S'] [SecondCountableTopology S'] [T2Space S']
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
  [MeasurableSpace (OnePoint S')] [BorelSpace (OnePoint S')]
  [MeasurableSpace (OnePoint (S × S'))] [BorelSpace (OnePoint (S × S'))]

local instance productProcessSecondCountableOnePointS : SecondCountableTopology (OnePoint S) :=
  Kallenberg.Internal.Measure.secondCountableTopology_onePoint S

local instance productProcessSecondCountableOnePointS' : SecondCountableTopology (OnePoint S') :=
  Kallenberg.Internal.Measure.secondCountableTopology_onePoint S'

/-- The split map is measurable between the Borel spaces. -/
private lemma measurable_pairSplit : Measurable (pairSplit (S := S) (S' := S')) := by
  have hb : (inferInstance : MeasurableSpace (OnePoint S × OnePoint S')) =
      MeasurableSpace.generateFrom {F : Set (OnePoint S × OnePoint S') | IsClosed F} :=
    BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed
  have h : @Measurable (OnePoint (S × S')) (OnePoint S × OnePoint S')
      (inferInstance : MeasurableSpace (OnePoint (S × S')))
      (MeasurableSpace.generateFrom {F : Set (OnePoint S × OnePoint S') | IsClosed F})
      pairSplit := by
    refine measurable_generateFrom ?_
    intro F hF
    have hcont : Continuous (fun p : S × S' ↦ ((p.1 : OnePoint S), (p.2 : OnePoint S'))) :=
      (OnePoint.continuous_coe.comp continuous_fst).prodMk
        (OnePoint.continuous_coe.comp continuous_snd)
    let Ffin : Set (S × S') := {p | ((p.1 : OnePoint S), (p.2 : OnePoint S')) ∈ F}
    have hFfin : IsClosed Ffin := hF.preimage hcont
    by_cases hinf : (OnePoint.infty, OnePoint.infty) ∈ F
    · have hpre : pairSplit (S := S) ⁻¹' F = ((↑) '' Ffinᶜ : Set (OnePoint (S × S')))ᶜ := by
        ext z
        induction z using OnePoint.rec with
        | infty => simp [pairSplit, hinf]
        | coe p => simp [pairSplit, Ffin]
      rw [hpre]
      exact (OnePoint.isOpen_image_coe.mpr hFfin.isOpen_compl).measurableSet.compl
    · have hpre : pairSplit (S := S) ⁻¹' F = ((↑) '' Ffin : Set (OnePoint (S × S'))) := by
        ext z
        induction z using OnePoint.rec with
        | infty => simp [pairSplit, hinf]
        | coe p => simp [pairSplit, Ffin]
      rw [hpre]
      exact measurableSet_image_coe_of_isClosed hFfin
  rw [← hb] at h
  exact h

end Measurability

section Eval

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

/-- Evaluation at a point of the product as a continuous linear form on `C₀(S × S', ℝ)`. -/
private noncomputable def evalZeroAtInfty (p : S × S') : C₀(S × S', ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ g p
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun g ↦ by
      simpa using Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty g p

end Eval

section Integrability

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']
  [MeasurableSpace (OnePoint (S × S'))] [BorelSpace (OnePoint (S × S'))]

/-- Integrability of a bounded continuous function on the compactified product under a
probability measure. -/
private lemma integrable_zeroAtInfty_of_isProbabilityMeasure
    {ν : Measure (OnePoint (S × S'))} [IsProbabilityMeasure ν]
    (f : C₀(OnePoint (S × S'), ℝ)) :
    Integrable (fun y : OnePoint (S × S') ↦ f y) ν := by
  refine Integrable.mono' (integrable_const ‖f‖) ?_ ?_
  · exact f.continuous.aestronglyMeasurable
  · filter_upwards with y
    simpa using Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty f y

end Integrability

section TransitionPushforward

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {W : ℝ≥0 → Ω → A} {Z : ℝ≥0 → Ω → B}
  {f : A → B}

/-- Pushing transition kernels forward along a measurable map gives transition kernels for the
composed process. -/
private lemma hasTransitionKernels_of_map
    (hf : Measurable f) (hZ : ∀ t ω, Z t ω = f (W t ω))
    {k : ℝ≥0 → ℝ≥0 → Kernel A A} {k' : ℝ≥0 → ℝ≥0 → Kernel B B}
    (hk : HasTransitionKernels W F k P)
    (hk' : ∀ s t, s ≤ t → ∀ a : A, k' s t (f a) = (k s t a).map f)
    (hk'markov : ∀ s t, s ≤ t → IsMarkovKernel (k' s t)) :
    HasTransitionKernels Z F k' P := by
  refine ⟨?_, hk'markov, ?_⟩
  · intro t
    have hcomp : Measurable[F t] (f ∘ W t) := hf.comp (hk.adapted t)
    have hZfun : Z t = f ∘ W t := by
      funext ω
      exact hZ t ω
    rw [hZfun]
    exact hcomp
  · intro s t hst E hE
    have hpre : MeasurableSet (f ⁻¹' E) := hf hE
    have hcond := hk.condProb hst hpre
    have hpre_eq : Z t ⁻¹' E = W t ⁻¹' (f ⁻¹' E) := by
      ext ω
      simp [hZ t ω]
    rw [hpre_eq]
    refine hcond.trans ?_
    filter_upwards with ω
    rw [hZ s ω, hk' s t hst (W s ω)]
    simp only [Measure.real_def, Measure.map_apply hf hE]

end TransitionPushforward

section KernelConstruction

variable {S S' : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [TopologicalSpace S'] [LocallyCompactSpace S'] [SecondCountableTopology S'] [T2Space S']
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
  [MeasurableSpace (OnePoint S')] [BorelSpace (OnePoint S')]
  [MeasurableSpace (OnePoint (S × S'))] [BorelSpace (OnePoint (S × S'))]

local instance productProcessSecondCountableOnePointSK : SecondCountableTopology (OnePoint S) :=
  Kallenberg.Internal.Measure.secondCountableTopology_onePoint S

local instance productProcessSecondCountableOnePointSK' : SecondCountableTopology (OnePoint S') :=
  Kallenberg.Internal.Measure.secondCountableTopology_onePoint S'

omit [SecondCountableTopology S] in
/-- The map `(x, y) ↦ x.prodMk y` is measurable. -/
private lemma measurable_prodMk_pair :
    Measurable (fun q : OnePoint S × OnePoint S' ↦ q.1.prodMk q.2) :=
  CemeteryPair.continuousPair.measurable

/-- The candidate product kernel on the collapsed compactification, obtained by pushing the
parallel product of the two Feller kernels through the collapsing map. -/
private noncomputable def prodKernel
    (μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S))
    (μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')) (t : ℝ≥0) :
    Kernel (OnePoint (S × S')) (OnePoint (S × S')) :=
  Kernel.comap
    (Kernel.map (μ₁ t ∥ₖ μ₂ t) (fun q : OnePoint S × OnePoint S' ↦ q.1.prodMk q.2))
    (pairSplit (S := S) (S' := S')) measurable_pairSplit

/-- Evaluation of the candidate product kernel. -/
private lemma prodKernel_apply
    (μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S))
    (μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')) (t : ℝ≥0) (z : OnePoint (S × S')) :
    prodKernel μ₁ μ₂ t z =
      ((μ₁ t ∥ₖ μ₂ t) (pairSplit z)).map
        (fun q : OnePoint S × OnePoint S' ↦ q.1.prodMk q.2) := by
  simp only [prodKernel, Kernel.comap_apply, Kernel.map_apply _ measurable_prodMk_pair]

/-- The candidate product kernel is a Markov kernel when the two component kernels are. -/
private lemma isMarkovKernel_prodKernel
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (h₁ : ∀ t, IsMarkovKernel (μ₁ t)) (h₂ : ∀ t, IsMarkovKernel (μ₂ t)) (t : ℝ≥0) :
    IsMarkovKernel (prodKernel μ₁ μ₂ t) := by
  have : IsMarkovKernel (μ₁ t) := h₁ t
  have : IsMarkovKernel (μ₂ t) := h₂ t
  have : IsMarkovKernel (Kernel.map (μ₁ t ∥ₖ μ₂ t)
      (fun q : OnePoint S × OnePoint S' ↦ q.1.prodMk q.2)) :=
    Kernel.IsMarkovKernel.map _ measurable_prodMk_pair
  exact Kernel.IsMarkovKernel.comap _ measurable_pairSplit

/-- At the collapsed state, the candidate product kernel is Dirac at the collapsed state. -/
private lemma prodKernel_infty
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (h₁ : ∀ t, IsMarkovKernel (μ₁ t)) (h₂ : ∀ t, IsMarkovKernel (μ₂ t))
    (h₁_infty : ∀ t, μ₁ t OnePoint.infty = Measure.dirac OnePoint.infty)
    (h₂_infty : ∀ t, μ₂ t OnePoint.infty = Measure.dirac OnePoint.infty) (t : ℝ≥0) :
    prodKernel μ₁ μ₂ t OnePoint.infty = Measure.dirac OnePoint.infty := by
  have : IsMarkovKernel (μ₁ t) := h₁ t
  have : IsMarkovKernel (μ₂ t) := h₂ t
  rw [prodKernel_apply]
  have hpair : pairSplit (S := S) (S' := S') (OnePoint.infty : OnePoint (S × S')) =
      (OnePoint.infty, OnePoint.infty) := rfl
  rw [hpair, Kernel.parallelComp_apply, h₁_infty t, h₂_infty t, Measure.dirac_prod_dirac,
    Measure.map_dirac]
  rfl

omit [SecondCountableTopology S] in
/-- Pushing a product with Dirac mass at infinity on the left through the collapsing map gives
Dirac mass at infinity. -/
private lemma map_prod_dirac_left (ν : Measure (OnePoint S')) [IsProbabilityMeasure ν] :
    ((Measure.dirac (OnePoint.infty : OnePoint S)).prod ν).map
      (fun q : OnePoint S × OnePoint S' ↦ q.1.prodMk q.2) =
    Measure.dirac (OnePoint.infty : OnePoint (S × S')) := by
  rw [Measure.dirac_prod]
  have hmap : (ν.map (Prod.mk (OnePoint.infty : OnePoint S))).map
      (fun q : OnePoint S × OnePoint S' ↦ q.1.prodMk q.2) =
      ν.map ((fun q : OnePoint S × OnePoint S' ↦ q.1.prodMk q.2) ∘
        (Prod.mk (OnePoint.infty : OnePoint S))) :=
    Measure.map_map measurable_prodMk_pair (measurable_const.prodMk measurable_id)
  rw [hmap]
  have hconst : (fun q : OnePoint S × OnePoint S' ↦ q.1.prodMk q.2) ∘
      (Prod.mk (OnePoint.infty : OnePoint S)) = fun _ : OnePoint S' ↦ OnePoint.infty := by
    funext y
    induction y using OnePoint.rec with
    | infty => rfl
    | coe b => rfl
  rw [hconst, Measure.map_const]
  simp

/-- Pushing a product with Dirac mass at infinity on the right through the collapsing map gives
Dirac mass at infinity. -/
private lemma map_prod_dirac_right (ν : Measure (OnePoint S)) [IsProbabilityMeasure ν] :
    (ν.prod (Measure.dirac (OnePoint.infty : OnePoint S'))).map
      (fun q : OnePoint S × OnePoint S' ↦ q.1.prodMk q.2) =
    Measure.dirac (OnePoint.infty : OnePoint (S × S')) := by
  rw [Measure.prod_dirac]
  have hmap : (ν.map (fun x : OnePoint S ↦ (x, OnePoint.infty))).map
      (fun q : OnePoint S × OnePoint S' ↦ q.1.prodMk q.2) =
      ν.map ((fun q : OnePoint S × OnePoint S' ↦ q.1.prodMk q.2) ∘
        (fun x : OnePoint S ↦ (x, OnePoint.infty))) :=
    Measure.map_map measurable_prodMk_pair (measurable_id.prodMk measurable_const)
  rw [hmap]
  have hconst : (fun q : OnePoint S × OnePoint S' ↦ q.1.prodMk q.2) ∘
      (fun x : OnePoint S ↦ (x, OnePoint.infty)) = fun _ : OnePoint S ↦ OnePoint.infty := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a => rfl
  rw [hconst, Measure.map_const]
  simp

/-- At an ordinary input, the candidate product kernel is the parallel product of the component
kernels pushed through the collapsing map. -/
private lemma prodKernel_apply_coe
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (h₁ : ∀ t, IsMarkovKernel (μ₁ t)) (h₂ : ∀ t, IsMarkovKernel (μ₂ t))
    (t : ℝ≥0) (a : S) (b : S') :
    prodKernel μ₁ μ₂ t (((a, b) : S × S') : OnePoint (S × S')) =
      (((μ₁ t ∥ₖ μ₂ t) ((a : OnePoint S), (b : OnePoint S'))).map
        (fun q : OnePoint S × OnePoint S' ↦ q.1.prodMk q.2)) := by
  have : IsMarkovKernel (μ₁ t) := h₁ t
  have : IsMarkovKernel (μ₂ t) := h₂ t
  rw [prodKernel_apply]
  have hpair : pairSplit (S := S) (S' := S')
      (((a, b) : S × S') : OnePoint (S × S')) = ((a : OnePoint S), (b : OnePoint S')) := rfl
  rw [hpair, Kernel.parallelComp_apply]

/-- Pulling the candidate product kernel back along the collapsing map equals pushing the
parallel product through it. -/
private lemma prodKernel_apply_prodMk
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (h₁ : ∀ t, IsMarkovKernel (μ₁ t)) (h₂ : ∀ t, IsMarkovKernel (μ₂ t))
    (h₁_infty : ∀ t, μ₁ t OnePoint.infty = Measure.dirac OnePoint.infty)
    (h₂_infty : ∀ t, μ₂ t OnePoint.infty = Measure.dirac OnePoint.infty)
    (t : ℝ≥0) (q : OnePoint S × OnePoint S') :
    prodKernel μ₁ μ₂ t (q.1.prodMk q.2) =
      ((μ₁ t ∥ₖ μ₂ t) q).map (fun p : OnePoint S × OnePoint S' ↦ p.1.prodMk p.2) := by
  have : IsMarkovKernel (μ₁ t) := h₁ t
  have : IsMarkovKernel (μ₂ t) := h₂ t
  rcases q with ⟨x, y⟩
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty =>
      have hL : prodKernel μ₁ μ₂ t
          ((OnePoint.infty : OnePoint S).prodMk (OnePoint.infty : OnePoint S')) =
          Measure.dirac OnePoint.infty := by
        have h : (OnePoint.infty : OnePoint S).prodMk (OnePoint.infty : OnePoint S') =
            (OnePoint.infty : OnePoint (S × S')) := rfl
        rw [h]
        exact prodKernel_infty h₁ h₂ h₁_infty h₂_infty t
      have hR : ((μ₁ t ∥ₖ μ₂ t) (OnePoint.infty, OnePoint.infty)).map
          (fun p : OnePoint S × OnePoint S' ↦ p.1.prodMk p.2) =
          Measure.dirac OnePoint.infty := by
        rw [Kernel.parallelComp_apply, h₁_infty t, h₂_infty t,
          Measure.dirac_prod_dirac, Measure.map_dirac]
        rfl
      rw [hL, hR]
    | coe b =>
      have hL : prodKernel μ₁ μ₂ t
          ((OnePoint.infty : OnePoint S).prodMk (b : OnePoint S')) =
          Measure.dirac OnePoint.infty := by
        have h : (OnePoint.infty : OnePoint S).prodMk (b : OnePoint S') =
            (OnePoint.infty : OnePoint (S × S')) := rfl
        rw [h]
        exact prodKernel_infty h₁ h₂ h₁_infty h₂_infty t
      have hR : ((μ₁ t ∥ₖ μ₂ t) (OnePoint.infty, (b : OnePoint S'))).map
          (fun p : OnePoint S × OnePoint S' ↦ p.1.prodMk p.2) =
          Measure.dirac OnePoint.infty := by
        rw [Kernel.parallelComp_apply, h₁_infty t]
        exact map_prod_dirac_left (μ₂ t (b : OnePoint S'))
      rw [hL, hR]
  | coe a =>
    induction y using OnePoint.rec with
    | infty =>
      have hL : prodKernel μ₁ μ₂ t
          ((a : OnePoint S).prodMk (OnePoint.infty : OnePoint S')) =
          Measure.dirac OnePoint.infty := by
        have h : (a : OnePoint S).prodMk (OnePoint.infty : OnePoint S') =
            (OnePoint.infty : OnePoint (S × S')) := rfl
        rw [h]
        exact prodKernel_infty h₁ h₂ h₁_infty h₂_infty t
      have hR : ((μ₁ t ∥ₖ μ₂ t) ((a : OnePoint S), OnePoint.infty)).map
          (fun p : OnePoint S × OnePoint S' ↦ p.1.prodMk p.2) =
          Measure.dirac OnePoint.infty := by
        rw [Kernel.parallelComp_apply, h₂_infty t]
        exact map_prod_dirac_right (μ₁ t (a : OnePoint S))
      rw [hL, hR]
    | coe b =>
      rw [prodKernel_apply]
      have hpair : pairSplit (S := S) (S' := S')
          ((a : OnePoint S).prodMk (b : OnePoint S')) =
          ((a : OnePoint S), (b : OnePoint S')) := rfl
      rw [hpair]

omit [SecondCountableTopology S] [MeasurableSpace (OnePoint (S × S'))] [BorelSpace (OnePoint (S × S'))] in
/-- The integrand `q ↦ g (q.1.prodMk q.2)` is integrable for any finite measure. -/
private lemma integrable_toOnePoint_prodMk
    (ν : Measure (OnePoint S × OnePoint S')) [IsFiniteMeasure ν] (g : C₀(S × S', ℝ)) :
    Integrable (fun q : OnePoint S × OnePoint S' ↦ g.toOnePoint (q.1.prodMk q.2)) ν := by
  refine Integrable.mono' (integrable_const ‖g‖) ?_ ?_
  · exact (g.toOnePoint.continuous.comp CemeteryPair.continuousPair).aestronglyMeasurable
  · filter_upwards with q
    rw [Real.norm_eq_abs]
    exact Kallenberg.Internal.Feller.abs_toOnePoint_le g (q.1.prodMk q.2)

omit [SecondCountableTopology S] in
/-- Integration of `g (q.1.prodMk q.2)` against a probability measure on the product of the
compactifications, as a continuous linear form on `C₀(S × S', ℝ)`. -/
private noncomputable def integralZeroAtInftyCLM
    (ν : Measure (OnePoint S × OnePoint S')) [IsProbabilityMeasure ν] :
    C₀(S × S', ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ q : OnePoint S × OnePoint S', g.toOnePoint (q.1.prodMk q.2) ∂ν
      map_add' := by
        intro g₁ g₂
        have h₁ : Integrable (fun q : OnePoint S × OnePoint S' ↦
            g₁.toOnePoint (q.1.prodMk q.2)) ν := integrable_toOnePoint_prodMk ν g₁
        have h₂ : Integrable (fun q : OnePoint S × OnePoint S' ↦
            g₂.toOnePoint (q.1.prodMk q.2)) ν := integrable_toOnePoint_prodMk ν g₂
        have hfun : (fun q : OnePoint S × OnePoint S' ↦
            (g₁ + g₂).toOnePoint (q.1.prodMk q.2)) =
            (fun q ↦ g₁.toOnePoint (q.1.prodMk q.2) + g₂.toOnePoint (q.1.prodMk q.2)) := by
          funext q
          rw [ZeroAtInftyContinuousMap.toOnePoint_add]
          rfl
        rw [hfun]
        exact integral_add h₁ h₂
      map_smul' := by
        intro c g
        have hfun : (fun q : OnePoint S × OnePoint S' ↦
            (c • g).toOnePoint (q.1.prodMk q.2)) =
            (fun q ↦ c • g.toOnePoint (q.1.prodMk q.2)) := by
          funext q
          rw [ZeroAtInftyContinuousMap.toOnePoint_smul]
          rfl
        rw [hfun]
        exact integral_smul c (fun q : OnePoint S × OnePoint S' ↦ g.toOnePoint (q.1.prodMk q.2)) }
    1 (fun g ↦ by
      have hbound : ∀ᵐ q ∂ν, ‖g.toOnePoint (q.1.prodMk q.2)‖ ≤ ‖g‖ :=
        Eventually.of_forall fun q ↦ by
          rw [Real.norm_eq_abs]
          exact Kallenberg.Internal.Feller.abs_toOnePoint_le g (q.1.prodMk q.2)
      calc ‖∫ q : OnePoint S × OnePoint S', g.toOnePoint (q.1.prodMk q.2) ∂ν‖
          ≤ ‖g‖ * ν.real Set.univ := norm_integral_le_of_norm_le_const hbound
        _ = ‖g‖ := by simp
        _ = 1 * ‖g‖ := by ring)

/-- On ordinary states, the integral of the zero-extension of a test function against the
candidate product kernel is given by the product semigroup. -/
private lemma integral_eq_T_coe
    {T₁ : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {T₂ : ℝ≥0 → C₀(S', ℝ) →L[ℝ] C₀(S', ℝ)}
    {T : ℝ≥0 → C₀(S × S', ℝ) →L[ℝ] C₀(S × S', ℝ)}
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂)
    (hT : IsProductSemigroup T₁ T₂ T) (t : ℝ≥0) (p : S × S') (g : C₀(S × S', ℝ)) :
    ∫ y : OnePoint (S × S'), g.toOnePoint y ∂prodKernel μ₁ μ₂ t (p : OnePoint (S × S')) =
      T t g p := by
  have h₁ : ∀ s, IsMarkovKernel (μ₁ s) := fun s ↦ hμ₁.isTransitionSemigroup.isMarkovKernel s
  have h₂ : ∀ s, IsMarkovKernel (μ₂ s) := fun s ↦ hμ₂.isTransitionSemigroup.isMarkovKernel s
  have h₁t : IsMarkovKernel (μ₁ t) := h₁ t
  have h₂t : IsMarkovKernel (μ₂ t) := h₂ t
  have hpar : IsMarkovKernel (μ₁ t ∥ₖ μ₂ t) := inferInstance
  have hprob : IsProbabilityMeasure
      ((μ₁ t ∥ₖ μ₂ t) ((p.1 : OnePoint S), (p.2 : OnePoint S'))) := hpar.isProbabilityMeasure _
  let ν : Measure (OnePoint S × OnePoint S') :=
    (μ₁ t ∥ₖ μ₂ t) ((p.1 : OnePoint S), (p.2 : OnePoint S'))
  let φ₁ : C₀(S × S', ℝ) →L[ℝ] ℝ := (evalZeroAtInfty p).comp (T t)
  let φ₂ : C₀(S × S', ℝ) →L[ℝ] ℝ := integralZeroAtInftyCLM (S := S) (S' := S') ν
  have hφ : φ₁ = φ₂ := by
    apply ContinuousLinearMap.ext_on (TensorDensity.dense (S := S) (S' := S'))
    rintro g ⟨f₁, f₂, hfg⟩
    have hL : φ₁ g = T₁ t f₁ p.1 * T₂ t f₂ p.2 := hT t f₁ f₂ g hfg p
    have hR : φ₂ g = T₁ t f₁ p.1 * T₂ t f₂ p.2 := by
      change ∫ q : OnePoint S × OnePoint S', g.toOnePoint (q.1.prodMk q.2) ∂ν = _
      have hν : ν = (μ₁ t (p.1 : OnePoint S)).prod (μ₂ t (p.2 : OnePoint S')) := by
        change (μ₁ t ∥ₖ μ₂ t) ((p.1 : OnePoint S), (p.2 : OnePoint S')) = _
        exact Kernel.parallelComp_apply _ _ _
      rw [hν]
      have hpt : ∀ q : OnePoint S × OnePoint S',
          g.toOnePoint (q.1.prodMk q.2) = f₁.toOnePoint q.1 * f₂.toOnePoint q.2 :=
        fun q ↦ toOnePoint_prodMk_mul hfg q
      simp_rw [hpt]
      rw [MeasureTheory.integral_prod_mul, hμ₁.apply_eq t f₁ p.1, hμ₂.apply_eq t f₂ p.2]
    rw [hL, hR]
  have hφg : φ₁ g = φ₂ g := congrArg (fun L : C₀(S × S', ℝ) →L[ℝ] ℝ ↦ L g) hφ
  have hval : φ₁ g = T t g p := rfl
  have hval₂ : φ₂ g = ∫ q : OnePoint S × OnePoint S',
      g.toOnePoint (q.1.prodMk q.2) ∂ν := rfl
  rw [prodKernel_apply_coe h₁ h₂ t p.1 p.2]
  rw [integral_map measurable_prodMk_pair.aemeasurable
    g.toOnePoint.continuous.aestronglyMeasurable]
  exact hφg.symm.trans hval

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]
  [MeasurableSpace (OnePoint S')] [BorelSpace (OnePoint S')] in
/-- Two probability measures on the compactified product are equal if they have the same integrals
against all continuous functions. -/
private lemma measure_eq_of_integral_eq_on_zeroAtInfty
    {ν₁ ν₂ : Measure (OnePoint (S × S'))} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h : ∀ f : C₀(OnePoint (S × S'), ℝ), ∫ y, f y ∂ν₁ = ∫ y, f y ∂ν₂) :
    ν₁ = ν₂ := by
  have : SecondCountableTopology (OnePoint (S × S')) :=
    Kallenberg.Internal.Measure.secondCountableTopology_onePoint (S × S')
  have : TopologicalSpace.MetrizableSpace (OnePoint (S × S')) :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have : HasOuterApproxClosed (OnePoint (S × S')) := inferInstance
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  let f₀ : C₀(OnePoint (S × S'), ℝ) :=
    ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty f.toContinuousMap
  have hf₀ : (fun y : OnePoint (S × S') ↦ f₀ y) = (fun y ↦ f y) := by
    funext y
    rfl
  rw [← hf₀]
  exact h f₀

/-- The integral of a continuous test function on the compactification against the candidate
product kernel is the compactified product semigroup. -/
private lemma integral_eq_compactifiedSemigroup
    {T₁ : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {T₂ : ℝ≥0 → C₀(S', ℝ) →L[ℝ] C₀(S', ℝ)}
    {T : ℝ≥0 → C₀(S × S', ℝ) →L[ℝ] C₀(S × S', ℝ)}
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂)
    (hT : IsProductSemigroup T₁ T₂ T) (t : ℝ≥0)
    (f : C₀(OnePoint (S × S'), ℝ)) (z : OnePoint (S × S')) :
    ∫ y : OnePoint (S × S'), f y ∂prodKernel μ₁ μ₂ t z =
      compactifiedSemigroup T t f z := by
  have h₁ : ∀ s, IsMarkovKernel (μ₁ s) := fun s ↦ hμ₁.isTransitionSemigroup.isMarkovKernel s
  have h₂ : ∀ s, IsMarkovKernel (μ₂ s) := fun s ↦ hμ₂.isTransitionSemigroup.isMarkovKernel s
  have h₁_infty : ∀ s, μ₁ s OnePoint.infty = Measure.dirac OnePoint.infty :=
    fun s ↦ hμ₁.absorbing_infty s
  have h₂_infty : ∀ s, μ₂ s OnePoint.infty = Measure.dirac OnePoint.infty :=
    fun s ↦ hμ₂.absorbing_infty s
  induction z using OnePoint.rec with
  | infty =>
    rw [prodKernel_infty h₁ h₂ h₁_infty h₂_infty t, integral_dirac f OnePoint.infty]
    exact (Kallenberg.Internal.Feller.compactifiedSemigroup_apply T t f).1.symm
  | coe p =>
    obtain ⟨g, hg, hval⟩ := (Kallenberg.Internal.Feller.compactifiedSemigroup_apply T t f).2
    rw [hval p]
    have hsplit : (fun y : OnePoint (S × S') ↦ f y) =
        (fun y ↦ f OnePoint.infty + g.toOnePoint y) := by
      funext y
      induction y using OnePoint.rec with
      | infty =>
        simp [ZeroAtInftyContinuousMap.toOnePoint_infty]
      | coe q =>
        rw [ZeroAtInftyContinuousMap.toOnePoint_coe, hg q]
        ring
    rw [hsplit]
    have hprob : IsProbabilityMeasure (prodKernel μ₁ μ₂ t (p : OnePoint (S × S'))) :=
      (isMarkovKernel_prodKernel h₁ h₂ t).isProbabilityMeasure _
    have hInt1 : Integrable (fun _ : OnePoint (S × S') ↦ f OnePoint.infty)
        (prodKernel μ₁ μ₂ t (p : OnePoint (S × S'))) := integrable_const _
    have hInt2 : Integrable (fun y : OnePoint (S × S') ↦ g.toOnePoint y)
        (prodKernel μ₁ μ₂ t (p : OnePoint (S × S'))) := by
      refine Integrable.mono' (integrable_const ‖g‖) ?_ ?_
      · exact g.toOnePoint.continuous.aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_eq_abs]
        exact Kallenberg.Internal.Feller.abs_toOnePoint_le g y
    rw [integral_add hInt1 hInt2, integral_eq_T_coe hμ₁ hμ₂ hT t p g]
    simp

/-- The candidate product kernel is a transition semigroup of probability kernels. -/
private lemma isTransitionSemigroup_prodKernel
    {T₁ : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {T₂ : ℝ≥0 → C₀(S', ℝ) →L[ℝ] C₀(S', ℝ)}
    {T : ℝ≥0 → C₀(S × S', ℝ) →L[ℝ] C₀(S × S', ℝ)}
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂)
    (hT : IsProductSemigroup T₁ T₂ T) (hT_feller : IsFellerSemigroup T) :
    Kernel.IsTransitionSemigroup (prodKernel μ₁ μ₂) := by
  have h₁ : ∀ s, IsMarkovKernel (μ₁ s) := fun s ↦ hμ₁.isTransitionSemigroup.isMarkovKernel s
  have h₂ : ∀ s, IsMarkovKernel (μ₂ s) := fun s ↦ hμ₂.isTransitionSemigroup.isMarkovKernel s
  have hT_comp_feller : IsFellerSemigroup (compactifiedSemigroup T) :=
    (Kallenberg.isFellerSemigroup_compactifiedSemigroup hT_feller).1
  refine ⟨fun t ↦ isMarkovKernel_prodKernel h₁ h₂ t, ?_, ?_⟩
  · apply Kernel.ext
    intro z
    have : IsMarkovKernel (prodKernel μ₁ μ₂ 0) := isMarkovKernel_prodKernel h₁ h₂ 0
    apply measure_eq_of_integral_eq_on_zeroAtInfty
    intro f
    rw [integral_eq_compactifiedSemigroup hμ₁ hμ₂ hT 0 f z, hT_comp_feller.zero]
    simp [Kernel.id_apply]
  · intro s t
    apply Kernel.ext
    intro z
    have hMs : IsMarkovKernel (prodKernel μ₁ μ₂ s) := isMarkovKernel_prodKernel h₁ h₂ s
    have hMt : IsMarkovKernel (prodKernel μ₁ μ₂ t) := isMarkovKernel_prodKernel h₁ h₂ t
    have hMcomp : IsMarkovKernel (prodKernel μ₁ μ₂ t ∘ₖ prodKernel μ₁ μ₂ s) := inferInstance
    have : IsMarkovKernel (prodKernel μ₁ μ₂ (s + t)) := isMarkovKernel_prodKernel h₁ h₂ (s + t)
    apply measure_eq_of_integral_eq_on_zeroAtInfty
    intro f
    have hprob : IsProbabilityMeasure
        ((prodKernel μ₁ μ₂ t ∘ₖ prodKernel μ₁ μ₂ s) z) := hMcomp.isProbabilityMeasure z
    have hfin : Integrable f ((prodKernel μ₁ μ₂ t ∘ₖ prodKernel μ₁ μ₂ s) z) :=
      integrable_zeroAtInfty_of_isProbabilityMeasure f
    calc
      ∫ y, f y ∂prodKernel μ₁ μ₂ (s + t) z
          = compactifiedSemigroup T (s + t) f z :=
            integral_eq_compactifiedSemigroup hμ₁ hμ₂ hT (s + t) f z
      _ = compactifiedSemigroup T s (compactifiedSemigroup T t f) z := by
            rw [hT_comp_feller.add s t]
            rfl
      _ = ∫ x, compactifiedSemigroup T t f x ∂prodKernel μ₁ μ₂ s z :=
            (integral_eq_compactifiedSemigroup hμ₁ hμ₂ hT s
              (compactifiedSemigroup T t f) z).symm
      _ = ∫ x, ∫ y, f y ∂prodKernel μ₁ μ₂ t x ∂prodKernel μ₁ μ₂ s z := by
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            exact (integral_eq_compactifiedSemigroup hμ₁ hμ₂ hT t f x).symm
      _ = ∫ y, f y ∂((prodKernel μ₁ μ₂ s z).bind (prodKernel μ₁ μ₂ t)) :=
            (Kernel.integral_comp (κ := prodKernel μ₁ μ₂ s)
              (η := prodKernel μ₁ μ₂ t) (a := z) hfin).symm
      _ = ∫ y, f y ∂(prodKernel μ₁ μ₂ t ∘ₖ prodKernel μ₁ μ₂ s) z := by
            rw [Kernel.comp_apply]

/-- The candidate product kernel is the family of Feller kernels of the product semigroup. -/
private lemma hasFellerKernels_prodKernel
    {T₁ : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {T₂ : ℝ≥0 → C₀(S', ℝ) →L[ℝ] C₀(S', ℝ)}
    {T : ℝ≥0 → C₀(S × S', ℝ) →L[ℝ] C₀(S × S', ℝ)}
    {μ₁ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    {μ₂ : ℝ≥0 → Kernel (OnePoint S') (OnePoint S')}
    (hμ₁ : HasFellerKernels T₁ μ₁) (hμ₂ : HasFellerKernels T₂ μ₂)
    (hT : IsProductSemigroup T₁ T₂ T) (hT_feller : IsFellerSemigroup T) :
    HasFellerKernels T (prodKernel μ₁ μ₂) := by
  have h₁ : ∀ s, IsMarkovKernel (μ₁ s) := fun s ↦ hμ₁.isTransitionSemigroup.isMarkovKernel s
  have h₂ : ∀ s, IsMarkovKernel (μ₂ s) := fun s ↦ hμ₂.isTransitionSemigroup.isMarkovKernel s
  have h₁_infty : ∀ s, μ₁ s OnePoint.infty = Measure.dirac OnePoint.infty :=
    fun s ↦ hμ₁.absorbing_infty s
  have h₂_infty : ∀ s, μ₂ s OnePoint.infty = Measure.dirac OnePoint.infty :=
    fun s ↦ hμ₂.absorbing_infty s
  refine ⟨isTransitionSemigroup_prodKernel hμ₁ hμ₂ hT hT_feller, ?_, ?_⟩
  · intro t f x
    exact (integral_eq_T_coe hμ₁ hμ₂ hT t x f).symm
  · intro t
    exact prodKernel_infty h₁ h₂ h₁_infty h₂_infty t

end KernelConstruction
end ProductProcess

section Target

variable {S S' : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [TopologicalSpace S'] [LocallyCompactSpace S'] [SecondCountableTopology S'] [T2Space S']
  {T₁ : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {T₂ : ℝ≥0 → C₀(S', ℝ) →L[ℝ] C₀(S', ℝ)}

/-- [kallenberg2021], Lemma 33.16. Let `X` and `Y` be Feller processes with semigroups `T₁` and `T₂`
for filtrations `𝓕` and `𝓖` whose generated σ-fields are independent. If `T` is their product
semigroup, the pair in `OnePoint (S × S')` is a Feller process with semigroup `T` for `𝓕 ⊔ 𝓖`. The
pair is at the common cemetery point whenever either component is at its cemetery point. That `T` is
a Feller semigroup follows from `existsUnique_isFellerSemigroup_isProductSemigroup`. See
`isFellerProcess_prodMk_induced` for independent processes and `isFellerProcess_coe_prod_induced`
for the pair in `(S ∪ {∞}) × (S' ∪ {∞})`. -/
theorem isFellerProcess_prodMk [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] [MeasurableSpace (OnePoint S')]
    [BorelSpace (OnePoint S')] [MeasurableSpace (OnePoint (S × S'))] [BorelSpace (OnePoint (S × S'))] {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 𝓖 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → OnePoint S} {Y : ℝ≥0 → Ω → OnePoint S'}
    (hX : IsFellerProcess T₁ X 𝓕 P) (hY : IsFellerProcess T₂ Y 𝓖 P) (hind : Indep (⨆ t, 𝓕 t) (⨆ t, 𝓖 t) P)
    {T : ℝ≥0 → C₀(S × S', ℝ) →L[ℝ] C₀(S × S', ℝ)} (hT : IsProductSemigroup T₁ T₂ T) :
    IsFellerProcess T (fun t ω ↦ (X t ω).prodMk (Y t ω)) (𝓕 ⊔ 𝓖) P := by
  obtain ⟨μ₁, hμ₁, hkX⟩ := hX.exists_kernels
  obtain ⟨μ₂, hμ₂, hkY⟩ := hY.exists_kernels
  have hT_feller : IsFellerSemigroup T := by
    obtain ⟨T₀, hT₀, -⟩ :=
      existsUnique_isFellerSemigroup_isProductSemigroup hX.isFellerSemigroup hY.isFellerSemigroup
    rw [ProductOperators.unique hT hT₀.2]
    exact hT₀.1
  have hμ : HasFellerKernels T (ProductProcess.prodKernel μ₁ μ₂) :=
    ProductProcess.hasFellerKernels_prodKernel hμ₁ hμ₂ hT hT_feller
  have hpair := IndependentPast.pair hkX hkY hind
  have h₁ : ∀ t, IsMarkovKernel (μ₁ t) := fun t ↦ hμ₁.isTransitionSemigroup.isMarkovKernel t
  have h₂ : ∀ t, IsMarkovKernel (μ₂ t) := fun t ↦ hμ₂.isTransitionSemigroup.isMarkovKernel t
  have h₁_infty : ∀ t, μ₁ t OnePoint.infty = Measure.dirac OnePoint.infty :=
    fun t ↦ hμ₁.absorbing_infty t
  have h₂_infty : ∀ t, μ₂ t OnePoint.infty = Measure.dirac OnePoint.infty :=
    fun t ↦ hμ₂.absorbing_infty t
  have hkZ : HasTransitionKernels (fun t ω ↦ (X t ω).prodMk (Y t ω)) (𝓕 ⊔ 𝓖)
      (fun s t ↦ ProductProcess.prodKernel μ₁ μ₂ (t - s)) P := by
    refine ProductProcess.hasTransitionKernels_of_map
      (f := fun q : OnePoint S × OnePoint S' ↦ q.1.prodMk q.2)
      ProductProcess.measurable_prodMk_pair ?_ hpair ?_ ?_
    · intro t ω
      rfl
    · intro s t hst q
      exact ProductProcess.prodKernel_apply_prodMk h₁ h₂ h₁_infty h₂_infty (t - s) q
    · intro s t hst
      exact ProductProcess.isMarkovKernel_prodKernel h₁ h₂ (t - s)
  exact ⟨hT_feller, ⟨ProductProcess.prodKernel μ₁ μ₂, hμ, hkZ⟩⟩

end Target

end Kallenberg.Internal.OneDimensionalDiffusions
