/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.Paths
public import Kallenberg.Internal.JumpProcess.RateKernel
public import Kallenberg.Internal.JumpProcess.EmbeddedChain
public import Kallenberg.Internal.JumpProcess.PseudoPoisson
public import Kallenberg.Internal.Markov.Groups
public import Kallenberg.Markov.Increments
public import Kallenberg.Internal.Brownian.FutureIncrements

/-! # Auxiliary results ([kallenberg2021], 13.8)

Lemmas for the proofs of the statements of `Kallenberg.JumpProcess.Poisson`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.haveILetI false
set_option linter.style.longFile 1900

universe u

namespace Kallenberg.Internal.JumpProcess

/-! ### Translating paths and kernels in an additive group -/

section PathTranslation

variable {S : Type*} [AddGroup S]

/-- Translating a pure jump-type path by a constant preserves the property. -/
private theorem isPureJumpPath_add_const {x : ℝ≥0 → S} (hx : IsPureJumpPath x) (a : S) :
    IsPureJumpPath fun t ↦ x t + a where
  eventually_right t := (hx.eventually_right t).mono fun s hs ↦ by rw [hs]
  eventually_left t := by
    obtain ⟨b, hb⟩ := hx.eventually_left t
    exact ⟨b + a, hb.mono fun s hs ↦ by rw [hs]⟩

/-- Subtracting a constant from a pure jump-type path preserves the property. -/
private theorem isPureJumpPath_sub_const {x : ℝ≥0 → S} (hx : IsPureJumpPath x) (a : S) :
    IsPureJumpPath fun t ↦ x t - a where
  eventually_right t := (hx.eventually_right t).mono fun s hs ↦ by rw [hs]
  eventually_left t := by
    obtain ⟨b, hb⟩ := hx.eventually_left t
    exact ⟨b - a, hb.mono fun s hs ↦ by rw [hs]⟩

private theorem nextJump_add_const (x : ℝ≥0 → S) (a : S) (s : ℝ≥0) :
    nextJump (fun t ↦ x t + a) s = nextJump x s := by
  unfold nextJump
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, ⟨hsr, hne⟩, rfl⟩
    exact ⟨r, ⟨hsr, fun h ↦ hne (by rw [h])⟩, rfl⟩
  · rintro ⟨r, ⟨hsr, hne⟩, rfl⟩
    exact ⟨r, ⟨hsr, fun h ↦ hne (add_right_cancel h)⟩, rfl⟩

private theorem nextJump_sub_const (x : ℝ≥0 → S) (a : S) (s : ℝ≥0) :
    nextJump (fun t ↦ x t - a) s = nextJump x s := by
  unfold nextJump
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨r, ⟨hsr, hne⟩, rfl⟩
    exact ⟨r, ⟨hsr, fun h ↦ hne (by rw [h])⟩, rfl⟩
  · rintro ⟨r, ⟨hsr, hne⟩, rfl⟩
    exact ⟨r, ⟨hsr, fun h ↦ hne (by simpa using congrArg (· + a) h)⟩, rfl⟩

private theorem jumpTime_add_const (x : ℝ≥0 → S) (a : S) :
    ∀ n, jumpTime (fun t ↦ x t + a) n = jumpTime x n
  | 0 => rfl
  | n + 1 => by
      rw [jumpTime, jumpTime]
      cases h : jumpTime x n with
      | top => simp [h, jumpTime_add_const x a n]
      | coe s =>
          have h' : jumpTime (fun t ↦ x t + a) n = (s : WithTop ℝ≥0) := by
            rw [jumpTime_add_const, h]
          rw [h']
          exact nextJump_add_const x a s

private theorem jumpTime_sub_const (x : ℝ≥0 → S) (a : S) :
    ∀ n, jumpTime (fun t ↦ x t - a) n = jumpTime x n
  | 0 => rfl
  | n + 1 => by
      rw [jumpTime, jumpTime]
      cases h : jumpTime x n with
      | top => simp [h, jumpTime_sub_const x a n]
      | coe s =>
          have h' : jumpTime (fun t ↦ x t - a) n = (s : WithTop ℝ≥0) := by
            rw [jumpTime_sub_const, h]
          rw [h']
          exact nextJump_sub_const x a s

variable [MeasurableSpace S] [MeasurableAdd₂ S]

/-- Translation of a pure jump-type path by a state. -/
private noncomputable def pathAdd (a : S) (y : PureJumpPath S) : PureJumpPath S :=
  ⟨fun t ↦ y.1 t + a, isPureJumpPath_add_const y.2 a⟩

private theorem measurable_pathAdd :
    Measurable fun p : S × PureJumpPath S ↦ pathAdd p.1 p.2 := by
  have hf : Measurable fun q : S × PureJumpPath S ↦ fun t ↦ q.2.1 t + q.1 := by
    refine measurable_pi_iff.2 fun t ↦ ?_
    exact ((measurable_pureJumpPath_apply t).comp measurable_snd).add measurable_fst
  exact hf.subtype_mk (h := fun q ↦ isPureJumpPath_add_const q.2.2 q.1)

private theorem measurable_pathAdd_left (a : S) : Measurable (pathAdd a) :=
  measurable_pathAdd.comp (measurable_const.prodMk measurable_id)

omit [MeasurableSpace S] [MeasurableAdd₂ S] in
private theorem jumpTime_pathAdd (a : S) (y : PureJumpPath S) (n : ℕ) :
    jumpTime (pathAdd a y).1 n = jumpTime y.1 n :=
  jumpTime_add_const y.1 a n

end PathTranslation

/-! ### Additive invariant kernels and increments independent of the past -/

section AdditiveKernels

set_option linter.style.haveILetI false

variable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [MeasurableAdd₂ S]

/-- An additive translation-invariant kernel: the law from `x` is the translation by `x` of the law
from `0`. -/
private def AddInvariant (κ : Kernel S S) : Prop :=
  ∀ x B, MeasurableSet B → κ x B = κ 0 {y | y + x ∈ B}

private theorem measurable_add_const_right (x : S) : Measurable fun y : S ↦ y + x :=
  measurable_add.comp (measurable_id.prodMk measurable_const)

private theorem measurable_add_const_left (x : S) : Measurable fun y : S ↦ x + y :=
  measurable_add.comp (measurable_const.prodMk measurable_id)

private theorem measurable_family_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ℕ → α → β} (hf : ∀ n, Measurable (f n)) :
    Measurable fun p : α × ℕ ↦ f p.2 p.1 := by
  intro B hB
  have hpre : (fun p : α × ℕ ↦ f p.2 p.1) ⁻¹' B =
      ⋃ n : ℕ, (f n ⁻¹' B) ×ˢ ({n} : Set ℕ) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · intro hp; exact ⟨p.2, hp, rfl⟩
    · rintro ⟨n, hp, rfl⟩; exact hp
  rw [hpre]
  exact MeasurableSet.iUnion fun n => ((hf n) hB).prod (measurableSet_singleton n)

/-- The map `x ↦ law(· + x)` is measurable in `x`. -/
private theorem measurable_map_add_const (lam : Measure S) [SFinite lam] :
    Measurable fun x : S ↦ lam.map (fun y : S ↦ y + x) := by
  let κ : Kernel S S := ((Kernel.const S lam) ×ₖ Kernel.id).map
    (fun p : S × S ↦ p.1 + p.2)
  convert κ.measurable using 1
  funext x
  change lam.map (fun y : S ↦ y + x) =
    (((Kernel.const S lam) ×ₖ Kernel.id).map (fun p : S × S ↦ p.1 + p.2)) x
  rw [Kernel.map_apply ((Kernel.const S lam) ×ₖ Kernel.id) (f := fun p : S × S ↦ p.1 + p.2)
    (measurable_add.comp (measurable_fst.prodMk measurable_snd)) x]
  simp only [Kernel.prod_apply, Kernel.const_apply, Kernel.id_apply, Measure.prod_dirac]
  have hg : Measurable fun y : S ↦ (y, x) := measurable_id.prodMk measurable_const
  have hmap := Measure.map_map (μ := lam) (g := fun p : S × S ↦ p.1 + p.2)
    (f := fun y : S ↦ (y, x))
    (measurable_add.comp (measurable_fst.prodMk measurable_snd)) hg
  rw [hmap]
  rfl

private theorem addInvariant_id : AddInvariant (Kernel.id : Kernel S S) := by
  intro x B hB
  rw [Kernel.id_apply, Kernel.id_apply]
  have hB' : MeasurableSet {y : S | y + x ∈ B} := (measurable_add_const_right x) hB
  rw [Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hB']
  by_cases hx : x ∈ B <;> simp [hx]

private theorem addInvariant_of_map_translate (q : Measure S) {κ : Kernel S S}
    (hκ : ∀ x, κ x = q.map fun y ↦ y + x) : AddInvariant κ := by
  intro x B hB
  rw [hκ x, hκ 0]
  rw [Measure.map_apply (measurable_add_const_right x) hB]
  change q ((fun y : S ↦ y + x) ⁻¹' B) =
    (q.map fun y : S ↦ y + 0) ((fun y : S ↦ y + x) ⁻¹' B)
  rw [Measure.map_apply (measurable_add_const_right 0) ((measurable_add_const_right x) hB)]
  simp

private theorem addInvariant_comp {κ η : Kernel S S} [IsMarkovKernel κ] [IsMarkovKernel η]
    (hκ : AddInvariant κ) (hη : AddInvariant η) : AddInvariant (η ∘ₖ κ) := by
  intro x B hB
  have hmap : κ x = (κ 0).map (fun z ↦ z + x) := by
    refine Measure.ext fun C hC ↦ ?_
    rw [Measure.map_apply (measurable_add_const_right x) hC]
    exact hκ x C hC
  have hB' : MeasurableSet {y : S | y + x ∈ B} := (measurable_add_const_right x) hB
  have hf : Measurable fun y : S ↦ η 0 {z : S | z + y ∈ B} := by
    have h1 : Measurable fun y : S ↦ (η 0).map (fun z : S ↦ z + y) :=
      measurable_map_add_const (η 0)
    have h2 : Measurable fun ν : Measure S ↦ ν B := Measure.measurable_coe hB
    convert h2.comp h1 using 2 with y
    exact (Measure.map_apply (measurable_add_const_right y) hB).symm
  have hcomp (z : S) {C : Set S} (hC : MeasurableSet C) :
      (η ∘ₖ κ) z C = ∫⁻ y, η y C ∂κ z := by
    rw [Kernel.comp_apply, Measure.bind_apply hC η.aemeasurable]
  calc
    (η ∘ₖ κ) x B = ∫⁻ y, η y B ∂κ x := hcomp x hB
    _ = ∫⁻ y, η 0 {z : S | z + y ∈ B} ∂κ x := by
          refine lintegral_congr fun y ↦ hη y B hB
    _ = ∫⁻ y, η 0 {z : S | z + (y + x) ∈ B} ∂(κ 0) := by
          rw [hmap, lintegral_map hf (measurable_add_const_right x)]
    _ = ∫⁻ y, η y {z : S | z + x ∈ B} ∂(κ 0) := by
          refine lintegral_congr fun y ↦ ?_
          rw [hη y _ hB']
          congr 2
          ext z
          simp only [Set.mem_ofPred_eq]
          constructor <;> intro h
          · simpa [add_assoc] using h
          · simpa [add_assoc] using h
    _ = (η ∘ₖ κ) 0 {y : S | y + x ∈ B} := (hcomp 0 hB').symm

private theorem addInvariant_pow {κ : Kernel S S} [IsMarkovKernel κ] (hκ : AddInvariant κ) :
    ∀ n : ℕ, AddInvariant (κ ^ n)
  | 0 => by
      rw [pow_zero]
      exact addInvariant_id
  | n + 1 => by
      haveI : IsMarkovKernel (κ ^ n) := isMarkovKernel_pow κ n
      rw [pow_succ]
      change AddInvariant ((κ ^ n) ∘ₖ κ)
      exact addInvariant_comp (κ := κ) (η := κ ^ n) hκ (addInvariant_pow hκ n)

private theorem addInvariant_poissonMixture {κ : Kernel S S} [IsMarkovKernel κ]
    (hκ : AddInvariant κ) (c t : ℝ≥0) : AddInvariant (poissonMixture κ c t) := by
  intro x B hB
  change (Measure.sum fun k : ℕ ↦ (poissonMeasure (c * t) {k}) • ((κ ^ k) x)) B =
    (Measure.sum fun k : ℕ ↦ (poissonMeasure (c * t) {k}) • ((κ ^ k) 0)) {y | y + x ∈ B}
  rw [Measure.sum_apply _ hB]
  change (∑' k : ℕ, ((poissonMeasure (c * t) {k}) • ((κ ^ k) x)) B) =
    (Measure.sum fun k : ℕ ↦ (poissonMeasure (c * t) {k}) • ((κ ^ k) 0))
      ((fun y : S ↦ y + x) ⁻¹' B)
  rw [Measure.sum_apply _ ((measurable_add_const_right x) hB)]
  refine tsum_congr fun k ↦ ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [addInvariant_pow hκ k x B hB]
  rfl

end AdditiveKernels

section KernelTranslation

variable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [MeasurableAdd₂ S] [MeasurableNeg S]

private theorem measurable_sub_const_right (x : S) : Measurable fun y : S ↦ y - x :=
  measurable_sub.comp (measurable_id.prodMk measurable_const)

/-- Translation by `a` on the right of a kernel: the law from `x` is the law from `x + a`, shifted
by `-a`. -/
private noncomputable def kernelTranslate (a : S) (κ : Kernel S S) : Kernel S S where
  toFun x := (κ (x + a)).map (fun y ↦ y - a)
  measurable' := by
    have h1 : Measurable fun x : S ↦ κ (x + a) :=
      κ.measurable.comp (measurable_add_const_right a)
    exact (Measure.measurable_map (fun y : S ↦ y - a)
      (measurable_sub_const_right a)).comp h1

private theorem kernelTranslate_apply (a : S) (κ : Kernel S S) (x : S) :
    kernelTranslate a κ x = (κ (x + a)).map (fun y ↦ y - a) := rfl

private theorem isMarkovKernel_kernelTranslate (a : S) {κ : Kernel S S} (hκ : IsMarkovKernel κ) :
    IsMarkovKernel (kernelTranslate a κ) where
  isProbabilityMeasure x := by
    rw [kernelTranslate_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_sub_const_right a).aemeasurable).2 (hκ.isProbabilityMeasure (x + a))

private theorem kernelTranslate_id (a : S) :
    kernelTranslate a (Kernel.id : Kernel S S) = Kernel.id := by
  classical
  refine Kernel.ext fun x ↦ Measure.ext fun B hB ↦ ?_
  rw [kernelTranslate_apply, Kernel.id_apply, Kernel.id_apply,
    Measure.map_apply (measurable_sub_const_right a) hB,
    Measure.dirac_apply' _ ((measurable_sub_const_right a) hB),
    Measure.dirac_apply' _ hB]
  change (if x + a - a ∈ B then (1 : ℝ≥0∞) else 0) = (if x ∈ B then 1 else 0)
  simp

private theorem kernelTranslate_comp (a : S) (η κ : Kernel S S) :
    kernelTranslate a (η ∘ₖ κ) = kernelTranslate a η ∘ₖ kernelTranslate a κ := by
  refine Kernel.ext fun x ↦ Measure.ext fun B hB ↦ ?_
  have hsub : Measurable fun y : S ↦ y - a := measurable_sub_const_right a
  calc
    kernelTranslate a (η ∘ₖ κ) x B
        = ((η ∘ₖ κ) (x + a)).map (fun y : S ↦ y - a) B := rfl
    _ = ((κ (x + a)).bind η).map (fun y : S ↦ y - a) B := by rw [Kernel.comp_apply]
    _ = ((κ (x + a)).bind fun z ↦ (η z).map (fun y : S ↦ y - a)) B := by
          rw [Measure.map_bind η.aemeasurable hsub.aemeasurable]
    _ = ((κ (x + a)).map (fun y : S ↦ y - a)).bind (kernelTranslate a η) B := by
          rw [Measure.bind_map hsub.aemeasurable (kernelTranslate a η).measurable.aemeasurable]
          congr 2 with z
          rw [kernelTranslate_apply]
          congr 2
          ext y
          simp
    _ = (kernelTranslate a η ∘ₖ kernelTranslate a κ) x B := by
          rw [Kernel.comp_apply, kernelTranslate_apply]

omit [MeasurableNeg S] in
private theorem addInvariant_map {κ : Kernel S S} (hκ : AddInvariant κ) (x : S) :
    κ x = (κ 0).map (fun y : S ↦ y + x) := by
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply (measurable_add_const_right x) hB]
  exact hκ x B hB

private theorem kernelTranslate_eq_of_addInvariant {κ : Kernel S S} (hκ : AddInvariant κ) (a : S) :
    kernelTranslate a κ = κ := by
  refine Kernel.ext fun x ↦ Measure.ext fun B hB ↦ ?_
  rw [kernelTranslate_apply, addInvariant_map hκ (x + a),
    Measure.map_map (measurable_sub_const_right a) (measurable_add_const_right (x + a))]
  have hfun : (fun y : S ↦ y - a) ∘ (fun y : S ↦ y + (x + a)) = fun y : S ↦ y + x := by
    funext y
    simp only [Function.comp_apply]
    rw [sub_eq_add_neg, ← add_assoc y x a, add_assoc (y + x) a (-a), add_neg_cancel, add_zero]
  rw [hfun, ← addInvariant_map hκ x]

private theorem addInvariant_of_kernelTranslate_eq {κ : Kernel S S}
    (h : ∀ a : S, kernelTranslate a κ = κ) : AddInvariant κ := by
  intro x B hB
  have h0 : κ 0 = (κ x).map (fun y : S ↦ y - x) := by
    calc
      κ 0 = kernelTranslate x κ 0 := congrArg (fun η : Kernel S S ↦ η 0) (h x).symm
      _ = (κ x).map (fun y : S ↦ y - x) := by rw [kernelTranslate_apply, zero_add]
  have hmap : (κ 0).map (fun y : S ↦ y + x) = κ x := by
    rw [h0, Measure.map_map (measurable_add_const_right x) (measurable_sub_const_right x)]
    have hcomp : (fun y : S ↦ y + x) ∘ (fun y : S ↦ y - x) = id := by
      funext y
      simp only [Function.comp_apply, id_eq, sub_eq_add_neg]
      rw [add_assoc y (-x) x, neg_add_cancel, add_zero]
    rw [hcomp, Measure.map_id]
  rw [← hmap, Measure.map_apply (measurable_add_const_right x) hB]
  rfl

private theorem hasTransitionKernels_sub_const {Ω ι : Type*} [LinearOrder ι]
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → S} {𝓕 : Filtration ι m} {μ : ι → ι → Kernel S S}
    (hX : HasTransitionKernels X 𝓕 μ P) (a : S) :
    HasTransitionKernels (fun t ω ↦ X t ω - a) 𝓕
      (fun s t ↦ kernelTranslate a (μ s t)) P := by
  refine ⟨fun t ↦ (hX.adapted t).sub measurable_const,
    fun s t hst ↦ isMarkovKernel_kernelTranslate a (hX.isMarkovKernel hst), fun s t hst B hB ↦ ?_⟩
  have hsub : Measurable fun y : S ↦ y - a := measurable_sub_const_right a
  let C : Set S := (fun y : S ↦ y - a) ⁻¹' B
  have hC : MeasurableSet C := hsub hB
  have hpre : (fun ω ↦ X t ω - a) ⁻¹' B = X t ⁻¹' C := rfl
  have hpt (x : S) : kernelTranslate a (μ s t) (x - a) B = μ s t x C := by
    rw [kernelTranslate_apply]
    rw [sub_add_cancel, Measure.map_apply hsub hB]
  rw [hpre]
  filter_upwards [hX.condProb hst hC] with ω hω
  have hreal : (kernelTranslate a (μ s t) (X s ω - a)).real B =
      (μ s t (X s ω)).real C := by
    change (kernelTranslate a (μ s t) (X s ω - a) B).toReal =
      (μ s t (X s ω) C).toReal
    rw [hpt (X s ω)]
  rw [hreal]
  exact hω

/-- The event that the first jump lands in `B`. -/
private def jumpEvent (B : Set S) : Set (PureJumpPath S) :=
  {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B}

omit [AddCommGroup S] [MeasurableSpace S] [MeasurableAdd₂ S] [MeasurableNeg S] in
private theorem jumpEvent_eq (B : Set S) :
    jumpEvent B = {y : PureJumpPath S | jumpTime y.1 1 ≠ ⊤} ∩
      (fun y : PureJumpPath S ↦ y.1 ((jumpTime y.1 1).untopD 0)) ⁻¹' B := by
  ext y
  simp only [jumpEvent, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  constructor
  · rintro ⟨t, ht, hyB⟩
    have harg : (jumpTime y.1 1).untopD 0 = t := by
      rw [ht]
      exact WithTop.untopD_coe 0 t
    have hgy : y.1 ((jumpTime y.1 1).untopD 0) = y.1 t := congrArg y.1 harg
    refine ⟨?_, ?_⟩
    · rw [ht]
      exact WithTop.coe_ne_top
    · rw [hgy]
      exact hyB
  · rintro ⟨hne, hyB⟩
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
    refine ⟨t, ht.symm, ?_⟩
    have harg : (jumpTime y.1 1).untopD 0 = t := by
      rw [← ht]
      exact WithTop.untopD_coe 0 t
    have hgy : y.1 ((jumpTime y.1 1).untopD 0) = y.1 t := congrArg y.1 harg
    rw [← hgy]
    exact hyB

omit [AddCommGroup S] [MeasurableAdd₂ S] [MeasurableNeg S] in
private theorem measurable_jumpEvent [MeasurableEq S] {B : Set S} (hB : MeasurableSet B) :
    MeasurableSet (jumpEvent B) := by
  rw [jumpEvent_eq]
  refine MeasurableSet.inter ?_ ?_
  · exact (measurable_jumpTime (S := S) 1)
      (measurableSet_singleton (⊤ : WithTop ℝ≥0)).compl
  · exact (measurable_apply_jumpTime (S := S) 1 0) hB

/-- Translation of a pure jump path by `-a`, applied to a path kernel. -/
private noncomputable def kernelPureJumpTranslate (a : S) (Q : Kernel S (PureJumpPath S)) :
    Kernel S (PureJumpPath S) where
  toFun x := (Q (x + a)).map (pathAdd (-a))
  measurable' := by
    have h1 : Measurable fun x : S ↦ Q (x + a) :=
      Q.measurable.comp (measurable_add_const_right a)
    exact (Measure.measurable_map (pathAdd (-a)) (measurable_pathAdd_left (-a))).comp h1

private theorem kernelPureJumpTranslate_isPureJumpFamily (a : S) {μ : ℝ≥0 → Kernel S S}
    {Q : Kernel S (PureJumpPath S)} (hQ : IsPureJumpFamily μ Q) :
    IsPureJumpFamily (fun t ↦ kernelTranslate a (μ t)) (kernelPureJumpTranslate a Q) := by
  have hsem : Kernel.IsTransitionSemigroup (fun t ↦ kernelTranslate a (μ t)) := by
    refine ⟨fun t ↦ isMarkovKernel_kernelTranslate a (hQ.isTransitionSemigroup.isMarkovKernel t),
      ?_, fun s t ↦ ?_⟩
    · rw [hQ.isTransitionSemigroup.zero, kernelTranslate_id]
    · rw [hQ.isTransitionSemigroup.add s t, kernelTranslate_comp]
  refine ⟨hsem, fun x ↦ ?_⟩
  let ρ : Measure (ℝ≥0 → S) := (Q (x + a)).map Subtype.val
  have hbase : IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac (x + a)) ρ := hQ.isPathLaw (x + a)
  haveI nodeC13CompoundProbabilityRho : IsProbabilityMeasure ρ := hbase.isProbabilityMeasure
  have hZ : HasTransitionKernels (fun t (w : ℝ≥0 → S) ↦ w t - a) Filtration.piLE
      (fun s t ↦ kernelTranslate a (μ (t - s))) ρ :=
    hasTransitionKernels_sub_const hbase.hasTransitionKernels a
  have hZlaw := Kallenberg.Internal.Markov.isPathLaw_map hZ
  have hinit : ρ.map (fun w : ℝ≥0 → S ↦ w 0 - a) = Measure.dirac x := by
    have hbot : ρ.map (fun w : ℝ≥0 → S ↦ w 0) = Measure.dirac (x + a) := by
      simpa using hbase.map_bot
    calc
      ρ.map (fun w : ℝ≥0 → S ↦ w 0 - a)
          = ρ.map ((fun y : S ↦ y - a) ∘ (fun w : ℝ≥0 → S ↦ w 0)) := rfl
      _ = (ρ.map (fun w : ℝ≥0 → S ↦ w 0)).map (fun y : S ↦ y - a) :=
            (Measure.map_map (measurable_sub_const_right a) (measurable_pi_apply 0)).symm
      _ = (Measure.dirac (x + a)).map (fun y : S ↦ y - a) := by rw [hbot]
      _ = Measure.dirac x := by
            rw [Measure.map_dirac' (measurable_sub_const_right a)]
            congr 1
            exact add_sub_cancel_right x a
  have hpath : ρ.map (fun w : ℝ≥0 → S ↦ fun t : ℝ≥0 ↦ w t - a) =
      (kernelPureJumpTranslate a Q x).map Subtype.val := by
    change ((Q (x + a)).map Subtype.val).map
        (fun w : ℝ≥0 → S ↦ fun t : ℝ≥0 ↦ w t - a) =
      ((Q (x + a)).map (pathAdd (-a))).map Subtype.val
    have hmeasZ : Measurable (fun w : ℝ≥0 → S ↦ fun t : ℝ≥0 ↦ w t - a) := by
      refine measurable_pi_iff.2 fun t ↦ ?_
      exact (measurable_pi_apply t).sub measurable_const
    rw [Measure.map_map hmeasZ measurable_subtype_coe,
      Measure.map_map measurable_subtype_coe (measurable_pathAdd_left (-a))]
    congr 1
    funext p t
    simp [pathAdd, sub_eq_add_neg]
  have hZlaw' : IsPathLaw (fun s t ↦ kernelTranslate a (μ (t - s))) (Measure.dirac x)
      ((kernelPureJumpTranslate a Q x).map Subtype.val) := by
    rw [← hinit, ← hpath]
    exact hZlaw
  exact hZlaw'

omit [MeasurableNeg S] in
private theorem holdingRate_kernelPureJumpTranslate (a : S) [MeasurableEq S]
    (Q : Kernel S (PureJumpPath S)) (x : S) :
    holdingRate (kernelPureJumpTranslate a Q x) = holdingRate (Q (x + a)) := by
  have htime : Measurable fun y : PureJumpPath S ↦ timeToENNReal (jumpTime y.1 1) := by
    have hcoe : Measurable timeToENNReal := by
      refine WithTop.measurable_of_measurable_comp_coe ?_
      change Measurable fun p : ℝ≥0 ↦ (p : ℝ≥0∞)
      exact ENNReal.continuous_coe.measurable
    exact hcoe.comp (measurable_jumpTime (S := S) 1)
  dsimp [holdingRate, kernelPureJumpTranslate]
  congr 1
  rw [lintegral_map htime (measurable_pathAdd_left (-a))]
  refine lintegral_congr fun p ↦ ?_
  simp only [jumpTime_pathAdd]

private theorem hasRateKernel_kernelTranslate (a : S) [MeasurableEq S]
    {μ : ℝ≥0 → Kernel S S} {α : Kernel S S} (hα : HasRateKernel μ α) :
    HasRateKernel (fun t ↦ kernelTranslate a (μ t)) (kernelTranslate a α) := by
  obtain ⟨Q, hQ, hαeq⟩ := hα
  have hQa := kernelPureJumpTranslate_isPureJumpFamily a hQ
  refine ⟨kernelPureJumpTranslate a Q, hQa, fun x B hB ↦ ?_⟩
  let C : Set S := (fun y : S ↦ y - a) ⁻¹' B
  have hC : MeasurableSet C := (measurable_sub_const_right a) hB
  have hαmap : kernelTranslate a α x B = α (x + a) C := by
    rw [kernelTranslate_apply, Measure.map_apply (measurable_sub_const_right a) hB]
  have hhold := holdingRate_kernelPureJumpTranslate a Q x
  have hevent : kernelPureJumpTranslate a Q x (jumpEvent B) = Q (x + a) (jumpEvent C) := by
    have hpre : pathAdd (-a) ⁻¹' jumpEvent B = jumpEvent C := by
      rw [jumpEvent_eq, jumpEvent_eq]
      ext p
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq]
      have hjump : jumpTime (pathAdd (-a) p).1 1 = jumpTime p.1 1 := jumpTime_pathAdd (-a) p 1
      have hv : (pathAdd (-a) p).1 ((jumpTime (pathAdd (-a) p).1 1).untopD 0) =
          p.1 ((jumpTime p.1 1).untopD 0) - a := by
        change p.1 ((jumpTime (pathAdd (-a) p).1 1).untopD 0) + (-a) =
          p.1 ((jumpTime p.1 1).untopD 0) - a
        rw [jumpTime_pathAdd (-a) p 1, sub_eq_add_neg]
      constructor
      · rintro ⟨hne, hBmem⟩
        refine ⟨?_, ?_⟩
        · simpa [jumpTime_pathAdd] using hne
        · rw [hv] at hBmem
          exact hBmem
      · rintro ⟨hne, hCmem⟩
        refine ⟨?_, ?_⟩
        · simpa [jumpTime_pathAdd] using hne
        · rw [hv]
          exact hCmem
    calc
      kernelPureJumpTranslate a Q x (jumpEvent B)
          = ((Q (x + a)).map (pathAdd (-a))) (jumpEvent B) := rfl
      _ = Q (x + a) (pathAdd (-a) ⁻¹' jumpEvent B) :=
            Measure.map_apply (measurable_pathAdd_left (-a)) (measurable_jumpEvent hB)
      _ = Q (x + a) (jumpEvent C) := by rw [hpre]
  calc
    kernelTranslate a α x B = α (x + a) C := hαmap
    _ = holdingRate (Q (x + a)) * Q (x + a) (jumpEvent C) := hαeq (x + a) C hC
    _ = holdingRate (kernelPureJumpTranslate a Q x) *
          kernelPureJumpTranslate a Q x (jumpEvent B) := by rw [← hhold, ← hevent]

end KernelTranslation

/-- If `U` is `𝓖`-measurable and `V` is independent of `𝓖`, the translations of the law of `V` give
the conditional probabilities of `U + V` given `𝓖`. -/
private theorem condProb_add_of_indep_node {Ω E : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd₂ E]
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

section AdditiveIndependence

variable {Ω S ι : Type*} [LinearOrder ι] {m : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]
  [AddCommGroup S] [MeasurableSpace S] [MeasurableAdd₂ S] [MeasurableNeg S]
  {X : ι → Ω → S} {𝓕 : Filtration ι m} {μ : ι → ι → Kernel S S}

private theorem measure_sub_inter_of_hasTransitionKernels
    (hX : HasTransitionKernels X 𝓕 μ P)
    (hμ : ∀ s t, s ≤ t → AddInvariant (μ s t)) {s t : ι} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) {B : Set S} (hB : MeasurableSet B) :
    P ((fun ω ↦ X t ω - X s ω) ⁻¹' B ∩ A) = μ s t 0 B * P A := by
  have hm (r : ι) : Measurable (X r) := (hX.adapted r).mono (𝓕.le r) le_rfl
  have hD : Measurable fun ω ↦ X t ω - X s ω := (hm t).sub (hm s)
  have hMarkov := hX.isMarkovKernel hst
  have hjoint : (P.restrict A).map (fun ω ↦ (X s ω, X t ω)) =
      (P.restrict A).map (X s) ⊗ₘ μ s t := by
    refine Measure.ext_prod fun {C E} hC hE ↦ ?_
    have h := congrArg (fun ν : Measure S ↦ ν E)
      ((Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (𝓕.le s) (hX.adapted s) (hm t) (μ s t)).1
        (hX.condProb hst) (X s ⁻¹' C ∩ A) ((hX.adapted s hC).inter hA))
    rw [Measure.compProd_apply_prod hC hE, Measure.restrict_map (hm s) hC,
      Measure.restrict_restrict (hm s hC), Measure.map_apply ((hm s).prodMk (hm t)) (hC.prod hE)]
    simp only [Measure.bind_apply hE (μ s t).aemeasurable, Measure.map_apply (hm t) hE] at h
    rw [← h, Measure.restrict_apply (((hm s).prodMk (hm t)) (hC.prod hE)),
      Measure.restrict_apply (hm t hE)]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  let Sset : Set (S × S) := {p : S × S | p.2 - p.1 ∈ B}
  have hS : MeasurableSet Sset := (measurable_snd.sub measurable_fst) hB
  have h := congrArg (fun ν : Measure (S × S) ↦ ν Sset) hjoint
  simp only [Measure.map_apply ((hm s).prodMk (hm t)) hS, Measure.compProd_apply hS] at h
  rw [Measure.restrict_apply (((hm s).prodMk (hm t)) hS)] at h
  refine h.trans ?_
  have hconst (x : S) : μ s t x (Prod.mk x ⁻¹' Sset) = μ s t 0 B := by
    change μ s t x {y : S | y - x ∈ B} = μ s t 0 B
    rw [hμ s t hst x {y : S | y - x ∈ B} ((measurable_id.sub measurable_const) hB)]
    congr 1
    ext y
    simp [Set.mem_ofPred_eq, sub_eq_add_neg, add_assoc]
  simp only [hconst]
  rw [lintegral_const, Measure.map_apply (hm s) MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ]

private theorem indep_sub_of_hasTransitionKernels
    (hX : HasTransitionKernels X 𝓕 μ P)
    (hμ : ∀ s t, s ≤ t → AddInvariant (μ s t)) {s t : ι} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P := by
  have hm (r : ι) : Measurable (X r) := (hX.adapted r).mono (𝓕.le r) le_rfl
  have hD : Measurable fun ω ↦ X t ω - X s ω := (hm t).sub (hm s)
  refine (Indep_iff _ _ _).2 ?_
  rintro _ A ⟨B, hB, rfl⟩ hA
  have h1 := measure_sub_inter_of_hasTransitionKernels hX hμ hst hA hB
  have h2 := measure_sub_inter_of_hasTransitionKernels hX hμ hst MeasurableSet.univ hB
  rw [Set.inter_univ, measure_univ, mul_one] at h2
  rw [h1, h2]

private theorem map_sub_eq_of_hasTransitionKernels
    (hX : HasTransitionKernels X 𝓕 μ P)
    (hμ : ∀ s t, s ≤ t → AddInvariant (μ s t)) {s t : ι} (hst : s ≤ t) :
    P.map (fun ω ↦ X t ω - X s ω) = μ s t 0 := by
  have hm (r : ι) : Measurable (X r) := (hX.adapted r).mono (𝓕.le r) le_rfl
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply (f := fun ω : Ω ↦ X t ω - X s ω) ((hm t).sub (hm s)) hB]
  have h := measure_sub_inter_of_hasTransitionKernels hX hμ hst MeasurableSet.univ hB
  simpa using h

end AdditiveIndependence

section SubZeroTransition

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [AddCommGroup S] [MeasurableSpace S] [MeasurableAdd₂ S] [MeasurableNeg S]

/-- If `X` has time-homogeneous translation-invariant transition kernels `T`, then `X - X 0` has the
same transition kernels for its induced filtration. -/
private theorem hasTransitionKernels_sub_zero {X Z : ℝ≥0 → Ω → S}
    (hXm : ∀ t, Measurable (X t)) (hZm : ∀ t, Measurable (Z t))
    (hZdef : Z = fun t ω ↦ X t ω - X 0 ω) {T : ℝ≥0 → Kernel S S}
    (hT : HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ T (t - s)) P)
    (hTinv : ∀ u, AddInvariant (T u)) :
    HasTransitionKernels Z (Filtration.induced Z hZm) (fun s t ↦ T (t - s)) P := by
  have hadaptedX : Adapted (Filtration.induced X hXm) X :=
    (Kallenberg.Internal.Markov.Filtration_induced_le_iff hXm).1 le_rfl
  have hadaptedZ : Adapted (Filtration.induced Z hZm) Z :=
    (Kallenberg.Internal.Markov.Filtration_induced_le_iff hZm).1 le_rfl
  have hTinv' : ∀ s t : ℝ≥0, s ≤ t → AddInvariant (T (t - s)) := fun s t _ ↦ hTinv (t - s)
  have hZX_le : Filtration.induced Z hZm ≤ Filtration.induced X hXm := by
    intro s
    refine iSup₂_le fun r hr ↦ ?_
    refine Measurable.comap_le ?_
    have hmr : Measurable[Filtration.induced X hXm s] (X r) :=
      (hadaptedX r).mono ((Filtration.induced X hXm).mono hr) le_rfl
    have hm0 : Measurable[Filtration.induced X hXm s] (X 0) :=
      (hadaptedX 0).mono ((Filtration.induced X hXm).mono (zero_le : (0 : ℝ≥0) ≤ s)) le_rfl
    rw [hZdef]
    change Measurable[Filtration.induced X hXm s] (fun ω ↦ X r ω - X 0 ω)
    exact hmr.sub hm0
  refine ⟨hadaptedZ, fun s t hst ↦ hT.isMarkovKernel hst, fun s t hst B hB ↦ ?_⟩
  let V : Ω → S := fun ω ↦ X t ω - X s ω
  have hVm : Measurable V := (hXm t).sub (hXm s)
  have hindVX : Indep (MeasurableSpace.comap V inferInstance) (Filtration.induced X hXm s) P :=
    indep_sub_of_hasTransitionKernels hT hTinv' hst
  have hindVZ : Indep (MeasurableSpace.comap V inferInstance) (Filtration.induced Z hZm s) P :=
    indep_of_indep_of_le_right hindVX (hZX_le s)
  have hmaplaw : P.map V = T (t - s) 0 :=
    map_sub_eq_of_hasTransitionKernels hT hTinv' hst
  have hκ : ∀ z : S, T (t - s) z = (P.map V).map (fun y : S ↦ z + y) := by
    intro z
    rw [addInvariant_map (hTinv (t - s)) z, ← hmaplaw]
    congr 1
    funext y
    exact add_comm y z
  haveI nodeC13CompoundTMarkov : IsMarkovKernel (T (t - s)) := hT.isMarkovKernel hst
  have hmain := condProb_add_of_indep_node (P := P) ((Filtration.induced Z hZm).le s)
    (hadaptedZ s) hVm hindVZ (T (t - s)) hκ hB
  have hfun : (fun ω ↦ Z s ω + V ω) = Z t := by
    funext ω
    rw [show Z s ω = X s ω - X 0 ω from congrFun (congrFun hZdef s) ω,
      show Z t ω = X t ω - X 0 ω from congrFun (congrFun hZdef t) ω]
    dsimp [V]
    abel
  rwa [hfun] at hmain

end SubZeroTransition

/-! ### Discrete-time increments and independence from the initial value -/

section DiscreteIncrements

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [AddCommGroup S] [MeasurableSpace S] [MeasurableAdd₂ S] [MeasurableNeg S]
  {Y : ℕ → Ω → S} {𝓕 : Filtration ℕ m} {μ : ℕ → ℕ → Kernel S S}

private theorem indep_sup_left_discrete {A B C : MeasurableSpace Ω}
    (hA : A ≤ m) (hB : B ≤ m) (hC : C ≤ m)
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

private theorem indep_finset_sub (hY : HasTransitionKernels Y 𝓕 μ P)
    (hμ : ∀ s t, s ≤ t → AddInvariant (μ s t))
    (s : ℕ) (J : Finset ℕ) (hJ : ∀ r ∈ J, s ≤ r) :
    Indep (⨆ r ∈ J, MeasurableSpace.comap (fun ω ↦ Y r ω - Y s ω) inferInstance)
      (𝓕 s) P := by
  classical
  have had : Adapted 𝓕 Y := hY.adapted
  have hm (t : ℕ) : Measurable (Y t) := (had t).mono (𝓕.le t) le_rfl
  have hind := fun {a b : ℕ} (hab : a ≤ b) ↦
    indep_sub_of_hasTransitionKernels hY hμ hab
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
    have hF : ⨆ r ∈ J, MeasurableSpace.comap (fun ω ↦ Y r ω - Y s ω) inferInstance ≤ 𝓕 b :=
      iSup₂_le fun r hr ↦ Measurable.comap_le
        (((had r).mono (𝓕.mono (hJb r hr)) le_rfl).sub ((had s).mono (𝓕.mono hsb) le_rfl))
    have h2 := indep_sup_left_discrete ((hm a).sub (hm b)).comap_le (hF.trans (𝓕.le b)) (𝓕.le s)
      (indep_of_indep_of_le_right (hind hba) (sup_le hF (𝓕.mono hsb))) ih'
    refine indep_of_indep_of_le_left h2 (iSup₂_le fun r hr ↦ ?_)
    have hle (r : ℕ) (hr : r ∈ J) :
        MeasurableSpace.comap (fun ω ↦ Y r ω - Y s ω) inferInstance ≤
          ⨆ r ∈ J, MeasurableSpace.comap (fun ω ↦ Y r ω - Y s ω) inferInstance :=
      le_iSup₂ (f := fun r (_ : r ∈ J) ↦
        MeasurableSpace.comap (fun ω ↦ Y r ω - Y s ω) inferInstance) r hr
    rcases Finset.mem_insert.1 hr with rfl | hr
    · rcases hb with rfl | hb
      · exact le_sup_left
      · have e : (fun ω ↦ Y r ω - Y s ω) = fun ω ↦ (Y r ω - Y b ω) + (Y b ω - Y s ω) :=
          funext fun ω ↦ (sub_add_sub_cancel _ _ _).symm
        rw [e]
        exact Measurable.comap_le (((comap_measurable _).mono le_sup_left le_rfl).add
          ((comap_measurable _).mono ((hle b hb).trans le_sup_right) le_rfl))
    · exact (hle r hr).trans le_sup_right

omit [AddCommGroup S] [MeasurableAdd₂ S] [MeasurableNeg S] in
private theorem induced_zero_eq_comap (hY : ∀ n, Measurable (Y n)) :
    Filtration.induced Y hY 0 = MeasurableSpace.comap (Y 0) inferInstance := by
  apply le_antisymm
  · refine iSup₂_le fun r hr ↦ ?_
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    exact le_rfl
  · exact le_iSup₂ (f := fun r (_ : r ≤ (0 : ℕ)) ↦
      MeasurableSpace.comap (Y r) inferInstance) 0 le_rfl

private theorem indep_process_sub_zero_nat (hYm : ∀ n, Measurable (Y n))
    (hY : HasTransitionKernels Y (Filtration.induced Y hYm) μ P)
    (hμ : ∀ s t, s ≤ t → AddInvariant (μ s t)) :
    IndepFun (fun ω n ↦ Y n ω - Y 0 ω) (Y 0) P := by
  classical
  let 𝓕 : Filtration ℕ m := Filtration.induced Y hYm
  have had := hY.adapted
  have hm : ∀ n, Measurable (Y n) := hYm
  have hzero : 𝓕 0 = MeasurableSpace.comap (Y 0) inferInstance :=
    induced_zero_eq_comap hm
  have e : MeasurableSpace.comap (fun ω (n : ℕ) ↦ Y n ω - Y 0 ω) inferInstance =
      ⨆ n : ℕ, MeasurableSpace.comap (fun ω ↦ Y n ω - Y 0 ω) inferInstance := by
    change MeasurableSpace.comap _ (⨆ n, MeasurableSpace.comap _ _) = _
    rw [MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    rfl
  have e2 : (⨆ n : ℕ, MeasurableSpace.comap (fun ω ↦ Y n ω - Y 0 ω) inferInstance) =
      ⨆ J : Finset ℕ, ⨆ n ∈ J, MeasurableSpace.comap (fun ω ↦ Y n ω - Y 0 ω) inferInstance := by
    rw [iSup_eq_iSup_finset]
  change Indep (MeasurableSpace.comap (fun ω (n : ℕ) ↦ Y n ω - Y 0 ω) inferInstance)
    (MeasurableSpace.comap (Y 0) inferInstance) P
  rw [e, e2]
  refine indep_iSup_of_directed_le (fun J ↦ ?_)
    (fun J ↦ iSup₂_le fun n _ ↦ ((hm n).sub (hm 0)).comap_le) (hzero ▸ 𝓕.le 0) ?_
  · have := indep_finset_sub hY hμ 0 J (fun r _ ↦ Nat.zero_le r)
    rwa [hzero] at this
  · intro I J
    exact ⟨I ∪ J, biSup_mono fun _ ↦ Finset.mem_union_left J,
      biSup_mono fun _ ↦ Finset.mem_union_right I⟩

end DiscreteIncrements

/-! ### Independence of `X - X 0` and `X 0` for a compound Poisson process -/

section IndepSubZero

variable {Ω : Type u} {S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [AddCommGroup S] [MeasurableSpace S] [MeasurableAdd₂ S] [MeasurableNeg S]

/-- [kallenberg2021], before Corollary 13.8: for a compound Poisson process, `X - X 0` and `X 0` are
independent. -/
theorem IsCompoundPoisson_indepFun_sub_zero {X : ℝ≥0 → Ω → S}
    (_hXm : ∀ t, Measurable (X t)) {Y : ℕ → Ω → S} {N : ℝ≥0 → Ω → ℕ}
    {q : Measure S} [IsProbabilityMeasure q] {c : ℝ≥0}
    (h : IsCompoundPoisson X Y N q c P) : IndepFun (fun ω t ↦ X t ω - X 0 ω) (X 0) P := by
  obtain ⟨κ, hκ, hpp⟩ := h
  haveI : IsMarkovKernel κ := hpp.isMarkovKernel
  have hκinv : AddInvariant κ := addInvariant_of_map_translate q hκ
  have hpow : ∀ n : ℕ, AddInvariant (κ ^ n) := fun n ↦ addInvariant_pow hκinv n
  have hindY : IndepFun (fun ω n ↦ Y n ω - Y 0 ω) (Y 0) P :=
    indep_process_sub_zero_nat hpp.measurable_chain hpp.chain (fun s t _ ↦ hpow (t - s))
  let Yseq : Ω → (ℕ → S) := fun ω n ↦ Y n ω
  let Nseq : Ω → (ℝ≥0 → ℕ) := fun ω t ↦ N t ω
  let W : Ω → (ℕ → S) := fun ω n ↦ Y n ω - Y 0 ω
  have hNm : ∀ t, Measurable (N t) := hpp.isPoissonCounting.measurable
  have hYseq_meas : Measurable Yseq := measurable_pi_iff.2 hpp.measurable_chain
  have hNseq_meas : Measurable Nseq := measurable_pi_iff.2 hNm
  have hYN : IndepFun Yseq Nseq P := hpp.indepFun
  have hφ : Measurable fun y : ℕ → S ↦ fun n ↦ y n - y 0 := by
    refine measurable_pi_iff.2 fun n ↦ ?_
    exact (measurable_pi_apply n).sub (measurable_pi_apply 0)
  have hWN : IndepFun W Nseq P := hYN.comp hφ measurable_id
  have hψ : Measurable fun y : ℕ → S ↦ (y 0, fun n ↦ y n - y 0) := by
    exact (measurable_pi_apply 0).prodMk hφ
  have hYW_N : IndepFun (fun ω ↦ (Y 0 ω, W ω)) Nseq P := by
    have h := hYN.comp hψ measurable_id
    simpa [Function.comp_def, hψ, W, Yseq] using h
  have hA_m : MeasurableSpace.comap (Y 0) inferInstance ≤ m :=
    (hpp.measurable_chain 0).comap_le
  have hB_m : MeasurableSpace.comap W inferInstance ≤ m := by
    have hWm : Measurable[m] W := by
      change Measurable[m] fun ω n ↦ Y n ω - Y 0 ω
      exact measurable_pi_iff.2 fun n ↦ (hpp.measurable_chain n).sub (hpp.measurable_chain 0)
    exact hWm.comap_le
  have hD_m : MeasurableSpace.comap Nseq inferInstance ≤ m := hNseq_meas.comap_le
  have hA_B : Indep (MeasurableSpace.comap (Y 0) inferInstance)
      (MeasurableSpace.comap W inferInstance) P := hindY.symm
  have hpair : MeasurableSpace.comap (fun ω ↦ (Y 0 ω, W ω)) inferInstance =
      MeasurableSpace.comap (Y 0) inferInstance ⊔ MeasurableSpace.comap W inferInstance :=
    MeasurableSpace.comap_prodMk (Y 0) W
  have hD_AB : Indep (MeasurableSpace.comap Nseq inferInstance)
      (MeasurableSpace.comap (Y 0) inferInstance ⊔ MeasurableSpace.comap W inferInstance) P := by
    have h := hYW_N.symm
    change Indep (MeasurableSpace.comap Nseq inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (Y 0 ω, W ω)) inferInstance) P at h
    rwa [hpair] at h
  have hD_A : Indep (MeasurableSpace.comap Nseq inferInstance)
      (MeasurableSpace.comap (Y 0) inferInstance) P :=
    indep_of_indep_of_le_right hD_AB le_sup_left
  have hBA_D : Indep (MeasurableSpace.comap W inferInstance)
      (MeasurableSpace.comap Nseq inferInstance ⊔ MeasurableSpace.comap (Y 0) inferInstance) P := by
    have h := indep_sup_left_discrete hD_m hA_m hB_m hD_AB hA_B
    exact h.symm
  have hA_BD : Indep (MeasurableSpace.comap (Y 0) inferInstance)
      (MeasurableSpace.comap W inferInstance ⊔ MeasurableSpace.comap Nseq inferInstance) P := by
    have h := indep_sup_left_discrete hB_m hD_m hA_m hBA_D hD_A
    exact h.symm
  let Z : Ω → (ℝ≥0 → S) := fun ω t ↦ Y (N t ω) ω - Y 0 ω
  have hEval : Measurable fun p : (ℕ → S) × ℕ ↦ p.1 p.2 :=
    measurable_family_nat (f := fun n (y : ℕ → S) ↦ y n) fun n ↦ measurable_pi_apply n
  have hWm : Measurable[MeasurableSpace.comap W inferInstance ⊔
      MeasurableSpace.comap Nseq inferInstance] W :=
    (comap_measurable (f := W) (m := inferInstance)).mono le_sup_left le_rfl
  have hNmeas : Measurable[MeasurableSpace.comap W inferInstance ⊔
      MeasurableSpace.comap Nseq inferInstance] Nseq :=
    (comap_measurable (f := Nseq) (m := inferInstance)).mono le_sup_right le_rfl
  have hEvalTime : Measurable fun p : (ℕ → S) × (ℝ≥0 → ℕ) ↦
      fun t : ℝ≥0 ↦ p.1 (p.2 t) := by
    refine measurable_pi_iff.2 fun t ↦ ?_
    exact hEval.comp (measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd))
  have hZmeasBD : Measurable[MeasurableSpace.comap W inferInstance ⊔
      MeasurableSpace.comap Nseq inferInstance] Z :=
    hEvalTime.comp (hWm.prodMk hNmeas)
  have hZle : MeasurableSpace.comap Z inferInstance ≤
      MeasurableSpace.comap W inferInstance ⊔ MeasurableSpace.comap Nseq inferInstance :=
    hZmeasBD.comap_le
  have hA_Z : Indep (MeasurableSpace.comap (Y 0) inferInstance)
      (MeasurableSpace.comap Z inferInstance) P :=
    indep_of_indep_of_le_right hA_BD hZle
  have hZY0 : IndepFun Z (Y 0) P := by
    change Indep (MeasurableSpace.comap Z inferInstance)
      (MeasurableSpace.comap (Y 0) inferInstance) P
    exact hA_Z.symm
  have haeX : (fun ω t ↦ X t ω - X 0 ω) =ᵐ[P] Z := by
    filter_upwards [hpp.ae_eq, hpp.isPoissonCounting.zero_ae] with ω hX hN
    funext t
    simp [Z, hX t, hX 0, hN]
  have hae0 : (fun ω ↦ X 0 ω) =ᵐ[P] (Y 0) := by
    filter_upwards [hpp.ae_eq, hpp.isPoissonCounting.zero_ae] with ω hX hN
    simpa [hN] using hX 0
  exact hZY0.congr haeX.symm hae0.symm

end IndepSubZero

/-! ### The implications around Corollary 13.8 -/

section CompoundTFae

variable {Ω : Type u} {S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [AddCommGroup S] [MeasurableSpace S] [MeasurableAdd₂ S] [MeasurableNeg S]

private theorem compoundPoisson_p1_to_p2 [StandardBorelSpace S] {X : ℝ≥0 → Ω → S}
    (hXm : ∀ t, Measurable (X t))
    (h1 : ∃ (μ : ℝ≥0 → Kernel S S) (α : Kernel S S), HasRateKernel μ α ∧
      (∀ x B, MeasurableSet B → α x B = α 0 {y | y + x ∈ B}) ∧
      HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P) :
    HasStationaryIncrements X P ∧ ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance)
        (Filtration.induced X hXm s) P := by
  obtain ⟨μ, α, hα, hinv, hT⟩ := h1
  have hαinv : AddInvariant α := hinv
  have hμtr_all : ∀ a : S, μ = fun t ↦ kernelTranslate a (μ t) := by
    intro a
    have hαtr : kernelTranslate a α = α := kernelTranslate_eq_of_addInvariant hαinv a
    have htr : HasRateKernel (fun t ↦ kernelTranslate a (μ t)) α := by
      have h := hasRateKernel_kernelTranslate a hα
      rwa [hαtr] at h
    exact HasRateKernel_semigroup_unique hα htr
  have hμinv : ∀ t : ℝ≥0, AddInvariant (μ t) := by
    intro t
    exact addInvariant_of_kernelTranslate_eq fun a ↦ (congrFun (hμtr_all a) t).symm
  have hμinv' : ∀ s t : ℝ≥0, s ≤ t → AddInvariant (μ (t - s)) :=
    fun s t _ ↦ hμinv (t - s)
  refine ⟨?_, ?_⟩
  · intro s t h
    have hs := map_sub_eq_of_hasTransitionKernels hT hμinv' (le_self_add : s ≤ s + h)
    have ht := map_sub_eq_of_hasTransitionKernels hT hμinv' (le_self_add : t ≤ t + h)
    have hs' : P.map (fun ω ↦ X (s + h) ω - X s ω) = μ h 0 := by
      simpa [add_tsub_cancel_left] using hs
    have ht' : P.map (fun ω ↦ X (t + h) ω - X t ω) = μ h 0 := by
      simpa [add_tsub_cancel_left] using ht
    have hms : Measurable fun ω ↦ X (s + h) ω - X s ω := (hXm (s + h)).sub (hXm s)
    have hmt : Measurable fun ω ↦ X (t + h) ω - X t ω := (hXm (t + h)).sub (hXm t)
    exact ⟨hms.aemeasurable, hmt.aemeasurable, hs'.trans ht'.symm⟩
  · intro s t hst
    exact indep_sub_of_hasTransitionKernels hT hμinv' hst

private theorem compoundPoisson_p2_to_p1 [StandardBorelSpace S] {X : ℝ≥0 → Ω → S}
    (hXm : ∀ t, Measurable (X t))
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω)
    (h2 : HasStationaryIncrements X P ∧ ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance)
        (Filtration.induced X hXm s) P) :
    ∃ (μ : ℝ≥0 → Kernel S S) (α : Kernel S S), HasRateKernel μ α ∧
      (∀ x B, MeasurableSet B → α x B = α 0 {y | y + x ∈ B}) ∧
      HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P := by
  classical
  let W : ℝ≥0 → Ω → S := fun t ω ↦ X t ω - X 0 ω
  have hWm : ∀ t : ℝ≥0, Measurable (W t) := fun t ↦ (hXm t).sub (hXm 0)
  have hadaptedX : Adapted (Filtration.induced X hXm) X :=
    (Kallenberg.Internal.Markov.Filtration_induced_le_iff hXm).1 le_rfl
  have hfutureX : HasIndepFutureIncrements X (Filtration.induced X hXm) P :=
    Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le.2 ⟨hadaptedX, h2.2⟩
  let 𝓕W : Filtration ℝ≥0 m := Filtration.induced W hWm
  have h𝓕W_le : 𝓕W ≤ Filtration.induced X hXm := by
    intro s
    refine iSup₂_le fun r hr ↦ ?_
    have hmr : Measurable[Filtration.induced X hXm s] (X r) :=
      (hadaptedX r).mono ((Filtration.induced X hXm).mono hr) le_rfl
    have hm0 : Measurable[Filtration.induced X hXm s] (X 0) :=
      (hadaptedX 0).mono ((Filtration.induced X hXm).mono (zero_le : (0 : ℝ≥0) ≤ s)) le_rfl
    refine Measurable.comap_le ?_
    change Measurable[Filtration.induced X hXm s] (fun ω ↦ X r ω - X 0 ω)
    exact hmr.sub hm0
  have hWfuture : HasIndepFutureIncrements W 𝓕W P := by
    refine Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le.2 ⟨?_, ?_⟩
    · exact (Kallenberg.Internal.Markov.Filtration_induced_le_iff hWm).1 le_rfl
    · intro s t hst
      have hstep := (Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le.1 hfutureX).2
        s t hst
      have hstepW : Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance)
          (Filtration.induced X hXm s) P := by
        simpa [W] using hstep
      exact indep_of_indep_of_le_right hstepW (h𝓕W_le s)
  let μ : ℝ≥0 → Kernel S S :=
    fun u ↦ (translateKernel W P).map (fun y : ℝ≥0 → S ↦ y u)
  have hμ_apply (u : ℝ≥0) (x : S) : μ u x = P.map (fun ω ↦ x + W u ω) := by
    have htr := Kallenberg.Internal.Brownian.translateKernel_apply (P := P) (X := W) hWm x
    change ((translateKernel W P).map
      (fun y : ℝ≥0 → S ↦ y u)) x = _
    rw [Kernel.map_apply _ (measurable_pi_apply u), htr,
      Measure.map_map (measurable_pi_apply u)
        (measurable_pi_iff.2 fun t ↦ (hWm t).const_add x)]
    rfl
  have hμmk (u : ℝ≥0) : IsMarkovKernel (μ u) := by
    refine ⟨fun x ↦ ?_⟩
    rw [hμ_apply u x]
    exact (Measure.isProbabilityMeasure_map_iff
      ((hWm u).const_add x).aemeasurable).2 inferInstance
  have hμinv (u : ℝ≥0) : AddInvariant (μ u) := by
    intro x B hB
    rw [hμ_apply u x, hμ_apply u 0,
      Measure.map_apply ((hWm u).const_add x) hB]
    change P ((fun ω ↦ x + W u ω) ⁻¹' B) =
      (P.map (fun ω ↦ 0 + W u ω)) ((fun y : S ↦ y + x) ⁻¹' B)
    rw [Measure.map_apply ((hWm u).const_add 0) ((measurable_add_const_right x) hB)]
    congr 1
    ext ω
    simp only [Set.mem_preimage, zero_add]
    rw [add_comm x (W u ω)]
  have hWstat : ∀ s t : ℝ≥0, s ≤ t →
      P.map (fun ω ↦ W t ω - W s ω) = P.map (fun ω ↦ W (t - s) ω) := by
    intro s t hst
    have h := h2.1 s 0 (t - s)
    have hs : s + (t - s) = t := add_tsub_cancel_of_le hst
    have hXlaw : P.map (fun ω ↦ X t ω - X s ω) = P.map (fun ω ↦ W (t - s) ω) := by
      simpa [hs, W] using h.map_eq
    have hWeq : (fun ω ↦ W t ω - W s ω) = fun ω ↦ X t ω - X s ω := by
      funext ω
      simp only [W]
      exact sub_sub_sub_cancel_right (X t ω) (X s ω) (X 0 ω)
    rw [hWeq]
    exact hXlaw
  have hWx (x : S) : HasTransitionKernels (fun t ω ↦ x + W t ω) 𝓕W
      (fun s t ↦ μ (t - s)) P := by
    simpa [μ] using Kallenberg.Internal.Brownian.hasTransitionKernels_const_add hWfuture hWstat x
  have hμadd : ∀ s t : ℝ≥0, μ (s + t) = μ t ∘ₖ μ s := by
    intro s t
    refine Kernel.ext fun x ↦ Measure.ext fun B hB ↦ ?_
    let U : Ω → S := fun ω ↦ W s ω
    let V : Ω → S := fun ω ↦ W (s + t) ω - W s ω
    have hUmeas : Measurable U := hWm s
    have hVmeas : Measurable V := (hWm (s + t)).sub (hWm s)
    have hVlaw : P.map V = P.map (fun ω ↦ W t ω) := by
      have h := hWstat s (s + t) (le_self_add : s ≤ s + t)
      simpa [V, add_tsub_cancel_left] using h
    have hindV : Indep (MeasurableSpace.comap V inferInstance) (𝓕W s) P := by
      have hstep := (Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le.1 hWfuture).2
        s (s + t) (le_self_add : s ≤ s + t)
      simpa [V] using hstep
    have hWadapted : Adapted 𝓕W W :=
      (Kallenberg.Internal.Markov.Filtration_induced_le_iff hWm).1 le_rfl
    have hcomapU_le : MeasurableSpace.comap U inferInstance ≤ 𝓕W s := by
      simpa [U] using (hWadapted s).comap_le
    have hindUV : IndepFun U V P :=
      (indep_of_indep_of_le_right hindV hcomapU_le).symm
    have hprod := hindUV.map_prod_eq_prod_map_map hUmeas.aemeasurable hVmeas.aemeasurable
    have hf_meas : Measurable fun y : S ↦ P.map (fun ω ↦ W t ω) {z : S | y + z ∈ B} := by
      have h1 : Measurable fun y : S ↦ (P.map (fun ω ↦ W t ω)).map (fun z : S ↦ z + y) := by
        haveI nodeC13CompoundWtProb : IsProbabilityMeasure (P.map (fun ω ↦ W t ω)) :=
          (Measure.isProbabilityMeasure_map_iff (hWm t).aemeasurable).2 inferInstance
        exact measurable_map_add_const (P.map (fun ω ↦ W t ω))
      have h2meas : Measurable fun ν : Measure S ↦ ν B := Measure.measurable_coe hB
      have hfun : (fun y : S ↦ P.map (fun ω ↦ W t ω) {z : S | y + z ∈ B}) =
          fun y : S ↦ ((P.map (fun ω ↦ W t ω)).map (fun z : S ↦ z + y)) B := by
        funext y
        rw [Measure.map_apply (measurable_add_const_right y) hB]
        congr 1
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_preimage]
        constructor <;> intro h <;> simpa [add_comm] using h
      rw [hfun]
      simpa only [Function.comp_def] using h2meas.comp h1
    have hf_shift_meas : Measurable fun u : S ↦
        P.map (fun ω ↦ W t ω) {z : S | (x + u) + z ∈ B} :=
      hf_meas.comp (measurable_add_const_left x)
    have hμt (y : S) : μ t y B = P.map (fun ω ↦ W t ω) {z : S | y + z ∈ B} := by
      rw [hμ_apply t y, Measure.map_apply ((hWm t).const_add y) hB]
      change P ((fun ω ↦ y + W t ω) ⁻¹' B) =
        (P.map (fun ω ↦ W t ω)) ((fun z : S ↦ y + z) ⁻¹' B)
      rw [Measure.map_apply (hWm t) ((measurable_add_const_left y) hB)]
      rfl
    have hRHS : (μ t ∘ₖ μ s) x B =
        ∫⁻ u, P.map (fun ω ↦ W t ω) {z : S | (x + u) + z ∈ B} ∂(P.map U) := by
      calc
        (μ t ∘ₖ μ s) x B = ∫⁻ y, μ t y B ∂(μ s x) := by
          rw [Kernel.comp_apply, Measure.bind_apply hB (μ t).aemeasurable]
        _ = ∫⁻ y, P.map (fun ω ↦ W t ω) {z : S | y + z ∈ B}
              ∂(P.map (fun ω ↦ x + W s ω)) := by
          rw [hμ_apply s x]
          exact lintegral_congr fun y ↦ hμt y
        _ = ∫⁻ ω, P.map (fun ω ↦ W t ω) {z : S | (x + W s ω) + z ∈ B} ∂P := by
          rw [lintegral_map hf_meas ((hWm s).const_add x)]
        _ = ∫⁻ u, P.map (fun ω ↦ W t ω) {z : S | (x + u) + z ∈ B} ∂(P.map U) := by
          rw [← lintegral_map hf_shift_meas hUmeas]
    let T : Set (S × S) := {p | (x + p.1) + p.2 ∈ B}
    have hT : MeasurableSet T :=
      (((measurable_add_const_left x).comp measurable_fst).add measurable_snd) hB
    have hprod_int :
        ∫⁻ u, P.map (fun ω ↦ W t ω) {z : S | (x + u) + z ∈ B} ∂(P.map U) =
          P {ω | (x + W s ω) + V ω ∈ B} := by
      calc
        (∫⁻ u, P.map (fun ω ↦ W t ω) {z : S | (x + u) + z ∈ B} ∂(P.map U))
            = ∫⁻ u, P.map V {z : S | (x + u) + z ∈ B} ∂(P.map U) := by rw [hVlaw]
        _ = ((P.map U).prod (P.map V)) T := by
          rw [Measure.prod_apply hT]
          rfl
        _ = (P.map (fun ω ↦ (U ω, V ω))) T := by rw [hprod]
        _ = P ((fun ω ↦ (U ω, V ω)) ⁻¹' T) :=
          Measure.map_apply (hUmeas.prodMk hVmeas) hT
        _ = P {ω | (x + W s ω) + V ω ∈ B} := rfl
    have hleft : μ (s + t) x B = P {ω | (x + W s ω) + V ω ∈ B} := by
      rw [hμ_apply (s + t) x, Measure.map_apply ((hWm (s + t)).const_add x) hB]
      congr 1
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have hv : (x + W s ω) + V ω = x + W (s + t) ω := by
        simp only [V]
        abel
      rw [hv]
    exact hleft.trans (hprod_int.symm.trans hRHS.symm)
  have hμsem : Kernel.IsTransitionSemigroup μ := by
    refine ⟨fun t ↦ hμmk t, ?_, hμadd⟩
    refine Kernel.ext fun x ↦ Measure.ext fun B hB ↦ ?_
    rw [hμ_apply 0 x, Measure.map_apply ((hWm 0).const_add x) hB, Kernel.id_apply]
    have hconst : (fun ω ↦ x + W 0 ω) = fun _ ↦ x := by
      funext ω
      simp [W]
    rw [hconst]
    by_cases hx : x ∈ B
    · simp [hx, Measure.dirac_apply' _ hB]
    · simp [hx, Measure.dirac_apply' _ hB]
  have h0x (x : S) : P.map (fun ω ↦ x + W 0 ω) = Measure.dirac x := by
    have hconst : (fun ω ↦ x + W 0 ω) = fun _ ↦ x := by
      funext ω
      simp [W]
    rw [hconst, Measure.map_const, measure_univ, one_smul]
  have hpx (x : S) : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ x + W t ω := by
    filter_upwards [hj] with ω hω
    have hW : IsPureJumpPath fun t ↦ W t ω := by
      simpa [W] using isPureJumpPath_sub_const hω (X 0 ω)
    have hfun : (fun t ↦ x + W t ω) = fun t ↦ W t ω + x := by
      funext t
      exact add_comm x (W t ω)
    rw [hfun]
    exact isPureJumpPath_add_const hW x
  obtain ⟨Q, hQ⟩ := exists_isPureJumpFamily hμsem
    (Ω := fun _ : S ↦ Ω) (m := fun _ : S ↦ m) (P := fun _ : S ↦ P)
    (𝓕 := fun _ : S ↦ 𝓕W) (X := fun (x : S) (t : ℝ≥0) (ω : Ω) ↦ x + W t ω)
    (fun x ↦ hWx x) (fun x ↦ h0x x) (fun x ↦ hpx x)
  obtain ⟨α, ⟨hα, -⟩, -⟩ := existsUnique_hasRateKernel hQ
  have hαtr : ∀ a : S, kernelTranslate a α = α := by
    intro a
    have hrate : HasRateKernel μ (kernelTranslate a α) := by
      have h := hasRateKernel_kernelTranslate a hα
      have hμeq : (fun t ↦ kernelTranslate a (μ t)) = μ := by
        funext t
        exact kernelTranslate_eq_of_addInvariant (hμinv t) a
      rwa [hμeq] at h
    exact (HasRateKernel_properties hα).2.2 (kernelTranslate a α) hrate
  have hinv : ∀ x B, MeasurableSet B → α x B = α 0 {y | y + x ∈ B} :=
    addInvariant_of_kernelTranslate_eq hαtr
  have hT : HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P := by
    refine ⟨hadaptedX, fun s t hst ↦ hμmk (t - s), fun s t hst B hB ↦ ?_⟩
    have hVlaw : P.map (fun ω ↦ X t ω - X s ω) = P.map (fun ω ↦ W (t - s) ω) := by
      have hstat := h2.1 s 0 (t - s)
      have hs : s + (t - s) = t := add_tsub_cancel_of_le hst
      simpa [hs, W] using hstat.map_eq
    have hκ : ∀ z : S, μ (t - s) z =
        (P.map fun ω ↦ X t ω - X s ω).map (fun y : S ↦ z + y) := by
      intro z
      calc
        μ (t - s) z = P.map (fun ω ↦ z + W (t - s) ω) := hμ_apply (t - s) z
        _ = (P.map (fun ω ↦ W (t - s) ω)).map (fun y : S ↦ z + y) := by
              rw [Measure.map_map (measurable_add_const_left z) (hWm (t - s))]
              rfl
        _ = (P.map (fun ω ↦ X t ω - X s ω)).map (fun y : S ↦ z + y) := by rw [← hVlaw]
    haveI nodeC13CompoundMuMarkov : IsMarkovKernel (μ (t - s)) := hμmk (t - s)
    have hmain := condProb_add_of_indep_node (P := P) ((Filtration.induced X hXm).le s)
      (hadaptedX s) ((hXm t).sub (hXm s)) (h2.2 s t hst) (μ (t - s)) hκ hB
    have hfun : (fun ω ↦ X s ω + (X t - X s) ω) = fun ω ↦ X t ω := by
      funext ω
      change X s ω + (X t ω - X s ω) = X t ω
      abel
    rwa [hfun] at hmain
  exact ⟨μ, α, hα, hinv, hT⟩

omit [MeasurableNeg S] in
/-- Direction (iii) ⇒ (i) of [kallenberg2021], Corollary 13.8: pulling back a compound Poisson
representation and using its invariant rate kernel gives an invariant rate kernel and transition
kernels on the original space. -/
theorem compoundPoisson_p3_to_p1 [StandardBorelSpace S] {X : ℝ≥0 → Ω → S}
    (hXm : ∀ t, Measurable (X t))
    (h3 : ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
      (Y : ℕ → Ω' → S) (N : ℝ≥0 → Ω' → ℕ) (q : Measure S) (c : ℝ≥0),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IsProbabilityMeasure q ∧ IsCompoundPoisson (fun t ↦ X t ∘ π) Y N q c P') :
    ∃ (μ : ℝ≥0 → Kernel S S) (α : Kernel S S), HasRateKernel μ α ∧
      (∀ x B, MeasurableSet B → α x B = α 0 {y | y + x ∈ B}) ∧
      HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P := by
  obtain ⟨Ω', m', P', π, Y, N, q, c, hP', hπ, -, -, hcp⟩ := h3
  obtain ⟨κ, hκ, hpp⟩ := hcp
  have hX'm : ∀ t, Measurable fun ω' ↦ X t (π ω') := fun t ↦ (hXm t).comp hπ.measurable
  obtain ⟨-, μ, α, hα, hαform, -, hT'⟩ := hasRateKernel_of_isPseudoPoisson hX'm hpp
  have hT : HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P := by
    refine Kallenberg.Internal.Markov.hasTransitionKernels_induced_of_map hXm ?_
    have h1 := Kallenberg.Internal.Markov.hasTransitionKernels_eval_map hT'
    have hXpath : Measurable fun ω : Ω ↦ fun t : ℝ≥0 ↦ X t ω := Measurable.of_eval hXm
    have h2 : P'.map (fun ω' t ↦ X t (π ω')) = P.map (fun ω t ↦ X t ω) := by
      calc P'.map (fun ω' t ↦ X t (π ω'))
          = P'.map ((fun ω t ↦ X t ω) ∘ π) := rfl
        _ = (P'.map π).map (fun ω t ↦ X t ω) :=
              (Measure.map_map (g := fun ω : Ω ↦ fun t : ℝ≥0 ↦ X t ω) (f := π)
                hXpath hπ.measurable).symm
        _ = P.map (fun ω t ↦ X t ω) := by rw [hπ.map_eq]
    rwa [h2] at h1
  have hcinv : ∀ x B, MeasurableSet B → α x B = α 0 {y | y + x ∈ B} := by
    intro x B hB
    have hBx : MeasurableSet (B \ {x}) := hB.diff (measurableSet_singleton x)
    have hC : MeasurableSet {y : S | y + x ∈ B} := (measurable_add_const_right x) hB
    have hC0 : MeasurableSet ({y : S | y + x ∈ B} \ {0}) :=
      hC.diff (measurableSet_singleton 0)
    have hpre : (fun y : S ↦ y + x) ⁻¹' (B \ {x}) = {y : S | y + x ∈ B} \ {0} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hy, hne⟩
        exact ⟨hy, fun h0 ↦ hne (by rw [h0]; exact zero_add x)⟩
      · rintro ⟨hy, h0⟩
        exact ⟨hy, fun hne ↦ h0 (by simpa using congrArg (· - x) hne)⟩
    have hκ0 : κ 0 = q := by simpa using hκ 0
    calc
      α x B = (c : ℝ≥0∞) * κ x (B \ {x}) := hαform x B hB
      _ = (c : ℝ≥0∞) * κ 0 ({y : S | y + x ∈ B} \ {0}) := by
            rw [hκ x, hκ0, Measure.map_apply (measurable_add_const_right x) hBx]
            rw [hpre]
      _ = (c : ℝ≥0∞) * q ({y : S | y + x ∈ B} \ {0}) := by rw [hκ0]
      _ = α 0 {y : S | y + x ∈ B} := by
            rw [hαform 0 {y : S | y + x ∈ B} hC, hκ0]
  exact ⟨μ, α, hα, hcinv, hT⟩

omit [MeasurableNeg S] in
/-- Direction (i) ⇒ (iii) of [kallenberg2021], Corollary 13.8: an invariant rate kernel is bounded,
so 13.7 gives a pseudo-Poisson representation, and invariance identifies its jump kernel as a
translate of a fixed probability law. -/
theorem compoundPoisson_p1_to_p3 [StandardBorelSpace S] {X : ℝ≥0 → Ω → S}
    (hXm : ∀ t, Measurable (X t))
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω)
    (h1 : ∃ (μ : ℝ≥0 → Kernel S S) (α : Kernel S S), HasRateKernel μ α ∧
      (∀ x B, MeasurableSet B → α x B = α 0 {y | y + x ∈ B}) ∧
      HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S)
      (N : ℝ≥0 → Ω' → ℕ) (q : Measure S) (c : ℝ≥0), IsProbabilityMeasure P' ∧
        MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsProbabilityMeasure q ∧
          IsCompoundPoisson (fun t ↦ X t ∘ π) Y N q c P' := by
  obtain ⟨μ, α, hα, hinv, hT⟩ := h1
  have hfin := (HasRateKernel_properties hα).1
  let c : ℝ≥0 := (α 0 Set.univ).toNNReal + 1
  have hcpos : 0 < c := by positivity
  have hbdd : ∀ x, α x Set.univ ≤ (c : ℝ≥0∞) := by
    intro x
    have hx : α x Set.univ = α 0 Set.univ := by
      rw [hinv x Set.univ MeasurableSet.univ]
      simp
    rw [hx]
    have hfin0 : α 0 Set.univ ≠ ⊤ := (hfin 0).ne
    calc α 0 Set.univ = ((α 0 Set.univ).toNNReal : ℝ≥0∞) :=
          (ENNReal.coe_toNNReal hfin0).symm
      _ ≤ (c : ℝ≥0∞) := by
          rw [ENNReal.coe_le_coe]
          exact le_add_right le_rfl
  obtain ⟨κ, hform, Ω', m', P', π, Y, N, hP', hπ, hsurj, hpp⟩ :=
    exists_isPseudoPoisson hα hT hj hcpos hbdd
  haveI : IsMarkovKernel κ := hpp.isMarkovKernel
  let q : Measure S := κ 0
  have hq : IsProbabilityMeasure q := inferInstance
  have hc0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast ne_of_gt hcpos
  have hcne : (c : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hdiff : ∀ x B, MeasurableSet B →
      κ x (B \ {x}) = κ 0 ({y : S | y + x ∈ B} \ {0}) := by
    intro x B hB
    have hBx : MeasurableSet (B \ {x}) := hB.diff (measurableSet_singleton x)
    have hC : MeasurableSet {y : S | y + x ∈ B} := (measurable_add_const_right x) hB
    have hC0 : MeasurableSet ({y : S | y + x ∈ B} \ {0}) :=
      hC.diff (measurableSet_singleton 0)
    have h1 : (c : ℝ≥0∞) * κ x (B \ {x}) =
        (c : ℝ≥0∞) * κ 0 ({y : S | y + x ∈ B} \ {0}) := by
      rw [← hform x B hB, ← hform 0 {y : S | y + x ∈ B} hC]
      exact hinv x B hB
    have h := congrArg (fun z : ℝ≥0∞ ↦ (c : ℝ≥0∞)⁻¹ * z) h1
    simpa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hcne, one_mul] using h
  have hatom : ∀ x : S, κ x {x} = κ 0 {0} := by
    intro x
    have htot : κ x (Set.univ \ {x}) = κ 0 (Set.univ \ {0}) := by
      simpa using hdiff x Set.univ MeasurableSet.univ
    have hunion (μ : Measure S) [IsProbabilityMeasure μ] (a : S) :
        μ {a} + μ (Set.univ \ {a}) = 1 := by
      have hd : Disjoint ({a} : Set S) (Set.univ \ {a}) := by
        rw [Set.disjoint_left]; intro y hy hy'; exact hy'.2 hy
      rw [← measure_union hd (by simp)]
      have hu : ({a} : Set S) ∪ (Set.univ \ {a}) = Set.univ := by
        ext y; by_cases hy : y = a <;> simp [hy]
      rw [hu, measure_univ]
    have hx1 := hunion (κ x) x
    have h01 := hunion (κ 0) 0
    rw [← htot] at h01
    have hfinC : κ x (Set.univ \ {x}) ≠ ⊤ := by
      have hle : κ x (Set.univ \ {x}) ≤ 1 := by
        rw [← hx1]
        exact le_add_left le_rfl
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
    exact WithTop.add_right_cancel hfinC (hx1.trans h01.symm)
  have hpre_diff : ∀ (x : S) (B : Set S),
      (fun y : S ↦ y + x) ⁻¹' (B \ {x}) = {y : S | y + x ∈ B} \ {0} := by
    intro x B
    ext y
    simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hy, hne⟩
      exact ⟨hy, fun h0 ↦ hne (by rw [h0]; exact zero_add x)⟩
    · rintro ⟨hy, h0⟩
      exact ⟨hy, fun hne ↦ h0 (by simpa using congrArg (· - x) hne)⟩
  have hκmap : ∀ x : S, κ x = q.map (fun y : S ↦ y + x) := by
    intro x
    refine Measure.ext fun B hB ↦ ?_
    change κ x B = (κ 0).map (fun y : S ↦ y + x) B
    rw [Measure.map_apply (measurable_add_const_right x) hB]
    by_cases hxB : x ∈ B
    · have hB' : MeasurableSet (B \ {x}) := hB.diff (measurableSet_singleton x)
      have hC : MeasurableSet {y : S | y + x ∈ B} := (measurable_add_const_right x) hB
      have hC0 : MeasurableSet ({y : S | y + x ∈ B} \ {0}) :=
        hC.diff (measurableSet_singleton 0)
      have hBsplit : B = (B \ {x}) ∪ {x} := by
        ext y
        by_cases hy : y = x <;> simp [hy, hxB]
      have hCsplit : {y : S | y + x ∈ B} = ({y : S | y + x ∈ B} \ {0}) ∪ {0} := by
        ext y
        by_cases hy : y = 0
        · subst hy; simp [hxB]
        · simp [hy]
      have hdisjB : Disjoint (B \ {x}) {x} := by
        rw [Set.disjoint_left]; intro y hy hyx; exact hy.2 hyx
      have hdisjC : Disjoint ({y : S | y + x ∈ B} \ {0}) {0} := by
        rw [Set.disjoint_left]; intro y hy hy0; exact hy.2 hy0
      calc
        κ x B = κ x ((B \ {x}) ∪ {x}) := congrArg (κ x) hBsplit
        _ = κ x (B \ {x}) + κ x {x} := measure_union hdisjB (measurableSet_singleton x)
        _ = κ 0 ({y : S | y + x ∈ B} \ {0}) + κ 0 {0} := by
              rw [hdiff x B hB, hatom x]
        _ = κ 0 (({y : S | y + x ∈ B} \ {0}) ∪ {0}) :=
              (measure_union hdisjC (measurableSet_singleton 0)).symm
        _ = κ 0 {y : S | y + x ∈ B} := congrArg (κ 0) hCsplit.symm
        _ = κ 0 ((fun y : S ↦ y + x) ⁻¹' B) := rfl
    · have hxB' : B \ {x} = B := by ext y; simp [hxB]
      have hC0 : {y : S | y + x ∈ B} \ {0} = {y : S | y + x ∈ B} := by
        ext y
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        constructor
        · exact fun h => h.1
        · intro hy
          refine ⟨hy, ?_⟩
          intro h0
          subst h0
          exact hxB (by simpa using hy)
      calc
        κ x B = κ x (B \ {x}) := by rw [hxB']
        _ = κ 0 ({y : S | y + x ∈ B} \ {0}) := hdiff x B hB
        _ = κ 0 {y : S | y + x ∈ B} := by rw [hC0]
        _ = κ 0 ((fun y : S ↦ y + x) ⁻¹' B) := rfl
  have hcp : IsCompoundPoisson (fun t ↦ X t ∘ π) Y N q c P' :=
    ⟨κ, hκmap, hpp⟩
  exact ⟨Ω', m', P', π, Y, N, q, c, hP', hπ, hsurj, hq, hcp⟩

/-- [kallenberg2021], Corollary 13.8, for a measurable Abelian group that is a standard Borel space:
for a pure jump-type process `X` in it, equivalent are: (i) `X` is Markov with an invariant rate
kernel, `α(x, B) = α(0, B - x)`; (ii) `X` has stationary increments, and `X_t - X_s` is independent
of `{X_r ; r ≤ s}` for `s ≤ t`; (iii) `X` is compound Poisson, on an extension of the probability
space. -/
theorem compoundPoisson_tfae {X : ℝ≥0 → Ω → S} [StandardBorelSpace S] (hXm : ∀ t, Measurable (X t))
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) :
    [∃ (μ : ℝ≥0 → Kernel S S) (α : Kernel S S), HasRateKernel μ α ∧
        (∀ x B, MeasurableSet B → α x B = α 0 {y | y + x ∈ B}) ∧
        HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P,
      HasStationaryIncrements X P ∧ ∀ s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance)
          (Filtration.induced X hXm s) P,
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S)
        (N : ℝ≥0 → Ω' → ℕ) (q : Measure S) (c : ℝ≥0), IsProbabilityMeasure P' ∧
          MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsProbabilityMeasure q ∧
            IsCompoundPoisson (fun t ↦ X t ∘ π) Y N q c P'].TFAE := by
  tfae_have 1 → 2 := compoundPoisson_p1_to_p2 hXm
  tfae_have 2 → 1 := compoundPoisson_p2_to_p1 hXm hj
  tfae_have 1 → 3 := compoundPoisson_p1_to_p3 hXm hj
  tfae_have 3 → 1 := compoundPoisson_p3_to_p1 hXm
  tfae_finish

end CompoundTFae

section CompoundCharacteristic

variable {S : Type*} [AddCommGroup S] [MeasurableSpace S] [MeasurableAdd₂ S] [MeasurableNeg S]

omit [MeasurableAdd₂ S] [MeasurableNeg S] in
/-- If two probability measures have characteristic measures `c q = c₁ q₁` outside `0`, with
`0 < c ≤ c₁`, then `q₁ = (c / c₁) q + (1 - c / c₁) δ_0`. -/
private theorem measure_eq_mix_of_characteristic (q q₁ : Measure S) [IsProbabilityMeasure q]
    [IsProbabilityMeasure q₁] {c c₁ : ℝ≥0} (hc₁ : 0 < c₁) (hle : c ≤ c₁)
    (hν : ∀ B, MeasurableSet B → (0 : S) ∉ B → c * q B = c₁ * q₁ B) :
    q₁ = (c / c₁) • q + (1 - c / c₁) • Measure.dirac (0 : S) := by
  refine Measure.ext fun B hB ↦ ?_
  have hq₁fin : q₁ B ≠ ∞ := measure_ne_top q₁ B
  have hmixfin : ((c / c₁) • q + (1 - c / c₁) • Measure.dirac (0 : S)) B ≠ ∞ := by
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
    exact ENNReal.add_ne_top.2
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top q B),
        ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)⟩
  have hmixreal : ((c / c₁) • q + (1 - c / c₁) • Measure.dirac (0 : S)).real B =
      ((c / c₁ : ℝ≥0) : ℝ) * q.real B +
        ((1 - c / c₁ : ℝ≥0) : ℝ) * (Measure.dirac (0 : S)).real B := by
    rw [measureReal_add_apply, measureReal_nnreal_smul_apply,
      measureReal_nnreal_smul_apply]
  rw [← measureReal_eq_measureReal_iff (μ := q₁) (ν := (c / c₁) • q +
    (1 - c / c₁) • Measure.dirac (0 : S)) hq₁fin hmixfin]
  rw [hmixreal]
  by_cases h0 : (0 : S) ∈ B
  · have hdirac : (Measure.dirac (0 : S)).real B = 1 := by
      rw [Measure.real, Measure.dirac_apply' _ hB, Set.indicator_of_mem h0]
      simp
    rw [hdirac, mul_one]
    have hcompl : (0 : S) ∉ Bᶜ := by simpa using h0
    have hνC_real : (c : ℝ) * q.real Bᶜ = (c₁ : ℝ) * q₁.real Bᶜ := by
      have h := congrArg ENNReal.toReal (hν Bᶜ hB.compl hcompl)
      simpa [Measure.real, ENNReal.toReal_mul, measure_ne_top] using h
    have hqC : q.real Bᶜ = 1 - q.real B := probReal_compl_eq_one_sub hB
    have hq₁C : q₁.real Bᶜ = 1 - q₁.real B := probReal_compl_eq_one_sub hB
    have hc₁R : (c₁ : ℝ) ≠ 0 := by positivity
    have hc₁posR : (0 : ℝ) < c₁ := by positivity
    have hraw : (c₁ : ℝ) * (1 - q₁.real B) = (c : ℝ) * (1 - q.real B) := by
      simpa [hqC, hq₁C] using hνC_real.symm
    have hq₁B : q₁.real B = (c : ℝ) / (c₁ : ℝ) * q.real B + (1 - (c : ℝ) / (c₁ : ℝ)) := by
      have htarget : (c₁ : ℝ) * q₁.real B = (c : ℝ) * q.real B + ((c₁ : ℝ) - (c : ℝ)) := by
        linarith
      have hdiv : q₁.real B =
          ((c : ℝ) * q.real B + ((c₁ : ℝ) - (c : ℝ))) / (c₁ : ℝ) := by
        rw [eq_div_iff hc₁R]
        linarith
      rw [hdiv]
      field_simp [hc₁R]
    have hle' : c / c₁ ≤ 1 := by
      exact (div_le_one hc₁).2 hle
    rw [NNReal.coe_div, NNReal.coe_sub hle', NNReal.coe_one]
    exact hq₁B
  · have hdirac : (Measure.dirac (0 : S)).real B = 0 := by
      rw [Measure.real, Measure.dirac_apply' _ hB, Set.indicator_of_notMem h0, ENNReal.toReal_zero]
    rw [hdirac, mul_zero, add_zero]
    have hνB_real : (c : ℝ) * q.real B = (c₁ : ℝ) * q₁.real B := by
      have h := congrArg ENNReal.toReal (hν B hB h0)
      simpa [Measure.real, ENNReal.toReal_mul, measure_ne_top] using h
    have hc₁R : (c₁ : ℝ) ≠ 0 := by positivity
    have hq₁B : q₁.real B = (c : ℝ) / (c₁ : ℝ) * q.real B := by
      field_simp [hc₁R]
      rw [mul_comm (q₁.real B) (c₁ : ℝ)]
      exact hνB_real.symm
    rw [NNReal.coe_div]
    exact hq₁B

omit [MeasurableNeg S] in
/-- The same mixture at the level of translation kernels. -/
private theorem kernel_eq_mix_of_characteristic {κ κ₁ : Kernel S S} {q q₁ : Measure S}
    [IsProbabilityMeasure q] [IsProbabilityMeasure q₁]
    (hκ : ∀ x, κ x = q.map fun y ↦ y + x)
    (hκ₁ : ∀ x, κ₁ x = q₁.map fun y ↦ y + x)
    {c c₁ : ℝ≥0} (hc₁ : 0 < c₁) (hle : c ≤ c₁)
    (hν : ∀ B, MeasurableSet B → (0 : S) ∉ B → c * q B = c₁ * q₁ B) :
    ∀ x, κ₁ x = (c / c₁) • κ x + (1 - c / c₁) • Measure.dirac x := by
  have hmix := measure_eq_mix_of_characteristic q q₁ hc₁ hle hν
  intro x
  calc
    κ₁ x = q₁.map (fun y ↦ y + x) := hκ₁ x
    _ = ((c / c₁) • q + (1 - c / c₁) • Measure.dirac (0 : S)).map
          (fun y ↦ y + x) := by rw [hmix]
    _ = (c / c₁) • q.map (fun y ↦ y + x) +
          (1 - c / c₁) • (Measure.dirac (0 : S)).map (fun y ↦ y + x) := by
        rw [Measure.map_add _ _ (measurable_add_const_right x),
          Measure.map_smul (c := c / c₁) (f := fun y : S ↦ y + x)
            (measurable_add_const_right x).aemeasurable,
          Measure.map_smul (c := 1 - c / c₁) (f := fun y : S ↦ y + x)
            (measurable_add_const_right x).aemeasurable]
    _ = (c / c₁) • κ x + (1 - c / c₁) • Measure.dirac x := by
        rw [Measure.map_dirac' (measurable_add_const_right x), zero_add, ← hκ x]

/-- Coefficients of the binomial expansion of a mixture of two kernels. -/
private noncomputable def binCoeff (r s : ℝ≥0) (n j : ℕ) : ℝ≥0∞ :=
  (Nat.choose n j : ℝ≥0∞) * (r : ℝ≥0∞) ^ j * (s : ℝ≥0∞) ^ (n - j)

private theorem binCoeff_succ_succ (r s : ℝ≥0) {n j : ℕ} (hj : j < n) :
    binCoeff r s (n + 1) (j + 1) =
      binCoeff r s n j * (r : ℝ≥0∞) + binCoeff r s n (j + 1) * (s : ℝ≥0∞) := by
  dsimp [binCoeff]
  rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add, add_mul,
    pow_succ (r : ℝ≥0∞) j]
  have h2 : n - (j + 1) + 1 = n - j := by omega
  have hs : (s : ℝ≥0∞) ^ (n - j) =
      (s : ℝ≥0∞) ^ (n - (j + 1)) * (s : ℝ≥0∞) := by
    rw [← h2, pow_succ]
  rw [hs, Nat.succ_eq_add_one]
  ring_nf

private theorem binomial_step (r s : ℝ≥0) (a : ℕ → ℝ≥0∞) (n : ℕ) :
    (r : ℝ≥0∞) * (∑ j ∈ Finset.range (n + 1), binCoeff r s n j * a (j + 1)) +
      (s : ℝ≥0∞) * (∑ j ∈ Finset.range (n + 1), binCoeff r s n j * a j) =
    ∑ j ∈ Finset.range (n + 2), binCoeff r s (n + 1) j * a j := by
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_range_succ (f := fun j ↦ (r : ℝ≥0∞) * (binCoeff r s n j * a (j + 1))) n]
  rw [Finset.sum_range_succ' (f := fun j ↦ (s : ℝ≥0∞) * (binCoeff r s n j * a j)) n]
  rw [Finset.sum_range_succ' (f := fun j ↦ binCoeff r s (n + 1) j * a j) (n + 1)]
  rw [Finset.sum_range_succ (f := fun j ↦ binCoeff r s (n + 1) (j + 1) * a (j + 1)) n]
  have hsplit : ∀ j ∈ Finset.range n,
      binCoeff r s (n + 1) (j + 1) * a (j + 1) =
        (r : ℝ≥0∞) * (binCoeff r s n j * a (j + 1)) +
          (s : ℝ≥0∞) * (binCoeff r s n (j + 1) * a (j + 1)) := by
    intro j hj
    rw [binCoeff_succ_succ r s (Finset.mem_range.mp hj)]
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have h0 : binCoeff r s (n + 1) 0 * a 0 = (s : ℝ≥0∞) * (binCoeff r s n 0 * a 0) := by
    dsimp [binCoeff]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul]
    rw [pow_succ]
    ring_nf
  have hn : binCoeff r s (n + 1) (n + 1) * a (n + 1) =
      (r : ℝ≥0∞) * (binCoeff r s n n * a (n + 1)) := by
    dsimp [binCoeff]
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul]
    rw [pow_succ]
    ring_nf
  rw [h0, hn]
  ring

section KernelMixPower

variable {S : Type*} [MeasurableSpace S]

/-- Powers of a mixture of a kernel with the identity kernel expand by the binomial formula. -/
private theorem kernelMix_pow_apply {κ κ₁ : Kernel S S} {r : ℝ≥0}
    (hκ₁ : ∀ x, κ₁ x = r • κ x + (1 - r) • Measure.dirac x) :
    ∀ (n : ℕ) (x : S) {B : Set S}, MeasurableSet B →
      (κ₁ ^ n) x B = ∑ j ∈ Finset.range (n + 1),
        binCoeff r (1 - r) n j * ((κ ^ j) x B) := by
  intro n
  induction n with
  | zero =>
      intro x B hB
      simp [binCoeff]
  | succ n ih =>
      intro x B hB
      have hlin : (κ₁ ^ (n + 1)) x B =
          (r : ℝ≥0∞) * (∫⁻ y, (κ₁ ^ n) y B ∂κ x) +
            ((1 - r : ℝ≥0) : ℝ≥0∞) * ((κ₁ ^ n) x B) := by
        rw [pow_succ]
        change (((κ₁ ^ n) ∘ₖ κ₁) x) B = _
        rw [Kernel.comp_apply, Measure.bind_apply hB (κ₁ ^ n).aemeasurable,
          hκ₁ x, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
          lintegral_dirac' x ((κ₁ ^ n).measurable_coe hB)]
        simp only [ENNReal.smul_def, smul_eq_mul]
      have hint : ∫⁻ y, (κ₁ ^ n) y B ∂κ x =
          ∑ j ∈ Finset.range (n + 1), binCoeff r (1 - r) n j * ((κ ^ (j + 1)) x B) := by
        have hfun : (fun y : S ↦ (κ₁ ^ n) y B) =
            fun y : S ↦ ∑ j ∈ Finset.range (n + 1),
              binCoeff r (1 - r) n j * ((κ ^ j) y B) := by
          funext y
          exact ih y hB
        rw [hfun, lintegral_finsetSum]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [lintegral_const_mul _ ((κ ^ j).measurable_coe hB)]
          have hcomp : ∫⁻ y, ((κ ^ j) y) B ∂κ x = ((κ ^ j * κ) x) B := by
            change ∫⁻ y, ((κ ^ j) y) B ∂κ x = (((κ ^ j) ∘ₖ κ) x) B
            rw [Kernel.comp_apply, Measure.bind_apply hB (κ ^ j).aemeasurable]
          rw [hcomp, ← pow_succ]
        · intro j hj
          exact measurable_const.mul ((κ ^ j).measurable_coe hB)
      have hsum0 : (κ₁ ^ n) x B =
          ∑ j ∈ Finset.range (n + 1), binCoeff r (1 - r) n j * ((κ ^ j) x B) := ih x hB
      rw [hlin, hint, hsum0]
      exact binomial_step r (1 - r) (fun j ↦ ((κ ^ j) x B)) n

private theorem binCoeff_eq_ofReal (r s : ℝ≥0) (n j : ℕ) :
    binCoeff r s n j = ENNReal.ofReal
      ((Nat.choose n j : ℝ) * (r : ℝ) ^ j * (s : ℝ) ^ (n - j)) := by
  dsimp [binCoeff]
  rw [← ENNReal.ofReal_natCast (Nat.choose n j),
    ← ENNReal.ofReal_coe_nnreal (p := r), ← ENNReal.ofReal_coe_nnreal (p := s),
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ (r : ℝ)),
    ← ENNReal.ofReal_pow (by positivity : 0 ≤ (s : ℝ)),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]

private theorem tsum_pow_div_factorial (y : ℝ) :
    (∑' n : ℕ, y ^ n / (Nat.factorial n : ℝ)) = Real.exp y := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- The Poissonization coefficient is stable under thinning: replacing a step kernel by the mixture
`r κ + (1 - r) δ` multiplies the rate by `r`. -/
private theorem poisson_binCoeff_tsum (lam r : ℝ≥0) (hr : r ≤ 1) (j : ℕ) :
    (∑' n : ℕ, poissonMeasure lam {n} * binCoeff r (1 - r) n j) =
      poissonMeasure (r * lam) {j} := by
  let x : ℝ := (lam : ℝ)
  let ρ : ℝ := (r : ℝ)
  let σ : ℝ := ((1 - r : ℝ≥0) : ℝ)
  have hσ : σ = 1 - ρ := by
    dsimp [σ, ρ]
    exact NNReal.coe_sub hr
  let C : ℝ := Real.exp (-x) * (x * ρ) ^ j / (Nat.factorial j : ℝ)
  let g : ℕ → ℝ := fun n =>
    (Real.exp (-x) * x ^ n / (Nat.factorial n : ℝ)) *
      ((Nat.choose n j : ℝ) * ρ ^ j * σ ^ (n - j))
  have hterm (n : ℕ) :
      poissonMeasure lam {n} * binCoeff r (1 - r) n j = ENNReal.ofReal (g n) := by
    rw [poissonMeasure_singleton, binCoeff_eq_ofReal]
    rw [← ENNReal.ofReal_mul (by positivity)]
  have hchoose_cast (k : ℕ) :
      (Nat.choose (j + k) j : ℝ) * (Nat.factorial j : ℝ) *
        (Nat.factorial k : ℝ) = (Nat.factorial (j + k) : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ j + k)
    have hsub : j + k - j = k := by omega
    rw [hsub] at h
    exact_mod_cast h
  have hchoose_div (k : ℕ) :
      (Nat.choose (j + k) j : ℝ) =
        (Nat.factorial (j + k) : ℝ) /
          ((Nat.factorial j : ℝ) * (Nat.factorial k : ℝ)) := by
    have hfj : (Nat.factorial j : ℝ) ≠ 0 := by positivity
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    field_simp [hfj, hfk]
    exact hchoose_cast k
  have hshift (k : ℕ) :
      g (j + k) = C * ((x * σ) ^ k / (Nat.factorial k : ℝ)) := by
    dsimp [g, C]
    have hsub : j + k - j = k := by omega
    rw [hsub, hchoose_div k, mul_pow, pow_add x j k]
    have hfj : (Nat.factorial j : ℝ) ≠ 0 := by positivity
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    have hfjk : (Nat.factorial (j + k) : ℝ) ≠ 0 := by positivity
    field_simp [hfj, hfk, hfjk]
    ring
  have hsum_shift : Summable fun k : ℕ ↦ g (k + j) := by
    have hbase : Summable fun k : ℕ ↦ (x * σ) ^ k / (Nat.factorial k : ℝ) :=
      Real.summable_pow_div_factorial (x * σ)
    have hC : Summable fun k : ℕ ↦ C * ((x * σ) ^ k / (Nat.factorial k : ℝ)) :=
      hbase.mul_left C
    refine hC.congr fun k ↦ ?_
    rw [Nat.add_comm k j]
    exact (hshift k).symm
  have hsum : Summable g := (summable_nat_add_iff j).mp hsum_shift
  have htsum_g : (∑' n : ℕ, g n) = C * Real.exp (x * σ) := by
    have hfin : (∑ i ∈ Finset.range j, g i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hij : i < j := Finset.mem_range.mp hi
      dsimp [g]
      rw [Nat.choose_eq_zero_of_lt hij]
      simp
    have hsum_add := hsum.sum_add_tsum_nat_add j
    rw [hfin, zero_add] at hsum_add
    rw [← hsum_add]
    calc
      (∑' k : ℕ, g (k + j))
          = ∑' k : ℕ, C * ((x * σ) ^ k / (Nat.factorial k : ℝ)) := by
            refine tsum_congr fun k ↦ ?_
            rw [Nat.add_comm k j]
            exact hshift k
      _ = C * (∑' k : ℕ, (x * σ) ^ k / (Nat.factorial k : ℝ)) := tsum_mul_left
      _ = C * Real.exp (x * σ) := by rw [tsum_pow_div_factorial]
  have harg : -x + x * σ = -((r * lam : ℝ≥0) : ℝ) := by
    dsimp [x, σ, ρ]
    rw [NNReal.coe_sub hr, NNReal.coe_one]
    ring
  have hxρ : x * ρ = ((r * lam : ℝ≥0) : ℝ) := by
    dsimp [x, ρ]
    ring
  have hexp : C * Real.exp (x * σ) =
      Real.exp (-((r * lam : ℝ≥0) : ℝ)) * (((r * lam : ℝ≥0) : ℝ)) ^ j /
        (Nat.factorial j : ℝ) := by
    calc
      C * Real.exp (x * σ)
          = (Real.exp (-x) * (x * ρ) ^ j / (Nat.factorial j : ℝ)) * Real.exp (x * σ) := rfl
      _ = (Real.exp (-x) * Real.exp (x * σ)) * ((x * ρ) ^ j / (Nat.factorial j : ℝ)) := by
            ring
      _ = Real.exp (-x + x * σ) * ((x * ρ) ^ j / (Nat.factorial j : ℝ)) := by
            rw [← Real.exp_add]
      _ = Real.exp (-((r * lam : ℝ≥0) : ℝ)) *
            ((((r * lam : ℝ≥0) : ℝ)) ^ j / (Nat.factorial j : ℝ)) := by
            rw [harg, hxρ]
      _ = Real.exp (-((r * lam : ℝ≥0) : ℝ)) * (((r * lam : ℝ≥0) : ℝ)) ^ j /
            (Nat.factorial j : ℝ) := by ring
  calc
    (∑' n : ℕ, poissonMeasure lam {n} * binCoeff r (1 - r) n j)
        = ∑' n : ℕ, ENNReal.ofReal (g n) := by
          exact tsum_congr fun n ↦ hterm n
    _ = ENNReal.ofReal (∑' n : ℕ, g n) := by
          rw [ENNReal.ofReal_tsum_of_nonneg]
          · exact fun n ↦ by
              dsimp [g, x, ρ, σ]
              positivity
          · exact hsum
    _ = ENNReal.ofReal (Real.exp (-((r * lam : ℝ≥0) : ℝ)) *
          (((r * lam : ℝ≥0) : ℝ)) ^ j / (Nat.factorial j : ℝ)) := by
          rw [htsum_g, hexp]
    _ = poissonMeasure (r * lam) {j} := by rw [poissonMeasure_singleton]

private theorem poissonMixture_eq_of_mix {κ κ₁ : Kernel S S} [IsMarkovKernel κ]
    [IsMarkovKernel κ₁] {c c₁ : ℝ≥0} (hc₁ : 0 < c₁) (hle : c ≤ c₁)
    (hκ₁ : ∀ x, κ₁ x = (c / c₁) • κ x + (1 - c / c₁) • Measure.dirac x)
    (t : ℝ≥0) :
    poissonMixture κ c t = poissonMixture κ₁ c₁ t := by
  let r : ℝ≥0 := c / c₁
  let s : ℝ≥0 := 1 - r
  have hrle : r ≤ 1 := by
    dsimp [r]
    exact (div_le_one hc₁).2 hle
  have hκ₁' : ∀ x, κ₁ x = r • κ x + (1 - r) • Measure.dirac x := hκ₁
  have hrlam : r * (c₁ * t) = c * t := by
    dsimp [r]
    field_simp [hc₁.ne']
  refine Kernel.ext fun x ↦ Measure.ext fun B hB ↦ ?_
  let a : ℕ → ℝ≥0∞ := fun j ↦ ((κ ^ j) x) B
  have hzero_tsum (n : ℕ) :
      (∑ j ∈ Finset.range (n + 1), binCoeff r s n j * a j) =
        ∑' j : ℕ, binCoeff r s n j * a j := by
    symm
    refine tsum_eq_sum fun j hj ↦ ?_
    have hnj : n < j := by
      rw [Finset.mem_range, not_lt] at hj
      omega
    dsimp [binCoeff]
    rw [Nat.choose_eq_zero_of_lt hnj]
    simp
  have hleft : poissonMixture κ c t x B = ∑' j : ℕ, poissonMeasure (c * t) {j} * a j := by
    change (Measure.sum fun n : ℕ ↦ (poissonMeasure (c * t) {n}) • ((κ ^ n) x)) B = _
    rw [Measure.sum_apply _ hB]
    simp only [Measure.smul_apply, smul_eq_mul]
    rfl
  have hright : poissonMixture κ₁ c₁ t x B =
      ∑' j : ℕ, poissonMeasure (c * t) {j} * a j := by
    change (Measure.sum fun n : ℕ ↦ (poissonMeasure (c₁ * t) {n}) • ((κ₁ ^ n) x)) B = _
    rw [Measure.sum_apply _ hB]
    simp only [Measure.smul_apply, smul_eq_mul]
    calc
      (∑' n : ℕ, poissonMeasure (c₁ * t) {n} * ((κ₁ ^ n) x B))
          = ∑' n : ℕ, poissonMeasure (c₁ * t) {n} *
              ∑' j : ℕ, binCoeff r s n j * a j := by
            refine tsum_congr fun n ↦ ?_
            rw [kernelMix_pow_apply hκ₁' n x hB]
            exact congrArg (fun z ↦ poissonMeasure (c₁ * t) {n} * z) (hzero_tsum n)
      _ = ∑' n : ℕ, ∑' j : ℕ,
            poissonMeasure (c₁ * t) {n} * (binCoeff r s n j * a j) := by
            refine tsum_congr fun n ↦ ?_
            rw [← ENNReal.tsum_mul_left]
      _ = ∑' j : ℕ, ∑' n : ℕ,
            poissonMeasure (c₁ * t) {n} * (binCoeff r s n j * a j) := ENNReal.tsum_comm
      _ = ∑' j : ℕ, (∑' n : ℕ, poissonMeasure (c₁ * t) {n} * binCoeff r s n j) * a j := by
            refine tsum_congr fun j ↦ ?_
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun n ↦ ?_
            ring
      _ = ∑' j : ℕ, poissonMeasure (c * t) {j} * a j := by
            refine tsum_congr fun j ↦ ?_
            rw [poisson_binCoeff_tsum (c₁ * t) r hrle j, hrlam]
  rw [hleft, hright]

end KernelMixPower

end CompoundCharacteristic

section IdentDistribSubZero

variable {Ω : Type u} {S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [AddCommGroup S] [MeasurableSpace S] [MeasurableAdd₂ S] [MeasurableNeg S]

private theorem identDistrib_sub_zero_of_le {X : ℝ≥0 → Ω → S}
    (hXm : ∀ t, Measurable (X t)) {Y : ℕ → Ω → S}
    {N : ℝ≥0 → Ω → ℕ} {q : Measure S} [IsProbabilityMeasure q] {c : ℝ≥0}
    (h : IsCompoundPoisson X Y N q c P)
    {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {X₁ : ℝ≥0 → Ω₁ → S} (hXm₁ : ∀ t, Measurable (X₁ t)) {Y₁ : ℕ → Ω₁ → S}
    {N₁ : ℝ≥0 → Ω₁ → ℕ} {q₁ : Measure S} [IsProbabilityMeasure q₁] {c₁ : ℝ≥0}
    (h₁ : IsCompoundPoisson X₁ Y₁ N₁ q₁ c₁ P₁)
    (hν : ∀ B, MeasurableSet B → (0 : S) ∉ B → c * q B = c₁ * q₁ B) (hle : c ≤ c₁) :
    IdentDistrib (fun ω t ↦ X t ω - X 0 ω) (fun ω t ↦ X₁ t ω - X₁ 0 ω) P P₁ := by
  obtain ⟨κ, hκmap, hpp⟩ := h
  obtain ⟨κ₁, hκ₁map, hpp₁⟩ := h₁
  haveI nodeC13CompoundKappaMarkov : IsMarkovKernel κ := hpp.isMarkovKernel
  haveI nodeC13CompoundKappa₁Markov : IsMarkovKernel κ₁ := hpp₁.isMarkovKernel
  have hκinv : AddInvariant κ := addInvariant_of_map_translate q hκmap
  have hκ₁inv : AddInvariant κ₁ := addInvariant_of_map_translate q₁ hκ₁map
  have hκ₁mix : ∀ x, κ₁ x = (c / c₁) • κ x + (1 - c / c₁) • Measure.dirac x :=
    kernel_eq_mix_of_characteristic hκmap hκ₁map hpp₁.rate_pos hle hν
  have hT : HasTransitionKernels X (Filtration.induced X hXm)
      (fun s t ↦ poissonMixture κ c (t - s)) P :=
    poissonMixture_hasTransitionKernels hXm hpp
  have hT₁ : HasTransitionKernels X₁ (Filtration.induced X₁ hXm₁)
      (fun s t ↦ poissonMixture κ₁ c₁ (t - s)) P₁ :=
    poissonMixture_hasTransitionKernels hXm₁ hpp₁
  have hTinv : ∀ u : ℝ≥0, AddInvariant (poissonMixture κ c u) :=
    fun u ↦ addInvariant_poissonMixture hκinv c u
  have hT₁inv : ∀ u : ℝ≥0, AddInvariant (poissonMixture κ₁ c₁ u) :=
    fun u ↦ addInvariant_poissonMixture hκ₁inv c₁ u
  let Z : ℝ≥0 → Ω → S := fun t ω ↦ X t ω - X 0 ω
  let Z₁ : ℝ≥0 → Ω₁ → S := fun t ω ↦ X₁ t ω - X₁ 0 ω
  have hZm : ∀ t, Measurable (Z t) := fun t ↦ (hXm t).sub (hXm 0)
  have hZ₁m : ∀ t, Measurable (Z₁ t) := fun t ↦ (hXm₁ t).sub (hXm₁ 0)
  have hZdef : Z = fun t ω ↦ X t ω - X 0 ω := rfl
  have hZ₁def : Z₁ = fun t ω ↦ X₁ t ω - X₁ 0 ω := rfl
  have hZtrans : HasTransitionKernels Z (Filtration.induced Z hZm)
      (fun s t ↦ poissonMixture κ c (t - s)) P :=
    hasTransitionKernels_sub_zero hXm hZm hZdef hT hTinv
  have hZ₁trans : HasTransitionKernels Z₁ (Filtration.induced Z₁ hZ₁m)
      (fun s t ↦ poissonMixture κ₁ c₁ (t - s)) P₁ :=
    hasTransitionKernels_sub_zero hXm₁ hZ₁m hZ₁def hT₁ hT₁inv
  have hTmix : (fun u : ℝ≥0 ↦ poissonMixture κ c u) =
      fun u : ℝ≥0 ↦ poissonMixture κ₁ c₁ u := by
    funext u
    exact poissonMixture_eq_of_mix hpp₁.rate_pos hle hκ₁mix u
  have hZ₁trans' : HasTransitionKernels Z₁ (Filtration.induced Z₁ hZ₁m)
      (fun s t ↦ poissonMixture κ c (t - s)) P₁ := by
    simpa only [← hTmix] using hZ₁trans
  have hZ0 : P.map (Z 0) = Measure.dirac (0 : S) := by
    have hconst : Z 0 = fun _ : Ω ↦ (0 : S) := by
      funext ω
      simp [Z]
    rw [hconst, Measure.map_const, measure_univ, one_smul]
  have hZ₁0 : P₁.map (Z₁ 0) = Measure.dirac (0 : S) := by
    have hconst : Z₁ 0 = fun _ : Ω₁ ↦ (0 : S) := by
      funext ω
      simp [Z₁]
    rw [hconst, Measure.map_const, measure_univ, one_smul]
  have hpath := Kallenberg.Internal.Markov.map_path_eq_of_hasTransitionKernels hZtrans hZ₁trans'
    (hZ0.trans hZ₁0.symm)
  have hZpathm : Measurable fun ω : Ω ↦ fun t : ℝ≥0 ↦ Z t ω := measurable_pi_iff.2 hZm
  have hZ₁pathm : Measurable fun ω : Ω₁ ↦ fun t : ℝ≥0 ↦ Z₁ t ω := measurable_pi_iff.2 hZ₁m
  change IdentDistrib (fun ω t ↦ Z t ω) (fun ω t ↦ Z₁ t ω) P P₁
  exact ⟨hZpathm.aemeasurable, hZ₁pathm.aemeasurable, hpath⟩

/-- [kallenberg2021], before Corollary 13.8: the law of `X - X_0`, for a compound Poisson process,
is determined by the characteristic measure `ν = c q`. Only the values of `ν` outside `0` matter,
since a step equal to `0` is not a jump. -/
theorem IsCompoundPoisson_identDistrib_sub_zero {X : ℝ≥0 → Ω → S}
    (hXm : ∀ t, Measurable (X t)) {Y : ℕ → Ω → S}
    {N : ℝ≥0 → Ω → ℕ} {q : Measure S} [IsProbabilityMeasure q] {c : ℝ≥0}
    (h : IsCompoundPoisson X Y N q c P) {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] {X₁ : ℝ≥0 → Ω₁ → S} (hXm₁ : ∀ t, Measurable (X₁ t)) {Y₁ : ℕ → Ω₁ → S}
    {N₁ : ℝ≥0 → Ω₁ → ℕ} {q₁ : Measure S} [IsProbabilityMeasure q₁] {c₁ : ℝ≥0}
    (h₁ : IsCompoundPoisson X₁ Y₁ N₁ q₁ c₁ P₁)
    (hν : ∀ B, MeasurableSet B → (0 : S) ∉ B → c * q B = c₁ * q₁ B) :
    IdentDistrib (fun ω t ↦ X t ω - X 0 ω) (fun ω t ↦ X₁ t ω - X₁ 0 ω) P P₁ := by
  rcases le_total c c₁ with hle | hle
  · exact identDistrib_sub_zero_of_le hXm h hXm₁ h₁ hν hle
  · have hν' : ∀ B, MeasurableSet B → (0 : S) ∉ B → c₁ * q₁ B = c * q B :=
      fun B hB h0 ↦ (hν B hB h0).symm
    exact (identDistrib_sub_zero_of_le hXm₁ h₁ hXm h hν' hle).symm

end IdentDistribSubZero

end Kallenberg.Internal.JumpProcess
