/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.Representation
public import Kallenberg.Internal.Conditioning.Extension
public import Kallenberg.Markov.Definitions
public import Kallenberg.Internal.Markov.Kernels
public import Kallenberg.Internal.Markov.MarkovProperty
public import Kallenberg.Internal.Markov.PathLaws

/-! # Auxiliary results ([kallenberg2021], 11.6)

Lemmas for the proofs of the statements of `Kallenberg.Markov.Increments`.

The chain defined by a recursion is studied on the canonical space `S × (ℕ → I)` of an initial value
and a sequence of uniform variables. The results pass to other probability spaces by equality of the
laws on the path space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.Conditioning
open scoped ENNReal NNReal unitInterval

universe u

namespace Kallenberg.Internal.Markov

/-! ### One step of a recursion -/

section Step

variable {Ω S : Type*} {𝓖 : MeasurableSpace Ω} {m : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] [MeasurableSpace S]

/-- The kernel that sends `x` to the law of `f (x, ϑ)`, for `ϑ` uniform on `[0, 1]`. -/
noncomputable def noiseKernel (f : S × I → S) : Kernel S S :=
  (Kernel.id ×ₖ Kernel.const S (volume : Measure I)).map f

/-- The values of the kernel `noiseKernel f`. -/
theorem noiseKernel_apply {f : S × I → S} (hf : Measurable f) (x : S) :
    noiseKernel f x = (volume : Measure I).map fun v ↦ f (x, v) := by
  rw [noiseKernel, Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_map hf measurable_prodMk_left]
  rfl

/-- The kernel `noiseKernel f` is a probability kernel. -/
theorem isMarkovKernel_noiseKernel {f : S × I → S} (hf : Measurable f) :
    IsMarkovKernel (noiseKernel f) :=
  Kernel.IsMarkovKernel.map _ hf

/-- If `V` is uniform and independent of `𝓖`, and `ξ` is `𝓖`-measurable, then on each event of `𝓖`
the law of `f (ξ, V)` is the image of the law of `ξ` by the kernel of `f`. -/
private theorem map_restrict_noise_eq (h𝓖 : 𝓖 ≤ m) {ξ : Ω → S} {V : Ω → I} (hξ : Measurable[𝓖] ξ)
    (hV : Measurable V) (hlaw : P.map V = volume)
    (hind : Indep 𝓖 (MeasurableSpace.comap V inferInstance) P) {f : S × I → S} (hf : Measurable f)
    {κ : Kernel S S} (hκ : ∀ x, κ x = (volume : Measure I).map fun v ↦ f (x, v)) {A : Set Ω}
    (hA : MeasurableSet[𝓖] A) :
    (P.restrict A).map (fun ω ↦ f (ξ ω, V ω)) = κ ∘ₘ (P.restrict A).map ξ := by
  have hξm : Measurable ξ := hξ.mono h𝓖 le_rfl
  have hjoint : (P.restrict A).map (fun ω ↦ (ξ ω, V ω)) =
      ((P.restrict A).map ξ).prod (volume : Measure I) := by
    refine (Measure.prod_eq fun C D hC hD ↦ ?_).symm
    have h1 := (Indep_iff _ _ _).1 hind (ξ ⁻¹' C ∩ A) (V ⁻¹' D) ((hξ hC).inter hA) ⟨D, hD, rfl⟩
    rw [Measure.map_apply (hξm.prodMk hV) (hC.prod hD), Measure.map_apply hξm hC,
      Measure.restrict_apply ((hξm.prodMk hV) (hC.prod hD)), Measure.restrict_apply (hξm hC),
      ← hlaw, Measure.map_apply hV hD, ← h1]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  have hcomp : (fun ω ↦ f (ξ ω, V ω)) = f ∘ fun ω ↦ (ξ ω, V ω) := rfl
  rw [hcomp, ← Measure.map_map hf (hξm.prodMk hV), hjoint]
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply hf hB, Measure.prod_apply (hf hB), Measure.bind_apply hB κ.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [hκ]
  exact (Measure.map_apply (hf.comp measurable_prodMk_left) hB).symm

end Step

/-! ### The recursion on its canonical space -/

section Canonical

variable {S : Type*} [MeasurableSpace S]

/-- The sequence defined by `x 0 = p.1` and `x (n + 1) = f n (x n, p.2 n)`. -/
def recPath (f : ℕ → S × I → S) (p : S × (ℕ → I)) : ℕ → S
  | 0 => p.1
  | n + 1 => f n (recPath f p n, p.2 n)

/-- The law of an initial value of law `ν` and an independent sequence of i.i.d. uniform variables.
-/
noncomputable def noiseLaw (ν : Measure S) : Measure (S × (ℕ → I)) :=
  ν.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))

/-- The measure `noiseLaw ν` is a probability measure. -/
theorem isProbabilityMeasure_noiseLaw (ν : Measure S) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (noiseLaw ν) := by
  rw [noiseLaw]; infer_instance

/-- The initial value and the first `n` noises. -/
private def pastNoise (n : ℕ) (p : S × (ℕ → I)) : S × (Finset.range n → I) :=
  (p.1, fun i ↦ p.2 i)

/-- The map `pastNoise n` is measurable. -/
private theorem measurable_pastNoise (n : ℕ) : Measurable (pastNoise (S := S) n) :=
  measurable_fst.prodMk
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (i : ℕ)).comp measurable_snd)

/-- The recursion up to time `n` is a function of the initial value and the first `n` noises. -/
private theorem measurable_recPath_past {f : ℕ → S × I → S} (hf : ∀ n, Measurable (f n)) {n k : ℕ}
    (hk : k ≤ n) :
    Measurable[MeasurableSpace.comap (pastNoise n) inferInstance] fun p ↦ recPath f p k := by
  have hU : Measurable[MeasurableSpace.comap (pastNoise (S := S) n) inferInstance]
      (pastNoise (S := S) n) := comap_measurable _
  induction k with
  | zero =>
    have h0 := measurable_fst.comp hU
    exact h0
  | succ k ih =>
    have hv : Measurable[MeasurableSpace.comap (pastNoise (S := S) n) inferInstance]
        fun p : S × (ℕ → I) ↦ p.2 k :=
      ((measurable_pi_apply (⟨k, Finset.mem_range.2 hk⟩ : Finset.range n)).comp
        measurable_snd).comp hU
    exact (hf k).comp ((ih (Nat.le_of_succ_le hk)).prodMk hv)

/-- The recursion is a measurable function of the initial value and the noises. -/
theorem measurable_recPath {f : ℕ → S × I → S} (hf : ∀ n, Measurable (f n)) :
    Measurable (recPath f) :=
  Measurable.of_eval fun n ↦
    (measurable_recPath_past hf le_rfl).mono (measurable_pastNoise n).comap_le le_rfl

/-- The noise at time `n` is independent of the initial value and the first `n` noises. -/
private theorem indepFun_pastNoise (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ) :
    IndepFun (pastNoise n) (fun p : S × (ℕ → I) ↦ p.2 n) (noiseLaw ν) := by
  let π : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  have hiid : iIndepFun (fun (i : ℕ) (u : ℕ → I) ↦ u i) π :=
    iIndepFun_infinitePi (X := fun _ u ↦ u) fun _ ↦ measurable_id
  have hind : IndepFun (fun (u : ℕ → I) (i : Finset.range n) ↦ u i) (fun u ↦ u n) π :=
    (hiid.indepFun_finset (Finset.range n) {n} (by simp) fun i ↦ measurable_pi_apply i).comp
      measurable_id (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ)))
  have hV : Measurable fun p : S × (ℕ → I) ↦ p.2 n := (measurable_pi_apply n).comp measurable_snd
  refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun C D hC hD ↦ ?_
  have hC' := measurable_pastNoise n hC
  have h1 : noiseLaw ν ((fun p : S × (ℕ → I) ↦ p.2 n) ⁻¹' D) = π ((fun u ↦ u n) ⁻¹' D) := by
    rw [noiseLaw, Measure.prod_apply (hV hD)]
    change ∫⁻ _, π ((fun u ↦ u n) ⁻¹' D) ∂ν = _
    rw [lintegral_const, measure_univ, mul_one]
  rw [h1, noiseLaw, Measure.prod_apply (hC'.inter (hV hD)), Measure.prod_apply hC',
    ← lintegral_mul_const _ (measurable_measure_prodMk_left hC')]
  refine lintegral_congr fun x ↦ ?_
  exact hind.measure_inter_preimage_eq_mul _ _ (measurable_prodMk_left hC) hD

/-- [kallenberg2021], Proposition 11.6, from (ii) to (i) on the canonical space: the recursion has
the transition kernels built on the laws of `f n (x, ϑ)`. -/
private theorem hasTransitionKernels_recPath {f : ℕ → S × I → S} (hf : ∀ n, Measurable (f n))
    (ν : Measure S) [IsProbabilityMeasure ν] {κ : ℕ → Kernel S S} [∀ n, IsMarkovKernel (κ n)]
    (hκ : ∀ n x, κ n x = (volume : Measure I).map fun v ↦ f n (x, v)) :
    HasTransitionKernels (fun n p ↦ recPath f p n)
      (Filtration.induced (fun n p ↦ recPath f p n)
        fun n ↦ (measurable_pi_apply n).comp (measurable_recPath hf))
      (Kernel.ofSteps κ) (noiseLaw ν) := by
  have := isProbabilityMeasure_noiseLaw ν
  have hm (n : ℕ) : Measurable fun p ↦ recPath f p n :=
    (measurable_pi_apply n).comp (measurable_recPath hf)
  have hadapted := (Filtration_induced_le_iff hm).1 le_rfl
  refine (hasTransitionKernels_ofSteps_iff κ).2 ⟨hadapted, fun n B hB ↦ ?_⟩
  refine (condProb_ae_eq_iff_map_restrict ((Filtration.induced _ hm).le n) (hadapted n)
    (hm (n + 1)) (κ n)).2 (fun A hA ↦ ?_) hB
  have hle : Filtration.induced _ hm n ≤ MeasurableSpace.comap (pastNoise n) inferInstance :=
    iSup₂_le fun k hk ↦ (measurable_recPath_past hf hk).comap_le
  have hlaw : (noiseLaw ν).map (fun p ↦ p.2 n) = volume := by
    have h : (noiseLaw ν).map Prod.snd = Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I) :=
      measurePreserving_snd.map_eq
    have hcomp : (fun p : S × (ℕ → I) ↦ p.2 n) = (fun u ↦ u n) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply n) measurable_snd, h,
      Measure.infinitePi_map_eval]
  exact map_restrict_noise_eq (measurable_pastNoise n).comap_le (measurable_recPath_past hf le_rfl)
    ((measurable_pi_apply n).comp measurable_snd) hlaw (indepFun_pastNoise ν n) (hf n) (hκ n)
    (hle A hA)

end Canonical

/-! ### Passage to other probability spaces -/

section Transfer

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] {X : ℕ → Ω → S}

/-- The law of a process that satisfies a recursion is that of the recursion on the canonical space.
-/
theorem map_path_eq_of_isRandomRecursion (hX : ∀ n, Measurable (X n)) {f : ℕ → S × I → S}
    {ϑ : ℕ → Ω → I} (h : IsRandomRecursion X f ϑ P) :
    P.map (fun ω n ↦ X n ω) = (noiseLaw (P.map (X 0))).map (recPath f) := by
  have hϑ : Measurable fun ω n ↦ ϑ n ω := Measurable.of_eval h.measurable_noise
  have hjoint : P.map (fun ω ↦ (X 0 ω, fun n ↦ ϑ n ω)) = noiseLaw (P.map (X 0)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hX 0).aemeasurable hϑ.aemeasurable).1
      h.indepFun_zero, (h.iIndepFun_noise.hasLaw_infinitePi h.hasLaw_noise hϑ.aemeasurable).map_eq,
      noiseLaw]
  rw [← hjoint, Measure.map_map (measurable_recPath h.measurable_map) ((hX 0).prodMk hϑ)]
  refine Measure.map_congr ?_
  filter_upwards [ae_all_iff.2 h.ae_eq] with ω hω
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [hω n, ih]; rfl

/-- Transition kernels, for the induced filtration, only depend on the law of the process. -/
theorem hasTransitionKernels_induced_of_map_eq {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : ℕ → Ω' → S} {𝓖 : Filtration ℕ m'}
    {μ : ℕ → ℕ → Kernel S S} (hY : HasTransitionKernels Y 𝓖 μ P') (hX : ∀ n, Measurable (X n))
    (h : P'.map (fun ω n ↦ Y n ω) = P.map (fun ω n ↦ X n ω)) :
    HasTransitionKernels X (Filtration.induced X hX) μ P :=
  hasTransitionKernels_induced_of_map hX (h ▸ hasTransitionKernels_eval_map hY)

omit [IsProbabilityMeasure P] in
/-- The law of a process is unchanged on an extension of the probability space. -/
private theorem map_path_comp_eq {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) (hX : ∀ n, Measurable (X n)) :
    P'.map (fun ω n ↦ (X n ∘ π) ω) = P.map (fun ω n ↦ X n ω) := by
  rw [← hπ.map_eq, Measure.map_map (Measurable.of_eval hX) hπ.measurable]
  rfl

/-- [kallenberg2021], Proposition 11.6: a process that satisfies a recursion has the transition
kernels built on the laws of `f n (x, ϑ)`. -/
theorem hasTransitionKernels_of_isRandomRecursion (hX : ∀ n, Measurable (X n)) {f : ℕ → S × I → S}
    {ϑ : ℕ → Ω → I} (h : IsRandomRecursion X f ϑ P) :
    HasTransitionKernels X (Filtration.induced X hX)
      (Kernel.ofSteps fun n ↦ noiseKernel (f n)) P := by
  have (n : ℕ) := isMarkovKernel_noiseKernel (h.measurable_map n)
  have := isProbabilityMeasure_noiseLaw (P.map (X 0))
  exact hasTransitionKernels_induced_of_map_eq
    (hasTransitionKernels_recPath h.measurable_map (P.map (X 0))
      fun n x ↦ noiseKernel_apply (h.measurable_map n) x) hX
    (map_path_eq_of_isRandomRecursion hX h).symm

/-- A recursion on an extension of the probability space gives transition kernels of the original
process. -/
private theorem hasTransitionKernels_of_extension {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {π : Ω' → Ω} (hπ : MeasurePreserving π P' P)
    (hX : ∀ n, Measurable (X n)) {f : ℕ → S × I → S} {ϑ : ℕ → Ω' → I}
    (h : IsRandomRecursion (fun n ↦ X n ∘ π) f ϑ P') :
    HasTransitionKernels X (Filtration.induced X hX)
      (Kernel.ofSteps fun n ↦ noiseKernel (f n)) P :=
  hasTransitionKernels_induced_of_map_eq
    (hasTransitionKernels_of_isRandomRecursion (fun n ↦ (hX n).comp hπ.measurable) h) hX
    (map_path_comp_eq hπ hX)

end Transfer

/-! ### 11.6 -/

section Recursion

variable {Ω : Type u} {S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] {X : ℕ → Ω → S}

/-- [kallenberg2021], Proposition 11.6, from (i) to (ii): if the kernels `κ n` are represented by
the maps `f n`, the process satisfies the recursion with these `f n`, on an extension of the space.
-/
private theorem exists_extension_isRandomRecursion (hX : ∀ n, Measurable (X n))
    {κ : ℕ → Kernel S S} [∀ n, IsMarkovKernel (κ n)] {𝓕 : Filtration ℕ m}
    (h : HasTransitionKernels X 𝓕 (Kernel.ofSteps κ) P)
    {f : ℕ → S × I → S} (hf : ∀ n, Measurable (f n))
    (hκ : ∀ n x, κ n x = (volume : Measure I).map fun v ↦ f n (x, v)) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ϑ : ℕ → Ω' → I),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IsRandomRecursion (fun n ↦ X n ∘ π) f ϑ P' := by
  have := isProbabilityMeasure_noiseLaw (P.map (X 0))
  have hrec := measurable_recPath hf
  have h0 : P.map (X ⊥) = (noiseLaw (P.map (X 0))).map fun p ↦ recPath f p ⊥ :=
    (measurePreserving_fst (μ := P.map (X 0))
      (ν := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))).map_eq.symm
  have hlaw := map_path_eq_of_hasTransitionKernels h
    (hasTransitionKernels_recPath hf (P.map (X 0)) hκ) h0
  obtain ⟨Ω', mΩ', P', π, η, hP', hπ, hsurj, hη, hident, hae⟩ :=
    exists_extension_eq_comp (P := P) (P₀ := noiseLaw (P.map (X 0))) (ξ := fun ω n ↦ X n ω)
      (η := id) (Measurable.of_eval hX) measurable_id hrec
      ⟨(Measurable.of_eval hX).aemeasurable, hrec.aemeasurable, hlaw⟩
  have hηlaw : P'.map η = noiseLaw (P.map (X 0)) := hident.map_eq.trans Measure.map_id
  have hη2 : Measurable fun ω ↦ (η ω).2 := measurable_snd.comp hη
  have hϑ (n : ℕ) : Measurable fun ω ↦ (η ω).2 n := (measurable_pi_apply n).comp hη2
  have h1 : P'.map (fun ω ↦ (η ω).1) = P.map (X 0) := by
    refine (Measure.map_map measurable_fst hη).symm.trans ?_
    rw [hηlaw]
    exact measurePreserving_fst.map_eq
  have h2 : P'.map (fun ω ↦ (η ω).2) = Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I) := by
    refine (Measure.map_map measurable_snd hη).symm.trans ?_
    rw [hηlaw]
    exact measurePreserving_snd.map_eq
  have hunif (n : ℕ) : HasLaw (fun ω ↦ (η ω).2 n) volume P' := by
    refine ⟨(hϑ n).aemeasurable, ?_⟩
    refine (Measure.map_map (measurable_pi_apply n) hη2).symm.trans ?_
    rw [h2, Measure.infinitePi_map_eval]
  refine ⟨Ω', mΩ', P', π, fun n ω ↦ (η ω).2 n, hP', hπ, hsurj, hf, hϑ, hunif, ?_, ?_, fun n ↦ ?_⟩
  · exact (iIndepFun_iff_hasLaw_Pi_infinitePi hunif hη2.aemeasurable).2 ⟨hη2.aemeasurable, h2⟩
  · have hind : IndepFun (fun ω ↦ (η ω).1) (fun ω ↦ (η ω).2) P' := by
      have hη1 : Measurable fun ω ↦ (η ω).1 := measurable_fst.comp hη
      refine (indepFun_iff_map_prod_eq_prod_map_map hη1.aemeasurable hη2.aemeasurable).2 ?_
      rw [h1, h2]
      exact hηlaw
    refine hind.congr ?_ ae_eq_rfl
    filter_upwards [hae] with ω hω
    exact (congrFun hω 0).symm
  · filter_upwards [hae] with ω hω
    have hn : X n (π ω) = recPath f (η ω) n := congrFun hω n
    have hn1 : X (n + 1) (π ω) = recPath f (η ω) (n + 1) := congrFun hω (n + 1)
    simp only [Function.comp_apply, hn, hn1, recPath]

/-- [kallenberg2021], Lemma 4.22, for a kernel on `S`, with an uncurried map. -/
private theorem exists_randomization [Nonempty S] (κ : Kernel S S) [IsMarkovKernel κ] :
    ∃ f : S × I → S, Measurable f ∧ ∀ x, κ x = (volume : Measure I).map fun v ↦ f (x, v) := by
  obtain ⟨g, hg, hgκ⟩ := κ.exists_measurable_map_eq_unitInterval
  exact ⟨Function.uncurry g, hg, fun x ↦ (hgκ x).symm⟩

omit [MeasurableSpace S] [StandardBorelSpace S] in
/-- The state space of a process on a probability space is not empty. -/
private theorem nonempty_state (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → S) :
    Nonempty S :=
  (nonempty_of_isProbabilityMeasure P).map (X 0)

/-- [kallenberg2021], Proposition 11.6, the equivalence with given one-step kernels `κ n`: they are
transition kernels of `X` iff the recursion can be chosen with `κ n x` the law of `f n (x, ϑ)`, `ϑ`
uniform, for almost every `x` for the law of `X n`. -/
theorem hasTransitionKernels_iff_exists_isRandomRecursion (hX : ∀ n, Measurable (X n))
    (κ : ℕ → Kernel S S) [∀ n, IsMarkovKernel (κ n)] :
    HasTransitionKernels X (Filtration.induced X hX) (Kernel.ofSteps κ) P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
        (f : ℕ → S × I → S) (ϑ : ℕ → Ω' → I), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
          Function.Surjective π ∧ IsRandomRecursion (fun n ↦ X n ∘ π) f ϑ P' ∧
          ∀ n, ∀ᵐ x ∂P.map (X n), κ n x = (volume : Measure I).map fun v ↦ f n (x, v) := by
  constructor
  · intro h
    have := nonempty_state P X
    choose f hf hκ using fun n ↦ exists_randomization (κ n)
    obtain ⟨Ω', mΩ', P', π, ϑ, hP', hπ, hsurj, hrec⟩ := exists_extension_isRandomRecursion hX h hf hκ
    exact ⟨Ω', mΩ', P', π, f, ϑ, hP', hπ, hsurj, hrec, fun n ↦ ae_of_all _ (hκ n)⟩
  · rintro ⟨Ω', mΩ', P', π, f, ϑ, hP', hπ, -, hrec, hκ⟩
    have (n : ℕ) := isMarkovKernel_noiseKernel (hrec.measurable_map n)
    obtain ⟨hadapted, hstep⟩ :=
      (hasTransitionKernels_ofSteps_iff _).1 (hasTransitionKernels_of_extension hπ hX hrec)
    refine (hasTransitionKernels_ofSteps_iff κ).2 ⟨hadapted, fun n B hB ↦ ?_⟩
    filter_upwards [hstep n B hB, ae_of_ae_map (hX n).aemeasurable (hκ n)] with ω h1 h2
    rw [h1, h2, noiseKernel_apply (hrec.measurable_map n)]

/-- [kallenberg2021], Proposition 11.6, the equivalence of (i) and (ii): a process on `ℕ` in a Borel
space is Markov, for its induced filtration, iff on an extension of the probability space it
satisfies a recursion `X (n + 1) = f n (X n, ϑ n)` with i.i.d. uniform `ϑ n` independent of `X 0`.
-/
theorem isMarkovProcess_iff_exists_isRandomRecursion (hX : ∀ n, Measurable (X n)) :
    IsMarkovProcess X (Filtration.induced X hX) P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
        (f : ℕ → S × I → S) (ϑ : ℕ → Ω' → I), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
          Function.Surjective π ∧ IsRandomRecursion (fun n ↦ X n ∘ π) f ϑ P' := by
  constructor
  · intro h
    obtain ⟨μ, hμ⟩ := exists_hasTransitionKernels h
    have (n : ℕ) : IsMarkovKernel (μ n (n + 1)) := hμ.isMarkovKernel n.le_succ
    obtain ⟨Ω', mΩ', P', π, f, ϑ, hP', hπ, hsurj, hrec, -⟩ :=
      (hasTransitionKernels_iff_exists_isRandomRecursion hX _).1
        (hasTransitionKernels_ofSteps_self hμ).2
    exact ⟨Ω', mΩ', P', π, f, ϑ, hP', hπ, hsurj, hrec⟩
  · rintro ⟨Ω', mΩ', P', π, f, ϑ, hP', hπ, -, hrec⟩
    have h := hasTransitionKernels_of_extension hπ hX hrec
    exact ((hasTransitionKernels_iff h.isMarkovKernel).1 h).1

/-- [kallenberg2021], Proposition 11.6, the kernels: if `X` satisfies the recursion, then the laws
of `f n (x, ϑ)`, `ϑ` uniform, are one-step transition kernels of `X`, and any others agree with them
for almost every `x` for the law of `X n`. -/
theorem transitionKernels_of_isRandomRecursion (hX : ∀ n, Measurable (X n)) {f : ℕ → S × I → S}
    {ϑ : ℕ → Ω → I} (h : IsRandomRecursion X f ϑ P) :
    (∃ κ : ℕ → Kernel S S, (∀ n, IsMarkovKernel (κ n)) ∧
      (∀ n x, κ n x = (volume : Measure I).map fun v ↦ f n (x, v)) ∧
      HasTransitionKernels X (Filtration.induced X hX) (Kernel.ofSteps κ) P) ∧
    ∀ μ : ℕ → ℕ → Kernel S S, HasTransitionKernels X (Filtration.induced X hX) μ P →
      ∀ n, ∀ᵐ x ∂P.map (X n), μ n (n + 1) x = (volume : Measure I).map fun v ↦ f n (x, v) := by
  have (n : ℕ) := isMarkovKernel_noiseKernel (h.measurable_map n)
  have hκ := hasTransitionKernels_of_isRandomRecursion hX h
  refine ⟨⟨_, this, fun n x ↦ noiseKernel_apply (h.measurable_map n) x, hκ⟩, fun μ hμ n ↦ ?_⟩
  filter_upwards [hasTransitionKernels_ae_unique hμ hκ n.le_succ] with x hx
  rw [hx, (isTransitionSystem_ofSteps fun n ↦ noiseKernel (f n)).2,
    noiseKernel_apply (h.measurable_map n)]

omit [StandardBorelSpace S] in
/-- With the same kernel at every step, the kernels built from the steps depend on the elapsed time.
-/
private theorem ofSteps_const (κ : Kernel S S) (s t : ℕ) :
    Kernel.ofSteps (fun _ ↦ κ) s t = Kernel.ofSteps (fun _ ↦ κ) 0 (t - s) := by
  induction t with
  | zero => rw [Nat.zero_sub]; rfl
  | succ t ih =>
    by_cases hst : s ≤ t
    · rw [Nat.succ_sub hst, Kernel.ofSteps, Kernel.ofSteps, ite_eq_left hst,
        ite_eq_left (Nat.zero_le _), ih]
    · rw [Nat.sub_eq_zero_of_le (by lia)]
      exact ite_eq_right hst

/-- [kallenberg2021], Proposition 11.6, last assertion: `X` is a time-homogeneous Markov process iff
the recursion can be chosen, on an extension of the probability space, with the same `f` at every
step. -/
theorem timeHomogeneous_iff_exists_isRandomRecursion (hX : ∀ n, Measurable (X n)) :
    (∃ μ : ℕ → Kernel S S, Kernel.IsTransitionSemigroup μ ∧
        HasTransitionKernels X (Filtration.induced X hX) (fun s t ↦ μ (t - s)) P) ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
        (f : S × I → S) (ϑ : ℕ → Ω' → I), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
          Function.Surjective π ∧ IsRandomRecursion (fun n ↦ X n ∘ π) (fun _ ↦ f) ϑ P' := by
  constructor
  · rintro ⟨μ, hμ, h⟩
    have := nonempty_state P X
    have hM : IsMarkovKernel (μ 1) := hμ.isMarkovKernel 1
    have hsteps := (hasTransitionKernels_ofSteps_self h).2
    simp only [Nat.add_sub_cancel_left] at hsteps
    obtain ⟨f, hf, hfμ⟩ := exists_randomization (μ 1)
    obtain ⟨Ω', mΩ', P', π, ϑ, hP', hπ, hsurj, hrec⟩ :=
      exists_extension_isRandomRecursion hX hsteps (f := fun _ ↦ f) (fun _ ↦ hf) fun _ ↦ hfμ
    exact ⟨Ω', mΩ', P', π, f, ϑ, hP', hπ, hsurj, hrec⟩
  · rintro ⟨Ω', mΩ', P', π, f, ϑ, hP', hπ, -, hrec⟩
    have hM := isMarkovKernel_noiseKernel (hrec.measurable_map 0)
    have h := hasTransitionKernels_of_extension hπ hX hrec
    have hsys := (isTransitionSystem_ofSteps fun _ ↦ noiseKernel f).1
    have heq : Kernel.ofSteps (fun _ ↦ noiseKernel f) =
        fun s t ↦ Kernel.ofSteps (fun _ ↦ noiseKernel f) 0 (t - s) :=
      funext₂ (ofSteps_const (noiseKernel f))
    exact ⟨Kernel.ofSteps (fun _ ↦ noiseKernel f) 0, isTransitionSystem_sub_iff.1 (heq ▸ hsys),
      heq ▸ h⟩

end Recursion

end Kallenberg.Internal.Markov
