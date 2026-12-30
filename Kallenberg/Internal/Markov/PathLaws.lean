/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Conditioning.ProjectiveLimits
public import Kallenberg.Markov.Definitions
public import Kallenberg.Internal.Markov.Kernels
public import Kallenberg.Internal.Markov.MarkovProperty

/-! # Auxiliary results ([kallenberg2021], 11.2–11.4, 11.7, 11.11)

Lemmas for the proofs of the statements of `Kallenberg.Markov.ProcessLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open Kallenberg.Internal.Conditioning
open scoped ENNReal NNReal

universe u

namespace Kallenberg.Internal.Markov

/-! ### Joint laws on the events of the past -/

section General

variable {Ω S T : Type*} {𝓖 : MeasurableSpace Ω} {m : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] [MeasurableSpace S] [MeasurableSpace T]

/-- Adding a first coordinate to a finite sequence is a measurable operation. -/
private theorem measurable_consMap {n : ℕ} :
    Measurable fun p : S × (Fin n → S) ↦ Fin.cons (α := fun _ ↦ S) p.1 p.2 := by
  refine Measurable.of_eval fun i ↦ ?_
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.cons_zero] using measurable_fst
  · simp only [Fin.cons_succ]
    exact (measurable_pi_apply j).comp measurable_snd

/-- If on each event of `𝓖` the law of `η` is the image by `κ` of the law of a `𝓖`-measurable `ξ`,
then on each event of `𝓖` the law of `(ξ, η)` is the product of the law of `ξ` and `κ`. -/
theorem map_prodMk_restrict_eq_compProd (h𝓖 : 𝓖 ≤ m) {ξ : Ω → S} {η : Ω → T} (hξ : Measurable[𝓖] ξ)
    (hη : Measurable η) (κ : Kernel S T) [IsMarkovKernel κ]
    (h : ∀ A, MeasurableSet[𝓖] A → (P.restrict A).map η = κ ∘ₘ (P.restrict A).map ξ) {A : Set Ω}
    (hA : MeasurableSet[𝓖] A) :
    (P.restrict A).map (fun ω ↦ (ξ ω, η ω)) = (P.restrict A).map ξ ⊗ₘ κ := by
  have hξm : Measurable ξ := hξ.mono h𝓖 le_rfl
  refine Measure.ext_prod fun {C D} hC hD ↦ ?_
  have h1 := congrArg (fun ν : Measure T ↦ ν D) (h (ξ ⁻¹' C ∩ A) ((hξ hC).inter hA))
  simp only [Measure.map_apply hη hD, Measure.bind_apply hD κ.aemeasurable] at h1
  rw [Measure.compProd_apply_prod hC hD, Measure.restrict_map hξm hC,
    Measure.restrict_restrict (hξm hC), ← h1, Measure.map_apply (hξm.prodMk hη) (hC.prod hD),
    Measure.restrict_apply (hη hD),
    Measure.restrict_apply ((hξm.prodMk hη) (hC.prod hD))]
  congr 1
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
  tauto

end General

/-! ### 11.2 -/

section Basic

variable {Ω ι S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι] [MeasurableSpace S] {X : ι → Ω → S} {𝓕 : Filtration ι m}
  {μ : ι → ι → Kernel S S}

omit [IsProbabilityMeasure P] in
/-- A process with transition kernels is measurable at each time. -/
private theorem measurable_of_hasTransitionKernels (hX : HasTransitionKernels X 𝓕 μ P) (t : ι) :
    Measurable (X t) :=
  (hX.adapted t).mono (𝓕.le t) le_rfl

/-- The transition kernels on the events of the past, as an identity between measures. -/
private theorem map_restrict_eq (hX : HasTransitionKernels X 𝓕 μ P) {s t : ι} (hst : s ≤ t)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) :
    (P.restrict A).map (X t) = μ s t ∘ₘ (P.restrict A).map (X s) := by
  have := hX.isMarkovKernel hst
  exact (condProb_ae_eq_iff_map_restrict (𝓕.le s) (hX.adapted s)
    (measurable_of_hasTransitionKernels hX t) (μ s t)).1 (hX.condProb hst) A hA

/-- The products of the kernels of a monotone sequence of times are probability kernels. -/
private theorem isMarkovKernel_chainProd_times (hμ : ∀ ⦃s t⦄, s ≤ t → IsMarkovKernel (μ s t))
    {n : ℕ} {t : Fin (n + 1) → ι} (ht : Monotone t) :
    IsMarkovKernel (Kernel.chainProd fun i : Fin n ↦ μ (t i.castSucc) (t i.succ)) := by
  have (i : Fin n) : IsMarkovKernel (μ (t i.castSucc) (t i.succ)) :=
    hμ (ht (Fin.castSucc_lt_succ (i := i)).le)
  exact isMarkovKernel_chainProd _

/-- [kallenberg2021], Proposition 11.2, on an event `A` of `𝓕 t₀`: the law of `(X t₁, …, X tₙ)` on
`A` is the image of the law of `X t₀` on `A` by the product of the transition kernels. -/
theorem map_restrict_finite_dim_eq (hX : HasTransitionKernels X 𝓕 μ P) {n : ℕ} :
    ∀ {t : Fin (n + 1) → ι}, Monotone t → ∀ {A : Set Ω}, MeasurableSet[𝓕 (t 0)] A →
      (P.restrict A).map (fun ω (i : Fin n) ↦ X (t i.succ) ω) =
        Kernel.chainProd (fun i : Fin n ↦ μ (t i.castSucc) (t i.succ)) ∘ₘ
          (P.restrict A).map (X (t 0)) := by
  have hm := measurable_of_hasTransitionKernels hX
  induction n with
  | zero =>
    intro t _ A _
    have h0 : (fun ω (i : Fin 0) ↦ X (t i.succ) ω) = fun _ ↦ Fin.elim0 :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [h0, Measure.map_const, Kernel.chainProd, Measure.const_comp,
      Measure.map_apply (hm _) MeasurableSet.univ, Set.preimage_univ]
  | succ n ih =>
    intro t ht A hA
    have ht' : Monotone fun i : Fin (n + 1) ↦ t i.succ :=
      fun i j hij ↦ ht (Fin.succ_le_succ_iff.2 hij)
    have h01 : t 0 ≤ t (Fin.succ 0) := ht (Fin.zero_le _)
    have hM (i : Fin (n + 1)) : IsMarkovKernel (μ (t i.castSucc) (t i.succ)) :=
      hX.isMarkovKernel (ht (Fin.castSucc_lt_succ (i := i)).le)
    have hM0 : IsMarkovKernel (μ (t 0) (t (Fin.succ 0))) := hX.isMarkovKernel h01
    have hM' := isMarkovKernel_chainProd_times hX.isMarkovKernel ht'
    have hη : Measurable fun ω (i : Fin n) ↦ X (t i.succ.succ) ω := Measurable.of_eval fun i ↦ hm _
    have hjoint := map_prodMk_restrict_eq_compProd (P := P) (𝓕.le (t (Fin.succ 0)))
      (hX.adapted (t (Fin.succ 0))) hη _ (fun A hA ↦ ih ht' hA) (𝓕.mono h01 A hA)
    have hcons : (fun ω (i : Fin (n + 1)) ↦ X (t i.succ) ω) =
        (fun p : S × (Fin n → S) ↦ Fin.cons (α := fun _ ↦ S) p.1 p.2) ∘
          fun ω ↦ (X (t (Fin.succ 0)) ω, fun i : Fin n ↦ X (t i.succ.succ) ω) := by
      funext ω i
      exact Fin.cases rfl (fun j ↦ rfl) i
    rw [hcons, ← Measure.map_map measurable_consMap ((hm _).prodMk hη), hjoint,
      map_restrict_eq hX h01 hA]
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    have hg : Measurable fun p : S × (Fin n → S) ↦ f (Fin.cons (α := fun _ ↦ S) p.1 p.2) :=
      hf.comp measurable_consMap
    rw [lintegral_map hf measurable_consMap, Measure.lintegral_compProd hg,
      Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
      Measure.lintegral_bind (Kernel.aemeasurable _)
        hg.lintegral_kernel_prod_right'.aemeasurable]
    exact lintegral_congr fun x ↦
      (lintegral_chainProd_succ (fun i : Fin (n + 1) ↦ μ (t i.castSucc) (t i.succ)) x hf).symm

/-- [kallenberg2021], Proposition 11.2 (i): for `t₀ ≤ ⋯ ≤ tₙ`, the law of `(X t₀, …, X tₙ)` is
`ν_{t₀} ⊗ μ_{t₀,t₁} ⊗ ⋯ ⊗ μ_{tₙ₋₁,tₙ}`, where `ν_{t₀}` is the law of `X t₀`. -/
theorem map_finite_dim_eq (hX : HasTransitionKernels X 𝓕 μ P) {n : ℕ} {t : Fin (n + 1) → ι}
    (ht : Monotone t) :
    P.map (fun ω i ↦ X (t i) ω) =
      (P.map (X (t 0)) ⊗ₘ Kernel.chainProd fun i : Fin n ↦ μ (t i.castSucc) (t i.succ)).map
        fun p ↦ Fin.cons (α := fun _ ↦ S) p.1 p.2 := by
  have hm := measurable_of_hasTransitionKernels hX
  have hM := isMarkovKernel_chainProd_times hX.isMarkovKernel ht
  have hη : Measurable fun ω (i : Fin n) ↦ X (t i.succ) ω := Measurable.of_eval fun i ↦ hm _
  have h := map_prodMk_restrict_eq_compProd (P := P) (𝓕.le (t 0)) (hX.adapted (t 0)) hη _
    (fun A hA ↦ map_restrict_finite_dim_eq hX ht hA) MeasurableSet.univ
  rw [Measure.restrict_univ] at h
  rw [← h, Measure.map_map measurable_consMap ((hm _).prodMk hη)]
  congr 1
  funext ω i
  exact Fin.cases rfl (fun j ↦ rfl) i

/-- [kallenberg2021], Proposition 11.2 (ii): for `t₀ ≤ ⋯ ≤ tₙ`, the conditional law of
`(X t₁, …, X tₙ)` given `𝓕 t₀` is `(μ_{t₀,t₁} ⊗ ⋯ ⊗ μ_{tₙ₋₁,tₙ})(X t₀, ·)`. -/
theorem condExp_finite_dim_ae_eq (hX : HasTransitionKernels X 𝓕 μ P) {n : ℕ} {t : Fin (n + 1) → ι}
    (ht : Monotone t) {B : Set (Fin n → S)} (hB : MeasurableSet B) :
    P⟦(fun ω (i : Fin n) ↦ X (t i.succ) ω) ⁻¹' B | 𝓕 (t 0)⟧ =ᵐ[P]
      fun ω ↦ (Kernel.chainProd (fun i : Fin n ↦ μ (t i.castSucc) (t i.succ)) (X (t 0) ω)).real B := by
  have hM := isMarkovKernel_chainProd_times hX.isMarkovKernel ht
  exact (condProb_ae_eq_iff_map_restrict (𝓕.le (t 0)) (hX.adapted (t 0))
    (Measurable.of_eval fun i ↦ measurable_of_hasTransitionKernels hX _) _).2
    (fun A hA ↦ map_restrict_finite_dim_eq hX ht hA) hB

/-! ### 11.3 -/

/-- [kallenberg2021], Corollary 11.3 (Chapman, Smoluchovsky): for `s ≤ t ≤ u`,
`μ s u = (μ s t)(μ t u)` almost everywhere for the law of `X s`. Borel spaces are covered. -/
theorem chapmanKolmogorov_ae [MeasurableSpace.CountablyGenerated S]
    (hX : HasTransitionKernels X 𝓕 μ P) {s t v : ι} (hst : s ≤ t) (htv : t ≤ v) :
    μ s v =ᵐ[P.map (X s)] μ t v ∘ₖ μ s t := by
  have hm := measurable_of_hasTransitionKernels hX
  have := hX.isMarkovKernel hst
  have := hX.isMarkovKernel htv
  have := hX.isMarkovKernel (hst.trans htv)
  have h1 := map_prodMk_restrict_eq_compProd (P := P) (𝓕.le s) (hX.adapted s) (hm v) (μ s v)
    (fun A hA ↦ map_restrict_eq hX (hst.trans htv) hA) MeasurableSet.univ
  have h2 := map_prodMk_restrict_eq_compProd (P := P) (𝓕.le s) (hX.adapted s) (hm v)
    (μ t v ∘ₖ μ s t) (fun A hA ↦ by
      rw [map_restrict_eq hX htv (𝓕.mono hst A hA), map_restrict_eq hX hst hA, Measure.comp_assoc])
    MeasurableSet.univ
  rw [Measure.restrict_univ] at h1 h2
  exact Kernel.ae_eq_of_compProd_eq (h1.symm.trans h2)

/-! ### Transition kernels under changes of the process -/

omit [IsProbabilityMeasure P] in
/-- Transition kernels only matter for ordered pairs of times. -/
private theorem hasTransitionKernels_congr {μ' : ι → ι → Kernel S S}
    (hX : HasTransitionKernels X 𝓕 μ P) (h : ∀ s t, s ≤ t → μ s t = μ' s t) :
    HasTransitionKernels X 𝓕 μ' P :=
  ⟨hX.adapted, fun s t hst ↦ h s t hst ▸ hX.isMarkovKernel hst,
    fun s t hst ↦ h s t hst ▸ hX.condProb hst⟩

/-- The filtration `𝓕 (φ i)` for a monotone change of time `φ`. -/
private def timeChange {ι' : Type*} [LinearOrder ι'] (𝓕 : Filtration ι m) {φ : ι' → ι}
    (hφ : Monotone φ) : Filtration ι' m where
  seq i := 𝓕 (φ i)
  mono' _ _ hij := 𝓕.mono (hφ hij)
  le' i := 𝓕.le (φ i)

omit [IsProbabilityMeasure P] in
/-- Transition kernels under a monotone change of time. -/
private theorem hasTransitionKernels_timeChange {ι' : Type*} [LinearOrder ι'] {φ : ι' → ι}
    (hX : HasTransitionKernels X 𝓕 μ P) (hφ : Monotone φ) :
    HasTransitionKernels (fun i ↦ X (φ i)) (timeChange 𝓕 hφ) (fun i j ↦ μ (φ i) (φ j)) P :=
  ⟨fun i ↦ hX.adapted (φ i), fun _ _ hij ↦ hX.isMarkovKernel (hφ hij),
    fun _ _ hij ↦ hX.condProb (hφ hij)⟩

omit [IsProbabilityMeasure P] in
/-- The induced filtration is the inverse image of the canonical one on the path space. -/
private theorem comap_piLE_eq_induced (hm : ∀ t, Measurable (X t)) (s : ι) :
    (Filtration.piLE (X := fun _ : ι ↦ S) s).comap (fun ω t ↦ X t ω) =
      Filtration.induced X hm s := by
  rw [← Filtration_induced_eval_eq_piLE]
  change (⨆ r ≤ s, MeasurableSpace.comap (fun x : ι → S ↦ x r) inferInstance).comap _ =
    ⨆ r ≤ s, MeasurableSpace.comap (X r) inferInstance
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

omit [IsProbabilityMeasure P] [LinearOrder ι] in
/-- The law of a coordinate on an event of the path space. -/
private theorem map_eval_restrict_map (hm : ∀ t, Measurable (X t)) {A : Set (ι → S)}
    (hA : MeasurableSet A) (t : ι) :
    ((P.map fun ω t ↦ X t ω).restrict A).map (fun x ↦ x t) =
      (P.restrict ((fun ω t ↦ X t ω) ⁻¹' A)).map (X t) := by
  have hpath : Measurable fun ω t ↦ X t ω := Measurable.of_eval hm
  rw [Measure.restrict_map hpath hA, Measure.map_map (measurable_pi_apply t) hpath]
  rfl

/-- The coordinate process has, under the law of `X`, the transition kernels of `X`. -/
theorem hasTransitionKernels_eval_map (hX : HasTransitionKernels X 𝓕 μ P) :
    HasTransitionKernels (fun t (x : ι → S) ↦ x t) Filtration.piLE μ (P.map fun ω t ↦ X t ω) := by
  have hm := measurable_of_hasTransitionKernels hX
  have hadapted : Adapted (Filtration.piLE (X := fun _ : ι ↦ S)) fun t (x : ι → S) ↦ x t :=
    (Filtration_induced_le_iff fun t ↦ measurable_pi_apply t).1 Filtration_induced_eval_eq_piLE.le
  refine ⟨hadapted, hX.isMarkovKernel, fun s t hst ↦ ?_⟩
  have := hX.isMarkovKernel hst
  refine (condProb_ae_eq_iff_map_restrict (Filtration.piLE.le s) (hadapted s)
    (measurable_pi_apply t) (μ s t)).2 fun A hA ↦ ?_
  have hA' : MeasurableSet A := Filtration.piLE.le s A hA
  rw [map_eval_restrict_map hm hA', map_eval_restrict_map hm hA']
  refine map_restrict_eq hX hst ((Filtration_induced_le_iff hm).2 hX.adapted s _ ?_)
  rw [← comap_piLE_eq_induced hm s]
  exact ⟨A, hA, rfl⟩

/-- Conversely, transition kernels of the law of `X` are transition kernels of `X`, for its induced
filtration. -/
theorem hasTransitionKernels_induced_of_map (hm : ∀ t, Measurable (X t))
    (h : HasTransitionKernels (fun t (x : ι → S) ↦ x t) Filtration.piLE μ
      (P.map fun ω t ↦ X t ω)) :
    HasTransitionKernels X (Filtration.induced X hm) μ P := by
  have hadapted : Adapted (Filtration.induced X hm) X := (Filtration_induced_le_iff hm).1 le_rfl
  refine ⟨hadapted, h.isMarkovKernel, fun s t hst ↦ ?_⟩
  have := h.isMarkovKernel hst
  refine (condProb_ae_eq_iff_map_restrict ((Filtration.induced X hm).le s) (hadapted s)
    (hm t) (μ s t)).2 fun A hA ↦ ?_
  rw [← comap_piLE_eq_induced hm s] at hA
  obtain ⟨A, hA, rfl⟩ := hA
  have hA' : MeasurableSet A := Filtration.piLE.le s A hA
  rw [← map_eval_restrict_map hm hA', ← map_eval_restrict_map hm hA']
  exact map_restrict_eq h hst hA

/-! ### Finite-dimensional laws and uniqueness -/

/-- The times `b, t₁, …, tₙ`, where `t₁ < ⋯ < tₙ` are the elements of `J`. -/
private noncomputable def finTimes (b : ι) (J : Finset ι) : Fin (J.card + 1) → ι :=
  Fin.cons (α := fun _ ↦ ι) b (J.orderEmbOfFin rfl)

/-- The times `b, t₁, …, tₙ` are ordered when `b` is the first time. -/
private theorem monotone_finTimes {b : ι} (hb : ∀ i, b ≤ i) (J : Finset ι) :
    Monotone (finTimes b J) := by
  intro i j
  refine Fin.cases (fun _ ↦ hb _) (fun i ↦ ?_) i
  refine Fin.cases (fun h ↦ absurd h (by simp)) (fun j h ↦ ?_) j
  simp only [finTimes, Fin.cons_succ]
  exact (J.orderEmbOfFin rfl).monotone (Fin.succ_le_succ_iff.1 h)

/-- The values at the times of `J`, read on the values at the times `finTimes b J`. -/
private noncomputable def readTimes (J : Finset ι) (p : S × (Fin J.card → S)) : J → S :=
  fun j ↦ p.2 ((J.orderIsoOfFin rfl).symm j)

/-- The kernel from the initial value to the values at the times of `J`. -/
private noncomputable def finKernel (μ : ι → ι → Kernel S S) (b : ι) (J : Finset ι) :
    Kernel S (J → S) :=
  (Kernel.id ×ₖ Kernel.chainProd fun i : Fin J.card ↦
    μ (finTimes b J i.castSucc) (finTimes b J i.succ)).map (readTimes J)

/-- Reading the values at the times of `J` is measurable. -/
private theorem measurable_readTimes (J : Finset ι) : Measurable (readTimes (S := S) J) :=
  Measurable.of_eval fun _ ↦ (measurable_pi_apply _).comp measurable_snd

/-- The kernel `finKernel` is a probability kernel. -/
private theorem isMarkovKernel_finKernel (hμ : ∀ ⦃s t⦄, s ≤ t → IsMarkovKernel (μ s t)) {b : ι}
    (hb : ∀ i, b ≤ i) (J : Finset ι) : IsMarkovKernel (finKernel μ b J) := by
  have := isMarkovKernel_chainProd_times hμ (monotone_finTimes hb J)
  exact Kernel.IsMarkovKernel.map _ (measurable_readTimes J)

/-- The law of the values at the times of `J` is the image of the initial law by `finKernel`. -/
private theorem map_finset_eq (hX : HasTransitionKernels X 𝓕 μ P) {b : ι} (hb : ∀ i, b ≤ i)
    (J : Finset ι) :
    P.map (fun ω (j : J) ↦ X j ω) = finKernel μ b J ∘ₘ P.map (X b) := by
  have hm := measurable_of_hasTransitionKernels hX
  have ht := monotone_finTimes hb J
  have hM := isMarkovKernel_chainProd_times hX.isMarkovKernel ht
  have hη : Measurable fun ω (i : Fin J.card) ↦ X (finTimes b J i.succ) ω :=
    Measurable.of_eval fun i ↦ hm _
  have h := map_prodMk_restrict_eq_compProd (P := P) (𝓕.le (finTimes b J 0))
    (hX.adapted (finTimes b J 0)) hη _
    (fun A hA ↦ map_restrict_finite_dim_eq hX ht hA) MeasurableSet.univ
  rw [Measure.restrict_univ, Measure.compProd_eq_comp_prod] at h
  rw [finKernel, ← Measure.map_comp _ _ (measurable_readTimes J)]
  refine Eq.trans ?_ (congrArg (Measure.map (readTimes J)) h)
  rw [Measure.map_map (measurable_readTimes J) ((hm _).prodMk hη)]
  congr 1
  funext ω j
  have hj : finTimes b J ((J.orderIsoOfFin rfl).symm j).succ = j := by
    simp only [finTimes, Fin.cons_succ, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  simp only [Function.comp_apply, readTimes, hj]

/-- The law of a process is determined by its kernels and its initial law, for a time set with a
first element `b`. -/
private theorem map_path_eq_of_bot {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : ι → Ω' → S} {𝓖 : Filtration ι m'}
    (hX : HasTransitionKernels X 𝓕 μ P) (hY : HasTransitionKernels Y 𝓖 μ P') {b : ι}
    (hb : ∀ i, b ≤ i) (h : P.map (X b) = P'.map (Y b)) :
    P.map (fun ω t ↦ X t ω) = P'.map (fun ω t ↦ Y t ω) := by
  have hXm := measurable_of_hasTransitionKernels hX
  have hYm := measurable_of_hasTransitionKernels hY
  have hfin (J : Finset ι) := isMarkovKernel_finKernel hX.isMarkovKernel hb J
  refine IsProjectiveLimit.unique (P := fun J ↦ finKernel μ b J ∘ₘ P.map (X b))
    (fun J ↦ ?_) fun J ↦ ?_
  · rw [Measure.map_map (Finset.measurable_restrict J) (Measurable.of_eval hXm)]
    exact map_finset_eq hX hb J
  · rw [Measure.map_map (Finset.measurable_restrict J) (Measurable.of_eval hYm), h]
    exact map_finset_eq hY hb J

/-- [kallenberg2021], before Proposition 11.2: when time begins at `⊥`, the law of the whole process
is determined by its transition kernels and its initial distribution. -/
theorem map_path_eq_of_hasTransitionKernels [OrderBot ι] {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : ι → Ω' → S} {𝓖 : Filtration ι m'}
    (hX : HasTransitionKernels X 𝓕 μ P) (hY : HasTransitionKernels Y 𝓖 μ P')
    (h : P.map (X ⊥) = P'.map (Y ⊥)) :
    P.map (fun ω t ↦ X t ω) = P'.map (fun ω t ↦ Y t ω) :=
  map_path_eq_of_bot hX hY (fun _ ↦ bot_le) h

end Basic

/-! ### 11.4: uniqueness and finite time sets -/

section FiniteTimes

variable {ι S : Type*} [LinearOrder ι] [MeasurableSpace S] {μ : ι → ι → Kernel S S}

/-- There is at most one path law. -/
private theorem isPathLaw_unique [OrderBot ι] {ν : Measure S} {Q Q' : Measure (ι → S)}
    (hQ : IsPathLaw μ ν Q) (hQ' : IsPathLaw μ ν Q') : Q = Q' := by
  have := hQ.isProbabilityMeasure
  have := hQ'.isProbabilityMeasure
  have h := map_path_eq_of_hasTransitionKernels hQ.hasTransitionKernels hQ'.hasTransitionKernels
    (hQ.map_bot.trans hQ'.map_bot.symm)
  exact Measure.map_id.symm.trans (h.trans Measure.map_id)

/-- Existence for a sequence of times, from the theorem of Ionescu Tulcea. -/
private theorem exists_sequence_law (hμ : Kernel.IsTransitionSystem μ) {t : ℕ → ι}
    (ht : Monotone t) (ν : Measure S) [IsProbabilityMeasure ν] :
    ∃ ρ : Measure (ℕ → S), IsProbabilityMeasure ρ ∧ ρ.map (fun x ↦ x 0) = ν ∧
      HasTransitionKernels (fun n (x : ℕ → S) ↦ x n) Filtration.piLE
        (fun k n ↦ μ (t k) (t n)) ρ := by
  let κ (n : ℕ) : Kernel S S := μ (t n) (t (n + 1))
  have hκ (n : ℕ) : IsMarkovKernel (κ n) := hμ.isMarkovKernel (ht n.le_succ)
  have hlast (n : ℕ) : Measurable fun x : (i : Finset.Iic n) → S ↦ x ⟨n, Finset.mem_Iic.2 le_rfl⟩ :=
    measurable_pi_apply _
  obtain ⟨ρ, hρ, hρ0, hρκ⟩ := exists_measure_map_prod_eq_compProd (X := fun _ ↦ S) ν
    fun n ↦ (κ n).comap _ (hlast n)
  refine ⟨ρ, hρ, hρ0, ?_⟩
  obtain ⟨hsys, hstep⟩ := isTransitionSystem_ofSteps κ
  have h : HasTransitionKernels (fun n (x : ℕ → S) ↦ x n) Filtration.piLE (Kernel.ofSteps κ) ρ := by
    refine (hasTransitionKernels_ofSteps_iff κ).2 ⟨?_, fun n B hB ↦ ?_⟩
    · exact (Filtration_induced_le_iff fun t ↦ measurable_pi_apply t).1
        Filtration_induced_eval_eq_piLE.le
    · rw [Filtration.piLE_eq_comap_frestrictLe]
      exact condExp_indicator_ae_eq_of_disintegration (Preorder.measurable_frestrictLe n)
        (measurable_pi_apply (n + 1)) (hρκ n) hB
  refine hasTransitionKernels_congr h fun k n hkn ↦ ?_
  induction n, hkn using Nat.le_induction with
  | base => rw [hsys.refl, hμ.refl]
  | succ n hn ih =>
    rw [hsys.comp hn n.le_succ, hstep, ih, hμ.comp (ht hn) (ht n.le_succ)]

/-- Existence for a finite set of times that contains the first time. -/
private theorem exists_finset_law (hμ : Kernel.IsTransitionSystem μ) {b : ι} (hb : ∀ i, b ≤ i)
    (ν : Measure S) [IsProbabilityMeasure ν] (J : Finset ι) (hbJ : b ∈ J) :
    ∃ R : Measure (J → S), IsProbabilityMeasure R ∧ R.map (fun x ↦ x ⟨b, hbJ⟩) = ν ∧
      HasTransitionKernels (fun j (x : J → S) ↦ x j) Filtration.piLE (fun i j : J ↦ μ i j) R := by
  have hcard : 0 < J.card := Finset.card_pos.2 ⟨b, hbJ⟩
  let e := J.orderIsoOfFin rfl
  let t (n : ℕ) : ι := e ⟨min n (J.card - 1), by omega⟩
  have ht : Monotone t := fun k n hkn ↦
    e.monotone (Fin.mk_le_mk.2 (min_le_min_right _ hkn))
  let φ (j : J) : ℕ := e.symm j
  have hφ : Monotone φ := fun i j hij ↦ e.symm.monotone hij
  have htφ (j : J) : t (φ j) = j := by
    have h : (⟨min (φ j) (J.card - 1), by omega⟩ : Fin J.card) = e.symm j :=
      Fin.ext (min_eq_left (by have := (e.symm j).isLt; simp only [φ]; omega))
    simp only [t, h, OrderIso.apply_symm_apply]
  have hφb : φ ⟨b, hbJ⟩ = 0 := by
    have h : e.symm ⟨b, hbJ⟩ ≤ ⟨0, hcard⟩ := (OrderIso.symm_apply_le e).2 (hb _)
    exact Nat.le_zero.1 h
  obtain ⟨ρ, hρ, hρ0, hker⟩ := exists_sequence_law hμ ht ν
  have h := hasTransitionKernels_eval_map (hasTransitionKernels_timeChange hker hφ)
  simp only [htφ] at h
  have hpath : Measurable fun (y : ℕ → S) (j : J) ↦ y (φ j) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply _
  refine ⟨_, inferInstance, ?_, h⟩
  rw [Measure.map_map (measurable_pi_apply _) hpath, ← hρ0]
  congr 1
  funext y
  simp only [Function.comp_apply, hφb]

/-- The laws for finite sets of times are consistent. -/
private theorem map_restrict₂_eq {b : ι} (hb : ∀ i, b ≤ i) {K L : Finset ι} (hKL : K ⊆ L)
    (hbK : b ∈ K) {R : Measure (L → S)} {R' : Measure (K → S)} [IsProbabilityMeasure R]
    [IsProbabilityMeasure R']
    (h0 : R.map (fun x ↦ x ⟨b, hKL hbK⟩) = R'.map (fun x ↦ x ⟨b, hbK⟩))
    (hR : HasTransitionKernels (fun j (x : L → S) ↦ x j) Filtration.piLE (fun i j : L ↦ μ i j) R)
    (hR' : HasTransitionKernels (fun j (x : K → S) ↦ x j) Filtration.piLE
      (fun i j : K ↦ μ i j) R') :
    R.map (Finset.restrict₂ (π := fun _ ↦ S) hKL) = R' := by
  have hφ : Monotone fun j : K ↦ (⟨j, hKL j.2⟩ : L) := fun i j hij ↦ hij
  have h := map_path_eq_of_bot (b := (⟨b, hbK⟩ : K)) (hasTransitionKernels_timeChange hR hφ) hR'
    (fun i ↦ hb i) h0
  exact h.trans Measure.map_id

/-- A law on the path space whose restrictions to finite sets of times have the kernels `μ` has the
transition kernels `μ`. -/
private theorem hasTransitionKernels_of_finset {b : ι} {Q : Measure (ι → S)}
    [IsProbabilityMeasure Q] (hμ : ∀ ⦃s t⦄, s ≤ t → IsMarkovKernel (μ s t))
    (h : ∀ J : Finset ι, b ∈ J → HasTransitionKernels (fun j (x : J → S) ↦ x j) Filtration.piLE
      (fun i j : J ↦ μ i j) (Q.map J.restrict)) :
    HasTransitionKernels (fun t (x : ι → S) ↦ x t) Filtration.piLE μ Q := by
  classical
  have hm (t : ι) : Measurable fun x : ι → S ↦ x t := measurable_pi_apply t
  have hJ (J : Finset ι) (hbJ : b ∈ J) := hasTransitionKernels_induced_of_map (P := Q)
    (X := fun (j : J) (x : ι → S) ↦ x j) (fun j ↦ hm j) (h J hbJ)
  have hiff (J : Finset ι) (hbJ : b ∈ J) :=
    (hasTransitionKernels_iff (hJ J hbJ).isMarkovKernel).1 (hJ J hbJ)
  rw [← Filtration_induced_eval_eq_piLE]
  refine (hasTransitionKernels_iff hμ).2
    ⟨⟨(Filtration_induced_le_iff hm).1 le_rfl, fun s t hst ↦ ?_⟩, fun s t hst ↦ ?_⟩
  · refine condIndepField_comm.1 (condIndepField_biSup_of_finset (I := Set.Iic s) (hm s).comap_le
      (hm t).comap_le (fun i ↦ (hm i).comap_le) ?_ fun K hK ↦ ?_)
    · exact le_iSup₂ (f := fun i (_ : i ∈ Set.Iic s) ↦
        MeasurableSpace.comap (fun x : ι → S ↦ x i) inferInstance) s (le_refl s)
    · let J := insert b (insert s (insert t K))
      have hbJ : b ∈ J := by simp [J]
      have hsJ : s ∈ J := by simp [J]
      have htJ : t ∈ J := by simp [J]
      have h1 := (hiff J hbJ).1.condIndep (show (⟨s, hsJ⟩ : J) ≤ ⟨t, htJ⟩ from hst)
      refine condIndepField_comm.1 (condIndepField_mono (iSup₂_le fun i hi ↦ ?_) le_rfl h1)
      have hiJ : i ∈ J := by simp [J, hi]
      exact le_iSup₂ (f := fun (j : J) (_ : j ≤ ⟨s, hsJ⟩) ↦
        MeasurableSpace.comap (fun x : ι → S ↦ x j) inferInstance) ⟨i, hiJ⟩ (hK hi)
  · let J : Finset ι := {b, s, t}
    have hbJ : b ∈ J := by simp [J]
    have hsJ : s ∈ J := by simp [J]
    have htJ : t ∈ J := by simp [J]
    exact (hiff J hbJ).2 (show (⟨s, hsJ⟩ : J) ≤ ⟨t, htJ⟩ from hst)

end FiniteTimes

/-! ### 11.4: existence -/

section Existence

variable {ι S : Type*} [LinearOrder ι] [OrderBot ι] [MeasurableSpace S] {μ : ι → ι → Kernel S S}

/-- [kallenberg2021], before Lemma 11.7: the law of a process with transition kernels `μ` is the
path law for `μ` and its initial distribution. -/
theorem isPathLaw_map {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → S} {𝓕 : Filtration ι m} (hX : HasTransitionKernels X 𝓕 μ P) :
    IsPathLaw μ (P.map (X ⊥)) (P.map fun ω t ↦ X t ω) := by
  have hpath : Measurable fun ω t ↦ X t ω :=
    Measurable.of_eval (measurable_of_hasTransitionKernels hX)
  refine ⟨inferInstance, ?_, hasTransitionKernels_eval_map hX⟩
  rw [Measure.map_map (measurable_pi_apply ⊥) hpath]
  rfl

/-- [kallenberg2021], Theorem 11.4 (Kolmogorov), with kernels at equal times equal to the identity.
For a time set with first element `⊥`, a Borel space, a probability measure `ν` and a transition
system `μ`, there is a Markov process with initial distribution `ν` and transition kernels `μ`: the
coordinate process on `ι → S`, under exactly one law. -/
theorem existsUnique_isPathLaw [StandardBorelSpace S] (hμ : Kernel.IsTransitionSystem μ)
    (ν : Measure S) [IsProbabilityMeasure ν] : ∃! Q : Measure (ι → S), IsPathLaw μ ν Q := by
  classical
  have hb : ∀ i : ι, ⊥ ≤ i := fun _ ↦ bot_le
  choose R hRprob hR0 hRker using exists_finset_law hμ hb ν
  have hcomp {K L : Finset ι} (hKL : K ⊆ L) (hK : ⊥ ∈ K) :
      (R L (hKL hK)).map (Finset.restrict₂ (π := fun _ ↦ S) hKL) = R K hK :=
    map_restrict₂_eq hb hKL hK ((hR0 L _).trans (hR0 K hK).symm) (hRker L _) (hRker K hK)
  let F (J : Finset ι) : Measure (J → S) :=
    (R (insert ⊥ J) (Finset.mem_insert_self ⊥ J)).map
      (Finset.restrict₂ (π := fun _ ↦ S) (Finset.subset_insert ⊥ J))
  have hFprob (J : Finset ι) : IsProbabilityMeasure (F J) := by
    have := hRprob _ (Finset.mem_insert_self ⊥ J)
    exact inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))
  have hr {K L : Finset ι} (h : K ⊆ L) : Measurable (Finset.restrict₂ (π := fun _ : ι ↦ S) h) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hF : IsProjectiveMeasureFamily (α := fun _ : ι ↦ S) F := by
    intro L K hKL
    simp only [F]
    rw [← hcomp (Finset.insert_subset_insert ⊥ hKL) (Finset.mem_insert_self ⊥ K)]
    exact (Measure.map_map (hr (Finset.subset_insert ⊥ K))
      (hr (Finset.insert_subset_insert ⊥ hKL))).trans
        (Measure.map_map (hr hKL) (hr (Finset.subset_insert ⊥ L))).symm
  obtain ⟨Q, hQprob, hQ⟩ := exists_isProjectiveLimit (X := fun _ : ι ↦ S) F hF
  have hQR (J : Finset ι) (hJ : ⊥ ∈ J) : Q.map J.restrict = R J hJ :=
    (hQ J).trans (hcomp (Finset.subset_insert ⊥ J) hJ)
  have hbot : Q.map (fun x ↦ x ⊥) = ν := by
    rw [← hR0 {⊥} (Finset.mem_singleton_self ⊥), ← hQR {⊥} (Finset.mem_singleton_self ⊥)]
    exact (Measure.map_map
      (g := fun x : ({⊥} : Finset ι) → S ↦ x ⟨⊥, Finset.mem_singleton_self ⊥⟩)
      (f := Finset.restrict (π := fun _ ↦ S) {⊥}) (measurable_pi_apply _)
      (Finset.measurable_restrict _)).symm
  have hQlaw : IsPathLaw μ ν Q :=
    ⟨hQprob, hbot, hasTransitionKernels_of_finset (b := ⊥) hμ.isMarkovKernel fun J hJ ↦
      (hQR J hJ).symm ▸ hRker J hJ⟩
  exact ⟨Q, hQlaw, fun Q' hQ' ↦ isPathLaw_unique hQ' hQlaw⟩

end Existence

/-! ### 11.4: the counterexample -/

/-- [kallenberg2021], Theorem 11.4, the counterexample to the literal reading: on `{0, 1}` and in
discrete time, the kernels all equal to `δ₀` are probability kernels and satisfy (4), but no process
with these transition kernels starts from `δ₁`. -/
theorem const_dirac_counterexample {μ : ℕ → ℕ → Kernel Bool Bool}
    (hμ : ∀ s t, μ s t = Kernel.const Bool (Measure.dirac false)) :
    (∀ s t, IsMarkovKernel (μ s t)) ∧ (∀ s t v, s ≤ t → t ≤ v → μ s v = μ t v ∘ₖ μ s t) ∧
      ∀ (Ω : Type u) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℕ m) (X : ℕ → Ω → Bool),
        IsProbabilityMeasure P → HasTransitionKernels X 𝓕 μ P →
          P.map (X 0) ≠ Measure.dirac true := by
  refine ⟨fun s t ↦ hμ s t ▸ inferInstance, fun s t v _ _ ↦ ?_, fun Ω m P 𝓕 X hP hX h0 ↦ ?_⟩
  · rw [hμ, hμ, hμ, Kernel.const_comp']
  · have h := map_restrict_eq hX (le_refl 0) MeasurableSet.univ
    rw [Measure.restrict_univ, h0, hμ, Measure.const_comp, measure_univ, one_smul] at h
    have h1 := congrArg (fun ν : Measure Bool ↦ ν {true}) h
    simp at h1

/-- [kallenberg2021], Theorem 11.4: the literal reading, without a condition on the kernels at equal
times, does not hold. -/
theorem not_existsProcessOfChapmanKolmogorovWithoutIdentity : ¬ ExistsProcessOfChapmanKolmogorovWithoutIdentity.{u} := by
  intro h
  obtain ⟨hM, hcomp, hno⟩ := const_dirac_counterexample.{u}
    (μ := fun _ _ ↦ Kernel.const Bool (Measure.dirac false)) fun _ _ ↦ rfl
  obtain ⟨Ω, m, P, 𝓕, X, hP, h0, hX⟩ := h ℕ Bool _ (Measure.dirac true) (fun s t _ ↦ hM s t) hcomp
  exact hno Ω m P 𝓕 X hP hX h0

/-! ### 11.7 -/

section Mixtures

variable {ι S : Type*} [LinearOrder ι] [OrderBot ι] [MeasurableSpace S] {μ : ι → ι → Kernel S S}

/-- The finite-dimensional laws of a path law. -/
private theorem isPathLaw_map_restrict {ν : Measure S} {Q : Measure (ι → S)}
    (hQ : IsPathLaw μ ν Q) (J : Finset ι) : Q.map J.restrict = finKernel μ ⊥ J ∘ₘ ν := by
  have := hQ.isProbabilityMeasure
  rw [← hQ.map_bot]
  exact map_finset_eq hQ.hasTransitionKernels (fun _ ↦ bot_le) J

/-- [kallenberg2021], Lemma 11.7: the path laws `P_x` started from the points `x` depend measurably
on `x`, and `P_ν A = ∫ P_x A ν(dx)` for every initial distribution `ν` and measurable `A`. The
book's case is `μ s t = μ (t - s)` on `ℕ` or `ℝ≥0`. -/
theorem pathLaw_mixture {Q : S → Measure (ι → S)}
    (hQ : ∀ x, IsPathLaw μ (Measure.dirac x) (Q x)) :
    Measurable Q ∧ ∀ (ν : Measure S) (Qν : Measure (ι → S)), IsPathLaw μ ν Qν →
      ∀ A, MeasurableSet A → Qν A = ∫⁻ x, Q x A ∂ν := by
  have hprob (x : S) : IsProbabilityMeasure (Q x) := (hQ x).isProbabilityMeasure
  have hfin (x : S) (J : Finset ι) : (Q x).map J.restrict = finKernel μ ⊥ J x := by
    rw [isPathLaw_map_restrict (hQ x) J, Measure.dirac_bind (Kernel.measurable _)]
  have hmeas : Measurable Q := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders fun A hA ↦ ?_
    obtain ⟨J, C, hC, rfl⟩ := (mem_measurableCylinders _).1 hA
    have h (x : S) : Q x (cylinder J C) = finKernel μ ⊥ J x C := by
      rw [← hfin x J, Measure.map_apply (Finset.measurable_restrict J) hC]
      rfl
    simp only [h]
    exact Kernel.measurable_coe _ hC
  refine ⟨hmeas, fun ν Qν hQν A hA ↦ ?_⟩
  have := hQν.isProbabilityMeasure
  let κ : Kernel S (ι → S) := ⟨Q, hmeas⟩
  have hker (J : Finset ι) : κ.map J.restrict = finKernel μ ⊥ J := by
    ext1 x
    rw [Kernel.map_apply _ (Finset.measurable_restrict J)]
    exact hfin x J
  have hfinite (J : Finset ι) : IsFiniteMeasure (Qν.map J.restrict) := inferInstance
  have h : Qν = κ ∘ₘ ν := by
    refine IsProjectiveLimit.unique (P := fun J ↦ Qν.map J.restrict) (fun J ↦ rfl) fun J ↦ ?_
    rw [Measure.map_comp _ _ (Finset.measurable_restrict J), hker]
    exact (isPathLaw_map_restrict hQν J).symm
  rw [h, Measure.bind_apply hA κ.aemeasurable]
  rfl

/-- [kallenberg2021], Lemma 11.7, with the existence given by Theorem 11.4: a transition system on a
Borel space has a probability kernel `x ↦ P_x` from `S` to the path space, and `P_ν` is the mixture
`∫ P_x ν(dx)`. -/
theorem exists_kernel_isPathLaw [StandardBorelSpace S] (hμ : Kernel.IsTransitionSystem μ) :
    ∃ Q : Kernel S (ι → S), IsMarkovKernel Q ∧ (∀ x, IsPathLaw μ (Measure.dirac x) (Q x)) ∧
      ∀ (ν : Measure S) [IsProbabilityMeasure ν], IsPathLaw μ ν (ν.bind Q) := by
  choose Q hQ _ using fun x : S ↦ existsUnique_isPathLaw hμ (Measure.dirac x)
  obtain ⟨hmeas, hmix⟩ := pathLaw_mixture hQ
  refine ⟨⟨Q, hmeas⟩, ⟨fun x ↦ (hQ x).isProbabilityMeasure⟩, hQ, fun ν hν ↦ ?_⟩
  obtain ⟨Qν, hQν, _⟩ := existsUnique_isPathLaw hμ ν
  have h : Qν = ν.bind Q := Measure.ext fun A hA ↦ by
    rw [hmix ν Qν hQν A hA, Measure.bind_apply hA hmeas.aemeasurable]
  exact h ▸ hQν

end Mixtures

/-! ### 11.11 -/

section Stationarity

variable {Ω ι S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι] [CanonicallyOrderedAdd ι] [Sub ι]
  [OrderedSub ι] [MeasurableSpace S] {X : ι → Ω → S} {𝓕 : Filtration ι m} {μ : ι → Kernel S S}

-- The unused instance is kept, so that the type is that of the main statement.
set_option linter.unusedSectionVars false in
/-- [kallenberg2021], before Lemma 11.11: the law at time `t` of a time-homogeneous Markov process
is `ν (μ t)`, where `ν` is its initial distribution. -/
theorem map_eq_bind_initial (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P) (t : ι) :
    P.map (X t) = (P.map (X 0)).bind (μ t) := by
  have h := map_restrict_eq hX (zero_le : 0 ≤ t) MeasurableSet.univ
  simpa only [Measure.restrict_univ, tsub_zero] using h

/-- [kallenberg2021], Lemma 11.11: a time-homogeneous Markov process with transition kernels `μ t`
and initial distribution `ν` is stationary iff `ν (μ t) = ν` for every `t`. The time sets `ℕ` and
`ℝ≥0` are covered. -/
theorem isStationaryProcess_iff_invariant (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    {ν : Measure S} (hν : P.map (X 0) = ν) :
    IsStationaryProcess X P ↔ ∀ t, (μ t).Invariant ν := by
  have hm := measurable_of_hasTransitionKernels hX
  have hpath : Measurable fun ω s ↦ X s ω := Measurable.of_eval hm
  have hshift (t : ι) : Measurable fun ω s ↦ X (s + t) ω := Measurable.of_eval fun s ↦ hm _
  subst hν
  refine ⟨fun h t ↦ ?_, fun h t ↦ ⟨(hshift t).aemeasurable, hpath.aemeasurable, ?_⟩⟩
  · have h1 := ((h t).comp (measurable_pi_apply (0 : ι))).map_eq
    have h2 : P.map (X (0 + t)) = P.map (X 0) := h1
    rw [zero_add, map_eq_bind_initial hX t] at h2
    exact h2
  · have hφ : Monotone fun s : ι ↦ s + t := fun _ _ hrs ↦ add_le_add_left hrs t
    have hY := hasTransitionKernels_timeChange hX hφ
    simp only [add_tsub_add_eq_tsub_right] at hY
    refine map_path_eq_of_bot hY hX (b := 0) (fun _ ↦ zero_le) ?_
    change P.map (X (0 + t)) = P.map (X 0)
    rw [zero_add, map_eq_bind_initial hX t]
    exact h t

end Stationarity

end Kallenberg.Internal.Markov
