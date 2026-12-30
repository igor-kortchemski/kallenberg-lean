/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Tactic.TFAE
public import Kallenberg.Internal.Process.Independence
public import Kallenberg.Markov.Definitions
public import Kallenberg.Internal.Markov.Kernels
public import Kallenberg.Internal.Markov.MarkovProperty

/-! # Auxiliary results ([kallenberg2021], 11.5)

Lemmas for the proofs of the statements of `Kallenberg.Markov.Increments`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Kallenberg.Internal.Markov

/-! ### Kernels of left translations of a measure -/

section Translate

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

/-- [kallenberg2021], Theorem 11.5: the invariant kernel `r ↦ ν (r⁻¹ B)` on a group, built from a
measure `ν`. -/
noncomputable def translateKernel (ν : Measure G) : Kernel G G :=
  (Kernel.id ×ₖ Kernel.const G ν).map fun p ↦ p.1 * p.2

/-- The value at `r` of the kernel of translations of `ν` is the image of `ν` by `x ↦ r * x`. -/
theorem translateKernel_apply (ν : Measure G) [SFinite ν] (r : G) :
    translateKernel ν r = ν.map fun x ↦ r * x := by
  rw [translateKernel, Kernel.map_apply _ measurable_mul, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map measurable_mul measurable_prodMk_left]
  rfl

/-- The kernel of translations of a probability measure is a probability kernel. -/
theorem isMarkovKernel_translateKernel (ν : Measure G) [IsProbabilityMeasure ν] :
    IsMarkovKernel (translateKernel ν) :=
  Kernel.IsMarkovKernel.map _ measurable_mul

/-- The kernel of translations of a measure is invariant. -/
theorem isEquivariant_translateKernel (ν : Measure G) [SFinite ν] :
    (translateKernel ν).IsEquivariant G := by
  intro r s
  rw [translateKernel_apply, translateKernel_apply,
    Measure.map_map (measurable_const_smul r) (measurable_const_mul s)]
  congr 1
  ext x
  exact mul_assoc r s x

/-- The image of `ρ` by the kernel of translations of `ν` is the image of `ρ ⊗ ν` by the product. -/
theorem translateKernel_comp_apply (ν ρ : Measure G) [SFinite ν] {B : Set G}
    (hB : MeasurableSet B) :
    (translateKernel ν ∘ₘ ρ) B = (ρ.prod ν) ((fun p : G × G ↦ p.1 * p.2) ⁻¹' B) := by
  rw [Measure.bind_apply hB (translateKernel ν).aemeasurable,
    Measure.prod_apply (measurable_mul hB)]
  refine lintegral_congr fun x ↦ ?_
  rw [translateKernel_apply, Measure.map_apply (measurable_const_mul x) hB]
  rfl

end Translate

/-! ### 11.5 -/

section Groups

variable {Ω ι G : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [LinearOrder ι] [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {X : ι → Ω → G} {𝓕 : Filtration ι m}

/-- For an increment independent of `𝓕 s`, the translations of its law give the conditional
probabilities of `X t` given `𝓕 s`. -/
private theorem condProb_translateKernel (hX : HasFilteredIndepIncrements X 𝓕 P) {s t : ι}
    (hst : s ≤ t) {B : Set G} (hB : MeasurableSet B) :
    P⟦X t ⁻¹' B | 𝓕 s⟧ =ᵐ[P]
      fun ω ↦ (translateKernel (P.map fun ω ↦ (X s ω)⁻¹ * X t ω) (X s ω)).real B := by
  have hm (t : ι) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  have hD : Measurable fun ω ↦ (X s ω)⁻¹ * X t ω := (hm s).inv.mul (hm t)
  have := (Measure.isProbabilityMeasure_map_iff (μ := P) hD.aemeasurable).2 ‹_›
  have := isMarkovKernel_translateKernel (P.map fun ω ↦ (X s ω)⁻¹ * X t ω)
  refine (condProb_ae_eq_iff_map_restrict (𝓕.le s) (hX.adapted s) (hm t) _).2
    (fun A hA ↦ Measure.ext fun B hB ↦ ?_) hB
  have hprod : ((P.restrict A).map (X s)).prod (P.map fun ω ↦ (X s ω)⁻¹ * X t ω) =
      (P.restrict A).map fun ω ↦ (X s ω, (X s ω)⁻¹ * X t ω) := by
    refine Measure.prod_eq fun a b ha hb ↦ ?_
    rw [Measure.map_apply ((hm s).prodMk hD) (ha.prod hb), Measure.map_apply (hm s) ha,
      Measure.map_apply hD hb, Measure.restrict_apply (((hm s).prodMk hD) (ha.prod hb)),
      Measure.restrict_apply (hm s ha), mul_comm,
      ← (Indep_iff _ _ _).1 (hX.indep hst) _ _ ⟨b, hb, rfl⟩ ((hX.adapted s ha).inter hA)]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  rw [translateKernel_comp_apply _ _ hB, hprod,
    Measure.map_apply ((hm s).prodMk hD) (measurable_mul hB), Measure.map_apply (hm t) hB]
  congr 1
  ext ω
  simp only [Set.mem_preimage, mul_inv_cancel_left]

/-- With invariant transition kernels, the increment has the law `μ s t 1` on every event
of `𝓕 s`. -/
private theorem measure_inter_increment {μ : ι → ι → Kernel G G}
    (hX : HasTransitionKernels X 𝓕 μ P) {s t : ι} (hst : s ≤ t) (hμ : (μ s t).IsEquivariant G)
    {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) {B : Set G} (hB : MeasurableSet B) :
    P ((fun ω ↦ (X s ω)⁻¹ * X t ω) ⁻¹' B ∩ A) = μ s t 1 B * P A := by
  have hm (t : ι) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  have hD : Measurable fun ω ↦ (X s ω)⁻¹ * X t ω := (hm s).inv.mul (hm t)
  have := hX.isMarkovKernel hst
  have hjoint : (P.restrict A).map (fun ω ↦ (X s ω, X t ω)) =
      (P.restrict A).map (X s) ⊗ₘ μ s t := by
    refine Measure.ext_prod fun {C E} hC hE ↦ ?_
    have h := congrArg (fun ν : Measure G ↦ ν E)
      ((condProb_ae_eq_iff_map_restrict (𝓕.le s) (hX.adapted s) (hm t) (μ s t)).1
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
  have hS : MeasurableSet {p : G × G | p.1⁻¹ * p.2 ∈ B} :=
    (measurable_fst.inv.mul measurable_snd) hB
  have h := congrArg (fun ν : Measure (G × G) ↦ ν {p : G × G | p.1⁻¹ * p.2 ∈ B}) hjoint
  simp only [Measure.map_apply ((hm s).prodMk (hm t)) hS, Measure.compProd_apply hS] at h
  rw [Measure.restrict_apply (((hm s).prodMk (hm t)) hS)] at h
  refine h.trans ?_
  have hconst (x : G) : μ s t x (Prod.mk x ⁻¹' {p : G × G | p.1⁻¹ * p.2 ∈ B}) = μ s t 1 B := by
    rw [isEquivariant_self_iff.1 hμ x _ (measurable_prodMk_left hS)]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, inv_mul_cancel_left]
  simp only [hconst]
  rw [lintegral_const, Measure.map_apply (hm s) MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ]

/-- [kallenberg2021], Theorem 11.5, formula (6): invariant transition kernels of `X` are given by
(6) at every point, not only almost everywhere. -/
theorem apply_eq_of_isEquivariant {μ : ι → ι → Kernel G G} (hX : HasTransitionKernels X 𝓕 μ P)
    {s t : ι} (hst : s ≤ t) (hμ : (μ s t).IsEquivariant G) (r : G) {B : Set G}
    (hB : MeasurableSet B) : μ s t r B = P {ω | r * ((X s ω)⁻¹ * X t ω) ∈ B} := by
  have h := measure_inter_increment hX hst hμ MeasurableSet.univ (measurable_const_mul r hB)
  rw [Set.inter_univ, measure_univ, mul_one] at h
  rw [isEquivariant_self_iff.1 hμ r B hB]
  exact h.symm

/-- [kallenberg2021], Theorem 11.5, from (i) to (ii): a process with invariant transition kernels
has independent increments. -/
theorem hasFilteredIndepIncrements_of_isEquivariant {μ : ι → ι → Kernel G G}
    (hX : HasTransitionKernels X 𝓕 μ P) (hμ : ∀ s t, s ≤ t → (μ s t).IsEquivariant G) :
    HasFilteredIndepIncrements X 𝓕 P := by
  refine ⟨hX.adapted, fun s t hst ↦ (Indep_iff _ _ _).2 ?_⟩
  rintro _ A ⟨B, hB, rfl⟩ hA
  have h := measure_inter_increment hX hst (hμ s t hst) MeasurableSet.univ hB
  rw [Set.inter_univ, measure_univ, mul_one] at h
  rw [measure_inter_increment hX hst (hμ s t hst) hA hB, h]

/-- The kernels of formula (6) form an exact transition system. -/
private theorem isTransitionSystem_translateKernel (hX : HasFilteredIndepIncrements X 𝓕 P) :
    Kernel.IsTransitionSystem fun s t ↦ translateKernel (P.map fun ω ↦ (X s ω)⁻¹ * X t ω) := by
  have hm (t : ι) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  have hD (s t : ι) : Measurable fun ω ↦ (X s ω)⁻¹ * X t ω := (hm s).inv.mul (hm t)
  have hP (s t : ι) : IsProbabilityMeasure (P.map fun ω ↦ (X s ω)⁻¹ * X t ω) :=
    (Measure.isProbabilityMeasure_map_iff (hD s t).aemeasurable).2 ‹_›
  have happ (s t : ι) (r : G) : translateKernel (P.map fun ω ↦ (X s ω)⁻¹ * X t ω) r =
      P.map fun ω ↦ r * ((X s ω)⁻¹ * X t ω) := by
    rw [translateKernel_apply, Measure.map_map (measurable_const_mul r) (hD s t)]
    rfl
  refine ⟨fun s t _ ↦ isMarkovKernel_translateKernel _, fun t ↦ ?_, fun s t v hst htv ↦ ?_⟩
  · refine Kernel.ext fun r ↦ ?_
    rw [happ, Kernel.id_apply]
    simp only [inv_mul_cancel, mul_one, Measure.map_const, measure_univ, one_smul]
  · refine Kernel.ext fun r ↦ Measure.ext fun B hB ↦ ?_
    have hind : IndepFun (fun ω ↦ r * ((X s ω)⁻¹ * X t ω)) (fun ω ↦ (X t ω)⁻¹ * X v ω) P := by
      refine (indep_of_indep_of_le_right (hX.indep htv) ?_).symm
      refine Measurable.comap_le ?_
      exact (((hX.adapted s).mono (𝓕.mono hst) le_rfl).inv.mul (hX.adapted t)).const_mul r
    have hr : Measurable fun ω ↦ r * ((X s ω)⁻¹ * X t ω) := (hD s t).const_mul r
    rw [Kernel.comp_apply, translateKernel_comp_apply _ _ hB, happ, happ,
      ← (indepFun_iff_map_prod_eq_prod_map_map hr.aemeasurable (hD t v).aemeasurable).1 hind,
      Measure.map_apply (hr.prodMk (hD t v)) (measurable_mul hB),
      Measure.map_apply ((hD s v).const_mul r) hB]
    congr 1
    ext ω
    simp only [Set.mem_preimage, mul_assoc, mul_inv_cancel_left]

/-- [kallenberg2021], Theorem 11.5, formula (6): a process with `𝓕`-independent increments has the
transition kernels `μ s t (r, B) = P((X s)⁻¹ X t ∈ r⁻¹ B)`, and they form a transition system. -/
theorem exists_transitionKernels_of_indepIncrements (hX : HasFilteredIndepIncrements X 𝓕 P) :
    ∃ μ : ι → ι → Kernel G G, Kernel.IsTransitionSystem μ ∧ HasTransitionKernels X 𝓕 μ P ∧
      ∀ s t, s ≤ t → ∀ r B, MeasurableSet B →
        μ s t r B = P {ω | r * ((X s ω)⁻¹ * X t ω) ∈ B} := by
  have hm (t : ι) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  have hsys := isTransitionSystem_translateKernel hX
  refine ⟨_, hsys, ⟨hX.adapted, hsys.isMarkovKernel,
    fun s t hst B hB ↦ condProb_translateKernel hX hst hB⟩, fun s t _ r B hB ↦ ?_⟩
  have hD : Measurable fun ω ↦ (X s ω)⁻¹ * X t ω := (hm s).inv.mul (hm t)
  rw [translateKernel_apply, Measure.map_apply (measurable_const_mul r) hB,
    Measure.map_apply hD (measurable_const_mul r hB)]
  rfl

/-- [kallenberg2021], Theorem 11.5, the equivalence of (i) and (ii): `X` is `𝓕`-Markov with
invariant transition kernels iff it has `𝓕`-independent increments. The kernels may be asked to
satisfy (3) only, or to form an exact transition system. -/
theorem spaceHomogeneous_tfae :
    [∃ μ : ι → ι → Kernel G G, HasTransitionKernels X 𝓕 μ P ∧
        ∀ s t, s ≤ t → (μ s t).IsEquivariant G,
      ∃ μ : ι → ι → Kernel G G, Kernel.IsTransitionSystem μ ∧ HasTransitionKernels X 𝓕 μ P ∧
        ∀ s t, s ≤ t → (μ s t).IsEquivariant G,
      HasFilteredIndepIncrements X 𝓕 P].TFAE := by
  tfae_have 1 → 3 := fun ⟨_, hX, hμ⟩ ↦ hasFilteredIndepIncrements_of_isEquivariant hX hμ
  tfae_have 3 → 2 := fun hX ↦ by
    obtain ⟨μ, hsys, hker, h6⟩ := exists_transitionKernels_of_indepIncrements hX
    refine ⟨μ, hsys, hker, fun s t hst ↦ isEquivariant_self_iff.2 fun r B hB ↦ ?_⟩
    have h1 := h6 s t hst 1 {x | r * x ∈ B} (measurable_const_mul r hB)
    rw [h6 s t hst r B hB, h1]
    simp only [one_mul, Set.mem_ofPred_eq]
  tfae_have 2 → 1 := fun ⟨μ, _, hX, hμ⟩ ↦ ⟨μ, hX, hμ⟩
  tfae_finish

/-! ### Independent increments for the induced filtration -/

/-- If `U` is independent of `(W, V)` and `W` of `V`, then `(U, W)` is independent of `V`. -/
private theorem indepFun_prodMk_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {U : Ω → α} {W : Ω → β} {V : Ω → γ} (hU : Measurable U)
    (hW : Measurable W) (hV : Measurable V) (h1 : IndepFun U (fun ω ↦ (W ω, V ω)) P)
    (h2 : IndepFun W V P) : IndepFun (fun ω ↦ (U ω, W ω)) V P := by
  refine (indepFun_iff_map_prod_eq_prod_map_map (hU.prodMk hW).aemeasurable hV.aemeasurable).2 ?_
  refine Measure.ext_prod₃_iff'.2 fun {a b c} ha hb hc ↦ ?_
  rw [Measure.prod_prod, Measure.map_apply ((hU.prodMk hW).prodMk hV) ((ha.prod hb).prod hc),
    Measure.map_apply (hU.prodMk hW) (ha.prod hb), Measure.map_apply hV hc]
  have e1 := h1.measure_inter_preimage_eq_mul _ _ ha (hb.prod hc)
  have e2 := h2.measure_inter_preimage_eq_mul _ _ hb hc
  have e3 := h1.measure_inter_preimage_eq_mul _ _ ha (hb.prod MeasurableSet.univ)
  simp only [Set.mk_preimage_prod, Set.preimage_univ, Set.inter_univ] at e1 e2 e3 ⊢
  rw [Set.inter_assoc, e1, e2, e3, mul_assoc]

/-- The independence of increments from the past, applied along finitely many times. -/
private theorem iIndepFun_increments [OrderBot ι] (hX : HasFilteredIndepIncrements X 𝓕 P) (n : ℕ)
    (t : Fin (n + 1) → ι) (ht : Monotone t) :
    iIndepFun (fun (i : Fin n) ω ↦ (X (t i.castSucc) ω)⁻¹ * X (t i.succ) ω) P ∧
      IndepFun (X ⊥) (fun ω (i : Fin n) ↦ (X (t i.castSucc) ω)⁻¹ * X (t i.succ) ω) P := by
  have hm (t : ι) : Measurable (X t) := (hX.adapted t).mono (𝓕.le t) le_rfl
  -- the times, continued by the last one, and the sequence of `X ⊥` and of the increments
  obtain ⟨T, hT, hTt⟩ : ∃ T : ℕ → ι, Monotone T ∧
      ∀ i : Fin n, T i = t i.castSucc ∧ T (i + 1) = t i.succ :=
    ⟨fun i ↦ t ⟨min i n, Nat.lt_succ_of_le (min_le_right i n)⟩,
      fun i j hij ↦ ht (Fin.mk_le_mk.2 (min_le_min_right n hij)),
      fun i ↦ ⟨congrArg t (Fin.ext (min_eq_left i.2.le)),
        congrArg t (Fin.ext (min_eq_left i.2))⟩⟩
  obtain ⟨Y, hY0, hYS⟩ : ∃ Y : ℕ → Ω → G, Y 0 = X ⊥ ∧
      ∀ j, Y (j + 1) = fun ω ↦ (X (T j) ω)⁻¹ * X (T (j + 1)) ω :=
    ⟨fun i ↦ Nat.casesOn i (X ⊥) fun j ω ↦ (X (T j) ω)⁻¹ * X (T (j + 1)) ω, rfl, fun _ ↦ rfl⟩
  have hYm (i : ℕ) : Measurable (Y i) := by
    cases i with
    | zero => rw [hY0]; exact hm ⊥
    | succ j => rw [hYS]; exact (hm _).inv.mul (hm _)
  have hYT (i : Fin n) : Y (i + 1) = fun ω ↦ (X (t i.castSucc) ω)⁻¹ * X (t i.succ) ω := by
    rw [hYS, (hTt i).1, (hTt i).2]
  have hY : iIndepFun Y P := by
    refine iIndep_of_indep_initialSegments fun j ↦ ?_
    rw [hYS]
    refine (indep_of_indep_of_le_right (hX.indep (hT j.le_succ)) (iSup₂_le fun k hk ↦ ?_)).symm
    refine Measurable.comap_le ?_
    have had {r : ι} (hr : r ≤ T j) : Measurable[𝓕 (T j)] (X r) :=
      (hX.adapted r).mono (𝓕.mono hr) le_rfl
    cases k with
    | zero => rw [hY0]; exact had bot_le
    | succ k =>
      have hk' : k + 1 ≤ j := hk
      rw [hYS]
      exact (had (hT (k.le_succ.trans hk'))).inv.mul (had (hT hk'))
  constructor
  · have h := hY.precomp (g := fun i : Fin n ↦ (i : ℕ) + 1)
      fun i j hij ↦ Fin.ext (Nat.succ_injective hij)
    simpa only [hYT] using h
  · have hφ : Measurable fun x : ({0} : Set ℕ) → G ↦ x ⟨0, rfl⟩ := measurable_pi_apply _
    have h := (hY.indepFun_set {0} {0}ᶜ disjoint_compl_right hYm).comp hφ
      (ψ := fun x (i : Fin n) ↦ x ⟨(i : ℕ) + 1, Nat.succ_ne_zero _⟩)
      (Measurable.of_eval fun i ↦ measurable_pi_apply _)
    have hvec : (fun ω (i : Fin n) ↦ (X (t i.castSucc) ω)⁻¹ * X (t i.succ) ω) =
        fun ω (i : Fin n) ↦ Y (i + 1) ω :=
      funext fun ω ↦ funext fun i ↦ (congrFun (hYT i) ω).symm
    rw [hvec, ← hY0]
    exact h

/-- Finitely many times before `s` may be listed increasingly, from `⊥` to `s`. -/
private theorem exists_monotone_times [OrderBot ι] (s : ι) (J : Finset ι) (hJ : ∀ r ∈ J, r ≤ s) :
    ∃ (n : ℕ) (e : Fin (n + 1) → ι), Monotone e ∧ e 0 = ⊥ ∧ e (Fin.last n) = s ∧
      ∀ r ∈ J, ∃ i, e i = r := by
  have hpos : (insert ⊥ (insert s J)).card ≠ 0 :=
    Finset.card_ne_zero_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  let e := (insert ⊥ (insert s J)).orderEmbOfFin hn
  have hrange (r : ι) (hr : r ∈ insert ⊥ (insert s J)) : ∃ i, e i = r := by
    have h := Finset.range_orderEmbOfFin _ hn
    exact h.symm.subset hr
  have hmem (i : Fin (n + 1)) : e i ≤ s := by
    have h := Finset.orderEmbOfFin_mem _ hn i
    rcases Finset.mem_insert.1 h with h | h
    · exact h.trans_le bot_le
    · rcases Finset.mem_insert.1 h with h | h
      · exact h.le
      · exact hJ _ h
  refine ⟨n, e, e.monotone, ?_, ?_, fun r hr ↦
    hrange r (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr))⟩
  · obtain ⟨i, hi⟩ := hrange ⊥ (Finset.mem_insert_self _ _)
    exact le_bot_iff.1 ((e.monotone (Fin.zero_le i)).trans hi.le)
  · obtain ⟨i, hi⟩ := hrange s (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    exact le_antisymm (hmem _) (hi.ge.trans (e.monotone (Fin.le_last i)))

/-- The last increment is independent of `X ⊥` and of the previous increments. -/
private theorem indepFun_last_increment [OrderBot ι] (hX : ∀ t, Measurable (X t)) {n : ℕ}
    (T : Fin (n + 2) → ι)
    (h1 : iIndepFun (fun (i : Fin (n + 1)) ω ↦ (X (T i.castSucc) ω)⁻¹ * X (T i.succ) ω) P)
    (h2 : IndepFun (X ⊥)
      (fun ω (i : Fin (n + 1)) ↦ (X (T i.castSucc) ω)⁻¹ * X (T i.succ) ω) P) :
    IndepFun (fun ω ↦ (X ⊥ ω, fun i : Fin n ↦
        (X (T i.castSucc.castSucc) ω)⁻¹ * X (T i.castSucc.succ) ω))
      (fun ω ↦ (X (T (Fin.last n).castSucc) ω)⁻¹ * X (T (Fin.last n).succ) ω) P := by
  have hD (s t : ι) : Measurable fun ω ↦ (X s ω)⁻¹ * X t ω := (hX s).inv.mul (hX t)
  refine indepFun_prodMk_left (hX ⊥) (Measurable.of_eval fun i ↦ hD _ _) (hD _ _) ?_ ?_
  · exact h2.comp (φ := id)
      (ψ := fun x : Fin (n + 1) → G ↦ ((fun i : Fin n ↦ x i.castSucc), x (Fin.last n)))
      measurable_id ((Measurable.of_eval fun i ↦ measurable_pi_apply _).prodMk
        (measurable_pi_apply _))
  · have h3 := h1.indepFun_set {Fin.last n}ᶜ {Fin.last n} disjoint_compl_left fun i ↦ hD _ _
    have hψ : Measurable fun x : ({Fin.last n} : Set (Fin (n + 1))) → G ↦ x ⟨Fin.last n, rfl⟩ :=
      measurable_pi_apply _
    exact h3.comp
      (φ := fun x (i : Fin n) ↦ x ⟨i.castSucc, (Fin.castSucc_lt_last i).ne⟩)
      (Measurable.of_eval fun i ↦ measurable_pi_apply _) hψ

omit [MeasurableInv G] in
/-- The values at the times `e` are functions of `X ⊥` and of the increments between them. -/
private theorem comap_le_comap_increments [OrderBot ι] {n : ℕ} (e : Fin (n + 1) → ι)
    (he0 : e 0 = ⊥) (i : Fin (n + 1)) :
    MeasurableSpace.comap (X (e i)) inferInstance ≤ MeasurableSpace.comap
      (fun ω ↦ (X ⊥ ω, fun i : Fin n ↦ (X (e i.castSucc) ω)⁻¹ * X (e i.succ) ω))
      inferInstance := by
  refine Measurable.comap_le ?_
  have hZ : Measurable[MeasurableSpace.comap
      (fun ω ↦ (X ⊥ ω, fun i : Fin n ↦ (X (e i.castSucc) ω)⁻¹ * X (e i.succ) ω)) inferInstance]
      (fun ω ↦ (X ⊥ ω, fun i : Fin n ↦ (X (e i.castSucc) ω)⁻¹ * X (e i.succ) ω)) :=
    comap_measurable _
  induction i using Fin.induction with
  | zero =>
    rw [he0]
    exact measurable_fst.comp hZ
  | succ i ih =>
    have hi : X (e i.succ) =
        fun ω ↦ X (e i.castSucc) ω * ((X (e i.castSucc) ω)⁻¹ * X (e i.succ) ω) :=
      funext fun ω ↦ (mul_inv_cancel_left _ _).symm
    rw [hi]
    exact ih.mul ((measurable_pi_apply i).comp (measurable_snd.comp hZ))

/-- The increment after `s` is independent of finitely many values up to `s`. -/
private theorem indep_finset_increment [OrderBot ι] (hX : ∀ t, Measurable (X t))
    (h : ∀ (n : ℕ) (t : Fin (n + 1) → ι), Monotone t →
      iIndepFun (fun (i : Fin n) ω ↦ (X (t i.castSucc) ω)⁻¹ * X (t i.succ) ω) P ∧
        IndepFun (X ⊥) (fun ω (i : Fin n) ↦ (X (t i.castSucc) ω)⁻¹ * X (t i.succ) ω) P)
    {s t : ι} (hst : s ≤ t) (J : Finset ι) (hJ : ∀ r ∈ J, r ≤ s) :
    Indep (⨆ r ∈ J, MeasurableSpace.comap (X r) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (X s ω)⁻¹ * X t ω) inferInstance) P := by
  obtain ⟨n, e, he, he0, hes, hJe⟩ := exists_monotone_times s J hJ
  -- the times `e` followed by `t`
  obtain ⟨T, hT1, hT2⟩ : ∃ T : Fin (n + 2) → ι, (∀ i : Fin (n + 1), T i.castSucc = e i) ∧
      T (Fin.last (n + 1)) = t :=
    ⟨Fin.snoc (α := fun _ ↦ ι) e t, fun i ↦ Fin.snoc_castSucc (α := fun _ ↦ ι) _ _ _,
      Fin.snoc_last (α := fun _ ↦ ι) _ _⟩
  have hT : Monotone T := by
    refine Fin.monotone_iff_le_succ.2 fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [hT1, Fin.succ_last, hT2, hes]
      exact hst
    · rw [hT1, Fin.succ_castSucc, hT1]
      exact he (Fin.castSucc_le_succ j)
  have h3 := indepFun_last_increment hX T (h (n + 1) T hT).1 (h (n + 1) T hT).2
  simp only [Fin.succ_castSucc, Fin.succ_last, hT1, hT2, hes] at h3
  refine indep_of_indep_of_le_left h3 (iSup₂_le fun r hr ↦ ?_)
  obtain ⟨i, rfl⟩ := hJe r hr
  exact comap_le_comap_increments e he0 i

omit [Group G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- The induced σ-field at `s` is the supremum of those of finitely many times up to `s`. -/
private theorem induced_eq_iSup_finset (hX : ∀ t, Measurable (X t)) (s : ι) :
    (Filtration.induced X hX) s =
      ⨆ J : Finset {r // r ≤ s}, ⨆ r ∈ J, MeasurableSpace.comap (X r) inferInstance :=
  (iSup_subtype' (p := fun r ↦ r ≤ s)
    (f := fun r _ ↦ MeasurableSpace.comap (X r) inferInstance)).trans (iSup_eq_iSup_finset _)

/-- The increment after `s` is independent of the induced σ-field at `s`. -/
private theorem indep_induced_increment [OrderBot ι] (hX : ∀ t, Measurable (X t))
    (h : ∀ (n : ℕ) (t : Fin (n + 1) → ι), Monotone t →
      iIndepFun (fun (i : Fin n) ω ↦ (X (t i.castSucc) ω)⁻¹ * X (t i.succ) ω) P ∧
        IndepFun (X ⊥) (fun ω (i : Fin n) ↦ (X (t i.castSucc) ω)⁻¹ * X (t i.succ) ω) P)
    {s t : ι} (hst : s ≤ t) :
    Indep ((Filtration.induced X hX) s)
      (MeasurableSpace.comap (fun ω ↦ (X s ω)⁻¹ * X t ω) inferInstance) P := by
  have hD : Measurable fun ω ↦ (X s ω)⁻¹ * X t ω := (hX s).inv.mul (hX t)
  rw [induced_eq_iSup_finset]
  refine indep_iSup_of_directed_le (fun J ↦ ?_)
    (fun J ↦ iSup₂_le fun r _ ↦ (hX r).comap_le) hD.comap_le fun I J ↦ ⟨I ∪ J,
      biSup_mono fun _ ↦ Finset.mem_union_left J, biSup_mono fun _ ↦ Finset.mem_union_right I⟩
  have hJ := indep_finset_increment hX h hst (J.map (Function.Embedding.subtype _)) fun r hr ↦ by
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.1 hr
    exact q.2
  refine indep_of_indep_of_le_left hJ (iSup₂_le fun r hr ↦ ?_)
  exact le_iSup₂ (f := fun r (_ : r ∈ J.map (Function.Embedding.subtype _)) ↦
    MeasurableSpace.comap (X r) inferInstance) (r : ι) (Finset.mem_map_of_mem _ hr)

/-- [kallenberg2021], before Theorem 11.5: for the induced filtration and a time set with first
element `⊥`, the increments are `𝓕`-independent iff, for all `t₀ ≤ ⋯ ≤ tₙ`, the increments between
these times are mutually independent and jointly independent of `X ⊥`. -/
theorem hasFilteredIndepIncrements_induced_iff [OrderBot ι] (hX : ∀ t, Measurable (X t)) :
    HasFilteredIndepIncrements X (Filtration.induced X hX) P ↔
      ∀ (n : ℕ) (t : Fin (n + 1) → ι), Monotone t →
        iIndepFun (fun (i : Fin n) ω ↦ (X (t i.castSucc) ω)⁻¹ * X (t i.succ) ω) P ∧
          IndepFun (X ⊥) (fun ω (i : Fin n) ↦ (X (t i.castSucc) ω)⁻¹ * X (t i.succ) ω) P := by
  constructor
  · intro h n t ht
    exact iIndepFun_increments h n t ht
  · intro h
    have hadapted : Adapted (Filtration.induced X hX) X := (Filtration_induced_le_iff hX).1 le_rfl
    exact ⟨hadapted, fun s t hst ↦ (indep_induced_increment hX h hst).symm⟩

end Groups

end Kallenberg.Internal.Markov
