/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.ChartCoefficients
public import Kallenberg.Internal.StochasticGeometry.StoppedUniqueness
-- `import all` for the private `isBoundedCoefficients_state`, `exists_J`
import all Kallenberg.Internal.StochasticGeometry.StoppedUniqueness
import Kallenberg.Internal.Feller.CompactifiedSemigroupChecks
import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
import Kallenberg.StochasticEquations.MartingaleProblems
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff

/-! # Auxiliary results: Equality of stopped problems in coordinates

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`: a
martingale problem on a manifold, stopped at the exit from a small open set, is the stopped
martingale problem in coordinates. Paths are stopped before they are carried from one space to the
other, so that the carried path is continuous and adapted for every path. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory ContinuousMap
open scoped NNReal Topology Manifold BoundedContinuousFunction
open Kallenberg.Internal.StochasticGeometry.CompactOperator Kallenberg.Internal.StochasticGeometry.DenseJets Kallenberg.Internal.StochasticGeometry.SpliceMartingale

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.ChartTransfer

/-! ### Carrying stopped paths from one space to another -/

section Carry

variable {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z'] {U : Set Z} {U' : Set Z'} {h : ℝ≥0} {p : C(ℝ≥0, Z)}

/-- Strictly before the time `cut U h p` the path is in `U`. -/
private lemma mem_of_lt_cut {t : ℝ≥0} (ht : t < cut U h p) : p t ∈ U := by
  by_contra h1
  exact (csInf_le (OrderBot.bddBelow _) (Set.mem_insert_of_mem _ h1)).not_gt ht

/-- If the path does not start in `U`, the time `cut U h p` is `0`. -/
private lemma cut_eq_zero (h0 : p 0 ∉ U) : cut U h p = 0 :=
  le_antisymm (csInf_le (OrderBot.bddBelow _) (Set.mem_insert_of_mem _ h0)) zero_le

/-- Up to the time `cut U h p` a path that starts in `U` is in the closure of `U`. -/
private lemma mem_closure_of_le_cut (h0 : p 0 ∈ U) {t : ℝ≥0} (ht : t ≤ cut U h p) : p t ∈ closure U := by
  rcases ht.lt_or_eq with h1 | rfl
  · exact subset_closure (mem_of_lt_cut h1)
  · rcases eq_zero_or_pos (cut U h p) with h2 | h2
    · rw [h2]
      exact subset_closure h0
    · have h3 : cut U h p ∈ closure (Set.Iio (cut U h p)) := by
        rw [closure_Iio' (a := cut U h p) ⟨0, h2⟩]
        exact Set.mem_Iic.2 le_rfl
      exact map_mem_closure p.continuous h3 fun s hs ↦ mem_of_lt_cut hs

/-- The path `p`, stopped at the time `cut U h p` and carried by the map `φ`. -/
private noncomputable def carry (φ : Z → Z') (U : Set Z) (h : ℝ≥0) (p : C(ℝ≥0, Z)) : C(ℝ≥0, Z') := ofPath fun t ↦ φ (stop U h p t)

/-- The values of a carried path, for a map continuous on the closure of `U`. -/
private lemma carry_apply {φ : Z → Z'} (hφ : ContinuousOn φ (closure U)) (p : C(ℝ≥0, Z)) (t : ℝ≥0) :
    carry φ U h p t = φ (p (min t (cut U h p))) := by
  have h1 : Continuous fun t ↦ φ (stop U h p t) := by
    by_cases h0 : p 0 ∈ U
    · exact hφ.comp_continuous (stop U h p).continuous fun t ↦ mem_closure_of_le_cut h0 (min_le_right _ _)
    · have h2 : (fun t ↦ φ (stop U h p t)) = fun _ ↦ φ (p 0) := by
        funext t
        change φ (p (min t (cut U h p))) = _
        rw [cut_eq_zero h0, min_eq_right zero_le]
      rw [h2]
      exact continuous_const
  rw [carry, ofPath, dite_eq_left_of_eq_true (eq_true h1)]
  rfl

/-- The maps `φ` and `ψ` are inverse to each other between `U` and `U'`, and between their closures,
on which they are continuous. -/
private structure Match (φ : Z → Z') (ψ : Z' → Z) (U : Set Z) (U' : Set Z') : Prop where
  isOpen : IsOpen U
  isOpen' : IsOpen U'
  cont : ContinuousOn φ (closure U)
  cont' : ContinuousOn ψ (closure U')
  maps : Set.MapsTo φ U U'
  maps' : Set.MapsTo ψ U' U
  inv : ∀ y ∈ closure U, ψ (φ y) = y
  inv' : ∀ y ∈ closure U', φ (ψ y) = y

variable {φ : Z → Z'} {ψ : Z' → Z}

/-- The relation `Match` is symmetric. -/
private lemma Match.symm (hm : Match φ ψ U U') : Match ψ φ U' U :=
  ⟨hm.isOpen', hm.isOpen, hm.cont', hm.cont, hm.maps', hm.maps, hm.inv', hm.inv⟩

/-- The carried path has the same exit time. -/
private lemma Match.cut_carry (hm : Match φ ψ U U') (h0 : p 0 ∈ U) : cut U' h (carry φ U h p) = cut U h p := by
  refine le_antisymm ((cut_le_iff hm.isOpen' h _ _).2 ?_) ((cut_le_iff hm.isOpen h _ _).2 ?_)
  · refine ((cut_le_iff hm.isOpen h _ p).1 le_rfl).imp_right fun ⟨s, hs, h1⟩ ↦ ⟨s, hs, fun h2 ↦ h1 ?_⟩
    rw [carry_apply hm.cont, min_eq_left hs] at h2
    rw [← hm.inv _ (mem_closure_of_le_cut h0 hs)]
    exact hm.maps' h2
  · refine ((cut_le_iff hm.isOpen' h _ _).1 le_rfl).imp_right fun ⟨s, hs, h1⟩ ↦ ⟨min s (cut U h p), (min_le_left _ _).trans hs, fun h2 ↦ h1 ?_⟩
    rw [carry_apply hm.cont]
    exact hm.maps h2

/-- A carried path is stopped. -/
private lemma Match.stop_carry (hm : Match φ ψ U U') (h0 : p 0 ∈ U) : stop U' h (carry φ U h p) = carry φ U h p := by
  ext1 t
  change carry φ U h p (min t (cut U' h (carry φ U h p))) = _
  rw [hm.cut_carry h0, carry_apply hm.cont, carry_apply hm.cont, min_assoc, min_self]

/-- Carrying a path back gives the stopped path. -/
private lemma Match.carry_carry (hm : Match φ ψ U U') (h0 : p 0 ∈ U) : carry ψ U' h (carry φ U h p) = stop U h p := by
  ext1 t
  rw [carry_apply hm.cont', hm.cut_carry h0, carry_apply hm.cont, min_assoc, min_self, hm.inv _ (mem_closure_of_le_cut h0 (min_le_right _ _))]
  rfl

/-- The carried path of a stopped path is the carried path. -/
private lemma carry_stop (hu : IsOpen U) (hφ : ContinuousOn φ (closure U)) (p : C(ℝ≥0, Z)) : carry φ U h (stop U h p) = carry φ U h p := by
  have h1 : cut U h (stop U h p) = cut U h p := StoppedUniqueness.cut_congr hu h fun s hs ↦ congrArg p (min_eq_left hs)
  ext1 t
  rw [carry_apply hφ, carry_apply hφ, h1]
  exact congrArg (fun s ↦ φ (p s)) (show min (min t (cut U h p)) (cut U h p) = min t (cut U h p) by rw [min_assoc, min_self])

/-- The carried path stays in the closure. -/
private lemma Match.carry_mem (hm : Match φ ψ U U') (h0 : p 0 ∈ U) (t : ℝ≥0) : carry φ U h p t ∈ closure U' := by
  rw [carry_apply hm.cont]
  exact hm.maps.closure_of_continuousOn hm.cont (mem_closure_of_le_cut h0 (min_le_right _ _))

/-- The process `J` of a carried path, up to the exit time. -/
private lemma Match.J_carry (hm : Match φ ψ U U') (h0 : p 0 ∈ U) {f g : Z →ᵇ ℝ} {f' g' : Z' →ᵇ ℝ}
    (hf : ∀ y ∈ closure U, f' (φ y) = f y) (hg : ∀ y ∈ closure U, g' (φ y) = g y) (t : ℝ≥0) :
    J f' g' (min t (cut U' h (carry φ U h p))) (carry φ U h p) = J f g (min t (cut U h p)) p := by
  have h1 (s : ℝ≥0) (hs : s ≤ cut U h p) : carry φ U h p s = φ (p s) := by rw [carry_apply hm.cont, min_eq_left hs]
  rw [hm.cut_carry h0, J, J, h1 _ (min_le_right _ _), h1 0 zero_le, hf _ (mem_closure_of_le_cut h0 (min_le_right _ _)), hf _ (subset_closure h0),
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [h1 s (hs.2.trans (min_le_right _ _)), hg _ (mem_closure_of_le_cut h0 (hs.2.trans (min_le_right _ _)))]]

/-- Continuity in the initial path of a functional of the carried path, if it vanishes for the paths
that leave the open set. The map `φ` is continuous on an open set that contains the closure of `U`.
-/
private lemma continuous_carry {T : Set Z} (hu : IsOpen U) (hT : IsOpen T) (hUT : closure U ⊆ T) (hφ : ContinuousOn φ T)
    (hU : ∀ y, φ y ∈ U' ↔ y ∈ U) (F : C(ℝ≥0, Z') →ᵇ ℝ) (hF : ∀ p, (∃ s ≤ h, p s ∉ U') → F p = 0) : Continuous fun q ↦ F (carry φ U h q) := by
  have hzero (q : C(ℝ≥0, Z)) (hq : ∃ s ≤ h, q s ∉ U) : F (carry φ U h q) = 0 := by
    obtain ⟨s, hs, h1⟩ : ∃ s ≤ cut U h q, q s ∉ U := by
      rcases (cut_le_iff hu h _ q).1 le_rfl with h1 | h1
      · obtain ⟨s, hs, h2⟩ := hq
        exact ⟨s, hs.trans h1, h2⟩
      · exact h1
    refine hF _ ⟨s, hs.trans (cut_le U h q), ?_⟩
    rwa [carry_apply (hφ.mono hUT), min_eq_left hs, hU]
  refine continuous_iff_continuousAt.2 fun q₀ ↦ ?_
  by_cases hq : ∀ s ≤ h, q₀ s ∈ T
  · let Φ : C(ℝ≥0, Z) → C(ℝ≥0, Z') := fun q ↦ ofPath fun t ↦ φ (q (min t h))
    have hΦ {q : C(ℝ≥0, Z)} (hq : ∀ s ≤ h, q s ∈ T) (t : ℝ≥0) : Φ q t = φ (q (min t h)) := by
      have h1 : Continuous fun t ↦ φ (q (min t h)) := hφ.comp_continuous (by fun_prop) fun t ↦ hq _ (min_le_right _ _)
      change ofPath (fun t ↦ φ (q (min t h))) t = _
      rw [ofPath, dite_eq_left_of_eq_true (eq_true h1)]
      rfl
    have hO : {q : C(ℝ≥0, Z) | Set.MapsTo q (Set.Icc 0 h) T} ∈ 𝓝 q₀ :=
      (isOpen_setOfPred_mapsTo isCompact_Icc hT).mem_nhds fun s hs ↦ hq s hs.2
    have h1 : ContinuousAt (fun q ↦ F (Φ q)) q₀ := by
      refine F.continuous.continuousAt.comp (ContinuousMap.tendsto_nhds_compactOpen.2 fun K hK V hV hKV ↦ ?_)
      have hK' : IsCompact ((fun t ↦ min t h) '' K) := hK.image (by fun_prop)
      have hV' : IsOpen (T ∩ φ ⁻¹' V) := hφ.isOpen_inter_preimage hT hV
      have h2 : Set.MapsTo q₀ ((fun t ↦ min t h) '' K) (T ∩ φ ⁻¹' V) := by
        rintro _ ⟨t, ht, rfl⟩
        refine ⟨hq _ (min_le_right _ _), ?_⟩
        have h3 := hKV ht
        rwa [hΦ hq] at h3
      filter_upwards [hO, (isOpen_setOfPred_mapsTo hK' hV').mem_nhds h2] with q h3 h4 t ht
      rw [hΦ fun s hs ↦ h3 ⟨zero_le, hs⟩]
      exact (h4 ⟨t, ht, rfl⟩).2
    refine h1.congr ?_
    filter_upwards [hO] with q h2
    have h3 : ∀ s ≤ h, q s ∈ T := fun s hs ↦ h2 ⟨zero_le, hs⟩
    by_cases h4 : ∃ s ≤ h, q s ∉ U
    · rw [hzero q h4]
      obtain ⟨s, hs, h5⟩ := h4
      refine hF _ ⟨s, hs, ?_⟩
      rwa [hΦ h3, min_eq_left hs, hU]
    · have h5 : cut U h q = h := by
        refine (cut_le U h q).antisymm ?_
        rcases (cut_le_iff hu h _ q).1 le_rfl with h5 | ⟨s, hs, h5⟩
        · exact h5
        · exact absurd ⟨s, hs.trans (cut_le U h q), h5⟩ h4
      congr 1
      ext1 t
      rw [hΦ h3, carry_apply (hφ.mono hUT), h5]
  · push Not at hq
    obtain ⟨s, hs, h1⟩ := hq
    have h2 : {q : C(ℝ≥0, Z) | q s ∈ (closure U)ᶜ} ∈ 𝓝 q₀ :=
      (isClosed_closure.isOpen_compl.preimage (continuous_eval_const s)).mem_nhds fun h3 ↦ h1 (hUT h3)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [h2] with q h3
    exact (hzero q ⟨s, hs, fun h4 ↦ h3 (subset_closure h4)⟩).symm

end Carry

/-! ### Transfer of stopped martingales -/

section Transfer

variable {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z'] {U : Set Z} {U' : Set Z'} {h : ℝ≥0}
  [MeasurableSpace Z] [BorelSpace Z] [PolishSpace Z] [MeasurableSpace Z'] [BorelSpace Z'] [PolishSpace Z'] {φ : Z → Z'} {ψ : Z' → Z}

omit [MeasurableSpace Z] [BorelSpace Z] [PolishSpace Z] in
/-- The stopped process at a finite time. -/
private lemma stoppedProcess_cut {β : Type*} (M : ℝ≥0 → C(ℝ≥0, Z) → β) (U : Set Z) (h : ℝ≥0) :
    stoppedProcess M (fun p ↦ (cut U h p : WithTop ℝ≥0)) = fun t p ↦ M (min t (cut U h p)) p := by
  funext t p
  simp only [stoppedProcess, ← WithTop.coe_min, StochasticCalculus.WithTop.untopA_coe_nnreal]

/-- The stopped process `J` is adapted. -/
private lemma stronglyAdapted_J_cut (hu : IsOpen U) (f g : Z →ᵇ ℝ) :
    StronglyAdapted (evalFiltration Z) fun t p ↦ J f g (min t (cut U h p)) p := by
  rw [← stoppedProcess_cut]
  exact (stronglyAdapted_J f g).stoppedProcess (continuous_J f g) (cut_stop U hu h).1

omit [BorelSpace Z'] [PolishSpace Z'] in
/-- The carried path is adapted. -/
private lemma adapted_carry (hu : IsOpen U) (hφ : ContinuousOn φ (closure U)) (hφm : Measurable φ) :
    Adapted (evalFiltration Z) fun t p ↦ carry φ U h p t := by
  intro t
  have h1 : StronglyAdapted (evalFiltration Z) fun s (p : C(ℝ≥0, Z)) ↦ p s := fun s ↦
    (measurable_iff_comap_le.2 (Internal.StochasticEquations.comap_eval_le s)).stronglyMeasurable
  have h2 := h1.stoppedProcess (fun p ↦ p.continuous) (cut_stop U hu h).1 t
  rw [stoppedProcess_cut] at h2
  simp only [carry_apply hφ]
  exact hφm.comp h2.measurable

/-- The carried path is a measurable function of the path. -/
private lemma measurable_carry (hu : IsOpen U) (hφ : ContinuousOn φ (closure U)) (hφm : Measurable φ) : Measurable (carry φ U h) :=
  ContinuousMap.measurable_iff_eval.2 fun t ↦ (adapted_carry hu hφ hφm t).mono ((evalFiltration Z).le t) le_rfl

/-- A martingale `J f g`, stopped at the exit time, is a martingale. -/
private lemma martingale_J_cut (hu : IsOpen U) (f g : Z →ᵇ ℝ) {P : Measure C(ℝ≥0, Z)} [IsProbabilityMeasure P]
    (hM : Martingale (J f g) (evalFiltration Z) P) : Martingale (fun t p ↦ J f g (min t (cut U h p)) p) (evalFiltration Z) P := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := Kallenberg.augmentation_isLeast (evalFiltration Z) P
  have hP : IsProbabilityMeasure P.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P
  have h4 := Internal.StochasticEquations.martingale_augmentation_of_continuous hM (.of_forall fun p ↦ continuous_J f g p)
  have h5 := Kallenberg.Internal.StochasticCalculus.martingale_stoppedProcess_of_rc (P := P.completion) h2 h4
    (.of_forall fun p t ↦ (continuous_J f g p).continuousWithinAt) (τ := fun p ↦ (cut U h p : WithTop ℝ≥0))
    fun t ↦ h3 t _ ((cut_stop U hu h).1 t)
  refine Internal.StochasticEquations.martingale_of_martingale_augmentation (𝓕 := evalFiltration Z) ?_ h3 (stronglyAdapted_J_cut hu f g)
  rw [← stoppedProcess_cut]
  exact h5

/-- Transfer of a stopped martingale to the law of the carried path. -/
private lemma Match.martingale (hm : Match φ ψ U U') (hφm : Measurable φ) {f g : Z →ᵇ ℝ} {f' g' : Z' →ᵇ ℝ}
    (hf : ∀ y ∈ closure U, f' (φ y) = f y) (hg : ∀ y ∈ closure U, g' (φ y) = g y) {P : Measure C(ℝ≥0, Z)} [IsProbabilityMeasure P]
    (h0 : ∀ᵐ p ∂P, p 0 ∈ U) (hM : Martingale (fun t p ↦ J f g (min t (cut U h p)) p) (evalFiltration Z) P) :
    Martingale (fun t p ↦ J f' g' (min t (cut U' h p)) p) (evalFiltration Z') (P.map (carry φ U h)) := by
  have h1 (t : ℝ≥0) : Measurable[evalFiltration Z t, evalFiltration Z' t] (carry φ U h) :=
    measurable_iff_comap_le.2 (Internal.StochasticEquations.comap_evalFiltration_le (adapted_carry hm.isOpen hm.cont hφm) t)
  have h2 := stronglyAdapted_J_cut (h := h) hm.isOpen' f' g'
  refine Internal.StochasticEquations.martingale_map (measurable_carry hm.isOpen hm.cont hφm) h1 h2 (hM.congr (fun t ↦ (h2 t).comp_measurable (h1 t)) fun t ↦ ?_)
  filter_upwards [h0] with p hp
  exact (hm.J_carry hp hf hg t).symm

end Transfer

/-! ### Coordinates and test functions -/

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {d : ℕ}

open scoped Classical in
/-- The inverse of the coordinates, with the value `∞` outside the image of the coordinates. -/
private noncomputable def decode (z : LocalCoordinates I S d) (y : Fin d → ℝ) : OnePoint S :=
  if y ∈ z.toOpenPartialHomeomorph.target then ↑(z.toOpenPartialHomeomorph.symm y) else OnePoint.infty

open scoped Classical in
/-- The coordinates, with the value `0` outside their domain. -/
private noncomputable def encode (z : LocalCoordinates I S d) (y : OnePoint S) : Fin d → ℝ :=
  if y ∈ ((↑) : S → OnePoint S) '' z.toOpenPartialHomeomorph.source then y.elim 0 z else 0

/-- The values of `decode` on the image of the coordinates. -/
private lemma decode_of_mem (z : LocalCoordinates I S d) {y : Fin d → ℝ} (hy : y ∈ z.toOpenPartialHomeomorph.target) :
    decode z y = ↑(z.toOpenPartialHomeomorph.symm y) := by
  rw [decode, ite_eq_left hy]

/-- The map `decode` inverts the coordinates. -/
private lemma decode_apply (z : LocalCoordinates I S d) {x : S} (hx : x ∈ z.toOpenPartialHomeomorph.source) : decode z (z x) = ↑x := by
  rw [decode_of_mem z (z.toOpenPartialHomeomorph.map_source hx), z.toOpenPartialHomeomorph.left_inv hx]

/-- The values of `encode` on the domain of the coordinates. -/
private lemma encode_coe (z : LocalCoordinates I S d) {x : S} (hx : x ∈ z.toOpenPartialHomeomorph.source) : encode z ↑x = z x := by
  rw [encode, ite_eq_left (Set.mem_image_of_mem _ hx)]
  rfl

/-- The map `decode` is continuous on the image of the coordinates. -/
private lemma continuousOn_decode (z : LocalCoordinates I S d) : ContinuousOn (decode z) z.toOpenPartialHomeomorph.target :=
  (OnePoint.continuous_coe.comp_continuousOn z.toOpenPartialHomeomorph.continuousOn_symm).congr fun _ hy ↦ decode_of_mem z hy

/-- The map `encode` is continuous on the domain of the coordinates. -/
private lemma continuousOn_encode (z : LocalCoordinates I S d) :
    ContinuousOn (encode z) (((↑) : S → OnePoint S) '' z.toOpenPartialHomeomorph.source) := by
  have h1 : ContinuousOn (fun y : OnePoint S ↦ y.elim 0 z) (((↑) : S → OnePoint S) '' z.toOpenPartialHomeomorph.source) := by
    rintro _ ⟨x, hx, rfl⟩
    have h2 : ContinuousAt ((fun y : OnePoint S ↦ y.elim 0 z) ∘ ((↑) : S → OnePoint S)) x := z.toOpenPartialHomeomorph.continuousAt hx
    exact (OnePoint.continuousAt_coe.2 h2).continuousWithinAt
  exact h1.congr fun y hy ↦ by rw [encode, ite_eq_left hy]

/-- The map `decode` is measurable. -/
private lemma measurable_decode [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] (z : LocalCoordinates I S d) : Measurable (decode z) := by
  classical
  have h1 := (continuousOn_decode z).measurable_piecewise (g := fun _ ↦ OnePoint.infty) continuousOn_const
    z.toOpenPartialHomeomorph.open_target.measurableSet
  convert h1 using 1
  funext y
  by_cases hy : y ∈ z.toOpenPartialHomeomorph.target
  · rw [Set.piecewise_eq_of_mem _ _ _ hy]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hy, decode, ite_eq_right hy]

/-- The map `encode` is measurable. -/
private lemma measurable_encode [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] (z : LocalCoordinates I S d) : Measurable (encode z) := by
  classical
  have h1 := (continuousOn_encode z).measurable_piecewise (g := fun _ ↦ 0) continuousOn_const
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ z.toOpenPartialHomeomorph.open_source).measurableSet
  convert h1 using 1
  funext y
  by_cases hy : y ∈ ((↑) : S → OnePoint S) '' z.toOpenPartialHomeomorph.source
  · rw [Set.piecewise_eq_of_mem _ _ _ hy]
  · rw [Set.piecewise_eq_of_notMem _ _ _ hy, encode, ite_eq_right hy]

/-- The closure of the image of a relatively compact set. -/
private lemma closure_image_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {f : X → Y} {V : Set X}
    (hV : IsCompact (closure V)) (hf : ContinuousOn f (closure V)) : closure (f '' V) ⊆ f '' closure V :=
  closure_minimal (Set.image_mono subset_closure) (hV.image_of_continuousOn hf).isClosed

/-- The coordinates and their inverse match a small open set with its image. -/
private lemma match_coordinates [T2Space S] [LocallyCompactSpace S] (z : LocalCoordinates I S d) {V : Set S} (hV : IsOpen V)
    (hc : IsCompact (closure V)) (hz : closure V ⊆ z.toOpenPartialHomeomorph.source) :
    Match (decode z) (encode z) (z '' V) (((↑) : S → OnePoint S) '' V) := by
  have h1 : closure (z '' V) ⊆ z '' closure V := closure_image_subset hc (z.toOpenPartialHomeomorph.continuousOn.mono hz)
  have h2 : closure (((↑) : S → OnePoint S) '' V) ⊆ ((↑) : S → OnePoint S) '' closure V :=
    closure_image_subset hc OnePoint.continuous_coe.continuousOn
  have h3 := subset_closure.trans hz
  refine ⟨z.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV h3, OnePoint.isOpenEmbedding_coe.isOpenMap _ hV,
    (continuousOn_decode z).mono (h1.trans ?_), (continuousOn_encode z).mono (h2.trans (Set.image_mono hz)), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact z.toOpenPartialHomeomorph.map_source (hz hx)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (decode_apply z (h3 hx)).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, (encode_coe z (h3 hx)).symm⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := h1 hy
    rw [decode_apply z (hz hx), encode_coe z (hz hx)]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := h2 hy
    rw [encode_coe z (hz hx), decode_apply z (hz hx)]

/-- The points sent into the open set by the inverse of the coordinates. -/
private lemma decode_mem_iff (z : LocalCoordinates I S d) {V : Set S} (hz : V ⊆ z.toOpenPartialHomeomorph.source) (y : Fin d → ℝ) :
    decode z y ∈ ((↑) : S → OnePoint S) '' V ↔ y ∈ z '' V := by
  constructor
  · rintro ⟨x, hx, h1⟩
    by_cases hy : y ∈ z.toOpenPartialHomeomorph.target
    · rw [decode_of_mem z hy] at h1
      refine ⟨x, hx, ?_⟩
      rw [OnePoint.coe_injective h1]
      exact z.toOpenPartialHomeomorph.right_inv hy
    · rw [decode, ite_eq_right hy] at h1
      exact absurd h1 (OnePoint.coe_ne_infty x)
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (decode_apply z (hz hx)).symm⟩

/-- A function that is smooth on an open set agrees near a compact subset with a smooth function
with compact support. -/
private lemma exists_test [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] {K O : Set S} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    {f : S → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f O) : ∃ g : C^∞⟮I, S; ℝ⟯, HasCompactSupport g ∧ ∀ᶠ y in 𝓝ˢ K, g y = f y := by
  obtain ⟨g, h1⟩ := SmoothCutoff.extend I hK hO hKO hf
  obtain ⟨q, hq, -, -, h2⟩ := SmoothCutoff.cutoff I hK hO hKO
  refine ⟨q * g, hq.mul_right (f' := g), ?_⟩
  filter_upwards [h1, h2] with y h1 h2
  change q y * g y = f y
  rw [h1, h2, one_mul]

/-- A test function on the manifold is, near a compact subset of the domain of the coordinates, a
test function of the coordinates. -/
private lemma exists_test_coordinates (z : LocalCoordinates I S d) {K : Set S} (hK : IsCompact K) (hKz : K ⊆ z.toOpenPartialHomeomorph.source)
    (f : C^∞⟮I, S; ℝ⟯) : ∃ g ∈ smoothCompactSupport (Fin d → ℝ), ∀ k ∈ K, ∀ᶠ w in 𝓝 k, f w = g (z w) := by
  have h1 : z '' K ⊆ z.toOpenPartialHomeomorph.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact z.toOpenPartialHomeomorph.map_source (hKz hx)
  have h2 : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ) ∞ (fun y ↦ f (z.toOpenPartialHomeomorph.symm y)) z.toOpenPartialHomeomorph.target :=
    f.contMDiff.comp_contMDiffOn z.contMDiffOn_symm
  obtain ⟨g, hg, h3⟩ := exists_test (hK.image_of_continuousOn (z.toOpenPartialHomeomorph.continuousOn.mono hKz))
    z.toOpenPartialHomeomorph.open_target h1 h2
  refine ⟨_, (Kallenberg.Internal.Feller.smoothCompactSupportOfContDiff (g : (Fin d → ℝ) → ℝ) g.contMDiff.contDiff hg).2, fun k hk ↦ ?_⟩
  have h4 : ∀ᶠ y in 𝓝 (z k), g y = f (z.toOpenPartialHomeomorph.symm y) := nhds_le_nhdsSet (Set.mem_image_of_mem _ hk) h3
  filter_upwards [(z.toOpenPartialHomeomorph.continuousAt (hKz hk)).eventually h4,
    z.toOpenPartialHomeomorph.open_source.mem_nhds (hKz hk)] with w h5 h6
  change f w = g (z w)
  rw [h5, z.toOpenPartialHomeomorph.left_inv h6]

/-- A test function of the coordinates is, near a compact subset of their domain, a test function on
the manifold. -/
private lemma exists_test_manifold [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] (z : LocalCoordinates I S d) {K : Set S}
    (hK : IsCompact K) (hKz : K ⊆ z.toOpenPartialHomeomorph.source) {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ f : C^∞⟮I, S; ℝ⟯, HasCompactSupport f ∧ ∀ k ∈ K, ∀ᶠ w in 𝓝 k, f w = g (z w) := by
  obtain ⟨f, hf, h1⟩ := exists_test hK z.toOpenPartialHomeomorph.open_source hKz (hg.contMDiff.comp_contMDiffOn z.contMDiffOn)
  exact ⟨f, hf, fun k hk ↦ nhds_le_nhdsSet hk h1⟩

/-- The process of the martingale problem on the manifold as a process `J`. -/
private lemma exists_J_manifold [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] (D : HessianConnection I S)
    (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯) (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hc : IsSmoothTensorField I c) (f : C^∞⟮I, S; ℝ⟯) (hf : HasCompactSupport f) :
    ∃ F G : OnePoint S →ᵇ ℝ, (∀ x : S, F x = f x) ∧ (∀ x : S, G x = op D a c f x) ∧ inc f (op D a c f) = J F G :=
  ⟨BoundedContinuousFunction.mkOfCompact ⟨_, continuous_elim f.contMDiff.continuous hf⟩,
    BoundedContinuousFunction.mkOfCompact ⟨_, continuous_elim_op D a c hc f hf⟩, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩

end Coordinates

/-! ### The stopped martingale problem on the manifold -/

section Problem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-- The law `P` on the paths in `S ∪ {∞}` solves the martingale problem of the operator
`f ↦ ½ c(∇f) + df(a)` up to the time `r`: for every smooth function with compact support the
increment `inc`, stopped at the time `r`, is a martingale. -/
def IsPiece (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (r : C(ℝ≥0, OnePoint S) → ℝ≥0)
    (P : Measure C(ℝ≥0, OnePoint S)) : Prop :=
  ∀ f : C^∞⟮I, S; ℝ⟯, HasCompactSupport f → Martingale (fun t p ↦ inc f (op D a c f) (min t (r p)) p) (evalFiltration (OnePoint S)) P

/-- Around every point `x` there is an open set `U`, with closure in `S`, on which the stopped
martingale problem is well posed: for every time `h` there is a Markov kernel whose laws solve the
problem up to the exit time `cut U h`, are stopped there, and are the only ones with these
properties for a given initial law in `U`. The integrals of the continuous bounded functionals that
vanish for the paths that leave `U` before the time `h`, and only depend on the path up to `h`, are
continuous in the initial point. -/
theorem patch (D : HessianConnection I S) (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b) (x : S) :
    ∃ U : Set (OnePoint S), IsOpen U ∧ ↑x ∈ U ∧ OnePoint.infty ∉ closure U ∧ ∀ h : ℝ≥0, ∃ k : Kernel (OnePoint S) C(ℝ≥0, OnePoint S),
      IsMarkovKernel k ∧
      (∀ z ∈ U, IsPiece D a c (cut U h) (k z) ∧ ∀ᵐ p ∂k z, p 0 = z ∧ stop U h p = p ∧ ∀ t, p t ∈ closure U) ∧
      (∀ P : Measure C(ℝ≥0, OnePoint S), IsProbabilityMeasure P → (∀ᵐ p ∂P, p 0 ∈ U) → IsPiece D a c (cut U h) P →
        P.map (stop U h) = (P.map (fun p ↦ p 0)).bind k) ∧
      ∀ F : C(ℝ≥0, OnePoint S) →ᵇ ℝ, (∀ p, (∃ s ≤ h, p s ∉ U) → F p = 0) → (∀ p q, (∀ t ≤ h, p t = q t) → F p = F q) →
        ContinuousOn (fun z ↦ ∫ p, F p ∂k z) U := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  obtain ⟨d, z, U₀, V, A, b, hxV, hV, hVU, -, hUc, hUz, hA, hAc, hAp, hb, hbc, hop⟩ := ChartCoefficients.chart D a c hc hn x
  have hKU : closure V ⊆ closure U₀ := hVU.trans subset_closure
  have hK : IsCompact (closure V) := hUc.of_isClosed_subset isClosed_closure hKU
  have hKz : closure V ⊆ z.toOpenPartialHomeomorph.source := hKU.trans hUz
  have hm := match_coordinates z hV hK hKz
  have hφ := measurable_decode z
  have hψ := measurable_encode z
  have hW : closure (z '' V) ⊆ z '' closure V := closure_image_subset hK (z.toOpenPartialHomeomorph.continuousOn.mono hKz)
  have hU : closure (((↑) : S → OnePoint S) '' V) ⊆ ((↑) : S → OnePoint S) '' closure V :=
    closure_image_subset hK OnePoint.continuous_coe.continuousOn
  obtain ⟨κ, hκ, hκu, hκc⟩ := EuclideanLaws.kernel A hA hAc hAp b hb hbc
  have matrixPseudoMetrizable : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  have hAprog : IsProgressiveFunctional (stateFunctional A) :=
    isProgressiveFunctional_stateFunctional (continuous_matrix fun i j ↦ (hA i j).continuous).stronglyMeasurable
  have hbprog : IsProgressiveFunctional (stateFunctional b) := isProgressiveFunctional_stateFunctional hb.continuous.stronglyMeasurable
  obtain ⟨B, -, hB⟩ := StoppedUniqueness.isBoundedCoefficients_state (fun i j ↦ (hA i j).continuous) hAc hb.continuous hbc
  have hbdd : IsBoundedCoefficients (stateFunctional A) (stateFunctional b) := ⟨B, fun t x ↦ hB (x t)⟩
  -- the laws in coordinates
  have hpoint (w : Fin d → ℝ) : IsUniqueLocalMartingaleProblemLaw (stateFunctional A) (stateFunctional b) (Measure.dirac w) (κ w) := by
    have h1 := hκu (Measure.dirac w) inferInstance
    rwa [Measure.dirac_bind κ.measurable w] at h1
  have hstart (w : Fin d → ℝ) : ∀ᵐ q ∂κ w, q 0 = w := by
    have h1 : ∀ᵐ y ∂(κ w).map (fun q ↦ q 0), y = w := by
      rw [(hpoint w).map_eval_zero]
      exact (ae_dirac_iff (p := fun y ↦ y = w) (measurableSet_singleton w)).2 rfl
    exact ae_of_ae_map (measurable_eval 0).aemeasurable h1
  refine ⟨((↑) : S → OnePoint S) '' V, hm.isOpen', Set.mem_image_of_mem _ hxV, fun h1 ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨y, -, h2⟩ := hU h1
    exact OnePoint.coe_ne_infty y h2
  have hdec : Measurable (carry (decode z) (z '' V) h) := measurable_carry hm.isOpen hm.cont hφ
  have henc : Measurable (carry (encode z) (((↑) : S → OnePoint S) '' V) h) := measurable_carry hm.isOpen' hm.cont' hψ
  let k : Kernel (OnePoint S) C(ℝ≥0, OnePoint S) := (κ.comap (encode z) hψ).map (carry (decode z) (z '' V) h)
  have hk (y : OnePoint S) : k y = (κ (encode z y)).map (carry (decode z) (z '' V) h) := by
    rw [Kernel.map_apply _ hdec, Kernel.comap_apply]
  refine ⟨k, Kernel.IsMarkovKernel.map _ hdec, fun y hy ↦ ⟨fun f hf ↦ ?_, ?_⟩, fun P hP h0 hPm ↦ ?_, fun F hF _ ↦ ?_⟩
  · -- existence
    have hy' := hm.maps' hy
    obtain ⟨g, hg, h1⟩ := exists_test_coordinates z hK hKz f
    obtain ⟨F, G, hF, hG, h2⟩ := StoppedUniqueness.exists_J (continuous_matrix fun i j ↦ (hA i j).continuous) hAc hb.continuous hbc hg
    obtain ⟨F', G', hF', hG', h3⟩ := exists_J_manifold D a c hc f hf
    have h4 := (isLocalMartingaleProblemLaw_iff_martingale hAprog hbprog hbdd).1 (hpoint (encode z y)).isLocalMartingaleProblemLaw g hg
    rw [h2] at h4
    rw [hk, h3]
    refine hm.martingale hφ (f := F) (g := G) (fun w hw ↦ ?_) (fun w hw ↦ ?_) ((hstart _).mono fun q hq ↦ by rwa [hq])
      (martingale_J_cut hm.isOpen F G h4)
    · obtain ⟨u, hu, rfl⟩ := hW hw
      rw [decode_apply z (hKz hu), hF', hF]
      exact (h1 u hu).self_of_nhds
    · obtain ⟨u, hu, rfl⟩ := hW hw
      rw [decode_apply z (hKz hu), hG', hG]
      exact hop u (hKU hu) f g hg.1 (h1 u hu)
  · -- the paths of the solution
    have hy' := hm.maps' hy
    have h1 : MeasurableSet {p : C(ℝ≥0, OnePoint S) | p 0 = y ∧ stop (((↑) : S → OnePoint S) '' V) h p = p ∧
        ∀ t, p t ∈ closure (((↑) : S → OnePoint S) '' V)} := by
      have h2 : MeasurableSet {p : C(ℝ≥0, OnePoint S) | ∀ t, p t ∈ closure (((↑) : S → OnePoint S) '' V)} := by
        rw [Set.ofPred_forall]
        exact (isClosed_iInter fun t ↦ isClosed_closure.preimage (continuous_eval_const t)).measurableSet
      exact (measurable_eval 0 (measurableSet_singleton y)).inter
        ((measurableSet_eq_fun (cut_stop _ hm.isOpen' h).2 measurable_id).inter h2)
    rw [hk]
    refine (ae_map_iff hdec.aemeasurable h1).2 ((hstart _).mono fun q hq ↦ ?_)
    have hq' : q 0 ∈ z '' V := by rwa [hq]
    refine ⟨?_, hm.stop_carry hq', hm.carry_mem hq'⟩
    rw [carry_apply hm.cont, min_eq_left zero_le, hq, hm.inv' _ (subset_closure hy)]
  · -- uniqueness
    let P' := P.map (carry (encode z) (((↑) : S → OnePoint S) '' V) h)
    have hP' : IsProbabilityMeasure P' := (Measure.isProbabilityMeasure_map_iff henc.aemeasurable).2 hP
    have h1 := StoppedUniqueness.unique A hA hAc b hb hbc (z '' V) hm.isOpen h P' κ hκu fun g hg ↦ ?_
    · have h2 : P'.map (fun p ↦ p 0) = (P.map fun p ↦ p 0).map (encode z) := by
        rw [Measure.map_map (measurable_eval 0) henc, Measure.map_map hψ (measurable_eval 0)]
        congr 1
        funext p
        change carry _ _ h p 0 = _
        rw [carry_apply hm.cont', min_eq_left zero_le]
        rfl
      have h3 : carry (decode z) (z '' V) h ∘ stop (z '' V) h = carry (decode z) (z '' V) h := funext (carry_stop hm.isOpen hm.cont)
      have h4 := congrArg (Measure.map (carry (decode z) (z '' V) h)) h1
      have h5 := (cut_stop (z '' V) hm.isOpen h).2
      have h6 : Measurable fun w ↦ (κ w).map (carry (decode z) (z '' V) h) := (Measure.measurable_map _ hdec).comp κ.measurable
      rw [Measure.map_map hdec h5, Measure.map_map hdec h5, h3, Measure.map_map hdec henc, h2,
        Measure.map_bind κ.measurable.aemeasurable hdec.aemeasurable,
        Measure.bind_map hψ.aemeasurable h6.aemeasurable] at h4
      rw [Measure.map_congr (g := carry (decode z) (z '' V) h ∘ carry (encode z) (((↑) : S → OnePoint S) '' V) h)
        (h0.mono fun p hp ↦ (hm.symm.carry_carry hp).symm), h4]
      congr 1
      funext y
      exact (hk y).symm
    · obtain ⟨f, hf, h1⟩ := exists_test_manifold z hK hKz hg.1
      obtain ⟨F, G, hF, hG, h2⟩ := StoppedUniqueness.exists_J (continuous_matrix fun i j ↦ (hA i j).continuous) hAc hb.continuous hbc hg
      obtain ⟨F', G', hF', hG', h3⟩ := exists_J_manifold D a c hc f hf
      have h4 := hPm f hf
      rw [h3] at h4
      rw [h2]
      refine hm.symm.martingale hψ (f := F') (g := G') (fun w hw ↦ ?_) (fun w hw ↦ ?_) h0 h4
      · obtain ⟨u, hu, rfl⟩ := hU hw
        rw [encode_coe z (hKz hu), hF', hF]
        exact (h1 u hu).self_of_nhds.symm
      · obtain ⟨u, hu, rfl⟩ := hU hw
        rw [encode_coe z (hKz hu), hG', hG]
        exact (hop u (hKU hu) f g hg.1 (h1 u hu)).symm
  · -- continuity
    have h1 : Continuous fun q ↦ F (carry (decode z) (z '' V) h q) := by
      refine continuous_carry hm.isOpen z.toOpenPartialHomeomorph.open_target (hW.trans ?_) (continuousOn_decode z)
        (decode_mem_iff z (subset_closure.trans hKz)) F hF
      rintro _ ⟨u, hu, rfl⟩
      exact z.toOpenPartialHomeomorph.map_source (hKz hu)
    have h2 := hκc (.ofNormedAddCommGroup _ h1 ‖F‖ fun q ↦ F.norm_coe_le_norm _)
    refine (h2.comp_continuousOn (hm.cont'.mono subset_closure)).congr fun y _ ↦ ?_
    rw [hk, integral_map hdec.aemeasurable F.continuous.aestronglyMeasurable]
    rfl

end Problem

end Kallenberg.Internal.StochasticGeometry.ChartTransfer
