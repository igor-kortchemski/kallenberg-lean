/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.ArrayUniform
public import Kallenberg.Internal.Exchangeability.UniformFamilyChecks
public import Kallenberg.Internal.Exchangeability.InvariantConditionalCoding
public import Kallenberg.Internal.Exchangeability.SeparateCodingExtension
public import Kallenberg.Internal.Exchangeability.DissociatedArrayIndependence
public import Kallenberg.Internal.Exchangeability.ArrayRepresentationInLaw
public import Kallenberg.Internal.Exchangeability.ShellMeasurability
public import Kallenberg.Internal.Exchangeability.ShellFieldProperties
public import Kallenberg.Internal.Exchangeability.RotatableConditionalIndependence
public import Kallenberg.Internal.Exchangeability.RotatableUniformFamilies
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

/-! # Auxiliary results: Coding of dissociated arrays and of shell-measurable arrays

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.DissociatedArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

universe u v w

namespace Kallenberg.Internal.Exchangeability

/-! ### Freezing a uniform parameter -/

/-- Freezing a uniform parameter: if a family `X` has the law of `F (α, U)`, where `α` is uniform,
independent of the uniform family `U`, and `X` is independent of `α`, then there is a value `a` of
`α` such that `X` has the law of `F (a, U)`. -/
theorem exists_identDistrib_freeze_uniform
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type v} [MeasurableSpace S] [StandardBorelSpace S]
    {ι : Type*} [Countable ι] {κ : Type*} [Countable κ]
    {α : Ω → I} {U : κ → Ω → I} {X : ι → Ω → S}
    {F : ι → I × (κ → I) → S}
    (hX : ∀ k, Measurable (X k)) (hF : ∀ k, Measurable (F k))
    (hα : Measurable α) (hα_law : HasLaw α volume P)
    (hU : IsUniformFamily U P)
    (hαU : IndepFun α (fun ω j => U j ω) P)
    (hae : ∀ k, ∀ᵐ ω ∂P, X k ω = F k (α ω, fun j => U j ω))
    (hind : IndepFun (fun ω k => X k ω) α P) :
    ∃ a : I, IdentDistrib (fun ω k => X k ω) (fun ω k => F k (a, fun j => U j ω)) P P := by
  classical
  let νκ : Measure (κ → I) := Measure.infinitePi fun _ : κ => (volume : Measure I)
  let Y : Ω → (ι → S) := fun ω k => X k ω
  have hY : Measurable Y := measurable_pi_iff.mpr hX
  let W : Ω → (κ → I) := fun ω j => U j ω
  have hW : Measurable W := measurable_pi_iff.mpr hU.measurable
  have hWlaw : HasLaw W νκ P := (isUniformFamily_iff_hasLaw_infinitePi hU.measurable).mp hU
  have hWmap : P.map W = νκ := hWlaw.map_eq
  obtain ⟨Pset, hPcount, hPpi, hPgen⟩ := exists_countable_piSystem_generateFrom (ι → S)
  have : Countable Pset := hPcount.to_subtype
  have hPmeas : ∀ B ∈ Pset, MeasurableSet B := fun B hB => by
    have h : MeasurableSet[MeasurableSpace.generateFrom Pset] B :=
      MeasurableSpace.measurableSet_generateFrom hB
    rwa [hPgen] at h
  let BFun (B : Set (ι → S)) : I × (κ → I) → ℝ :=
    fun p => B.indicator (1 : (ι → S) → ℝ) (fun k => F k p)
  have hBFun_meas (B : Set (ι → S)) (hB : MeasurableSet B) : Measurable (BFun B) := by
    have hfam : Measurable fun p : I × (κ → I) => (fun k : ι => F k p) :=
      measurable_pi_iff.mpr fun k => hF k
    have hindicator : Measurable (B.indicator (1 : (ι → S) → ℝ)) :=
      Measurable.indicator measurable_const hB
    exact hindicator.comp hfam
  have hBFun_bound (B : Set (ι → S)) (p : I × (κ → I)) : ‖BFun B p‖ ≤ 1 := by
    by_cases hp : (fun k : ι => F k p) ∈ B <;> simp [BFun, Set.indicator_of_mem, Set.indicator_of_notMem, hp]
  let q (B : Set (ι → S)) (a : I) : ℝ := ∫ u, BFun B (a, u) ∂νκ
  have hq_meas (B : Set (ι → S)) (hB : MeasurableSet B) : Measurable (q B) :=
    (hBFun_meas B hB).stronglyMeasurable.integral_prod_right'.measurable
  have hq_ae_volume (B : Set (ι → S)) (hB : MeasurableSet B) :
      ∀ᵐ a ∂(volume : Measure I), q B a = (P.map Y B).toReal := by
    let A : Set Ω := Y ⁻¹' B
    have hA : MeasurableSet A := hY hB
    let g : Ω → ℝ := fun ω => (B.indicator (1 : (ι → S) → ℝ)) (Y ω)
    have hg_eq : g = A.indicator (1 : Ω → ℝ) := by
      funext ω
      by_cases h : Y ω ∈ B <;> simp [g, A, h]
    have hg_strong : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] g := by
      have hindicator : Measurable (B.indicator (1 : (ι → S) → ℝ)) :=
        Measurable.indicator measurable_const hB
      have hmeas : Measurable[MeasurableSpace.comap Y inferInstance] g :=
        hindicator.comp (comap_measurable Y)
      exact hmeas.stronglyMeasurable
    have hindB : Indep (MeasurableSpace.comap Y inferInstance) (MeasurableSpace.comap α inferInstance) P :=
      (IndepFun_iff_Indep (fun ω k => X k ω) α P).mp hind
    have hcond_ind : P[g | MeasurableSpace.comap α inferInstance] =ᵐ[P] fun _ => ∫ ω, g ω ∂P :=
      condExp_indep_eq hY.comap_le hα.comap_le hg_strong hindB
    have hint_eq : ∫ ω, g ω ∂P = (P.map Y B).toReal := by
      have h1 : ∫ ω, g ω ∂P = P.real A := by
        rw [hg_eq]
        exact integral_indicator_one hA
      rw [h1, Measure.real_def, Measure.map_apply hY hB]
    have hcongr : (fun ω => BFun B (α ω, W ω)) =ᵐ[P] g := by
      filter_upwards [ae_all_iff.2 hae] with ω hω
      have hfun : (fun k => F k (α ω, W ω)) = Y ω := by
        funext k
        exact (hω k).symm
      simp [BFun, g, hfun]
    have hBFun_meas' := hBFun_meas B hB
    have hBFun_bound' := hBFun_bound B
    have hfub := condExp_comp_prodMk_ae_eq_of_indepFun hα hW hαU hBFun_meas' hBFun_bound'
    have hfub' : P[fun ω => BFun B (α ω, W ω) | MeasurableSpace.comap α inferInstance] =ᵐ[P]
        fun ω => q B (α ω) := by
      simpa [q, hWmap] using hfub
    have hrewrite : P[g | MeasurableSpace.comap α inferInstance] =ᵐ[P] fun ω => q B (α ω) :=
      (condExp_congr_ae hcongr).symm.trans hfub'
    have hq_const_ae : ∀ᵐ ω ∂P, q B (α ω) = (P.map Y B).toReal := by
      filter_upwards [hcond_ind, hrewrite] with ω h1 h2
      calc
        q B (α ω) = (P[g | MeasurableSpace.comap α inferInstance]) ω := h2.symm
        _ = ∫ ω, g ω ∂P := h1
        _ = (P.map Y B).toReal := hint_eq
    have hnullP : P {ω : Ω | q B (α ω) ≠ (P.map Y B).toReal} = 0 := by
      simpa [ne_eq] using (MeasureTheory.ae_iff.mp hq_const_ae)
    rw [ae_iff]
    have hmeas_neq : MeasurableSet {a : I | q B a ≠ (P.map Y B).toReal} :=
      (measurableSet_eq_fun (hq_meas B hB) measurable_const).compl
    rw [← hα_law.measure_eq (p := fun a => q B a ≠ (P.map Y B).toReal) hmeas_neq]
    simpa [ne_eq] using hnullP
  have hgood : ∀ᵐ a ∂(volume : Measure I), ∀ B ∈ Pset, q B a = (P.map Y B).toReal := by
    have h_all : ∀ᵐ a ∂(volume : Measure I), ∀ B : Pset,
        q (B : Set (ι → S)) a = (P.map Y (B : Set (ι → S))).toReal :=
      ae_all_iff.2 (fun B : Pset => hq_ae_volume (B : Set (ι → S)) (hPmeas B B.2))
    filter_upwards [h_all] with a ha B hB
    exact ha ⟨B, hB⟩
  obtain ⟨a, ha⟩ := hgood.exists
  let G : (κ → I) → (ι → S) := fun u k => F k (a, u)
  have hG : Measurable G := measurable_pi_iff.mpr fun k =>
    (hF k).comp (measurable_const.prodMk measurable_id)
  let Ya : Ω → (ι → S) := fun ω k => F k (a, fun j => U j ω)
  have hYa : Measurable Ya := measurable_pi_iff.mpr fun k =>
    (hF k).comp (measurable_const.prodMk hW)
  have hYa_W : Ya = G ∘ W := by
    funext ω k
    rfl
  have hmap_Ya : P.map Ya = νκ.map G := by
    rw [hYa_W, ← Measure.map_map hG hW, hWmap]
  have htoReal (B : Set (ι → S)) (hB : MeasurableSet B) : (P.map Ya B).toReal = q B a := by
    rw [hmap_Ya, Measure.map_apply hG hB]
    have hpre : MeasurableSet {u : κ → I | G u ∈ B} := hG hB
    have hq_eq : q B a = (νκ {u : κ → I | G u ∈ B}).toReal := by
      have hfun : (fun u => BFun B (a, u)) =
          {u : κ → I | G u ∈ B}.indicator (1 : (κ → I) → ℝ) := by
        funext u
        by_cases hu : G u ∈ B <;>
          simp [BFun, G, Set.indicator_of_mem, Set.indicator_of_notMem, hu]
      have h1 : q B a =
          ∫ u, {u : κ → I | G u ∈ B}.indicator (1 : (κ → I) → ℝ) u ∂νκ := by
        simp only [q]
        rw [hfun]
      have h2 : (∫ u, {u : κ → I | G u ∈ B}.indicator (1 : (κ → I) → ℝ) u ∂νκ) =
          νκ.real {u : κ → I | G u ∈ B} := by
        exact integral_indicator_one hpre
      rw [h1, h2, Measure.real_def]
    exact hq_eq.symm
  have hmap_eq : P.map Y = P.map Ya := by
    refine ext_of_generate_finite Pset hPgen.symm hPpi (fun B hB => ?_) ?_
    · have hfinY : P.map Y B ≠ ⊤ := measure_ne_top _ _
      have hfinYa : P.map Ya B ≠ ⊤ := measure_ne_top _ _
      have hreal : (P.map Y B).toReal = (P.map Ya B).toReal := by
        rw [htoReal B (hPmeas B hB)]
        exact (ha B hB).symm
      exact (ENNReal.toReal_eq_toReal_iff' hfinY hfinYa).mp hreal
    · rw [Measure.map_apply hY MeasurableSet.univ, Measure.map_apply hYa MeasurableSet.univ]
      simp
  exact ⟨a, ⟨hY.aemeasurable, hYa.aemeasurable, hmap_eq⟩⟩

/-- On almost every fiber where all measurable level sets have measure zero or one, a measurable
function is almost everywhere equal to its measurable average, constructed through a real embedding.
-/
private theorem exists_measurable_fiber_average {S : Type v} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]
    {f : I × I × I × I → S} (hf : Measurable f)
    (h01 : ∀ (B : Set S), MeasurableSet B →
      ∀ᵐ p ∂((volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I))),
        (volume : Measure I) {z : I | f (p.1, p.2.1, p.2.2, z) ∈ B} = 0 ∨
          (volume : Measure I) {z : I | f (p.1, p.2.1, p.2.2, z) ∈ B} = 1) :
    ∃ g : I × I × I → S, Measurable g ∧
      ∀ᵐ p ∂((volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I))),
        ∀ᵐ z ∂(volume : Measure I), f (p.1, p.2.1, p.2.2, z) = g p := by
  classical
  obtain ⟨Pset, hPcount, hPpi, hPgen⟩ := exists_countable_piSystem_generateFrom S
  have : Countable Pset := hPcount.to_subtype
  have hPmeas : ∀ B ∈ Pset, MeasurableSet B := fun B hB => by
    have h : MeasurableSet[MeasurableSpace.generateFrom Pset] B :=
      MeasurableSpace.measurableSet_generateFrom hB
    rwa [hPgen] at h
  let e : S → ℝ := embeddingReal S
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal S
  let g : I × I × I → S := fun p => he.invFun (∫ z, e (f (p.1, p.2.1, p.2.2, z)) ∂(volume : Measure I))
  have hfe : Measurable (fun q : (I × I × I) × I => e (f (q.1.1, q.1.2.1, q.1.2.2, q.2))) := by
    apply he.measurable.comp
    exact hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
  have hg : Measurable g := he.measurable_invFun.comp hfe.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨g, hg, ?_⟩
  have hae_all : ∀ᵐ p ∂((volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I))),
      ∀ B : Pset, (volume : Measure I) {z : I | f (p.1, p.2.1, p.2.2, z) ∈ (B : Set S)} = 0 ∨
        (volume : Measure I) {z : I | f (p.1, p.2.1, p.2.2, z) ∈ (B : Set S)} = 1 :=
    ae_all_iff.2 fun B => h01 B (hPmeas B B.2)
  filter_upwards [hae_all] with p hp
  let fp : I → S := fun z => f (p.1, p.2.1, p.2.2, z)
  have hfp : Measurable fp := hf.comp (measurable_const.prodMk (measurable_const.prodMk
    (measurable_const.prodMk measurable_id)))
  let μp : Measure S := (volume : Measure I).map fp
  have : IsProbabilityMeasure μp :=
    (Measure.isProbabilityMeasure_map_iff hfp.aemeasurable).2 inferInstance
  have hzero : ∀ (B : Set S), MeasurableSet B → μp B = 0 ∨ μp B = 1 := by
    intro B hB
    induction B, hB using MeasurableSpace.induction_on_inter hPgen.symm hPpi with
    | empty => simp
    | basic B hB =>
        change ((volume : Measure I).map fp) B = 0 ∨ ((volume : Measure I).map fp) B = 1
        rw [Measure.map_apply hfp (hPmeas B hB)]
        exact hp ⟨B, hB⟩
    | compl B hB ih =>
        rw [prob_compl_eq_one_sub hB]
        rcases ih with h | h <;> simp [h]
    | iUnion s hdis hs ih =>
        by_cases hz : ∀ i, μp (s i) = 0
        · exact Or.inl (measure_iUnion_null hz)
        · push Not at hz
          obtain ⟨i, hi⟩ := hz
          rcases ih i with h | h
          · exact (hi h).elim
          · right
            have hle : μp (s i) ≤ μp (⋃ i, s i) := measure_mono (Set.subset_iUnion s i)
            exact le_antisymm prob_le_one (by simpa [h] using hle)
  have : IsZeroOneMeasure μp := ⟨hzero⟩
  obtain ⟨c, hc⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := μp)
  have hfc : fp =ᵐ[(volume : Measure I)] fun _ => c := by
    apply ae_of_ae_map (μ := (volume : Measure I)) (p := fun s : S => s = c) hfp.aemeasurable
    change ∀ᵐ s ∂μp, s = c
    rw [hc]
    simp
  have hint : (∫ z, e (fp z) ∂(volume : Measure I)) = e c := by
    have heq : (fun z => e (fp z)) =ᵐ[(volume : Measure I)] fun _ => e c := by
      filter_upwards [hfc] with z hz
      simp [hz]
    rw [integral_congr_ae heq]
    simp
  filter_upwards [hfc] with z hz
  change fp z = g p
  rw [hz]
  simp only [g]
  change c = he.invFun (∫ z, e (fp z) ∂(volume : Measure I))
  rw [hint, he.leftInverse_invFun]

/-! ### Coding of dissociated arrays -/

section Coding

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {S : Type v} [MeasurableSpace S] [StandardBorelSpace S] {X : ℕ → ℕ → Ω → S}

/-- [kallenberg2021], Corollary 28.18 (i) (Aldous): a separately exchangeable array on `ℕ²`, with
values in a Borel space, is dissociated iff `X_{ij} = f (ξ_i, η_j, ζ_{ij})` almost surely, on an
extension of the probability space, for a measurable `f` and i.i.d. uniform variables
`ξ_i, η_j, ζ_{ij}`. -/
theorem isDissociated_iff_exists_extension_coding (hX : ∀ i j, Measurable (X i j)) (hexch : IsSeparatelyExchangeable (finTwoArray X) P) :
    IsDissociated X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I × I → S) (ξ η : ℕ → Ω' → I) (ζ : ℕ → ℕ → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f ∧
          IsUniformFamily (Sum.elim ξ (Sum.elim η fun t : ℕ × ℕ ↦ ζ t.1 t.2)) P' ∧
            ∀ i j, ∀ᵐ ω ∂P', X i j (π ω) = f (ξ i ω, η j ω, ζ i j ω) := by
  classical
  constructor
  · intro hdis
    obtain ⟨Ω₁, m₁, P₁, π₁, f₄, α, ξ₁, η₁, ζ₁, hP₁, hπ₁, hsurj₁, hcode⟩ :=
      (isSeparatelyExchangeable_iff_exists_isSeparateCoding hX).mp hexch
    let X₁ : ℕ → ℕ → Ω₁ → S := fun i j ω => X i j (π₁ ω)
    have hX₁ : ∀ i j, Measurable (X₁ i j) := fun i j => (hX i j).comp hπ₁.measurable
    have hdis₁ : IsDissociated X₁ P₁ := (isDissociated_comp_iff hπ₁ hX).mpr hdis
    have hind₁ : IndepFun (fun ω (t : ℕ × ℕ) => X₁ t.1 t.2 ω) α P₁ :=
      (isDissociated_iff_indepFun hX₁ hcode).mp hdis₁
    let κ := ℕ ⊕ ℕ ⊕ ℕ × ℕ
    let U : κ → Ω₁ → I := Sum.elim ξ₁ (Sum.elim η₁ fun t : ℕ × ℕ => ζ₁ t.1 t.2)
    have hUopt : IsUniformFamily (fun o : Option κ => o.elim α U) P₁ := hcode.isUniformFamily
    obtain ⟨hαmeas, hαlaw, hU, hαU⟩ := (isUniformFamily_option_elim_iff_indepFun (κ := κ)).mp hUopt
    let F : (ℕ × ℕ) → I × (κ → I) → S :=
      fun t p => f₄ (p.1, p.2 (Sum.inl t.1), p.2 (Sum.inr (Sum.inl t.2)), p.2 (Sum.inr (Sum.inr t)))
    have hF : ∀ t : ℕ × ℕ, Measurable (F t) := by
      intro t
      have h1 : Measurable (fun p : I × (κ → I) => p.1) := measurable_fst
      have h2 : Measurable (fun p : I × (κ → I) => p.2 (Sum.inl t.1)) :=
        (measurable_pi_apply _).comp measurable_snd
      have h3 : Measurable (fun p : I × (κ → I) => p.2 (Sum.inr (Sum.inl t.2))) :=
        (measurable_pi_apply _).comp measurable_snd
      have h4 : Measurable (fun p : I × (κ → I) => p.2 (Sum.inr (Sum.inr t))) :=
        (measurable_pi_apply _).comp measurable_snd
      exact hcode.measurable.comp (h1.prodMk (h2.prodMk (h3.prodMk h4)))
    have hX₁fam : ∀ t : ℕ × ℕ, Measurable (fun ω => X₁ t.1 t.2 ω) :=
      fun t => hX₁ t.1 t.2
    have hae₁ : ∀ t : ℕ × ℕ, ∀ᵐ ω ∂P₁, X₁ t.1 t.2 ω = F t (α ω, fun j => U j ω) := by
      intro t
      filter_upwards [hcode.ae_eq t.1 t.2] with ω hω
      simpa [F, U] using hω
    obtain ⟨a, ha⟩ := exists_identDistrib_freeze_uniform (ι := ℕ × ℕ) (κ := κ)
      (X := fun t : ℕ × ℕ => fun ω => X₁ t.1 t.2 ω)
      (F := F) hX₁fam hF hαmeas hαlaw hU hαU hae₁ hind₁
    let νκ : Measure (κ → I) := Measure.infinitePi fun _ : κ => (volume : Measure I)
    let Fnew : (ℕ × ℕ) → (κ → I) → S :=
      fun t u => f₄ (a, u (Sum.inl t.1), u (Sum.inr (Sum.inl t.2)), u (Sum.inr (Sum.inr t)))
    have hFnew : ∀ t : ℕ × ℕ, Measurable (Fnew t) := by
      intro t
      have h1 : Measurable (fun u : κ → I => (a : I)) := measurable_const
      have h2 : Measurable (fun u : κ → I => u (Sum.inl t.1)) := measurable_pi_apply _
      have h3 : Measurable (fun u : κ → I => u (Sum.inr (Sum.inl t.2))) := measurable_pi_apply _
      have h4 : Measurable (fun u : κ → I => u (Sum.inr (Sum.inr t))) := measurable_pi_apply _
      exact hcode.measurable.comp (h1.prodMk (h2.prodMk (h3.prodMk h4)))
    let G : (κ → I) → (ℕ × ℕ → S) := fun u t => Fnew t u
    have hG : Measurable G := measurable_pi_iff.mpr hFnew
    have hlawX : P.map (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω) = νκ.map G := by
      have h1 : P.map (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω) =
          P₁.map (fun ω (t : ℕ × ℕ) => X₁ t.1 t.2 ω) := by
        have hXfam : Measurable (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω) :=
          measurable_pi_iff.mpr fun t => hX t.1 t.2
        calc
          P.map (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω)
            = (P₁.map π₁).map (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω) := by rw [hπ₁.map_eq]
            _ = P₁.map ((fun ω (t : ℕ × ℕ) => X t.1 t.2 ω) ∘ π₁) :=
              (Measure.map_map hXfam hπ₁.measurable)
            _ = P₁.map (fun ω (t : ℕ × ℕ) => X₁ t.1 t.2 ω) := rfl
      have hHa : P₁.map (fun ω (t : ℕ × ℕ) => X₁ t.1 t.2 ω) =
          P₁.map (fun ω (t : ℕ × ℕ) => F t (a, fun j => U j ω)) := ha.map_eq
      let W : Ω₁ → (κ → I) := fun ω j => U j ω
      have hW : Measurable W := measurable_pi_iff.mpr hU.measurable
      have hWmap : P₁.map W = νκ :=
        ((isUniformFamily_iff_hasLaw_infinitePi hU.measurable).mp hU).map_eq
      have hcomp : (fun ω (t : ℕ × ℕ) => F t (a, fun j => U j ω)) = G ∘ W := by
        funext ω t
        rfl
      have h2 : P₁.map (fun ω (t : ℕ × ℕ) => F t (a, fun j => U j ω)) = νκ.map G := by
        rw [hcomp, ← Measure.map_map hG hW, hWmap]
      rw [h1, hHa, h2]
    have hext : P.map (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω) = νκ.map (fun u t => Fnew t u) := by
      simpa [G] using hlawX
    obtain ⟨Ω₂, m₂, P₂, π₂, ηfam, hP₂, hπ₂, hsurj₂, hηfam, hae₂⟩ :=
      (exists_extension_uniform_iff (ι := ℕ × ℕ) (κ := κ)
        (X := fun t : ℕ × ℕ => fun ω => X t.1 t.2 ω) (F := Fnew)
        (fun t => hX t.1 t.2) hFnew).mp hext
    let ξ' : ℕ → Ω₂ → I := fun i ω => ηfam (Sum.inl i) ω
    let η' : ℕ → Ω₂ → I := fun j ω => ηfam (Sum.inr (Sum.inl j)) ω
    let ζ' : ℕ → ℕ → Ω₂ → I := fun i j ω => ηfam (Sum.inr (Sum.inr (i, j))) ω
    have hunif' : IsUniformFamily (Sum.elim ξ' (Sum.elim η' fun t : ℕ × ℕ => ζ' t.1 t.2)) P₂ := by
      have heq : Sum.elim ξ' (Sum.elim η' fun t : ℕ × ℕ => ζ' t.1 t.2) = ηfam := by
        funext k ω
        rcases k with i | j | t
        · rfl
        · rfl
        · rcases t with ⟨i, j⟩
          rfl
      rw [heq]
      exact hηfam
    let fnew : I × I × I → S := fun p => f₄ (a, p.1, p.2.1, p.2.2)
    have hfnew : Measurable fnew := by
      have h1 : Measurable (fun p : I × I × I => (a : I)) := measurable_const
      have h2 : Measurable (fun p : I × I × I => p.1) := measurable_fst
      have h3 : Measurable (fun p : I × I × I => p.2.1) := measurable_fst.comp measurable_snd
      have h4 : Measurable (fun p : I × I × I => p.2.2) := measurable_snd.comp measurable_snd
      exact hcode.measurable.comp (h1.prodMk (h2.prodMk (h3.prodMk h4)))
    refine ⟨Ω₂, m₂, P₂, π₂, fnew, ξ', η', ζ', hP₂, hπ₂, hsurj₂, hfnew, hunif', ?_⟩
    intro i j
    filter_upwards [hae₂ (i, j)] with ω hω
    simpa [Fnew, fnew, ξ', η', ζ'] using hω
  · rintro ⟨Ω₁, m₁, P₁, π₁, f, ξ, η, ζ, hP₁, hπ₁, hsurj₁, hf, hunif, hae⟩
    obtain ⟨Ω₂, m₂, P₂, π₂, ϑ, hP₂, hπ₂, hsurj₂, hϑ, hϑind⟩ :=
      exists_extension_isUniformFamily_indepFun P₁ Unit
    let α : Ω₂ → I := fun ω => ϑ () ω
    let π : Ω₂ → Ω := π₁ ∘ π₂
    have hπ : MeasurePreserving π P₂ P := hπ₁.comp hπ₂
    let ξ₂ : ℕ → Ω₂ → I := fun i ω => ξ i (π₂ ω)
    let η₂ : ℕ → Ω₂ → I := fun j ω => η j (π₂ ω)
    let ζ₂ : ℕ → ℕ → Ω₂ → I := fun i j ω => ζ i j (π₂ ω)
    let κ := ℕ ⊕ ℕ ⊕ ℕ × ℕ
    let u : κ → Ω₁ → I := Sum.elim ξ (Sum.elim η fun t : ℕ × ℕ => ζ t.1 t.2)
    have hU₁ : IsUniformFamily u P₁ := hunif
    have hU₂ : IsUniformFamily (fun k ω => u k (π₂ ω)) P₂ :=
      isUniformFamily_comp_measurePreserving hπ₂ hU₁
    have hαmeas : Measurable α := hϑ.measurable ()
    have hαlaw : HasLaw α volume P₂ := hϑ.hasLaw ()
    let WU : Ω₁ → (κ → I) := fun ω k => u k ω
    have hWU : Measurable WU := measurable_pi_iff.mpr hU₁.measurable
    let evalUnit : (Unit → I) → I := fun g => g ()
    have hEval : Measurable evalUnit := measurable_pi_apply ()
    have hαU₂ : IndepFun α (fun ω k => u k (π₂ ω)) P₂ := by
      have h := hϑind.comp hEval hWU
      simpa [α, evalUnit, WU, Function.comp_def] using h
    have hSep : IsUniformFamily (fun o : Option κ => o.elim α (fun k ω => u k (π₂ ω))) P₂ :=
      (isUniformFamily_option_elim_iff_indepFun (κ := κ)).mpr ⟨hαmeas, hαlaw, hU₂, hαU₂⟩
    have hsep_eq : (fun (k : κ) (ω : Ω₂) => u k (π₂ ω)) =
        Sum.elim ξ₂ (Sum.elim η₂ fun t : ℕ × ℕ => ζ₂ t.1 t.2) := by
      funext k ω
      rcases k with i | j | t
      · rfl
      · rfl
      · rcases t with ⟨i, j⟩
        rfl
    have hSepFamily : IsUniformFamily (separateFamily α ξ₂ η₂ ζ₂) P₂ := by
      unfold separateFamily
      rw [← hsep_eq]
      exact hSep
    let f₄ : I × I × I × I → S := fun p => f (p.2.1, p.2.2.1, p.2.2.2)
    have hf₄ : Measurable f₄ := by
      have h1 : Measurable (fun p : I × I × I × I => p.2.1) := measurable_fst.comp measurable_snd
      have h2 : Measurable (fun p : I × I × I × I => p.2.2.1) :=
        measurable_fst.comp (measurable_snd.comp measurable_snd)
      have h3 : Measurable (fun p : I × I × I × I => p.2.2.2) :=
        measurable_snd.comp (measurable_snd.comp measurable_snd)
      exact hf.comp (h1.prodMk (h2.prodMk h3))
    let X₂ : ℕ → ℕ → Ω₂ → S := fun i j ω => X i j (π ω)
    have hX₂ : ∀ i j, Measurable (X₂ i j) := fun i j => (hX i j).comp hπ.measurable
    have hcode₂ : IsSeparateCoding X₂ f₄ α ξ₂ η₂ ζ₂ P₂ := by
      refine ⟨hf₄, hSepFamily, ?_⟩
      intro i j
      filter_upwards [hπ₂.quasiMeasurePreserving.ae (hae i j)] with ω hω
      simpa [f₄, X₂, ξ₂, η₂, ζ₂, π] using hω
    let H : (κ → I) → (ℕ × ℕ → S) := fun v t =>
      f (v (Sum.inl t.1), v (Sum.inr (Sum.inl t.2)), v (Sum.inr (Sum.inr t)))
    have hH : Measurable H := by
      refine measurable_pi_iff.mpr fun t => ?_
      have h1 : Measurable (fun v : κ → I => v (Sum.inl t.1)) := measurable_pi_apply _
      have h2 : Measurable (fun v : κ → I => v (Sum.inr (Sum.inl t.2))) := measurable_pi_apply _
      have h3 : Measurable (fun v : κ → I => v (Sum.inr (Sum.inr t))) := measurable_pi_apply _
      exact hf.comp (h1.prodMk (h2.prodMk h3))
    have hind_HU : IndepFun (H ∘ fun ω (k : κ) => u k (π₂ ω)) α P₂ :=
      hαU₂.symm.comp hH measurable_id
    have hae_HU : (fun ω (t : ℕ × ℕ) => X₂ t.1 t.2 ω) =ᵐ[P₂]
        (H ∘ fun ω (k : κ) => u k (π₂ ω)) := by
      filter_upwards [ae_all_iff.2 (fun t : ℕ × ℕ => hcode₂.ae_eq t.1 t.2)] with ω hω
      funext t
      simpa [H, f₄, X₂, ξ₂, η₂, ζ₂, u] using hω t
    have hind_array : IndepFun (fun ω (t : ℕ × ℕ) => X₂ t.1 t.2 ω) α P₂ :=
      hind_HU.congr hae_HU.symm (EventuallyEq.refl _ _)
    have hdis₂ : IsDissociated X₂ P₂ :=
      (isDissociated_iff_indepFun hX₂ hcode₂).mpr hind_array
    exact (isDissociated_comp_iff hπ hX).mp hdis₂

/-- Adjoin independent cell variables to a coding using only its global, row and column variables.
-/
private theorem exists_isSeparateCoding_with_cells
    {Ω₁ : Type u} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {S : Type v} [MeasurableSpace S] {Y : ℕ → ℕ → Ω₁ → S} {f : I × I × I → S}
    {α : Ω₁ → I} {ξ η : ℕ → Ω₁ → I}
    (hf : Measurable f) (hunif : IsUniformFamily (fun o : Option (ℕ ⊕ ℕ) => o.elim α (Sum.elim ξ η)) P₁)
    (hae : ∀ i j, ∀ᵐ ω ∂P₁, Y i j ω = f (α ω, ξ i ω, η j ω)) :
    ∃ (Ω₂ : Type u) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (π₂ : Ω₂ → Ω₁)
      (ζ : ℕ → ℕ → Ω₂ → I), IsProbabilityMeasure P₂ ∧ MeasurePreserving π₂ P₂ P₁ ∧
        Function.Surjective π₂ ∧ IndepFun (fun ω (t : ℕ × ℕ) => ζ t.1 t.2 ω) π₂ P₂ ∧
          IsSeparateCoding (fun i j ω => Y i j (π₂ ω))
            (fun p : I × I × I × I => f (p.1, p.2.1, p.2.2.1))
            (fun ω => α (π₂ ω)) (fun i ω => ξ i (π₂ ω)) (fun j ω => η j (π₂ ω)) ζ P₂ := by
  classical
  obtain ⟨Ω₂, m₂, P₂, π₂, ϑ, hP₂, hπ₂, hsurj₂, hϑ, hϑind⟩ :=
    exists_extension_isUniformFamily_indepFun P₁ (ℕ × ℕ)
  let ζ : ℕ → ℕ → Ω₂ → I := fun i j ω => ϑ (i, j) ω
  let old : Option (ℕ ⊕ ℕ) → Ω₁ → I := fun o => o.elim α (Sum.elim ξ η)
  let V : Option (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ) → Ω₂ → I :=
    Sum.elim (fun o ω => old o (π₂ ω)) (fun t ω => ϑ t ω)
  let e : Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ) ≃ (Option (ℕ ⊕ ℕ) ⊕ (ℕ × ℕ)) :=
    { toFun := fun
        | none => Sum.inl none
        | some (Sum.inl i) => Sum.inl (some (Sum.inl i))
        | some (Sum.inr (Sum.inl j)) => Sum.inl (some (Sum.inr j))
        | some (Sum.inr (Sum.inr t)) => Sum.inr t
      invFun := fun
        | Sum.inl none => none
        | Sum.inl (some (Sum.inl i)) => some (Sum.inl i)
        | Sum.inl (some (Sum.inr j)) => some (Sum.inr (Sum.inl j))
        | Sum.inr t => some (Sum.inr (Sum.inr t))
      left_inv := by rintro (_ | i | j | t) <;> rfl
      right_inv := by rintro ((_ | i | j) | t) <;> rfl }
  have hOld : IsUniformFamily (fun o ω => old o (π₂ ω)) P₂ :=
    isUniformFamily_comp_measurePreserving hπ₂ hunif
  have hOldInd : IndepFun (fun ω o => old o (π₂ ω)) (fun ω t => ϑ t ω) P₂ := by
    have hOldM : Measurable (fun ω o => old o ω) := measurable_pi_iff.mpr hunif.measurable
    have h := hϑind.symm.comp hOldM measurable_id
    simpa [Function.comp_def] using h
  have hV : IsUniformFamily V P₂ := isUniformFamily_sumElim hOld hϑ hOldInd
  have hsep : IsUniformFamily (separateFamily (fun ω => α (π₂ ω))
      (fun i ω => ξ i (π₂ ω)) (fun j ω => η j (π₂ ω)) ζ) P₂ := by
    have heq : separateFamily (fun ω => α (π₂ ω))
        (fun i ω => ξ i (π₂ ω)) (fun j ω => η j (π₂ ω)) ζ = V ∘ e := by
      funext o ω
      rcases o with _ | i | j | t <;> rfl
    rw [heq]
    exact (isUniformFamily_comp_equiv e).mpr hV
  have hf₄ : Measurable (fun p : I × I × I × I => f (p.1, p.2.1, p.2.2.1)) := by
    exact hf.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd))))
  refine ⟨Ω₂, m₂, P₂, π₂, ζ, hP₂, hπ₂, hsurj₂, ?_, ⟨hf₄, hsep, ?_⟩⟩
  · simpa [ζ] using hϑind
  · intro i j
    filter_upwards [hπ₂.quasiMeasurePreserving.ae (hae i j)] with ω hω
    exact hω

omit [IsProbabilityMeasure P] [StandardBorelSpace S] in
/-- A coding without cell variables gives shell measurability. -/
theorem isShellMeasurable_of_exists_extension_coding
    (hX : ∀ i j, Measurable (X i j)) :
    (∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I × I → S)
      (α : Ω' → I) (ξ η : ℕ → Ω' → I),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f ∧
        IsUniformFamily (fun o : Option (ℕ ⊕ ℕ) ↦ o.elim α (Sum.elim ξ η)) P' ∧
          ∀ i j, ∀ᵐ ω ∂P', X i j (π ω) = f (α ω, ξ i ω, η j ω)) →
    IsShellMeasurable X P := by
  classical
  rintro ⟨Ω₁, m₁, P₁, π₁, f, α, ξ, η, hP₁, hπ₁, hsurj₁, hf, hunif, hae⟩
  obtain ⟨Ω₂, m₂, P₂, π₂, ζ, hP₂, hπ₂, hsurj₂, hϑind, hcode₂⟩ :=
    exists_isSeparateCoding_with_cells (Y := fun i j ω => X i j (π₁ ω)) hf hunif hae
  let π : Ω₂ → Ω := π₁ ∘ π₂
  have hπ : MeasurePreserving π P₂ P := hπ₁.comp hπ₂
  have hsurj : Function.Surjective π := hsurj₁.comp hsurj₂
  let X₂ : ℕ → ℕ → Ω₂ → S := fun i j ω => X i j (π ω)
  have hX₂ : ∀ i j, Measurable (X₂ i j) := fun i j => (hX i j).comp hπ.measurable
  let H : Ω₁ → (ℕ × ℕ → S) := fun ω t => f (α ω, ξ t.1 ω, η t.2 ω)
  have hαm : Measurable α := hunif.measurable none
  have hξfam : Measurable (fun ω i => ξ i ω) :=
    measurable_pi_iff.mpr fun i => hunif.measurable (some (Sum.inl i))
  have hηfam : Measurable (fun ω j => η j ω) :=
    measurable_pi_iff.mpr fun j => hunif.measurable (some (Sum.inr j))
  have hH : Measurable H := by
    refine measurable_pi_iff.mpr fun t => ?_
    exact hf.comp (hαm.prodMk (((measurable_pi_apply t.1).comp hξfam).prodMk
      ((measurable_pi_apply t.2).comp hηfam)))
  have hindH : IndepFun (H ∘ π₂) (fun ω (t : ℕ × ℕ) => ζ t.1 t.2 ω) P₂ :=
    hϑind.symm.comp hH measurable_id
  have haeH : (fun ω (t : ℕ × ℕ) => X₂ t.1 t.2 ω) =ᵐ[P₂] H ∘ π₂ := by
    filter_upwards [ae_all_iff.2 (fun t : ℕ × ℕ => hcode₂.ae_eq t.1 t.2)] with ω hω
    funext t
    exact hω t
  have hind : IndepFun (fun ω (t : ℕ × ℕ) => X₂ t.1 t.2 ω)
      (fun ω (t : ℕ × ℕ) => ζ t.1 t.2 ω) P₂ :=
    hindH.congr haeH.symm (EventuallyEq.refl _ _)
  have hshell₂ : IsShellMeasurable X₂ P₂ := (isShellMeasurable_iff_indepFun hX₂ hcode₂).mpr hind
  exact (isShellMeasurable_comp_iff hπ hsurj hX).mp hshell₂

/-- Forward implication in the shell-measurable coding theorem. -/
private theorem isShellMeasurable_exists_extension_coding_of_isSeparatelyExchangeable
    (hX : ∀ i j, Measurable (X i j)) (hexch : IsSeparatelyExchangeable (finTwoArray X) P)
    (hshell : IsShellMeasurable X P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I × I → S)
      (α : Ω' → I) (ξ η : ℕ → Ω' → I),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f ∧
        IsUniformFamily (fun o : Option (ℕ ⊕ ℕ) ↦ o.elim α (Sum.elim ξ η)) P' ∧
          ∀ i j, ∀ᵐ ω ∂P', X i j (π ω) = f (α ω, ξ i ω, η j ω) := by
  classical
  let ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
  have : Nonempty S := ⟨X 0 0 ω₀⟩
  obtain ⟨Ω₁, m₁, P₁, π₁, f₄, α, ξ, η, ζ, hP₁, hπ₁, hsurj₁, hcode⟩ :=
    (isSeparatelyExchangeable_iff_exists_isSeparateCoding hX).mp hexch
  let X₁ : ℕ → ℕ → Ω₁ → S := fun i j ω => X i j (π₁ ω)
  have hX₁ : ∀ i j, Measurable (X₁ i j) := fun i j => (hX i j).comp hπ₁.measurable
  have hshell₁ : IsShellMeasurable X₁ P₁ := (isShellMeasurable_comp_iff hπ₁ hsurj₁ hX).mpr hshell
  have hindζ : IndepFun (fun ω (t : ℕ × ℕ) => X₁ t.1 t.2 ω)
      (fun ω (t : ℕ × ℕ) => ζ t.1 t.2 ω) P₁ :=
    (isShellMeasurable_iff_indepFun hX₁ hcode).mp hshell₁
  have h01 : ∀ (B : Set S), MeasurableSet B →
      ∀ᵐ p ∂((volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I))),
        (volume : Measure I) {z : I | f₄ (p.1, p.2.1, p.2.2, z) ∈ B} = 0 ∨
          (volume : Measure I) {z : I | f₄ (p.1, p.2.1, p.2.2, z) ∈ B} = 1 :=
    fun B hB => isSeparateCoding_ae_volume_preimage_eq_zero_or_one hX₁ hcode hindζ hB
  obtain ⟨g, hg, hgaep⟩ := exists_measurable_fiber_average hcode.measurable h01
  let τ : Option (ℕ ⊕ ℕ) → Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ) :=
    Option.map (Sum.map id Sum.inl)
  have hτ : Function.Injective τ :=
    Option.map_injective (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩)
  have hunif₃ : IsUniformFamily (fun o : Option (ℕ ⊕ ℕ) => o.elim α (Sum.elim ξ η)) P₁ := by
    have h := isUniformFamily_comp_of_injective hcode.isUniformFamily hτ
    have heq : (fun o : Option (ℕ ⊕ ℕ) => o.elim α (Sum.elim ξ η)) =
        (separateFamily α ξ η ζ) ∘ τ := by
      funext o ω
      rcases o with _ | i
      · rfl
      · rcases i with i | j <;> rfl
    rw [heq]
    exact h
  refine ⟨Ω₁, m₁, P₁, π₁, g, α, ξ, η, hP₁, hπ₁, hsurj₁, hg, hunif₃, ?_⟩
  intro i j
  let ν : Measure (I × I × I) :=
    (volume : Measure I).prod ((volume : Measure I).prod (volume : Measure I))
  let τ₃ : Fin 3 → Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ) :=
    ![none, some (Sum.inl i), some (Sum.inr (Sum.inl j))]
  have hτ₃ : Function.Injective τ₃ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [τ₃]
  have htrip : HasLaw (fun ω => (α ω, ξ i ω, η j ω)) ν P₁ := by
    simpa [ν, τ₃] using hasLaw_triple_of_isUniformFamily hcode.isUniformFamily hτ₃
  have hindtrip : IndepFun (fun ω => (α ω, ξ i ω, η j ω)) (fun ω => ζ i j ω) P₁ := by
    simpa using indepFun_triple_single_of_isUniformFamily hcode.isUniformFamily
      (o0 := none) (o1 := some (Sum.inl i)) (o2 := some (Sum.inr (Sum.inl j)))
      (o3 := some (Sum.inr (Sum.inr (i, j)))) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp)
  let qfun : (I × I × I) × I → S := fun q => f₄ (q.1.1, q.1.2.1, q.1.2.2, q.2)
  have hqfun : Measurable qfun := hcode.measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
  have hset : MeasurableSet {q : (I × I × I) × I | qfun q = g q.1} :=
    measurableSet_eq_fun hqfun (hg.comp measurable_fst)
  have hprod : ∀ᵐ q ∂ν.prod (volume : Measure I), qfun q = g q.1 := by
    apply (Measure.ae_prod_iff_ae_ae hset).2
    simpa [ν, qfun] using hgaep
  have hαm : Measurable α := hcode.isUniformFamily.measurable none
  have hξm : Measurable (ξ i) := hcode.isUniformFamily.measurable (some (Sum.inl i))
  have hηm : Measurable (η j) := hcode.isUniformFamily.measurable (some (Sum.inr (Sum.inl j)))
  have hζm : Measurable (ζ i j) := hcode.isUniformFamily.measurable (some (Sum.inr (Sum.inr (i, j))))
  have htripm : Measurable (fun ω => (α ω, ξ i ω, η j ω)) := hαm.prodMk (hξm.prodMk hηm)
  have hζlaw : HasLaw (ζ i j) volume P₁ :=
    hcode.isUniformFamily.hasLaw (some (Sum.inr (Sum.inr (i, j))))
  have hquadlaw : HasLaw (fun ω => ((α ω, ξ i ω, η j ω), ζ i j ω))
      (ν.prod (volume : Measure I)) P₁ := by
    refine ⟨(htripm.prodMk hζm).aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map htripm.aemeasurable hζm.aemeasurable).1 hindtrip,
      htrip.map_eq, hζlaw.map_eq]
  have hq := (hquadlaw.measurePreserving (htripm.prodMk hζm)).quasiMeasurePreserving.ae hprod
  filter_upwards [hcode.ae_eq i j, hq] with ω hω hωq
  exact hω.trans hωq

/-- [kallenberg2021], Corollary 28.18 (ii) (Aldous): a separately exchangeable array on `ℕ²`, with
values in a Borel space, is measurable for its shell σ-field, up to null sets, iff
`X_{ij} = f (α, ξ_i, η_j)` almost surely, on an extension of the probability space, for a measurable
`f` and i.i.d. uniform variables `α, ξ_i, η_j`. -/
theorem isShellMeasurable_iff_exists_extension_coding (hX : ∀ i j, Measurable (X i j))
    (hexch : IsSeparatelyExchangeable (finTwoArray X) P) :
    IsShellMeasurable X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I × I → S)
        (α : Ω' → I) (ξ η : ℕ → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f ∧
          IsUniformFamily (fun o : Option (ℕ ⊕ ℕ) ↦ o.elim α (Sum.elim ξ η)) P' ∧
            ∀ i j, ∀ᵐ ω ∂P', X i j (π ω) = f (α ω, ξ i ω, η j ω) := by
  exact ⟨isShellMeasurable_exists_extension_coding_of_isSeparatelyExchangeable hX hexch,
    isShellMeasurable_of_exists_extension_coding hX⟩

omit [IsProbabilityMeasure P] [StandardBorelSpace S] in
/-- A row-column coding gives both dissociation and shell measurability. -/
theorem isDissociated_and_isShellMeasurable_of_exists_extension_rowColumnCoding
    (hX : ∀ i j, Measurable (X i j)) :
    (∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I → S)
      (ξ η : ℕ → Ω' → I), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
        Function.Surjective π ∧ Measurable f ∧ IsUniformFamily (Sum.elim ξ η) P' ∧
          ∀ i j, ∀ᵐ ω ∂P', X i j (π ω) = f (ξ i ω, η j ω)) →
    IsDissociated X P ∧ IsShellMeasurable X P := by
  classical
  rintro ⟨Ω₁, m₁, P₁, π₁, f, ξ, η, hP₁, hπ₁, hsurj₁, hf, hunif, hae⟩
  obtain ⟨Ω₂, m₂, P₂, π₂, ϑ, hP₂, hπ₂, hsurj₂, hϑ, hϑind⟩ :=
    exists_extension_isUniformFamily_indepFun P₁ (Option (ℕ × ℕ))
  let α₂ : Ω₂ → I := fun ω => ϑ none ω
  let ζ₂ : ℕ → ℕ → Ω₂ → I := fun i j ω => ϑ (some (i, j)) ω
  let ξ₂ : ℕ → Ω₂ → I := fun i ω => ξ i (π₂ ω)
  let η₂ : ℕ → Ω₂ → I := fun j ω => η j (π₂ ω)
  let old : (ℕ ⊕ ℕ) → Ω₁ → I := Sum.elim ξ η
  let V : (ℕ ⊕ ℕ) ⊕ Option (ℕ × ℕ) → Ω₂ → I :=
    Sum.elim (fun j ω => old j (π₂ ω)) ϑ
  let e : Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ) ≃ ((ℕ ⊕ ℕ) ⊕ Option (ℕ × ℕ)) :=
    { toFun := fun
        | none => Sum.inr none
        | some (Sum.inl i) => Sum.inl (Sum.inl i)
        | some (Sum.inr (Sum.inl j)) => Sum.inl (Sum.inr j)
        | some (Sum.inr (Sum.inr t)) => Sum.inr (some t)
      invFun := fun
        | Sum.inl (Sum.inl i) => some (Sum.inl i)
        | Sum.inl (Sum.inr j) => some (Sum.inr (Sum.inl j))
        | Sum.inr none => none
        | Sum.inr (some t) => some (Sum.inr (Sum.inr t))
      left_inv := by rintro (_ | i | j | t) <;> rfl
      right_inv := by rintro ((i | j) | (_ | t)) <;> rfl }
  have hOld : IsUniformFamily (fun j ω => old j (π₂ ω)) P₂ :=
    isUniformFamily_comp_measurePreserving hπ₂ hunif
  have hOldInd : IndepFun (fun ω j => old j (π₂ ω)) (fun ω o => ϑ o ω) P₂ := by
    have hOldM : Measurable (fun ω j => old j ω) := measurable_pi_iff.mpr hunif.measurable
    have h := hϑind.symm.comp hOldM measurable_id
    simpa [Function.comp_def] using h
  have hV : IsUniformFamily V P₂ := isUniformFamily_sumElim hOld hϑ hOldInd
  have hsep : IsUniformFamily (separateFamily α₂ ξ₂ η₂ ζ₂) P₂ := by
    have heq : separateFamily α₂ ξ₂ η₂ ζ₂ = V ∘ e := by
      funext o ω
      rcases o with _ | i | j | t <;> rfl
    rw [heq]
    exact (isUniformFamily_comp_equiv e).mpr hV
  have hf₄ : Measurable (fun p : I × I × I × I => f (p.2.1, p.2.2.1)) :=
    hf.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  have hcode₂ : IsSeparateCoding (fun i j ω => X i j (π₁ (π₂ ω)))
      (fun p : I × I × I × I => f (p.2.1, p.2.2.1)) α₂ ξ₂ η₂ ζ₂ P₂ := by
    refine ⟨hf₄, hsep, ?_⟩
    intro i j
    filter_upwards [hπ₂.quasiMeasurePreserving.ae (hae i j)] with ω hω
    exact hω
  let π : Ω₂ → Ω := π₁ ∘ π₂
  have hπ : MeasurePreserving π P₂ P := hπ₁.comp hπ₂
  have hsurj : Function.Surjective π := hsurj₁.comp hsurj₂
  let X₂ : ℕ → ℕ → Ω₂ → S := fun i j ω => X i j (π ω)
  have hX₂ : ∀ i j, Measurable (X₂ i j) := fun i j => (hX i j).comp hπ.measurable
  let H : Ω₁ → (ℕ × ℕ → S) := fun ω t => f (ξ t.1 ω, η t.2 ω)
  have hξfam : Measurable (fun ω i => ξ i ω) :=
    measurable_pi_iff.mpr fun i => hunif.measurable (Sum.inl i)
  have hηfam : Measurable (fun ω j => η j ω) :=
    measurable_pi_iff.mpr fun j => hunif.measurable (Sum.inr j)
  have hH : Measurable H := by
    refine measurable_pi_iff.mpr fun t => ?_
    exact hf.comp (((measurable_pi_apply t.1).comp hξfam).prodMk
      ((measurable_pi_apply t.2).comp hηfam))
  have hindH : IndepFun (H ∘ π₂) (fun ω o => ϑ o ω) P₂ :=
    hϑind.symm.comp hH measurable_id
  have haeH : (fun ω (t : ℕ × ℕ) => X₂ t.1 t.2 ω) =ᵐ[P₂] H ∘ π₂ := by
    filter_upwards [ae_all_iff.2 (fun t : ℕ × ℕ => hcode₂.ae_eq t.1 t.2)] with ω hω
    funext t
    exact hω t
  have hindNew : IndepFun (fun ω (t : ℕ × ℕ) => X₂ t.1 t.2 ω) (fun ω o => ϑ o ω) P₂ :=
    hindH.congr haeH.symm (EventuallyEq.refl _ _)
  let evalNone : (Option (ℕ × ℕ) → I) → I := fun g => g none
  have hEvalNone : Measurable evalNone := measurable_pi_apply none
  have hindα : IndepFun (fun ω (t : ℕ × ℕ) => X₂ t.1 t.2 ω) α₂ P₂ := by
    have h := hindNew.comp measurable_id hEvalNone
    simpa [α₂, evalNone, Function.comp_def] using h
  let evalCells : (Option (ℕ × ℕ) → I) → ((ℕ × ℕ) → I) := fun g t => g (some t)
  have hEvalCells : Measurable evalCells :=
    measurable_pi_iff.mpr fun t => measurable_pi_apply (some t)
  have hindζ : IndepFun (fun ω (t : ℕ × ℕ) => X₂ t.1 t.2 ω)
      (fun ω (t : ℕ × ℕ) => ζ₂ t.1 t.2 ω) P₂ := by
    have h := hindNew.comp measurable_id hEvalCells
    simpa [ζ₂, evalCells, Function.comp_def] using h
  have hdis₂ : IsDissociated X₂ P₂ := (isDissociated_iff_indepFun hX₂ hcode₂).mpr hindα
  have hshell₂ : IsShellMeasurable X₂ P₂ := (isShellMeasurable_iff_indepFun hX₂ hcode₂).mpr hindζ
  exact ⟨(isDissociated_comp_iff hπ hX).mp hdis₂, (isShellMeasurable_comp_iff hπ hsurj hX).mp hshell₂⟩

/-- Forward implication in the coding theorem for arrays that are both dissociated and
shell-measurable. -/
private theorem exists_extension_rowColumnCoding_of_isDissociated_and_isShellMeasurable
    (hX : ∀ i j, Measurable (X i j)) (hexch : IsSeparatelyExchangeable (finTwoArray X) P)
    (hdis : IsDissociated X P) (hshell : IsShellMeasurable X P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I → S)
      (ξ η : ℕ → Ω' → I), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
        Function.Surjective π ∧ Measurable f ∧ IsUniformFamily (Sum.elim ξ η) P' ∧
          ∀ i j, ∀ᵐ ω ∂P', X i j (π ω) = f (ξ i ω, η j ω) := by
  classical
  obtain ⟨Ω₁, m₁, P₁, π₁, f, α, ξ, η, hP₁, hπ₁, hsurj₁, hf, hunif, hae⟩ :=
    isShellMeasurable_exists_extension_coding_of_isSeparatelyExchangeable hX hexch hshell
  obtain ⟨Ω₂, m₂, P₂, π₂, ζ, hP₂, hπ₂, hsurj₂, hϑind, hcode₂⟩ :=
    exists_isSeparateCoding_with_cells (Y := fun i j ω => X i j (π₁ ω)) hf hunif hae
  let π : Ω₂ → Ω := π₁ ∘ π₂
  have hπ : MeasurePreserving π P₂ P := hπ₁.comp hπ₂
  let X₂ : ℕ → ℕ → Ω₂ → S := fun i j ω => X i j (π ω)
  have hX₂ : ∀ i j, Measurable (X₂ i j) := fun i j => (hX i j).comp hπ.measurable
  have hdis₂ : IsDissociated X₂ P₂ := (isDissociated_comp_iff hπ hX).mpr hdis
  have hind : IndepFun (fun ω (t : ℕ × ℕ) => X₂ t.1 t.2 ω) (fun ω => α (π₂ ω)) P₂ :=
    (isDissociated_iff_indepFun hX₂ hcode₂).mp hdis₂
  let κ := ℕ ⊕ ℕ ⊕ ℕ × ℕ
  let α₂ : Ω₂ → I := fun ω => α (π₂ ω)
  let ξ₂ : ℕ → Ω₂ → I := fun i ω => ξ i (π₂ ω)
  let η₂ : ℕ → Ω₂ → I := fun j ω => η j (π₂ ω)
  let Ufull : κ → Ω₂ → I := Sum.elim ξ₂ (Sum.elim η₂ fun t : ℕ × ℕ => ζ t.1 t.2)
  have hUopt : IsUniformFamily (fun o : Option κ => o.elim α₂ Ufull) P₂ := hcode₂.isUniformFamily
  obtain ⟨hαm, hαlaw, hUfull, hαUfull⟩ := (isUniformFamily_option_elim_iff_indepFun (κ := κ)).mp hUopt
  let U : (ℕ ⊕ ℕ) → Ω₂ → I := Sum.elim ξ₂ η₂
  have hUeq : Ufull ∘ (Sum.map id Sum.inl : (ℕ ⊕ ℕ) → κ) = U := by
    funext j ω
    rcases j with i | j <;> rfl
  have hU : IsUniformFamily U P₂ := by
    have h := isUniformFamily_comp_of_injective hUfull
      (τ := (Sum.map id Sum.inl : (ℕ ⊕ ℕ) → κ))
      (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩)
    rw [← hUeq]
    exact h
  let R : (κ → I) → ((ℕ ⊕ ℕ) → I) := fun w (j : ℕ ⊕ ℕ) => w (Sum.map id Sum.inl j)
  have hR : Measurable R := measurable_pi_iff.mpr fun j =>
    measurable_pi_apply (Sum.map id Sum.inl j : κ)
  have hαU : IndepFun α₂ (fun ω j => U j ω) P₂ := by
    have hsecond : (fun ω j => U j ω) = R ∘ (fun ω j => Ufull j ω) := by
      funext ω j
      exact (congrFun (congrFun hUeq j) ω).symm
    rw [hsecond]
    exact hαUfull.comp measurable_id hR
  let F : (ℕ × ℕ) → I × ((ℕ ⊕ ℕ) → I) → S :=
    fun t p => f (p.1, p.2 (Sum.inl t.1), p.2 (Sum.inr t.2))
  have hF : ∀ t, Measurable (F t) := by
    intro t
    exact hf.comp (measurable_fst.prodMk (((measurable_pi_apply (Sum.inl t.1)).comp measurable_snd).prodMk
      ((measurable_pi_apply (Sum.inr t.2)).comp measurable_snd)))
  have haeF : ∀ t : ℕ × ℕ, ∀ᵐ ω ∂P₂, X₂ t.1 t.2 ω = F t (α₂ ω, fun j => U j ω) := by
    intro t
    filter_upwards [hcode₂.ae_eq t.1 t.2] with ω hω
    exact hω
  obtain ⟨a, ha⟩ := exists_identDistrib_freeze_uniform (ι := ℕ × ℕ) (κ := ℕ ⊕ ℕ)
    (X := fun t : ℕ × ℕ => fun ω => X₂ t.1 t.2 ω) (F := F)
    (fun t => hX₂ t.1 t.2) hF hαm hαlaw hU hαU haeF hind
  let νκ : Measure ((ℕ ⊕ ℕ) → I) := Measure.infinitePi fun _ : ℕ ⊕ ℕ => (volume : Measure I)
  let Fnew : (ℕ × ℕ) → ((ℕ ⊕ ℕ) → I) → S :=
    fun t u => f (a, u (Sum.inl t.1), u (Sum.inr t.2))
  have hFnew : ∀ t, Measurable (Fnew t) := by
    intro t
    exact hf.comp (measurable_const.prodMk ((measurable_pi_apply (Sum.inl t.1)).prodMk
      (measurable_pi_apply (Sum.inr t.2))))
  let G : ((ℕ ⊕ ℕ) → I) → (ℕ × ℕ → S) := fun u t => Fnew t u
  have hG : Measurable G := measurable_pi_iff.mpr hFnew
  have hlawX : P.map (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω) = νκ.map G := by
    have h₁ : P.map (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω) =
        P₂.map (fun ω (t : ℕ × ℕ) => X₂ t.1 t.2 ω) := by
      have hXfam : Measurable (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω) :=
        measurable_pi_iff.mpr fun t => hX t.1 t.2
      calc
        P.map (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω) =
            (P₂.map π).map (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω) := by rw [hπ.map_eq]
        _ = P₂.map ((fun ω (t : ℕ × ℕ) => X t.1 t.2 ω) ∘ π) :=
          Measure.map_map hXfam hπ.measurable
        _ = P₂.map (fun ω (t : ℕ × ℕ) => X₂ t.1 t.2 ω) := rfl
    have h₂ : P₂.map (fun ω (t : ℕ × ℕ) => X₂ t.1 t.2 ω) =
        P₂.map (fun ω (t : ℕ × ℕ) => F t (a, fun j => U j ω)) := ha.map_eq
    let W : Ω₂ → ((ℕ ⊕ ℕ) → I) := fun ω j => U j ω
    have hW : Measurable W := measurable_pi_iff.mpr hU.measurable
    have hWmap : P₂.map W = νκ := ((isUniformFamily_iff_hasLaw_infinitePi hU.measurable).mp hU).map_eq
    have hcomp : (fun ω (t : ℕ × ℕ) => F t (a, fun j => U j ω)) = G ∘ W := by
      funext ω t
      rfl
    have h₃ : P₂.map (fun ω (t : ℕ × ℕ) => F t (a, fun j => U j ω)) = νκ.map G := by
      rw [hcomp, ← Measure.map_map hG hW, hWmap]
    rw [h₁, h₂, h₃]
  have hext : P.map (fun ω (t : ℕ × ℕ) => X t.1 t.2 ω) =
      (Measure.infinitePi fun _ : ℕ ⊕ ℕ => (volume : Measure I)).map (fun u t => Fnew t u) := by
    simpa [νκ, G] using hlawX
  obtain ⟨Ω₃, m₃, P₃, π₃, ϑ, hP₃, hπ₃, hsurj₃, hϑ, hae₃⟩ :=
    (exists_extension_uniform_iff (ι := ℕ × ℕ) (κ := ℕ ⊕ ℕ)
      (X := fun t : ℕ × ℕ => fun ω => X t.1 t.2 ω) (F := Fnew)
      (fun t => hX t.1 t.2) hFnew).mp hext
  let ξ₃ : ℕ → Ω₃ → I := fun i ω => ϑ (Sum.inl i) ω
  let η₃ : ℕ → Ω₃ → I := fun j ω => ϑ (Sum.inr j) ω
  have hunif₃ : IsUniformFamily (Sum.elim ξ₃ η₃) P₃ := by
    have heq : Sum.elim ξ₃ η₃ = ϑ := by
      funext j ω
      rcases j with i | j <;> rfl
    rw [heq]
    exact hϑ
  let f₂ : I × I → S := fun p => f (a, p.1, p.2)
  have hf₂ : Measurable f₂ := hf.comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  refine ⟨Ω₃, m₃, P₃, π₃, f₂, ξ₃, η₃, hP₃, hπ₃, hsurj₃, hf₂, hunif₃, ?_⟩
  intro i j
  filter_upwards [hae₃ (i, j)] with ω hω
  exact hω

/-- [kallenberg2021], Corollary 28.18 (iii) (Aldous): a separately exchangeable array on `ℕ²`, with
values in a Borel space, is dissociated and measurable for its shell σ-field, up to null sets, iff
`X_{ij} = f (ξ_i, η_j)` almost surely, on an extension of the probability space, for a measurable
`f` and i.i.d. uniform variables `ξ_i, η_j`. -/
theorem isDissociated_and_isShellMeasurable_iff_exists_extension_coding (hX : ∀ i j, Measurable (X i j))
    (hexch : IsSeparatelyExchangeable (finTwoArray X) P) :
    IsDissociated X P ∧ IsShellMeasurable X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I → S) (ξ η : ℕ → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f ∧ IsUniformFamily (Sum.elim ξ η) P' ∧
          ∀ i j, ∀ᵐ ω ∂P', X i j (π ω) = f (ξ i ω, η j ω) := by
  constructor
  · rintro ⟨hdis, hshell⟩
    exact exists_extension_rowColumnCoding_of_isDissociated_and_isShellMeasurable hX hexch hdis hshell
  · exact isDissociated_and_isShellMeasurable_of_exists_extension_rowColumnCoding hX

end Coding

end Kallenberg.Internal.Exchangeability
