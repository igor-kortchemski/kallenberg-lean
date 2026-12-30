/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Markov.MarkovProperty
public import Kallenberg.Internal.Exchangeability.ConditionalPairCoding
public import Kallenberg.Internal.Exchangeability.FreeActionSelectors

/-! # Auxiliary results: coding that commutes with a finite group

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.InvariantCoding`.

* `measurable_selector_smul`: the action of a measurable selector is measurable.
* `condIndepField_selector_smul`: for a jointly invariant pair `(ξ, η)` and an orbit selector `h`,
  the element `h(η) • ξ` is conditionally independent of `η` given `h(η) • η`.
* `exists_measurable_smul_eq_of_identDistrib`: the coding of `ξ` by `η` and an independent uniform
  variable that commutes with the group. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u w

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S T : Type*} [MeasurableSpace S]
  [MeasurableSpace T] {G : Type*} [Group G]

/-- Step for [kallenberg2021], Proposition 28.9: if a finite group `G` acts measurably on `S` and
`h : T → G` is measurable for the class of all subsets of `G`, then `(x, y) ↦ h y • x` is
measurable. -/
theorem measurable_selector_smul [Finite G] [MulAction G S] [MeasurableConstSMul G S] {h : T → G} (hh : Measurable[_, ⊤] h) :
    Measurable fun z : S × T ↦ h z.2 • z.1 := by
  intro B hB
  have h1 : (fun z : S × T ↦ h z.2 • z.1) ⁻¹' B = ⋃ r : G, (Prod.snd ⁻¹' (h ⁻¹' {r})) ∩ {z : S × T | r • z.1 ∈ B} := by
    ext z
    simp
  rw [h1]
  refine MeasurableSet.iUnion fun r ↦ ?_
  exact (measurable_snd (hh (MeasurableSpace.measurableSet_top (s := {r})))).inter
    (((measurable_const_smul r).comp measurable_fst) hB)

/-- Step for [kallenberg2021], Proposition 28.9: let the law of `(ξ, η)` be invariant under the
joint action of a finite group `G`, and let `h` be a measurable selector, `h (r • y) * r = h y` on a
measurable set `F` that contains `η` almost surely. Then `h(η) • ξ` is conditionally independent of
`η` given `h(η) • η`. -/
theorem condIndepField_selector_smul [Finite G] [MulAction G S] [MulAction G T] [MeasurableConstSMul G S] [MeasurableConstSMul G T]
    {h : T → G} {F : Set T} (hh : Measurable[_, ⊤] h) (hhr : ∀ (r : G) (y : T), y ∈ F → h (r • y) * r = h y)
    {ξ : Ω → S} {η : Ω → T} (hξ : Measurable ξ) (hη : Measurable η)
    (hinv : ∀ r : G, IdentDistrib (fun ω ↦ (r • ξ ω, r • η ω)) (fun ω ↦ (ξ ω, η ω)) P P) (hηF : ∀ᵐ ω ∂P, η ω ∈ F) :
    CondIndepField (MeasurableSpace.comap (fun ω ↦ h (η ω) • η ω) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ h (η ω) • ξ ω) inferInstance) (MeasurableSpace.comap η inferInstance) P := by
  classical
  cases nonempty_fintype G
  let K : S × T → S × T := fun z ↦ (h z.2 • z.1, h z.2 • z.2)
  have hK : Measurable K :=
    (measurable_selector_smul hh).prodMk ((measurable_selector_smul (S := T) hh).comp (measurable_snd.prodMk measurable_snd))
  have hKξ : Measurable fun ω ↦ K (ξ ω, η ω) := hK.comp (hξ.prodMk hη)
  have hx : Measurable fun ω ↦ h (η ω) • ξ ω := measurable_fst.comp hKξ
  have hy : Measurable fun ω ↦ h (η ω) • η ω := measurable_snd.comp hKξ
  have hKr (r : G) (z : S × T) (hz : z.2 ∈ F) : K (r • z.1, r • z.2) = K z := by
    simp only [K, smul_smul, hhr r z.2 hz]
  have hσ : MeasurableSpace.comap (fun ω ↦ K (ξ ω, η ω)) Prod.instMeasurableSpace =
      MeasurableSpace.comap (fun ω ↦ h (η ω) • ξ ω) inferInstance ⊔ MeasurableSpace.comap (fun ω ↦ h (η ω) • η ω) inferInstance :=
    MeasurableSpace.comap_prodMk _ _
  rw [condIndepField_iff_condExp_sup_ae_eq hx.comap_le hy.comap_le hη.comap_le, ← hσ]
  rintro _ ⟨C, hC, rfl⟩
  -- the mean over the orbit of the indicator of `C`
  let c : T → ℝ := C.indicator fun _ ↦ 1
  have hc : Measurable c := measurable_const.indicator hC
  let χ : T → ℝ := fun y ↦ (Fintype.card G : ℝ)⁻¹ * ∑ r : G, c (r • y)
  have hχ : Measurable χ := (Finset.measurable_fun_sum _ fun r _ ↦ hc.comp (measurable_const_smul r)).const_mul _
  have hχs (q : G) (y : T) : χ (q • y) = χ y := by
    simp only [χ, smul_smul]
    congr 1
    exact Equiv.sum_comp (Equiv.mulRight q) fun r ↦ c (r • y)
  have hci (r : G) : Integrable (fun ω ↦ c (r • η ω)) P := by
    refine Integrable.of_bound (hc.comp ((measurable_const_smul r).comp hη)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    by_cases hω : r • η ω ∈ C <;> simp [c, hω]
  have hc1 : Integrable (fun ω ↦ c (η ω)) P := by simpa using hci 1
  have hχi : Integrable (fun ω ↦ χ (h (η ω) • η ω)) P := by
    simp only [hχs]
    exact (integrable_finsetSum _ fun r _ ↦ hci r).const_mul _
  have hver : P⟦η ⁻¹' C | MeasurableSpace.comap (fun ω ↦ K (ξ ω, η ω)) Prod.instMeasurableSpace⟧ =ᵐ[P] fun ω ↦ χ (h (η ω) • η ω) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hKξ.comap_le hc1 (fun _ _ _ ↦ hχi.integrableOn) ?_ ?_).symm
    · rintro _ ⟨E, hE, rfl⟩ -
      have hD : MeasurableSet ((fun ω ↦ K (ξ ω, η ω)) ⁻¹' E) := hKξ hE
      have hr (r : G) : ∫ ω in (fun ω ↦ K (ξ ω, η ω)) ⁻¹' E, c (r • η ω) ∂P = ∫ ω in (fun ω ↦ K (ξ ω, η ω)) ⁻¹' E, c (η ω) ∂P := by
        have hH : Measurable ((K ⁻¹' E).indicator fun z ↦ c z.2) := (hc.comp measurable_snd).indicator (hK hE)
        have h1 := ((hinv r).comp hH).integral_eq
        rw [← integral_indicator hD, ← integral_indicator hD]
        refine Eq.trans (integral_congr_ae ?_) h1
        filter_upwards [hηF] with ω hω
        have h2 := hKr r (ξ ω, η ω) hω
        simp only [Set.indicator, Set.mem_preimage, Function.comp_apply] at h2 ⊢
        rw [h2]
      simp only [hχs]
      simp only [χ]
      rw [integral_const_mul, integral_finsetSum _ fun r _ ↦ (hci r).integrableOn]
      simp only [hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    · exact (hχ.comp (measurable_snd.comp (comap_measurable fun ω ↦ K (ξ ω, η ω)))).stronglyMeasurable.aestronglyMeasurable
  refine hver.trans (Kallenberg.Internal.Markov.condExp_ae_eq_of_le ?_ hKξ.comap_le ?_ hver).symm
  · rw [hσ]
    exact le_sup_right
  · exact (hχ.comp (comap_measurable fun ω ↦ h (η ω) • η ω)).stronglyMeasurable

/-- A form of [kallenberg2021], Proposition 28.9, on the free part of the action: let the law of
`(ξ, η)` be invariant under the joint action of a finite group `G` on two Borel spaces, and let no
`r ≠ 1` fix `η`, almost surely. There are measurable functions `f` and `b`, where `b` is invariant
under the joint action, such that, for `ϑ` uniform and independent of `(ξ, η)`, the variable
`ζ = b (ξ, η, ϑ)` is uniform and independent of `η`, and `r • ξ = f (r • η, ζ)` almost surely for
every `r`. The functions depend only on the law of `(ξ, η)`: they work for every realization
`(ξ', η')` of it. -/
theorem exists_measurable_smul_eq_of_identDistrib [Finite G] [MulAction G S] [MulAction G T] [MeasurableConstSMul G S] [MeasurableConstSMul G T]
    [StandardBorelSpace S] [StandardBorelSpace T] {ξ : Ω → S} {η : Ω → T} (hξ : Measurable ξ) (hη : Measurable η)
    (hinv : ∀ r : G, IdentDistrib (fun ω ↦ (r • ξ ω, r • η ω)) (fun ω ↦ (ξ ω, η ω)) P P)
    (hfree : ∀ r : G, r ≠ 1 → ∀ᵐ ω ∂P, r • η ω ≠ η ω) :
    ∃ (f : T × I → S) (b : S × T × I → I), Measurable f ∧ Measurable b ∧
      (∀ (r : G) (x : S) (y : T) (t : I), b (r • x, r • y, t) = b (x, y, t)) ∧
      ∀ {Ω' : Type w} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ' : Ω' → S} {η' : Ω' → T} {ϑ : Ω' → I},
        Measurable ξ' → Measurable η' → IdentDistrib (fun ω ↦ (ξ' ω, η' ω)) (fun ω ↦ (ξ ω, η ω)) P' P →
        Measurable ϑ → HasLaw ϑ volume P' → IndepFun ϑ (fun ω ↦ (ξ' ω, η' ω)) P' →
          HasLaw (fun ω ↦ b (ξ' ω, η' ω, ϑ ω)) volume P' ∧ IndepFun (fun ω ↦ b (ξ' ω, η' ω, ϑ ω)) η' P' ∧
            ∀ r : G, ∀ᵐ ω ∂P', r • ξ' ω = f (r • η' ω, b (ξ' ω, η' ω, ϑ ω)) := by
  classical
  -- the free part of the action and its selector
  let F : Set T := {y | ∀ r : G, r ≠ 1 → r • y ≠ y}
  have hF : MeasurableSet F := measurableSet_forall_smul_ne
  have hFr' (r : G) (y : T) (hy : y ∈ F) : r • y ∈ F := smul_smul_ne_of_forall_smul_ne hy
  have hFr (r : G) (y : T) : r • y ∈ F ↔ y ∈ F := by
    refine ⟨fun hy ↦ ?_, hFr' r y⟩
    have h1 := hFr' r⁻¹ _ hy
    rwa [inv_smul_smul] at h1
  have hηF : ∀ᵐ ω ∂P, η ω ∈ F := by
    refine ae_all_iff.2 fun r ↦ ?_
    by_cases hr : r = 1
    · exact ae_of_all _ fun ω h1 ↦ absurd hr h1
    · filter_upwards [hfree r hr] with ω hω _ using hω
  obtain ⟨h, hh, hhr⟩ := exists_measurable_smul_mul_eq_of_forall_mem (G := G) F fun r hr y hy ↦ hy r hr
  let K : S × T → S × T := fun z ↦ (h z.2 • z.1, h z.2 • z.2)
  have hK : Measurable K :=
    (measurable_selector_smul hh).prodMk ((measurable_selector_smul (S := T) hh).comp (measurable_snd.prodMk measurable_snd))
  have hKr (r : G) (x : S) (y : T) (hy : y ∈ F) : K (r • x, r • y) = K (x, y) := by
    simp only [K, smul_smul, hhr r y hy]
  have hKξ : Measurable fun ω ↦ K (ξ ω, η ω) := hK.comp (hξ.prodMk hη)
  -- the coding of the pair moved by the selector
  obtain ⟨g₀, c, hg₀, hc, hlaw, hae⟩ := exists_measurable_coding_pair (P := P) (measurable_fst.comp hKξ) (measurable_snd.comp hKξ)
  let c' : S × T × I → I := fun z ↦ c ((K (z.1, z.2.1)).1, (K (z.1, z.2.1)).2, z.2.2)
  have hc' : Measurable c' := by
    have h1 : Measurable fun z : S × T × I ↦ K (z.1, z.2.1) := hK.comp (by fun_prop)
    exact hc.comp ((measurable_fst.comp h1).prodMk ((measurable_snd.comp h1).prodMk (by fun_prop)))
  let b : S × T × I → I := fun z ↦ if z.2.1 ∈ F then c' z else z.2.2
  have hb : Measurable b := Measurable.ite ((measurable_fst.comp measurable_snd) hF) hc' (by fun_prop)
  let f : T × I → S := fun p ↦ (h p.1)⁻¹ • g₀ (h p.1 • p.1, p.2)
  have hf : Measurable f := by
    have hh' : Measurable[_, ⊤] fun y ↦ (h y)⁻¹ := fun s _ ↦
      hh (MeasurableSpace.measurableSet_top (s := (fun r : G ↦ r⁻¹) ⁻¹' s))
    have h1 : Measurable fun p : T × I ↦ h p.1 • p.1 :=
      (measurable_selector_smul (S := T) hh).comp (measurable_fst.prodMk measurable_fst)
    exact (measurable_selector_smul hh').comp ((hg₀.comp (h1.prodMk measurable_snd)).prodMk measurable_fst)
  refine ⟨f, b, hf, hb, fun r x y t ↦ ?_, ?_⟩
  · by_cases hy : y ∈ F
    · simp only [b, c', hFr, hy, ite_true, hKr r x y hy]
    · simp only [b, hFr, hy, ite_false]
  intro Ω' _ P' _ ξ' η' ϑ hξ' hη' hL hϑ hϑl hind
  have hη'F : ∀ᵐ ω ∂P', η' ω ∈ F := (hL.comp measurable_snd).symm.ae_mem_snd hF hηF
  have hinv' (r : G) : IdentDistrib (fun ω ↦ (r • ξ' ω, r • η' ω)) (fun ω ↦ (ξ' ω, η' ω)) P' P' :=
    ((hL.comp (u := fun z : S × T ↦ (r • z.1, r • z.2)) (by fun_prop)).trans (hinv r)).trans hL.symm
  have hci := condIndepField_selector_smul hh hhr hξ' hη' hinv' hη'F
  have hpair : Measurable fun ω ↦ (ξ' ω, η' ω) := hξ'.prodMk hη'
  have hK' : Measurable fun ω ↦ K (ξ' ω, η' ω) := hK.comp hpair
  have hx : Measurable fun ω ↦ h (η' ω) • ξ' ω := measurable_fst.comp hK'
  have hy : Measurable fun ω ↦ h (η' ω) • η' ω := measurable_snd.comp hK'
  have hζ : Measurable fun ω ↦ c' (ξ' ω, η' ω, ϑ ω) := hc'.comp (hξ'.prodMk (hη'.prodMk hϑ))
  have hbc : (fun ω ↦ b (ξ' ω, η' ω, ϑ ω)) =ᵐ[P'] fun ω ↦ c' (ξ' ω, η' ω, ϑ ω) := by
    filter_upwards [hη'F] with ω hω
    simp only [b, hω, ite_true]
  -- the joint law of the moved pair and of `ϑ`
  have hW : Measurable fun ω ↦ (K (ξ' ω, η' ω), ϑ ω) := hK'.prodMk hϑ
  have hWlaw : P'.map (fun ω ↦ (K (ξ' ω, η' ω), ϑ ω)) = (P.map fun ω ↦ K (ξ ω, η ω)).prod (volume : Measure I) := by
    have h1 : IndepFun (fun ω ↦ K (ξ' ω, η' ω)) ϑ P' := (hind.comp (φ := id) measurable_id hK).symm
    rw [(indepFun_iff_map_prod_eq_prod_map_map hK'.aemeasurable hϑ.aemeasurable).1 h1, hϑl.map_eq]
    exact congrArg (fun μ : Measure (S × T) ↦ μ.prod (volume : Measure I)) (hL.comp hK).map_eq
  have hyζ : P'.map (fun ω ↦ (h (η' ω) • η' ω, c' (ξ' ω, η' ω, ϑ ω))) = (P.map fun ω ↦ h (η ω) • η ω).prod (volume : Measure I) := by
    have hG : Measurable fun q : (S × T) × I ↦ (q.1.2, c (q.1.1, q.1.2, q.2)) := by fun_prop
    refine Eq.trans ?_ hlaw
    refine Eq.trans ?_ (congrArg (Measure.map fun q : (S × T) × I ↦ (q.1.2, c (q.1.1, q.1.2, q.2))) hWlaw)
    rw [Measure.map_map hG hW]
    rfl
  have hζlaw : P'.map (fun ω ↦ c' (ξ' ω, η' ω, ϑ ω)) = volume := by
    have h1 := congrArg (Measure.map Prod.snd) hyζ
    rw [Measure.map_map measurable_snd (hy.prodMk hζ), measurePreserving_snd.map_eq] at h1
    exact h1
  have hylaw : P'.map (fun ω ↦ h (η' ω) • η' ω) = P.map fun ω ↦ h (η ω) • η ω := by
    have h1 := congrArg (Measure.map Prod.fst) hyζ
    rw [Measure.map_map measurable_fst (hy.prodMk hζ), measurePreserving_fst.map_eq] at h1
    exact h1
  have hζy : IndepFun (fun ω ↦ h (η' ω) • η' ω) (fun ω ↦ c' (ξ' ω, η' ω, ϑ ω)) P' := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hy.aemeasurable hζ.aemeasurable, hyζ, hylaw, hζlaw]
  have hζx : ∀ᵐ ω ∂P', h (η' ω) • ξ' ω = g₀ (h (η' ω) • η' ω, c' (ξ' ω, η' ω, ϑ ω)) := by
    refine ae_of_ae_map (p := fun q : (S × T) × I ↦ q.1.1 = g₀ (q.1.2, c (q.1.1, q.1.2, q.2))) hW.aemeasurable ?_
    rw [hWlaw]
    exact hae
  -- the uniform variable is independent of `η'` and not only of the moved point
  have hσy : MeasurableSpace.comap (fun ω ↦ h (η' ω) • η' ω) inferInstance ≤ MeasurableSpace.comap η' inferInstance := by
    have h1 : Measurable fun y ↦ h y • y := (measurable_selector_smul (S := T) hh).comp (measurable_id.prodMk measurable_id)
    exact (h1.comp (comap_measurable η')).comap_le
  have hσx : MeasurableSpace.comap (fun ω ↦ h (η' ω) • ξ' ω) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (ξ' ω, η' ω)) inferInstance :=
    ((measurable_selector_smul hh).comp (comap_measurable fun ω ↦ (ξ' ω, η' ω))).comap_le
  have hση : MeasurableSpace.comap η' inferInstance ≤ MeasurableSpace.comap (fun ω ↦ (ξ' ω, η' ω)) inferInstance :=
    (measurable_snd.comp (comap_measurable fun ω ↦ (ξ' ω, η' ω))).comap_le
  have hB := isUniformFamily_and_indep_of_condIndepField (P := P') (ι := Unit) (𝓚 := MeasurableSpace.comap η' inferInstance)
    (𝓤 := fun _ ↦ MeasurableSpace.comap (fun ω ↦ h (η' ω) • η' ω) inferInstance)
    (𝓐 := fun _ ↦ MeasurableSpace.comap (fun ω ↦ h (η' ω) • ξ' ω) inferInstance) (ϑ := fun _ ↦ ϑ)
    (ζ := fun _ ω ↦ c' (ξ' ω, η' ω, ϑ ω)) hη'.comap_le (fun _ ↦ hσy) (fun _ ↦ hx.comap_le) (fun _ ↦ by simpa using hci)
    ⟨fun _ ↦ hϑ, fun _ ↦ hϑl, iIndepFun.of_subsingleton⟩ ?_ ?_ (fun _ ↦ ⟨hζ.aemeasurable, hζlaw⟩)
    (fun _ ↦ ((IndepFun_iff_Indep _ _ _).1 hζy).symm)
  · have hζη : IndepFun (fun ω ↦ c' (ξ' ω, η' ω, ϑ ω)) η' P' := by
      rw [IndepFun_iff_Indep]
      simpa using hB.2
    refine ⟨HasLaw.congr ⟨hζ.aemeasurable, hζlaw⟩ hbc, hζη.congr hbc.symm .rfl, fun r ↦ ?_⟩
    filter_upwards [hη'F, hbc, hζx] with ω hω h1 h2
    have h3 : h (r • η' ω) • r • η' ω = h (η' ω) • η' ω := by rw [smul_smul, hhr r _ hω]
    have h4 : (h (r • η' ω))⁻¹ = r * (h (η' ω))⁻¹ := by
      rw [← hhr r _ hω]
      group
    simp only [f]
    rw [h1, h3, ← h2, h4, mul_smul, inv_smul_smul]
  · simp only [iSup_const]
    exact indep_of_indep_of_le_right ((IndepFun_iff_Indep _ _ _).1 hind) (sup_le hση hσx)
  · intro _
    refine hc.comp (Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_))
    · exact (comap_measurable fun ω ↦ h (η' ω) • ξ' ω).mono (le_sup_left.trans le_sup_left) le_rfl
    · exact (comap_measurable fun ω ↦ h (η' ω) • η' ω).mono (le_sup_right.trans le_sup_left) le_rfl
    · exact (comap_measurable ϑ).mono le_sup_right le_rfl

end Kallenberg.Internal.Exchangeability
