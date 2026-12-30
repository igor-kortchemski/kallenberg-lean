/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Measure.OrbitMeasures
public import Kallenberg.Internal.Conditioning.Extension
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.UniformFamilyChecks
public import Kallenberg.Internal.Exchangeability.DirectingMeasureLaw
public import Kallenberg.Internal.Exchangeability.DirectingMeasureCoding
public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Representation

/-! # Auxiliary results: Coding functions with the same law

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.CodingFunctions`.

* `isUniformFamily_of_isFiberwiseMeasurePreserving`: a measure preserving function of `a` and
  fiberwise measure preserving functions of `(a, y i)` form a uniform family.
* `hasLaw_pairs_of_isUniformFamily`: the law of the pairs `(α, α')`, `(ξ i, ξ' i)` made from two
  uniform sequences.
* `exists_isFiberwiseMeasurePreserving_ae_eq_of_identDistrib`: the coupling of two coding functions
  that give the same law.
* `identDistrib_exists_isFiberwiseMeasurePreserving_tfae`: the four equivalent conditions. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### Laws of uniform families -/

section Families

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- If `(α, ξ 0, ξ 1, …)` and `(α', ξ' 0, ξ' 1, …)` form together a uniform family, the pairs
`(α, α')`, `(ξ 0, ξ' 0)`, `(ξ 1, ξ' 1)`, … are independent with the law `λ²`. -/
theorem hasLaw_pairs_of_isUniformFamily {α α' : Ω → I} {ξ ξ' : ℕ → Ω → I}
    (hU : IsUniformFamily (Sum.elim (fun o : Option ℕ ↦ o.elim α ξ) (fun o : Option ℕ ↦ o.elim α' ξ')) P) :
    HasLaw (fun ω ↦ ((α ω, α' ω), fun i ↦ (ξ i ω, ξ' i ω)))
      (((volume : Measure I).prod volume).prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I).prod volume)) P := by
  let e : Option ℕ × Bool → Option ℕ ⊕ Option ℕ := fun q ↦ if q.2 then Sum.inr q.1 else Sum.inl q.1
  have he : Function.Injective e := by
    rintro ⟨o, b⟩ ⟨o', b'⟩ h
    cases b <;> cases b' <;> simp_all [e]
  let X : Option ℕ × Bool → Ω → I := fun q ↦ Sum.elim (fun o : Option ℕ ↦ o.elim α ξ) (fun o : Option ℕ ↦ o.elim α' ξ') (e q)
  have hX : IsUniformFamily X P := ⟨fun q ↦ hU.measurable _, fun q ↦ hU.hasLaw _, hU.iIndepFun.precomp he⟩
  have h1 := (isUniformFamily_iff_hasLaw_infinitePi hX.measurable).1 hX
  have h2 : MeasurePreserving (MeasurableEquiv.curry (Option ℕ) Bool I) (Measure.infinitePi fun _ : Option ℕ × Bool ↦ (volume : Measure I))
      (Measure.infinitePi fun _ : Option ℕ ↦ Measure.infinitePi fun _ : Bool ↦ (volume : Measure I)) :=
    ⟨MeasurableEquiv.measurable _, Measure.infinitePi_map_curry fun _ _ ↦ (volume : Measure I)⟩
  have hp : Measurable fun x : Bool → I ↦ (x false, x true) := by fun_prop
  have h3 : MeasurePreserving (fun (x : Option ℕ → Bool → I) o ↦ (x o false, x o true))
      (Measure.infinitePi fun _ : Option ℕ ↦ Measure.infinitePi fun _ : Bool ↦ (volume : Measure I))
      (Measure.infinitePi fun _ : Option ℕ ↦ (volume : Measure I).prod volume) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.infinitePi_map_pi (μ := fun _ : Option ℕ ↦ Measure.infinitePi fun _ : Bool ↦ (volume : Measure I))
      (f := fun _ (x : Bool → I) ↦ (x false, x true)) fun _ ↦ hp]
    congr 1
    funext _
    exact Measure.infinitePi_map_eval_prod (P := fun _ : Bool ↦ (volume : Measure I)) (by simp)
  exact (((measurePreserving_option_split ((volume : Measure I).prod volume)).comp (h3.comp h2)).hasLaw).comp h1

/-- Let `(a, y 0, y 1, …)` be independent, `a` with the law `μ` and the `y i` with the law `ν`. If
`T` sends `μ` to Lebesgue measure and `U` sends `ν` to Lebesgue measure in its last argument, the
variables `T a, U (a, y 0), U (a, y 1), …` are independent and uniform. -/
theorem isUniformFamily_of_isFiberwiseMeasurePreserving {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} {ν : Measure B}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {T : A → I} (hT : MeasurePreserving T μ volume) {U : A × B → I}
    (hU : IsFiberwiseMeasurePreserving U ν volume) {a : Ω → A} {y : ℕ → Ω → B} (ha : Measurable a) (hy : ∀ i, Measurable (y i))
    (h : HasLaw (fun ω ↦ (a ω, fun i ↦ y i ω)) (μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν)) P) :
    IsUniformFamily (fun o : Option ℕ ↦ o.elim (fun ω ↦ T (a ω)) (fun i ω ↦ U (a ω, y i ω))) P := by
  have hUm := hU.measurable
  have hS : MeasurePreserving (fun p : A × (ℕ → B) ↦ (T p.1, fun i ↦ U (p.1, p.2 i))) (μ.prod (Measure.infinitePi fun _ : ℕ ↦ ν))
      ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))) := by
    refine hT.skew_product (g := fun (a : A) (z : ℕ → B) (i : ℕ) ↦ U (a, z i)) ?_ (ae_of_all _ fun a ↦ ?_)
    · exact measurable_pi_iff.2 fun i ↦
        hUm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    · rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ ν) (f := fun _ b ↦ U (a, b)) fun _ ↦ hUm.comp measurable_prodMk_left]
      simp only [hU.map_eq]
  have h1 : HasLaw (fun ω ↦ (T (a ω), fun i ↦ U (a ω, y i ω)))
      ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))) P := hS.hasLaw.comp h
  have hm1 : ∀ i, Measurable fun ω ↦ U (a ω, y i ω) := fun i ↦ hUm.comp (ha.prodMk (hy i))
  have hTa : Measurable fun ω ↦ T (a ω) := hT.measurable.comp ha
  exact (isUniformFamily_option_iff_hasLaw_prodMk hTa hm1).2 h1

/-- The law of the sequence `f (α, ξ i)` is the same for all uniform families `(α, ξ)`. -/
private lemma identDistrib_coding_of_isUniformFamily {S : Type*} [MeasurableSpace S] {f : I × I → S} (hf : Measurable f) {α β : Ω → I}
    {ξ ζ : ℕ → Ω → I} (h1 : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ξ) P) (h2 : IsUniformFamily (fun o : Option ℕ ↦ o.elim β ζ) P) :
    IdentDistrib (fun ω i ↦ f (α ω, ξ i ω)) (fun ω i ↦ f (β ω, ζ i ω)) P P := by
  have h := ((isUniformFamily_iff_hasLaw_infinitePi h1.measurable).1 h1).identDistrib
    ((isUniformFamily_iff_hasLaw_infinitePi h2.measurable).1 h2)
  exact h.comp (u := fun (x : Option ℕ → I) (i : ℕ) ↦ f (x none, x (some i))) (by fun_prop)

end Families

/-! ### Couplings -/

section Coupling

/-- The images of `ν` by the sections `b ↦ F (a, b)` form a Markov kernel, and `μ ⊗ₘ κ` is the law
of `(a, F (a, b))`. -/
private lemma exists_kernel_map_section {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {F : A × B → C}
    (hF : Measurable F) (ν : Measure B) [IsProbabilityMeasure ν] :
    ∃ κ : Kernel A C, IsMarkovKernel κ ∧ (∀ a, κ a = ν.map fun b ↦ F (a, b)) ∧
      ∀ μ : Measure A, IsProbabilityMeasure μ → μ ⊗ₘ κ = (μ.prod ν).map fun p ↦ (p.1, F p) := by
  have hs : ∀ a, Measurable fun b ↦ F (a, b) := fun a ↦ hF.comp measurable_prodMk_left
  have hm : Measurable fun a ↦ ν.map fun b ↦ F (a, b) := by
    have h1 : (fun a ↦ ν.map fun b ↦ F (a, b)) = fun a ↦ (ν.map (Prod.mk a)).map F := by
      funext a
      rw [Measure.map_map hF measurable_prodMk_left]
      rfl
    rw [h1]
    exact (Measure.measurable_map F hF).comp Measurable.map_prodMk_left
  let κ : Kernel A C := ⟨fun a ↦ ν.map fun b ↦ F (a, b), hm⟩
  have hκ : IsMarkovKernel κ := ⟨fun a ↦ (inferInstance : IsProbabilityMeasure (ν.map fun b ↦ F (a, b)))⟩
  refine ⟨κ, hκ, fun _ ↦ rfl, fun μ hμ ↦ ?_⟩
  ext s hs'
  have hp : Measurable fun p : A × B ↦ (p.1, F p) := measurable_fst.prodMk hF
  rw [Measure.compProd_apply hs', Measure.map_apply hp hs', Measure.prod_apply (hp hs')]
  refine lintegral_congr fun a ↦ ?_
  change (ν.map fun b ↦ F (a, b)) _ = _
  rw [Measure.map_apply (hs a) (measurable_prodMk_left hs')]
  rfl

/-- Transfer of a randomization: if `Z` and `W` have the same law, there is a function `H` of `Z`
and of an independent uniform variable `u` such that `(Z, H (Z, u))` has the law of `(W, V)`. -/
private lemma exists_randomization_map_eq {A B T : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace T] {μ : Measure A}
    {ρ : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] {Z : A → T} {W : B → T} {V : B → I} (hZ : Measurable Z)
    (hW : Measurable W) (hV : Measurable V) (h : μ.map Z = ρ.map W) :
    ∃ H : T × I → I, Measurable H ∧
      (μ.prod (volume : Measure I)).map (fun p ↦ (Z p.1, H (Z p.1, p.2))) = ρ.map fun b ↦ (W b, V b) := by
  obtain ⟨h₀, hm, hκ⟩ := Kernel.exists_measurable_map_eq_unitInterval (condDistrib V W ρ)
  have hH : Measurable (Function.uncurry h₀) := hm
  have h1 := Kallenberg.Internal.Conditioning.map_prod_comp_randomization (ν := ρ.map W) hH hκ
  have h2 : (μ.map Z).prod (volume : Measure I) = (μ.prod volume).map (Prod.map Z id) := by
    rw [← Measure.map_prod_map _ _ hZ measurable_id, Measure.map_id]
  rw [compProd_map_condDistrib hW.aemeasurable hV.aemeasurable, ← h, h2,
    Measure.map_map (measurable_fst.prodMk hH) (hZ.prodMap measurable_id)] at h1
  exact ⟨Function.uncurry h₀, hH, h1⟩

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Step for [kallenberg2021], Proposition 27.4: if the sequences `f (α, ξ i)` and `g (α, ξ i)` have
the same law, there is a measure preserving `T : I × I → I` such that `x ↦ f (a, x)` and
`x ↦ g (T (a, a'), x)` send Lebesgue measure to the same law, for almost all `(a, a')`. -/
private lemma exists_measurePreserving_map_section_eq {S : Type*} [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S] {f g : I × I → S}
    (hf : Measurable f) (hg : Measurable g) {α : Ω → I} {ξ : ℕ → Ω → I} (hU : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ξ) P)
    (h : IdentDistrib (fun ω i ↦ f (α ω, ξ i ω)) (fun ω i ↦ g (α ω, ξ i ω)) P P) :
    ∃ T : I × I → I, MeasurePreserving T (volume.prod volume) volume ∧ ∀ᵐ r ∂(volume : Measure I).prod volume,
      (volume : Measure I).map (fun x ↦ f (r.1, x)) = (volume : Measure I).map fun x ↦ g (T r, x) := by
  have hP : IsProbabilityMeasure P := hU.iIndepFun.isProbabilityMeasure
  obtain ⟨hαm, hαl, hξU, -⟩ := isUniformFamily_option_elim_iff.1 hU
  have hξm := hξU.measurable
  obtain ⟨C, hCc, hCpi, hCgen⟩ := Kallenberg.Internal.Measure.exists_countable_isPiSystem_generateFrom S
  have hCm : ∀ B ∈ C, MeasurableSet B := fun B hB ↦ by
    rw [hCgen]
    exact MeasurableSpace.measurableSet_generateFrom hB
  have hCc' : Countable C := hCc.to_subtype
  let y : (I × I → S) → I → C → ℝ := fun F a B ↦ ((volume : Measure I).map fun x ↦ F (a, x)).real B
  have hy : ∀ F, Measurable F → Measurable (y F) := by
    intro F hF
    obtain ⟨κ, -, hκ, -⟩ := exists_kernel_map_section hF (volume : Measure I)
    refine measurable_pi_iff.2 fun B ↦ ?_
    have h1 : (fun a ↦ y F a B) = fun a ↦ (κ a (B : Set S)).toReal := by
      funext a
      rw [hκ a]
      rfl
    rw [h1]
    exact (κ.measurable_coe (hCm B B.2)).ennreal_toReal
  -- `y F α` is a function of the sequence `F (α, ξ i)`, by the law of large numbers
  let Φ : (ℕ → S) → C → ℝ := fun x B ↦
    limUnder atTop fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, (B : Set S).indicator (fun _ ↦ (1 : ℝ)) (x k)
  have hΦ : Measurable Φ := by
    refine measurable_pi_iff.2 fun B ↦ (StronglyMeasurable.limUnder fun n ↦ ?_).measurable
    exact ((Finset.measurable_sum _ fun k _ ↦
      (measurable_const.indicator (hCm B B.2)).comp (measurable_pi_apply k)).const_mul _).stronglyMeasurable
  have hyΦ : ∀ F, Measurable F → (volume : Measure I).map (y F) = (P.map fun ω i ↦ F (α ω, ξ i ω)).map Φ := by
    intro F hF
    have hFm : Measurable fun ω (i : ℕ) ↦ F (α ω, ξ i ω) := measurable_pi_iff.2 fun i ↦ hF.comp (hαm.prodMk (hξm i))
    rw [← hαl.map_eq, Measure.map_map (hy F hF) hαm, Measure.map_map hΦ hFm]
    refine Measure.map_congr ?_
    have hall : ∀ᵐ ω ∂P, ∀ B : C, y F (α ω) B = Φ (fun i ↦ F (α ω, ξ i ω)) B := by
      rw [ae_all_iff]
      intro B
      filter_upwards [ae_tendsto_average_indicator_of_isConditionallyIID (isConditionallyIID_map_of_isUniformFamily hF hU)
        (hCm B B.2)] with ω hω
      exact hω.limUnder_eq.symm
    filter_upwards [hall] with ω hω
    exact funext hω
  have hlaw : (volume : Measure I).map (y f) = (volume : Measure I).map (y g) := by rw [hyΦ f hf, hyΦ g hg, h.map_eq]
  obtain ⟨H, hH, hHlaw⟩ := exists_randomization_map_eq (V := id) (hy f hf) (hy g hg) measurable_id hlaw
  have hT : Measurable fun r : I × I ↦ H (y f r.1, r.2) :=
    hH.comp (((hy f hf).comp measurable_fst).prodMk measurable_snd)
  have hZT : Measurable fun r : I × I ↦ (y f r.1, H (y f r.1, r.2)) := ((hy f hf).comp measurable_fst).prodMk hT
  have hWid : Measurable fun b : I ↦ (y g b, id b) := (hy g hg).prodMk measurable_id
  refine ⟨fun r ↦ H (y f r.1, r.2), ⟨hT, ?_⟩, ?_⟩
  · have h1 := congrArg (Measure.map Prod.snd) hHlaw
    rw [Measure.map_map measurable_snd hZT, Measure.map_map measurable_snd hWid] at h1
    exact h1.trans Measure.map_id
  · have hD : MeasurableSet {q : (C → ℝ) × I | q.1 = y g q.2} := measurableSet_eq_fun measurable_fst ((hy g hg).comp measurable_snd)
    have h1 : ∀ᵐ q ∂(volume : Measure I).map (fun b ↦ (y g b, id b)), q.1 = y g q.2 :=
      (ae_map_iff hWid.aemeasurable hD).2 (ae_of_all _ fun _ ↦ rfl)
    rw [← hHlaw, ae_map_iff hZT.aemeasurable hD] at h1
    filter_upwards [h1] with r hr
    refine ext_of_generate_finite C hCgen hCpi (fun B hB ↦ ?_) (by rw [measure_univ, measure_univ])
    exact (measureReal_eq_measureReal_iff).1 (congrFun hr ⟨B, hB⟩)

/-- Step for [kallenberg2021], Proposition 27.4: if the sequences `f (α, ξ i)` and `g (α, ξ i)` in a
Borel space have the same law, then `f (a, x) = g (T (a, a'), U ((a, a'), x, x'))` for almost all
`(a, a', x, x')`, for some functions `T` and `U` that send `λ²` to `λ` in the last pair of
arguments. -/
theorem exists_isFiberwiseMeasurePreserving_ae_eq_of_identDistrib {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] {f g : I × I → S}
    (hf : Measurable f) (hg : Measurable g) {α : Ω → I} {ξ : ℕ → Ω → I} (hU : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ξ) P)
    (h : IdentDistrib (fun ω i ↦ f (α ω, ξ i ω)) (fun ω i ↦ g (α ω, ξ i ω)) P P) :
    ∃ (T : I × I → I) (U : (I × I) × I × I → I), MeasurePreserving T (volume.prod volume) volume ∧
      IsFiberwiseMeasurePreserving U (volume.prod volume) volume ∧
        ∀ᵐ p ∂((volume : Measure I).prod volume).prod ((volume : Measure I).prod volume), f (p.1.1, p.2.1) = g (T p.1, U p) := by
  obtain ⟨T, hT, hTν⟩ := exists_measurePreserving_map_section_eq hf hg hU h
  have hTm := hT.measurable
  -- the law of `((a, a'), f (a, x))` is that of `((a, a'), g (T (a, a'), x))`
  have hF : Measurable fun z : (I × I) × I ↦ f (z.1.1, z.2) := by fun_prop
  have hG : Measurable fun z : (I × I) × I ↦ g (T z.1, z.2) := by fun_prop
  obtain ⟨κ₁, hκ₁, hκ₁', hκ₁c⟩ := exists_kernel_map_section hF (volume : Measure I)
  obtain ⟨κ₂, hκ₂, hκ₂', hκ₂c⟩ := exists_kernel_map_section hG (volume : Measure I)
  have hκ : κ₁ =ᵐ[(volume : Measure I).prod volume] κ₂ := by
    filter_upwards [hTν] with r hr
    rw [hκ₁', hκ₂']
    exact hr
  have hlaw := (hκ₁c ((volume : Measure I).prod volume) inferInstance).symm.trans
    ((Measure.compProd_congr hκ).trans (hκ₂c ((volume : Measure I).prod volume) inferInstance))
  have hZ : Measurable fun z : (I × I) × I ↦ (z.1, f (z.1.1, z.2)) := measurable_fst.prodMk hF
  have hW : Measurable fun z : (I × I) × I ↦ (z.1, g (T z.1, z.2)) := measurable_fst.prodMk hG
  obtain ⟨H, hH, hHlaw⟩ := exists_randomization_map_eq hZ hW (V := Prod.snd) measurable_snd hlaw
  have hWV : Measurable fun z : (I × I) × I ↦ ((z.1, g (T z.1, z.2)), z.2) := hW.prodMk measurable_snd
  let U₀ : (I × I) × I × I → I := fun p ↦ H ((p.1, f (p.1.1, p.2.1)), p.2.2)
  have hU₀ : Measurable U₀ := by fun_prop
  have hL : (((volume : Measure I).prod volume).prod ((volume : Measure I).prod volume)).map
      (fun p : (I × I) × I × I ↦ ((p.1, f (p.1.1, p.2.1)), U₀ p)) =
      (((volume : Measure I).prod volume).prod (volume : Measure I)).map fun z ↦ ((z.1, g (T z.1, z.2)), z.2) := by
    rw [← hHlaw, ← (measurePreserving_prodAssoc ((volume : Measure I).prod volume) (volume : Measure I) (volume : Measure I)).map_eq,
      Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _)]
    rfl
  have hLm : Measurable fun p : (I × I) × I × I ↦ ((p.1, f (p.1.1, p.2.1)), U₀ p) := by fun_prop
  -- `U₀` is uniform for almost all `(a, a')`
  obtain ⟨κ, hκm, hκ', hκc⟩ := exists_kernel_map_section hU₀ ((volume : Measure I).prod volume)
  have hκu : ((volume : Measure I).prod volume) ⊗ₘ κ = ((volume : Measure I).prod volume) ⊗ₘ Kernel.const _ (volume : Measure I) := by
    have hq : Measurable fun q : ((I × I) × S) × I ↦ (q.1.1, q.2) := by fun_prop
    have h1 := congrArg (Measure.map fun q : ((I × I) × S) × I ↦ (q.1.1, q.2)) hL
    rw [Measure.map_map hq hLm, Measure.map_map hq hWV] at h1
    rw [hκc _ inferInstance, Measure.compProd_const]
    exact h1.trans Measure.map_id
  have hfib : ∀ᵐ r ∂(volume : Measure I).prod volume, ((volume : Measure I).prod volume).map (fun b ↦ U₀ (r, b)) = volume := by
    filter_upwards [Kernel.ae_eq_of_compProd_eq hκu] with r hr
    rw [← hκ' r, hr, Kernel.const_apply]
  obtain ⟨U, hU', hUU₀⟩ := exists_isFiberwiseMeasurePreserving_of_ae hU₀ hfib
  refine ⟨T, U, hT, hU', ?_⟩
  have hD : MeasurableSet {q : ((I × I) × S) × I | q.1.2 = g (T q.1.1, q.2)} := measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h1 : ∀ᵐ q ∂(((volume : Measure I).prod volume).prod (volume : Measure I)).map (fun z ↦ ((z.1, g (T z.1, z.2)), z.2)),
      q.1.2 = g (T q.1.1, q.2) := (ae_map_iff hWV.aemeasurable hD).2 (ae_of_all _ fun _ ↦ rfl)
  rw [← hL, ae_map_iff hLm.aemeasurable hD] at h1
  filter_upwards [h1, Measure.quasiMeasurePreserving_fst.ae hUU₀] with p hp hp'
  rw [show U p = U₀ p from hp' p.2]
  exact hp

end Coupling

/-! ### The equivalence -/

section Equivalence

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S]

/-- [kallenberg2021], Proposition 27.4 (Hoover): for measurable `f, g : [0, 1]² → S`, where `S` is
countably separated, and independent uniform variables `α, α'`, `ξ i`, `ξ' i`, the following are
equivalent: (i) `f (α, ξ i) = g (α₁, ξ₁ i)` almost surely for some independent uniform variables
`α₁, ξ₁ 0, ξ₁ 1, …`; (ii) the sequences `f (α, ξ i)` and `g (α, ξ i)` have the same law; (iii)
`f (T α, U (α, ξ i)) = g (T' α, U' (α, ξ i))` almost surely, for some functions that preserve
Lebesgue measure in the last argument; (iv) `f (α, ξ i) = g (T (α, α'), U (α, α', ξ i, ξ' i))`
almost surely, for some functions that send `λ²` to `λ` in the last pair of arguments. -/
theorem identDistrib_exists_isFiberwiseMeasurePreserving_tfae [MeasurableSpace.CountablySeparated S] {f g : I × I → S} (hf : Measurable f)
    (hg : Measurable g)
    {α α' : Ω → I} {ξ ξ' : ℕ → Ω → I}
    (hU : IsUniformFamily (Sum.elim (fun o : Option ℕ ↦ o.elim α ξ) (fun o : Option ℕ ↦ o.elim α' ξ')) P) :
    [∃ (α₁ : Ω → I) (ξ₁ : ℕ → Ω → I), IsUniformFamily (fun o : Option ℕ ↦ o.elim α₁ ξ₁) P ∧
        ∀ i, ∀ᵐ ω ∂P, f (α ω, ξ i ω) = g (α₁ ω, ξ₁ i ω),
      IdentDistrib (fun ω i ↦ f (α ω, ξ i ω)) (fun ω i ↦ g (α ω, ξ i ω)) P P,
      ∃ (T T' : I → I) (U U' : I × I → I), MeasurePreserving T volume volume ∧ MeasurePreserving T' volume volume ∧
        IsFiberwiseMeasurePreserving U volume volume ∧ IsFiberwiseMeasurePreserving U' volume volume ∧
          ∀ i, ∀ᵐ ω ∂P, f (T (α ω), U (α ω, ξ i ω)) = g (T' (α ω), U' (α ω, ξ i ω)),
      ∃ (T : I × I → I) (U : (I × I) × I × I → I), MeasurePreserving T (volume.prod volume) volume ∧
        IsFiberwiseMeasurePreserving U (volume.prod volume) volume ∧
          ∀ i, ∀ᵐ ω ∂P, f (α ω, ξ i ω) = g (T (α ω, α' ω), U ((α ω, α' ω), ξ i ω, ξ' i ω))].TFAE := by
  have hU₁ : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ξ) P :=
    ⟨fun o ↦ hU.measurable (Sum.inl o), fun o ↦ hU.hasLaw (Sum.inl o), hU.iIndepFun.precomp Sum.inl_injective⟩
  have hαm : Measurable α := hU.measurable (Sum.inl none)
  have hα'm : Measurable α' := hU.measurable (Sum.inr none)
  have hξm : ∀ i, Measurable (ξ i) := fun i ↦ hU.measurable (Sum.inl (some i))
  have hξ'm : ∀ i, Measurable (ξ' i) := fun i ↦ hU.measurable (Sum.inr (some i))
  obtain ⟨j, hj, hjinj⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated S
  -- the law of the pairs, and of the two pairs of index `i`
  have hpairs := hasLaw_pairs_of_isUniformFamily hU
  have hpair : ∀ i, MeasurePreserving (fun ω ↦ ((α ω, α' ω), (ξ i ω, ξ' i ω))) P
      (((volume : Measure I).prod volume).prod ((volume : Measure I).prod volume)) := by
    intro i
    have h1 := (MeasurePreserving.id ((volume : Measure I).prod (volume : Measure I))).prod
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (volume : Measure I).prod (volume : Measure I)) i)
    exact ⟨by fun_prop, (h1.hasLaw.comp hpairs).map_eq⟩
  -- the law of `(α, (ξ i)_i)` and of `(α, ξ i)`
  have hseq : HasLaw (fun ω ↦ (α ω, fun i ↦ ξ i ω)) ((volume : Measure I).prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I))) P :=
    hasLaw_prodMk_of_isUniformFamily hU₁
  have hone : ∀ i, MeasurePreserving (fun ω ↦ (α ω, ξ i ω)) P ((volume : Measure I).prod volume) := by
    intro i
    have h1 := (MeasurePreserving.id (volume : Measure I)).prod
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ (volume : Measure I)) i)
    exact ⟨by fun_prop, (h1.hasLaw.comp hseq).map_eq⟩
  -- (i) implies (ii)
  have h12 : ∀ {α₁ α₂ : Ω → I} {ξ₁ ξ₂ : ℕ → Ω → I}, IsUniformFamily (fun o : Option ℕ ↦ o.elim α₁ ξ₁) P →
      IsUniformFamily (fun o : Option ℕ ↦ o.elim α₂ ξ₂) P → (∀ i, ∀ᵐ ω ∂P, f (α₁ ω, ξ₁ i ω) = g (α₂ ω, ξ₂ i ω)) →
        IdentDistrib (fun ω i ↦ f (α ω, ξ i ω)) (fun ω i ↦ g (α ω, ξ i ω)) P P := by
    intro α₁ α₂ ξ₁ ξ₂ h1 h2 hae
    have h3 := identDistrib_coding_of_isUniformFamily hf hU₁ h1
    refine h3.trans (IdentDistrib.trans (IdentDistrib.of_ae_eq h3.aemeasurable_snd ?_)
      (identDistrib_coding_of_isUniformFamily hg h2 hU₁))
    filter_upwards [ae_all_iff.2 hae] with ω hω
    exact funext hω
  tfae_have 1 → 2 := by
    rintro ⟨α₁, ξ₁, h1, hae⟩
    exact h12 hU₁ h1 hae
  tfae_have 2 → 4 := by
    intro h
    obtain ⟨T, U, hT, hU', hae⟩ := exists_isFiberwiseMeasurePreserving_ae_eq_of_identDistrib (hj.comp hf) (hj.comp hg) hU₁
      (h.comp (u := fun (x : ℕ → S) i ↦ j (x i)) (by fun_prop))
    refine ⟨T, U, hT, hU', fun i ↦ ?_⟩
    filter_upwards [(hpair i).quasiMeasurePreserving.ae hae] with ω hω
    exact hjinj hω
  tfae_have 4 → 1 := by
    rintro ⟨T, U, hT, hU', hae⟩
    exact ⟨fun ω ↦ T (α ω, α' ω), fun i ω ↦ U ((α ω, α' ω), ξ i ω, ξ' i ω),
      isUniformFamily_of_isFiberwiseMeasurePreserving hT hU' (hαm.prodMk hα'm) (fun i ↦ (hξm i).prodMk (hξ'm i)) hpairs, hae⟩
  tfae_have 4 → 3 := by
    rintro ⟨T, U, hT, hU', hae⟩
    have hUm := hU'.measurable
    have hTm := hT.measurable
    obtain ⟨φ, hφ, hφmap⟩ := Measure.exists_measurable_map_eq ((volume : Measure I).prod (volume : Measure I))
    have hφp : MeasurePreserving φ volume ((volume : Measure I).prod volume) := ⟨hφ, hφmap⟩
    have hφ₁ : MeasurePreserving (fun x ↦ (φ x).1) volume volume := measurePreserving_fst.comp hφp
    refine ⟨fun a ↦ (φ a).1, fun a ↦ T (φ a), fun p ↦ (φ p.2).1, fun p ↦ U (φ p.1, φ p.2), hφ₁, hT.comp hφp,
      ⟨by fun_prop, fun a ↦ hφ₁.map_eq⟩, ⟨by fun_prop, fun a ↦ ?_⟩, fun i ↦ ?_⟩
    · have h1 : Measurable fun b ↦ U (φ a, b) := by fun_prop
      have h2 := hU'.map_eq (φ a)
      rw [← hφmap, Measure.map_map h1 hφ] at h2
      exact h2
    · have hD : MeasurableSet {p : (I × I) × I × I | j (f (p.1.1, p.2.1)) = j (g (T p.1, U p))} :=
        measurableSet_eq_fun (by fun_prop) (by fun_prop)
      have h1 : ∀ᵐ p ∂((volume : Measure I).prod volume).prod ((volume : Measure I).prod volume),
          j (f (p.1.1, p.2.1)) = j (g (T p.1, U p)) := by
        rw [← (hpair i).map_eq, ae_map_iff (hpair i).measurable.aemeasurable hD]
        filter_upwards [hae i] with ω hω
        exact congrArg j hω
      filter_upwards [((hφp.prod hφp).comp (hone i)).quasiMeasurePreserving.ae h1] with ω hω
      exact hjinj hω
  tfae_have 3 → 2 := by
    rintro ⟨T, T', U, U', hT, hT', hUU, hUU', hae⟩
    exact h12 (isUniformFamily_of_isFiberwiseMeasurePreserving hT hUU hαm hξm hseq)
      (isUniformFamily_of_isFiberwiseMeasurePreserving hT' hUU' hαm hξm hseq) hae
  tfae_finish

end Equivalence

end Kallenberg.Internal.Exchangeability
