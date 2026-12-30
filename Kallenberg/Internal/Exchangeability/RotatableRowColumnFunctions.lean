/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.RotatableConditionalMoments
public import Kallenberg.Internal.Exchangeability.RotatableArrayMoments
public import Kallenberg.Internal.Exchangeability.DissociatedArrayCoding
public import Kallenberg.Internal.Exchangeability.GaussianSeriesConvergence
public import Kallenberg.Internal.Exchangeability.RotatableGaussianMoments
public import Kallenberg.Internal.Exchangeability.RotatableGaussianVectors
public import Kallenberg.Internal.Process.TailEvents
public import Kallenberg.Conditioning.Disintegration
public import Kallenberg.Internal.Conditioning.Disintegration
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Auxiliary results: Rotatable arrays which are functions of rows and columns

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.RotatableArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.Exchangeability

/-- `IsSeparatelyRotatable` only depends on the law of each entry. -/
private lemma isSeparatelyRotatable_of_ae_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : ℕ → ℕ → Ω → ℝ} (h : ∀ i j, X i j =ᵐ[P] Y i j) (hrot : IsSeparatelyRotatable X P) :
    IsSeparatelyRotatable Y P := by
  intro n n' k l U V
  have hA : (fun ω (t : Fin n × Fin n') =>
      ∑ a, ∑ b, (U : Matrix (Fin n) (Fin n) ℝ) t.1 a *
        (V : Matrix (Fin n') (Fin n') ℝ) t.2 b * X (k a) (l b) ω) =ᵐ[P]
      (fun ω (t : Fin n × Fin n') =>
      ∑ a, ∑ b, (U : Matrix (Fin n) (Fin n) ℝ) t.1 a *
        (V : Matrix (Fin n') (Fin n') ℝ) t.2 b * Y (k a) (l b) ω) := by
    filter_upwards [ae_all_iff.2 fun (a : Fin n) =>
      ae_all_iff.2 fun (b : Fin n') => h (k a) (l b)] with ω hω
    funext t
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hω a b]
  have hB : (fun ω (t : Fin n × Fin n') => X (k t.1) (l t.2) ω) =ᵐ[P]
      (fun ω (t : Fin n × Fin n') => Y (k t.1) (l t.2) ω) := by
    filter_upwards [ae_all_iff.2 fun (t : Fin n × Fin n') => h (k t.1) (l t.2)] with ω hω
    funext t
    exact hω t
  have hrotX := hrot n n' k l U V
  exact ((IdentDistrib.of_ae_eq hrotX.aemeasurable_fst hA).symm.trans hrotX).trans
    (IdentDistrib.of_ae_eq hrotX.aemeasurable_snd hB)

/-- A shell-measurable real array is, at `(0, 0)`, almost surely a measurable function of the other
entries. -/
private lemma exists_measurable_comp_of_isShellMeasurable {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} (hX : ∀ i j, Measurable (X i j))
    (hshell : IsShellMeasurable X P) :
    ∃ F : ({t : ℕ × ℕ // t ≠ (0, 0)} → ℝ) → ℝ, Measurable F ∧
      ∀ᵐ ω ∂P, X 0 0 ω = F (fun t : {t : ℕ × ℕ // t ≠ (0, 0)} => X t.1.1 t.1.2 ω) := by
  have hshellle : shellField (finTwoArray X) ≤ m :=
    shellField_le fun k => hX (k 0) (k 1)
  have hmeas00 : Measurable[P.completionWithin (shellField (finTwoArray X)) hshellle] (X 0 0) :=
    (isShellMeasurable_iff_measurable_completionWithin (P := P) hX).1 hshell 0 0
  obtain ⟨g, hg, hXg⟩ := (MeasureTheory.Measure.measurable_completionWithin_iff
    (shellField (finTwoArray X)) hshellle P (X 0 0)).1 hmeas00
  let others : Ω → ({t : ℕ × ℕ // t ≠ (0, 0)} → ℝ) :=
    fun ω t => X t.1.1 t.1.2 ω
  have hle : shellField (finTwoArray X) ≤ MeasurableSpace.comap others inferInstance := by
    refine (iInf_le (fun n : ℕ => ⨆ (k : Fin 2 → ℕ) (_ : ∃ i, n ≤ k i),
      MeasurableSpace.comap (finTwoArray X k) inferInstance) 1).trans ?_
    refine iSup₂_le fun k hk => ?_
    have hne : (k 0, k 1) ≠ (0, 0) := by
      rintro h
      have h0 : k 0 = 0 := congrArg Prod.fst h
      have h1 : k 1 = 0 := congrArg Prod.snd h
      rcases hk with ⟨i, hi⟩
      fin_cases i <;> simp [h0, h1] at hi
    have hfactor : finTwoArray X k =
        (fun u : ({t : ℕ × ℕ // t ≠ (0, 0)} → ℝ) => u ⟨(k 0, k 1), hne⟩) ∘ others := by
      funext ω
      simp [finTwoArray, others]
    have hmeas : Measurable[MeasurableSpace.comap others inferInstance] (finTwoArray X k) := by
      rw [hfactor]
      exact (measurable_pi_apply (X := fun _ : {t : ℕ × ℕ // t ≠ (0, 0)} => ℝ) ⟨(k 0, k 1), hne⟩).comp (comap_measurable others)
    exact hmeas.comap_le
  have hg' : Measurable[MeasurableSpace.comap others inferInstance] g :=
    hg.mono hle le_rfl
  obtain ⟨F, hF, hFg⟩ :=
    Kallenberg.Internal.Conditioning.exists_measurable_comp_of_stronglyMeasurable_comap hg'.stronglyMeasurable
  refine ⟨F, hF, ?_⟩
  filter_upwards [hXg] with ω hω
  rw [hω, hFg]
  rfl

/-- [kallenberg2021], Lemma 28.21 (Aldous): a separately rotatable array that is a measurable
function of independent uniform row and column variables has, on an extension of the probability
space, the law of a series with deterministic square-summable coefficients and independent standard
Gaussian arrays. -/
theorem exists_tendsto_sum_of_isSeparatelyRotatable_of_product {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} {f : unitInterval × unitInterval → ℝ} (hf : Measurable f)
    {ξ η : ℕ → Ω → unitInterval} (hU : IsUniformFamily (Sum.elim ξ η) P)
    (hX : ∀ i j, ∀ᵐ ω ∂P, X i j ω = f (ξ i ω, η j ω)) (hrot : IsSeparatelyRotatable X P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (c : ℕ → ℝ)
      (φ ψ : ℕ → ℕ → Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (Summable fun k ↦ c k ^ 2) ∧
        IsStandardGaussianFamily
          (Sum.elim (fun t : ℕ × ℕ ↦ φ t.1 t.2) fun t : ℕ × ℕ ↦ ψ t.1 t.2) P' ∧
          ∀ i j, ∀ᵐ ω ∂P',
            Tendsto (fun n ↦ ∑ k ∈ Finset.range n, c k * φ k i ω * ψ k j ω) atTop (𝓝 (X i j (π ω))) := by
  classical
  have hP : IsProbabilityMeasure P := hU.iIndepFun.isProbabilityMeasure
  let X' : ℕ → ℕ → Ω → ℝ := fun i j ω => f (ξ i ω, η j ω)
  have hX'm : ∀ i j, Measurable (X' i j) := fun i j =>
    hf.comp ((hU.measurable (Sum.inl i)).prodMk (hU.measurable (Sum.inr j)))
  have hXae' : ∀ i j, X i j =ᵐ[P] X' i j := hX
  have hrot' : IsSeparatelyRotatable X' P := isSeparatelyRotatable_of_ae_eq hXae' hrot
  -- Dissociation and shell measurability from the row-column coding on the space itself.
  have hrow : ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
      (f' : unitInterval × unitInterval → ℝ) (ξ' η' : ℕ → Ω' → unitInterval),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f' ∧
        IsUniformFamily (Sum.elim ξ' η') P' ∧
          ∀ i j, ∀ᵐ ω ∂P', X' i j (π ω) = f' (ξ' i ω, η' j ω) :=
    ⟨Ω, m, P, id, f, ξ, η, hP, MeasurePreserving.id P, Function.surjective_id, hf, hU,
      fun _ _ => Filter.Eventually.of_forall fun _ => rfl⟩
  obtain ⟨hdis, hshell⟩ :=
    isDissociated_and_isShellMeasurable_of_exists_extension_rowColumnCoding (X := X') hX'm hrow
  -- The `(0, 0)` entry is a measurable function of the other entries.
  obtain ⟨F, hF, hFX⟩ := exists_measurable_comp_of_isShellMeasurable (P := P) hX'm hshell
  -- A canonical space with three independent standard Gaussian arrays.
  let GIdx := (ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ))
  let Ωg := GIdx → ℝ
  let Pg : Measure Ωg := Measure.infinitePi (fun _ : GIdx => gaussianReal 0 1)
  let ξg : ℕ → ℕ → Ωg → ℝ := fun i j u => u (Sum.inl (i, j))
  let ηg : ℕ → ℕ → Ωg → ℝ := fun i j u => u (Sum.inr (Sum.inl (i, j)))
  let ζg : ℕ → ℕ → Ωg → ℝ := fun i j u => u (Sum.inr (Sum.inr (i, j)))
  have hcoord_amb : ∀ s : GIdx, Measurable (fun u : Ωg => u s) := fun s =>
    measurable_pi_apply (X := fun _ : GIdx => ℝ) s
  have hGstd : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ => ξg t.1 t.2)
        (Sum.elim (fun t : ℕ × ℕ => ηg t.1 t.2) fun t : ℕ × ℕ => ζg t.1 t.2)) Pg := by
    have hbase := isStandardGaussianFamily_stdGaussianInfinitePi GIdx
    convert hbase using 1
    funext s u
    cases s with
    | inl t => rfl
    | inr s' =>
        cases s' with
        | inl t => rfl
        | inr t => rfl
  obtain ⟨s, c, hcsum, hlaw⟩ := exists_law_const_of_isDissociated hX'm hdis hrot'
  let Y : ℕ → ℕ → Ωg → ℝ := fun i j u =>
    limUnder atTop (fun n => separateGaussianSum (fun _ : Ωg => s) (fun k _ => c k) ξg ηg ζg n i j u)
  have hYlaw : IdentDistrib (fun ω (t : ℕ × ℕ) => X' t.1 t.2 ω)
      (fun u (t : ℕ × ℕ) => Y t.1 t.2 u) P Pg := hlaw hGstd
  -- The law of the array `Y` satisfies the factorization at `(0, 0)`.
  let Yarr : Ωg → (ℕ × ℕ → ℝ) := fun u t => Y t.1 t.2 u
  let E : Set (ℕ × ℕ → ℝ) :=
    {a | a (0, 0) = F (fun t : {t : ℕ × ℕ // t ≠ (0, 0)} => a t.1)}
  have hE : MeasurableSet E := by
    refine measurableSet_eq_fun (measurable_pi_apply (X := fun _ : ℕ × ℕ => ℝ) (0, 0)) ?_
    exact hF.comp (measurable_pi_iff.2 fun t => measurable_pi_apply t.1)
  have hA_mem : ∀ᵐ ω ∂P, (fun t : ℕ × ℕ => X' t.1 t.2 ω) ∈ E := by
    filter_upwards [hFX] with ω hω
    simpa [E] using hω
  have hY_mem : ∀ᵐ u ∂Pg, Yarr u ∈ E := by
    have h := hYlaw.ae_snd (p := fun a => a ∈ E) hE
    exact h (by simpa using hA_mem)
  have hYF : ∀ᵐ u ∂Pg, Y 0 0 u =
      F (fun t : {t : ℕ × ℕ // t ≠ (0, 0)} => Y t.1.1 t.1.2 u) := by
    filter_upwards [hY_mem] with u hu
    simpa [E, Yarr] using hu
  -- Convergence of the series of the canonical Gaussian system at `(0, 0)`.
  have hsys : IsSeparateGaussianSystem (fun _ : Ωg => (0 : ℝ)) (fun k _ => c k) ξg ηg ζg Pg :=
    { measurable_noise := measurable_const
      measurable_coefficient := fun _ => measurable_const
      isStandardGaussianFamily := hGstd
      indepFun_coefficients :=
        indepFun_const_left (μ := Pg) ((0 : ℝ), fun k => c k)
          (fun u : Ωg => (fun t : ℕ × ℕ => ξg t.1 t.2 u,
            fun t : ℕ × ℕ => ηg t.1 t.2 u, fun t : ℕ × ℕ => ζg t.1 t.2 u))
      ae_summable := Filter.Eventually.of_forall fun _ => hcsum }
  have hconvZ : ∀ᵐ u ∂Pg, ∃ x : ℝ,
      Tendsto (fun n => ∑ k ∈ Finset.range n, c k * u (Sum.inl (k, 0)) *
        u (Sum.inr (Sum.inl (k, 0)))) atTop (𝓝 x) := by
    have h := exists_ae_tendsto_separateGaussianSum hsys 0 0
    filter_upwards [h] with u hu
    obtain ⟨x, hx⟩ := hu
    refine ⟨x, ?_⟩
    simpa [separateGaussianSum, ξg, ηg, ζg] using hx
  let Z : Ωg → ℝ := fun u =>
    limUnder atTop (fun n => ∑ k ∈ Finset.range n, c k * u (Sum.inl (k, 0)) *
      u (Sum.inr (Sum.inl (k, 0))))
  have hYsplit : ∀ᵐ u ∂Pg, Y 0 0 u = s * ζg 0 0 u + Z u := by
    filter_upwards [hconvZ] with u hu
    obtain ⟨x, hx⟩ := hu
    have h1 : Tendsto (fun n => ∑ k ∈ Finset.range n, c k * u (Sum.inl (k, 0)) *
        u (Sum.inr (Sum.inl (k, 0)))) atTop (𝓝 (Z u)) :=
      tendsto_nhds_limUnder ⟨x, hx⟩
    have hlim : Tendsto (fun n => s * ζg 0 0 u + ∑ k ∈ Finset.range n,
        c k * u (Sum.inl (k, 0)) * u (Sum.inr (Sum.inl (k, 0))))
        atTop (𝓝 (s * ζg 0 0 u + Z u)) :=
      h1.const_add (s * ζg 0 0 u)
    have hfun : (fun n => separateGaussianSum (fun _ : Ωg => s) (fun k _ => c k) ξg ηg ζg n 0 0 u) =
        (fun n => s * ζg 0 0 u + ∑ k ∈ Finset.range n,
          c k * u (Sum.inl (k, 0)) * u (Sum.inr (Sum.inl (k, 0)))) := by
      funext n
      simp [separateGaussianSum, ξg, ηg]
    change limUnder atTop (fun n => separateGaussianSum (fun _ : Ωg => s) (fun k _ => c k)
      ξg ηg ζg n 0 0 u) = _
    rw [hfun, Filter.Tendsto.limUnder_eq hlim]
  -- The σ-field generated by all coordinates except that of `ζ_{00}`.
  let s0 : GIdx := Sum.inr (Sum.inr (0, 0))
  let proj : Ωg → (Set.compl ({s0} : Set GIdx) → ℝ) := fun u s => u s.1
  have hcoord_𝓕 : ∀ (t : GIdx), t ≠ s0 → Measurable[MeasurableSpace.comap proj inferInstance] (fun u : Ωg => u t) := by
    intro t ht
    have hmem : t ∈ Set.compl ({s0} : Set GIdx) := by
      change t ∈ ({s0} : Set GIdx)ᶜ
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact ht
    have h1 : (fun u : Ωg => u t) =
        (fun v : (Set.compl ({s0} : Set GIdx) → ℝ) => v ⟨t, hmem⟩) ∘ proj := by
      funext u
      rfl
    rw [h1]
    exact (measurable_pi_apply (X := fun _ : Set.compl ({s0} : Set GIdx) => ℝ) ⟨t, hmem⟩).comp (comap_measurable proj)
  have hS_𝓕 : ∀ n, Measurable[MeasurableSpace.comap proj inferInstance] (fun u : Ωg =>
      ∑ k ∈ Finset.range n, c k * u (Sum.inl (k, 0)) * u (Sum.inr (Sum.inl (k, 0)))) := by
    intro n
    refine Finset.measurable_sum _ fun k _ => ?_
    have h1 : Sum.inl (k, (0 : ℕ)) ≠ s0 := by simp [s0]
    have h2 : Sum.inr (Sum.inl (k, (0 : ℕ))) ≠ s0 := by simp [s0]
    exact ((hcoord_𝓕 _ h1).const_mul (c k)).mul (hcoord_𝓕 _ h2)
  have hZ_𝓕 : Measurable[MeasurableSpace.comap proj inferInstance] Z := by
    change Measurable[MeasurableSpace.comap proj inferInstance] (fun u : Ωg => limUnder atTop
      (fun n => ∑ k ∈ Finset.range n, c k * u (Sum.inl (k, 0)) * u (Sum.inr (Sum.inl (k, 0)))))
    exact @measurable_limUnder_real Ωg (MeasurableSpace.comap proj inferInstance) _ hS_𝓕
  have hY_𝓕 : ∀ i j, (i, j) ≠ (0, 0) → Measurable[MeasurableSpace.comap proj inferInstance] (Y i j) := by
    intro i j hij
    change Measurable[MeasurableSpace.comap proj inferInstance] (fun u : Ωg => limUnder atTop (fun n =>
      separateGaussianSum (fun _ : Ωg => s) (fun k _ => c k) ξg ηg ζg n i j u))
    refine @measurable_limUnder_real Ωg (MeasurableSpace.comap proj inferInstance)
      (fun n u => separateGaussianSum (fun _ : Ωg => s) (fun k _ => c k) ξg ηg ζg n i j u) (fun n => ?_)
    have hζne : Sum.inr (Sum.inr (i, j)) ≠ s0 := by
      intro h
      exact hij (by simpa [s0] using h)
    have h1 : Measurable[MeasurableSpace.comap proj inferInstance] (fun u : Ωg => u (Sum.inr (Sum.inr (i, j)))) := hcoord_𝓕 _ hζne
    have h2 : Measurable[MeasurableSpace.comap proj inferInstance] (fun u : Ωg =>
        ∑ k ∈ Finset.range n, c k * u (Sum.inl (k, i)) * u (Sum.inr (Sum.inl (k, j)))) := by
      refine Finset.measurable_sum _ fun k _ => ?_
      have h3 : Sum.inl (k, i) ≠ s0 := by simp [s0]
      have h4 : Sum.inr (Sum.inl (k, j)) ≠ s0 := by simp [s0]
      exact ((hcoord_𝓕 _ h3).const_mul (c k)).mul (hcoord_𝓕 _ h4)
    convert (h1.const_mul s).add h2 using 1
    funext u
    simp [separateGaussianSum, ξg, ηg, ζg]
  have hYexcept_𝓕 : Measurable[MeasurableSpace.comap proj inferInstance] (fun u : Ωg =>
      (fun t : {t : ℕ × ℕ // t ≠ (0, 0)} => Y t.1.1 t.1.2 u)) := by
    refine (@measurable_pi_iff Ωg {t : ℕ × ℕ // t ≠ (0, 0)} (fun _ => ℝ)
      (MeasurableSpace.comap proj inferInstance) _ _).2 fun t => ?_
    exact hY_𝓕 t.1.1 t.1.2 t.2
  have hF_Y_𝓕 : Measurable[MeasurableSpace.comap proj inferInstance] (fun u : Ωg =>
      F (fun t : {t : ℕ × ℕ // t ≠ (0, 0)} => Y t.1.1 t.1.2 u)) :=
    hF.comp hYexcept_𝓕
  -- Independence of the coordinate `ζ_{00}` from all the other coordinates.
  have hGcoord : iIndepFun (fun (t : GIdx) (u : Ωg) => u t) Pg :=
    iIndepFun_infinitePi (X := fun _ u => u) (fun _ => measurable_id)
  have hIndep_coord : IndepFun (fun u : Ωg => u s0) proj Pg := by
    have h := hGcoord.indepFun_set {s0} {s0}ᶜ disjoint_compl_right
      (fun t => measurable_pi_apply t)
    have h' := h.comp (measurable_pi_apply (X := fun _ : ({s0} : Set GIdx) => ℝ)
      (⟨s0, Set.mem_singleton s0⟩ : ({s0} : Set GIdx))) measurable_id
    exact h'
  have hIndep_𝓕 : Indep (MeasurableSpace.comap (fun u : Ωg => u s0) inferInstance) (MeasurableSpace.comap proj inferInstance) Pg :=
    (IndepFun_iff_Indep (fun u : Ωg => u s0) proj Pg).1 hIndep_coord
  let sζ : Ωg → ℝ := fun u => s * u s0
  have hsζ_coord : Measurable[MeasurableSpace.comap (fun u : Ωg => u s0) inferInstance] sζ := by
    have h1 : sζ = (fun x : ℝ => s * x) ∘ (fun u : Ωg => u s0) := by
      funext u
      rfl
    rw [h1]
    exact (measurable_const.mul measurable_id).comp (comap_measurable _)
  let W : Ωg → ℝ := fun u =>
    F (fun t : {t : ℕ × ℕ // t ≠ (0, 0)} => Y t.1.1 t.1.2 u) - Z u
  have hW_𝓕 : Measurable[MeasurableSpace.comap proj inferInstance] W := hF_Y_𝓕.sub hZ_𝓕
  have hIndep_sζ_W : IndepFun sζ W Pg := by
    have h1 : Indep (MeasurableSpace.comap sζ inferInstance)
        (MeasurableSpace.comap W inferInstance) Pg :=
      indep_of_indep_of_le hIndep_𝓕 hsζ_coord.comap_le hW_𝓕.comap_le
    exact (IndepFun_iff_Indep sζ W Pg).2 h1
  have hW_eq : W =ᵐ[Pg] sζ := by
    filter_upwards [hYF, hYsplit] with u hu1 hu2
    have h1 : F (fun t : {t : ℕ × ℕ // t ≠ (0, 0)} => Y t.1.1 t.1.2 u) =
        s * ζg 0 0 u + Z u := hu1.symm.trans hu2
    change F (fun t : {t : ℕ × ℕ // t ≠ (0, 0)} => Y t.1.1 t.1.2 u) - Z u = s * u s0
    rw [h1, add_sub_cancel_right]
  have hIndep_sζ_sζ : IndepFun sζ sζ Pg :=
    hIndep_sζ_W.congr (EventuallyEq.refl _ _) hW_eq
  -- Hence `s = 0`.
  have hζ_law : HasLaw (ζg 0 0) (gaussianReal 0 1) Pg :=
    hGstd.hasLaw (Sum.inr (Sum.inr ((0, 0) : ℕ × ℕ)))
  have hζ_meas : Measurable (ζg 0 0) := by
    simpa using hGstd.measurable (Sum.inr (Sum.inr ((0, 0) : ℕ × ℕ)))
  have hζ_memLp : MemLp (ζg 0 0) 2 Pg := by
    have h := memLp_id_gaussianReal (p := 2) (μ := 0) (v := 1)
    rw [← hζ_law.map_eq] at h
    simpa [Function.comp_def] using MemLp.comp_of_map h hζ_law.aemeasurable
  have hsζ_memLp : MemLp sζ 2 Pg := by
    have hfun : sζ = fun u => s * ζg 0 0 u := rfl
    rw [hfun]
    exact hζ_memLp.const_mul s
  have hcov_self : cov[ζg 0 0, ζg 0 0; Pg] = 1 := by
    rw [covariance_self (μ := Pg) hζ_meas.aemeasurable]
    rw [← variance_id_map hζ_law.aemeasurable, hζ_law.map_eq, variance_id_gaussianReal]
    simp
  have hcov_zero : cov[sζ, sζ; Pg] = 0 :=
    hIndep_sζ_sζ.covariance_eq_zero hsζ_memLp hsζ_memLp
  have hcov_sq : cov[sζ, sζ; Pg] = s ^ 2 := by
    have hfun : sζ = fun u => s * ζg 0 0 u := rfl
    rw [hfun, covariance_const_mul_left, covariance_const_mul_right, hcov_self]
    ring
  have hs0 : s = 0 := by
    have hs_sq : s ^ 2 = 0 := by rw [← hcov_sq, hcov_zero]
    exact (pow_eq_zero_iff (n := 2) (by norm_num)).1 hs_sq
  -- The zero coefficient disappears, so the array is a measurable function of `(ξ, η)` only.
  let f3 : Ωg → (ℕ × ℕ → ℝ) := fun u t =>
    limUnder atTop (fun n => ∑ k ∈ Finset.range n, c k * u (Sum.inl (k, t.1)) *
      u (Sum.inr (Sum.inl (k, t.2))))
  have hf3 : Measurable f3 := by
    refine measurable_pi_iff.2 fun t => ?_
    change Measurable (fun u : Ωg => limUnder atTop (fun n =>
      ∑ k ∈ Finset.range n, c k * u (Sum.inl (k, t.1)) *
        u (Sum.inr (Sum.inl (k, t.2)))))
    exact measurable_limUnder_real (Ω := Ωg) (f := fun n u =>
      ∑ k ∈ Finset.range n, c k * u (Sum.inl (k, t.1)) *
        u (Sum.inr (Sum.inl (k, t.2)))) (fun n => by
        refine Finset.measurable_sum _ fun k _ => ?_
        exact (((hcoord_amb (Sum.inl (k, t.1))).const_mul (c k)).mul
          (hcoord_amb (Sum.inr (Sum.inl (k, t.2))))))
  have hY_eq_f3 : (fun u (t : ℕ × ℕ) => Y t.1 t.2 u) = f3 := by
    funext u t
    rcases t with ⟨i, j⟩
    simp [Y, f3, separateGaussianSum, ξg, ηg, ζg, hs0]
  have hIdent : IdentDistrib (fun ω (t : ℕ × ℕ) => X' t.1 t.2 ω) f3 P Pg := by
    have hYlaw' : IdentDistrib (fun ω (t : ℕ × ℕ) => X' t.1 t.2 ω)
        (fun u (t : ℕ × ℕ) => Y t.1 t.2 u) P Pg := hYlaw
    rw [hY_eq_f3] at hYlaw'
    exact hYlaw'
  -- Transfer the identity in law to an extension of the original space.
  have hA_meas : Measurable (fun ω (t : ℕ × ℕ) => X' t.1 t.2 ω) :=
    measurable_pi_iff.2 fun t => hX'm t.1 t.2
  obtain ⟨Ω', mΩ', P', π, η', hP', hπ, hsurj, hη'meas, hη'law, hAeq⟩ :=
    Kallenberg.Internal.Conditioning.exists_extension_eq_comp
      (P := P) (P₀ := Pg) (S := ℕ × ℕ → ℝ) (T := Ωg)
      (ξ := fun ω (t : ℕ × ℕ) => X' t.1 t.2 ω) (η := id)
      hA_meas measurable_id hf3 hIdent
  let φ : ℕ → ℕ → Ω' → ℝ := fun k i ω => η' ω (Sum.inl (k, i))
  let ψ : ℕ → ℕ → Ω' → ℝ := fun k j ω => η' ω (Sum.inr (Sum.inl (k, j)))
  let e : (ℕ × ℕ) ⊕ (ℕ × ℕ) → GIdx :=
    Sum.elim (fun t : ℕ × ℕ => Sum.inl t) (fun t : ℕ × ℕ => Sum.inr (Sum.inl t))
  have he : Function.Injective e := by
    intro a b hab
    cases a with
    | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (Sum.inl.inj hab)
        | inr b => simp [e] at hab
    | inr a =>
        cases b with
        | inl b => simp [e] at hab
        | inr b => exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj hab))
  have hStd_base : IsStandardGaussianFamily (fun (t : GIdx) (u : Ωg) => u t) Pg :=
    isStandardGaussianFamily_stdGaussianInfinitePi GIdx
  have hStdE : IsStandardGaussianFamily (fun t (u : Ωg) => u (e t)) Pg :=
    isStandardGaussianFamily_of_injective hStd_base he
  have hφψ_fun : (Sum.elim (fun t : ℕ × ℕ => φ t.1 t.2) fun t : ℕ × ℕ => ψ t.1 t.2) =
      (fun (t : (ℕ × ℕ) ⊕ (ℕ × ℕ)) (ω : Ω') => η' ω (e t)) := by
    funext t ω
    cases t with
    | inl t => simp [e, φ]
    | inr t => simp [e, ψ]
  have hEmeas : Measurable (fun u : Ωg => fun t : (ℕ × ℕ) ⊕ (ℕ × ℕ) => u (e t)) :=
    measurable_pi_iff.2 fun t => measurable_pi_apply (X := fun _ : GIdx => ℝ) (e t)
  have hHasLaw : ∀ t : (ℕ × ℕ) ⊕ (ℕ × ℕ),
      HasLaw (fun ω : Ω' => η' ω (e t)) (gaussianReal 0 1) P' := by
    intro t
    refine ⟨((measurable_pi_apply (X := fun _ : GIdx => ℝ) (e t)).comp hη'meas).aemeasurable, ?_⟩
    have hmap1 : P'.map (fun ω : Ω' => η' ω (e t)) = Pg.map (fun u : Ωg => u (e t)) := by
      have hcomp : (fun ω : Ω' => η' ω (e t)) = (fun u : Ωg => u (e t)) ∘ η' := rfl
      rw [hcomp, ← Measure.map_map (measurable_pi_apply (X := fun _ : GIdx => ℝ) (e t)) hη'meas,
        hη'law.map_eq, Measure.map_id]
    rw [hmap1]
    exact Measure.infinitePi_map_eval (fun _ : GIdx => gaussianReal 0 1) (e t)
  have hmap_fun : P'.map (fun (ω : Ω') (t : (ℕ × ℕ) ⊕ (ℕ × ℕ)) => η' ω (e t)) =
      Measure.infinitePi (fun _ : (ℕ × ℕ) ⊕ (ℕ × ℕ) => gaussianReal 0 1) := by
    have hcomp : (fun (ω : Ω') (t : (ℕ × ℕ) ⊕ (ℕ × ℕ)) => η' ω (e t)) =
        (fun u : Ωg => fun t => u (e t)) ∘ η' := rfl
    rw [hcomp, ← Measure.map_map hEmeas hη'meas, hη'law.map_eq]
    simp only [Measure.map_id]
    rw [hStdE.iIndepFun.map_fun_eq_infinitePi_map hStdE.measurable]
    congr 1
    funext t
    exact (hStdE.hasLaw t).map_eq
  have hφψ_std : IsStandardGaussianFamily
      (Sum.elim (fun t : ℕ × ℕ => φ t.1 t.2) fun t : ℕ × ℕ => ψ t.1 t.2) P' := by
    rw [hφψ_fun]
    refine ⟨fun t => (measurable_pi_apply (X := fun _ : GIdx => ℝ) (e t)).comp hη'meas, fun t => hHasLaw t, ?_⟩
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map (P := P')
      (X := fun t (ω : Ω') => η' ω (e t))
      (fun t => (measurable_pi_apply (X := fun _ : GIdx => ℝ) (e t)).comp hη'meas)).2 ?_
    rw [hmap_fun]
    congr 1
    funext t
    exact (hHasLaw t).map_eq.symm
  -- Almost sure convergence of the series to `X`.
  have hconvG : ∀ᵐ u ∂Pg, ∀ i j : ℕ,
      Tendsto (fun n => ∑ k ∈ Finset.range n, c k * u (Sum.inl (k, i)) *
        u (Sum.inr (Sum.inl (k, j)))) atTop (𝓝 (f3 u (i, j))) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    filter_upwards [exists_ae_tendsto_separateGaussianSum hsys i j] with u hu
    obtain ⟨x, hx⟩ := hu
    have hx' : Tendsto (fun n => ∑ k ∈ Finset.range n, c k * u (Sum.inl (k, i)) *
        u (Sum.inr (Sum.inl (k, j)))) atTop (𝓝 x) := by
      simpa [separateGaussianSum, ξg, ηg, ζg] using hx
    exact tendsto_nhds_limUnder ⟨x, hx'⟩
  let Econv : Set Ωg := {u | ∀ i j : ℕ,
      Tendsto (fun n => ∑ k ∈ Finset.range n, c k * u (Sum.inl (k, i)) *
        u (Sum.inr (Sum.inl (k, j)))) atTop (𝓝 (f3 u (i, j)))}
  have hEconv : MeasurableSet Econv := by
    have hset : Econv = ⋂ i : ℕ, ⋂ j : ℕ,
        {u : Ωg | Tendsto (fun n => ∑ k ∈ Finset.range n, c k * u (Sum.inl (k, i)) *
          u (Sum.inr (Sum.inl (k, j)))) atTop (𝓝 (f3 u (i, j)))} := by
      ext u
      simp [Econv]
    rw [hset]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    refine measurableSet_tendsto_fun
      (f := fun (n : ℕ) (u : Ωg) => ∑ k ∈ Finset.range n, c k * u (Sum.inl (k, i)) *
        u (Sum.inr (Sum.inl (k, j))))
      (g := fun u : Ωg => f3 u (i, j)) ?_ ?_
    · intro n
      refine Finset.measurable_sum _ fun k _ => ?_
      exact (((hcoord_amb (Sum.inl (k, i))).const_mul (c k)).mul
        (hcoord_amb (Sum.inr (Sum.inl (k, j)))))
    · exact ((measurable_pi_apply (X := fun _ : ℕ × ℕ => ℝ) (i, j)).comp hf3)
  have hconv_η' : ∀ᵐ ω ∂P', ∀ i j : ℕ,
      Tendsto (fun n => ∑ k ∈ Finset.range n, c k * η' ω (Sum.inl (k, i)) *
        η' ω (Sum.inr (Sum.inl (k, j)))) atTop (𝓝 (f3 (η' ω) (i, j))) := by
    simpa [Econv] using hη'law.symm.ae_snd hEconv hconvG
  have hconvP' : ∀ i j : ℕ, ∀ᵐ ω ∂P',
      Tendsto (fun n => ∑ k ∈ Finset.range n, c k * φ k i ω * ψ k j ω) atTop
        (𝓝 (X i j (π ω))) := by
    intro i j
    filter_upwards [hAeq, hconv_η',
      hπ.quasiMeasurePreserving.ae (ae_all_iff.2 fun t : ℕ × ℕ => hX t.1 t.2)] with ω hAω hconvω hXω
    have hlim : f3 (η' ω) (i, j) = X i j (π ω) := by
      have h1 : f3 (η' ω) (i, j) = X' i j (π ω) := (congrFun hAω (i, j)).symm
      have h2 : X' i j (π ω) = X i j (π ω) := (hXω (i, j)).symm
      exact h1.trans h2
    simpa [φ, ψ, hlim] using hconvω i j
  exact ⟨Ω', mΩ', P', π, c, φ, ψ, hP', hπ, hsurj, hcsum, hφψ_std, hconvP'⟩

end Kallenberg.Internal.Exchangeability
