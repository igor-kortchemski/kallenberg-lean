/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.StrongMarkovProperty
public import Kallenberg.Internal.PotentialTheory.PotentialAlongPath
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Feller.HilleYosida
public import Kallenberg.Feller.Core
public import Kallenberg.Feller.Generator
public import Kallenberg.Internal.Feller.DynkinFormula
public import Kallenberg.Internal.Feller.PathMeasurability
public import Kallenberg.LocalTime.ExcessiveFunctions

/-! # Auxiliary results: The Feynman-Kac operators form a Feller semigroup with generator A - v

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.FeynmanKac`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.PotentialTheory

/-! ### Bounded perturbation of the generator -/

section Perturbation

variable {S : Type*} [TopologicalSpace S]

/-- The multiplication by a bounded, continuous function is a bounded operator on `C₀(S)`. -/
theorem exists_mul_continuousLinearMap {v : S → ℝ} (hv : Continuous v) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |v x| ≤ C) :
    ∃ M : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), (∀ f x, M f x = v x * f x) ∧ ‖M‖ ≤ C := by
  let m : C₀(S, ℝ) → C₀(S, ℝ) := fun f ↦
    { toFun := fun x ↦ v x * f x
      continuous_toFun := hv.mul f.continuous
      zero_at_infty' := by
        have h0 : Tendsto (fun x ↦ C * |f x|) (cocompact S) (𝓝 0) := by
          simpa using (f.zero_at_infty'.abs).const_mul C
        refine squeeze_zero_norm (fun x ↦ ?_) h0
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hC x) (abs_nonneg _) }
  have hm : ∀ f x, m f x = v x * f x := fun f x ↦ rfl
  let L : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ) :=
    { toFun := m
      map_add' := fun f g ↦ by
        ext x
        simp only [hm, ZeroAtInftyContinuousMap.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        ext x
        simp only [hm, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hb : ∀ f, ‖L f‖ ≤ C * ‖f‖ := fun f ↦ by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hC0 (norm_nonneg _))).2 fun x ↦ ?_
    change ‖v x * f x‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hC x) (Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty f x) (abs_nonneg _) hC0
  exact ⟨L.mkContinuous C hb, fun f x ↦ rfl, L.mkContinuous_norm_le hC0 hb⟩

private lemma closure_eq_of_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ.[ℝ] E} (hA : A.IsClosed) :
    A.closure = A := by
  refine LinearPMap.eq_of_eq_graph ?_
  rw [← hA.isClosable.graph_closure_eq_closure_graph]
  exact hA.submodule_topologicalClosure_eq

variable [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

/-- Step for [kallenberg2021], Theorem 34.1: let `A` be the generator of a Feller semigroup, and `M`
the multiplication by a bounded function `v ≥ 0`. Then `A - M`, with the domain of `A`, is the
generator of a Feller semigroup. -/
theorem exists_isFellerSemigroup_generator_eq_neg_vadd (hT : IsFellerSemigroup T) {v : S → ℝ} (hv0 : ∀ x, 0 ≤ v x)
    {M : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hM : ∀ f x, M f x = v x * f x) :
    ∃ T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), IsFellerSemigroup T' ∧
      semigroupGenerator T' = (-(M : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ))) +ᵥ semigroupGenerator T := by
  set A := semigroupGenerator T with hAdef
  set B : C₀(S, ℝ) →ₗ.[ℝ] C₀(S, ℝ) := (-(M : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ))) +ᵥ A with hBdef
  have hAcl : A.IsClosed := isClosed_semigroupGenerator hT
  have hBapply : ∀ f : A.domain, B f = -M (f : C₀(S, ℝ)) + A f := fun f ↦ rfl
  obtain ⟨hdense, -, hmax⟩ := (isClosable_and_closure_eq_generator_iff A).1
    ⟨hAcl.isClosable, T, hT, (closure_eq_of_isClosed hAcl).symm⟩
  have hBcl : B.IsClosed := by
    have h1 : (B.graph : Set (C₀(S, ℝ) × C₀(S, ℝ))) = (fun p ↦ (p.1, p.2 + M p.1)) ⁻¹' (A.graph : Set (C₀(S, ℝ) × C₀(S, ℝ))) := by
      ext p
      simp only [SetLike.mem_coe, Set.mem_preimage, LinearPMap.mem_graph_iff]
      constructor
      · rintro ⟨y, hy1, hy2⟩
        refine ⟨y, hy1, ?_⟩
        rw [← hy2, ← hy1]
        exact (by rw [hBapply y]; abel)
      · rintro ⟨y, hy1, hy2⟩
        refine ⟨y, hy1, ?_⟩
        rw [← hy1] at hy2
        refine (hBapply y).trans ?_
        rw [hy2]
        abel
    change _root_.IsClosed (B.graph : Set (C₀(S, ℝ) × C₀(S, ℝ)))
    rw [h1]
    exact hAcl.preimage (continuous_fst.prodMk (continuous_snd.add (M.continuous.comp continuous_fst)))
  have hrange : ∃ lam₀ : ℝ, 0 < lam₀ ∧ Dense (Set.range fun f : B.domain ↦ lam₀ • (f : C₀(S, ℝ)) - B f) := by
    set lam : ℝ := ‖M‖ + 1 with hlam
    have hlam0 : 0 < lam := by positivity
    refine ⟨lam, hlam0, ?_⟩
    set R := fellerResolvent T lam with hR
    have hRn : ‖R‖ ≤ lam⁻¹ := by
      have h := ((smul_fellerResolvent_injective_contraction_tendsto hT).1 lam hlam0).2.1
      rw [norm_smul, Real.norm_of_nonneg hlam0.le] at h
      rwa [← one_div, le_div_iff₀' hlam0]
    have hlt : ‖-(M ∘L R)‖ < 1 := by
      rw [norm_neg]
      calc ‖M ∘L R‖ ≤ ‖M‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖M‖ * lam⁻¹ := by gcongr
        _ < 1 := by
          rw [← div_eq_mul_inv, div_lt_one hlam0]
          exact lt_add_one _
    obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one hlt
    have hsurj : ∀ g : C₀(S, ℝ), ∃ h : C₀(S, ℝ), h + M (R h) = g := fun g ↦ by
      refine ⟨(↑u⁻¹ : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) g, ?_⟩
      have h1 : (u : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) ((↑u⁻¹ : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) g) = g := by
        rw [← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
      rw [hu] at h1
      simpa using h1
    have hdom := ((existsUnique_operator_inverse_resolvent hT).2 lam hlam0)
    refine Function.Surjective.denseRange fun g ↦ ?_
    obtain ⟨h, hh⟩ := hsurj g
    have hmem : R h ∈ A.domain := by
      have : R h ∈ (A.domain : Set C₀(S, ℝ)) := by
        rw [hdom.1]
        exact ⟨h, rfl⟩
      exact this
    have h2 : lam • R h - A ⟨R h, hmem⟩ = h := (hdom.2 ⟨R h, hmem⟩ h).1 rfl
    refine ⟨⟨R h, hmem⟩, ?_⟩
    change lam • R h - (-M (R h) + A ⟨R h, hmem⟩) = g
    rw [← hh]
    nth_rw 4 [← h2]
    abel
  have hmaxB : B.PositiveMaximumPrinciple := fun f x h0 hx ↦ by
    have h1 := hmax f x h0 hx
    have h2 : B f x = -(v x * (f : C₀(S, ℝ)) x) + A f x := by
      rw [← hM]
      rfl
    rw [h2]
    have := mul_nonneg (hv0 x) h0
    linarith
  obtain ⟨-, T', hT', hgen⟩ := (isClosable_and_closure_eq_generator_iff B).2 ⟨hdense, hrange, hmaxB⟩
  exact ⟨T', hT', hgen.trans (closure_eq_of_isClosed hBcl)⟩

end Perturbation

/-! ### The Duhamel equation -/

section Duhamel

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  {T T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}

private lemma continuous_duhamel_integrand (hT : IsFellerSemigroup T) (hT' : IsFellerSemigroup T') (M : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (t : ℝ≥0) (f : C₀(S, ℝ)) : Continuous fun s : ℝ ↦ T' s.toNNReal (M (T ((t : ℝ) - s).toNNReal f)) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  have h1 : Continuous fun s : ℝ ↦ M (T ((t : ℝ) - s).toNNReal f) :=
    M.continuous.comp (((continuous_and_sub_eq_integral hT).1 f).comp
      (continuous_real_toNNReal.comp (continuous_const.sub continuous_id)))
  exact Kallenberg.Internal.Feller.tendsto_apply_of_tendsto hT' (continuous_real_toNNReal.tendsto s₀) (h1.tendsto s₀)

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
private lemma norm_duhamel_integrand_le (hT : IsFellerSemigroup T) (hT' : IsFellerSemigroup T') (M : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (r s : ℝ≥0) (f : C₀(S, ℝ)) : ‖T' s (M (T r f))‖ ≤ ‖M‖ * ‖f‖ :=
  (Kallenberg.Internal.Feller.norm_apply_le_of_norm_le_one (hT'.norm_le_one s) _).trans
    ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (Kallenberg.Internal.Feller.norm_apply_le_of_norm_le_one (hT.norm_le_one r) f) (norm_nonneg M)))

/-- Step for [kallenberg2021], Theorem 34.1, the Duhamel equation: if the generator of `T'` is that
of `T` minus the bounded operator `M`, then `T_t f - T'_t f = ∫_0^t T'_s M T_{t-s} f ds`, for all
`f ∈ C₀(S)`. -/
theorem sub_eq_integral_of_generator_eq_neg_vadd (hT : IsFellerSemigroup T) (hT' : IsFellerSemigroup T') {M : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hgen : semigroupGenerator T' = (-(M : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ))) +ᵥ semigroupGenerator T) (t : ℝ≥0) (f : C₀(S, ℝ)) :
    T t f - T' t f = ∫ s in 0..(t : ℝ), T' s.toNNReal (M (T ((t : ℝ) - s).toNNReal f)) := by
  have hdom : (semigroupGenerator T').domain = (semigroupGenerator T).domain := by
    rw [hgen]
    rfl
  have happ : ∀ (g : C₀(S, ℝ)) (h : g ∈ (semigroupGenerator T).domain) (h' : g ∈ (semigroupGenerator T').domain),
      semigroupGenerator T' ⟨g, h'⟩ = -M g + semigroupGenerator T ⟨g, h⟩ := fun g h h' ↦
    (LinearPMap.ext_iff.1 hgen).2 (x := g) (hf := h') (hg := h)
  have hcore : ∀ f ∈ (semigroupGenerator T).domain,
      T t f - T' t f = ∫ s in 0..(t : ℝ), T' s.toNNReal (M (T ((t : ℝ) - s).toNNReal f)) := by
    intro f hf
    have hmem : ∀ s : ℝ≥0, T s f ∈ (semigroupGenerator T).domain := fun s ↦ (semigroupGenerator_comm hT s ⟨f, hf⟩).choose
    have hmem' : ∀ s : ℝ≥0, s ≤ t → T s f ∈ (semigroupGenerator T').domain := fun s _ ↦ by
      rw [hdom]
      exact hmem s
    obtain ⟨hφc, hφ0, hφt, hφd⟩ := Kallenberg.Internal.Feller.hasDerivWithinAt_interpolation hT hT' ⟨f, hf⟩ t hmem'
    dsimp only at hφ0 hφt hφd hφc
    have hψc : Continuous fun s : ℝ ↦ T' ((t : ℝ) - s).toNNReal (M (T s.toNNReal f)) := by
      have hc : Continuous fun s : ℝ ↦ (t : ℝ) - s := by fun_prop
      refine ((continuous_duhamel_integrand hT hT' M t f).comp hc).congr fun s ↦ ?_
      simp only [Function.comp_apply, sub_sub_cancel]
    have hd : ∀ s ∈ Set.Ioo (min (0 : ℝ) t) (max (0 : ℝ) t), HasDerivWithinAt (fun x : ℝ ↦ T' ((t : ℝ) - x).toNNReal (T x.toNNReal f))
        (T' ((t : ℝ) - s).toNNReal (M (T s.toNNReal f))) (Set.Ioi s) s := by
      intro s hs
      rw [min_eq_left t.coe_nonneg, max_eq_right t.coe_nonneg] at hs
      have h := (hφd s ⟨hs.1.le, hs.2⟩).mono Set.Ioi_subset_Ici_self
      rw [happ _ (hmem s.toNNReal)] at h
      convert h using 2
      abel
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right hφc.continuousOn hd (hψc.intervalIntegrable 0 t)
    rw [hφ0, hφt] at h
    rw [← h]
    have h2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := (t : ℝ))
      (fun s : ℝ ↦ T' s.toNNReal (M (T ((t : ℝ) - s).toNNReal f))) (t : ℝ)
    simpa only [sub_sub_cancel, sub_self, sub_zero] using h2
  have hrhs : Continuous fun f : C₀(S, ℝ) ↦ ∫ s in 0..(t : ℝ), T' s.toNNReal (M (T ((t : ℝ) - s).toNNReal f)) := by
    rw [continuous_iff_continuousAt]
    intro f₀
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ ‖M‖ * (‖f₀‖ + 1))
      (Eventually.of_forall fun f ↦ (continuous_duhamel_integrand hT hT' M t f).aestronglyMeasurable) ?_
      intervalIntegrable_const (ae_of_all _ fun s _ ↦ ?_)
    · have h : ∀ᶠ f in 𝓝 f₀, ‖f‖ < ‖f₀‖ + 1 := continuous_norm.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
      filter_upwards [h] with f hf
      exact ae_of_all _ fun s _ ↦ (norm_duhamel_integrand_le hT hT' M _ _ f).trans (by gcongr)
    · exact ((T' _).continuous.comp (M.continuous.comp (T _).continuous)).continuousAt
  exact congrFun (Continuous.ext_on (Kallenberg.Internal.Feller.dense_domain_semigroupGenerator hT)
    ((T t).continuous.sub (T' t).continuous) hrhs hcore) f

/-- The Duhamel equation at a point `x` of `S`. -/
private lemma apply_sub_eq_integral (hT : IsFellerSemigroup T) (hT' : IsFellerSemigroup T') {M : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hgen : semigroupGenerator T' = (-(M : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ))) +ᵥ semigroupGenerator T) (t : ℝ≥0) (f : C₀(S, ℝ)) (x : S) :
    T t f x - T' t f x = ∫ s in 0..(t : ℝ), T' s.toNNReal (M (T ((t : ℝ) - s).toNNReal f)) x := by
  have h := congrArg (Kallenberg.Internal.Feller.evalOnePointCLM (x : OnePoint S)) (sub_eq_integral_of_generator_eq_neg_vadd hT hT' hgen t f)
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _
    ((continuous_duhamel_integrand hT hT' M t f).intervalIntegrable 0 t)] at h
  exact h

end Duhamel

/-! ### The exponential of the integral of the potential -/

section Potential

variable {S : Type*} [TopologicalSpace S]

variable [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

variable [LocallyCompactSpace S] [SecondCountableTopology S]

omit [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- `1 - e^{-V_t} = ∫_0^t v(X_s) e^{-V_s} ds`, for `V_t = ∫_0^t v(X_u) du`. -/
theorem one_sub_exp_eq_integral {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x) (hvb : ∃ C, ∀ x, v x ≤ C) (t : ℝ≥0)
    (ω : FellerPath S) :
    1 - Real.exp (-∫ u in Set.Iic t, (ω.1 u).elim 0 v ∂lebesgueNNReal) =
      ∫ s in 0..(t : ℝ), (ω.1 s.toNNReal).elim 0 v * Real.exp (-∫ u in Set.Iic s.toNNReal, (ω.1 u).elim 0 v ∂lebesgueNNReal) := by
  have hcV := continuous_setIntegral_elim hv hv0 hvb ω
  obtain ⟨C, hC⟩ := hvb
  set y : ℝ≥0 → ℝ := fun s ↦ (ω.1 s).elim 0 v with hy
  set V : ℝ≥0 → ℝ := fun t ↦ ∫ u in Set.Iic t, y u ∂lebesgueNNReal with hV
  have hym : Measurable y := measurable_elim_path hv ω
  have hyr : IsRightContinuous y := isRightContinuous_elim_path hv ω
  have hyb : ∀ s, |y s| ≤ max C 0 := fun s ↦ abs_onePointElim_le hv0 (le_max_right C 0) (fun x ↦ (hC x).trans (le_max_left _ _)) _
  have hym' : Measurable fun r : ℝ ↦ y r.toNNReal := hym.comp measurable_real_toNNReal
  have hyi : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ ↦ y r.toNNReal) volume a b := fun a b ↦
    (intervalIntegrable_const (c := max C 0)).mono_fun' hym'.aestronglyMeasurable (ae_of_all _ fun r ↦ hyb r.toNNReal)
  have hVi : ∀ r : ℝ≥0, V r = ∫ u in 0..(r : ℝ), y u.toNNReal := fun r ↦ by
    rw [hV]
    dsimp only
    rw [← integral_indicator measurableSet_Iic]
    simpa only [Real.toNNReal_coe] using Kallenberg.Internal.Feller.integral_indicator_Iic_lebesgueNNReal (fun r : ℝ ↦ y r.toNNReal) r
  have hcE : Continuous fun s : ℝ ↦ -Real.exp (-V s.toNNReal) :=
    (Real.continuous_exp.comp (hcV.comp continuous_real_toNNReal).neg).neg
  have hd : ∀ s ∈ Set.Ioo (min (0 : ℝ) t) (max (0 : ℝ) t),
      HasDerivWithinAt (fun s : ℝ ↦ -Real.exp (-V s.toNNReal)) (y s.toNNReal * Real.exp (-V s.toNNReal)) (Set.Ioi s) s := by
    intro s hs
    rw [min_eq_left t.coe_nonneg, max_eq_right t.coe_nonneg] at hs
    have hyc : ContinuousWithinAt (fun r : ℝ ↦ y r.toNNReal) (Set.Ioi s) s := by
      refine ContinuousWithinAt.comp (t := Set.Ioi s.toNNReal) (hyr s.toNNReal) continuous_real_toNNReal.continuousWithinAt fun r hr ↦ ?_
      exact (Real.toNNReal_lt_toNNReal_iff (hs.1.trans hr)).2 hr
    have h1 : HasDerivWithinAt (fun r : ℝ ↦ ∫ u in 0..r, y u.toNNReal) (y s.toNNReal) (Set.Ici s) s :=
      intervalIntegral.integral_hasDerivWithinAt_right (hyi 0 s) (t := Set.Ioi s)
        hym'.stronglyMeasurable.stronglyMeasurableAtFilter hyc
    have h2 : HasDerivWithinAt (fun r : ℝ ↦ V r.toNNReal) (y s.toNNReal) (Set.Ioi s) s := by
      refine (h1.mono Set.Ioi_subset_Ici_self).congr (fun r hr ↦ ?_) ?_
      · rw [hVi, Real.coe_toNNReal _ (hs.1.trans hr).le]
      · rw [hVi, Real.coe_toNNReal _ hs.1.le]
    convert h2.neg.exp.neg using 1
    simp only [Pi.neg_apply]
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ y s.toNNReal * Real.exp (-V s.toNNReal)) volume 0 t :=
    (hyi 0 t).mul_continuousOn (Real.continuous_exp.comp (hcV.comp continuous_real_toNNReal).neg).continuousOn
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcE.continuousOn hd hint
  have hV0 : V 0 = 0 := by simpa using hVi 0
  rw [h, Real.toNNReal_coe, Real.toNNReal_zero, hV0]
  simp only [neg_zero, Real.exp_zero]
  ring

end Potential

/-! ### The Feynman-Kac operators -/

section FeynmanKac

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)}

/-- The Markov property at the fixed time `s`, in integrated form:
`E_x (Z ξ ∘ θ_s) = E_x (Z E_{X_s} ξ)`, for a bounded `Z`, measurable for `𝓕_s`, and a bounded,
measurable `ξ`. -/
theorem integral_mul_comp_shift (hQ : IsFellerFamily T Q) (x : OnePoint S) (s : ℝ≥0) {Z ξ : FellerPath S → ℝ}
    (hZ : Measurable[fellerFiltration S s] Z) (hZb : ∃ C, ∀ ω, |Z ω| ≤ C) (hξ : Measurable ξ) (hξb : ∃ C, ∀ ω, |ξ ω| ≤ C) :
    ∫ ω, Z ω * ξ (ω.shift s) ∂Q x = ∫ ω, Z ω * ∫ η, ξ η ∂Q (ω.1 s) ∂Q x := by
  have hMK := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have hP : IsProbabilityMeasure (Q x) := hMK.isProbabilityMeasure x
  obtain ⟨hτ, hamb⟩ := Kallenberg.ambientSpace_const (fellerFiltration S) s
  have hm := (fellerFiltration S).le s
  have hξs : Measurable fun ω : FellerPath S ↦ ξ (ω.shift s) :=
    hξ.comp (Kallenberg.Internal.Feller.measurable_fellerPath_shift_comp measurable_const)
  obtain ⟨A, hA⟩ := hZb
  obtain ⟨B, hB⟩ := hξb
  have hξi : Integrable (fun ω : FellerPath S ↦ ξ (ω.shift s)) (Q x) :=
    Integrable.of_bound hξs.aestronglyMeasurable B (ae_of_all _ fun ω ↦ hB _)
  have h1 := Kallenberg.Internal.Feller.condExp_comp_fellerShift_ae_eq hQ (Measure.dirac x) hτ (σ := fun _ ↦ s) (fun _ _ ↦ rfl) hξ ⟨B, hB⟩
  rw [Measure.dirac_bind Q.measurable, hamb] at h1
  have hset : ({ω : FellerPath S | (s : WithTop ℝ≥0) ≠ ⊤}.indicator fun ω ↦ ξ (ω.shift s)) = fun ω ↦ ξ (ω.shift s) := by
    funext ω
    exact Set.indicator_of_mem (show ω ∈ {ω : FellerPath S | (s : WithTop ℝ≥0) ≠ ⊤} from WithTop.coe_ne_top) _
  rw [hset] at h1
  have h2 := condExp_stronglyMeasurable_mul_of_bound hm (μ := Q x) hZ.stronglyMeasurable hξi A (ae_of_all _ hA)
  calc ∫ ω, Z ω * ξ (ω.shift s) ∂Q x = ∫ ω, ((Q x)[Z * (fun ω ↦ ξ (ω.shift s)) | fellerFiltration S s]) ω ∂Q x := (integral_condExp hm).symm
    _ = _ := by
      refine integral_congr_ae ?_
      filter_upwards [h1, h2] with ω hω1 hω2
      rw [hω2, Pi.mul_apply, hω1 WithTop.coe_ne_top]

private lemma integral_toOnePoint_eval (hQ : IsFellerFamily T Q) (r : ℝ≥0) (f : C₀(S, ℝ)) (y : OnePoint S) :
    ∫ ω, f.toOnePoint (ω.1 r) ∂Q y = (T r f).toOnePoint y := by
  obtain ⟨μ, hμ, -⟩ := hQ.exists_kernels
  rw [Kallenberg.Internal.Feller.toOnePoint_apply_eq_integral hμ, ← Kallenberg.Internal.Feller.map_eval_eq_kernel hQ hμ y r]
  exact (integral_map (Kallenberg.Internal.Feller.measurable_fellerPath_eval r).aemeasurable
    f.toOnePoint.continuous.measurable.aestronglyMeasurable).symm

omit [SecondCountableTopology S] [BorelSpace (OnePoint S)] in
/-- The restriction to `{t < ζ}` in `feynmanKacTransition` plays no role for a function which
vanishes at `∞`. -/
theorem feynmanKacTransition_eq_integral (Q : Kernel (OnePoint S) (FellerPath S)) (v f : S → ℝ) (t : ℝ≥0) (x : OnePoint S) :
    feynmanKacTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) (fun y ↦ y.elim 0 v) t (fun y ↦ y.elim 0 f) x =
      ∫ ω, Real.exp (-∫ s in Set.Iic t, (ω.1 s).elim 0 v ∂lebesgueNNReal) * (ω.1 t).elim 0 f ∂Q x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω ↦ ?_
  have hinf : ω.1 t = OnePoint.infty := (Kallenberg.eq_infty_iff_terminalTime_le ω t).1.2 (not_lt.mp hω)
  dsimp only
  rw [hinf]
  exact mul_zero _

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
private lemma exp_neg_mem {v : S → ℝ} (hv0 : ∀ x, 0 ≤ v x) (t : ℝ≥0) (ω : FellerPath S) :
    |Real.exp (-∫ s in Set.Iic t, (ω.1 s).elim 0 v ∂lebesgueNNReal)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff, neg_nonpos]
  exact setIntegral_elim_nonneg hv0 t ω

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
private lemma measurable_exp_neg {v : S → ℝ} (hv : Continuous v) (t : ℝ≥0) :
    Measurable[fellerFiltration S t] fun ω : FellerPath S ↦ Real.exp (-∫ s in Set.Iic t, (ω.1 s).elim 0 v ∂lebesgueNNReal) :=
  Real.measurable_exp.comp (adapted_setIntegral_elim hv t).neg

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- The product `e^{-V_t} f(X_t)` is measurable, and bounded by `‖f‖`. -/
private lemma measurable_and_abs_le {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x) (t : ℝ≥0) (f : C₀(S, ℝ)) :
    (Measurable fun ω : FellerPath S ↦ Real.exp (-∫ s in Set.Iic t, (ω.1 s).elim 0 v ∂lebesgueNNReal) * f.toOnePoint (ω.1 t)) ∧
      ∀ ω : FellerPath S, |Real.exp (-∫ s in Set.Iic t, (ω.1 s).elim 0 v ∂lebesgueNNReal) * f.toOnePoint (ω.1 t)| ≤ ‖f‖ := by
  refine ⟨((measurable_exp_neg hv t).mono ((fellerFiltration S).le t) le_rfl).mul
    (f.toOnePoint.continuous.measurable.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval t)), fun ω ↦ ?_⟩
  rw [abs_mul]
  exact (mul_le_mul (exp_neg_mem hv0 t ω) (Kallenberg.Internal.Feller.abs_toOnePoint_le f _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- The function `K_t f(x) = E_x (e^{-V_t} f(X_t))`, for `f ∈ C₀(S)`. -/
private noncomputable def fkIntegral (Q : Kernel (OnePoint S) (FellerPath S)) (v : S → ℝ) (t : ℝ≥0) (f : C₀(S, ℝ)) (x : OnePoint S) : ℝ :=
  ∫ ω, Real.exp (-∫ s in Set.Iic t, (ω.1 s).elim 0 v ∂lebesgueNNReal) * f.toOnePoint (ω.1 t) ∂Q x

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
private lemma abs_fkIntegral_le (hQ : IsFellerFamily T Q) {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x) (t : ℝ≥0) (f : C₀(S, ℝ))
    (x : OnePoint S) : |fkIntegral Q v t f x| ≤ ‖f‖ := by
  have hP : IsProbabilityMeasure (Q x) := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1.isProbabilityMeasure x
  have h := norm_integral_le_of_norm_le_const (μ := Q x)
    (f := fun ω : FellerPath S ↦ Real.exp (-∫ s in Set.Iic t, (ω.1 s).elim 0 v ∂lebesgueNNReal) * f.toOnePoint (ω.1 t)) (C := ‖f‖)
    (ae_of_all _ (measurable_and_abs_le hv hv0 t f).2)
  rwa [probReal_univ, mul_one] at h

/-- The Markov property at time `s` for the integrand of the Duhamel equation. -/
private lemma integral_mul_exp_mul_eval_eq (hQ : IsFellerFamily T Q) {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    (hvb : ∃ C, ∀ x, v x ≤ C) {M : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hM : ∀ f x, M f x = v x * f x) (s r : ℝ≥0) (f : C₀(S, ℝ)) (x : OnePoint S) :
    ∫ ω, (ω.1 s).elim 0 v * Real.exp (-∫ u in Set.Iic s, (ω.1 u).elim 0 v ∂lebesgueNNReal) * f.toOnePoint (ω.1 (r + s)) ∂Q x =
      fkIntegral Q v s (M (T r f)) x := by
  obtain ⟨C, hC⟩ := hvb
  have h := integral_mul_comp_shift hQ x s
    (Z := fun ω : FellerPath S ↦ (ω.1 s).elim 0 v * Real.exp (-∫ u in Set.Iic s, (ω.1 u).elim 0 v ∂lebesgueNNReal))
    (ξ := fun ω ↦ f.toOnePoint (ω.1 r))
    (((measurable_onePointElim hv).comp (Kallenberg.Internal.Feller.adapted_eval s)).mul (measurable_exp_neg hv s))
    ⟨max C 0 * 1, fun ω ↦ by
      rw [abs_mul]
      exact mul_le_mul (abs_onePointElim_le hv0 (le_max_right C 0) (fun x ↦ (hC x).trans (le_max_left _ _)) _) (exp_neg_mem hv0 s ω)
        (abs_nonneg _) (le_max_right _ _)⟩
    (f.toOnePoint.continuous.measurable.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval r))
    ⟨‖f‖, fun ω ↦ Kallenberg.Internal.Feller.abs_toOnePoint_le f _⟩
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)) (h.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)))
  · simp only [Kallenberg.Internal.Feller.fellerShift_apply]
  · dsimp only
    rw [integral_toOnePoint_eval hQ]
    have h2 : ∀ y : OnePoint S, (M (T r f)).toOnePoint y = y.elim 0 v * (T r f).toOnePoint y := fun y ↦ by
      induction y using OnePoint.rec with
      | infty => exact (zero_mul _).symm
      | coe z => exact hM _ z
    rw [h2]
    ring

/-- The Duhamel equation for the Feynman-Kac operators:
`T_t f(x) - K_t f(x) = ∫_0^t K_s (v T_{t-s} f)(x) ds`, and the integral exists. -/
private lemma sub_fkIntegral_eq_integral (hQ : IsFellerFamily T Q) {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    (hvb : ∃ C, ∀ x, v x ≤ C) {M : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hM : ∀ f x, M f x = v x * f x) (t : ℝ≥0) (f : C₀(S, ℝ)) (x : OnePoint S) :
    IntervalIntegrable (fun s : ℝ ↦ fkIntegral Q v s.toNNReal (M (T ((t : ℝ) - s).toNNReal f)) x) volume 0 t ∧
      (T t f).toOnePoint x - fkIntegral Q v t f x =
        ∫ s in 0..(t : ℝ), fkIntegral Q v s.toNNReal (M (T ((t : ℝ) - s).toNNReal f)) x := by
  have hP : IsProbabilityMeasure (Q x) := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1.isProbabilityMeasure x
  have hvb' := hvb
  obtain ⟨C, hC⟩ := hvb'
  let V : ℝ≥0 → FellerPath S → ℝ := fun t ω ↦ ∫ u in Set.Iic t, (ω.1 u).elim 0 v ∂lebesgueNNReal
  let Φ : ℝ → FellerPath S → ℝ := fun s ω ↦ (ω.1 s.toNNReal).elim 0 v * Real.exp (-V s.toNNReal ω) * f.toOnePoint (ω.1 t)
  have hVm : Measurable fun p : ℝ≥0 × FellerPath S ↦ V p.1 p.2 :=
    Kallenberg.Internal.Feller.measurable_uncurry_of_isRightContinuous (Y := V) (fun t ↦ measurable_setIntegral_elim hv t)
      fun ω s ↦ (continuous_setIntegral_elim hv hv0 hvb ω).continuousWithinAt
  have hp : Measurable fun p : ℝ × FellerPath S ↦ (p.1.toNNReal, p.2) := measurable_fst.real_toNNReal.prodMk measurable_snd
  have hΦm : Measurable (Function.uncurry Φ) :=
    (((measurable_onePointElim hv).comp (Kallenberg.Internal.Feller.measurable_eval_and_fellerShift.1.comp hp)).mul
      (Real.measurable_exp.comp (hVm.comp hp).neg)).mul
      (f.toOnePoint.continuous.measurable.comp ((Kallenberg.Internal.Feller.measurable_fellerPath_eval t).comp measurable_snd))
  have hΦb : ∀ p, ‖Function.uncurry Φ p‖ ≤ max C 0 * 1 * ‖f‖ := fun p ↦ by
    change |_ * _ * _| ≤ _
    rw [abs_mul, abs_mul]
    refine mul_le_mul (mul_le_mul (abs_onePointElim_le hv0 (le_max_right C 0) (fun x ↦ (hC x).trans (le_max_left _ _)) _) (exp_neg_mem hv0 _ p.2)
      (abs_nonneg _) (le_max_right _ _)) (Kallenberg.Internal.Feller.abs_toOnePoint_le f _) (abs_nonneg _) (by positivity)
  have hΦi : Integrable (Function.uncurry Φ) ((volume.restrict (Set.Ioc (0 : ℝ) t)).prod (Q x)) :=
    Integrable.of_bound hΦm.aestronglyMeasurable _ (ae_of_all _ hΦb)
  have hmarkov : ∀ s ∈ Set.Ioc (0 : ℝ) t, ∫ ω, Φ s ω ∂Q x = fkIntegral Q v s.toNNReal (M (T ((t : ℝ) - s).toNNReal f)) x := by
    intro s hs
    rw [← integral_mul_exp_mul_eval_eq hQ hv hv0 hvb hM]
    have hts : ((t : ℝ) - s).toNNReal + s.toNNReal = t := by
      rw [← Real.toNNReal_add (sub_nonneg.2 hs.2) hs.1.le, sub_add_cancel, Real.toNNReal_coe]
    rw [hts]
  have hmae : (fun s ↦ ∫ ω, Φ s ω ∂Q x) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) t)]
      fun s ↦ fkIntegral Q v s.toNNReal (M (T ((t : ℝ) - s).toNNReal f)) x :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ hmarkov)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).2 (hΦi.integral_prod_left.congr hmae), ?_⟩
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← integral_congr_ae hmae, integral_integral_swap hΦi, ← integral_toOnePoint_eval hQ]
  have h1 : Integrable (fun ω : FellerPath S ↦ f.toOnePoint (ω.1 t)) (Q x) :=
    Integrable.of_bound (f.toOnePoint.continuous.measurable.comp (Kallenberg.Internal.Feller.measurable_fellerPath_eval t)).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun ω ↦ Kallenberg.Internal.Feller.abs_toOnePoint_le f _)
  have h2 := measurable_and_abs_le hv hv0 t f
  rw [fkIntegral, ← integral_sub h1 (Integrable.of_bound h2.1.aestronglyMeasurable ‖f‖ (ae_of_all _ h2.2))]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Φ]
  rw [integral_mul_const, ← intervalIntegral.integral_of_le t.coe_nonneg, ← one_sub_exp_eq_integral hv hv0 hvb]
  ring

/-- By iteration of the Duhamel equation, a Feller semigroup with generator `A - v` is given by the
Feynman-Kac operators. -/
private lemma eq_fkIntegral (hQ : IsFellerFamily T Q) {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, v x ≤ C) {M : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hM : ∀ f x, M f x = v x * f x) (hMn : ‖M‖ ≤ C)
    {T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} (hT' : IsFellerSemigroup T')
    (hgen : semigroupGenerator T' = (-(M : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ))) +ᵥ semigroupGenerator T) (t : ℝ≥0) (f : C₀(S, ℝ)) (x : S) :
    T' t f x = fkIntegral Q v t f x := by
  have hT := hQ.isFellerSemigroup
  have key : ∀ (n : ℕ) (t : ℝ≥0) (f : C₀(S, ℝ)), |fkIntegral Q v t f x - T' t f x| ≤ 2 * ‖f‖ * ((C * t) ^ n / n.factorial) := by
    intro n
    induction n with
    | zero =>
      intro t f
      have h1 := abs_fkIntegral_le hQ hv hv0 t f x
      have h2 : |T' t f x| ≤ ‖f‖ := (Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty _ x).trans
        (Kallenberg.Internal.Feller.norm_apply_le_of_norm_le_one (hT'.norm_le_one t) f)
      have h3 := abs_sub (fkIntegral Q v t f x) (T' t f x)
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      linarith
    | succ n ih =>
      intro t f
      obtain ⟨hi, h1⟩ := sub_fkIntegral_eq_integral hQ hv hv0 ⟨C, hC⟩ hM t f x
      have h2 := apply_sub_eq_integral hT hT' hgen t f x
      have hi2 : IntervalIntegrable (fun s : ℝ ↦ T' s.toNNReal (M (T ((t : ℝ) - s).toNNReal f)) x) volume 0 t :=
        ((Kallenberg.Internal.Feller.evalOnePointCLM (x : OnePoint S)).continuous.comp
          (continuous_duhamel_integrand hT hT' M t f)).intervalIntegrable 0 t
      have h3 : fkIntegral Q v t f x - T' t f x = -∫ s in 0..(t : ℝ), (fkIntegral Q v s.toNNReal (M (T ((t : ℝ) - s).toNNReal f)) x -
          T' s.toNNReal (M (T ((t : ℝ) - s).toNNReal f)) x) := by
        rw [intervalIntegral.integral_sub hi hi2, ← h1, ← h2, ZeroAtInftyContinuousMap.toOnePoint_coe]
        ring
      have hg : IntervalIntegrable (fun s : ℝ ↦ 2 * (C * ‖f‖) * ((C * s) ^ n / n.factorial)) volume 0 t :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hbound : ∀ᵐ s ∂volume, s ∈ Set.Ioc (0 : ℝ) t → ‖fkIntegral Q v s.toNNReal (M (T ((t : ℝ) - s).toNNReal f)) x -
          T' s.toNNReal (M (T ((t : ℝ) - s).toNNReal f)) x‖ ≤ 2 * (C * ‖f‖) * ((C * s) ^ n / n.factorial) := by
        refine ae_of_all _ fun s hs ↦ ?_
        have h4 := ih s.toNNReal (M (T ((t : ℝ) - s).toNNReal f))
        rw [Real.coe_toNNReal _ hs.1.le] at h4
        have h5 : ‖M (T ((t : ℝ) - s).toNNReal f)‖ ≤ C * ‖f‖ := (M.le_opNorm _).trans
          (mul_le_mul hMn (Kallenberg.Internal.Feller.norm_apply_le_of_norm_le_one (hT.norm_le_one _) f) (norm_nonneg _) hC0)
        have h6 : 0 ≤ (C * s) ^ n / n.factorial := div_nonneg (pow_nonneg (mul_nonneg hC0 hs.1.le) n) (Nat.cast_nonneg _)
        exact h4.trans (mul_le_mul_of_nonneg_right (by linarith) h6)
      have h7 := intervalIntegral.norm_integral_le_of_norm_le t.coe_nonneg hbound hg
      rw [h3, abs_neg]
      refine h7.trans_eq ?_
      have h8 : ∀ s : ℝ, 2 * (C * ‖f‖) * ((C * s) ^ n / n.factorial) = (2 * ‖f‖ * C ^ (n + 1) / n.factorial) * s ^ n := fun s ↦ by
        rw [mul_pow, pow_succ]
        ring
      simp_rw [h8]
      rw [intervalIntegral.integral_const_mul, integral_pow, Nat.factorial_succ]
      push_cast
      have h9 : (n.factorial : ℝ) ≠ 0 := by positivity
      have h10 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [mul_pow]
      field_simp
      simp
  have hlim : Tendsto (fun n : ℕ ↦ 2 * ‖f‖ * ((C * t) ^ n / n.factorial)) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (C * t)).const_mul (2 * ‖f‖)
  have h := ge_of_tendsto' hlim fun n ↦ key n t f
  exact (sub_eq_zero.1 (abs_nonpos_iff.1 h)).symm

/-- [kallenberg2021], after Theorem 34.1 and in its proof: for a Feller process with generator `A`
and a bounded, continuous `v ≥ 0`, the operators `E_x (e^{-V_t} f(X_t))` form a Feller semigroup,
whose generator is `A - v`, with the same domain. -/
theorem exists_isFellerSemigroup_feynmanKacTransition (hQ : IsFellerFamily T Q) {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    (hvb : ∃ C, ∀ x, v x ≤ C) :
    ∃ T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ), IsFellerSemigroup T' ∧
      (∀ t (f : C₀(S, ℝ)) (x : S), T' t f x = feynmanKacTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1)
        (fun y ↦ y.elim 0 v) t (fun y ↦ y.elim 0 f) x) ∧
      (semigroupGenerator T').domain = (semigroupGenerator T).domain ∧
      ∀ (f : (semigroupGenerator T').domain) (g : (semigroupGenerator T).domain), (f : C₀(S, ℝ)) = g →
        ∀ x, semigroupGenerator T' f x = semigroupGenerator T g x - v x * (g : C₀(S, ℝ)) x := by
  obtain ⟨C, hC⟩ := hvb
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hC' : ∀ x, v x ≤ max C 0 := fun x ↦ (hC x).trans (le_max_left _ _)
  obtain ⟨M, hM, hMn⟩ := exists_mul_continuousLinearMap hv hC0 fun x ↦ by
    rw [abs_of_nonneg (hv0 x)]
    exact hC' x
  obtain ⟨T', hT', hgen⟩ := exists_isFellerSemigroup_generator_eq_neg_vadd hQ.isFellerSemigroup hv0 hM
  refine ⟨T', hT', fun t f x ↦ ?_, ?_, fun f g hfg x ↦ ?_⟩
  · rw [eq_fkIntegral hQ hv hv0 hC0 hC' hM hMn hT' hgen, feynmanKacTransition_eq_integral]
    simp only [fkIntegral, elim_zero_eq_toOnePoint]
  · rw [hgen]
    rfl
  · have hmem : (g : C₀(S, ℝ)) ∈ (semigroupGenerator T').domain := hfg ▸ f.2
    have h : semigroupGenerator T' f = -M (g : C₀(S, ℝ)) + semigroupGenerator T g :=
      (congrArg (semigroupGenerator T') (Subtype.ext hfg : f = ⟨g, hmem⟩)).trans
        ((LinearPMap.ext_iff.1 hgen).2 (x := g) (hf := hmem) (hg := g.2))
    rw [h, ZeroAtInftyContinuousMap.add_apply, ZeroAtInftyContinuousMap.neg_apply, hM]
    ring

/-- The Markov property for the Feynman-Kac operators: let `T'_t f(x) = E_x (e^{-V_t} f(X_t))`, as
in `exists_isFellerSemigroup_feynmanKacTransition`. Then
`E_x (e^{-V_{s+r}} g(X_{s+r}) ; F) = E_x (e^{-V_s} (T'_r g)(X_s) ; F)` for `F ∈ 𝓕_s` and
`g ∈ C₀(S)`. All functions on `S` are extended by `0` at `∞`. -/
theorem setIntegral_exp_neg_mul_elim_add (hQ : IsFellerFamily T Q) {v : S → ℝ} (hv : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    (hvb : ∃ C, ∀ x, v x ≤ C) {T' : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    (hT' : ∀ t (f : C₀(S, ℝ)) (x : S), T' t f x = feynmanKacTransition Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1)
      (fun y ↦ y.elim 0 v) t (fun y ↦ y.elim 0 f) x)
    (s r : ℝ≥0) (g : C₀(S, ℝ)) (x : OnePoint S) {F : Set (FellerPath S)} (hF : MeasurableSet[fellerFiltration S s] F) :
    ∫ ω in F, Real.exp (-∫ u in Set.Iic (s + r), (ω.1 u).elim 0 v ∂lebesgueNNReal) * (ω.1 (s + r)).elim 0 g ∂Q x =
      ∫ ω in F, Real.exp (-∫ u in Set.Iic s, (ω.1 u).elim 0 v ∂lebesgueNNReal) * (ω.1 s).elim 0 (T' r g) ∂Q x := by
  have hF' : MeasurableSet F := (fellerFiltration S).le s _ hF
  simp only [elim_zero_eq_toOnePoint]
  have hK : ∀ y : OnePoint S, fkIntegral Q v r g y = (T' r g).toOnePoint y := by
    intro y
    induction y using OnePoint.rec with
    | infty =>
      obtain ⟨μ, hμ, -⟩ := hQ.exists_kernels
      have hmap := Kallenberg.Internal.Feller.map_eval_eq_kernel hQ hμ OnePoint.infty r
      rw [hμ.absorbing_infty] at hmap
      have hae : ∀ᵐ ω ∂Q OnePoint.infty, ω.1 r = OnePoint.infty := by
        have h : ∀ᵐ y ∂(Q OnePoint.infty).map (fun ω : FellerPath S ↦ ω.1 r), y = OnePoint.infty := by
          rw [hmap]
          exact (ae_dirac_iff (p := fun y : OnePoint S ↦ y = OnePoint.infty) (measurableSet_singleton _)).2 rfl
        exact ae_of_ae_map (Kallenberg.Internal.Feller.measurable_fellerPath_eval r).aemeasurable h
      refine (integral_eq_zero_of_ae ?_).trans (ZeroAtInftyContinuousMap.toOnePoint_infty _).symm
      filter_upwards [hae] with ω hω
      rw [hω]
      exact mul_zero _
    | coe y =>
      rw [ZeroAtInftyContinuousMap.toOnePoint_coe, hT', feynmanKacTransition_eq_integral]
      simp only [fkIntegral, elim_zero_eq_toOnePoint]
  have hξ := measurable_and_abs_le hv hv0 r g
  have h := integral_mul_comp_shift hQ x s
    (Z := F.indicator fun ω ↦ Real.exp (-∫ u in Set.Iic s, (ω.1 u).elim 0 v ∂lebesgueNNReal))
    ((measurable_exp_neg hv s).indicator hF)
    ⟨1, fun ω ↦ by
      by_cases hω : ω ∈ F
      · rw [Set.indicator_of_mem hω]
        exact exp_neg_mem hv0 s ω
      · rw [Set.indicator_of_notMem hω, abs_zero]
        exact zero_le_one⟩ hξ.1 ⟨_, hξ.2⟩
  rw [← integral_indicator hF', ← integral_indicator hF']
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)) (h.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)))
  · by_cases hω : ω ∈ F
    · simp only [Set.indicator_of_mem hω]
      rw [setIntegral_elim_add hv hv0 hvb, neg_add, Real.exp_add, Kallenberg.Internal.Feller.fellerShift_apply, add_comm r s, mul_assoc]
    · simp only [Set.indicator_of_notMem hω, zero_mul]
  · by_cases hω : ω ∈ F
    · simp only [Set.indicator_of_mem hω]
      rw [← hK]
      rfl
    · simp only [Set.indicator_of_notMem hω, zero_mul]

end FeynmanKac

end Kallenberg.Internal.PotentialTheory
